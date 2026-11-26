//! One read: what a person is shown of an application.
//!
//! A read is three things, the shape of a fact's question on the port of the context, with a view
//! where a question has a bool:
//!
//! - the formula a person reads, over the bounded context, which says what is shown and to whom
//!   (`application_of`);
//! - a port with a named method whose condition is the formula (`LenderReads`), which an adapter
//!   implements, reading its own way: from a copy kept elsewhere, or from the store itself, which
//!   then proves that its reads are fresh (`FreshReads`);
//! - the reference in memory, proved equal to it, which reads the reference store itself, so that
//!   for it the read is the store's latest.

use lender_domain::application::aggregate::Application;
#[cfg(verus_only)]
use lender_domain::context::Lender;
use lender_domain::context::{Actor, LenderInMemory, LenderPort, LenderWorking};
use lender_domain::value_objects::{ApplicationId, Day, Paise, PersonId, Terms};
#[cfg(verus_only)]
use trustbelt_domain::context::held_in;
use trustbelt_domain::memory::Memory;
use trustbelt_domain::store::Store;
#[cfg(verus_only)]
use trustbelt_domain::store::Stored;
#[cfg(verus_only)]
use trustbelt_domain::store::same;
use vstd::prelude::*;

verus! {

/// Whom an application in review waits for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum Reviewer {
    /// The KYC provider, to check the applicant's documents.
    KycProvider,
    /// The credit bureau, for the applicant's score.
    CreditBureau,
    /// An underwriter, to decide what the score did not settle.
    Underwriter,
}

/// What a person is shown of an application: where it stands, with what was asked, the terms of
/// an offer and the day the party it waits for must answer by. Never the application itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum ApplicationView {
    /// In review: it waits for `by` until `due`, for what was asked.
    InReview { by: Reviewer, asked: Paise, due: Day },
    /// An offer of `terms` waits for the applicant until `due`.
    Offered { terms: Terms, due: Day },
    /// The applicant accepted the offer of `terms`.
    Accepted { terms: Terms },
    /// Declined.
    Declined,
    /// It waited past its due day.
    Expired,
}

/// What a person acting as `actor` is shown of the application `id`. The applicant sees their own
/// application, and an underwriter sees any; nobody else sees one, not an accountant and not the
/// lender's own system, and an application nobody applied for is shown to nobody. A borrower who
/// could see another person's application would learn what they asked and what they were offered.
pub open spec fn application_of(lender: Lender, actor: Actor, id: ApplicationId) -> Option<
    ApplicationView,
> {
    match held_in(lender.applications, id) {
        None => None,
        Some(Application::NotApplied) => None,
        Some(Application::AwaitingKyc(application)) => shown(
            actor,
            application.applicant,
            ApplicationView::InReview {
                by: Reviewer::KycProvider,
                asked: application.asked,
                due: application.due,
            },
        ),
        Some(Application::Scoring(application)) => shown(
            actor,
            application.applicant,
            ApplicationView::InReview {
                by: Reviewer::CreditBureau,
                asked: application.asked,
                due: application.due,
            },
        ),
        Some(Application::AwaitingDecision(application)) => shown(
            actor,
            application.applicant,
            ApplicationView::InReview {
                by: Reviewer::Underwriter,
                asked: application.asked,
                due: application.due,
            },
        ),
        Some(Application::Offered(application)) => shown(
            actor,
            application.applicant,
            ApplicationView::Offered { terms: application.terms, due: application.due },
        ),
        Some(Application::Accepted(application)) => shown(
            actor,
            application.applicant,
            ApplicationView::Accepted { terms: application.terms },
        ),
        Some(Application::Declined(application)) => shown(
            actor,
            application.applicant,
            ApplicationView::Declined,
        ),
        Some(Application::Expired(application)) => shown(
            actor,
            application.applicant,
            ApplicationView::Expired,
        ),
    }
}

/// What an actor is shown of an application of `applicant`: the applicant and any underwriter
/// see it, and nobody else.
pub open spec fn shown(actor: Actor, applicant: PersonId, view: ApplicationView) -> Option<
    ApplicationView,
> {
    match actor {
        Actor::Borrower(person) => if person == applicant {
            Some(view)
        } else {
            None
        },
        Actor::Underwriter(..) => Some(view),
        Actor::Accountant(..) => None,
        Actor::System => None,
    }
}

/// The reads of the lender: what a person is shown, read from a store of the adapter's choosing,
/// a replica or a view kept for reading among them.
///
/// The context a read shows is one context of the bounded context, as the commands written to a
/// store left it at one point of their order, and so a sound one, as every context a writer
/// leaves through the frame is (an assumption, as for the store's other writers). Whether it is
/// the store's latest is not promised by this trait: a reference that reads the store itself says
/// so by `FreshReads`.
pub trait LenderReads {
    /// The context the reads show.
    spec fn shows(&self) -> Lender;

    /// What a read leaves as it was beside what it shows. A read that is the store itself keeps
    /// the whole store; a copy kept elsewhere says `true`.
    spec fn kept(&self, after: &Self) -> bool;

    /// What a person acting as `actor` is shown of the application `id`.
    fn application_of(&mut self, actor: Actor, id: ApplicationId) -> (seen: Option<ApplicationView>)
        ensures
            seen == application_of(old(self).shows(), actor, id),
            final(self).shows() == old(self).shows(),
            old(self).kept(final(self)),
    ;
}

/// The reads of a store that answers them from what it holds, over the lender's context through
/// the port `R`: they are fresh, and the store proves it. What they show is its context, the
/// latest, and a read leaves the store as it was. A read kept elsewhere (a copy, an index)
/// implements `LenderReads` alone, and promises one sound context, not the latest.
pub trait FreshReads<R: LenderPort>: Store<Working = LenderWorking<R>> + LenderReads {
    /// What the reads show is the store's context.
    proof fn shows_the_store(&self)
        ensures
            self.shows() == self.context(),
    ;

    /// A read leaves the store as it was, with no unit of work opened or ended.
    proof fn read_keeps_the_store(&self, after: &Self)
        requires
            self.kept(after),
        ensures
            same(self, after),
            after.busy() == self.busy(),
    ;
}

/// The reference: the reference store reads itself, so what it shows is its context, the latest.
impl LenderReads for Memory<LenderWorking<LenderInMemory>> {
    open spec fn shows(&self) -> Lender {
        self.context()
    }

    open spec fn kept(&self, after: &Self) -> bool {
        same(self, after) && after.busy() == self.busy()
    }

    fn application_of(&mut self, actor: Actor, id: ApplicationId) -> (seen: Option<
        ApplicationView,
    >) {
        let found = self.held.application(id);
        match found {
            None => None,
            Some(Application::NotApplied) => None,
            Some(Application::AwaitingKyc(application)) => show(
                actor,
                application.applicant,
                ApplicationView::InReview {
                    by: Reviewer::KycProvider,
                    asked: application.asked,
                    due: application.due,
                },
            ),
            Some(Application::Scoring(application)) => show(
                actor,
                application.applicant,
                ApplicationView::InReview {
                    by: Reviewer::CreditBureau,
                    asked: application.asked,
                    due: application.due,
                },
            ),
            Some(Application::AwaitingDecision(application)) => show(
                actor,
                application.applicant,
                ApplicationView::InReview {
                    by: Reviewer::Underwriter,
                    asked: application.asked,
                    due: application.due,
                },
            ),
            Some(Application::Offered(application)) => show(
                actor,
                application.applicant,
                ApplicationView::Offered { terms: application.terms, due: application.due },
            ),
            Some(Application::Accepted(application)) => show(
                actor,
                application.applicant,
                ApplicationView::Accepted { terms: application.terms },
            ),
            Some(Application::Declined(application)) => show(
                actor,
                application.applicant,
                ApplicationView::Declined,
            ),
            Some(Application::Expired(application)) => show(
                actor,
                application.applicant,
                ApplicationView::Expired,
            ),
        }
    }
}

/// The reference store's reads are fresh.
impl FreshReads<LenderInMemory> for Memory<LenderWorking<LenderInMemory>> {
    proof fn shows_the_store(&self) {
    }

    proof fn read_keeps_the_store(&self, after: &Self) {
    }
}

/// `shown`, as code.
fn show(actor: Actor, applicant: PersonId, view: ApplicationView) -> (seen: Option<ApplicationView>)
    ensures
        seen == shown(actor, applicant, view),
{
    match actor {
        Actor::Borrower(person) => if person == applicant {
            Some(view)
        } else {
            None
        },
        Actor::Underwriter(..) => Some(view),
        Actor::Accountant(..) => None,
        Actor::System => None,
    }
}

} // verus!

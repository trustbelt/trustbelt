//! One read: what a person is shown of an application.
//!
//! A read is a port with a named method (`LenderReads`), which an adapter implements, reading its
//! own way: from a copy kept elsewhere, or from the store itself; and the reference in memory,
//! which reads the reference store. The applicant sees their own application, and an underwriter
//! sees any; nobody else sees one, not an accountant and not the lender's own system, and an
//! application nobody applied for is shown to nobody.

use lender_domain::application::aggregate::Application;
use lender_domain::context::{Actor, LenderInMemory, LenderPort, LenderWorking};
use lender_domain::value_objects::{ApplicationId, Day, Paise, PersonId, Terms};
use trustbelt_application::memory::Memory;

/// Whom an application in review waits for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ApplicationView {
    /// In review: it waits for `by` until `due`, for what was asked.
    InReview {
        by: Reviewer,
        asked: Paise,
        due: Day,
    },
    /// An offer of `terms` waits for the applicant until `due`.
    Offered { terms: Terms, due: Day },
    /// The applicant accepted the offer of `terms`.
    Accepted { terms: Terms },
    /// Declined.
    Declined,
    /// It waited past its due day.
    Expired,
}

/// The reads of the lender: what a person is shown, read from a store of the adapter's choosing,
/// a replica or a view kept for reading among them. Whether what it shows is the latest is the
/// adapter's to say.
pub trait LenderReads {
    /// What a person acting as `actor` is shown of the application `id`.
    fn application_of(&mut self, actor: Actor, id: ApplicationId) -> Option<ApplicationView>;
}

/// The reference: the reference store reads what it holds, the latest.
impl LenderReads for Memory<LenderWorking<LenderInMemory>> {
    fn application_of(&mut self, actor: Actor, id: ApplicationId) -> Option<ApplicationView> {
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
                ApplicationView::Offered {
                    terms: application.terms,
                    due: application.due,
                },
            ),
            Some(Application::Accepted(application)) => show(
                actor,
                application.applicant,
                ApplicationView::Accepted {
                    terms: application.terms,
                },
            ),
            Some(Application::Declined(application)) => {
                show(actor, application.applicant, ApplicationView::Declined)
            }
            Some(Application::Expired(application)) => {
                show(actor, application.applicant, ApplicationView::Expired)
            }
        }
    }
}

/// What an actor is shown of an application of `applicant`: the applicant and any underwriter
/// see it, and nobody else. A borrower who could see another person's application would learn what
/// they asked and what they were offered.
fn show(actor: Actor, applicant: PersonId, view: ApplicationView) -> Option<ApplicationView> {
    match actor {
        Actor::Borrower(person) => {
            if person == applicant {
                Some(view)
            } else {
                None
            }
        }
        Actor::Underwriter(..) => Some(view),
        Actor::Accountant(..) => None,
        Actor::System => None,
    }
}

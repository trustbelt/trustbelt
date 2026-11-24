//! What the invariants of the lender name, written by hand in `verus!`: the helpers that say what
//! an invariant says of one aggregate and the sum over the loans, which the frame's lemmas over a
//! sum along a listed table carry across a step.

#[cfg(verus_only)]
use crate::application::aggregate::Application;
#[cfg(verus_only)]
use crate::ledger::Book;
#[cfg(verus_only)]
use crate::loan::aggregate::Loan;
#[cfg(verus_only)]
use crate::person::Person;
#[cfg(verus_only)]
use crate::value_objects::{ApplicationId, LoanId, Paise, PanDigest, PersonId, Terms, Total};
#[cfg(verus_only)]
use trustbelt_domain::context::sum_along;
use vstd::prelude::*;

verus! {

/// The digest of the PAN a registered person gave, and `None` for a person not registered.
pub open spec fn pan_of(person: Person) -> Option<PanDigest> {
    match person {
        Person::NotRegistered => None,
        Person::Registered(registered) => Some(registered.pan),
    }
}

/// The borrower of a loan that is open, and `None` for a loan not opened or closed.
pub open spec fn open_borrower(loan: Loan) -> Option<PersonId> {
    match loan {
        Loan::NotOpened => None,
        Loan::Outstanding(open) => Some(open.borrower),
        Loan::Closed(_) => None,
    }
}

/// Whether the application is accepted by `borrower`, with an offer of exactly `principal`.
pub open spec fn accepted_for(
    application: Application,
    borrower: PersonId,
    principal: Paise,
) -> bool {
    match application {
        Application::Accepted(accepted) => accepted.applicant == borrower && accepted.terms
            == Terms { principal },
        Application::NotApplied
        | Application::AwaitingKyc(_)
        | Application::Scoring(_)
        | Application::AwaitingDecision(_)
        | Application::Offered(_)
        | Application::Declined(_)
        | Application::Expired(_) => false,
    }
}

/// Whether the application stored under `application` exists, and `borrower` accepted it with an
/// offer of exactly `principal`.
pub open spec fn accepted(
    applications: Map<ApplicationId, Application>,
    application: ApplicationId,
    borrower: PersonId,
    principal: Paise,
) -> bool {
    &&& applications.contains_key(application)
    &&& accepted_for(applications[application], borrower, principal)
}

/// Whether the loan stored under `id` was lent on the application `id` names, which the loan's
/// borrower accepted with an offer of exactly the loan's principal. It is false for a loan not
/// opened: that lent nothing, so no application gave it.
pub open spec fn was_accepted(
    applications: Map<ApplicationId, Application>,
    id: LoanId,
    loan: Loan,
) -> bool {
    match loan {
        Loan::NotOpened => false,
        Loan::Outstanding(open) => accepted(
            applications,
            id.application,
            open.borrower,
            open.principal,
        ),
        Loan::Closed(closed) => accepted(
            applications,
            id.application,
            closed.borrower,
            closed.principal,
        ),
    }
}

/// What a loan still owes: what an open loan owes, what a closed one owed when it closed, which
/// the invariant of its state says is nothing, and nothing for a loan not opened.
pub open spec fn owed(loan: Loan) -> int {
    match loan {
        Loan::NotOpened => Total::NOTHING.spec_count(),
        Loan::Outstanding(open) => open.outstanding.spec_count() as int,
        Loan::Closed(closed) => closed.owed.spec_count() as int,
    }
}

/// What the loans listed in `ids` owe, added up: the sum, along `ids`, of what each loan owes.
pub open spec fn outstanding_of(loans: Map<LoanId, Loan>, ids: Seq<LoanId>) -> int {
    sum_along(loans, ids, |loan: Loan| owed(loan))
}

/// What borrowers owe, as the book says: debits less credits of loans receivable.
pub open spec fn receivable_balance(book: Book) -> int {
    book.receivable.debit.spec_count() - book.receivable.credit.spec_count()
}

} // verus!

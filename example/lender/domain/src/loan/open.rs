//! A loan is opened for a borrower.

use crate::loan::aggregate::{Loan, LoanEvent, OutstandingLoan};
use crate::value_objects::{Paise, PersonId};
use trustbelt_macros::command;

command! {
    /// Opens a loan for a borrower. Only the reaction to an accepted offer issues it, in the unit
    /// of work of the acceptance, so it carries no fact: the acceptance checked what the lender
    /// needs to know about the borrower, and the loan is stored under the identifier of the
    /// application that was accepted.
    OpenLoan { borrower: PersonId, principal: Paise } creates Loan;

    events {
        /// The loan is opened, and owes all of its principal.
        Opened { borrower: PersonId, principal: Paise }:
            NotOpened => Outstanding { borrower, principal, outstanding: principal },
    }
    errors {
        /// A loan opens only for a principal above zero.
        NothingToLend,
    }

    decide {
        NotOpened =>
            if command.principal.is_nothing() { reject NothingToLend }
            else { Opened { borrower: command.borrower, principal: command.principal } },
    }

    examples {
        Opened:               given NotOpened, when OpenLoan { borrower: PersonId(1), principal: Paise(5000000) };
        reject NothingToLend: given NotOpened, when OpenLoan { borrower: PersonId(1), principal: Paise(0) };
    }
}

//! A loan, at whichever state it stands.

use crate::loan::open::OpenLoanEvent;
use crate::loan::repay::RepayEvent;
use crate::value_objects::{Paise, PersonId};
use trustbelt_macros::aggregate;

aggregate! {
    /// A loan. This example charges no interest, so a borrower owes the principal and nothing
    /// else, and what they owe only goes down.
    Loan {
        /// The aggregate before the first event: nothing is lent.
        NotOpened,
        /// Open: the borrower owes `outstanding` of the `principal` they borrowed. An open loan
        /// owes something, so "open" means "money is owed", and never more than was borrowed.
        Outstanding { borrower: PersonId, principal: Paise, outstanding: Paise }
            invariant outstanding.positive() && outstanding <= principal
            // An open loan that owes nothing.
            refuses { borrower: PersonId(1), principal: Paise(100), outstanding: Paise(0) },
        /// Repaid in full: who borrowed, how much, and what was still owed when it closed, which
        /// is nothing. A loan that still owes is never closed.
        Closed { borrower: PersonId, principal: Paise, owed: Paise }
            invariant owed.is_nothing()
            refuses { borrower: PersonId(1), principal: Paise(100), owed: Paise(100) },
    }
    handles: OpenLoan, Repay,
    initial: NotOpened,
    terminal: none,
    may become {
        NotOpened => itself | Outstanding | Closed,
        // An opened loan keeps its borrower and principal and is never "not opened" again, so a
        // debt cannot move to another person; what is owed only goes down.
        Outstanding(before) => itself(after):
            after.borrower == before.borrower && after.principal == before.principal
                && after.outstanding <= before.outstanding,
        Outstanding(before) => Closed(after):
            after.borrower == before.borrower && after.principal == before.principal,
        // A closed loan stays as it closed.
        Closed(before) => itself(after):
            after.borrower == before.borrower && after.principal == before.principal
                && after.owed == before.owed,
    }
}

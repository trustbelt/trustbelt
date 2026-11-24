//! The borrower repays some or all of what they owe.

use crate::facts::BookRoom;
use crate::loan::aggregate::{ClosedLoan, Loan, LoanEvent, OutstandingLoan};
use crate::value_objects::{Paise, PersonId};
use trustbelt_macros::command;

command! {
    /// A repayment. `by` is who repays, whom the permit holds to the actor who sends it. It starts
    /// the chain that posts the repayment to the book, so it carries the one fact the chain needs:
    /// whether the book has room for the entry, which the unit of work checks against the book.
    Repay { by: PersonId, amount: Paise, room: BookRoom from facts } changes Loan;

    events {
        /// Less than is owed is repaid: the loan stays open, owing the rest.
        RepaidInPart { amount: Paise }:
            Outstanding(loan) => Outstanding {
                borrower: loan.borrower, principal: loan.principal, outstanding: loan.outstanding.less(amount),
            },
        /// All that is owed is repaid: the loan is closed, owing what is left, which its invariant
        /// says is nothing.
        RepaidInFull { amount: Paise }:
            Outstanding(loan) => Closed { borrower: loan.borrower, principal: loan.principal, owed: loan.outstanding.less(amount) },
    }
    errors {
        /// A closed loan owes nothing.
        NotOpen,
        /// Only the borrower repays.
        NotTheBorrower,
        /// A repayment of nothing is no repayment.
        NothingPaid,
        /// An overpayment would have to be refunded, which this example does not model. `owed` is
        /// what is owed, the most the borrower may repay.
        MoreThanOwed { owed: Paise },
        /// The book cannot take the repayment's entry: a turnover would pass the largest total. It
        /// is rare, and an accountant must hear of it, since the money is not taken until the book
        /// has room.
        BookFull,
    }

    decide {
        Outstanding(loan) =>
            if command.by != loan.borrower { reject NotTheBorrower }
            else if command.amount.is_nothing() { reject NothingPaid }
            else if command.amount > loan.outstanding { reject MoreThanOwed { owed: loan.outstanding } }
            else if command.room == BookRoom::Full { reject BookFull }
            else if command.amount == loan.outstanding { RepaidInFull { amount: command.amount } }
            else { RepaidInPart { amount: command.amount } },
        Closed => reject NotOpen,
    }

    examples {
        let outstanding = Outstanding { borrower: PersonId(1), principal: Paise(5000000), outstanding: Paise(5000000) };
        let repay = Repay { by: PersonId(1), amount: Paise(1000000), room: BookRoom::HasRoom };

        RepaidInPart:          given outstanding, when repay;
        RepaidInFull:          given outstanding, when Repay { amount: Paise(5000000), ..repay };
        reject NotOpen:        given Closed { borrower: PersonId(1), principal: Paise(5000000), owed: Paise(0) }, when repay;
        reject NotTheBorrower: given outstanding, when Repay { by: PersonId(2), ..repay };
        reject NothingPaid:    given outstanding, when Repay { amount: Paise(0), ..repay };
        reject MoreThanOwed { owed: Paise(5000000) }: given outstanding, when Repay { amount: Paise(6000000), ..repay };
        reject BookFull:       given outstanding, when Repay { room: BookRoom::Full, ..repay };
    }
}

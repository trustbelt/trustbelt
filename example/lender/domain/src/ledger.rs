//! The book: the money the lender lends and gets back, and the owners' money in the business, in
//! double entry, in three accounts.

use crate::value_objects::{Account, Adjustment, Paise, StaffId, Total, Turnover};
use trustbelt_macros::{aggregate, bounded_context, command};

aggregate! {
    /// The book: the turnover of each account, cash, loans receivable and capital (the owners'
    /// money in the business). It keeps the turnover of each account, not the entries. It
    /// balances: everything debited equals everything credited; a book that does not balance has
    /// lost or invented money somewhere.
    Book of one state { cash: Turnover, receivable: Turnover, capital: Turnover }
        invariant cash.debit.count() + receivable.debit.count() + capital.debit.count()
            == cash.credit.count() + receivable.credit.count() + capital.credit.count()
        // A credit to cash with no debit: money that came from nowhere.
        refuses {
            cash: Turnover { debit: Total(0), credit: Total(100) },
            receivable: Turnover { debit: Total(0), credit: Total(0) },
            capital: Turnover { debit: Total(0), credit: Total(0) },
        },
    handles: Post, Adjust,
    initial: Book {
        cash: Turnover { debit: Total::NOTHING, credit: Total::NOTHING },
        receivable: Turnover { debit: Total::NOTHING, credit: Total::NOTHING },
        capital: Turnover { debit: Total::NOTHING, credit: Total::NOTHING },
    },
    terminal: none,
    may become {
        // No turnover ever goes down: an entry is never removed, and a correction is a new entry.
        Book(before) => itself(after):
            before.cash.debit <= after.cash.debit && before.cash.credit <= after.cash.credit
                && before.receivable.debit <= after.receivable.debit
                && before.receivable.credit <= after.receivable.credit
                && before.capital.debit <= after.capital.debit
                && before.capital.credit <= after.capital.credit,
    }
}

command! {
    /// Post one entry to the book: `amount` is debited to one account and credited to another.
    /// Having one amount for both sides is what makes every entry balanced. Only the reaction to a
    /// loan's event issues it, and it carries no fact: the entry is all it needs.
    Post { debit: Account, credit: Account, amount: Paise } changes Book;

    events {
        /// The entry is added to the debit turnover of one account and the credit turnover of the
        /// other.
        Posted { debit: Account, credit: Account, amount: Paise }: Book(book) => Book {
            cash: Turnover {
                debit: if debit == Account::Cash { book.cash.debit.plus(amount) } else { book.cash.debit },
                credit: if credit == Account::Cash { book.cash.credit.plus(amount) } else { book.cash.credit },
            },
            receivable: Turnover {
                debit: if debit == Account::LoansReceivable { book.receivable.debit.plus(amount) } else { book.receivable.debit },
                credit: if credit == Account::LoansReceivable { book.receivable.credit.plus(amount) } else { book.receivable.credit },
            },
            capital: book.capital,
        },
    }
    errors {
        /// An entry that does not fit in the totals is rejected rather than recorded wrongly: a
        /// book that silently dropped or wrapped an amount would no longer match the loans.
        TurnoverFull,
    }

    decide {
        Book(book) => match command.debit {
            Account::Cash => match command.credit {
                Account::Cash =>
                    if book.cash.debit.can_add(command.amount) && book.cash.credit.can_add(command.amount) {
                        Posted { debit: command.debit, credit: command.credit, amount: command.amount }
                    } else { reject TurnoverFull },
                Account::LoansReceivable =>
                    if book.cash.debit.can_add(command.amount) && book.receivable.credit.can_add(command.amount) {
                        Posted { debit: command.debit, credit: command.credit, amount: command.amount }
                    } else { reject TurnoverFull },
            },
            Account::LoansReceivable => match command.credit {
                Account::Cash =>
                    if book.receivable.debit.can_add(command.amount) && book.cash.credit.can_add(command.amount) {
                        Posted { debit: command.debit, credit: command.credit, amount: command.amount }
                    } else { reject TurnoverFull },
                Account::LoansReceivable =>
                    if book.receivable.debit.can_add(command.amount) && book.receivable.credit.can_add(command.amount) {
                        Posted { debit: command.debit, credit: command.credit, amount: command.amount }
                    } else { reject TurnoverFull },
            },
        },
    }

    examples {
        Posted: given Book {
            cash: Turnover { debit: Total(0), credit: Total(0) },
            receivable: Turnover { debit: Total(0), credit: Total(0) },
            capital: Turnover { debit: Total(0), credit: Total(0) },
        }, when Post { debit: Account::LoansReceivable, credit: Account::Cash, amount: Paise(5000000) };
        reject TurnoverFull: given Book {
            cash: Turnover { debit: Total(0), credit: Total::MOST },
            receivable: Turnover { debit: Total::MOST, credit: Total(0) },
            capital: Turnover { debit: Total(0), credit: Total(0) },
        }, when Post { debit: Account::LoansReceivable, credit: Account::Cash, amount: Paise(1) };
    }
}

command! {
    /// An accountant's manual entry to the book: money the owners pay into the business or take
    /// out of it, between cash and capital. `by` is the accountant who enters it, whom the permit
    /// holds to the actor who sends it, and each event names them. A manual entry never touches
    /// loans receivable, which only the entries of a loan's events move, so the book still agrees
    /// with the loans.
    Adjust { by: StaffId, adjustment: Adjustment, amount: Paise } changes Book;

    events {
        /// The owners paid money in: cash is debited and capital credited with the amount.
        CapitalPaidIn { by: StaffId, amount: Paise }: Book(book) => Book {
            cash: Turnover { debit: book.cash.debit.plus(amount), credit: book.cash.credit },
            receivable: book.receivable,
            capital: Turnover { debit: book.capital.debit, credit: book.capital.credit.plus(amount) },
        },
        /// The owners took money out: capital is debited and cash credited with the amount.
        CapitalWithdrawn { by: StaffId, amount: Paise }: Book(book) => Book {
            cash: Turnover { debit: book.cash.debit, credit: book.cash.credit.plus(amount) },
            receivable: book.receivable,
            capital: Turnover { debit: book.capital.debit.plus(amount), credit: book.capital.credit },
        },
    }
    errors {
        /// An entry that does not fit in the totals is rejected rather than recorded wrongly: a
        /// book that silently dropped or wrapped an amount would no longer balance.
        TurnoverFull,
    }

    decide {
        Book(book) => match command.adjustment {
            Adjustment::CapitalPaidIn =>
                if book.cash.debit.can_add(command.amount) && book.capital.credit.can_add(command.amount) {
                    CapitalPaidIn { by: command.by, amount: command.amount }
                } else { reject TurnoverFull },
            Adjustment::CapitalWithdrawn =>
                if book.capital.debit.can_add(command.amount) && book.cash.credit.can_add(command.amount) {
                    CapitalWithdrawn { by: command.by, amount: command.amount }
                } else { reject TurnoverFull },
        },
    }

    examples {
        CapitalPaidIn: given Book {
            cash: Turnover { debit: Total(0), credit: Total(0) },
            receivable: Turnover { debit: Total(0), credit: Total(0) },
            capital: Turnover { debit: Total(0), credit: Total(0) },
        }, when Adjust { by: StaffId(3), adjustment: Adjustment::CapitalPaidIn, amount: Paise(10000000) };
        CapitalWithdrawn: given Book {
            cash: Turnover { debit: Total(10000000), credit: Total(0) },
            receivable: Turnover { debit: Total(0), credit: Total(0) },
            capital: Turnover { debit: Total(0), credit: Total(10000000) },
        }, when Adjust { by: StaffId(3), adjustment: Adjustment::CapitalWithdrawn, amount: Paise(2500000) };
        reject TurnoverFull: given Book {
            cash: Turnover { debit: Total::MOST, credit: Total(0) },
            receivable: Turnover { debit: Total(0), credit: Total(0) },
            capital: Turnover { debit: Total(0), credit: Total::MOST },
        }, when Adjust { by: StaffId(3), adjustment: Adjustment::CapitalPaidIn, amount: Paise(1) };
    }
}

bounded_context! {
    /// What the lender does with the book: the policies of a loan's events post to it, and an
    /// accountant enters a movement of the owners' money by hand.
    part book of Lender;

    commands {
        internal Post on book;
        external Adjust on book, sent by Accountant(command.by), facts: none,
            shown by an_accountant_enters_capital_paid_in;
    }

    policies {
        Book {
            Post::Posted             => nothing;
            Adjust::CapitalPaidIn    => nothing;
            Adjust::CapitalWithdrawn => nothing;
        }
    }
}

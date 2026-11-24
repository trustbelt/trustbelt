//! Values: money, days, identifiers, the terms of an offer, and what the lender tells a person.
//!
//! Every number has a type of its own, so an amount of money cannot be passed where a day is
//! meant, and each identifier is a key a table can hold its aggregates under.

use trustbelt_macros::value_objects;

value_objects! {
    /// An amount of Indian rupees in paise, the smallest unit: one rupee is 100 paise. Money is a
    /// whole number of paise, so no amount is ever rounded.
    Paise(u64) {
        /// Some money, not nothing.
        fn positive(self) -> bool { self > 0 }
        fn is_nothing(self) -> bool { self == 0 }
        /// What is left once `other` is taken away; where `other` is more, which no decision
        /// gives, the amount as it is.
        fn less(self, other: Paise) -> Paise { if other <= self { self - other } else { self } }
        fn count(self) -> nat { self }
    }

    /// A running total of many amounts, in paise. It is wider than one amount so that it holds
    /// the sum of very many of them.
    Total(u128) {
        const NOTHING = 0;
        /// The largest total.
        const MOST = 340282366920938463463374607431768211455;
        /// Whether `amount` can be added without passing the largest total.
        fn can_add(self, amount: Paise) -> bool { amount <= MOST - self }
        /// The total with `amount` added, or the total as it is where it would pass the largest.
        fn plus(self, amount: Paise) -> Total { if amount <= MOST - self { self + amount } else { self } }
        fn count(self) -> int { self }
    }

    /// A calendar day, counted from a fixed first day.
    Day(u32) {
        /// The last countable day.
        const LAST = 4294967295;
        /// The day `wait` days after this one. A wait past the last countable day ends on it, so
        /// a due day is never earlier than the day it was set.
        fn later_by(self, wait: Days) -> Day { if wait <= LAST - self { self + wait } else { LAST } }
    }

    /// A number of days to wait.
    Days(u32);

    /// A person, as the lender knows them.
    PersonId(u64);

    /// One application for a loan.
    ApplicationId(u64);

    /// A member of the lender's staff.
    StaffId(u64);

    /// One half of a SHA-256 digest.
    DigestHalf(u128);

    /// A credit score as a bureau reports it, for example 300 to 900 for CIBIL.
    Score(u16);

    /// How many more times the applicant may send their KYC documents.
    Attempts(u8) {
        /// How many times an applicant may send unreadable KYC documents before the application
        /// is declined. The bound is what makes the KYC loop end.
        const ALLOWED = 3;
        fn at_least_one(self) -> bool { self >= 1 }
        fn more_than_one(self) -> bool { self > 1 }
        fn one_fewer(self) -> Attempts { if self > 0 { self - 1 } else { self } }
        fn count(self) -> nat { self }
    }

    /// A loan, named by the application it was opened from. One application gives at most one
    /// loan because the loan's identifier is the application's: a second loan from the same
    /// application would need an identifier that is already taken.
    LoanId { application: ApplicationId }

    /// The SHA-256 digest of a Permanent Account Number, in two halves. The lender stores the
    /// digest and never the PAN itself, and still recognises the same PAN when it is given twice.
    PanDigest { high: DigestHalf, low: DigestHalf }

    /// What the lender offers: the principal it lends. This example charges no interest.
    Terms { principal: Paise }

    /// Everything ever debited to an account of the book, and everything ever credited to it.
    Turnover { debit: Total, credit: Total }

    /// An account of the book that the entries of a loan's events post to. The third account,
    /// capital, is moved only by an accountant's manual entry (`Adjustment`).
    Account {
        /// The lender's money in the bank.
        Cash,
        /// What borrowers owe the lender.
        LoansReceivable,
    }

    /// What an accountant's manual entry moves: the owners' money, between cash and capital.
    Adjustment {
        /// The owners pay money into the business.
        CapitalPaidIn,
        /// The owners take money out of the business.
        CapitalWithdrawn,
    }

    /// What the lender tells a person.
    Notice {
        ApplicationReceived,
        SendKycAgain,
        OfferMade,
        ApplicationDeclined,
        ApplicationExpired,
        LoanOpened,
        RepaymentReceived,
        LoanClosed,
    }
}

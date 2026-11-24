//! A borrower applies for a loan.

use crate::application::aggregate::{Application, ApplicationEvent, AwaitingKycApplication};
use crate::value_objects::{Attempts, Day, Days, Paise, PersonId};
use trustbelt_macros::command;

command! {
    /// A borrower asks for an amount. The most the lender lends on one application and how long
    /// the KYC provider has to answer are policy data the command carries.
    Apply { applicant: PersonId, asked: Paise, maximum: Paise, today: Day, wait: Days } creates Application;

    events {
        /// The borrower applies: the KYC provider is asked next, and must answer by `due`.
        Applied { applicant: PersonId, asked: Paise, due: Day }:
            NotApplied => AwaitingKyc { applicant, asked, attempts: Attempts::ALLOWED, due },
    }
    errors {
        /// An application asks for something.
        NothingAsked,
        /// An application asks for no more than the lender lends on one application.
        AboveMaximum,
    }

    decide {
        NotApplied =>
            if command.asked.is_nothing() { reject NothingAsked }
            else if command.asked > command.maximum { reject AboveMaximum }
            else { Applied { applicant: command.applicant, asked: command.asked, due: command.today.later_by(command.wait) } },
    }

    examples {
        let apply = Apply { applicant: PersonId(1), asked: Paise(5000000), maximum: Paise(50000000), today: Day(100), wait: Days(7) };

        Applied:             given NotApplied, when apply;
        reject NothingAsked: given NotApplied, when Apply { asked: Paise(0), ..apply };
        reject AboveMaximum: given NotApplied, when Apply { asked: Paise(60000000), ..apply };
    }
}

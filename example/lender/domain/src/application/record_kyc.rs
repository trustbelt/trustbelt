//! The KYC provider answers about the applicant's documents.

use crate::application::aggregate::{
    Application, ApplicationEvent, AwaitingKycApplication, DeclinedApplication, ScoringApplication,
};
use crate::facts::Kyc;
#[cfg(verus_only)]
use crate::value_objects::{Attempts, Paise, PersonId};
use crate::value_objects::{Day, Days};
use trustbelt_macros::command;

command! {
    /// The KYC provider's answer, and how long the next party, the bureau or the applicant, has to
    /// answer. Unreadable documents are asked for again while attempts remain, and declined on the
    /// last: this is the bounded loop of the process. A late answer, after the application moved
    /// on, changes nothing; an answer is never rejected.
    RecordKyc { answer: Kyc, today: Day, wait: Days } changes Application;

    events {
        /// The documents are verified: the bureau is asked next, and must answer by `due`.
        Verified { due: Day }:
            AwaitingKyc(application) => Scoring { applicant: application.applicant, asked: application.asked, due },
        /// The documents could not be read and attempts remain: the applicant is asked again by
        /// `due`, with one attempt fewer.
        AskedAgain { due: Day }:
            AwaitingKyc(application) => AwaitingKyc {
                applicant: application.applicant, asked: application.asked, attempts: application.attempts.one_fewer(), due,
            },
        /// The documents could not be read on the last attempt: the application is declined.
        DeclinedOnLastAttempt:
            AwaitingKyc(application) => Declined { applicant: application.applicant, asked: application.asked },
        /// The documents do not match the applicant: the application is declined.
        DeclinedForMismatch:
            AwaitingKyc(application) => Declined { applicant: application.applicant, asked: application.asked },
    }
    errors: none,

    decide {
        AwaitingKyc(application) => match command.answer {
            Kyc::Verified => Verified { due: command.today.later_by(command.wait) },
            Kyc::Unreadable =>
                if application.attempts.more_than_one() { AskedAgain { due: command.today.later_by(command.wait) } }
                else { DeclinedOnLastAttempt },
            Kyc::Mismatch => DeclinedForMismatch,
        },
        Scoring | AwaitingDecision | Offered | Accepted | Declined | Expired => nothing,
    }

    examples {
        let awaiting = AwaitingKyc { applicant: PersonId(1), asked: Paise(5000000), attempts: Attempts(3), due: Day(107) };
        let unreadable = RecordKyc { answer: Kyc::Unreadable, today: Day(101), wait: Days(2) };

        Verified:              given awaiting, when RecordKyc { answer: Kyc::Verified, ..unreadable };
        AskedAgain:            given awaiting, when unreadable;
        DeclinedOnLastAttempt: given AwaitingKyc { attempts: Attempts(1), ..awaiting }, when unreadable;
        DeclinedForMismatch:   given awaiting, when RecordKyc { answer: Kyc::Mismatch, ..unreadable };
    }
}

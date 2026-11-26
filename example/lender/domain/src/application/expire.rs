//! The clock wakes an application on its due day.

use crate::application::aggregate::{Application, ApplicationEvent, ExpiredApplication};
#[cfg(verus_only)]
use crate::application::aggregate::{
    AwaitingDecisionApplication, AwaitingKycApplication, OfferedApplication, ScoringApplication,
};
use crate::value_objects::Day;
#[cfg(verus_only)]
use crate::value_objects::{Attempts, Paise, PersonId, Terms};
use trustbelt_macros::command;

command! {
    /// The clock's wake-up. An application still waiting on its due day, or later, expires, so
    /// nobody waits for ever: not the applicant for an answer, and not the lender for an offer to
    /// be accepted. A wake-up that comes before the due day, or after the application moved on,
    /// changes nothing; a wake-up is never rejected.
    Expire { today: Day } changes Application;

    events {
        /// The party the application waited for did not answer before its due day: the KYC
        /// provider, the bureau, an underwriter, or the applicant with an offer.
        Expired: AwaitingKyc(application) | Scoring(application) | AwaitingDecision(application) | Offered(application) =>
            Expired { applicant: application.applicant, asked: application.asked },
    }
    errors: none,

    decide {
        AwaitingKyc(application) | Scoring(application) | AwaitingDecision(application) | Offered(application) =>
            if command.today >= application.due { Expired } else { nothing },
        Accepted | Declined | Expired => nothing,
    }

    examples {
        let expire = Expire { today: Day(107) };

        Expired: given AwaitingKyc { applicant: PersonId(1), asked: Paise(5000000), attempts: Attempts(3), due: Day(107) }, when expire;
        Expired: given Scoring { applicant: PersonId(1), asked: Paise(5000000), due: Day(107) }, when expire;
        Expired: given AwaitingDecision { applicant: PersonId(1), asked: Paise(5000000), due: Day(107) }, when expire;
        Expired: given Offered { applicant: PersonId(1), asked: Paise(5000000), terms: Terms { principal: Paise(5000000) }, due: Day(107) },
                 when expire;
    }
}

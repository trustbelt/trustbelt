//! An underwriter decides an application the score did not settle.

use crate::application::aggregate::{
    Application, ApplicationEvent, DeclinedApplication, OfferedApplication,
};
#[cfg(verus_only)]
use crate::application::aggregate::{AwaitingDecisionApplication, ScoringApplication};
use crate::facts::Decision;
use crate::value_objects::{Day, Days, StaffId, Terms};
#[cfg(verus_only)]
use crate::value_objects::{Paise, PersonId};
use trustbelt_macros::command;

command! {
    /// An underwriter's decision, and how long the applicant has to accept an offer. `by` is the
    /// underwriter who decides, whom the permit holds to the actor who sends it, and whom the
    /// decision records.
    Decide { by: StaffId, decision: Decision, today: Day, wait: Days } changes Application;

    events {
        /// The underwriter `by` approves: what was asked is offered, until `due`.
        Approved { by: StaffId, due: Day }:
            AwaitingDecision(application) => Offered {
                applicant: application.applicant, asked: application.asked, terms: Terms { principal: application.asked }, due,
            },
        /// The underwriter `by` declines the application.
        Declined { by: StaffId }:
            AwaitingDecision(application) => Declined { applicant: application.applicant, asked: application.asked },
    }
    errors {
        /// Only an application that waits for a decision is decided.
        NotAwaitingDecision,
    }

    decide {
        AwaitingDecision => match command.decision {
            Decision::Approve => Approved { by: command.by, due: command.today.later_by(command.wait) },
            Decision::Decline => Declined { by: command.by },
        },
        AwaitingKyc | Scoring | Offered | Accepted | Declined | Expired => reject NotAwaitingDecision,
    }

    examples {
        let approve = Decide { by: StaffId(7), decision: Decision::Approve, today: Day(104), wait: Days(7) };

        Approved:                   given AwaitingDecision { applicant: PersonId(1), asked: Paise(5000000), due: Day(107) }, when approve;
        Declined:                   given AwaitingDecision { applicant: PersonId(1), asked: Paise(5000000), due: Day(107) },
                                    when Decide { decision: Decision::Decline, ..approve };
        reject NotAwaitingDecision: given Scoring { applicant: PersonId(1), asked: Paise(5000000), due: Day(107) }, when approve;
    }
}

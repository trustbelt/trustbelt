//! The credit bureau answers with the applicant's score, or that it knows nothing of them.

#[cfg(verus_only)]
use crate::application::aggregate::ScoringApplication;
use crate::application::aggregate::{
    Application, ApplicationEvent, AwaitingDecisionApplication, DeclinedApplication,
    OfferedApplication,
};
use crate::facts::Bureau;
use crate::value_objects::{Day, Days, Score, Terms};
#[cfg(verus_only)]
use crate::value_objects::{Paise, PersonId};
use trustbelt_macros::command;

command! {
    /// The bureau's answer, with the thresholds the lender's credit policy sets today: from
    /// `offer_from` up the lender offers at once, from `refer_from` up an underwriter decides. A
    /// good score gets an offer of what was asked, a middling one or none at all goes to an
    /// underwriter, and a poor one is declined. A late answer changes nothing; an answer is never
    /// rejected.
    RecordScore { answer: Bureau, offer_from: Score, refer_from: Score, today: Day, wait: Days } changes Application;

    events {
        /// A good score: what was asked is offered at once, until `due`.
        OfferedForGoodScore { due: Day }:
            Scoring(application) => Offered {
                applicant: application.applicant, asked: application.asked, terms: Terms { principal: application.asked }, due,
            },
        /// A middling score: an underwriter decides, by `due`.
        ReferredForMiddlingScore { due: Day }:
            Scoring(application) => AwaitingDecision { applicant: application.applicant, asked: application.asked, due },
        /// The bureau holds no record of the applicant: an underwriter decides, by `due`.
        ReferredForNoRecord { due: Day }:
            Scoring(application) => AwaitingDecision { applicant: application.applicant, asked: application.asked, due },
        /// A poor score: the application is declined.
        DeclinedForPoorScore:
            Scoring(application) => Declined { applicant: application.applicant, asked: application.asked },
    }
    errors: none,

    decide {
        Scoring => match command.answer {
            Bureau::Scored { score } =>
                if score >= command.offer_from { OfferedForGoodScore { due: command.today.later_by(command.wait) } }
                else if score >= command.refer_from { ReferredForMiddlingScore { due: command.today.later_by(command.wait) } }
                else { DeclinedForPoorScore },
            Bureau::NoRecord => ReferredForNoRecord { due: command.today.later_by(command.wait) },
        },
        AwaitingKyc | AwaitingDecision | Offered | Accepted | Declined | Expired => nothing,
    }

    examples {
        let scoring = Scoring { applicant: PersonId(1), asked: Paise(5000000), due: Day(103) };
        let no_record = RecordScore { answer: Bureau::NoRecord, offer_from: Score(750), refer_from: Score(650),
                                      today: Day(102), wait: Days(5) };

        OfferedForGoodScore:      given scoring, when RecordScore { answer: Bureau::Scored { score: Score(800) }, ..no_record };
        ReferredForMiddlingScore: given scoring, when RecordScore { answer: Bureau::Scored { score: Score(700) }, ..no_record };
        ReferredForNoRecord:      given scoring, when no_record;
        DeclinedForPoorScore:     given scoring, when RecordScore { answer: Bureau::Scored { score: Score(500) }, ..no_record };
    }
}

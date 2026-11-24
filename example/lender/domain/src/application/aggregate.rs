//! An application, at whichever state it stands.

use crate::application::accept_offer::{AcceptOffer, AcceptOfferEvent};
use crate::application::apply::{Apply, ApplyEvent};
use crate::application::decide::{Decide, DecideEvent};
use crate::application::expire::{Expire, ExpireEvent};
use crate::application::record_kyc::{RecordKyc, RecordKycEvent};
use crate::application::record_score::{RecordScore, RecordScoreEvent};
use crate::value_objects::{Attempts, Day, Paise, PersonId, Terms};
use trustbelt_macros::aggregate;

aggregate! {
    /// An application. Each state holds what the application has there: who applied and what
    /// they asked once they applied, the attempts while it waits for KYC, a due day while it waits
    /// for someone, the terms once an offer is made. An application declined or expired still
    /// holds who applied and what they asked, so that a fact about the applicant can be checked
    /// wherever the application has one.
    Application {
        /// Nobody applied yet: the aggregate before the first event.
        NotApplied,
        /// Waiting for the KYC provider to check the applicant's documents until `due`. It asks
        /// for some money, or the lender would open a loan of nothing, and has an attempt left,
        /// or it could never be verified.
        AwaitingKyc { applicant: PersonId, asked: Paise, attempts: Attempts, due: Day }
            invariant asked.positive() && attempts.at_least_one()
            // An application with no attempt left that still waits for KYC.
            refuses { applicant: PersonId(1), asked: Paise(100), attempts: Attempts(0), due: Day(10) },
        /// Waiting for the credit bureau's answer until `due`.
        Scoring { applicant: PersonId, asked: Paise, due: Day }
            invariant asked.positive()
            refuses { applicant: PersonId(1), asked: Paise(0), due: Day(10) },
        /// Waiting for an underwriter until `due`, because the score did not settle it.
        AwaitingDecision { applicant: PersonId, asked: Paise, due: Day }
            invariant asked.positive()
            refuses { applicant: PersonId(1), asked: Paise(0), due: Day(10) },
        /// An offer of `terms` waits for the applicant until `due`. An offer lends what was asked,
        /// so a loan opened from it lends what the applicant asked for and nothing else.
        Offered { applicant: PersonId, asked: Paise, terms: Terms, due: Day }
            invariant asked.positive() && terms.principal == asked
            // An offer that lends more than was asked.
            refuses { applicant: PersonId(1), asked: Paise(100), terms: Terms { principal: Paise(200) }, due: Day(10) },
        /// The applicant accepted the offer of `terms`, which lends some money. A loan may be
        /// opened from it.
        Accepted { applicant: PersonId, terms: Terms }
            invariant terms.principal.positive()
            refuses { applicant: PersonId(1), terms: Terms { principal: Paise(0) } },
        /// Declined: it still holds who applied and what they asked.
        Declined { applicant: PersonId, asked: Paise }
            invariant asked.positive()
            refuses { applicant: PersonId(1), asked: Paise(0) },
        /// A waiting state passed its due day.
        Expired { applicant: PersonId, asked: Paise }
            invariant asked.positive()
            refuses { applicant: PersonId(1), asked: Paise(0) },
    }
    handles: Apply, RecordKyc, RecordScore, Decide, AcceptOffer, Expire,
    initial: NotApplied,
    // An application in a terminal state stays exactly as it ended, every field kept. A loan
    // relies on its application staying accepted with the same terms.
    terminal: Accepted | Declined | Expired,
    steps left {
        // Each state is further from the end than every state it can move to, and waiting for KYC
        // counts the attempts left, so the KYC loop is bounded.
        NotApplied => Attempts::ALLOWED.count() + 4,
        AwaitingKyc(application) => application.attempts.count() + 3,
        Scoring => 3,
        AwaitingDecision => 2,
        Offered => 1,
    }
    may become {
        // Once applied for, an application keeps its applicant and the amount asked, and never
        // returns to "not applied" or to a state it left; otherwise an offer could be made to one
        // person and accepted by another.
        NotApplied => itself | AwaitingKyc | Scoring | AwaitingDecision | Offered | Accepted | Declined | Expired,
        AwaitingKyc(before) | Scoring(before) | AwaitingDecision(before) => itself(after):
            after.applicant == before.applicant && after.asked == before.asked,
        AwaitingKyc(before) => Scoring(after):
            after.applicant == before.applicant && after.asked == before.asked,
        AwaitingKyc(before) | Scoring(before) => AwaitingDecision(after):
            after.applicant == before.applicant && after.asked == before.asked,
        AwaitingKyc(before) | Scoring(before) | AwaitingDecision(before) => Offered(after):
            after.applicant == before.applicant && after.asked == before.asked,
        AwaitingKyc(before) | Scoring(before) | AwaitingDecision(before) => Accepted(after):
            after.applicant == before.applicant,
        AwaitingKyc(before) | Scoring(before) | AwaitingDecision(before) | Offered(before) => Declined(after):
            after.applicant == before.applicant && after.asked == before.asked,
        AwaitingKyc(before) | Scoring(before) | AwaitingDecision(before) | Offered(before) => Expired(after):
            after.applicant == before.applicant && after.asked == before.asked,
        // An offer keeps its terms and is accepted on them, so a loan lends what was offered, and
        // an application with an offer never returns to waiting for an answer.
        Offered(before) => itself(after):
            after.applicant == before.applicant && after.asked == before.asked && after.terms == before.terms,
        Offered(before) => Accepted(after):
            after.applicant == before.applicant && after.terms == before.terms,
    }
}

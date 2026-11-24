//! What external systems answer, and the facts a command carries about the rest of the bounded
//! context.
//!
//! A decider sees one aggregate. Anything else it must know arrives here, as a value: the answer
//! of the KYC provider or the credit bureau, and facts about other aggregates, which the bounded
//! context states (`facts:` of an external command) and the unit of work checks against what it
//! read before any step. Only a command that starts a chain carries a fact; the commands a
//! reaction issues carry none. Who acts is the actor, who carries the person
//! (`Borrower(PersonId)` in the context's `actors`), and the command names the same person.

use crate::value_objects::Score;
use trustbelt_macros::value_objects;

value_objects! {
    /// The KYC provider's answer about the applicant's documents.
    Kyc {
        /// The documents are readable and match the applicant.
        Verified,
        /// The documents cannot be read; the applicant may send them again.
        Unreadable,
        /// The documents belong to someone else, or do not match the PAN.
        Mismatch,
    }

    /// The credit bureau's answer about the applicant.
    Bureau {
        Scored { score: Score },
        /// The bureau knows nothing of the applicant, which is common for a first loan.
        NoRecord,
    }

    /// Fact: whether a PAN is already registered to someone.
    PanUse { Free, Taken }

    /// Fact: whether the applicant already has an open loan.
    OpenLoans { HasNone, HasOne }

    /// Fact: whether the book can take the entry a command's chain posts, or a turnover would pass
    /// the largest total it holds.
    BookRoom { HasRoom, Full }

    /// An underwriter's decision on an application the score did not settle.
    Decision { Approve, Decline }
}

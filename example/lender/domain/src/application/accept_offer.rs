//! The applicant accepts the offer they were made.

use crate::application::aggregate::{AcceptedApplication, Application, ApplicationEvent};
#[cfg(verus_only)]
use crate::application::aggregate::{DeclinedApplication, OfferedApplication};
use crate::facts::{BookRoom, OpenLoans};
#[cfg(verus_only)]
use crate::value_objects::Paise;
use crate::value_objects::{Day, PersonId, Terms};
use trustbelt_macros::command;

command! {
    /// The applicant accepts the offer. This command starts the chain that opens the loan and posts
    /// it, so it carries the two facts the chain needs about the rest of the bounded context:
    /// whether the applicant already has an open loan, which the unit of work checks against every
    /// loan, and whether the book has room for the loan's entry, which it checks against the book.
    AcceptOffer { by: PersonId, today: Day, open_loans: OpenLoans from facts, room: BookRoom from facts } changes Application;

    events {
        /// The applicant accepts the offer: `borrower` borrows on `terms`, which is what they
        /// asked for, and a loan follows at once.
        Accepted { borrower: PersonId, terms: Terms }:
            Offered(application) => Accepted { applicant: application.applicant, terms: application.terms },
    }
    errors {
        /// Only an open offer is accepted; this is decided first.
        NoOpenOffer,
        /// Only the person the offer was made to accepts it: the borrower signs for the loan, so
        /// nobody else may sign.
        NotTheApplicant,
        /// An offer is accepted only until its due day: an old offer may no longer match the
        /// lender's policy.
        OfferPastDue,
        /// The lender lends one person one loan at a time.
        HasOpenLoan,
        /// The book cannot take the loan's entry: a turnover would pass the largest total. It is
        /// rare, and an accountant must hear of it, since no loan is lent until the book has room.
        BookFull,
    }

    decide {
        Offered(application) =>
            if command.by != application.applicant { reject NotTheApplicant }
            else if command.today > application.due { reject OfferPastDue }
            else if command.open_loans == OpenLoans::HasOne { reject HasOpenLoan }
            else if command.room == BookRoom::Full { reject BookFull }
            else { Accepted { borrower: application.applicant, terms: application.terms } },
        AwaitingKyc | Scoring | AwaitingDecision | Accepted | Declined | Expired => reject NoOpenOffer,
    }

    examples {
        let offered = Offered { applicant: PersonId(1), asked: Paise(5000000), terms: Terms { principal: Paise(5000000) }, due: Day(110) };
        let accept = AcceptOffer { by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom };

        Accepted:               given offered, when accept;
        reject NoOpenOffer:     given Declined { applicant: PersonId(1), asked: Paise(5000000) }, when accept;
        reject NotTheApplicant: given offered, when AcceptOffer { by: PersonId(2), ..accept };
        reject OfferPastDue:    given offered, when AcceptOffer { today: Day(111), ..accept };
        reject HasOpenLoan:     given offered, when AcceptOffer { open_loans: OpenLoans::HasOne, ..accept };
        reject BookFull:        given offered, when AcceptOffer { room: BookRoom::Full, ..accept };
    }
}

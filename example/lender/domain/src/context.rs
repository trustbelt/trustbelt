//! The whole lender: its tables, its actors and its named invariants. Its commands, what it asks
//! of the outside, what its states wait for and the policy of each event are written in parts,
//! each beside its aggregate: `crate::person`, `crate::application::context`,
//! `crate::loan::context` and `crate::ledger`; the proof by hand of a command its part names stands
//! in that part's file. A part's text is read here, so every name it uses is imported in this file.

use crate::application::accept_offer::{AcceptOffer, AcceptOfferEvent};
#[cfg(verus_only)]
use crate::application::aggregate::AcceptedApplication;
use crate::application::aggregate::{Application, ApplicationEvent};
use crate::application::apply::{Apply, ApplyEvent};
#[cfg(verus_only)]
use crate::application::context::lemma_accepting_an_offer_keeps_the_invariants;
use crate::application::decide::{Decide, DecideEvent};
use crate::application::expire::{Expire, ExpireEvent};
use crate::application::record_kyc::{RecordKyc, RecordKycEvent};
use crate::application::record_score::{RecordScore, RecordScoreEvent};
use crate::facts::{BookRoom, OpenLoans, PanUse};
#[cfg(verus_only)]
use crate::invariants::{open_borrower, outstanding_of, pan_of, receivable_balance, was_accepted};
use crate::ledger::{Adjust, AdjustEvent, Book, BookEvent, Post, PostEvent};
#[cfg(verus_only)]
use crate::loan::aggregate::OutstandingLoan;
use crate::loan::aggregate::{Loan, LoanEvent};
#[cfg(verus_only)]
use crate::loan::context::lemma_repaying_keeps_the_invariants;
use crate::loan::open::{OpenLoan, OpenLoanEvent};
use crate::loan::repay::{Repay, RepayEvent};
#[cfg(verus_only)]
use crate::person::RegisteredPerson;
use crate::person::{Person, PersonEvent, Register, RegisterEvent};
#[cfg(verus_only)]
use crate::scenarios::{
    a_good_score_makes_an_offer, a_repayment_posts_to_the_book_in_the_same_command,
    accepting_an_offer_opens_the_loan_and_posts_it_in_the_same_unit_of_work,
    an_accountant_enters_capital_paid_in, an_application_the_kyc_provider_did_not_answer_expires,
    an_underwriter_approves_a_referred_application, applying_asks_the_kyc_provider,
    registering_records_the_person, verified_documents_ask_the_bureau,
};
use crate::value_objects::{Account, ApplicationId, Day, LoanId, Notice, Paise, PersonId, StaffId};
#[cfg(verus_only)]
use crate::value_objects::{DigestHalf, PanDigest, Terms};
#[cfg(verus_only)]
use trustbelt_domain::context::lemma_sum_along_one;
use trustbelt_macros::bounded_context;
use vstd::prelude::*;

bounded_context! {
    /// The whole lender: every person, application and loan by identifier, the list of the loans
    /// in the order they were opened, and the book.
    Lender {
        people:       Person by PersonId,
        applications: Application by ApplicationId,
        /// A loan is stored under the identifier of the application it was opened from. The list
        /// is bookkeeping for the invariants, not an aggregate of the bounded context: it gives the
        /// loans an order to add them up in.
        loans:        Loan by LoanId, listed in opened,
        book:         Book,
    }

    // The commands of the lender, what it asks of the outside, what its states wait for and the
    // policies of their events are written in parts, each beside its aggregate, and read after this
    // block in this order.
    parts:
        crate::person::people,
        crate::application::context::applications,
        crate::loan::context::loans,
        crate::ledger::book,

    actors {
        /// A signed-in borrower, acting for themself: the person they are signed in as.
        Borrower(PersonId),
        /// A signed-in underwriter of the lender: the member of staff they are signed in as.
        Underwriter(StaffId),
        /// A signed-in accountant of the lender: the member of staff they are signed in as.
        Accountant(StaffId),
        /// The lender's own system: a registration, a timer, or an external system's answer. A
        /// reaction is no actor: the commands it issues are permitted to nobody.
        System,
    }

    invariants {
        /// No two registered people share a PAN digest. A PAN is the tax identity of one person;
        /// two records with the same PAN would let one person escape the limit of one open loan.
        one_person_per_pan: forall |a: PersonId, b: PersonId|
            #![trigger people.has(a), people.has(b)]
            people.has(a) && people.has(b) && pan_of(people.at(a)) is Some
                && pan_of(people.at(a)) == pan_of(people.at(b)) ==> a == b
            // Two people registered with one PAN.
            refuses {
                people: {
                    PersonId(1) => Person::Registered { pan: PanDigest { high: DigestHalf(1), low: DigestHalf(2) } },
                    PersonId(2) => Person::Registered { pan: PanDigest { high: DigestHalf(1), low: DigestHalf(2) } },
                },
                rest: empty,
            },
        /// A person has at most one open loan. The lender's credit policy limits how much one
        /// person owes it, and the limit is one loan at a time.
        one_open_loan_per_person: forall |a: LoanId, b: LoanId|
            #![trigger loans.has(a), loans.has(b)]
            loans.has(a) && loans.has(b) && open_borrower(loans.at(a)) is Some
                && open_borrower(loans.at(a)) == open_borrower(loans.at(b)) ==> a == b
            // One person with two open loans.
            refuses {
                loans: {
                    LoanId { application: ApplicationId(1) } =>
                        Loan::Outstanding { borrower: PersonId(1), principal: Paise(100), outstanding: Paise(100) },
                    LoanId { application: ApplicationId(2) } =>
                        Loan::Outstanding { borrower: PersonId(1), principal: Paise(100), outstanding: Paise(100) },
                },
                opened: [LoanId { application: ApplicationId(1) }, LoanId { application: ApplicationId(2) }],
                rest: empty,
            },
        /// Every loan came from an application that its borrower accepted, with an offer of
        /// exactly its principal. The lender lends nothing that a person did not apply for, pass
        /// the checks for, and sign. One application gives at most one loan, because a loan is
        /// stored under its application's identifier.
        every_loan_was_accepted: forall |loan: LoanId| #![trigger loans.has(loan)]
            loans.has(loan) ==> was_accepted(applications, loan, loans.at(loan))
            // A loan with no application behind it.
            refuses {
                loans: {
                    LoanId { application: ApplicationId(1) } =>
                        Loan::Outstanding { borrower: PersonId(1), principal: Paise(100), outstanding: Paise(100) },
                },
                opened: [LoanId { application: ApplicationId(1) }],
                rest: empty,
            },
        /// What the book says borrowers owe is what the loans say they owe. A difference means
        /// money lent or repaid without its entry, or an entry without the loan it belongs to; an
        /// auditor checks this first. It is broken inside a command, between the step that opens or
        /// repays a loan and the step that posts its entry; it holds again once the whole chain is
        /// carried out, and that is where it is proved. A closed loan owes nothing, by the
        /// invariant of its state, so this invariant counts nothing for it.
        receivable_matches_loans: receivable_balance(book) == outstanding_of(loans, opened)
            // A loan lent without its entry: an accepted application, the open loan of 100 paise
            // it gave, listed in `opened`, and a book that shows nothing.
            refuses {
                applications: {
                    ApplicationId(1) => Application::Accepted { applicant: PersonId(1), terms: Terms { principal: Paise(100) } },
                },
                loans: {
                    LoanId { application: ApplicationId(1) } =>
                        Loan::Outstanding { borrower: PersonId(1), principal: Paise(100), outstanding: Paise(100) },
                },
                opened: [LoanId { application: ApplicationId(1) }],
                rest: empty,
            },
    }
}

verus! {

// A context written out with one loan in `opened`, as the one `receivable_matches_loans` refuses
// is, is read with this: a list of one loan adds up to what it owes.
broadcast use lemma_sum_along_one;

} // verus!

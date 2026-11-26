//! The part of the bounded context that holds what the lender does with an application: its
//! commands, each with who sends it and the scenario that shows it, what it asks of the outside,
//! what each of its states waits for and the policy of each of its events; and, in `verus!`, the
//! proof by hand of `AcceptOffer`, the one command of the part that issues a command at once. The
//! names its blocks use are imported where the context is declared, in `crate::context`, which
//! reads this part after `crate::person::people`.

#[cfg(verus_only)]
use crate::application::accept_offer::{AcceptOffer, AcceptOfferEvent};
#[cfg(verus_only)]
use crate::application::aggregate::{AcceptedApplication, Application, ApplicationEvent};
#[cfg(verus_only)]
use crate::context::{
    DomainEvent, External, Internal, Lender, Request, group_context, receivable_matches_loans,
};
#[cfg(verus_only)]
use crate::facts::BookRoom;
#[cfg(verus_only)]
use crate::invariants::{open_borrower, owed, receivable_balance, was_accepted};
#[cfg(verus_only)]
use crate::ledger::Post;
#[cfg(verus_only)]
use crate::loan::aggregate::{Loan, LoanEvent, OutstandingLoan};
#[cfg(verus_only)]
use crate::loan::open::{OpenLoan, OpenLoanEvent};
#[cfg(verus_only)]
use crate::value_objects::{Account, ApplicationId, LoanId};
#[cfg(verus_only)]
use trustbelt_domain::context::{
    BoundedContext, Routed, carried, lemma_created_in, lemma_handled_in, lemma_one_command_follows,
    lemma_quiet_command, lemma_sum_along_created,
};
#[cfg(verus_only)]
use trustbelt_domain::policy::Then;
use trustbelt_macros::bounded_context;
use vstd::prelude::*;

bounded_context! {
    /// What the lender does with an application: a borrower applies, the KYC provider and the credit
    /// bureau answer, an underwriter decides what the score did not settle, the borrower accepts the
    /// offer, and the clock expires what waits too long.
    part applications of Lender;

    commands {
        external Apply(id) creates applications, sent by Borrower(command.applicant), facts: none,
            shown by applying_asks_the_kyc_provider;
        external RecordKyc(id) on applications, sent by System, facts: none,
            shown by verified_documents_ask_the_bureau;
        external RecordScore(id) on applications, sent by System, facts: none,
            shown by a_good_score_makes_an_offer;
        external Decide(id) on applications, sent by Underwriter(command.by), facts: none,
            shown by an_underwriter_approves_a_referred_application;
        /// Whether the applicant has a loan open, and whether the book has room for the loan's
        /// entry, as the command says: the fact reads the application by its key and, for its
        /// applicant, walks every loan, so wherever the application has an applicant, the first is
        /// checked, and where nobody applied there is no loan of theirs; where it holds an offer,
        /// the second is checked against the book, for the principal offered, on the two sides the
        /// loan's entry posts to, and where it holds none the chain posts nothing, which the book
        /// has room for.
        external AcceptOffer(id) on applications, sent by Borrower(command.by),
            facts: ((command.open_loans == OpenLoans::HasOne) == match applications.get(id) {
                Some(AwaitingKyc(application)) | Some(Scoring(application)) | Some(AwaitingDecision(application))
                | Some(Offered(application)) | Some(Accepted(application)) | Some(Declined(application))
                | Some(Expired(application)) =>
                    loans.any(|loan| match loan {
                        Outstanding(open) => open.borrower == application.applicant,
                        NotOpened | Closed => false,
                    }),
                // Nobody applied: there is no applicant to ask about, and the command is rejected.
                Some(NotApplied) | None => false,
            })
                && ((command.room == BookRoom::HasRoom) == match applications.get(id) {
                    Some(Offered(application)) =>
                        book.receivable.debit.can_add(application.terms.principal)
                            && book.cash.credit.can_add(application.terms.principal),
                    Some(NotApplied) | Some(AwaitingKyc) | Some(Scoring) | Some(AwaitingDecision)
                    | Some(Accepted) | Some(Declined) | Some(Expired) | None => true,
                }),
            proved by lemma_accepting_an_offer_keeps_the_invariants,
            shown by accepting_an_offer_opens_the_loan_and_posts_it_in_the_same_unit_of_work;
        external Expire(id) on applications, sent by System, facts: none,
            shown by an_application_the_kyc_provider_did_not_answer_expires;
    }

    requests {
        /// Ask the KYC provider to check the applicant's documents.
        AskKyc(ApplicationId), answered by RecordKyc;
        /// Ask the credit bureau for the applicant's score.
        AskBureau(ApplicationId), answered by RecordScore;
        /// Put the application in an underwriter's queue.
        AskUnderwriter(ApplicationId), answered by Decide;
        /// Wake the application on this day, its due day: it expires then if it still waits.
        WakeOn(ApplicationId, Day), answered by Expire;
        /// Tell the applicant of an application.
        TellApplicant(ApplicationId, Notice), answered by AcceptOffer;
    }

    // What an application waits for in each state that waits, and what brings the answer: the
    // party it waits for is asked, and the clock is asked to wake it on its due day, so no
    // application waits for ever.
    waiting {
        Application(id) {
            /// The application waits for the KYC provider until this day.
            AwaitingKyc(application) => AwaitingKyc(id: ApplicationId, application.due: Day),
                asked by AskKyc(id), WakeOn(id, application.due);
            /// The application waits for the credit bureau's score until this day.
            Scoring(application) => Scoring(id: ApplicationId, application.due: Day),
                asked by AskBureau(id), WakeOn(id, application.due);
            /// The application waits for an underwriter's decision until this day.
            AwaitingDecision(application) => AwaitingDecision(id: ApplicationId, application.due: Day),
                asked by AskUnderwriter(id), WakeOn(id, application.due);
            /// An offer waits for the applicant, who was told of it, until this day.
            Offered(application) => Offered(id: ApplicationId, application.due: Day),
                asked by TellApplicant(id, Notice::OfferMade), WakeOn(id, application.due);
        }
    }

    policies {
        Application(id) {
            Apply::Applied { due } =>
                outside TellApplicant(id, Notice::ApplicationReceived),
                outside AskKyc(id),
                outside WakeOn(id, due);
            RecordKyc::Verified { due } => outside AskBureau(id), outside WakeOn(id, due);
            RecordKyc::AskedAgain { due } =>
                outside TellApplicant(id, Notice::SendKycAgain),
                outside AskKyc(id),
                outside WakeOn(id, due);
            RecordKyc::DeclinedOnLastAttempt => outside TellApplicant(id, Notice::ApplicationDeclined);
            RecordKyc::DeclinedForMismatch => outside TellApplicant(id, Notice::ApplicationDeclined);
            RecordScore::OfferedForGoodScore { due } =>
                outside TellApplicant(id, Notice::OfferMade),
                outside WakeOn(id, due);
            RecordScore::ReferredForMiddlingScore { due } => outside AskUnderwriter(id), outside WakeOn(id, due);
            RecordScore::ReferredForNoRecord { due } => outside AskUnderwriter(id), outside WakeOn(id, due);
            RecordScore::DeclinedForPoorScore => outside TellApplicant(id, Notice::ApplicationDeclined);
            Decide::Approved { due } =>
                outside TellApplicant(id, Notice::OfferMade),
                outside WakeOn(id, due);
            Decide::Declined => outside TellApplicant(id, Notice::ApplicationDeclined);
            // An accepted offer opens its loan at once, stored under the application's identifier.
            AcceptOffer::Accepted { borrower, terms } =>
                now OpenLoan(LoanId { application: id }) { borrower, principal: terms.principal };
            Expire::Expired => outside TellApplicant(id, Notice::ApplicationExpired);
        }
    }
}

verus! {

/// Accepting an offer keeps the invariants, once its whole chain is carried out: the acceptance,
/// the loan it opens, and the entry that loan posts.
///
/// The proof walks the chain from the last command back to the first. Between the opening and
/// the posting the book does not match the loans, which the proof states; after the posting it
/// does again. The fact the acceptance carries says the borrower has no other open loan, and no
/// loan is stored under the application yet, because a loan's application is in a terminal state
/// and this one still had an open offer.
pub proof fn lemma_accepting_an_offer_keeps_the_invariants(
    lender: Lender,
    id: ApplicationId,
    command: AcceptOffer,
)
    requires
        lender.sound(),
        lender.truthful(&External::AcceptOffer(id, command)),
    ensures
        carried(lender, Routed::External(External::AcceptOffer(id, command))) matches Ok(done)
            ==> done.context.sound(),
        lender.step(Routed::External(External::AcceptOffer(id, command))) is Ok ==> carried(
            lender,
            Routed::External(External::AcceptOffer(id, command)),
        ) is Ok,
{
    // The arms of `step` of the commands of this chain alone are read.
    hide(<Lender as BoundedContext>::step);
    broadcast use group_context;

    let routed = Routed::<External, Internal>::External(External::AcceptOffer(id, command));
    lemma_handled_in::<ApplicationId, AcceptOffer, DomainEvent>(lender.applications, id, command);
    if let Ok(accepted) = lender.step(routed) {
        if !(lender.applications[id] is Offered) {
            // An application in any other state is turned away, or, where the decision gives
            // nothing, stays as it is: nothing happens, and the context is the one it was.
            lemma_quiet_command::<Lender>(lender, routed);
            assert(accepted.0.applications =~= lender.applications);
            assert(accepted.0 == lender);
        } else {
            let offered = lender.applications[id]->Offered_0;
            let borrower = offered.applicant;
            let terms = offered.terms;
            let principal = terms.principal;
            let loan = LoanId { application: id };
            let opening = OpenLoan { borrower, principal };
            let open = Internal::OpenLoan(loan, opening);
            assert(accepted.1 == Some(
                DomainEvent::Application(
                    id,
                    ApplicationEvent::AcceptOffer(AcceptOfferEvent::Accepted { borrower, terms }),
                ),
            ));
            assert(Lender::reaction(accepted.1->Some_0) =~= seq![
                Then::<Internal, External, Request>::Now(open),
            ]);
            assert(accepted.0.applications[id] == Application::Accepted(
                AcceptedApplication { applicant: borrower, terms },
            ));
            if lender.loans.contains_key(loan) {
                assert(was_accepted(lender.applications, loan, lender.loans[loan]));
            }
            lemma_created_in::<LoanId, OpenLoan, DomainEvent>(accepted.0.loans, loan, opening);
            if let Ok(opened) = accepted.0.step(Routed::Internal(open)) {
                let new_loan = Loan::Outstanding(
                    OutstandingLoan { borrower, principal, outstanding: principal },
                );
                assert(opened.0.loans[loan] == new_loan);
                let post = Internal::Post(
                    Post {
                        debit: Account::LoansReceivable,
                        credit: Account::Cash,
                        amount: principal,
                    },
                );
                assert(opened.1 == Some(
                    DomainEvent::Loan(
                        loan,
                        LoanEvent::OpenLoan(OpenLoanEvent::Opened { borrower, principal }),
                    ),
                ));
                assert(Lender::reaction(opened.1->Some_0)[0] == Then::<
                    Internal,
                    External,
                    Request,
                >::Now(post));
                // The new loan comes last in `opened`, and adds what it owes to the sum along it.
                lemma_sum_along_created(
                    lender.loans,
                    lender.opened,
                    loan,
                    new_loan,
                    |loan: Loan| owed(loan),
                );
                // Between the two steps the loan owes its principal and the book does not know it
                // yet: the invariant is broken here, inside the command.
                assert(!receivable_matches_loans(opened.0));
                lemma_quiet_command::<Lender>(opened.0, Routed::Internal(post));
                // The acceptance was not rejected as `BookFull`, so the fact says the book, which
                // neither step touched, has room for the loan's entry: the posting is carried out.
                assert(command.room == BookRoom::HasRoom);
                assert(opened.0.step(Routed::Internal(post)) is Ok);
                if let Ok(posted) = opened.0.step(Routed::Internal(post)) {
                    let after = posted.0;
                    assert(after.people == lender.people);
                    assert(after.loans == lender.loans.insert(loan, new_loan));
                    assert(after.opened == lender.opened.push(loan));
                    assert(receivable_balance(after.book) == receivable_balance(lender.book)
                        + principal.spec_count());
                    // One open loan per person: the fact says the borrower had none.
                    assert forall|a: LoanId, b: LoanId|
                        #![trigger after.loans.contains_key(a), after.loans.contains_key(b)]
                        after.loans.contains_key(a) && after.loans.contains_key(b) && open_borrower(
                            after.loans[a],
                        ) is Some && open_borrower(after.loans[a]) == open_borrower(
                            after.loans[b],
                        ) implies a == b by {
                        if a != loan && b != loan {
                            assert(lender.loans.contains_key(a) && lender.loans.contains_key(b));
                        } else if a == loan && b != loan {
                            assert(lender.loans.contains_key(b));
                        } else if a != loan && b == loan {
                            assert(lender.loans.contains_key(a));
                        }
                    }
                    // Every loan was accepted: the new one by this acceptance, the others before.
                    assert forall|other: LoanId| #[trigger]
                        after.loans.contains_key(other) implies was_accepted(
                        after.applications,
                        other,
                        after.loans[other],
                    ) by {
                        if other != loan {
                            assert(lender.loans.contains_key(other));
                            assert(was_accepted(lender.applications, other, lender.loans[other]));
                            assert(other.application != id);
                        }
                    }
                }
                lemma_one_command_follows::<Lender>(accepted.0, Routed::Internal(open), post);
            }
            lemma_one_command_follows::<Lender>(lender, routed, open);
        }
    }
}

} // verus!

//! The part of the bounded context that holds what the lender does with a loan: its commands, what
//! it asks of the outside and the policy of each of its events; and, in `verus!`, the proof by hand
//! of `Repay`, which posts the repayment at once. The names its blocks use are imported where the
//! context is declared, in `crate::context`, which reads this part after
//! `crate::application::context::applications`.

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
use crate::loan::aggregate::Loan;
#[cfg(verus_only)]
use crate::loan::repay::Repay;
#[cfg(verus_only)]
use crate::value_objects::{Account, LoanId};
#[cfg(verus_only)]
use trustbelt_domain::context::{
    BoundedContext, Routed, carried, lemma_handled_in, lemma_one_command_follows,
    lemma_quiet_command, lemma_sum_along_changed,
};
#[cfg(verus_only)]
use trustbelt_domain::policy::Then;
use trustbelt_macros::bounded_context;
use vstd::prelude::*;

bounded_context! {
    /// What the lender does with a loan: an accepted offer opens it, and the borrower repays it.
    part loans of Lender;

    commands {
        /// Whether the book has room for the repayment's entry, as the command says: the fact
        /// reads the book, on the two sides the entry posts to.
        external Repay(id) on loans, sent by Borrower(command.by),
            facts: (command.room == BookRoom::HasRoom)
                == (book.cash.debit.can_add(command.amount) && book.receivable.credit.can_add(command.amount)),
            proved by lemma_repaying_keeps_the_invariants,
            shown by a_repayment_posts_to_the_book_in_the_same_command;
        internal OpenLoan(id) creates loans;
    }

    requests {
        /// Pay the principal out to the borrower's bank account.
        PayOut(LoanId, Paise), answered by nothing;
        /// Tell the borrower of a loan.
        TellBorrower(LoanId, Notice), answered by nothing;
    }

    waiting {
        Loan(id) {
            // The borrower repays unasked, and a closed loan takes no repayment.
            Outstanding | Closed => nothing;
        }
    }

    policies {
        // The posting rules, then what the outside is told. Lending moves money from cash into
        // what borrowers owe, and a repayment moves it back; each is posted at once, so the loan
        // and the book change in the same unit of work or not at all. An opened loan pays its
        // principal out, and the borrower hears of every change.
        Loan(id) {
            OpenLoan::Opened { principal } =>
                now Post { debit: Account::LoansReceivable, credit: Account::Cash, amount: principal },
                outside PayOut(id, principal),
                outside TellBorrower(id, Notice::LoanOpened);
            Repay::RepaidInPart { amount } =>
                now Post { debit: Account::Cash, credit: Account::LoansReceivable, amount },
                outside TellBorrower(id, Notice::RepaymentReceived);
            // The policy of a repayment, and then that of the closing; closing moves no money.
            Repay::RepaidInFull { amount } =>
                now Post { debit: Account::Cash, credit: Account::LoansReceivable, amount },
                outside TellBorrower(id, Notice::RepaymentReceived),
                outside TellBorrower(id, Notice::LoanClosed);
        }
    }
}

verus! {

/// A repayment keeps the invariants, once its chain is carried out: the repayment and the entry it
/// posts. It changes neither the borrower nor the principal, it can only close a loan and never
/// open one, and the book loses exactly what the loan stops owing, one step after the loan does.
pub proof fn lemma_repaying_keeps_the_invariants(lender: Lender, id: LoanId, command: Repay)
    requires
        lender.sound(),
        lender.truthful(&External::Repay(id, command)),
    ensures
        carried(lender, Routed::External(External::Repay(id, command))) matches Ok(done)
            ==> done.context.sound(),
        lender.step(Routed::External(External::Repay(id, command))) is Ok ==> carried(
            lender,
            Routed::External(External::Repay(id, command)),
        ) is Ok,
{
    // The arms of `step` of the commands of this chain alone are read.
    hide(<Lender as BoundedContext>::step);
    broadcast use group_context;

    let routed = Routed::<External, Internal>::External(External::Repay(id, command));
    lemma_handled_in::<LoanId, Repay, DomainEvent>(lender.loans, id, command);
    if let Ok(repaid) = lender.step(routed) {
        let post = Internal::Post(
            Post { debit: Account::Cash, credit: Account::LoansReceivable, amount: command.amount },
        );
        assert(Lender::reaction(repaid.1->Some_0)[0] == Then::<Internal, External, Request>::Now(
            post,
        ));
        // The repaid loan is listed once, and owes the amount less.
        assert(lender.loans.contains_key(id));
        assert(owed(repaid.0.loans[id]) == owed(lender.loans[id]) - command.amount.spec_count());
        lemma_sum_along_changed(
            lender.loans,
            lender.opened,
            id,
            repaid.0.loans[id],
            |loan: Loan| owed(loan),
        );
        // Between the two steps the loan owes less and the book does not know it yet: the
        // invariant is broken here, inside the command.
        assert(!receivable_matches_loans(repaid.0));
        lemma_quiet_command::<Lender>(repaid.0, Routed::Internal(post));
        // The repayment was not rejected as `BookFull`, so the fact says the book, which the
        // repayment did not touch, has room for its entry: the posting is carried out.
        assert(command.room == BookRoom::HasRoom);
        assert(repaid.0.step(Routed::Internal(post)) is Ok);
        if let Ok(posted) = repaid.0.step(Routed::Internal(post)) {
            let after = posted.0;
            assert(after.loans == lender.loans.insert(id, after.loans[id]));
            assert(receivable_balance(after.book) == receivable_balance(lender.book)
                - command.amount.spec_count());
            assert forall|a: LoanId, b: LoanId|
                #![trigger after.loans.contains_key(a), after.loans.contains_key(b)]
                after.loans.contains_key(a) && after.loans.contains_key(b) && open_borrower(
                    after.loans[a],
                ) is Some && open_borrower(after.loans[a]) == open_borrower(
                    after.loans[b],
                ) implies a == b by {
                assert(lender.loans.contains_key(a) && lender.loans.contains_key(b));
            }
            assert forall|other: LoanId| #[trigger]
                after.loans.contains_key(other) implies was_accepted(
                after.applications,
                other,
                after.loans[other],
            ) by {
                assert(lender.loans.contains_key(other));
                assert(was_accepted(lender.applications, other, lender.loans[other]));
            }
        }
        lemma_one_command_follows::<Lender>(lender, routed, post);
    }
}

} // verus!

//! The day book: vouchers raised, written and posted, fees charged and billed, and the proofs
//! of the chains they start.

#[cfg(verus_only)]
use crate::context::{DomainEvent, External, Hire, Internal, Rejection, group_context};
#[cfg(verus_only)]
use crate::scenarios::book::a_voucher_of_five_postings_and_a_fee_is_walked_by_hand;
use crate::values::{Fees, Money, Postings};
#[cfg(verus_only)]
use crate::values::{Posting, ToolId, VoucherId};
#[cfg(verus_only)]
use trustbelt_domain::context::{
    BoundedContext, Carried, Routed, begun, carried, each_now, fanned, group_walk,
    lemma_carried_is_steady, lemma_carried_reacts, lemma_created_in, lemma_each_command_follows,
    lemma_fanned_keeps, lemma_handled_alone, lemma_handled_in, lemma_link, lemma_linked_each,
    lemma_linked_each_keeps, lemma_one_command_follows, lemma_quiet_command, lemma_walk_through,
    link, linked_at, walked_for,
};
#[cfg(verus_only)]
use trustbelt_domain::policy::Then;
use trustbelt_macros::{aggregate, command};
use vstd::prelude::*;

aggregate! {
    /// A voucher staff raise for the day book: its postings, and a fee where there is one.
    Voucher {
        /// Not raised yet: the voucher before its first event.
        NotRaised,
        /// Raised with its postings, not written in the day book yet.
        Raised { postings: Postings },
        /// Written in the day book.
        Written { postings: Postings },
    }
    handles: Raise, Write,
    initial: NotRaised,
    terminal: Written,
    steps left {
        NotRaised => 2,
        Raised => 1,
    }
    may become {
        NotRaised => itself | Raised | Written,
        Raised => itself | Written,
    }
}

aggregate! {
    /// The shop's day book: everything it has posted, and of that, what it has charged in fees.
    Daybook of one state { total: Money, fees: Money },
    handles: Post, Charge, Bill,
    initial: Daybook { total: Money::ZERO, fees: Money::ZERO },
    terminal: none,
    may become {
        Daybook => itself,
    }
}

command! {
    /// Staff raise a voucher for the day book: its postings, and a fee, zero where there is none.
    Raise { postings: Postings, fee: Money } creates Voucher;

    events {
        /// The voucher is raised with its postings and no fee.
        Raised { postings: Postings }: NotRaised => Raised { postings },
        /// The voucher is raised with its postings and a fee, which its event carries for its
        /// policy.
        RaisedWithFee { postings: Postings, fee: Money }: NotRaised => Raised { postings },
    }
    errors: none,

    decide {
        NotRaised =>
            if command.fee == Money::ZERO { Raised { postings: command.postings } }
            else { RaisedWithFee { postings: command.postings, fee: command.fee } },
    }

    examples {
        let postings = Postings([Posting { tool: ToolId(1), amount: Money(5) }]);

        Raised:        given NotRaised, when Raise { postings, fee: Money::ZERO };
        RaisedWithFee: given NotRaised, when Raise { postings, fee: Money(1) };
    }
}

command! {
    /// Write a raised voucher in the day book.
    Write changes Voucher;

    events {
        /// The voucher is written, with its postings, which the event carries for its policy.
        Written { postings: Postings }: Raised => Written { postings },
    }
    errors: none,

    decide {
        Raised(voucher) => Written { postings: voucher.postings },
        Written => nothing,
    }

    examples {
        Written: given Raised { postings: Postings([Posting { tool: ToolId(1), amount: Money(5) }]) }, when Write;
    }
}

command! {
    /// Post an amount to the day book.
    Post { amount: Money } changes Daybook;

    events {
        /// The day book holds the amount in its total.
        Posted { amount: Money }: Daybook(book) => Daybook { total: book.total.plus(amount), fees: book.fees },
    }
    errors: none,

    decide {
        Daybook => Posted { amount: command.amount },
    }

    examples {
        Posted: given Daybook { total: Money::ZERO, fees: Money::ZERO }, when Post { amount: Money(5) };
    }
}

command! {
    /// Charge a fee to the day book, which then posts it.
    Charge { amount: Money } changes Daybook;

    events {
        /// The day book counts the amount among its fees.
        Charged { amount: Money }: Daybook(book) => Daybook { total: book.total, fees: book.fees.plus(amount) },
    }
    errors: none,

    decide {
        Daybook => Charged { amount: command.amount },
    }

    examples {
        Charged: given Daybook { total: Money::ZERO, fees: Money::ZERO }, when Charge { amount: Money(1) };
    }
}

command! {
    /// Staff bill the fees of the day: each is charged to the day book, which then posts it.
    Bill { fees: Fees } changes Daybook;

    events {
        /// The fees are billed, and the event carries them for its policy; the day book stays as
        /// it is until each is charged.
        Billed { fees: Fees }: Daybook(book) => Daybook { total: book.total, fees: book.fees },
    }
    errors: none,

    decide {
        Daybook => Billed { fees: command.fees },
    }

    examples {
        Billed: given Daybook { total: Money::ZERO, fees: Money::ZERO }, when Bill { fees: Fees([Money(2), Money(3)]) };
    }
}

verus! {

/// Whether every table but the vouchers and the day book holds in `context` what it holds in
/// `hire`: no invariant reads those two, so every invariant that holds of `hire` holds of
/// `context`.
pub open spec fn books_alone_changed(hire: Hire, context: Hire) -> bool {
    &&& context.members == hire.members
    &&& context.bookings == hire.bookings
    &&& context.payments == hire.payments
    &&& context.tills == hire.tills
    &&& context.racks == hire.racks
    &&& context.course == hire.course
    &&& context.bays == hire.bays
}

/// Each posting of `postings` posted to the day book at once, from a context where the books alone
/// changed: none is rejected, and the books alone changed after them all.
proof fn lemma_each_posting_posted(hire: Hire, so_far: Carried<Hire>, postings: Postings)
    requires
        books_alone_changed(hire, so_far.context),
    ensures
        fanned(
            so_far,
            postings.spec_elements(),
            |posting: Posting| Internal::Post(Post { amount: posting.amount }),
        ) matches Ok(done) && books_alone_changed(hire, done.context),
{
    let elements = postings.spec_elements();
    let post = |posting: Posting| Internal::Post(Post { amount: posting.amount });
    let holds = |context: Hire, at: int| books_alone_changed(hire, context);
    assert forall|context: Hire, at: int|
        0 <= at < elements.len() && #[trigger] holds(context, at) implies (context.step(
        Routed::Internal(post(elements[at])),
    ) matches Ok(done) && holds(done.0, at + 1)) by {
        lemma_handled_alone::<Post, DomainEvent>(
            context.daybook,
            Post { amount: elements[at].amount },
        );
    }
    lemma_fanned_keeps::<Hire, Posting>(so_far, elements, post, holds);
}

/// A voucher raised, then written: the step of the writing, and its chain, which posts each of the
/// voucher's postings to the day book at once (`lemma_each_command_follows`). It is never
/// rejected, since the voucher just raised stands under its key, and the books alone change.
proof fn lemma_writing_posts_each_posting(hire: Hire, raised: Hire, id: VoucherId)
    requires
        books_alone_changed(hire, raised),
        raised.vouchers.contains_key(id),
        raised.vouchers[id] is Raised,
    ensures
        carried(raised, Routed::Internal(Internal::Write(id, Write))) matches Ok(done)
            && books_alone_changed(hire, done.context),
{
    let write = Routed::<External, Internal>::Internal(Internal::Write(id, Write));
    lemma_handled_in::<VoucherId, Write, DomainEvent>(raised.vouchers, id, Write);
    let written = raised.step(write)->Ok_0;
    let postings = raised.vouchers[id]->Raised_0.postings;
    let elements = postings.spec_elements();
    let post = |posting: Posting| Internal::Post(Post { amount: posting.amount });
    assert(Hire::reaction(written.1->Some_0) =~= each_now::<Hire, Posting>(elements, post));
    lemma_each_command_follows::<Hire, Posting>(raised, write, elements, post);
    lemma_each_posting_posted(hire, begun(written), postings);
}

/// Raising a voucher: the voucher is raised and written at once, and each of its postings posted
/// to the day book at once, in order; with a fee, the fee is then charged to the day book and
/// posted too. No invariant reads the vouchers or the day book, and nothing else changes, so
/// every invariant holds after it as before; and no command of the chain is rejected: the voucher
/// written is the one just raised, and the day book takes every posting and every fee.
pub proof fn lemma_raising_a_voucher_keeps_the_invariants(hire: Hire, id: VoucherId, command: Raise)
    requires
        hire.sound(),
    ensures
        carried(hire, Routed::External(External::Raise(id, command))) matches Ok(done)
            ==> done.context.sound(),
        hire.step(Routed::External(External::Raise(id, command))) is Ok ==> carried(
            hire,
            Routed::External(External::Raise(id, command)),
        ) is Ok,
{
    // The arms of `step` of the commands of this chain alone are read (`lemma_collecting_..`).
    hide(<Hire as BoundedContext>::step);
    broadcast use group_context;

    let routed = Routed::<External, Internal>::External(External::Raise(id, command));
    lemma_created_in::<VoucherId, Raise, DomainEvent>(hire.vouchers, id, command);
    lemma_carried_is_steady::<Hire>(hire, routed);
    lemma_carried_reacts::<Hire>(hire, routed);
    if let Ok(first) = hire.step(routed) {
        let raised = first.0;
        let thens = Hire::reaction(first.1->Some_0);
        assert(books_alone_changed(hire, raised));
        lemma_writing_posts_each_posting(hire, raised, id);
        lemma_link::<Hire>(begun(first), thens, 0);
        let written = linked_at(begun(first), thens, 0);
        if command.fee != Money::ZERO {
            // The fee, charged once the voucher is written, and posted at once.
            let charge = Routed::<External, Internal>::Internal(
                Internal::Charge(Charge { amount: command.fee }),
            );
            let post = Routed::<External, Internal>::Internal(
                Internal::Post(Post { amount: command.fee }),
            );
            let before = written.context;
            lemma_handled_alone::<Charge, DomainEvent>(
                before.daybook,
                Charge { amount: command.fee },
            );
            lemma_one_command_follows::<Hire>(
                before,
                charge,
                Internal::Post(Post { amount: command.fee }),
            );
            let charged = before.step(charge)->Ok_0.0;
            lemma_handled_alone::<Post, DomainEvent>(charged.daybook, Post { amount: command.fee });
            lemma_quiet_command::<Hire>(charged, post);
            lemma_link::<Hire>(written, thens, 1);
        }
    }
}

/// The ending of `a_voucher_of_five_postings_and_a_fee_is_walked_by_hand`, whose chain of nine
/// events is longer than the walk of `scenario!` takes: the voucher's event issues the writing and
/// the fee, and each part is walked depth first on its own (`lemma_walk_through`), the writing
/// with each posting in eleven links, the fee charged and posted in three, then joined
/// (`lemma_link`).
pub proof fn lemma_a_voucher_of_five_postings_and_a_fee()
    ensures
        carried(
            a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::given(),
            Routed::External(a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::command()),
        ) == Ok::<Carried<Hire>, Rejection>(
            a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::ended(),
        ),
{
    hide(<Hire as BoundedContext>::step);
    broadcast use group_context, group_walk;

    let given = a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::given();
    let routed = Routed::<External, Internal>::External(
        a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::command(),
    );
    let ended = a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::ended();
    lemma_carried_reacts::<Hire>(given, routed);
    let first = given.step(routed)->Ok_0;
    let thens = Hire::reaction(first.1->Some_0);
    // The writing, with each posting.
    let write = Routed::<External, Internal>::Internal(Internal::Write(VoucherId(3), Write));
    lemma_walk_through::<Hire>(first.0, write, 12);
    reveal_with_fuel(walked_for, 13);
    assert(carried(first.0, write) is Ok);
    lemma_link::<Hire>(begun(first), thens, 0);
    let written = linked_at(begun(first), thens, 0);
    // The fee, charged and posted.
    let charge = Routed::<External, Internal>::Internal(
        Internal::Charge(Charge { amount: Money(1) }),
    );
    lemma_walk_through::<Hire>(written.context, charge, 4);
    reveal_with_fuel(walked_for, 5);
    assert(carried(written.context, charge) is Ok);
    lemma_link::<Hire>(written, thens, 1);
    let done = carried(given, routed)->Ok_0;
    assert(done.happened =~= ended.happened);
    assert(done.outbox =~= ended.outbox);
    assert(done.later =~= ended.later);
    // The context, table by table: the voucher written, and the day book.
    assert(done.context.vouchers =~= ended.context.vouchers);
    assert(done.context.same_fields(ended.context));
    assert(done.context == ended.context);
}

/// A fee charged to the day book, from a context where the books alone changed: the charge posts
/// it at once, neither is rejected, and the books alone change.
proof fn lemma_charging_posts(hire: Hire, context: Hire, fee: Money)
    requires
        books_alone_changed(hire, context),
    ensures
        carried(context, Routed::Internal(Internal::Charge(Charge { amount: fee }))) matches Ok(
            done,
        ) && books_alone_changed(hire, done.context),
{
    let charge = Routed::<External, Internal>::Internal(Internal::Charge(Charge { amount: fee }));
    let post = Routed::<External, Internal>::Internal(Internal::Post(Post { amount: fee }));
    lemma_handled_alone::<Charge, DomainEvent>(context.daybook, Charge { amount: fee });
    lemma_one_command_follows::<Hire>(context, charge, Internal::Post(Post { amount: fee }));
    let charged = context.step(charge)->Ok_0.0;
    lemma_handled_alone::<Post, DomainEvent>(charged.daybook, Post { amount: fee });
    lemma_quiet_command::<Hire>(charged, post);
}

/// The fees of the day billed: the day book stays as it is, then each fee is charged at once, in
/// order, and each charge posts its fee at once: a fan whose commands lead on. The chain is the
/// step of the bill, then the fold of the charges' whole chains over the fees
/// (`lemma_linked_each`); none is rejected and the books alone change (`lemma_linked_each_keeps`,
/// `lemma_charging_posts`), so every invariant holds after it as before.
pub proof fn lemma_billing_keeps_the_invariants(hire: Hire, command: Bill)
    requires
        hire.sound(),
    ensures
        carried(hire, Routed::External(External::Bill(command))) matches Ok(done)
            ==> done.context.sound(),
        hire.step(Routed::External(External::Bill(command))) is Ok ==> carried(
            hire,
            Routed::External(External::Bill(command)),
        ) is Ok,
{
    // The arms of `step` of the commands of this chain alone are read (`lemma_collecting_..`).
    hide(<Hire as BoundedContext>::step);
    broadcast use group_context;

    let routed = Routed::<External, Internal>::External(External::Bill(command));
    lemma_handled_alone::<Bill, DomainEvent>(hire.daybook, command);
    lemma_carried_is_steady::<Hire>(hire, routed);
    lemma_carried_reacts::<Hire>(hire, routed);
    let first = hire.step(routed)->Ok_0;
    let elements = command.fees.spec_elements();
    let charge = |fee: Money| Then::Now(Internal::Charge(Charge { amount: fee }));
    assert(Hire::reaction(first.1->Some_0) =~= elements.map_values(charge));
    lemma_linked_each::<Hire, Money>(begun(first), elements, charge);
    let holds = |chain: Carried<Hire>, at: int| books_alone_changed(hire, chain.context);
    assert forall|chain: Carried<Hire>, at: int|
        0 <= at < elements.len() && #[trigger] holds(chain, at) implies (link(
        chain,
        charge(elements[at]),
    ) matches Ok(next) && holds(next, at + 1)) by {
        lemma_charging_posts(hire, chain.context, elements[at]);
    }
    lemma_linked_each_keeps::<Hire, Money>(begun(first), elements, charge, holds);
}

} // verus!

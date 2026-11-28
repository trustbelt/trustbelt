//! The day book: vouchers raised and written, fees billed, and a chain walked by hand.

#[cfg(verus_only)]
use crate::book::{
    Bill, BillEvent, ChargeEvent, Daybook, DaybookEvent, PostEvent, Raise, RaiseEvent, Voucher,
    VoucherEvent, WriteEvent, WrittenVoucher, lemma_a_voucher_of_five_postings_and_a_fee,
};
#[cfg(verus_only)]
use crate::context::{Actor, Awaited, DomainEvent, External, Hire, Rejection, group_context};
#[cfg(verus_only)]
use crate::values::{Fees, Money, Posting, Postings, ToolId, VoucherId};
use trustbelt_macros::scenario;

scenario! {
    /// A voucher is raised with two postings and no fee: it is written at once, and each of its
    /// postings posted to the day book at once, in order, in the same unit of work. The chain is a
    /// line that ends in a command for each element of a list, walked depth first.
    a_voucher_is_raised_written_and_each_posting_posted {
        let postings = Postings([
            Posting { tool: ToolId(1), amount: Money(5) },
            Posting { tool: ToolId(2), amount: Money(7) },
        ]);
        given:   initial,
        when:    Staff sends Raise(VoucherId(1)) { postings, fee: Money::ZERO },
        then:    Hire {
            vouchers: { VoucherId(1) => Voucher::Written { postings } },
            daybook: Daybook { total: Money(12), ..before },
        },
        events:  [
            Voucher(VoucherId(1)): Raise::Raised { postings },
            Voucher(VoucherId(1)): Write::Written { postings },
            Daybook: Post::Posted { amount: Money(5) },
            Daybook: Post::Posted { amount: Money(7) },
        ],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// A voucher is raised with a fee: its event issues two commands at once, and each leads on.
    /// The voucher is written and each of its postings posted, then the fee is charged and
    /// posted, all in the same unit of work, in the order the policies write them, depth first.
    a_voucher_with_a_fee_is_written_posted_and_its_fee_charged {
        let postings = Postings([Posting { tool: ToolId(1), amount: Money(5) }]);
        given:   after a_voucher_is_raised_written_and_each_posting_posted,
        when:    Staff sends Raise(VoucherId(2)) { postings, fee: Money(1) },
        then:    Hire {
            vouchers: { VoucherId(2) => Voucher::Written { postings } },
            daybook: Daybook { total: Money(18), fees: Money(1) },
        },
        events:  [
            Voucher(VoucherId(2)): Raise::RaisedWithFee { postings, fee: Money(1) },
            Voucher(VoucherId(2)): Write::Written { postings },
            Daybook: Post::Posted { amount: Money(5) },
            Daybook: Charge::Charged { amount: Money(1) },
            Daybook: Post::Posted { amount: Money(1) },
        ],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// The fees of the day are billed: each is charged to the day book at once, and each charge
    /// posts its fee at once, in the same unit of work. The commands of the fan lead on, so the
    /// chain is walked depth first.
    the_fees_of_the_day_are_billed_each_charged_and_posted {
        let fees = Fees([Money(2), Money(3)]);
        given:   initial,
        when:    Staff sends Bill { fees },
        then:    Hire { daybook: Daybook { total: Money(5), fees: Money(5) } },
        events:  [
            Daybook: Bill::Billed { fees },
            Daybook: Charge::Charged { amount: Money(2) },
            Daybook: Post::Posted { amount: Money(2) },
            Daybook: Charge::Charged { amount: Money(3) },
            Daybook: Post::Posted { amount: Money(3) },
        ],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// A voucher of five postings and a fee: the chain of nine events is longer than the walk of
    /// `scenario!` takes, so a lemma written by hand proves its ending, which the block states
    /// part by part, at each part's line.
    a_voucher_of_five_postings_and_a_fee_is_walked_by_hand {
        let postings = Postings([
            Posting { tool: ToolId(1), amount: Money(1) },
            Posting { tool: ToolId(2), amount: Money(2) },
            Posting { tool: ToolId(3), amount: Money(3) },
            Posting { tool: ToolId(4), amount: Money(4) },
            Posting { tool: ToolId(5), amount: Money(5) },
        ]);
        given:   initial,
        when:    Staff sends Raise(VoucherId(3)) { postings, fee: Money(1) },
        then:    Hire {
            vouchers: { VoucherId(3) => Voucher::Written { postings } },
            daybook: Daybook { total: Money(16), fees: Money(1) },
        },
        events:  [
            Voucher(VoucherId(3)): Raise::RaisedWithFee { postings, fee: Money(1) },
            Voucher(VoucherId(3)): Write::Written { postings },
            Daybook: Post::Posted { amount: Money(1) },
            Daybook: Post::Posted { amount: Money(2) },
            Daybook: Post::Posted { amount: Money(3) },
            Daybook: Post::Posted { amount: Money(4) },
            Daybook: Post::Posted { amount: Money(5) },
            Daybook: Charge::Charged { amount: Money(1) },
            Daybook: Post::Posted { amount: Money(1) },
        ],
        outside: [],
        reply:   Done,
        proved by lemma_a_voucher_of_five_postings_and_a_fee,
    }
}

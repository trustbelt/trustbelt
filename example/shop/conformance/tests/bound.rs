//! A list made by hand in a plain crate, where the places of the frame's list are public, and
//! sent in a command: the shop reads it through the most `Lines` holds, ten, and a place with no
//! line satisfies none of its conditions.

use shop_conformance::{ShopModel, address, reference};
use shop_domain::{
    Actor, Awaited, BuyerId, External, ItemId, Line, Lines, Order, OrderId, PlaceOrder, Quantity,
};
use trustbelt_application::store::{CommandId, Decided};
use trustbelt_conformance::model::Model;
use trustbelt_conformance::port;
use trustbelt_domain::aggregate::Aggregate;
use trustbelt_domain::decider::Decider;
use trustbelt_domain::list::List;

fn line(item: u64, quantity: u16) -> Line {
    Line {
        item: ItemId(item),
        quantity: Quantity(quantity),
    }
}

fn placing(lines: Lines) -> PlaceOrder {
    PlaceOrder {
        buyer: BuyerId(1),
        address: address(),
        lines,
    }
}

/// Eleven lines, made with the frame's own `with` and its capacity, the eleventh of none of its
/// item: the shop reads the first ten, each of at least one, and places the order. The block's
/// own `with` keeps ten.
#[test]
fn an_order_of_eleven_lines_made_by_hand_is_read_as_its_first_ten() {
    let mut list = List::EMPTY;
    for item in 1..=10 {
        list = list.with(line(item, 1), 32);
    }
    list = list.with(line(11, 0), 32);
    assert_eq!(list.len, 11);
    assert!(PlaceOrder::decide(&Order::new(), &placing(Lines(list))).is_ok());
    let mut store = reference();
    let answer = port::send(
        &mut store,
        CommandId::Sent(1),
        &Actor::Buyer(BuyerId(1)),
        &External::PlaceOrder(OrderId(1), placing(Lines(list))),
        ShopModel::TRIES,
    );
    assert_eq!(
        answer,
        Ok(Decided::Happened {
            awaited: Some(Awaited::Payment(OrderId(1)))
        })
    );
    let mut kept = Lines::EMPTY;
    for item in 1..=11 {
        kept = kept.with(line(item, 1));
    }
    assert_eq!(kept.0.len, 10);
    assert!(kept.is_full());
}

/// A list of one place and no line in it is not a list of one line: no line satisfies "at least
/// one of its item", and the order is rejected as one of nothing.
#[test]
fn a_list_with_a_gap_made_by_hand_holds_no_line_that_counts() {
    let gap = Lines(List {
        len: 1,
        ..List::EMPTY
    });
    assert!(!gap.is_empty());
    assert!(PlaceOrder::decide(&Order::new(), &placing(gap)).is_err());
}

//! What stands around a TrustBelt domain, in plain Rust: a skeleton of a store, of the outbox and
//! its delivery, and of the application that turns what someone sent into a command.
//!
//! Only the domain is proved: its values, aggregates, commands, invariants, policies and scenarios,
//! and a chain carried out in memory (`trustbelt_domain::work::carry`), which is what the domain
//! does. Nothing here is proved. It rests on Rust's types and on whoever builds the application:
//! the domain is consistent given what is passed in was stored as the domain's chain left it.
//!
//! Everything here is a skeleton you may use, replace or leave. Nothing in the frame or the tool
//! asks a store or an application to be written through it.
//!
//! - `store`: a command, its identifier (`CommandId`), the outbox's places (`Place`, a key the
//!   store gives) and entries (`Outgoing`: a request, or a command put off), one shape of a store
//!   (`Store`), and the command carried out against it (`execute`, `answer`, `send_later`), which
//!   gives what the domain decided (`Decided`: rejected and why, nothing happened, or something
//!   happened) or why the domain was not asked (`Unavailable`);
//! - `memory`: the reference store, everything in memory (`Memory`);
//! - `application`: a command sent by what its sender said (`Said`, `send`, `send_answer`), and
//!   delivery by place (`Outside`, `deliver_at`, `deliver_next`, `give_up`).
//!
//! # A command carried out with no skeleton
//!
//! A store of your own needs none of this crate. Open a working set over your port, check the
//! permit and the facts, `carry`, and write what came of it in one write of your own:
//!
//! ```
//! use shop_domain::{
//!     Actor, Address, BuyerId, External, ItemId, Line, Lines, OrderId, PlaceOrder, Quantity,
//!     ShopInMemory, ShopWorking,
//! };
//! use trustbelt_domain::context::Routed;
//! use trustbelt_domain::text::Text;
//! use trustbelt_domain::work::{Over, Whole, Working, carry};
//!
//! // Your port: the shop's `ShopPort`, a body for each named method over your database. Here the
//! // port that holds the shop in memory stands in for it.
//! let port: ShopInMemory = ShopWorking::<ShopInMemory>::initial();
//! let actor = Actor::Buyer(BuyerId(1));
//! let lines = Lines::EMPTY.with(Line { item: ItemId(1), quantity: Quantity(2) });
//! let address = Address(Text::new("12 Mill Lane").expect("a short text"));
//! let routed = External::PlaceOrder(OrderId(1), PlaceOrder { buyer: BuyerId(1), address, lines });
//!
//! let mut working = ShopWorking::over(port);
//! assert!(ShopWorking::<ShopInMemory>::permits(&actor, &routed));
//! assert!(working.checks(&routed));
//! // `carry` requires the context steady and the command true of it. Verus does not see this
//! // call: you keep both. Your store holds what the domain's chains left, and `checks` just found
//! // the facts true.
//! match carry(&mut working, &Routed::External(routed)) {
//!     Ok(work) if work.happened.is_empty() => {
//!         // Nothing happened: the command's own step decided nothing, and the context is as it
//!         // was (the frame's `lemma_nothing_happened`). Tell the sender.
//!         unreachable!("an order placed is an event");
//!     }
//!     Ok(work) => {
//!         let awaited = working.awaiting(&routed);
//!         let _port = working.written();
//!         // Write, in one transaction: what the port was given, `work.happened`, `work.outbox`,
//!         // `work.later` and the reply (`awaited`), under the command's identifier.
//!         assert_eq!(work.happened.len(), 1);
//!         assert!(awaited.is_some());
//!     }
//!     Err(_rejection) => {
//!         // Rejected, and why: the command's own error, or the frame's refusal. Nothing changed:
//!         // tell the sender, and keep the reply if a repeat must get it again.
//!     }
//! }
//! ```

pub mod application;
pub mod memory;
pub mod store;

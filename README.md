# TrustBelt

TrustBelt is a Rust framework for teams that build business applications with coding agents.
[Verus](https://github.com/verus-lang/verus) proves that the domain code follows the rules you write.

In the shop, [every paid order must have a packed parcel](example/shop/domain/DOMAIN.md#the-invariants-of-the-bounded-context).
If an agent adds a payment method that skips packing, verification fails even if no test covers
that case.

The [shop’s payment policy](example/shop/domain/src/lib.rs) separates packing from shipping.

```rust
RecordPayment::Paid { address, items } => now Pack(id), outside Ship(id, address, items);
```

`now Pack(id)` records the packed parcel in the same command as the payment.
`outside Ship(id, address, items)` asks the application to ship it. The proof stops at that
request. The domain trusts the application and store to supply accurate data.

You write the rules with [five Rust macros](docs/domain.md) called blocks. TrustBelt generates
the proof for placing an order. The shop supplies a [handwritten proof](example/shop/domain/src/lib.rs#L263)
for recording payment. You can review the blocks or the [diagrams and tables](example/shop/domain/DOMAIN.md)
they generate in `DOMAIN.md` and `DOMAIN/`.

## Try the shop

Run these commands from the repository root. You need [rustup](https://rustup.rs) and internet
access the first time to install the pinned Rust toolchain and Verus.

```sh
cargo run -q -p trustbelt -- setup
cargo run -q -p trustbelt -- check -p shop-domain
```

`trustbelt check` covers formatting, project rules, Clippy, generated documents, tests and
Verus. Look for the verified count and `check: all 6 gates passed`. A plain `cargo build`
skips the proofs.

[Add a cancellation command](docs/domain.md#a-worked-example-a-buyer-cancels-an-order) to see
how Verus reports a broken rule.

## Start your own domain

In a new repository, install the tool and print the workspace settings.

```sh
cargo install trustbelt --locked
trustbelt docs start install
```

Copy the TOML block into `Cargo.toml` at the repository root. Then create and check
`desk-domain` in `desk/domain`.

```sh
trustbelt setup
trustbelt new desk
trustbelt check
```

`new` uses the crates.io release in your repository and the local crates in this checkout.
Follow the [start guide](docs/start.md) for your first change.

The optional [agent skill](skills/trustbelt-domain/SKILL.md) points to `trustbelt docs`
for your release. Run `trustbelt docs blocks` to look up the syntax.

## More examples

| Example | What to look for |
|---|---|
| [`example/lender`](example/lender) | The lender checks for an open loan before a borrower accepts an offer. The domain spans several files. A controller runs the application in memory. |
| [`example/pair`](example/pair) | Ordering and billing share types for customer numbers, order numbers and money. |
| [`example/hire`](example/hire) | Two ties connect four contexts in separate crates. Verus proves [rules across them](example/hire/hire/DOMAIN.md). The application runs in memory. |
| [`example/grammar`](example/grammar/domain/src/lib.rs) | A tool hire shop in one crate uses `attempt` for an optional command and `later .. because` to defer work. |

## What ships

TrustBelt is early in development. All six crates ship together on crates.io at
[version 0.3.0](docs/changes.md).

You choose the web server, database and queue. The optional [`trustbelt-application`](crates/trustbelt-application)
crate provides an in-memory store, an outbox and delivery functions in plain Rust. TrustBelt
doesn’t yet include application blocks, a database-backed store, production adapters or a delivery loop.

The [conformance tests](docs/conformance.md) compare your store with the reference store
`Memory` after each operation. [`example/on-demand`](example/on-demand) loads each aggregate
when a command first needs it.

- [Architecture](docs/index.md)
- [Writing a store](docs/writing-a-store.md) (`trustbelt docs store`)
- [Application layer](docs/application.md) (`trustbelt docs application`)

[Apache License, Version 2.0](LICENSE) · [NOTICE](NOTICE)

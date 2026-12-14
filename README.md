# TrustBelt

TrustBelt is a Rust framework for building business applications with AI coding agents.

Write a rule once. TrustBelt uses formal verification to catch changes that break it,
even if you leave it out of the next prompt.

[Install the agent skill](#try-it-with-your-agent) · [Shop example](example/shop/domain/DOMAIN.md) · [Read the docs](docs/index.md)

## “Let customers pay by bank transfer”

In the [shop](example/shop/domain/src/lib.rs),
[every paid order must have a packed parcel](example/shop/domain/DOMAIN.md#the-invariants-of-the-bounded-context).

We added bank transfers to a copy of the shop. When the bank confirms a transfer,
the new command marks the order as paid.

```rust
Received { address: Address, items: Quantity }: Open => Paid,
```

It also asks the application to ship the order.

```rust
ConfirmTransfer::Received { address, items } => outside Ship(id, address, items);
```

This compiles, but there’s no parcel to ship. When we ran `trustbelt check`,
[Verus](https://github.com/verus-lang/verus) named the rule and the command that broke it.

```text
error: the invariant `paid_orders_are_packed` is not kept by `ConfirmTransfer` without a proof
```

We added packing to the same command.

```rust
ConfirmTransfer::Received { address, items } =>
    now Pack(id), outside Ship(id, address, items);
```

`now Pack(id)` records the parcel before the command finishes. `outside` leaves shipping
to the application. We kept the rule, updated the scenario and wrote a proof for both
steps using the [original payment proof](example/shop/domain/src/lib.rs#L263) as a guide.

```text
verify: shop-domain: 301 verified, 0 errors
```

## Try it with your agent

The [`trustbelt-domain` skill](skills/trustbelt-domain/SKILL.md) tells your agent to read
`trustbelt docs` for your release and flag requests that contradict existing rules.

Run the [skills CLI](https://github.com/vercel-labs/skills) in an empty project with
Node.js 22.20 or newer.

```sh
npx skills add trustbelt/trustbelt --skill trustbelt-domain
```

Choose project scope. The installer includes Codex automatically. If you use Claude Code
or another agent, check that it’s selected.

<details>
<summary>Install the skill without Node.js</summary>

In Codex, ask the [skill installer](https://github.com/openai/skills/blob/main/skills/.system/skill-installer/SKILL.md)
to install it from GitHub.

```text
$skill-installer install https://github.com/trustbelt/trustbelt/tree/main/skills/trustbelt-domain
```

Other installers can use the [skill directory](https://github.com/trustbelt/trustbelt/tree/main/skills/trustbelt-domain).

</details>

You’ll need [rustup](https://rustup.rs) and internet access. Start a new agent session
in the project and paste this prompt.

```text
Use the trustbelt-domain skill. Install the TrustBelt CLI if needed.
Set up a new workspace here and create the desk domain.
Add a scenario proving that a customer who submits a quantity of zero
gets NoQuantity. Run trustbelt check and show me the verified counts
and the generated rule.
```

The starter from `trustbelt new desk` already rejects zero with `NoQuantity`.
With the new scenario, our run on [TrustBelt 0.3.0](docs/changes.md) gave this result.

```text
verify: desk-domain: 104 verified, 0 errors
```

Look for `check: all 6 gates passed`. A plain `cargo build` skips the proofs.
Compare the scenario in `desk/domain/src/lib.rs` with the generated explanation in
`desk/domain/DOMAIN/item.md`. Then follow the [start guide](docs/start.md) to adapt the
starter to your business.

<details>
<summary>Start without an agent</summary>

Install the TrustBelt CLI.

```sh
cargo install trustbelt --locked
```

Run `trustbelt docs start install` and copy the TOML block into the root `Cargo.toml`.
Then create and check `desk-domain` in `desk/domain`.

```sh
trustbelt setup
trustbelt new desk
trustbelt check
```

Run `trustbelt docs blocks` to look up the syntax.

</details>

<details>
<summary>Check the original shop in this repository</summary>

Run these commands from the repository root. The original shop predates the bank transfer
experiment. In this checkout, `new` uses the local crates.

```sh
cargo run -q -p trustbelt -- setup
cargo run -q -p trustbelt -- check -p shop-domain
```

</details>

## What the proof covers

You and your agent write the rules in [five Rust macros](docs/domain.md).
To decide whether the rules are right, review the code or the diagrams and tables
TrustBelt generates in `DOMAIN.md` and `DOMAIN/`.

Verus proves that each command, including the work it triggers immediately, preserves
those rules for every valid starting state. That includes cases nobody wrote a test for.

The proof assumes correct data from your application and store. Saving the order and
delivering the shipping request are outside the proof.

You choose the web server, database and queue. The optional
[`trustbelt-application`](crates/trustbelt-application) crate provides an in-memory store,
an outbox and delivery functions. You supply the adapters and delivery loop in plain Rust.

## More examples

| Example | What to look for |
|---|---|
| [`example/lender`](example/lender) | A borrower can receive two offers but can have only one open loan. |
| [`example/pair`](example/pair) | Ordering and billing share types for money and order numbers. |
| [`example/hire`](example/hire) | Verus proves [rules across four contexts](example/hire/hire/DOMAIN.md) for bookings, courses, racks and members. |
| [`example/grammar`](example/grammar/domain/src/lib.rs) | Try a command with `attempt` or defer it with `later .. because`. |
| [`example/on-demand`](example/on-demand) | [Conformance tests](docs/conformance.md) compare a store that loads records on demand with `Memory`. |

- [Writing a store](docs/writing-a-store.md) (`trustbelt docs store`)
- [Application layer](docs/application.md) (`trustbelt docs application`)

TrustBelt is early in development. All six crates ship together on crates.io.

[Apache License, Version 2.0](LICENSE) · [NOTICE](NOTICE)

# Example: two bounded contexts

Ordering and billing, each a domain crate of its own, and the values they share in a third.
Read [`example/shop/domain`](../shop/domain/src/lib.rs) first; these use the same blocks.

| Crate | Package | What it is |
|---|---|---|
| `values` | `pair-values` | a crate of shared values: `value_objects!` alone (a customer, an order's number, a sum of money) and a helper formula over them; its document lists them ([DOMAIN.md](values/DOMAIN.md)) |
| `ordering` | `ordering-domain` | a customer places an order; ordering asks billing to charge it (`outside AskCharge`), and billing's answer arrives as ordering's external command `RecordCharge`, which the request names (`AskCharge(..), answered by RecordCharge;`) |
| `billing` | `billing-domain` | ordering's request arrives as billing's external command `Charge`; billing charges up to a limit, and answers with a request of its own (`TellCharged`, `TellDeclined`), which nothing in billing answers (`answered by nothing`) |

What it shows: the one link between two contexts is a crate of shared values; each context uses
its values as its own (in example data, `CustomerId(1)`, and its helper `within_limit`, printed
in billing's document with its crate's name); everything else between them is a request of one
answered by an external command of the other. A context that depends on a crate holding an
`aggregate!`, a `command!`, a `bounded_context!` or a `scenario!` is refused (the rule
`manifest`).

What is **not built**: the delivery between the two. Nothing carries `AskCharge` to billing as
`Charge` or `TellCharged` back to ordering as `RecordCharge`; the actors `Billing` of ordering and
`Ordering` of billing stand for that system. An application of each, whose `Outside` hands one
context's request to the other as its command ([the application layer](../../docs/application.md)),
would carry it; none is written here. And nothing is
proved of the two together: each context is proved alone, and nothing says that what one asks the
other answers.

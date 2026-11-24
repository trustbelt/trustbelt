# Shop

*The shop: every order and every parcel.*

Generated from the blocks of `shop-domain` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

## The whole bounded context

Who sends what, which aggregate it changes, what is carried out at once, and what the shop asks of the outside.

```mermaid
flowchart TB
    c_Buyer(["Buyer"])
    c_PaymentProvider(["Payment provider"])
    s_Order["Order"]
    s_Parcel["Parcel"]
    out_Shop(["Outside the shop"])
    c_Buyer -->|"Place order"| s_Order
    c_PaymentProvider -->|"Record payment"| s_Order
    s_Order ==>|"Pack"| s_Parcel
    s_Order -.->|"Ask payment<br/>Ship<br/>Tell closed"| out_Shop
```

A solid arrow is a command an actor sends; a thick one, a command carried out at once in the same unit of work ("attempted" where its rejection leaves no trace and the rest goes on); a dotted one, a request to the outside or a command put off ("later").

| Actor | Carries who it is | What it is | Sends |
|---|---|---|---|
| Buyer | `BuyerId` | A signed-in buyer, who places an order. | Place order |
| Payment provider | nothing | Records the answer to each attempt to pay. | Record payment |

An actor that carries who it is stands for one person or system, which a permit names: `sent by Buyer(command.buyer)` of Place order.

What the shop holds:

| Field | Holds | Under the key |
|---|---|---|
| `orders` | Order | `OrderId` |
| `parcels` | Parcel | `OrderId` |

What the shop asks of the outside, and the external commands that answer each (`requests`). An answer is carried out under the place of its request, and a command that does not answer the request there is refused.

| Request | What it asks | Carries | Answered by |
|---|---|---|---|
| Ask payment | Ask for a payment of the order. | `OrderId` | Record payment |
| Ship | Ship the paid order's parcel, of so many items, to its address. | `OrderId`, `Address`, `Quantity` | nothing |
| Tell closed | Say that the order is closed, unpaid. | `OrderId` | nothing |

What each state waits for, and the requests that bring the answer (`waiting`). The actor of a command is told what the aggregate it was sent to then waits for, and every event that leaves an aggregate in such a state sends the requests of its row. Every state but the initial and the terminal ones is named here, with what it waits for or with nothing; an initial or a terminal state waits for nothing.

| While | Waits for | What it means | Carries | Asked by |
|---|---|---|---|---|
| the order `Order(id)` is Open | Payment `Payment(id)` | An open order waits for a payment, which the provider was asked for. | `OrderId` | Ask payment `AskPayment(id)` |
| the parcel `Parcel(id)` is Packed | nothing |  |  |  |

## The aggregates

Each aggregate has a file of its own: its diagram and its states, each command that changes it, what happens when each of its external commands is sent, and the stories whose command it handles.

- [Order](DOMAIN/order.md): An order. A buyer places it with its lines and the address its parcel goes to, and it is paid within three attempts, or closed.
- [Parcel](DOMAIN/parcel.md): The parcel of one order.

## The invariants of the bounded context

Each invariant holds after every external command, once everything its chain carries out at once is done. Beside each stands a context it refuses, in which every aggregate keeps the invariant of its state.

| Invariant | What it says | As written | A context it refuses |
|---|---|---|---|
| Paid orders are packed | The shop packs what is paid for and nothing else. Between the steps of a command this is broken; after the command it holds again. | `forall \|id: OrderId\| (parcels.has(id) <==> (orders.has(id) && orders.at(id) is Paid)) && (parcels.has(id) ==> parcels.at(id) is Packed)` | `{ orders: { OrderId(1) => Order::Paid }, rest: empty }` |

How each external command is proved to keep the invariants: in one step, where its row in `commands` names no lemma and the block writes the proof, or by a proof written by hand, which the row names after `proved by`:

| Command | Proved |
|---|---|
| Place order | in one step |
| Record payment | by hand, in `lemma_recording_a_payment_keeps_the_invariants` |

## The value objects

Every number and text of the domain has a type of its own (`value_objects!`).

| Value object | What it is | Made of | Named constants | Operations |
|---|---|---|---|---|
| `OrderId` | The number of an order. Its parcel is kept under the same number. | a number, `u64` |  |  |
| `BuyerId` | Who a buyer is: the number the shop signed them in under. | a number, `u64` |  |  |
| `ItemId` | The number of an item the shop sells. | a number, `u64` |  |  |
| `Quantity` | How many of an item. | a number, `u16` | `NONE = 0`<br/>`MOST = 65535` (The most a quantity holds.) | `fn at_least_one(self) -> bool { self >= 1 }`<br/>`fn plus(self, other: Quantity) -> Quantity { if other <= MOST - self { self + other } else { MOST } }` (The two together, or the most a quantity holds.) |
| `Line` | One line of an order: an item, and how many of it. | a record: `item: ItemId`, `quantity: Quantity` |  |  |
| `Lines` | The lines of an order. | a list of `Line`, at most 10 | `EMPTY` | `with`, `count`, `is_empty`, `is_full`, `has`, `all`, `any`, `sum`, `without`, `replacing` |
| `Address` | Where the parcel goes. Stored and compared, never looked into. | a text, stored and compared and never looked into |  |  |
| `Attempts` | How many attempts to pay are left. | a number, `u8` | `THREE = 3`<br/>`TWO = 2`<br/>`ONE = 1`<br/>`NONE = 0` | `fn at_least_one(self) -> bool { self >= ONE }`<br/>`fn more_than_one(self) -> bool { self > ONE }`<br/>`fn count(self) -> nat { self }`<br/>`fn one_fewer(self) -> Attempts { if self > NONE { self - ONE } else { self } }` |
| `Payment` | What the payment provider answered. | one of: `Succeeded`, `Failed` |  |  |

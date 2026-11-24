# Book

*The book: the turnover of each account, cash, loans receivable and capital (the owners' money in the business). It keeps the turnover of each account, not the entries. It balances: everything debited equals everything credited; a book that does not balance has lost or invented money somewhere.*

An aggregate of the bounded context [Lender](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Book" as p_Book
    [*] --> p_Book : a new book
    p_Book --> p_Book : Post<br/>Posted
    p_Book --> p_Book : Adjust<br/>Capital paid in<br/>Capital withdrawn
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Book (start) | The one state of a book: what it holds is the whole aggregate. | `cash: Turnover`, at first `Turnover { debit: Total::NOTHING, credit: Total::NOTHING }`; `receivable: Turnover`, at first `Turnover { debit: Total::NOTHING, credit: Total::NOTHING }`; `capital: Turnover`, at first `Turnover { debit: Total::NOTHING, credit: Total::NOTHING }` | `cash.debit.count() + receivable.debit.count() + capital.debit.count() == cash.credit.count() + receivable.credit.count() + capital.credit.count()` | `Book { cash: Turnover { debit: Total(0), credit: Total(100) }, receivable: Turnover { debit: Total(0), credit: Total(0) }, capital: Turnover { debit: Total(0), credit: Total(0) } }` |

## Commands

Each command that changes a book (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Post

*Post one entry to the book: `amount` is debited to one account and credited to another. Having one amount for both sides is what makes every entry balanced. Only the reaction to a loan's event issues it, and it carries no fact: the entry is all it needs.* An internal command, carried out only by the policy of an event. It is carried out at once after Opened of [Open loan](loan.md#open-loan); carried out at once after Repaid in part of [Repay](loan.md#repay); carried out at once after Repaid in full of [Repay](loan.md#repay). It changes `book`, an aggregate alone. Carries: `debit: Account`, `credit: Account`, `amount: Paise`.

| Error | What it means |
|---|---|
| Turnover full | An entry that does not fit in the totals is rejected rather than recorded wrongly: a book that silently dropped or wrapped an amount would no longer match the loans. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Book (`book`) | when `command.debit` is `Account::Cash`, when `command.credit` is `Account::Cash`, if `book.cash.debit.can_add(command.amount) && book.cash.credit.can_add(command.amount)` | **Posted**: The entry is added to the debit turnover of one account and the credit turnover of the other. It carries `debit: Account`, given `command.debit`; `credit: Account`, given `command.credit`; `amount: Paise`, given `command.amount`. | Book, with `cash: Turnover { debit: if debit == Account::Cash { book.cash.debit.plus(amount) } else { book.cash.debit }, credit: if credit == Account::Cash { book.cash.credit.plus(amount) } else { book.cash.credit } }, receivable: Turnover { debit: if debit == Account::LoansReceivable { book.receivable.debit.plus(amount) } else { book.receivable.debit }, credit: if credit == Account::LoansReceivable { book.receivable.credit.plus(amount) } else { book.receivable.credit } }, capital: book.capital` | nothing |
|  | when `command.debit` is `Account::Cash`, when `command.credit` is `Account::Cash`, otherwise | rejected: **Turnover full** | stays |  |
|  | when `command.debit` is `Account::Cash`, when `command.credit` is `Account::LoansReceivable`, if `book.cash.debit.can_add(command.amount) && book.receivable.credit.can_add(command.amount)` | **Posted**. It carries `debit: Account`, given `command.debit`; `credit: Account`, given `command.credit`; `amount: Paise`, given `command.amount`. | as for Posted above | nothing |
|  | when `command.debit` is `Account::Cash`, when `command.credit` is `Account::LoansReceivable`, otherwise | rejected: **Turnover full** | stays |  |
|  | when `command.debit` is `Account::LoansReceivable`, when `command.credit` is `Account::Cash`, if `book.receivable.debit.can_add(command.amount) && book.cash.credit.can_add(command.amount)` | **Posted**. It carries `debit: Account`, given `command.debit`; `credit: Account`, given `command.credit`; `amount: Paise`, given `command.amount`. | as for Posted above | nothing |
|  | when `command.debit` is `Account::LoansReceivable`, when `command.credit` is `Account::Cash`, otherwise | rejected: **Turnover full** | stays |  |
|  | when `command.debit` is `Account::LoansReceivable`, when `command.credit` is `Account::LoansReceivable`, if `book.receivable.debit.can_add(command.amount) && book.receivable.credit.can_add(command.amount)` | **Posted**. It carries `debit: Account`, given `command.debit`; `credit: Account`, given `command.credit`; `amount: Paise`, given `command.amount`. | as for Posted above | nothing |
|  | when `command.debit` is `Account::LoansReceivable`, when `command.credit` is `Account::LoansReceivable`, otherwise | rejected: **Turnover full** | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Posted | `Book { cash: Turnover { debit: Total(0), credit: Total(0) }, receivable: Turnover { debit: Total(0), credit: Total(0) }, capital: Turnover { debit: Total(0), credit: Total(0) } }` | `Post { debit: Account::LoansReceivable, credit: Account::Cash, amount: Paise(5000000) }` |
| rejected: Turnover full | `Book { cash: Turnover { debit: Total(0), credit: Total::MOST }, receivable: Turnover { debit: Total::MOST, credit: Total(0) }, capital: Turnover { debit: Total(0), credit: Total(0) } }` | `Post { debit: Account::LoansReceivable, credit: Account::Cash, amount: Paise(1) }` |

### Adjust

*An accountant's manual entry to the book: money the owners pay into the business or take out of it, between cash and capital. `by` is the accountant who enters it, whom the permit holds to the actor who sends it, and each event names them. A manual entry never touches loans receivable, which only the entries of a loan's events move, so the book still agrees with the loans.* Sent by: Accountant who is `command.by`. It changes `book`, an aggregate alone. Carries: `by: StaffId`, `adjustment: Adjustment`, `amount: Paise`.

| Error | What it means |
|---|---|
| Turnover full | An entry that does not fit in the totals is rejected rather than recorded wrongly: a book that silently dropped or wrapped an amount would no longer balance. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Book (`book`) | when `command.adjustment` is `Adjustment::CapitalPaidIn`, if `book.cash.debit.can_add(command.amount) && book.capital.credit.can_add(command.amount)` | **Capital paid in**: The owners paid money in: cash is debited and capital credited with the amount. It carries `by: StaffId`, given `command.by`; `amount: Paise`, given `command.amount`. | Book, with `cash: Turnover { debit: book.cash.debit.plus(amount), credit: book.cash.credit }, receivable: book.receivable, capital: Turnover { debit: book.capital.debit, credit: book.capital.credit.plus(amount) }` | nothing |
|  | when `command.adjustment` is `Adjustment::CapitalPaidIn`, otherwise | rejected: **Turnover full** | stays |  |
|  | when `command.adjustment` is `Adjustment::CapitalWithdrawn`, if `book.capital.debit.can_add(command.amount) && book.cash.credit.can_add(command.amount)` | **Capital withdrawn**: The owners took money out: capital is debited and cash credited with the amount. It carries `by: StaffId`, given `command.by`; `amount: Paise`, given `command.amount`. | Book, with `cash: Turnover { debit: book.cash.debit, credit: book.cash.credit.plus(amount) }, receivable: book.receivable, capital: Turnover { debit: book.capital.debit.plus(amount), credit: book.capital.credit }` | nothing |
|  | when `command.adjustment` is `Adjustment::CapitalWithdrawn`, otherwise | rejected: **Turnover full** | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Capital paid in | `Book { cash: Turnover { debit: Total(0), credit: Total(0) }, receivable: Turnover { debit: Total(0), credit: Total(0) }, capital: Turnover { debit: Total(0), credit: Total(0) } }` | `Adjust { by: StaffId(3), adjustment: Adjustment::CapitalPaidIn, amount: Paise(10000000) }` |
| Capital withdrawn | `Book { cash: Turnover { debit: Total(10000000), credit: Total(0) }, receivable: Turnover { debit: Total(0), credit: Total(0) }, capital: Turnover { debit: Total(0), credit: Total(10000000) } }` | `Adjust { by: StaffId(3), adjustment: Adjustment::CapitalWithdrawn, amount: Paise(2500000) }` |
| rejected: Turnover full | `Book { cash: Turnover { debit: Total::MOST, credit: Total(0) }, receivable: Turnover { debit: Total(0), credit: Total(0) }, capital: Turnover { debit: Total(0), credit: Total::MOST } }` | `Adjust { by: StaffId(3), adjustment: Adjustment::CapitalPaidIn, amount: Paise(1) }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Book (`before`) | itself (`after`) | `before.cash.debit <= after.cash.debit && before.cash.credit <= after.cash.credit && before.receivable.debit <= after.receivable.debit && before.receivable.credit <= after.receivable.credit && before.capital.debit <= after.capital.debit && before.capital.credit <= after.capital.credit` |

## Where it ends

Book is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

One tree for each external command sent to a book: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor is told: done. No state of the book waits for anything (`waiting`).

### When the accountant sends Adjust

*An accountant's manual entry to the book: money the owners pay into the business or take out of it, between cash and capital. `by` is the accountant who enters it, whom the permit holds to the actor who sends it, and each event names them. A manual entry never touches loans receivable, which only the entries of a loan's events move, so the book still agrees with the loans.*

```mermaid
flowchart LR
    a_Adjust(["Accountant sends<br/>Adjust"])
    o_1_CapitalPaidIn["Capital paid in<br/>Book stays Book"]
    o_2_CapitalWithdrawn["Capital withdrawn<br/>Book stays Book"]
    x_3_rejected{{"rejected:<br/>Turnover full"}}
    a_Adjust --> o_1_CapitalPaidIn
    a_Adjust --> o_2_CapitalWithdrawn
    a_Adjust --> x_3_rejected
```

## Stories

Each story is a `scenario!` that sends a command to a book: one command, sent in a stated context, and everything that follows it, on these values.

### An accountant enters capital paid in

*The owners pay capital in, and an accountant enters it by hand: cash and capital grow by the amount, loans receivable stays as it was, and nothing more is awaited.* The example of Adjust that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: Accountant `StaffId(3)` sends `Adjust { by: StaffId(3), adjustment: Adjustment::CapitalPaidIn, amount: Paise(10000000) }`
- Then, what changes, everything else as it was: `Lender { book: Book { cash: Turnover { debit: Total(10000000), credit: Total(0) }, capital: Turnover { debit: Total(0), credit: Total(10000000) }, ..before } }`
- Events, in order: `Book: Adjust::CapitalPaidIn { by: StaffId(3), amount: Paise(10000000) }`
- Requests to the outside: nothing
- The actor is told: `Done`

### A manual entry that would overflow the book is rejected

*A manual entry that would pass the largest total is rejected, and the book stays as it was.*

- Given, supposed: a context written out, which no command is shown to reach (`supposing`): `Lender { book: Book { cash: Turnover { debit: Total::MOST, credit: Total(0) }, receivable: Turnover { debit: Total(0), credit: Total(0) }, capital: Turnover { debit: Total(0), credit: Total::MOST } }, rest: empty }`
- When: Accountant `StaffId(3)` sends `Adjust { by: StaffId(3), adjustment: Adjustment::CapitalPaidIn, amount: Paise(1) }`
- It is rejected: the decision of Adjust rejects it with Turnover full (`rejected: Adjust::TurnoverFull`).

### A borrower cannot adjust the book

*A borrower cannot enter anything in the book by hand: only an accountant may.*

- When: Borrower `PersonId(1)` sends `Adjust { by: StaffId(3), adjustment: Adjustment::CapitalWithdrawn, amount: Paise(10000000) }`
- The actor may not send this command, and it is turned away (`unauthorized`).

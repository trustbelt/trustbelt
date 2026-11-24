# Loan

*A loan. This example charges no interest, so a borrower owes the principal and nothing else, and what they owe only goes down.*

An aggregate of the bounded context [Lender](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not opened" as p_NotOpened
    state "Outstanding" as p_Outstanding
    state "Closed" as p_Closed
    [*] --> p_NotOpened : a new loan
    p_NotOpened --> p_Outstanding : Open loan<br/>Opened
    p_Outstanding --> p_Outstanding : Repay<br/>Repaid in part
    p_Outstanding --> p_Closed : Repay<br/>Repaid in full
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not opened (start) | The aggregate before the first event: nothing is lent. | nothing |  |  |
| Outstanding | Open: the borrower owes `outstanding` of the `principal` they borrowed. An open loan owes something, so "open" means "money is owed", and never more than was borrowed. | `borrower: PersonId`; `principal: Paise`; `outstanding: Paise` | `outstanding.positive() && outstanding <= principal` | `Outstanding { borrower: PersonId(1), principal: Paise(100), outstanding: Paise(0) }` |
| Closed | Repaid in full: who borrowed, how much, and what was still owed when it closed, which is nothing. A loan that still owes is never closed. | `borrower: PersonId`; `principal: Paise`; `owed: Paise` | `owed.is_nothing()` | `Closed { borrower: PersonId(1), principal: Paise(100), owed: Paise(100) }` |

## Commands

Each command that changes a loan (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Open loan

*Opens a loan for a borrower. Only the reaction to an accepted offer issues it, in the unit of work of the acceptance, so it carries no fact: the acceptance checked what the lender needs to know about the borrower, and the loan is stored under the identifier of the application that was accepted.* An internal command, carried out only by the policy of an event. It is carried out at once after Accepted of [Accept offer](application.md#accept-offer). It creates an aggregate in `loans` under the key `id: LoanId`. Carries: `borrower: PersonId`, `principal: Paise`.

| Error | What it means |
|---|---|
| Nothing to lend | A loan opens only for a principal above zero. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not opened | if `command.principal.is_nothing()` | rejected: **Nothing to lend** | stays |  |
|  | otherwise | **Opened**: The loan is opened, and owes all of its principal. It carries `borrower: PersonId`, given `command.borrower`; `principal: Paise`, given `command.principal`. | Outstanding, with `borrower, principal, outstanding: principal` | reading `{ principal }`: at once: `Post { debit: Account::LoansReceivable, credit: Account::Cash, amount: principal }`; outside: `PayOut(id, principal)`; outside: `TellBorrower(id, Notice::LoanOpened)` |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Opened | `NotOpened` | `OpenLoan { borrower: PersonId(1), principal: Paise(5000000) }` |
| rejected: Nothing to lend | `NotOpened` | `OpenLoan { borrower: PersonId(1), principal: Paise(0) }` |

### Repay

*A repayment. `by` is who repays, whom the permit holds to the actor who sends it. It starts the chain that posts the repayment to the book, so it carries the one fact the chain needs: whether the book has room for the entry, which the unit of work checks against the book.* Sent by: Borrower who is `command.by`. It changes an aggregate of `loans` under the key `id: LoanId`. Carries: `by: PersonId`, `amount: Paise`, `room: BookRoom` (from facts: the application reads it from the context, and the fact of the command holds it true).

| Error | What it means |
|---|---|
| Not open | A closed loan owes nothing. |
| Not the borrower | Only the borrower repays. |
| Nothing paid | A repayment of nothing is no repayment. |
| More than owed | An overpayment would have to be refunded, which this example does not model. `owed` is what is owed, the most the borrower may repay. It carries `owed: Paise`. |
| Book full | The book cannot take the repayment's entry: a turnover would pass the largest total. It is rare, and an accountant must hear of it, since the money is not taken until the book has room. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Outstanding (`loan`) | if `command.by != loan.borrower` | rejected: **Not the borrower** | stays |  |
|  | else if `command.amount.is_nothing()` | rejected: **Nothing paid** | stays |  |
|  | else if `command.amount > loan.outstanding` | rejected: **More than owed**. It carries `owed: Paise`, given `loan.outstanding`. | stays |  |
|  | else if `command.room == BookRoom::Full` | rejected: **Book full** | stays |  |
|  | else if `command.amount == loan.outstanding` | **Repaid in full**: All that is owed is repaid: the loan is closed, owing what is left, which its invariant says is nothing. It carries `amount: Paise`, given `command.amount`. | Closed, with `borrower: loan.borrower, principal: loan.principal, owed: loan.outstanding.less(amount)` | reading `{ amount }`: at once: `Post { debit: Account::Cash, credit: Account::LoansReceivable, amount }`; outside: `TellBorrower(id, Notice::RepaymentReceived)`; outside: `TellBorrower(id, Notice::LoanClosed)` |
|  | otherwise | **Repaid in part**: Less than is owed is repaid: the loan stays open, owing the rest. It carries `amount: Paise`, given `command.amount`. | Outstanding, with `borrower: loan.borrower, principal: loan.principal, outstanding: loan.outstanding.less(amount)` | reading `{ amount }`: at once: `Post { debit: Account::Cash, credit: Account::LoansReceivable, amount }`; outside: `TellBorrower(id, Notice::RepaymentReceived)` |
| Closed | always | rejected: **Not open** | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Repaid in part | `Outstanding { borrower: PersonId(1), principal: Paise(5000000), outstanding: Paise(5000000) }` | `Repay { by: PersonId(1), amount: Paise(1000000), room: BookRoom::HasRoom }` |
| Repaid in full | `Outstanding { borrower: PersonId(1), principal: Paise(5000000), outstanding: Paise(5000000) }` | `Repay { by: PersonId(1), amount: Paise(5000000), room: BookRoom::HasRoom }` |
| rejected: Not open | `Closed { borrower: PersonId(1), principal: Paise(5000000), owed: Paise(0) }` | `Repay { by: PersonId(1), amount: Paise(1000000), room: BookRoom::HasRoom }` |
| rejected: Not the borrower | `Outstanding { borrower: PersonId(1), principal: Paise(5000000), outstanding: Paise(5000000) }` | `Repay { by: PersonId(2), amount: Paise(1000000), room: BookRoom::HasRoom }` |
| rejected: Nothing paid | `Outstanding { borrower: PersonId(1), principal: Paise(5000000), outstanding: Paise(5000000) }` | `Repay { by: PersonId(1), amount: Paise(0), room: BookRoom::HasRoom }` |
| rejected: More than owed, carrying `owed: Paise(5000000)` | `Outstanding { borrower: PersonId(1), principal: Paise(5000000), outstanding: Paise(5000000) }` | `Repay { by: PersonId(1), amount: Paise(6000000), room: BookRoom::HasRoom }` |
| rejected: Book full | `Outstanding { borrower: PersonId(1), principal: Paise(5000000), outstanding: Paise(5000000) }` | `Repay { by: PersonId(1), amount: Paise(1000000), room: BookRoom::Full }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not opened | itself, Outstanding, Closed |  |
| Outstanding (`before`) | itself (`after`) | `after.borrower == before.borrower && after.principal == before.principal && after.outstanding <= before.outstanding` |
| Outstanding (`before`) | Closed (`after`) | `after.borrower == before.borrower && after.principal == before.principal` |
| Closed (`before`) | itself (`after`) | `after.borrower == before.borrower && after.principal == before.principal && after.owed == before.owed` |

## Where it ends

Loan is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

One tree for each external command sent to a loan: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor is told: done. No state of the loan waits for anything (`waiting`).

### When the borrower sends Repay

*A repayment. `by` is who repays, whom the permit holds to the actor who sends it. It starts the chain that posts the repayment to the book, so it carries the one fact the chain needs: whether the book has room for the entry, which the unit of work checks against the book.*

```mermaid
flowchart LR
    a_Repay(["Borrower sends<br/>Repay"])
    o_1_RepaidInFull["Repaid in full<br/>Loan becomes Closed"]
    o_1_1_Posted["Posted<br/>Book stays Book"]
    r_1_2_TellBorrower[/"Tell borrower"/]
    r_1_3_TellBorrower[/"Tell borrower"/]
    o_2_RepaidInPart["Repaid in part<br/>Loan stays Outstanding"]
    o_2_1_Posted["Posted<br/>Book stays Book"]
    r_2_2_TellBorrower[/"Tell borrower"/]
    x_3_rejected{{"rejected:<br/>Not the borrower<br/>Nothing paid<br/>More than owed<br/>Book full<br/>Not open"}}
    a_Repay --> o_1_RepaidInFull
    o_1_RepaidInFull ==>|"at once: Post"| o_1_1_Posted
    o_1_RepaidInFull -.->|"asks outside"| r_1_2_TellBorrower
    o_1_RepaidInFull -.->|"asks outside"| r_1_3_TellBorrower
    a_Repay --> o_2_RepaidInPart
    o_2_RepaidInPart ==>|"at once: Post"| o_2_1_Posted
    o_2_RepaidInPart -.->|"asks outside"| r_2_2_TellBorrower
    a_Repay --> x_3_rejected
```

Also rejected when no loan stands under its key.

The facts it carries about other aggregates, which the unit of work checks against what is stored before any step (`facts`): *Whether the book has room for the repayment's entry, as the command says: the fact reads the book, on the two sides the entry posts to.* They read: the aggregate alone `book`.

```rust
(command.room == BookRoom::HasRoom)
    == (book.cash.debit.can_add(command.amount) && book.receivable.credit.can_add(command.amount))
```

## Stories

Each story is a `scenario!` that sends a command to a loan: one command, sent in a stated context, and everything that follows it, on these values.

### A repayment posts to the book in the same command

*A repayment of twenty thousand rupees is posted to the book in the same command; thirty thousand rupees remain owed.* The example of Repay that the context names (`shown by`).

- Given: where the story "[Accepting an offer opens the loan and posts it in the same unit of work](application.md#accepting-an-offer-opens-the-loan-and-posts-it-in-the-same-unit-of-work)" ends (`after accepting_an_offer_opens_the_loan_and_posts_it_in_the_same_unit_of_work`)
- When: Borrower `PersonId(1)` sends `Repay(LoanId { application: ApplicationId(10) }) { by: PersonId(1), amount: Paise(2000000), room: BookRoom::HasRoom }`
- Then, what changes, everything else as it was: `Lender { loans: { LoanId { application: ApplicationId(10) } => Loan::Outstanding { outstanding: Paise(3000000), ..before } }, book: Book { cash: Turnover { debit: Total(2000000), credit: Total(5000000) }, receivable: Turnover { debit: Total(5000000), credit: Total(2000000) }, ..before } }`
- Events, in order: `Loan(LoanId { application: ApplicationId(10) }): Repay::RepaidInPart { amount: Paise(2000000) }`, `Book: Post::Posted { debit: Account::Cash, credit: Account::LoansReceivable, amount: Paise(2000000) }`
- Requests to the outside: `TellBorrower(LoanId { application: ApplicationId(10) }, Notice::RepaymentReceived)`
- The actor is told: `Done`

### Paying everything closes the loan

*Paying the thirty thousand rupees left closes the loan, which owes nothing, and the book shows nothing owed.*

- Given: where the story "[A repayment posts to the book in the same command](#a-repayment-posts-to-the-book-in-the-same-command)" ends (`after a_repayment_posts_to_the_book_in_the_same_command`)
- When: Borrower `PersonId(1)` sends `Repay(LoanId { application: ApplicationId(10) }) { by: PersonId(1), amount: Paise(3000000), room: BookRoom::HasRoom }`
- Then, what changes, everything else as it was: `Lender { loans: { LoanId { application: ApplicationId(10) } => Loan::Closed { borrower: PersonId(1), principal: Paise(5000000), owed: Paise(0) } }, book: Book { cash: Turnover { debit: Total(5000000), credit: Total(5000000) }, receivable: Turnover { debit: Total(5000000), credit: Total(5000000) }, ..before } }`
- Events, in order: `Loan(LoanId { application: ApplicationId(10) }): Repay::RepaidInFull { amount: Paise(3000000) }`, `Book: Post::Posted { debit: Account::Cash, credit: Account::LoansReceivable, amount: Paise(3000000) }`
- Requests to the outside: `TellBorrower(LoanId { application: ApplicationId(10) }, Notice::RepaymentReceived)`, `TellBorrower(LoanId { application: ApplicationId(10) }, Notice::LoanClosed)`
- The actor is told: `Done`

### A repayment in part leaves the rest owed

*A repayment of ten thousand rupees leaves forty thousand owed, and the book shows it repaid.*

- Given: where the story "[Accepting an offer opens the loan and posts it in the same unit of work](application.md#accepting-an-offer-opens-the-loan-and-posts-it-in-the-same-unit-of-work)" ends (`after accepting_an_offer_opens_the_loan_and_posts_it_in_the_same_unit_of_work`)
- When: Borrower `PersonId(1)` sends `Repay(LoanId { application: ApplicationId(10) }) { by: PersonId(1), amount: Paise(1000000), room: BookRoom::HasRoom }`
- Then, what changes, everything else as it was: `Lender { loans: { LoanId { application: ApplicationId(10) } => Loan::Outstanding { outstanding: Paise(4000000), ..before } }, book: Book { cash: Turnover { debit: Total(1000000), credit: Total(5000000) }, receivable: Turnover { debit: Total(5000000), credit: Total(1000000) }, ..before } }`
- Events, in order: `Loan(LoanId { application: ApplicationId(10) }): Repay::RepaidInPart { amount: Paise(1000000) }`, `Book: Post::Posted { debit: Account::Cash, credit: Account::LoansReceivable, amount: Paise(1000000) }`
- Requests to the outside: `TellBorrower(LoanId { application: ApplicationId(10) }, Notice::RepaymentReceived)`
- The actor is told: `Done`

### Repaying more than is owed is rejected

*Repaying forty thousand rupees when thirty thousand are owed is rejected, and the error carries what is owed.*

- Given: where the story "[A repayment posts to the book in the same command](#a-repayment-posts-to-the-book-in-the-same-command)" ends (`after a_repayment_posts_to_the_book_in_the_same_command`)
- When: Borrower `PersonId(1)` sends `Repay(LoanId { application: ApplicationId(10) }) { by: PersonId(1), amount: Paise(4000000), room: BookRoom::HasRoom }`
- It is rejected: the decision of Repay rejects it with More than owed, carrying `owed: Paise(3000000)` (`rejected: Repay::MoreThanOwed { owed: Paise(3000000) }`).

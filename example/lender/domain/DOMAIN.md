# Lender

*The whole lender: every person, application and loan by identifier, the list of the loans in the order they were opened, and the book.*

Generated from the blocks of `lender-domain` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

## The whole bounded context

Who sends what, which aggregate it changes, what is carried out at once, and what the lender asks of the outside.

```mermaid
flowchart TB
    c_Borrower(["Borrower"])
    c_Underwriter(["Underwriter"])
    c_Accountant(["Accountant"])
    c_System(["System"])
    s_Person["Person"]
    s_Application["Application"]
    s_Loan["Loan"]
    s_Book["Book"]
    out_Lender(["Outside the lender"])
    c_Borrower -->|"Apply<br/>Accept offer"| s_Application
    c_Borrower -->|"Repay"| s_Loan
    c_Underwriter -->|"Decide"| s_Application
    c_Accountant -->|"Adjust"| s_Book
    c_System -->|"Register"| s_Person
    c_System -->|"Record kyc<br/>Record score<br/>Expire"| s_Application
    s_Application ==>|"Open loan"| s_Loan
    s_Application -.->|"Tell applicant<br/>Ask kyc<br/>Wake on<br/>Ask bureau<br/>Ask underwriter"| out_Lender
    s_Loan ==>|"Post"| s_Book
    s_Loan -.->|"Pay out<br/>Tell borrower"| out_Lender
```

A solid arrow is a command an actor sends; a thick one, a command carried out at once in the same unit of work ("attempted" where its rejection leaves no trace and the rest goes on); a dotted one, a request to the outside or a command put off ("later").

| Actor | Carries who it is | What it is | Sends |
|---|---|---|---|
| Borrower | `PersonId` | A signed-in borrower, acting for themself: the person they are signed in as. | Apply, Accept offer, Repay |
| Underwriter | `StaffId` | A signed-in underwriter of the lender: the member of staff they are signed in as. | Decide |
| Accountant | `StaffId` | A signed-in accountant of the lender: the member of staff they are signed in as. | Adjust |
| System | nothing | The lender's own system: a registration, a timer, or an external system's answer. A reaction is no actor: the commands it issues are permitted to nobody. | Register, Record kyc, Record score, Expire |

An actor that carries who it is stands for one person or system, which a permit names: `sent by Borrower(command.applicant)` of Apply.

What the lender holds:

| Field | Holds | Under the key |
|---|---|---|
| `people` | Person | `PersonId` |
| `applications` | Application | `ApplicationId` |
| `loans` | Loan | `LoanId`; the keys are listed in `opened`, in the order their aggregates were created |
| `book` | Book | none: an aggregate alone |

`loans`: A loan is stored under the identifier of the application it was opened from. The list is bookkeeping for the invariants, not an aggregate of the bounded context: it gives the loans an order to add them up in.

What the lender asks of the outside, and the external commands that answer each (`requests`). An answer is carried out under the place of its request, and a command that does not answer the request there is refused.

| Request | What it asks | Carries | Answered by |
|---|---|---|---|
| Ask kyc | Ask the KYC provider to check the applicant's documents. | `ApplicationId` | Record kyc |
| Ask bureau | Ask the credit bureau for the applicant's score. | `ApplicationId` | Record score |
| Ask underwriter | Put the application in an underwriter's queue. | `ApplicationId` | Decide |
| Wake on | Wake the application on this day, its due day: it expires then if it still waits. | `ApplicationId`, `Day` | Expire |
| Tell applicant | Tell the applicant of an application. | `ApplicationId`, `Notice` | Accept offer |
| Pay out | Pay the principal out to the borrower's bank account. | `LoanId`, `Paise` | nothing |
| Tell borrower | Tell the borrower of a loan. | `LoanId`, `Notice` | nothing |

What each state waits for, and the requests that bring the answer (`waiting`). The actor of a command is told what the aggregate it was sent to then waits for, and every event that leaves an aggregate in such a state sends the requests of its row. Every state but the initial and the terminal ones is named here, with what it waits for or with nothing; an initial or a terminal state waits for nothing.

| While | Waits for | What it means | Carries | Asked by |
|---|---|---|---|---|
| the application `Application(id)` is Awaiting kyc (`application`) | Awaiting kyc `AwaitingKyc(id, application.due)` | The application waits for the KYC provider until this day. | `ApplicationId`, `Day` | Ask kyc `AskKyc(id)`; Wake on `WakeOn(id, application.due)` |
| the application `Application(id)` is Scoring (`application`) | Scoring `Scoring(id, application.due)` | The application waits for the credit bureau's score until this day. | `ApplicationId`, `Day` | Ask bureau `AskBureau(id)`; Wake on `WakeOn(id, application.due)` |
| the application `Application(id)` is Awaiting decision (`application`) | Awaiting decision `AwaitingDecision(id, application.due)` | The application waits for an underwriter's decision until this day. | `ApplicationId`, `Day` | Ask underwriter `AskUnderwriter(id)`; Wake on `WakeOn(id, application.due)` |
| the application `Application(id)` is Offered (`application`) | Offered `Offered(id, application.due)` | An offer waits for the applicant, who was told of it, until this day. | `ApplicationId`, `Day` | Tell applicant `TellApplicant(id, Notice::OfferMade)`; Wake on `WakeOn(id, application.due)` |
| the person `Person(id)` is Registered | nothing |  |  |  |
| the loan `Loan(id)` is Outstanding or Closed | nothing |  |  |  |

## The aggregates

Each aggregate has a file of its own: its diagram and its states, each command that changes it, what happens when each of its external commands is sent, and the stories whose command it handles.

- [Person](DOMAIN/person.md): A person: not registered yet, so the lender knows nothing of them, or registered with the digest of their PAN.
- [Application](DOMAIN/application.md): An application. Each state holds what the application has there: who applied and what they asked once they applied, the attempts while it waits for KYC, a due day while it waits for someone, the terms once an offer is made. An application declined or expired still holds who applied and what they asked, so that a fact about the applicant can be checked wherever the application has one.
- [Loan](DOMAIN/loan.md): A loan. This example charges no interest, so a borrower owes the principal and nothing else, and what they owe only goes down.
- [Book](DOMAIN/book.md): The book: the turnover of each account, cash, loans receivable and capital (the owners' money in the business). It keeps the turnover of each account, not the entries. It balances: everything debited equals everything credited; a book that does not balance has lost or invented money somewhere.

## The invariants of the bounded context

Each invariant holds after every external command, once everything its chain carries out at once is done. Beside each stands a context it refuses, in which every aggregate keeps the invariant of its state.

| Invariant | What it says | As written | A context it refuses |
|---|---|---|---|
| One person per pan | No two registered people share a PAN digest. A PAN is the tax identity of one person; two records with the same PAN would let one person escape the limit of one open loan. | `forall \|a: PersonId, b: PersonId\| people.has(a) && people.has(b) && pan_of(people.at(a)) is Some && pan_of(people.at(a)) == pan_of(people.at(b)) ==> a == b` | `{ people: { PersonId(1) => Person::Registered { pan: PanDigest { high: DigestHalf(1), low: DigestHalf(2) } }, PersonId(2) => Person::Registered { pan: PanDigest { high: DigestHalf(1), low: DigestHalf(2) } } }, rest: empty }` |
| One open loan per person | A person has at most one open loan. The lender's credit policy limits how much one person owes it, and the limit is one loan at a time. | `forall \|a: LoanId, b: LoanId\| loans.has(a) && loans.has(b) && open_borrower(loans.at(a)) is Some && open_borrower(loans.at(a)) == open_borrower(loans.at(b)) ==> a == b` | `{ loans: { LoanId { application: ApplicationId(1) } => Loan::Outstanding { borrower: PersonId(1), principal: Paise(100), outstanding: Paise(100) }, LoanId { application: ApplicationId(2) } => Loan::Outstanding { borrower: PersonId(1), principal: Paise(100), outstanding: Paise(100) } }, opened: [LoanId { application: ApplicationId(1) }, LoanId { application: ApplicationId(2) }], rest: empty }` |
| Every loan was accepted | Every loan came from an application that its borrower accepted, with an offer of exactly its principal. The lender lends nothing that a person did not apply for, pass the checks for, and sign. One application gives at most one loan, because a loan is stored under its application's identifier. | `forall \|loan: LoanId\| loans.has(loan) ==> was_accepted(applications, loan, loans.at(loan))` | `{ loans: { LoanId { application: ApplicationId(1) } => Loan::Outstanding { borrower: PersonId(1), principal: Paise(100), outstanding: Paise(100) } }, opened: [LoanId { application: ApplicationId(1) }], rest: empty }` |
| Receivable matches loans | What the book says borrowers owe is what the loans say they owe. A difference means money lent or repaid without its entry, or an entry without the loan it belongs to; an auditor checks this first. It is broken inside a command, between the step that opens or repays a loan and the step that posts its entry; it holds again once the whole chain is carried out, and that is where it is proved. A closed loan owes nothing, by the invariant of its state, so this invariant counts nothing for it. | `receivable_balance(book) == outstanding_of(loans, opened)` | `{ applications: { ApplicationId(1) => Application::Accepted { applicant: PersonId(1), terms: Terms { principal: Paise(100) } } }, loans: { LoanId { application: ApplicationId(1) } => Loan::Outstanding { borrower: PersonId(1), principal: Paise(100), outstanding: Paise(100) } }, opened: [LoanId { application: ApplicationId(1) }], rest: empty }` |

How each external command is proved to keep the invariants: in one step, where its row in `commands` names no lemma and the block writes the proof, or by a proof written by hand, which the row names after `proved by`:

| Command | Proved |
|---|---|
| Register | in one step |
| Apply | in one step |
| Record kyc | in one step |
| Record score | in one step |
| Decide | in one step |
| Accept offer | by hand, in `lemma_accepting_an_offer_keeps_the_invariants` |
| Expire | in one step |
| Repay | by hand, in `lemma_repaying_keeps_the_invariants` |
| Adjust | in one step |

## The helper formulas

A condition above may call a formula written by hand beside the blocks, a `spec fn`; what the formula says is part of the condition. Each such formula is here, with its doc comment and as written, and so is each formula one of them calls.

### `pan_of`

The digest of the PAN a registered person gave, and `None` for a person not registered.

```rust
pub open spec fn pan_of(person: Person) -> Option<PanDigest> {
    match person {
        Person::NotRegistered => None,
        Person::Registered(registered) => Some(registered.pan),
    }
}
```

### `open_borrower`

The borrower of a loan that is open, and `None` for a loan not opened or closed.

```rust
pub open spec fn open_borrower(loan: Loan) -> Option<PersonId> {
    match loan {
        Loan::NotOpened => None,
        Loan::Outstanding(open) => Some(open.borrower),
        Loan::Closed(_) => None,
    }
}
```

### `accepted_for`

Whether the application is accepted by `borrower`, with an offer of exactly `principal`.

```rust
pub open spec fn accepted_for(
    application: Application,
    borrower: PersonId,
    principal: Paise,
) -> bool {
    match application {
        Application::Accepted(accepted) => accepted.applicant == borrower && accepted.terms
            == Terms { principal },
        Application::NotApplied
        | Application::AwaitingKyc(_)
        | Application::Scoring(_)
        | Application::AwaitingDecision(_)
        | Application::Offered(_)
        | Application::Declined(_)
        | Application::Expired(_) => false,
    }
}
```

### `accepted`

Whether the application stored under `application` exists, and `borrower` accepted it with an offer of exactly `principal`.

```rust
pub open spec fn accepted(
    applications: Map<ApplicationId, Application>,
    application: ApplicationId,
    borrower: PersonId,
    principal: Paise,
) -> bool {
    &&& applications.contains_key(application)
    &&& accepted_for(applications[application], borrower, principal)
}
```

### `was_accepted`

Whether the loan stored under `id` was lent on the application `id` names, which the loan's borrower accepted with an offer of exactly the loan's principal. It is false for a loan not opened: that lent nothing, so no application gave it.

```rust
pub open spec fn was_accepted(
    applications: Map<ApplicationId, Application>,
    id: LoanId,
    loan: Loan,
) -> bool {
    match loan {
        Loan::NotOpened => false,
        Loan::Outstanding(open) => accepted(
            applications,
            id.application,
            open.borrower,
            open.principal,
        ),
        Loan::Closed(closed) => accepted(
            applications,
            id.application,
            closed.borrower,
            closed.principal,
        ),
    }
}
```

### `owed`

What a loan still owes: what an open loan owes, what a closed one owed when it closed, which the invariant of its state says is nothing, and nothing for a loan not opened.

```rust
pub open spec fn owed(loan: Loan) -> int {
    match loan {
        Loan::NotOpened => Total::NOTHING.spec_count(),
        Loan::Outstanding(open) => open.outstanding.spec_count() as int,
        Loan::Closed(closed) => closed.owed.spec_count() as int,
    }
}
```

### `outstanding_of`

What the loans listed in `ids` owe, added up: the sum, along `ids`, of what each loan owes.

```rust
pub open spec fn outstanding_of(loans: Map<LoanId, Loan>, ids: Seq<LoanId>) -> int {
    sum_along(loans, ids, |loan: Loan| owed(loan))
}
```

### `receivable_balance`

What borrowers owe, as the book says: debits less credits of loans receivable.

```rust
pub open spec fn receivable_balance(book: Book) -> int {
    book.receivable.debit.spec_count() - book.receivable.credit.spec_count()
}
```

## The value objects

Every number and text of the domain has a type of its own (`value_objects!`).

| Value object | What it is | Made of | Named constants | Operations |
|---|---|---|---|---|
| `Kyc` | The KYC provider's answer about the applicant's documents. | one of: `Verified` (The documents are readable and match the applicant.), `Unreadable` (The documents cannot be read; the applicant may send them again.), `Mismatch` (The documents belong to someone else, or do not match the PAN.) |  |  |
| `Bureau` | The credit bureau's answer about the applicant. | one of: `Scored { score: Score }`, `NoRecord` (The bureau knows nothing of the applicant, which is common for a first loan.) |  |  |
| `PanUse` | Fact: whether a PAN is already registered to someone. | one of: `Free`, `Taken` |  |  |
| `OpenLoans` | Fact: whether the applicant already has an open loan. | one of: `HasNone`, `HasOne` |  |  |
| `BookRoom` | Fact: whether the book can take the entry a command's chain posts, or a turnover would pass the largest total it holds. | one of: `HasRoom`, `Full` |  |  |
| `Decision` | An underwriter's decision on an application the score did not settle. | one of: `Approve`, `Decline` |  |  |
| `Paise` | An amount of Indian rupees in paise, the smallest unit: one rupee is 100 paise. Money is a whole number of paise, so no amount is ever rounded. | a number, `u64` |  | `fn positive(self) -> bool { self > 0 }` (Some money, not nothing.)<br/>`fn is_nothing(self) -> bool { self == 0 }`<br/>`fn less(self, other: Paise) -> Paise { if other <= self { self - other } else { self } }` (What is left once `other` is taken away; where `other` is more, which no decision gives, the amount as it is.)<br/>`fn count(self) -> nat { self }` |
| `Total` | A running total of many amounts, in paise. It is wider than one amount so that it holds the sum of very many of them. | a number, `u128` | `NOTHING = 0`<br/>`MOST = 340282366920938463463374607431768211455` (The largest total.) | `fn can_add(self, amount: Paise) -> bool { amount <= MOST - self }` (Whether `amount` can be added without passing the largest total.)<br/>`fn plus(self, amount: Paise) -> Total { if amount <= MOST - self { self + amount } else { self } }` (The total with `amount` added, or the total as it is where it would pass the largest.)<br/>`fn count(self) -> int { self }` |
| `Day` | A calendar day, counted from a fixed first day. | a number, `u32` | `LAST = 4294967295` (The last countable day.) | `fn later_by(self, wait: Days) -> Day { if wait <= LAST - self { self + wait } else { LAST } }` (The day `wait` days after this one. A wait past the last countable day ends on it, so a due day is never earlier than the day it was set.) |
| `Days` | A number of days to wait. | a number, `u32` |  |  |
| `PersonId` | A person, as the lender knows them. | a number, `u64` |  |  |
| `ApplicationId` | One application for a loan. | a number, `u64` |  |  |
| `StaffId` | A member of the lender's staff. | a number, `u64` |  |  |
| `DigestHalf` | One half of a SHA-256 digest. | a number, `u128` |  |  |
| `Score` | A credit score as a bureau reports it, for example 300 to 900 for CIBIL. | a number, `u16` |  |  |
| `Attempts` | How many more times the applicant may send their KYC documents. | a number, `u8` | `ALLOWED = 3` (How many times an applicant may send unreadable KYC documents before the application is declined. The bound is what makes the KYC loop end.) | `fn at_least_one(self) -> bool { self >= 1 }`<br/>`fn more_than_one(self) -> bool { self > 1 }`<br/>`fn one_fewer(self) -> Attempts { if self > 0 { self - 1 } else { self } }`<br/>`fn count(self) -> nat { self }` |
| `LoanId` | A loan, named by the application it was opened from. One application gives at most one loan because the loan's identifier is the application's: a second loan from the same application would need an identifier that is already taken. | a record: `application: ApplicationId` |  |  |
| `PanDigest` | The SHA-256 digest of a Permanent Account Number, in two halves. The lender stores the digest and never the PAN itself, and still recognises the same PAN when it is given twice. | a record: `high: DigestHalf`, `low: DigestHalf` |  |  |
| `Terms` | What the lender offers: the principal it lends. This example charges no interest. | a record: `principal: Paise` |  |  |
| `Turnover` | Everything ever debited to an account of the book, and everything ever credited to it. | a record: `debit: Total`, `credit: Total` |  |  |
| `Account` | An account of the book that the entries of a loan's events post to. The third account, capital, is moved only by an accountant's manual entry (`Adjustment`). | one of: `Cash` (The lender's money in the bank.), `LoansReceivable` (What borrowers owe the lender.) |  |  |
| `Adjustment` | What an accountant's manual entry moves: the owners' money, between cash and capital. | one of: `CapitalPaidIn` (The owners pay money into the business.), `CapitalWithdrawn` (The owners take money out of the business.) |  |  |
| `Notice` | What the lender tells a person. | one of: `ApplicationReceived`, `SendKycAgain`, `OfferMade`, `ApplicationDeclined`, `ApplicationExpired`, `LoanOpened`, `RepaymentReceived`, `LoanClosed` |  |  |

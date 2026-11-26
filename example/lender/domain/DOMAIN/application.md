# Application

*An application. Each state holds what the application has there: who applied and what they asked once they applied, the attempts while it waits for KYC, a due day while it waits for someone, the terms once an offer is made. An application declined or expired still holds who applied and what they asked, so that a fact about the applicant can be checked wherever the application has one.*

An aggregate of the bounded context [Lender](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

Drawn in two: how it moves, then how it ends.

```mermaid
stateDiagram-v2
    direction TB
    state "Not applied" as p_NotApplied
    state "Awaiting kyc" as p_AwaitingKyc
    state "Scoring" as p_Scoring
    state "Awaiting decision" as p_AwaitingDecision
    state "Offered" as p_Offered
    [*] --> p_NotApplied : a new application
    p_NotApplied --> p_AwaitingKyc : Apply<br/>Applied
    p_AwaitingKyc --> p_Scoring : Record kyc<br/>Verified
    p_AwaitingKyc --> p_AwaitingKyc : Record kyc<br/>Asked again
    p_Scoring --> p_Offered : Record score<br/>Offered for good score
    p_Scoring --> p_AwaitingDecision : Record score<br/>Referred for middling<br/>score<br/>Referred for no record
    p_AwaitingDecision --> p_Offered : Decide<br/>Approved
```

```mermaid
stateDiagram-v2
    direction LR
    state "Awaiting kyc" as p_AwaitingKyc
    state "Scoring" as p_Scoring
    state "Awaiting decision" as p_AwaitingDecision
    state "Offered" as p_Offered
    state "Accepted" as p_Accepted
    state "Declined" as p_Declined
    state "Expired" as p_Expired
    p_AwaitingKyc --> p_Declined : Record kyc<br/>Declined on last attempt<br/>Declined for mismatch
    p_Scoring --> p_Declined : Record score<br/>Declined for poor score
    p_AwaitingDecision --> p_Declined : Decide<br/>Declined
    p_Offered --> p_Accepted : Accept offer<br/>Accepted
    p_AwaitingKyc --> p_Expired : Expire<br/>Expired
    p_Scoring --> p_Expired : Expire<br/>Expired
    p_AwaitingDecision --> p_Expired : Expire<br/>Expired
    p_Offered --> p_Expired : Expire<br/>Expired
    p_Accepted --> [*]
    p_Declined --> [*]
    p_Expired --> [*]
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not applied (start) | Nobody applied yet: the aggregate before the first event. | nothing |  |  |
| Awaiting kyc | Waiting for the KYC provider to check the applicant's documents until `due`. It asks for some money, or the lender would open a loan of nothing, and has an attempt left, or it could never be verified. | `applicant: PersonId`; `asked: Paise`; `attempts: Attempts`; `due: Day` | `asked.positive() && attempts.at_least_one()` | `AwaitingKyc { applicant: PersonId(1), asked: Paise(100), attempts: Attempts(0), due: Day(10) }` |
| Scoring | Waiting for the credit bureau's answer until `due`. | `applicant: PersonId`; `asked: Paise`; `due: Day` | `asked.positive()` | `Scoring { applicant: PersonId(1), asked: Paise(0), due: Day(10) }` |
| Awaiting decision | Waiting for an underwriter until `due`, because the score did not settle it. | `applicant: PersonId`; `asked: Paise`; `due: Day` | `asked.positive()` | `AwaitingDecision { applicant: PersonId(1), asked: Paise(0), due: Day(10) }` |
| Offered | An offer of `terms` waits for the applicant until `due`. An offer lends what was asked, so a loan opened from it lends what the applicant asked for and nothing else. | `applicant: PersonId`; `asked: Paise`; `terms: Terms`; `due: Day` | `asked.positive() && terms.principal == asked` | `Offered { applicant: PersonId(1), asked: Paise(100), terms: Terms { principal: Paise(200) }, due: Day(10) }` |
| Accepted (end) | The applicant accepted the offer of `terms`, which lends some money. A loan may be opened from it. | `applicant: PersonId`; `terms: Terms` | `terms.principal.positive()` | `Accepted { applicant: PersonId(1), terms: Terms { principal: Paise(0) } }` |
| Declined (end) | Declined: it still holds who applied and what they asked. | `applicant: PersonId`; `asked: Paise` | `asked.positive()` | `Declined { applicant: PersonId(1), asked: Paise(0) }` |
| Expired (end) | A waiting state passed its due day. | `applicant: PersonId`; `asked: Paise` | `asked.positive()` | `Expired { applicant: PersonId(1), asked: Paise(0) }` |

## Commands

Each command that changes an application (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Apply

*A borrower asks for an amount. The most the lender lends on one application and how long the KYC provider has to answer are policy data the command carries.* Sent by: Borrower who is `command.applicant`. It creates an aggregate in `applications` under the key `id: ApplicationId`. Carries: `applicant: PersonId`, `asked: Paise`, `maximum: Paise`, `today: Day`, `wait: Days`.

| Error | What it means |
|---|---|
| Nothing asked | An application asks for something. |
| Above maximum | An application asks for no more than the lender lends on one application. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not applied | if `command.asked.is_nothing()` | rejected: **Nothing asked** | stays |  |
|  | else if `command.asked > command.maximum` | rejected: **Above maximum** | stays |  |
|  | otherwise | **Applied**: The borrower applies: the KYC provider is asked next, and must answer by `due`. It carries `applicant: PersonId`, given `command.applicant`; `asked: Paise`, given `command.asked`; `due: Day`, given `command.today.later_by(command.wait)`. | Awaiting kyc, with `applicant, asked, attempts: Attempts::ALLOWED, due` | reading `{ due }`: outside: `TellApplicant(id, Notice::ApplicationReceived)`; outside: `AskKyc(id)`; outside: `WakeOn(id, due)` |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Applied | `NotApplied` | `Apply { applicant: PersonId(1), asked: Paise(5000000), maximum: Paise(50000000), today: Day(100), wait: Days(7) }` |
| rejected: Nothing asked | `NotApplied` | `Apply { applicant: PersonId(1), asked: Paise(0), maximum: Paise(50000000), today: Day(100), wait: Days(7) }` |
| rejected: Above maximum | `NotApplied` | `Apply { applicant: PersonId(1), asked: Paise(60000000), maximum: Paise(50000000), today: Day(100), wait: Days(7) }` |

### Record kyc

*The KYC provider's answer, and how long the next party, the bureau or the applicant, has to answer. Unreadable documents are asked for again while attempts remain, and declined on the last: this is the bounded loop of the process. A late answer, after the application moved on, changes nothing; an answer is never rejected.* Sent by: System. It changes an aggregate of `applications` under the key `id: ApplicationId`. Carries: `answer: Kyc`, `today: Day`, `wait: Days`. Its decision never rejects it (`errors: none`); the frame rejects it where no application stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Awaiting kyc (`application`) | when `command.answer` is `Kyc::Verified` | **Verified**: The documents are verified: the bureau is asked next, and must answer by `due`. It carries `due: Day`, given `command.today.later_by(command.wait)`. | Scoring, with `applicant: application.applicant, asked: application.asked, due` | reading `{ due }`: outside: `AskBureau(id)`; outside: `WakeOn(id, due)` |
|  | when `command.answer` is `Kyc::Unreadable`, if `application.attempts.more_than_one()` | **Asked again**: The documents could not be read and attempts remain: the applicant is asked again by `due`, with one attempt fewer. It carries `due: Day`, given `command.today.later_by(command.wait)`. | Awaiting kyc, with `applicant: application.applicant, asked: application.asked, attempts: application.attempts.one_fewer(), due` | reading `{ due }`: outside: `TellApplicant(id, Notice::SendKycAgain)`; outside: `AskKyc(id)`; outside: `WakeOn(id, due)` |
|  | when `command.answer` is `Kyc::Unreadable`, otherwise | **Declined on last attempt**: The documents could not be read on the last attempt: the application is declined. | Declined, with `applicant: application.applicant, asked: application.asked` | outside: `TellApplicant(id, Notice::ApplicationDeclined)` |
|  | when `command.answer` is `Kyc::Mismatch` | **Declined for mismatch**: The documents do not match the applicant: the application is declined. | as above | outside: `TellApplicant(id, Notice::ApplicationDeclined)` |
| Scoring, Awaiting decision, Offered, Accepted, Declined or Expired | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Verified | `AwaitingKyc { applicant: PersonId(1), asked: Paise(5000000), attempts: Attempts(3), due: Day(107) }` | `RecordKyc { answer: Kyc::Verified, today: Day(101), wait: Days(2) }` |
| Asked again | `AwaitingKyc { applicant: PersonId(1), asked: Paise(5000000), attempts: Attempts(3), due: Day(107) }` | `RecordKyc { answer: Kyc::Unreadable, today: Day(101), wait: Days(2) }` |
| Declined on last attempt | `AwaitingKyc { applicant: PersonId(1), asked: Paise(5000000), attempts: Attempts(1), due: Day(107) }` | `RecordKyc { answer: Kyc::Unreadable, today: Day(101), wait: Days(2) }` |
| Declined for mismatch | `AwaitingKyc { applicant: PersonId(1), asked: Paise(5000000), attempts: Attempts(3), due: Day(107) }` | `RecordKyc { answer: Kyc::Mismatch, today: Day(101), wait: Days(2) }` |

### Record score

*The bureau's answer, with the thresholds the lender's credit policy sets today: from `offer_from` up the lender offers at once, from `refer_from` up an underwriter decides. A good score gets an offer of what was asked, a middling one or none at all goes to an underwriter, and a poor one is declined. A late answer changes nothing; an answer is never rejected.* Sent by: System. It changes an aggregate of `applications` under the key `id: ApplicationId`. Carries: `answer: Bureau`, `offer_from: Score`, `refer_from: Score`, `today: Day`, `wait: Days`. Its decision never rejects it (`errors: none`); the frame rejects it where no application stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Scoring | when `command.answer` is `Bureau::Scored { score }`, if `score >= command.offer_from` | **Offered for good score**: A good score: what was asked is offered at once, until `due`. It carries `due: Day`, given `command.today.later_by(command.wait)`. | Offered, with `applicant: application.applicant, asked: application.asked, terms: Terms { principal: application.asked }, due` | reading `{ due }`: outside: `TellApplicant(id, Notice::OfferMade)`; outside: `WakeOn(id, due)` |
|  | when `command.answer` is `Bureau::Scored { score }`, else if `score >= command.refer_from` | **Referred for middling score**: A middling score: an underwriter decides, by `due`. It carries `due: Day`, given `command.today.later_by(command.wait)`. | Awaiting decision, with `applicant: application.applicant, asked: application.asked, due` | reading `{ due }`: outside: `AskUnderwriter(id)`; outside: `WakeOn(id, due)` |
|  | when `command.answer` is `Bureau::Scored { score }`, otherwise | **Declined for poor score**: A poor score: the application is declined. | Declined, with `applicant: application.applicant, asked: application.asked` | outside: `TellApplicant(id, Notice::ApplicationDeclined)` |
|  | when `command.answer` is `Bureau::NoRecord` | **Referred for no record**: The bureau holds no record of the applicant: an underwriter decides, by `due`. It carries `due: Day`, given `command.today.later_by(command.wait)`. | as for Referred for middling score above | reading `{ due }`: outside: `AskUnderwriter(id)`; outside: `WakeOn(id, due)` |
| Awaiting kyc, Awaiting decision, Offered, Accepted, Declined or Expired | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Offered for good score | `Scoring { applicant: PersonId(1), asked: Paise(5000000), due: Day(103) }` | `RecordScore { answer: Bureau::Scored { score: Score(800) }, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(5) }` |
| Referred for middling score | `Scoring { applicant: PersonId(1), asked: Paise(5000000), due: Day(103) }` | `RecordScore { answer: Bureau::Scored { score: Score(700) }, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(5) }` |
| Referred for no record | `Scoring { applicant: PersonId(1), asked: Paise(5000000), due: Day(103) }` | `RecordScore { answer: Bureau::NoRecord, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(5) }` |
| Declined for poor score | `Scoring { applicant: PersonId(1), asked: Paise(5000000), due: Day(103) }` | `RecordScore { answer: Bureau::Scored { score: Score(500) }, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(5) }` |

### Decide

*An underwriter's decision, and how long the applicant has to accept an offer. `by` is the underwriter who decides, whom the permit holds to the actor who sends it, and whom the decision records.* Sent by: Underwriter who is `command.by`. It changes an aggregate of `applications` under the key `id: ApplicationId`. Carries: `by: StaffId`, `decision: Decision`, `today: Day`, `wait: Days`.

| Error | What it means |
|---|---|
| Not awaiting decision | Only an application that waits for a decision is decided. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Awaiting decision | when `command.decision` is `Decision::Approve` | **Approved**: The underwriter `by` approves: what was asked is offered, until `due`. It carries `by: StaffId`, given `command.by`; `due: Day`, given `command.today.later_by(command.wait)`. | Offered, with `applicant: application.applicant, asked: application.asked, terms: Terms { principal: application.asked }, due` | reading `{ due }`: outside: `TellApplicant(id, Notice::OfferMade)`; outside: `WakeOn(id, due)` |
|  | when `command.decision` is `Decision::Decline` | **Declined**: The underwriter `by` declines the application. It carries `by: StaffId`, given `command.by`. | Declined, with `applicant: application.applicant, asked: application.asked` | outside: `TellApplicant(id, Notice::ApplicationDeclined)` |
| Awaiting kyc, Scoring, Offered, Accepted, Declined or Expired | always | rejected: **Not awaiting decision** | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Approved | `AwaitingDecision { applicant: PersonId(1), asked: Paise(5000000), due: Day(107) }` | `Decide { by: StaffId(7), decision: Decision::Approve, today: Day(104), wait: Days(7) }` |
| Declined | `AwaitingDecision { applicant: PersonId(1), asked: Paise(5000000), due: Day(107) }` | `Decide { by: StaffId(7), decision: Decision::Decline, today: Day(104), wait: Days(7) }` |
| rejected: Not awaiting decision | `Scoring { applicant: PersonId(1), asked: Paise(5000000), due: Day(107) }` | `Decide { by: StaffId(7), decision: Decision::Approve, today: Day(104), wait: Days(7) }` |

### Accept offer

*The applicant accepts the offer. This command starts the chain that opens the loan and posts it, so it carries the two facts the chain needs about the rest of the bounded context: whether the applicant already has an open loan, which the unit of work checks against every loan, and whether the book has room for the loan's entry, which it checks against the book.* Sent by: Borrower who is `command.by`. It changes an aggregate of `applications` under the key `id: ApplicationId`. Carries: `by: PersonId`, `today: Day`, `open_loans: OpenLoans` (from facts: the application reads it from the context, and the fact of the command holds it true), `room: BookRoom` (from facts: the application reads it from the context, and the fact of the command holds it true).

| Error | What it means |
|---|---|
| No open offer | Only an open offer is accepted; this is decided first. |
| Not the applicant | Only the person the offer was made to accepts it: the borrower signs for the loan, so nobody else may sign. |
| Offer past due | An offer is accepted only until its due day: an old offer may no longer match the lender's policy. |
| Has open loan | The lender lends one person one loan at a time. |
| Book full | The book cannot take the loan's entry: a turnover would pass the largest total. It is rare, and an accountant must hear of it, since no loan is lent until the book has room. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Offered (`application`) | if `command.by != application.applicant` | rejected: **Not the applicant** | stays |  |
|  | else if `command.today > application.due` | rejected: **Offer past due** | stays |  |
|  | else if `command.open_loans == OpenLoans::HasOne` | rejected: **Has open loan** | stays |  |
|  | else if `command.room == BookRoom::Full` | rejected: **Book full** | stays |  |
|  | otherwise | **Accepted**: The applicant accepts the offer: `borrower` borrows on `terms`, which is what they asked for, and a loan follows at once. It carries `borrower: PersonId`, given `application.applicant`; `terms: Terms`, given `application.terms`. | Accepted, with `applicant: application.applicant, terms: application.terms` | reading `{ borrower, terms }`: at once: `OpenLoan(LoanId { application: id }) { borrower, principal: terms.principal }` |
| Awaiting kyc, Scoring, Awaiting decision, Accepted, Declined or Expired | always | rejected: **No open offer** | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Accepted | `Offered { applicant: PersonId(1), asked: Paise(5000000), terms: Terms { principal: Paise(5000000) }, due: Day(110) }` | `AcceptOffer { by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom }` |
| rejected: No open offer | `Declined { applicant: PersonId(1), asked: Paise(5000000) }` | `AcceptOffer { by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom }` |
| rejected: Not the applicant | `Offered { applicant: PersonId(1), asked: Paise(5000000), terms: Terms { principal: Paise(5000000) }, due: Day(110) }` | `AcceptOffer { by: PersonId(2), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom }` |
| rejected: Offer past due | `Offered { applicant: PersonId(1), asked: Paise(5000000), terms: Terms { principal: Paise(5000000) }, due: Day(110) }` | `AcceptOffer { by: PersonId(1), today: Day(111), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom }` |
| rejected: Has open loan | `Offered { applicant: PersonId(1), asked: Paise(5000000), terms: Terms { principal: Paise(5000000) }, due: Day(110) }` | `AcceptOffer { by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasOne, room: BookRoom::HasRoom }` |
| rejected: Book full | `Offered { applicant: PersonId(1), asked: Paise(5000000), terms: Terms { principal: Paise(5000000) }, due: Day(110) }` | `AcceptOffer { by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::Full }` |

### Expire

*The clock's wake-up. An application still waiting on its due day, or later, expires, so nobody waits for ever: not the applicant for an answer, and not the lender for an offer to be accepted. A wake-up that comes before the due day, or after the application moved on, changes nothing; a wake-up is never rejected.* Sent by: System. It changes an aggregate of `applications` under the key `id: ApplicationId`. Carries: `today: Day`. Its decision never rejects it (`errors: none`); the frame rejects it where no application stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Awaiting kyc, Scoring, Awaiting decision or Offered (`application`) | if `command.today >= application.due` | **Expired**: The party the application waited for did not answer before its due day: the KYC provider, the bureau, an underwriter, or the applicant with an offer. | Expired, with `applicant: application.applicant, asked: application.asked` | outside: `TellApplicant(id, Notice::ApplicationExpired)` |
|  | otherwise | nothing happens | stays |  |
| Accepted, Declined or Expired | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Expired, from Awaiting kyc | `AwaitingKyc { applicant: PersonId(1), asked: Paise(5000000), attempts: Attempts(3), due: Day(107) }` | `Expire { today: Day(107) }` |
| Expired, from Scoring | `Scoring { applicant: PersonId(1), asked: Paise(5000000), due: Day(107) }` | `Expire { today: Day(107) }` |
| Expired, from Awaiting decision | `AwaitingDecision { applicant: PersonId(1), asked: Paise(5000000), due: Day(107) }` | `Expire { today: Day(107) }` |
| Expired, from Offered | `Offered { applicant: PersonId(1), asked: Paise(5000000), terms: Terms { principal: Paise(5000000) }, due: Day(107) }` | `Expire { today: Day(107) }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not applied | itself, Awaiting kyc, Scoring, Awaiting decision, Offered, Accepted, Declined, Expired |  |
| Awaiting kyc, Scoring or Awaiting decision (`before`) | itself (`after`) | `after.applicant == before.applicant && after.asked == before.asked` |
| Awaiting kyc (`before`) | Scoring (`after`) | `after.applicant == before.applicant && after.asked == before.asked` |
| Awaiting kyc or Scoring (`before`) | Awaiting decision (`after`) | `after.applicant == before.applicant && after.asked == before.asked` |
| Awaiting kyc, Scoring or Awaiting decision (`before`) | Offered (`after`) | `after.applicant == before.applicant && after.asked == before.asked` |
| Awaiting kyc, Scoring or Awaiting decision (`before`) | Accepted (`after`) | `after.applicant == before.applicant` |
| Awaiting kyc, Scoring, Awaiting decision or Offered (`before`) | Declined (`after`) | `after.applicant == before.applicant && after.asked == before.asked` |
| Awaiting kyc, Scoring, Awaiting decision or Offered (`before`) | Expired (`after`) | `after.applicant == before.applicant && after.asked == before.asked` |
| Offered (`before`) | itself (`after`) | `after.applicant == before.applicant && after.asked == before.asked && after.terms == before.terms` |
| Offered (`before`) | Accepted (`after`) | `after.applicant == before.applicant && after.terms == before.terms` |
| Accepted, Declined or Expired (`terminal`) | itself | every field kept |

## Where it ends

Every event lowers the steps left, the most events still to come, and none is left exactly in the terminal states of an application (Accepted, Declined, Expired).

| In state | Steps left |
|---|---|
| Not applied | `Attempts::ALLOWED.count() + 4` |
| Awaiting kyc (`application`) | `application.attempts.count() + 3` |
| Scoring | `3` |
| Awaiting decision | `2` |
| Offered | `1` |

## What happens when a command is sent

One tree for each external command sent to an application: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor of each is told what the application then waits for where it is Awaiting kyc, Scoring, Awaiting decision or Offered (`waiting`), and done where it is in any other state.

### When the borrower sends Apply

*A borrower asks for an amount. The most the lender lends on one application and how long the KYC provider has to answer are policy data the command carries.*

```mermaid
flowchart TB
    a_Apply(["Borrower sends<br/>Apply"])
    o_1_Applied["Applied<br/>Application becomes<br/>Awaiting kyc"]
    r_1_1_TellApplicant[/"Tell applicant"/]
    r_1_2_AskKyc[/"Ask kyc"/]
    r_1_3_WakeOn[/"Wake on"/]
    x_2_rejected{{"rejected:<br/>Nothing asked<br/>Above maximum"}}
    a_Apply --> o_1_Applied
    o_1_Applied -.->|"asks outside"| r_1_1_TellApplicant
    o_1_Applied -.->|"asks outside"| r_1_2_AskKyc
    o_1_Applied -.->|"asks outside"| r_1_3_WakeOn
    a_Apply --> x_2_rejected
```

Also rejected when an application already stands under its key.

### When the system sends Record kyc

*The KYC provider's answer, and how long the next party, the bureau or the applicant, has to answer. Unreadable documents are asked for again while attempts remain, and declined on the last: this is the bounded loop of the process. A late answer, after the application moved on, changes nothing; an answer is never rejected.*

```mermaid
flowchart LR
    a_RecordKyc(["System sends<br/>Record kyc"])
    o_1_Verified["Verified<br/>Application becomes<br/>Scoring"]
    r_1_1_AskBureau[/"Ask bureau"/]
    r_1_2_WakeOn[/"Wake on"/]
    o_2_AskedAgain["Asked again<br/>Application stays<br/>Awaiting kyc"]
    r_2_1_TellApplicant[/"Tell applicant"/]
    r_2_2_AskKyc[/"Ask kyc"/]
    r_2_3_WakeOn[/"Wake on"/]
    o_3_DeclinedOnLastAttempt["Declined on last attempt<br/>Application becomes<br/>Declined"]
    r_3_1_TellApplicant[/"Tell applicant"/]
    o_4_DeclinedForMismatch["Declined for mismatch<br/>Application becomes<br/>Declined"]
    r_4_1_TellApplicant[/"Tell applicant"/]
    n_5_nothing["Application is Scoring,<br/>Awaiting decision,<br/>Offered, Accepted,<br/>Declined or Expired:<br/>nothing happens"]
    a_RecordKyc --> o_1_Verified
    o_1_Verified -.->|"asks outside"| r_1_1_AskBureau
    o_1_Verified -.->|"asks outside"| r_1_2_WakeOn
    a_RecordKyc --> o_2_AskedAgain
    o_2_AskedAgain -.->|"asks outside"| r_2_1_TellApplicant
    o_2_AskedAgain -.->|"asks outside"| r_2_2_AskKyc
    o_2_AskedAgain -.->|"asks outside"| r_2_3_WakeOn
    a_RecordKyc --> o_3_DeclinedOnLastAttempt
    o_3_DeclinedOnLastAttempt -.->|"asks outside"| r_3_1_TellApplicant
    a_RecordKyc --> o_4_DeclinedForMismatch
    o_4_DeclinedForMismatch -.->|"asks outside"| r_4_1_TellApplicant
    a_RecordKyc --> n_5_nothing
```

Also rejected when no application stands under its key.

### When the system sends Record score

*The bureau's answer, with the thresholds the lender's credit policy sets today: from `offer_from` up the lender offers at once, from `refer_from` up an underwriter decides. A good score gets an offer of what was asked, a middling one or none at all goes to an underwriter, and a poor one is declined. A late answer changes nothing; an answer is never rejected.*

```mermaid
flowchart LR
    a_RecordScore(["System sends<br/>Record score"])
    o_1_OfferedForGoodScore["Offered for good score<br/>Application becomes<br/>Offered"]
    r_1_1_TellApplicant[/"Tell applicant"/]
    r_1_2_WakeOn[/"Wake on"/]
    o_2_ReferredForMiddlingScore["Referred for middling<br/>score<br/>Application becomes<br/>Awaiting decision"]
    r_2_1_AskUnderwriter[/"Ask underwriter"/]
    r_2_2_WakeOn[/"Wake on"/]
    o_3_DeclinedForPoorScore["Declined for poor score<br/>Application becomes<br/>Declined"]
    r_3_1_TellApplicant[/"Tell applicant"/]
    o_4_ReferredForNoRecord["Referred for no record<br/>Application becomes<br/>Awaiting decision"]
    r_4_1_AskUnderwriter[/"Ask underwriter"/]
    r_4_2_WakeOn[/"Wake on"/]
    n_5_nothing["Application is Awaiting<br/>kyc, Awaiting decision,<br/>Offered, Accepted,<br/>Declined or Expired:<br/>nothing happens"]
    a_RecordScore --> o_1_OfferedForGoodScore
    o_1_OfferedForGoodScore -.->|"asks outside"| r_1_1_TellApplicant
    o_1_OfferedForGoodScore -.->|"asks outside"| r_1_2_WakeOn
    a_RecordScore --> o_2_ReferredForMiddlingScore
    o_2_ReferredForMiddlingScore -.->|"asks outside"| r_2_1_AskUnderwriter
    o_2_ReferredForMiddlingScore -.->|"asks outside"| r_2_2_WakeOn
    a_RecordScore --> o_3_DeclinedForPoorScore
    o_3_DeclinedForPoorScore -.->|"asks outside"| r_3_1_TellApplicant
    a_RecordScore --> o_4_ReferredForNoRecord
    o_4_ReferredForNoRecord -.->|"asks outside"| r_4_1_AskUnderwriter
    o_4_ReferredForNoRecord -.->|"asks outside"| r_4_2_WakeOn
    a_RecordScore --> n_5_nothing
```

Also rejected when no application stands under its key.

### When the underwriter sends Decide

*An underwriter's decision, and how long the applicant has to accept an offer. `by` is the underwriter who decides, whom the permit holds to the actor who sends it, and whom the decision records.*

```mermaid
flowchart TB
    a_Decide(["Underwriter sends<br/>Decide"])
    o_1_Approved["Approved<br/>Application becomes<br/>Offered"]
    r_1_1_TellApplicant[/"Tell applicant"/]
    r_1_2_WakeOn[/"Wake on"/]
    o_2_Declined["Declined<br/>Application becomes<br/>Declined"]
    r_2_1_TellApplicant[/"Tell applicant"/]
    x_3_rejected{{"rejected:<br/>Not awaiting decision"}}
    a_Decide --> o_1_Approved
    o_1_Approved -.->|"asks outside"| r_1_1_TellApplicant
    o_1_Approved -.->|"asks outside"| r_1_2_WakeOn
    a_Decide --> o_2_Declined
    o_2_Declined -.->|"asks outside"| r_2_1_TellApplicant
    a_Decide --> x_3_rejected
```

Also rejected when no application stands under its key.

### When the borrower sends Accept offer

*The applicant accepts the offer. This command starts the chain that opens the loan and posts it, so it carries the two facts the chain needs about the rest of the bounded context: whether the applicant already has an open loan, which the unit of work checks against every loan, and whether the book has room for the loan's entry, which it checks against the book.*

```mermaid
flowchart TB
    a_AcceptOffer(["Borrower sends<br/>Accept offer"])
    o_1_Accepted["Accepted<br/>Application becomes<br/>Accepted"]
    o_1_1_Opened["Opened<br/>Loan becomes Outstanding"]
    o_1_1_1_Posted["Posted<br/>Book stays Book"]
    r_1_1_2_PayOut[/"Pay out"/]
    r_1_1_3_TellBorrower[/"Tell borrower"/]
    x_2_rejected{{"rejected:<br/>Not the applicant<br/>Offer past due<br/>Has open loan<br/>Book full<br/>No open offer"}}
    a_AcceptOffer --> o_1_Accepted
    o_1_Accepted ==>|"at once: Open loan"| o_1_1_Opened
    o_1_1_Opened ==>|"at once: Post"| o_1_1_1_Posted
    o_1_1_Opened -.->|"asks outside"| r_1_1_2_PayOut
    o_1_1_Opened -.->|"asks outside"| r_1_1_3_TellBorrower
    a_AcceptOffer --> x_2_rejected
```

Also rejected when no application stands under its key, or when Open loan, carried out at once, finds a loan already under its key.

The facts it carries about other aggregates, which the unit of work checks against what is stored before any step (`facts`): *Whether the applicant has a loan open, and whether the book has room for the loan's entry, as the command says: the fact reads the application by its key and, for its applicant, walks every loan, so wherever the application has an applicant, the first is checked, and where nobody applied there is no loan of theirs; where it holds an offer, the second is checked against the book, for the principal offered, on the two sides the loan's entry posts to, and where it holds none the chain posts nothing, which the book has room for.* They read: one aggregate of `applications`, by the key `id`; every aggregate of `loans`; the aggregate alone `book`.

```rust
((command.open_loans == OpenLoans::HasOne) == match applications.get(id) {
    Some(AwaitingKyc(application)) | Some(Scoring(application)) | Some(AwaitingDecision(application))
    | Some(Offered(application)) | Some(Accepted(application)) | Some(Declined(application))
    | Some(Expired(application)) =>
        loans.any(|loan| match loan {
            Outstanding(open) => open.borrower == application.applicant,
            NotOpened | Closed => false,
        }),
    Some(NotApplied) | None => false,
})
    && ((command.room == BookRoom::HasRoom) == match applications.get(id) {
        Some(Offered(application)) =>
            book.receivable.debit.can_add(application.terms.principal)
                && book.cash.credit.can_add(application.terms.principal),
        Some(NotApplied) | Some(AwaitingKyc) | Some(Scoring) | Some(AwaitingDecision)
        | Some(Accepted) | Some(Declined) | Some(Expired) | None => true,
    })
```

### When the system sends Expire

*The clock's wake-up. An application still waiting on its due day, or later, expires, so nobody waits for ever: not the applicant for an answer, and not the lender for an offer to be accepted. A wake-up that comes before the due day, or after the application moved on, changes nothing; a wake-up is never rejected.*

```mermaid
flowchart TB
    a_Expire(["System sends<br/>Expire"])
    o_1_Expired["Expired<br/>Application becomes<br/>Expired"]
    r_1_1_TellApplicant[/"Tell applicant"/]
    n_2_nothing["Application is Accepted,<br/>Declined or Expired:<br/>nothing happens<br/>Application is Awaiting<br/>kyc, Scoring, Awaiting<br/>decision or Offered:<br/>sometimes nothing happens"]
    a_Expire --> o_1_Expired
    o_1_Expired -.->|"asks outside"| r_1_1_TellApplicant
    a_Expire --> n_2_nothing
```

Also rejected when no application stands under its key.

## Stories

Each story is a `scenario!` that sends a command to an application: one command, sent in a stated context, and everything that follows it, on these values.

### Applying asks the kyc provider

*The person applies: the application waits for the KYC provider until day 107.* The example of Apply that the context names (`shown by`).

- Given: where the story "[Registering records the person](person.md#registering-records-the-person)" ends (`after registering_records_the_person`)
- When: Borrower `PersonId(1)` sends `Apply(ApplicationId(10)) { applicant: PersonId(1), asked: Paise(5000000), maximum: Paise(50000000), today: Day(100), wait: Days(7) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::AwaitingKyc { applicant: PersonId(1), asked: Paise(5000000), attempts: Attempts(3), due: Day(107) } } }`
- Events, in order: `Application(ApplicationId(10)): Apply::Applied { applicant: PersonId(1), asked: Paise(5000000), due: Day(107) }`
- Requests to the outside: `TellApplicant(ApplicationId(10), Notice::ApplicationReceived)`, `AskKyc(ApplicationId(10))`, `WakeOn(ApplicationId(10), Day(107))`
- The actor is told: `Waiting(AwaitingKyc(ApplicationId(10), Day(107)))`

### Verified documents ask the bureau

*The documents are verified: the bureau is asked, and must answer by day 103.* The example of Record kyc that the context names (`shown by`).

- Given: where the story "[Applying asks the kyc provider](#applying-asks-the-kyc-provider)" ends (`after applying_asks_the_kyc_provider`)
- When: System sends `RecordKyc(ApplicationId(10)) { answer: Kyc::Verified, today: Day(101), wait: Days(2) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::Scoring { applicant: PersonId(1), asked: Paise(5000000), due: Day(103) } } }`
- Events, in order: `Application(ApplicationId(10)): RecordKyc::Verified { due: Day(103) }`
- Requests to the outside: `AskBureau(ApplicationId(10))`, `WakeOn(ApplicationId(10), Day(103))`
- The actor is told: `Waiting(Scoring(ApplicationId(10), Day(103)))`

### A good score makes an offer

*A good score makes an offer of what was asked, open until day 109.* The example of Record score that the context names (`shown by`).

- Given: where the story "[Verified documents ask the bureau](#verified-documents-ask-the-bureau)" ends (`after verified_documents_ask_the_bureau`)
- When: System sends `RecordScore(ApplicationId(10)) { answer: Bureau::Scored { score: Score(800) }, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(7) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::Offered { applicant: PersonId(1), asked: Paise(5000000), terms: Terms { principal: Paise(5000000) }, due: Day(109) } } }`
- Events, in order: `Application(ApplicationId(10)): RecordScore::OfferedForGoodScore { due: Day(109) }`
- Requests to the outside: `TellApplicant(ApplicationId(10), Notice::OfferMade)`, `WakeOn(ApplicationId(10), Day(109))`
- The actor is told: `Waiting(Offered(ApplicationId(10), Day(109)))`

### Accepting an offer opens the loan and posts it in the same unit of work

*Accepting the offer opens the loan and posts it in the same unit of work, and asks for the pay-out and then the borrower's notice, in that order. Nothing more is awaited.* The example of Accept offer that the context names (`shown by`).

- Given: where the story "[A good score makes an offer](#a-good-score-makes-an-offer)" ends (`after a_good_score_makes_an_offer`)
- When: Borrower `PersonId(1)` sends `AcceptOffer(ApplicationId(10)) { by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::Accepted { applicant: PersonId(1), terms: Terms { principal: Paise(5000000) } } }, loans: { LoanId { application: ApplicationId(10) } => Loan::Outstanding { borrower: PersonId(1), principal: Paise(5000000), outstanding: Paise(5000000) } }, opened: [LoanId { application: ApplicationId(10) }], book: Book { cash: Turnover { debit: Total(0), credit: Total(5000000) }, receivable: Turnover { debit: Total(5000000), credit: Total(0) }, ..before } }`
- Events, in order: `Application(ApplicationId(10)): AcceptOffer::Accepted { borrower: PersonId(1), terms: Terms { principal: Paise(5000000) } }`, `Loan(LoanId { application: ApplicationId(10) }): OpenLoan::Opened { borrower: PersonId(1), principal: Paise(5000000) }`, `Book: Post::Posted { debit: Account::LoansReceivable, credit: Account::Cash, amount: Paise(5000000) }`
- Requests to the outside: `PayOut(LoanId { application: ApplicationId(10) }, Paise(5000000))`, `TellBorrower(LoanId { application: ApplicationId(10) }, Notice::LoanOpened)`
- The actor is told: `Done`

### An underwriter approves a referred application

*An underwriter approves a referred application: what was asked is offered, open until day 111.* The example of Decide that the context names (`shown by`).

- Given: where the story "[A middling score asks an underwriter](#a-middling-score-asks-an-underwriter)" ends (`after a_middling_score_asks_an_underwriter`)
- When: Underwriter `StaffId(7)` sends `Decide(ApplicationId(10)) { by: StaffId(7), decision: Decision::Approve, today: Day(104), wait: Days(7) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::Offered { applicant: PersonId(1), asked: Paise(5000000), terms: Terms { principal: Paise(5000000) }, due: Day(111) } } }`
- Events, in order: `Application(ApplicationId(10)): Decide::Approved { by: StaffId(7), due: Day(111) }`
- Requests to the outside: `TellApplicant(ApplicationId(10), Notice::OfferMade)`, `WakeOn(ApplicationId(10), Day(111))`
- The actor is told: `Waiting(Offered(ApplicationId(10), Day(111)))`

### An application the kyc provider did not answer expires

*The KYC provider did not answer before day 107: the clock's wake-up on that day, the due day, ends the application, which keeps who applied and what they asked, and the applicant is told.* The example of Expire that the context names (`shown by`).

- Given: where the story "[Applying asks the kyc provider](#applying-asks-the-kyc-provider)" ends (`after applying_asks_the_kyc_provider`)
- When: System sends `Expire(ApplicationId(10)) { today: Day(107) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::Expired { applicant: PersonId(1), asked: Paise(5000000) } } }`
- Events, in order: `Application(ApplicationId(10)): Expire::Expired`
- Requests to the outside: `TellApplicant(ApplicationId(10), Notice::ApplicationExpired)`
- The actor is told: `Done`

### Applying again with an open loan

*The person applies again while the loan is open.*

- Given: where the story "[Accepting an offer opens the loan and posts it in the same unit of work](#accepting-an-offer-opens-the-loan-and-posts-it-in-the-same-unit-of-work)" ends (`after accepting_an_offer_opens_the_loan_and_posts_it_in_the_same_unit_of_work`)
- When: Borrower `PersonId(1)` sends `Apply(ApplicationId(20)) { applicant: PersonId(1), asked: Paise(5000000), maximum: Paise(50000000), today: Day(100), wait: Days(7) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(20) => Application::AwaitingKyc { applicant: PersonId(1), asked: Paise(5000000), attempts: Attempts(3), due: Day(107) } } }`
- Events, in order: `Application(ApplicationId(20)): Apply::Applied { applicant: PersonId(1), asked: Paise(5000000), due: Day(107) }`
- Requests to the outside: `TellApplicant(ApplicationId(20), Notice::ApplicationReceived)`, `AskKyc(ApplicationId(20))`, `WakeOn(ApplicationId(20), Day(107))`
- The actor is told: `Waiting(AwaitingKyc(ApplicationId(20), Day(107)))`

### The second application passes kyc

*The second application passes KYC.*

- Given: where the story "[Applying again with an open loan](#applying-again-with-an-open-loan)" ends (`after applying_again_with_an_open_loan`)
- When: System sends `RecordKyc(ApplicationId(20)) { answer: Kyc::Verified, today: Day(101), wait: Days(2) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(20) => Application::Scoring { applicant: PersonId(1), asked: Paise(5000000), due: Day(103) } } }`
- Events, in order: `Application(ApplicationId(20)): RecordKyc::Verified { due: Day(103) }`
- Requests to the outside: `AskBureau(ApplicationId(20))`, `WakeOn(ApplicationId(20), Day(103))`
- The actor is told: `Waiting(Scoring(ApplicationId(20), Day(103)))`

### The second application is offered

*The second application is offered, while the loan of the first is open.*

- Given: where the story "[The second application passes kyc](#the-second-application-passes-kyc)" ends (`after the_second_application_passes_kyc`)
- When: System sends `RecordScore(ApplicationId(20)) { answer: Bureau::Scored { score: Score(800) }, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(7) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(20) => Application::Offered { applicant: PersonId(1), asked: Paise(5000000), terms: Terms { principal: Paise(5000000) }, due: Day(109) } } }`
- Events, in order: `Application(ApplicationId(20)): RecordScore::OfferedForGoodScore { due: Day(109) }`
- Requests to the outside: `TellApplicant(ApplicationId(20), Notice::OfferMade)`, `WakeOn(ApplicationId(20), Day(109))`
- The actor is told: `Waiting(Offered(ApplicationId(20), Day(109)))`

### Accepting an offer while the applicant has an open loan is rejected

*Accepting the second offer, telling truly that the person has an open loan, is rejected: the offer rejects a person with an open loan.*

- Given: where the story "[The second application is offered](#the-second-application-is-offered)" ends (`after the_second_application_is_offered`)
- When: Borrower `PersonId(1)` sends `AcceptOffer(ApplicationId(20)) { by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasOne, room: BookRoom::HasRoom }`
- It is rejected: the decision of Accept offer rejects it with Has open loan (`rejected: AcceptOffer::HasOpenLoan`).

### Accepting an offer with the untrue fact of no open loan is turned away

*Accepting the second offer with the untrue fact that the person has no open loan is turned away before any step.*

- Given: where the story "[The second application is offered](#the-second-application-is-offered)" ends (`after the_second_application_is_offered`)
- When: Borrower `PersonId(1)` sends `AcceptOffer(ApplicationId(20)) { by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom }`
- The facts it carries are not true of what is stored, so the unit of work turns it away before any step (`untrue`).

### A poor score declines the application

*A poor score declines the application, and the applicant is told.*

- Given: where the story "[Verified documents ask the bureau](#verified-documents-ask-the-bureau)" ends (`after verified_documents_ask_the_bureau`)
- When: System sends `RecordScore(ApplicationId(10)) { answer: Bureau::Scored { score: Score(500) }, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(7) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::Declined { applicant: PersonId(1), asked: Paise(5000000) } } }`
- Events, in order: `Application(ApplicationId(10)): RecordScore::DeclinedForPoorScore`
- Requests to the outside: `TellApplicant(ApplicationId(10), Notice::ApplicationDeclined)`
- The actor is told: `Done`

### A middling score asks an underwriter

*A middling score sends the application to an underwriter, who has until day 109.*

- Given: where the story "[Verified documents ask the bureau](#verified-documents-ask-the-bureau)" ends (`after verified_documents_ask_the_bureau`)
- When: System sends `RecordScore(ApplicationId(10)) { answer: Bureau::Scored { score: Score(700) }, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(7) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::AwaitingDecision { applicant: PersonId(1), asked: Paise(5000000), due: Day(109) } } }`
- Events, in order: `Application(ApplicationId(10)): RecordScore::ReferredForMiddlingScore { due: Day(109) }`
- Requests to the outside: `AskUnderwriter(ApplicationId(10))`, `WakeOn(ApplicationId(10), Day(109))`
- The actor is told: `Waiting(AwaitingDecision(ApplicationId(10), Day(109)))`

### No record at the bureau asks an underwriter

*No record at the bureau sends the application to an underwriter, who has until day 109.*

- Given: where the story "[Verified documents ask the bureau](#verified-documents-ask-the-bureau)" ends (`after verified_documents_ask_the_bureau`)
- When: System sends `RecordScore(ApplicationId(10)) { answer: Bureau::NoRecord, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(7) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::AwaitingDecision { applicant: PersonId(1), asked: Paise(5000000), due: Day(109) } } }`
- Events, in order: `Application(ApplicationId(10)): RecordScore::ReferredForNoRecord { due: Day(109) }`
- Requests to the outside: `AskUnderwriter(ApplicationId(10))`, `WakeOn(ApplicationId(10), Day(109))`
- The actor is told: `Waiting(AwaitingDecision(ApplicationId(10), Day(109)))`

### Documents that do not match decline the application

*Documents that do not match the applicant decline the application, and the applicant is told.*

- Given: where the story "[Applying asks the kyc provider](#applying-asks-the-kyc-provider)" ends (`after applying_asks_the_kyc_provider`)
- When: System sends `RecordKyc(ApplicationId(10)) { answer: Kyc::Mismatch, today: Day(101), wait: Days(2) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::Declined { applicant: PersonId(1), asked: Paise(5000000) } } }`
- Events, in order: `Application(ApplicationId(10)): RecordKyc::DeclinedForMismatch`
- Requests to the outside: `TellApplicant(ApplicationId(10), Notice::ApplicationDeclined)`
- The actor is told: `Done`

### An underwriter declines a referred application

*An underwriter declines a referred application, and the applicant is told.*

- Given: where the story "[A middling score asks an underwriter](#a-middling-score-asks-an-underwriter)" ends (`after a_middling_score_asks_an_underwriter`)
- When: Underwriter `StaffId(7)` sends `Decide(ApplicationId(10)) { by: StaffId(7), decision: Decision::Decline, today: Day(104), wait: Days(7) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::Declined { applicant: PersonId(1), asked: Paise(5000000) } } }`
- Events, in order: `Application(ApplicationId(10)): Decide::Declined { by: StaffId(7) }`
- Requests to the outside: `TellApplicant(ApplicationId(10), Notice::ApplicationDeclined)`
- The actor is told: `Done`

### An offer on its due day expires

*An offer still open on its due day expires when the clock wakes it that day, and the applicant is told.*

- Given: where the story "[A good score makes an offer](#a-good-score-makes-an-offer)" ends (`after a_good_score_makes_an_offer`)
- When: System sends `Expire(ApplicationId(10)) { today: Day(109) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::Expired { applicant: PersonId(1), asked: Paise(5000000) } } }`
- Events, in order: `Application(ApplicationId(10)): Expire::Expired`
- Requests to the outside: `TellApplicant(ApplicationId(10), Notice::ApplicationExpired)`
- The actor is told: `Done`

### Unreadable documents ask for them again

*Unreadable documents, while attempts remain, ask for them again by day 103: the first time.*

- Given: where the story "[Applying asks the kyc provider](#applying-asks-the-kyc-provider)" ends (`after applying_asks_the_kyc_provider`)
- When: System sends `RecordKyc(ApplicationId(10)) { answer: Kyc::Unreadable, today: Day(101), wait: Days(2) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::AwaitingKyc { attempts: Attempts(2), due: Day(103), ..before } } }`
- Events, in order: `Application(ApplicationId(10)): RecordKyc::AskedAgain { due: Day(103) }`
- Requests to the outside: `TellApplicant(ApplicationId(10), Notice::SendKycAgain)`, `AskKyc(ApplicationId(10))`, `WakeOn(ApplicationId(10), Day(103))`
- The actor is told: `Waiting(AwaitingKyc(ApplicationId(10), Day(103)))`

### Unreadable documents ask for them again a second time

*Unreadable documents ask for them again the second time, with one attempt left after.*

- Given: where the story "[Unreadable documents ask for them again](#unreadable-documents-ask-for-them-again)" ends (`after unreadable_documents_ask_for_them_again`)
- When: System sends `RecordKyc(ApplicationId(10)) { answer: Kyc::Unreadable, today: Day(101), wait: Days(2) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::AwaitingKyc { attempts: Attempts(1), ..before } } }`
- Events, in order: `Application(ApplicationId(10)): RecordKyc::AskedAgain { due: Day(103) }`
- Requests to the outside: `TellApplicant(ApplicationId(10), Notice::SendKycAgain)`, `AskKyc(ApplicationId(10))`, `WakeOn(ApplicationId(10), Day(103))`
- The actor is told: `Waiting(AwaitingKyc(ApplicationId(10), Day(103)))`

### Unreadable documents on the last attempt decline the application

*Unreadable documents on the last attempt decline the application, and the applicant is told; nobody is asked for the documents again.*

- Given: where the story "[Unreadable documents ask for them again a second time](#unreadable-documents-ask-for-them-again-a-second-time)" ends (`after unreadable_documents_ask_for_them_again_a_second_time`)
- When: System sends `RecordKyc(ApplicationId(10)) { answer: Kyc::Unreadable, today: Day(101), wait: Days(2) }`
- Then, what changes, everything else as it was: `Lender { applications: { ApplicationId(10) => Application::Declined { applicant: PersonId(1), asked: Paise(5000000) } } }`
- Events, in order: `Application(ApplicationId(10)): RecordKyc::DeclinedOnLastAttempt`
- Requests to the outside: `TellApplicant(ApplicationId(10), Notice::ApplicationDeclined)`
- The actor is told: `Done`

### A late answer changes nothing

*A late answer changes nothing, and the application stays declined.*

- Given: where the story "[Unreadable documents on the last attempt decline the application](#unreadable-documents-on-the-last-attempt-decline-the-application)" ends (`after unreadable_documents_on_the_last_attempt_decline_the_application`)
- When: System sends `RecordKyc(ApplicationId(10)) { answer: Kyc::Verified, today: Day(101), wait: Days(2) }`
- Then: nothing changes (`nothing`)
- Events, in order: nothing
- Requests to the outside: nothing
- The actor is told: `Done`

### An applicant cannot decide their own application

*An applicant cannot decide their own application: only an underwriter may send a decision.*

- When: Borrower `PersonId(1)` sends `Decide(ApplicationId(10)) { by: StaffId(7), decision: Decision::Approve, today: Day(104), wait: Days(7) }`
- The actor may not send this command, and it is turned away (`unauthorized`).

### Another borrower cannot accept in the applicants name

*A borrower cannot accept an offer in another person's name: the permit holds the person the command names, not only the role.*

- When: Borrower `PersonId(2)` sends `AcceptOffer(ApplicationId(10)) { by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom }`
- The actor may not send this command, and it is turned away (`unauthorized`).

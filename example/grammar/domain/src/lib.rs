//! An example of the grammar of the blocks, not a domain anyone runs: a small tool hire, written
//! in `value_objects!`, `aggregate!`, `command!`, `bounded_context!` and `scenario!` alone, with
//! what the shop does not show and the lender needs.
//!
//! - events that carry data, read by an arrow (`Quoted { price }`) and by a reaction
//!   (`Requested { due }`, `Collected { member, price }`);
//! - one event from four states (`Expire::Expired`), with an example for each arrow;
//! - external commands that carry a fact: one that reads an aggregate by its key (`Ask`), one that
//!   walks a whole table (`Join`), one that reads a table by key for each element of a list it
//!   carries (`Accredit`), and one that asks the store a question written by hand, a helper
//!   formula and its code (`Enrol`);
//! - aggregates of one state (`Payment`, `Till`);
//! - an invariant across three aggregates that names helpers written by hand
//!   (`belongs_and_is_paid`);
//! - a command carried out at once (`now Take`), one attempted (`attempt Reward`) and one put off
//!   with its reason (`later Settle .. because HotAggregate`);
//! - errors decided in an order (`Accept`: `NotTheirs` before `TooLate`);
//! - a list read, taken from and changed by a condition, with no place named: the rate of a tool
//!   read on its rack (`first`), a tool withdrawn from it (`without`) and a tool repriced on it
//!   (`replacing`), each written in an arrow, whose event carries what changed, under an invariant
//!   of every tool;
//! - a row that issues a command at once for each element of a list an event carries (`each`)
//!   and sends a request beside it: the safety course held certifies each member on it and has
//!   their certificates printed, under an invariant across the course and the members, proved by
//!   hand from the fold of the certifications; and a group trained elsewhere is accredited, each
//!   member of it certified, which its fact holds members who joined;
//! - an argument written by hand for a proof a block writes (`proved by`), where Verus does not
//!   find it alone: a product of two numbers in the invariant a bay of the yard keeps (an arrow
//!   of `Rent` and of `Narrow`), in what it may become (`Narrow` in `handles`) and in its steps
//!   left (each row), and in the code of an operation of `Money` (`times`);
//! - a chain of another shape than a line or the things one event issues, walked depth first by
//!   `scenario!`: a voucher raised for the day book is written at once, and its event posts each
//!   of its postings (a fan after a line); raised with a fee, it is written and the fee charged,
//!   two commands at once that each lead on; the fees of the day billed, each charged and the
//!   charge posting it at once (a fan whose commands lead on); and a voucher of five postings and
//!   a fee, a chain longer than that walk takes, whose ending is proved by hand (`proved by` of a
//!   scenario);
//! - scenarios that are one history from the hire shop before anything happened (`given:
//!   initial`, `given: after <scenario>`), and two that start from a context supposed (`given:
//!   supposing Hire { .. }`).
//!
//! Every external command but five issues nothing at once and is proved in one step, which the
//! bounded context writes; the collection, which takes the payment and attempts the reward at once,
//! the course held and the accreditation, which certify each member of a list at once, the voucher
//! raised, which is written and posted at once, and the fees billed, each charged and posted at
//! once, are proved by hand in `verus!` and named from the bounded context.

#[cfg(verus_only)]
use trustbelt_domain::context::{
    BoundedContext, Carried, Routed, begun, carried, each_now, fanned, group_walk,
    lemma_carried_is_steady, lemma_carried_joined, lemma_carried_reacts, lemma_created_in,
    lemma_each_command_follows, lemma_fanned_keeps, lemma_handled_alone, lemma_handled_in,
    lemma_link, lemma_linked_each, lemma_linked_each_keeps, lemma_one_command_follows,
    lemma_quiet_command, lemma_walk_through, link, linked, linked_at, walked_for,
};
#[cfg(verus_only)]
use trustbelt_domain::policy::Then;
use trustbelt_domain::table::Table;
use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// The number of a member.
    MemberId(u64);

    /// The number of a booking.
    BookingId(u64);

    /// The number of a till.
    TillId(u64) {
        /// The till at the counter, which every collection settles into.
        const COUNTER = 1;
    }

    /// The number on a member's card.
    Card(u64);

    /// A day, numbered.
    Day(u32) {
        /// The day a week later, or this day at the end of the calendar.
        fn week_later(self) -> Day { if self <= 4000000000 { self + 7 } else { self } }
    }

    /// An amount of money, in pence.
    Money(u32) {
        const ZERO = 0;
        /// The most a till holds, and the most a tool is hired for.
        const LIMIT = 1000000;
        /// Whether the till can take `other` and stay within the limit.
        fn can_take(self, other: Money) -> bool { other <= LIMIT && self <= LIMIT - other }
        fn plus(self, other: Money) -> Money {
            if self <= LIMIT && other <= LIMIT { self + other } else { self }
        }
        /// The price of `length` metres at this rate a metre, or the limit where it would pass it.
        fn times(self, length: Metres) -> Money proved by lemma_a_rate_times_a_length_stays_within {
            if length >= 1 && self <= LIMIT / length { self * length } else { LIMIT }
        }
    }

    /// Fact: whether a card is already held by a member.
    CardUse { Free, Taken }

    /// Fact: whether the one asking is a member.
    Membership { Member, NotMember }

    /// What a reviewer decides.
    Verdict { Quote, Refer }

    /// The number of a rack of tools.
    RackId(u64);

    /// The number of a tool.
    ToolId(u64);

    /// A tool on a rack, hired out at its rate.
    Tool { id: ToolId, rate: Money }

    /// The tools on a rack.
    Tools(List<Tool>, at most 8);

    /// The members on the safety course, in the order they enrolled.
    Attendees(List<MemberId>, at most 8);

    /// The number of a bay of the yard.
    BayId(u64);

    /// A length, in metres.
    Metres(u32) {
        const NONE = 0;
        /// The longest side of a bay, the side of the yard.
        const LONGEST = 100;
        fn at_least_one(self) -> bool { self >= 1 }
        /// The area of a bay this wide and `other` deep, in square metres.
        fn area(self, other: Metres) -> nat { self * other }
        /// The shorter of the two.
        fn shorter_of(self, other: Metres) -> Metres { if other < self { other } else { self } }
    }

    /// The number of a voucher.
    VoucherId(u64);

    /// One line of a voucher: what the hire of a tool brought in, for the day book.
    Posting { tool: ToolId, amount: Money }

    /// The lines of a voucher, in order.
    Postings(List<Posting>, at most 8);

    /// The fees of the day, in the order they were taken.
    Fees(List<Money>, at most 8);
}

aggregate! {
    /// A member of the hire shop.
    Member {
        /// Not a member yet.
        NotJoined,
        /// A member, with the card they joined with.
        Joined { card: Card },
        /// Rewarded for a first collection.
        Rewarded { card: Card },
    }
    handles: Join, Reward, Certify,
    initial: NotJoined,
    terminal: none,
    may become {
        NotJoined => itself | Joined | Rewarded,
        Joined(before) => Rewarded(after): after.card == before.card,
        Joined(before) | Rewarded(before) => itself(after): after.card == before.card,
    }
}

aggregate! {
    /// A booking of a tool: requested, reviewed, accepted and collected, or expired. Every state
    /// past the first holds the member, though an expired booking does not need them: a state may
    /// hold more than its own decisions read, so that an invariant can still be said of it.
    Booking {
        /// Nobody asked for the tool yet: the booking before its first event.
        NotRequested,
        /// Waits for a review until its due day.
        Requested { member: MemberId, due: Day },
        /// Waits for the member to accept the price until its due day.
        Quoted { member: MemberId, price: Money, due: Day }
            invariant price <= Money::LIMIT
            refuses { member: MemberId(1), price: Money(2000000), due: Day(1) },
        /// Waits for someone senior until its due day.
        Referred { member: MemberId, due: Day },
        /// Waits for the member to collect the tool until its due day.
        Accepted { member: MemberId, price: Money, due: Day }
            invariant price <= Money::LIMIT
            refuses { member: MemberId(1), price: Money(2000000), due: Day(1) },
        /// The member collected the tool, at its price. Nothing more happens to it.
        Collected { member: MemberId, price: Money }
            invariant price <= Money::LIMIT
            refuses { member: MemberId(1), price: Money(2000000) },
        /// The due day passed with nothing done. Nothing more happens to it.
        Expired { member: MemberId },
    }
    handles: Ask, Review, Accept, Collect, Expire,
    initial: NotRequested,
    terminal: Collected | Expired,
    steps left {
        NotRequested => 4,
        Requested => 3,
        Quoted | Referred => 2,
        Accepted => 1,
    }
    may become {
        NotRequested => itself | Requested | Quoted | Referred | Accepted | Collected | Expired,
        // A booking that waits stays as it is or expires, and otherwise only moves on.
        Requested | Quoted | Referred | Accepted => itself | Expired,
        Requested => Quoted | Referred,
        Requested | Quoted => Accepted,
        Requested | Quoted | Accepted => Collected,
    }
}

aggregate! {
    /// What was paid for one collected booking.
    Payment of one state { amount: Money },
    handles: Take,
    initial: Payment { amount: Money::ZERO },
    terminal: none,
    may become {
        Payment => itself,
    }
}

aggregate! {
    /// A till: what it has taken. Staff open it, and every collection settles into it later.
    Till of one state { takings: Money }
        invariant takings <= Money::LIMIT
        refuses { takings: Money(2000000) },
    handles: Open, Settle,
    initial: Till { takings: Money::ZERO },
    terminal: none,
    may become {
        Till(before) => itself(after): before.takings <= after.takings,
    }
}

aggregate! {
    /// The safety course some tools need: members enrol on it, and once it is held each of them is
    /// certified.
    Course {
        /// Open: members enrol on it.
        Open { attendees: Attendees },
        /// Held, with the members who took it.
        Held { attendees: Attendees },
    }
    handles: Enrol, Hold, Accredit,
    initial: Open { attendees: Attendees::EMPTY },
    terminal: none,
    may become {
        Open => itself | Held,
        Held => itself,
    }
}

aggregate! {
    /// A rack of the tools the shop hires out, each at its rate, which is never over the most a
    /// tool is hired for.
    Rack of one state { tools: Tools }
        invariant tools.all(|tool: Tool| tool.rate <= Money::LIMIT)
        refuses { tools: Tools([Tool { id: ToolId(1), rate: Money(2000000) }]) },
    handles: Stock, Withdraw, Reprice,
    initial: Rack { tools: Tools::EMPTY },
    terminal: none,
    may become {
        Rack => itself,
    }
}

aggregate! {
    /// A voucher staff raise for the day book: its postings, and a fee where there is one.
    Voucher {
        /// Not raised yet: the voucher before its first event.
        NotRaised,
        /// Raised with its postings, not written in the day book yet.
        Raised { postings: Postings },
        /// Written in the day book.
        Written { postings: Postings },
    }
    handles: Raise, Write,
    initial: NotRaised,
    terminal: Written,
    steps left {
        NotRaised => 2,
        Raised => 1,
    }
    may become {
        NotRaised => itself | Raised | Written,
        Raised => itself | Written,
    }
}

aggregate! {
    /// The shop's day book: everything it has posted, and of that, what it has charged in fees.
    Daybook of one state { total: Money, fees: Money },
    handles: Post, Charge, Bill,
    initial: Daybook { total: Money::ZERO, fees: Money::ZERO },
    terminal: none,
    may become {
        Daybook => itself,
    }
}

command! {
    /// Join with a card, carrying whether some member already holds it.
    Join { card: Card, card_use: CardUse from facts } creates Member;

    events {
        /// The member joined with their card.
        Joined { card: Card }: NotJoined => Joined { card },
    }
    errors {
        /// Another member holds the card.
        CardTaken,
    }

    decide {
        NotJoined =>
            if command.card_use == CardUse::Taken { reject CardTaken }
            else { Joined { card: command.card } },
    }

    examples {
        Joined:           given NotJoined, when Join { card: Card(10), card_use: CardUse::Free };
        reject CardTaken: given NotJoined, when Join { card: Card(10), card_use: CardUse::Taken };
    }
}

command! {
    /// Reward a member for a first collection.
    Reward changes Member;

    events {
        /// The member is rewarded, and keeps their card.
        Rewarded: Joined(member) => Rewarded { card: member.card },
    }
    errors {
        /// A member is rewarded once; a later collection tries and is rejected.
        AlreadyRewarded,
    }

    decide {
        Joined => Rewarded,
        Rewarded => reject AlreadyRewarded,
    }

    examples {
        Rewarded:               given Joined { card: Card(10) }, when Reward;
        reject AlreadyRewarded: given Rewarded { card: Card(10) }, when Reward;
    }
}

command! {
    /// Certify a member who took the safety course: a member who joined is rewarded, and one
    /// rewarded before stays as they are.
    Certify changes Member;

    events {
        /// The member is rewarded for the course, and keeps their card.
        Certified: Joined(member) => Rewarded { card: member.card },
    }
    errors: none,

    decide {
        Joined => Certified,
        Rewarded => nothing,
    }

    examples {
        Certified: given Joined { card: Card(10) }, when Certify;
    }
}

command! {
    /// Staff put a member on the safety course, carrying whether they are a member.
    Enrol { attendee: MemberId, standing: Membership from facts } changes Course;

    events {
        /// The member is on the course, after those who enrolled before.
        Enrolled { attendees: Attendees }: Open => Open { attendees },
    }
    errors {
        /// Only a member takes the course.
        NotAMember,
        /// The course takes no more.
        Full,
    }

    decide {
        Open(course) =>
            if command.standing == Membership::NotMember { reject NotAMember }
            else if course.attendees.is_full() { reject Full }
            else { Enrolled { attendees: course.attendees.with(command.attendee) } },
        Held => nothing,
    }

    examples {
        let enrol = Enrol { attendee: MemberId(1), standing: Membership::Member };

        Enrolled:          given Open { attendees: Attendees::EMPTY }, when enrol;
        reject NotAMember: given Open { attendees: Attendees::EMPTY }, when Enrol { attendee: MemberId(1), standing: Membership::NotMember };
        reject Full:       given Open { attendees: Attendees([MemberId(1), MemberId(2), MemberId(3), MemberId(4), MemberId(5), MemberId(6), MemberId(7), MemberId(8)]) }, when enrol;
    }
}

command! {
    /// Staff hold the safety course: each member on it is certified.
    Hold changes Course;

    events {
        /// The course is given to the members on it, whom the event carries for its policy.
        Given { attendees: Attendees }: Open => Held { attendees },
    }
    errors: none,

    decide {
        Open(course) => Given { attendees: course.attendees },
        Held => nothing,
    }

    examples {
        Given: given Open { attendees: Attendees([MemberId(1), MemberId(2)]) }, when Hold;
    }
}

command! {
    /// Staff accredit a group trained elsewhere, carrying whether each of them is a member: each is
    /// certified, and the course stays as it is.
    Accredit { members: Attendees, standing: Membership from facts } changes Course;

    events {
        /// The group is accredited; the event carries its members for its policy.
        Accredited { members: Attendees }: Open(course) => Open { attendees: course.attendees },
        Accredited { members: Attendees }: Held(course) => Held { attendees: course.attendees },
    }
    errors {
        /// Only members are accredited.
        NotAMember,
    }

    decide {
        Open | Held =>
            if command.standing == Membership::NotMember { reject NotAMember }
            else { Accredited { members: command.members } },
    }

    examples {
        let accredit = Accredit { members: Attendees([MemberId(1), MemberId(2)]), standing: Membership::Member };

        Accredited:        given Open { attendees: Attendees::EMPTY }, when accredit;
        Accredited:        given Held { attendees: Attendees::EMPTY }, when accredit;
        reject NotAMember: given Open { attendees: Attendees::EMPTY }, when Accredit { standing: Membership::NotMember, ..accredit };
    }
}

command! {
    /// A member asks for a tool, carrying whether they are a member.
    Ask { member: MemberId, today: Day, membership: Membership from facts } creates Booking;

    events {
        /// The booking waits for a review until a week from today.
        Requested { member: MemberId, due: Day }: NotRequested => Requested { member, due },
    }
    errors {
        /// Only a member asks for a tool.
        NotAMember,
    }

    decide {
        NotRequested =>
            if command.membership == Membership::NotMember { reject NotAMember }
            else { Requested { member: command.member, due: command.today.week_later() } },
    }

    examples {
        Requested:         given NotRequested, when Ask { member: MemberId(1), today: Day(1), membership: Membership::Member };
        reject NotAMember: given NotRequested, when Ask { member: MemberId(1), today: Day(1), membership: Membership::NotMember };
    }
}

command! {
    /// A reviewer quotes a price or refers the booking.
    Review { verdict: Verdict, price: Money } changes Booking;

    events {
        /// The price is quoted; the arrow reads it from the event and the rest from the state.
        Quoted { price: Money }: Requested(booking) => Quoted { member: booking.member, price, due: booking.due },
        /// The booking is referred to someone senior, and waits for them until its due day.
        Referred:                Requested(booking) => Referred { member: booking.member, due: booking.due },
    }
    errors {
        /// The price quoted is over the most a tool is hired for.
        TooDear,
    }

    decide {
        Requested =>
            if command.verdict == Verdict::Refer { Referred }
            else if command.price <= Money::LIMIT { Quoted { price: command.price } }
            else { reject TooDear },
        Quoted | Referred | Accepted | Collected | Expired => nothing,
    }

    examples {
        let requested = Requested { member: MemberId(1), due: Day(8) };

        Quoted:         given requested, when Review { verdict: Verdict::Quote, price: Money(5) };
        Referred:       given requested, when Review { verdict: Verdict::Refer, price: Money(5) };
        reject TooDear: given requested, when Review { verdict: Verdict::Quote, price: Money(2000000) };
    }
}

command! {
    /// The member accepts the price.
    Accept { member: MemberId, today: Day } changes Booking;

    events {
        /// The member accepted the price; the booking waits for them to collect the tool.
        Accepted: Quoted(booking) => Accepted { member: booking.member, price: booking.price, due: booking.due },
    }
    errors {
        /// Only the member who asked accepts; this is decided first.
        NotTheirs,
        /// The due day has passed; decided only for the member who asked.
        TooLate,
        /// Only a quoted price is accepted.
        NotQuoted,
    }

    decide {
        Quoted(booking) =>
            if command.member != booking.member { reject NotTheirs }
            else if command.today > booking.due { reject TooLate }
            else { Accepted },
        Requested | Referred => reject NotQuoted,
        Accepted | Collected | Expired => nothing,
    }

    examples {
        let quoted = Quoted { member: MemberId(1), price: Money(5), due: Day(8) };

        Accepted:         given quoted, when Accept { member: MemberId(1), today: Day(2) };
        // Both checks fail here; the order says it is `NotTheirs`.
        reject NotTheirs: given quoted, when Accept { member: MemberId(2), today: Day(9) };
        reject TooLate:   given quoted, when Accept { member: MemberId(1), today: Day(9) };
        reject NotQuoted: given Requested { member: MemberId(1), due: Day(8) }, when Accept { member: MemberId(1), today: Day(2) };
    }
}

command! {
    /// The member collects the tool.
    Collect changes Booking;

    events {
        /// Collected; the event carries the member and the price for its policy.
        Collected { member: MemberId, price: Money }: Accepted => Collected { member, price },
    }
    errors {
        /// Only an accepted booking is collected.
        NotAccepted,
    }

    decide {
        Accepted(booking) => Collected { member: booking.member, price: booking.price },
        Collected => nothing,
        Requested | Quoted | Referred | Expired => reject NotAccepted,
    }

    examples {
        Collected:          given Accepted { member: MemberId(1), price: Money(5), due: Day(8) }, when Collect;
        reject NotAccepted: given Quoted { member: MemberId(1), price: Money(5), due: Day(8) }, when Collect;
    }
}

command! {
    /// The clock: a booking past its due day expires, from any of the four states that wait.
    Expire { today: Day } changes Booking;

    events {
        /// The due day passed with nothing done.
        Expired: Requested(booking) | Quoted(booking) | Referred(booking) | Accepted(booking) => Expired { member: booking.member },
    }
    errors: none,

    decide {
        Requested(booking) | Quoted(booking) | Referred(booking) | Accepted(booking) =>
            if command.today > booking.due { Expired } else { nothing },
        Collected | Expired => nothing,
    }

    examples {
        let expire = Expire { today: Day(9) };

        Expired: given Requested { member: MemberId(1), due: Day(8) }, when expire;
        Expired: given Quoted { member: MemberId(1), price: Money(5), due: Day(8) }, when expire;
        Expired: given Referred { member: MemberId(1), due: Day(8) }, when expire;
        Expired: given Accepted { member: MemberId(1), price: Money(5), due: Day(8) }, when expire;
    }
}

command! {
    /// The payment for a collected booking.
    Take { amount: Money } creates Payment;

    events {
        /// The payment is taken, of the amount the command carries.
        Taken { amount: Money }: Payment => Payment { amount },
    }
    errors: none,

    decide {
        Payment => Taken { amount: command.amount },
    }

    examples {
        Taken: given Payment { amount: Money::ZERO }, when Take { amount: Money(5) };
    }
}

command! {
    /// Staff open a till.
    Open creates Till;

    events {
        /// The till is opened, holding what it held: nothing, for a new one.
        Opened: Till(till) => Till { takings: till.takings },
    }
    errors: none,

    decide {
        Till => Opened,
    }

    examples {
        Opened: given Till { takings: Money::ZERO }, when Open;
    }
}

command! {
    /// A collection settled into the till.
    Settle { amount: Money } changes Till;

    events {
        /// The amount is added to the till's takings.
        Settled { amount: Money }: Till(till) => Till { takings: till.takings.plus(amount) },
    }
    errors {
        /// The till would go over its limit.
        Full,
    }

    decide {
        Till(till) =>
            if till.takings.can_take(command.amount) { Settled { amount: command.amount } }
            else { reject Full },
    }

    examples {
        Settled:     given Till { takings: Money::ZERO }, when Settle { amount: Money(5) };
        reject Full: given Till { takings: Money::LIMIT }, when Settle { amount: Money(5) };
    }
}

command! {
    /// Staff put up a rack with its tools.
    Stock { tools: Tools } creates Rack;

    events {
        /// The rack holds the tools the command carries.
        Stocked { tools: Tools }: Rack => Rack { tools },
    }
    errors {
        /// A tool's rate is over the most a tool is hired for.
        TooDear,
    }

    decide {
        Rack =>
            if command.tools.all(|tool: Tool| tool.rate <= Money::LIMIT) { Stocked { tools: command.tools } }
            else { reject TooDear },
    }

    examples {
        Stocked:        given Rack { tools: Tools::EMPTY }, when Stock { tools: Tools([Tool { id: ToolId(1), rate: Money(5) }]) };
        reject TooDear: given Rack { tools: Tools::EMPTY }, when Stock { tools: Tools([Tool { id: ToolId(1), rate: Money(2000000) }]) };
    }
}

command! {
    /// Staff take a tool off its rack, by its number: the list has no place to name, so the tool
    /// goes by a condition.
    Withdraw { tool: ToolId } changes Rack;

    events {
        /// The tool is off the rack, and the other tools stay in the order they were: the event
        /// carries the tool taken off, and the arrow takes it off by a condition.
        Withdrawn { tool: ToolId }: Rack(rack) => Rack { tools: rack.tools.without(|held: Tool| held.id == tool) },
    }
    errors: none,

    decide {
        Rack(rack) =>
            if rack.tools.any(|held: Tool| held.id == command.tool) { Withdrawn { tool: command.tool } }
            else { nothing },
    }

    examples {
        Withdrawn: given Rack { tools: Tools([Tool { id: ToolId(1), rate: Money(5) }, Tool { id: ToolId(2), rate: Money(7) }]) }, when Withdraw { tool: ToolId(1) };
    }
}

command! {
    /// Staff change the rate of a tool on its rack, by its number. The decision reads the tool by
    /// its number with `first`: a tool not on the rack reads as one already at the new rate, so
    /// that, as a tool at its rate, nothing changes.
    Reprice { tool: ToolId, rate: Money } changes Rack;

    events {
        /// The tool is at its new rate, and the other tools as they were, in the same order.
        Repriced { tool: ToolId, rate: Money }: Rack(rack) => Rack { tools: rack.tools.replacing(|held: Tool| held.id == tool, |held: Tool| Tool { id: held.id, rate }) },
    }
    errors {
        /// The new rate is over the most a tool is hired for.
        TooDear,
    }

    decide {
        Rack(rack) =>
            if command.rate > Money::LIMIT { reject TooDear }
            else if rack.tools.first(|held: Tool| held.id == command.tool, Tool { id: command.tool, rate: command.rate }).rate == command.rate { nothing }
            else { Repriced { tool: command.tool, rate: command.rate } },
    }

    examples {
        let rack = Rack { tools: Tools([Tool { id: ToolId(1), rate: Money(5) }, Tool { id: ToolId(2), rate: Money(7) }]) };

        Repriced:       given rack, when Reprice { tool: ToolId(1), rate: Money(6) };
        reject TooDear: given rack, when Reprice { tool: ToolId(1), rate: Money(2000000) };
    }
}

aggregate! {
    /// A bay of the yard, rented to keep tools in: as wide and deep as the yard allows, made
    /// narrower, never wider, until it is vacated.
    Bay {
        /// Not rented yet: the bay before its first event.
        NotRented,
        /// Rented, at least a metre on each side, and covering at most a square of the yard's
        /// side.
        Rented { width: Metres, depth: Metres }
            invariant width.at_least_one() && depth.at_least_one()
                && width.area(depth) <= Metres::LONGEST.area(Metres::LONGEST)
            refuses { width: Metres::NONE, depth: Metres(3) },
        /// Vacated. Nothing more happens to it.
        Vacated,
    }
    handles: Rent, Narrow, proved by lemma_a_narrower_bay_covers_less, Vacate,
    initial: NotRented,
    terminal: Vacated,
    steps left {
        NotRented => Metres::LONGEST.area(Metres::LONGEST) + 2, proved by lemma_a_rented_bay_fits_the_yard,
        Rented(bay) => bay.width.area(bay.depth) + 1, proved by lemma_a_narrower_bay_covers_less,
    }
    may become {
        NotRented => itself | Rented | Vacated,
        Rented(before) => itself(after): after.width.area(after.depth) <= before.width.area(before.depth),
        Rented => Vacated,
    }
}

command! {
    /// Rent a bay of the yard, as wide and deep as the yard allows.
    Rent { width: Metres, depth: Metres } creates Bay;

    events {
        /// The bay is rented.
        Rented { width: Metres, depth: Metres }: NotRented => Rented { width, depth }, proved by lemma_a_rented_bay_fits_the_yard,
    }
    errors {
        /// The bay asked for is less than a metre on a side, or longer on a side than the yard.
        DoesNotFit,
    }

    decide {
        NotRented =>
            if command.width.at_least_one() && command.depth.at_least_one()
                && command.width <= Metres::LONGEST && command.depth <= Metres::LONGEST {
                Rented { width: command.width, depth: command.depth }
            }
            else { reject DoesNotFit },
    }

    examples {
        Rented:            given NotRented, when Rent { width: Metres(2), depth: Metres(3) };
        reject DoesNotFit: given NotRented, when Rent { width: Metres(200), depth: Metres(3) };
    }
}

command! {
    /// Make a rented bay narrower.
    Narrow { width: Metres } changes Bay;

    events {
        /// The bay is as narrow as asked, which is narrower than it was.
        Narrowed { width: Metres }: Rented(bay) => Rented { width: bay.width.shorter_of(width), depth: bay.depth }, proved by lemma_a_narrower_bay_covers_less,
    }
    errors {
        /// The width asked is less than a metre, or no narrower than the bay.
        NotNarrower,
    }

    decide {
        Rented(bay) =>
            if command.width.at_least_one() && command.width < bay.width { Narrowed { width: command.width } }
            else { reject NotNarrower },
        Vacated => nothing,
    }

    examples {
        let rented = Rented { width: Metres(2), depth: Metres(3) };
        Narrowed:           given rented, when Narrow { width: Metres(1) };
        reject NotNarrower: given rented, when Narrow { width: Metres(2) };
    }
}

command! {
    /// Vacate a rented bay.
    Vacate changes Bay;

    events {
        /// The bay is vacated.
        Vacated: Rented => Vacated,
    }
    errors: none,

    decide {
        Rented => Vacated,
        Vacated => nothing,
    }

    examples {
        Vacated: given Rented { width: Metres(2), depth: Metres(3) }, when Vacate;
    }
}

command! {
    /// Staff raise a voucher for the day book: its postings, and a fee, zero where there is none.
    Raise { postings: Postings, fee: Money } creates Voucher;

    events {
        /// The voucher is raised with its postings and no fee.
        Raised { postings: Postings }: NotRaised => Raised { postings },
        /// The voucher is raised with its postings and a fee, which its event carries for its
        /// policy.
        RaisedWithFee { postings: Postings, fee: Money }: NotRaised => Raised { postings },
    }
    errors: none,

    decide {
        NotRaised =>
            if command.fee == Money::ZERO { Raised { postings: command.postings } }
            else { RaisedWithFee { postings: command.postings, fee: command.fee } },
    }

    examples {
        let postings = Postings([Posting { tool: ToolId(1), amount: Money(5) }]);

        Raised:        given NotRaised, when Raise { postings, fee: Money::ZERO };
        RaisedWithFee: given NotRaised, when Raise { postings, fee: Money(1) };
    }
}

command! {
    /// Write a raised voucher in the day book.
    Write changes Voucher;

    events {
        /// The voucher is written, with its postings, which the event carries for its policy.
        Written { postings: Postings }: Raised => Written { postings },
    }
    errors: none,

    decide {
        Raised(voucher) => Written { postings: voucher.postings },
        Written => nothing,
    }

    examples {
        Written: given Raised { postings: Postings([Posting { tool: ToolId(1), amount: Money(5) }]) }, when Write;
    }
}

command! {
    /// Post an amount to the day book.
    Post { amount: Money } changes Daybook;

    events {
        /// The day book holds the amount in its total.
        Posted { amount: Money }: Daybook(book) => Daybook { total: book.total.plus(amount), fees: book.fees },
    }
    errors: none,

    decide {
        Daybook => Posted { amount: command.amount },
    }

    examples {
        Posted: given Daybook { total: Money::ZERO, fees: Money::ZERO }, when Post { amount: Money(5) };
    }
}

command! {
    /// Charge a fee to the day book, which then posts it.
    Charge { amount: Money } changes Daybook;

    events {
        /// The day book counts the amount among its fees.
        Charged { amount: Money }: Daybook(book) => Daybook { total: book.total, fees: book.fees.plus(amount) },
    }
    errors: none,

    decide {
        Daybook => Charged { amount: command.amount },
    }

    examples {
        Charged: given Daybook { total: Money::ZERO, fees: Money::ZERO }, when Charge { amount: Money(1) };
    }
}

command! {
    /// Staff bill the fees of the day: each is charged to the day book, which then posts it.
    Bill { fees: Fees } changes Daybook;

    events {
        /// The fees are billed, and the event carries them for its policy; the day book stays as
        /// it is until each is charged.
        Billed { fees: Fees }: Daybook(book) => Daybook { total: book.total, fees: book.fees },
    }
    errors: none,

    decide {
        Daybook => Billed { fees: command.fees },
    }

    examples {
        Billed: given Daybook { total: Money::ZERO, fees: Money::ZERO }, when Bill { fees: Fees([Money(2), Money(3)]) };
    }
}

bounded_context! {
    /// The hire shop: its members, their bookings, the payment of each collected booking, its
    /// tills and its racks of tools.
    Hire {
        members:  Member by MemberId,
        bookings: Booking by BookingId,
        payments: Payment by BookingId,
        tills:    Till by TillId,
        racks:    Rack by RackId,
        course:   Course,
        bays:     Bay by BayId,
        vouchers: Voucher by VoucherId,
        daybook:  Daybook,
    }

    actors {
        /// A member of the hire shop, asking for a tool and accepting its price: the member they
        /// are signed in as.
        Customer(MemberId),
        /// The hire shop's staff: they join members, review bookings, record collections and
        /// keep the racks.
        Staff,
        /// The shop's own system: the clock, and what it put off.
        System,
    }

    commands {
        /// Whether a member who joined holds the card already, as the command says: the fact
        /// walks every member.
        external Join(id) creates members, sent by Staff,
            facts: (command.card_use == CardUse::Taken) == members.any(|member| match member {
                Joined(held) | Rewarded(held) => held.card == command.card,
                NotJoined => false,
            }),
            shown by a_member_joins_with_a_card_nobody_holds;
        /// Whether the member asking joined, as the command says: the fact reads one member by
        /// their key.
        external Ask(id) creates bookings, sent by Customer(command.member),
            facts: (command.membership == Membership::Member) == match members.get(command.member) {
                Some(Joined) | Some(Rewarded) => true,
                Some(NotJoined) | None => false,
            },
            shown by a_member_asks_and_a_review_is_awaited;
        external Review(id) on bookings, sent by Staff, facts: none,
            shown by a_reviewer_quotes_a_price;
        external Accept(id) on bookings, sent by Customer(command.member), facts: none,
            shown by the_member_accepts_the_price;
        external Collect(id) on bookings, sent by Staff, facts: none,
            proved by lemma_collecting_keeps_the_invariants,
            shown by a_collection_is_paid_rewarded_and_settled_later;
        external Expire(id) on bookings, sent by System, facts: none,
            shown by a_quote_past_its_day_expires;
        external Open(id) creates tills, sent by Staff, facts: none,
            shown by the_counter_till_is_opened;
        external Settle(id) on tills, sent by System, facts: none,
            shown by a_collection_is_settled_into_the_till;
        external Stock(id) creates racks, sent by Staff, facts: none,
            shown by a_rack_is_stocked;
        external Withdraw(id) on racks, sent by Staff, facts: none,
            shown by a_tool_is_taken_off_its_rack;
        external Reprice(id) on racks, sent by Staff, facts: none,
            shown by a_tool_on_a_rack_is_repriced;
        /// Whether the member put on the course joined, as the command says: the fact asks the
        /// store a question written by hand, the helper `spec_joined` and its code `joined`.
        external Enrol on course, sent by Staff,
            facts: (command.standing == Membership::Member) == spec_joined(members, command),
            shown by a_member_is_put_on_the_course;
        external Hold on course, sent by Staff, facts: none,
            proved by lemma_holding_the_course_keeps_the_invariants,
            shown by the_course_is_held_and_each_member_on_it_certified;
        /// Whether each member of the group joined, as the command says: the fact reads each by
        /// their key.
        external Accredit on course, sent by Staff,
            facts: (command.standing == Membership::Member) == command.members.all(|member: MemberId| match members.get(member) {
                Some(Joined) | Some(Rewarded) => true,
                Some(NotJoined) | None => false,
            }),
            proved by lemma_accrediting_keeps_the_invariants,
            shown by a_group_trained_elsewhere_is_accredited;
        external Rent(id) creates bays, sent by Staff, facts: none,
            shown by a_bay_of_the_yard_is_rented;
        external Narrow(id) on bays, sent by Staff, facts: none,
            shown by a_rented_bay_is_made_narrower;
        external Vacate(id) on bays, sent by Staff, facts: none,
            shown by a_rented_bay_is_vacated;
        external Raise(id) creates vouchers, sent by Staff, facts: none,
            proved by lemma_raising_a_voucher_keeps_the_invariants,
            shown by a_voucher_is_raised_written_and_each_posting_posted;
        external Bill on daybook, sent by Staff, facts: none,
            proved by lemma_billing_keeps_the_invariants,
            shown by the_fees_of_the_day_are_billed_each_charged_and_posted;
        internal Take(id) creates payments;
        internal Reward(id) on members;
        internal Certify(id) on members;
        internal Write(id) on vouchers;
        internal Post on daybook;
        internal Charge on daybook;
    }

    requests {
        /// Wake the booking on this day, to expire it if it still waits.
        WakeOn(BookingId, Day), answered by Expire;
        /// Hand the tool over to the member.
        HandOver(BookingId), answered by nothing;
        /// Tell the member the booking expired.
        TellExpired(BookingId), answered by nothing;
        /// Print the certificates of the members who took the safety course.
        PrintCertificates(Attendees), answered by nothing;
    }

    waiting {
        Member(id) {
            Joined | Rewarded => nothing;
        }
        Booking(id) {
            /// A requested booking waits for a reviewer until its due day. Staff review it
            /// unasked; what is asked is the clock, to wake the booking on that day.
            Requested(booking) => Review(id: BookingId), asked by WakeOn(id, booking.due);
            /// A quoted booking waits for the member to accept the price until the same due day,
            /// and the clock asked when the booking was requested still wakes it on that day: the
            /// review that quotes does not answer that request, so it sends nothing.
            Quoted(booking) => Accept(id: BookingId), asked by WakeOn(id, booking.due);
            // The member collects a booking unasked: nothing is sent for it.
            Referred | Accepted => nothing;
        }
        Bay(id) {
            Rented => nothing;
        }
        Voucher(id) {
            // A raised voucher is written at once, in the same unit of work.
            Raised => nothing;
        }
    }

    policies {
        Member(id) {
            Join::Joined       => nothing;
            Reward::Rewarded   => nothing;
            Certify::Certified => nothing;
        }
        Booking(id) {
            Ask::Requested { due }               => outside WakeOn(id, due);
            Review::Quoted                       => nothing;
            Review::Referred                     => nothing;
            Accept::Accepted                     => nothing;
            Collect::Collected { member, price } =>
                now Take(id) { amount: price },
                attempt Reward(member),
                later Settle(TillId::COUNTER) { amount: price } because HotAggregate,
                outside HandOver(id);
            Expire::Expired                      => outside TellExpired(id);
        }
        Payment(id) {
            Take::Taken => nothing;
        }
        Till(id) {
            Open::Opened    => nothing;
            Settle::Settled => nothing;
        }
        Rack(id) {
            Stock::Stocked       => nothing;
            Withdraw::Withdrawn  => nothing;
            Reprice::Repriced    => nothing;
        }
        Course {
            Enrol::Enrolled             => nothing;
            Hold::Given { attendees }   =>
                each attendees, |attendee: MemberId| now Certify(attendee),
                outside PrintCertificates(attendees);
            Accredit::Accredited { members } => each members, |member: MemberId| now Certify(member);
        }
        Bay(id) {
            Rent::Rented     => nothing;
            Narrow::Narrowed => nothing;
            Vacate::Vacated  => nothing;
        }
        Voucher(id) {
            Raise::Raised                => now Write(id);
            Raise::RaisedWithFee { fee } => now Write(id), now Charge { amount: fee };
            Write::Written { postings }  => each postings, |posting: Posting| now Post { amount: posting.amount };
        }
        Daybook {
            Post::Posted               => nothing;
            Charge::Charged { amount } => now Post { amount };
            Bill::Billed { fees }      => each fees, |fee: Money| now Charge { amount: fee };
        }
    }

    invariants {
        /// Every booking belongs to a member who joined, and a collected one is paid for, at its
        /// price. Between the steps of a collection this is broken; after the command it holds
        /// again.
        bookings_belong_to_members_and_are_paid: forall |id: BookingId| #![trigger bookings.has(id)]
            bookings.has(id) ==> belongs_and_is_paid(members, payments, id, bookings.at(id))
            refuses {
                bookings: { BookingId(1) => Booking::Requested { member: MemberId(1), due: Day(8) } },
                rest: empty,
            },
        /// A payment is taken only for a booking collected, so a collection never meets a payment
        /// taken before it, and its payment taken at once is never rejected.
        payments_are_of_collected_bookings: forall |id: BookingId| #![trigger payments.has(id)]
            payments.has(id) ==> bookings.has(id) && bookings.at(id) is Collected
            refuses { payments: { BookingId(1) => Payment { amount: Money(5) } }, rest: empty },
        /// Everyone on the safety course is a member who joined, and once the course is held each
        /// of them is rewarded. Between the steps of the course held this is broken; after the
        /// command it holds again.
        everyone_on_the_course_is_a_member: on_the_course(members, course)
            refuses { course: Course::Held { attendees: Attendees([MemberId(1)]) }, rest: empty },
    }
}

verus! {

/// Whether `member` is a member who joined: stored among `members`, and not in the state Not
/// joined.
pub open spec fn is_member(members: Map<MemberId, Member>, member: MemberId) -> bool {
    members.contains_key(member) && !(members[member] is NotJoined)
}

/// The invariant's condition on one booking: its member joined, and once it is collected, a
/// payment of its price is stored under its identifier. A booking not requested meets it.
pub open spec fn belongs_and_is_paid(
    members: Map<MemberId, Member>,
    payments: Map<BookingId, Payment>,
    id: BookingId,
    booking: Booking,
) -> bool {
    match booking {
        Booking::NotRequested => true,
        Booking::Requested(b) => is_member(members, b.member),
        Booking::Quoted(b) => is_member(members, b.member),
        Booking::Referred(b) => is_member(members, b.member),
        Booking::Accepted(b) => is_member(members, b.member),
        Booking::Collected(b) => is_member(members, b.member) && payments.contains_key(id)
            && payments[id].amount == b.price,
        Booking::Expired(b) => is_member(members, b.member),
    }
}

/// A member who joined stays one when the members change only by a new one, or by a member who
/// joined being rewarded.
proof fn lemma_members_stay(before: Map<MemberId, Member>, after: Map<MemberId, Member>)
    requires
        forall|member: MemberId| #[trigger]
            before.contains_key(member) ==> after.contains_key(member) && (!(
            before[member] is NotJoined) ==> !(after[member] is NotJoined)),
    ensures
        forall|member: MemberId| is_member(before, member) ==> #[trigger] is_member(after, member),
{
}

/// Whether the member put on the course joined: the question the fact of `Enrol` asks of the
/// store, written by hand.
pub open spec fn spec_joined(members: Map<MemberId, Member>, command: Enrol) -> bool {
    is_member(members, command.attendee)
}

/// The code of `spec_joined`, over the members held in memory, which the port that holds the
/// context in memory answers the question with.
pub fn joined(members: &Table<MemberId, Member>, command: Enrol) -> (out: bool)
    ensures
        out == spec_joined(members@, command),
{
    match members.get(&command.attendee) {
        Some(member) => match *member {
            Member::NotJoined => false,
            Member::Joined(_) => true,
            Member::Rewarded(_) => true,
        },
        None => false,
    }
}

/// Whether `member` is a member rewarded: stored among `members`, in the state Rewarded.
pub open spec fn is_rewarded(members: Map<MemberId, Member>, member: MemberId) -> bool {
    members.contains_key(member) && members[member] is Rewarded
}

/// The invariant's condition on the safety course: each member on it is a member who joined, and
/// once it is held, a member rewarded.
pub open spec fn on_the_course(members: Map<MemberId, Member>, course: Course) -> bool {
    match course {
        Course::Open(open) => open.attendees.spec_all(
            |attendee: MemberId| is_member(members, attendee),
        ),
        Course::Held(held) => held.attendees.spec_all(
            |attendee: MemberId| is_rewarded(members, attendee),
        ),
    }
}

/// The course keeps its condition where the members change so that a member who joined stays
/// one and a member rewarded stays rewarded: read one member at a time (`lemma_all_is_every`).
proof fn lemma_course_stays(
    before: Map<MemberId, Member>,
    after: Map<MemberId, Member>,
    course: Course,
)
    requires
        on_the_course(before, course),
        forall|member: MemberId| is_member(before, member) ==> #[trigger] is_member(after, member),
        forall|member: MemberId|
            is_rewarded(before, member) ==> #[trigger] is_rewarded(after, member),
    ensures
        on_the_course(after, course),
{
    match course {
        Course::Open(open) => {
            open.attendees.lemma_all_is_every(|attendee: MemberId| is_member(before, attendee));
            open.attendees.lemma_all_is_every(|attendee: MemberId| is_member(after, attendee));
        },
        Course::Held(held) => {
            held.attendees.lemma_all_is_every(|attendee: MemberId| is_rewarded(before, attendee));
            held.attendees.lemma_all_is_every(|attendee: MemberId| is_rewarded(after, attendee));
        },
    }
}

/// What holds between the certifications of the course `held`, in the chain of the course held
/// from `hire`: the course is held, no other table but the members changed, every member who
/// joined still is one, and every member rewarded still is.
pub open spec fn certified_so_far(hire: Hire, held: Course, context: Hire) -> bool {
    &&& context.course == held
    &&& context.bookings == hire.bookings
    &&& context.payments == hire.payments
    &&& context.tills == hire.tills
    &&& context.racks == hire.racks
    &&& forall|member: MemberId|
        is_member(hire.members, member) ==> #[trigger] is_member(context.members, member)
    &&& forall|member: MemberId|
        is_rewarded(hire.members, member) ==> #[trigger] is_rewarded(context.members, member)
}

/// One member more certified: the member at `at`, who joined, is certified, and what held of the
/// members before holds of them and of this one.
proof fn lemma_one_more_certified(
    hire: Hire,
    held: Course,
    elements: Seq<MemberId>,
    context: Hire,
    at: int,
)
    requires
        0 <= at < elements.len(),
        is_member(hire.members, elements[at]),
        certified_so_far(hire, held, context),
        forall|i: int| 0 <= i < at ==> #[trigger] is_rewarded(context.members, elements[i]),
    ensures
        context.step(Routed::Internal(Internal::Certify(elements[at], Certify))) matches Ok(done)
            && certified_so_far(hire, held, done.0) && forall|i: int|
            0 <= i < at + 1 ==> #[trigger] is_rewarded(done.0.members, elements[i]),
{
    let member = elements[at];
    assert(is_member(context.members, member));
    let after = context.step(Routed::Internal(Internal::Certify(member, Certify)))->Ok_0.0;
    // A member who joined is rewarded, and one rewarded stays so: nothing else changes.
    match context.members[member] {
        Member::Joined(joined) => {
            assert(after.members == context.members.insert(
                member,
                Member::Rewarded(RewardedMember { card: joined.card }),
            ));
        },
        Member::Rewarded(_) => {
            assert(after.members == context.members);
        },
        Member::NotJoined => {},
    }
    assert forall|other: MemberId| is_member(hire.members, other) implies #[trigger] is_member(
        after.members,
        other,
    ) by {
        assert(is_member(context.members, other));
    }
    assert forall|other: MemberId| is_rewarded(hire.members, other) implies #[trigger] is_rewarded(
        after.members,
        other,
    ) by {
        assert(is_rewarded(context.members, other));
    }
    assert forall|i: int| 0 <= i < at + 1 implies #[trigger] is_rewarded(
        after.members,
        elements[i],
    ) by {
        if i < at {
            assert(is_rewarded(context.members, elements[i]));
        }
    }
    assert(certified_so_far(hire, held, after));
}

/// The safety course held: the course is held with the members on it, each of them is certified
/// at once, in the order they enrolled, and their certificates are printed. The invariant of the
/// course is broken after the first step and holds again once the last member is certified. The
/// row is two stretches, the certifications and the request (`lemma_carried_joined`); the first is
/// the fold of the certifications' chains over the members on the course (`lemma_linked_each`),
/// and what holds after the first `at` of them holds after them all (`lemma_linked_each_keeps`,
/// `certified_so_far`). No certification is rejected, since everyone on the course is a member.
proof fn lemma_holding_the_course_keeps_the_invariants(hire: Hire, command: Hold)
    requires
        hire.sound(),
    ensures
        carried(hire, Routed::External(External::Hold(command))) matches Ok(done)
            ==> done.context.sound(),
        hire.step(Routed::External(External::Hold(command))) is Ok ==> carried(
            hire,
            Routed::External(External::Hold(command)),
        ) is Ok,
{
    let routed = Routed::<External, Internal>::External(External::Hold(command));
    lemma_handled_alone::<Hold, DomainEvent>(hire.course, command);
    lemma_carried_is_steady::<Hire>(hire, routed);
    if let Course::Open(open) = hire.course {
        let attendees = open.attendees;
        let elements = attendees.spec_elements();
        let certify = |attendee: MemberId| Then::Now(Internal::Certify(attendee, Certify));
        let first = hire.step(routed)->Ok_0;
        let certified = elements.map_values(certify);
        let printed = seq![Then::Outside(Request::PrintCertificates(attendees))];
        assert(Hire::reaction(first.1->Some_0) =~= certified + printed);
        lemma_carried_joined::<Hire>(hire, routed, certified, printed);
        lemma_linked_each::<Hire, MemberId>(begun(first), elements, certify);
        // Everyone on the course is a member: so is each element, and each is certified.
        attendees.lemma_all_is_every(|attendee: MemberId| is_member(hire.members, attendee));
        let holds = |chain: Carried<Hire>, at: int|
            certified_so_far(hire, first.0.course, chain.context) && forall|i: int|
                0 <= i < at ==> #[trigger] is_rewarded(chain.context.members, elements[i]);
        assert forall|chain: Carried<Hire>, at: int|
            0 <= at < elements.len() && #[trigger] holds(chain, at) implies (link(
            chain,
            certify(elements[at]),
        ) matches Ok(next) && holds(next, at + 1)) by {
            let one = Routed::<External, Internal>::Internal(
                Internal::Certify(elements[at], Certify),
            );
            lemma_one_more_certified(hire, first.0.course, elements, chain.context, at);
            lemma_quiet_command::<Hire>(chain.context, one);
        }
        lemma_linked_each_keeps::<Hire, MemberId>(begun(first), elements, certify, holds);
        reveal_with_fuel(linked, 2);
        let last = carried(hire, routed)->Ok_0.context;
        // Each member on the course is rewarded, and the bookings still belong to members.
        attendees.lemma_all_is_every(|attendee: MemberId| is_rewarded(last.members, attendee));
        assert forall|b: BookingId| #[trigger]
            last.bookings.contains_key(b) implies belongs_and_is_paid(
            last.members,
            last.payments,
            b,
            last.bookings[b],
        ) by {
            assert(hire.bookings.contains_key(b));
        }
    } else {
        // Nothing happens to a course held already.
        lemma_quiet_command::<Hire>(hire, routed);
    }
}

/// A group accredited: the course stays as it is, and each member of the group is certified at
/// once, in the order the command gives them. The chain is the fold of the certifications over
/// the group (`lemma_each_command_follows`), and what holds after the first `at` of them holds
/// after them all (`lemma_fanned_keeps`, `certified_so_far`). No certification is rejected: the
/// fact says each member of the group joined, which the decision holds true.
proof fn lemma_accrediting_keeps_the_invariants(hire: Hire, command: Accredit)
    requires
        hire.sound(),
        hire.truthful(&External::Accredit(command)),
    ensures
        carried(hire, Routed::External(External::Accredit(command))) matches Ok(done)
            ==> done.context.sound(),
        hire.step(Routed::External(External::Accredit(command))) is Ok ==> carried(
            hire,
            Routed::External(External::Accredit(command)),
        ) is Ok,
{
    let routed = Routed::<External, Internal>::External(External::Accredit(command));
    lemma_handled_alone::<Accredit, DomainEvent>(hire.course, command);
    lemma_carried_is_steady::<Hire>(hire, routed);
    if let Ok(first) = hire.step(routed) {
        let group = command.members;
        let elements = group.spec_elements();
        let certify = |member: MemberId| Internal::Certify(member, Certify);
        assert(Hire::reaction(first.1->Some_0) =~= each_now::<Hire, MemberId>(elements, certify));
        lemma_each_command_follows::<Hire, MemberId>(hire, routed, elements, certify);
        // The fact: each member of the group joined, read one at a time.
        let fits = |member: MemberId|
            match (if hire.members.contains_key(member) {
                Some(hire.members[member])
            } else {
                None
            }) {
                Some(Member::Joined(_)) => true,
                Some(Member::Rewarded(_)) => true,
                Some(Member::NotJoined) => false,
                None => false,
            };
        group.lemma_all_is_every(fits);
        assert(group.spec_all(fits));
        let holds = |context: Hire, at: int|
            certified_so_far(hire, first.0.course, context) && forall|i: int|
                0 <= i < at ==> #[trigger] is_rewarded(context.members, elements[i]);
        assert forall|context: Hire, at: int|
            0 <= at < elements.len() && #[trigger] holds(context, at) implies (context.step(
            Routed::Internal(certify(elements[at])),
        ) matches Ok(done) && holds(done.0, at + 1)) by {
            assert(fits(elements[at]));
            lemma_one_more_certified(hire, first.0.course, elements, context, at);
        }
        lemma_fanned_keeps::<Hire, MemberId>(begun(first), elements, certify, holds);
        let last = carried(hire, routed)->Ok_0.context;
        // The course is as it was, and keeps its members; the bookings still belong to members.
        assert(last.course == hire.course);
        lemma_course_stays(hire.members, last.members, hire.course);
        assert forall|b: BookingId| #[trigger]
            last.bookings.contains_key(b) implies belongs_and_is_paid(
            last.members,
            last.payments,
            b,
            last.bookings[b],
        ) by {
            assert(hire.bookings.contains_key(b));
        }
    }
}

/// Whether every table but the vouchers and the day book holds in `context` what it holds in
/// `hire`: no invariant reads those two, so every invariant that holds of `hire` holds of
/// `context`.
pub open spec fn books_alone_changed(hire: Hire, context: Hire) -> bool {
    &&& context.members == hire.members
    &&& context.bookings == hire.bookings
    &&& context.payments == hire.payments
    &&& context.tills == hire.tills
    &&& context.racks == hire.racks
    &&& context.course == hire.course
    &&& context.bays == hire.bays
}

/// Each posting of `postings` posted to the day book at once, from a context where the books alone
/// changed: none is rejected, and the books alone changed after them all.
proof fn lemma_each_posting_posted(hire: Hire, so_far: Carried<Hire>, postings: Postings)
    requires
        books_alone_changed(hire, so_far.context),
    ensures
        fanned(
            so_far,
            postings.spec_elements(),
            |posting: Posting| Internal::Post(Post { amount: posting.amount }),
        ) matches Ok(done) && books_alone_changed(hire, done.context),
{
    let elements = postings.spec_elements();
    let post = |posting: Posting| Internal::Post(Post { amount: posting.amount });
    let holds = |context: Hire, at: int| books_alone_changed(hire, context);
    assert forall|context: Hire, at: int|
        0 <= at < elements.len() && #[trigger] holds(context, at) implies (context.step(
        Routed::Internal(post(elements[at])),
    ) matches Ok(done) && holds(done.0, at + 1)) by {
        lemma_handled_alone::<Post, DomainEvent>(
            context.daybook,
            Post { amount: elements[at].amount },
        );
    }
    lemma_fanned_keeps::<Hire, Posting>(so_far, elements, post, holds);
}

/// A voucher raised, then written: the step of the writing, and its chain, which posts each of the
/// voucher's postings to the day book at once (`lemma_each_command_follows`). It is never
/// rejected, since the voucher just raised stands under its key, and the books alone change.
proof fn lemma_writing_posts_each_posting(hire: Hire, raised: Hire, id: VoucherId)
    requires
        books_alone_changed(hire, raised),
        raised.vouchers.contains_key(id),
        raised.vouchers[id] is Raised,
    ensures
        carried(raised, Routed::Internal(Internal::Write(id, Write))) matches Ok(done)
            && books_alone_changed(hire, done.context),
{
    let write = Routed::<External, Internal>::Internal(Internal::Write(id, Write));
    lemma_handled_in::<VoucherId, Write, DomainEvent>(raised.vouchers, id, Write);
    let written = raised.step(write)->Ok_0;
    let postings = raised.vouchers[id]->Raised_0.postings;
    let elements = postings.spec_elements();
    let post = |posting: Posting| Internal::Post(Post { amount: posting.amount });
    assert(Hire::reaction(written.1->Some_0) =~= each_now::<Hire, Posting>(elements, post));
    lemma_each_command_follows::<Hire, Posting>(raised, write, elements, post);
    lemma_each_posting_posted(hire, begun(written), postings);
}

/// Raising a voucher: the voucher is raised and written at once, and each of its postings posted
/// to the day book at once, in order; with a fee, the fee is then charged to the day book and
/// posted too. No invariant reads the vouchers or the day book, and nothing else changes, so
/// every invariant holds after it as before; and no command of the chain is rejected: the voucher
/// written is the one just raised, and the day book takes every posting and every fee.
proof fn lemma_raising_a_voucher_keeps_the_invariants(hire: Hire, id: VoucherId, command: Raise)
    requires
        hire.sound(),
    ensures
        carried(hire, Routed::External(External::Raise(id, command))) matches Ok(done)
            ==> done.context.sound(),
        hire.step(Routed::External(External::Raise(id, command))) is Ok ==> carried(
            hire,
            Routed::External(External::Raise(id, command)),
        ) is Ok,
{
    // The arms of `step` of the commands of this chain alone are read (`lemma_collecting_..`).
    hide(<Hire as BoundedContext>::step);
    broadcast use group_context;

    let routed = Routed::<External, Internal>::External(External::Raise(id, command));
    lemma_created_in::<VoucherId, Raise, DomainEvent>(hire.vouchers, id, command);
    lemma_carried_is_steady::<Hire>(hire, routed);
    lemma_carried_reacts::<Hire>(hire, routed);
    if let Ok(first) = hire.step(routed) {
        let raised = first.0;
        let thens = Hire::reaction(first.1->Some_0);
        assert(books_alone_changed(hire, raised));
        lemma_writing_posts_each_posting(hire, raised, id);
        lemma_link::<Hire>(begun(first), thens, 0);
        let written = linked_at(begun(first), thens, 0);
        if command.fee != Money::ZERO {
            // The fee, charged once the voucher is written, and posted at once.
            let charge = Routed::<External, Internal>::Internal(
                Internal::Charge(Charge { amount: command.fee }),
            );
            let post = Routed::<External, Internal>::Internal(
                Internal::Post(Post { amount: command.fee }),
            );
            let before = written.context;
            lemma_handled_alone::<Charge, DomainEvent>(
                before.daybook,
                Charge { amount: command.fee },
            );
            lemma_one_command_follows::<Hire>(
                before,
                charge,
                Internal::Post(Post { amount: command.fee }),
            );
            let charged = before.step(charge)->Ok_0.0;
            lemma_handled_alone::<Post, DomainEvent>(charged.daybook, Post { amount: command.fee });
            lemma_quiet_command::<Hire>(charged, post);
            lemma_link::<Hire>(written, thens, 1);
        }
    }
}

/// The ending of `a_voucher_of_five_postings_and_a_fee_is_walked_by_hand`, whose chain of nine
/// events is longer than the walk of `scenario!` takes: the voucher's event issues the writing and
/// the fee, and each part is walked depth first on its own (`lemma_walk_through`), the writing
/// with each posting in eleven links, the fee charged and posted in three, then joined
/// (`lemma_link`).
proof fn lemma_a_voucher_of_five_postings_and_a_fee()
    ensures
        carried(
            a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::given(),
            Routed::External(a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::command()),
        ) == Ok::<Carried<Hire>, Rejection>(
            a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::ended(),
        ),
{
    hide(<Hire as BoundedContext>::step);
    broadcast use group_context, group_walk;

    let given = a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::given();
    let routed = Routed::<External, Internal>::External(
        a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::command(),
    );
    let ended = a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::ended();
    lemma_carried_reacts::<Hire>(given, routed);
    let first = given.step(routed)->Ok_0;
    let thens = Hire::reaction(first.1->Some_0);
    // The writing, with each posting.
    let write = Routed::<External, Internal>::Internal(Internal::Write(VoucherId(3), Write));
    lemma_walk_through::<Hire>(first.0, write, 12);
    reveal_with_fuel(walked_for, 13);
    assert(carried(first.0, write) is Ok);
    lemma_link::<Hire>(begun(first), thens, 0);
    let written = linked_at(begun(first), thens, 0);
    // The fee, charged and posted.
    let charge = Routed::<External, Internal>::Internal(
        Internal::Charge(Charge { amount: Money(1) }),
    );
    lemma_walk_through::<Hire>(written.context, charge, 4);
    reveal_with_fuel(walked_for, 5);
    assert(carried(written.context, charge) is Ok);
    lemma_link::<Hire>(written, thens, 1);
    let done = carried(given, routed)->Ok_0;
    assert(done.happened =~= ended.happened);
    assert(done.outbox =~= ended.outbox);
    assert(done.later =~= ended.later);
    // The context, table by table: the voucher written, and the day book.
    assert(done.context.vouchers =~= ended.context.vouchers);
    assert(done.context.same_fields(ended.context));
    assert(done.context == ended.context);
}

/// A fee charged to the day book, from a context where the books alone changed: the charge posts
/// it at once, neither is rejected, and the books alone change.
proof fn lemma_charging_posts(hire: Hire, context: Hire, fee: Money)
    requires
        books_alone_changed(hire, context),
    ensures
        carried(context, Routed::Internal(Internal::Charge(Charge { amount: fee }))) matches Ok(
            done,
        ) && books_alone_changed(hire, done.context),
{
    let charge = Routed::<External, Internal>::Internal(Internal::Charge(Charge { amount: fee }));
    let post = Routed::<External, Internal>::Internal(Internal::Post(Post { amount: fee }));
    lemma_handled_alone::<Charge, DomainEvent>(context.daybook, Charge { amount: fee });
    lemma_one_command_follows::<Hire>(context, charge, Internal::Post(Post { amount: fee }));
    let charged = context.step(charge)->Ok_0.0;
    lemma_handled_alone::<Post, DomainEvent>(charged.daybook, Post { amount: fee });
    lemma_quiet_command::<Hire>(charged, post);
}

/// The fees of the day billed: the day book stays as it is, then each fee is charged at once, in
/// order, and each charge posts its fee at once: a fan whose commands lead on. The chain is the
/// step of the bill, then the fold of the charges' whole chains over the fees
/// (`lemma_linked_each`); none is rejected and the books alone change (`lemma_linked_each_keeps`,
/// `lemma_charging_posts`), so every invariant holds after it as before.
proof fn lemma_billing_keeps_the_invariants(hire: Hire, command: Bill)
    requires
        hire.sound(),
    ensures
        carried(hire, Routed::External(External::Bill(command))) matches Ok(done)
            ==> done.context.sound(),
        hire.step(Routed::External(External::Bill(command))) is Ok ==> carried(
            hire,
            Routed::External(External::Bill(command)),
        ) is Ok,
{
    // The arms of `step` of the commands of this chain alone are read (`lemma_collecting_..`).
    hide(<Hire as BoundedContext>::step);
    broadcast use group_context;

    let routed = Routed::<External, Internal>::External(External::Bill(command));
    lemma_handled_alone::<Bill, DomainEvent>(hire.daybook, command);
    lemma_carried_is_steady::<Hire>(hire, routed);
    lemma_carried_reacts::<Hire>(hire, routed);
    let first = hire.step(routed)->Ok_0;
    let elements = command.fees.spec_elements();
    let charge = |fee: Money| Then::Now(Internal::Charge(Charge { amount: fee }));
    assert(Hire::reaction(first.1->Some_0) =~= elements.map_values(charge));
    lemma_linked_each::<Hire, Money>(begun(first), elements, charge);
    let holds = |chain: Carried<Hire>, at: int| books_alone_changed(hire, chain.context);
    assert forall|chain: Carried<Hire>, at: int|
        0 <= at < elements.len() && #[trigger] holds(chain, at) implies (link(
        chain,
        charge(elements[at]),
    ) matches Ok(next) && holds(next, at + 1)) by {
        lemma_charging_posts(hire, chain.context, elements[at]);
    }
    lemma_linked_each_keeps::<Hire, Money>(begun(first), elements, charge, holds);
}

/// A collection: the booking is collected, its payment taken at once at its price, its member's
/// reward attempted, and the till's settlement put off. The invariant is broken after the first
/// step and holds again once the payment is taken. The chain is walked one link at a time: the
/// collection's one event issues the payment, the reward, the settlement and the hand-over, in
/// that order, and the payment and the reward lead to nothing at once. The payment is never
/// rejected, since no payment stands under a booking not yet collected; the reward may be, and is
/// then skipped.
proof fn lemma_collecting_keeps_the_invariants(hire: Hire, id: BookingId, command: Collect)
    requires
        hire.sound(),
    ensures
        carried(hire, Routed::External(External::Collect(id, command))) matches Ok(done)
            ==> done.context.sound(),
        hire.step(Routed::External(External::Collect(id, command))) is Ok ==> carried(
            hire,
            Routed::External(External::Collect(id, command)),
        ) is Ok,
{
    // The context has grown past what a proof that reads every arm of `step` takes: the arms of
    // the commands of this chain alone are read.
    hide(<Hire as BoundedContext>::step);
    broadcast use group_context;

    let routed = Routed::<External, Internal>::External(External::Collect(id, command));
    lemma_handled_in::<BookingId, Collect, DomainEvent>(hire.bookings, id, command);
    lemma_carried_reacts::<Hire>(hire, routed);
    if let Ok(first) = hire.step(routed) {
        if hire.bookings[id] is Accepted {
            let booking = hire.bookings[id]->Accepted_0;
            let (member, price) = (booking.member, booking.price);
            let collected = first.0;
            let thens = Hire::reaction(first.1->Some_0);
            // The payment, taken at once; nothing follows it.
            let take = Routed::<External, Internal>::Internal(
                Internal::Take(id, Take { amount: price }),
            );
            lemma_created_in::<BookingId, Take, DomainEvent>(
                collected.payments,
                id,
                Take { amount: price },
            );
            lemma_quiet_command::<Hire>(collected, take);
            // No payment stands under a booking that is not collected: the payment is taken.
            assert(!hire.payments.contains_key(id));
            lemma_link::<Hire>(begun(first), thens, 0);
            if let Ok(taken) = collected.step(take) {
                // The reward, attempted; nothing follows it either, and its rejection leaves no
                // trace.
                let paid = taken.0;
                let reward = Routed::<External, Internal>::Internal(
                    Internal::Reward(member, Reward),
                );
                lemma_handled_in::<MemberId, Reward, DomainEvent>(paid.members, member, Reward);
                lemma_quiet_command::<Hire>(paid, reward);
                let after_take = linked_at(begun(first), thens, 0);
                lemma_link::<Hire>(after_take, thens, 1);
                let after_reward = linked_at(after_take, thens, 1);
                // The settlement put off, and the hand-over sent: the context stays.
                lemma_link::<Hire>(after_reward, thens, 2);
                lemma_link::<Hire>(linked_at(after_reward, thens, 2), thens, 3);
                let last = match paid.step(reward) {
                    Ok(rewarded) => rewarded.0,
                    Err(_) => paid,
                };
                assert(carried(hire, routed) matches Ok(done) && done.context == last);
                // The member who collected was one, and stays one; the booking is paid; a member
                // rewarded stays so, and the course keeps its members.
                assert(hire.bookings.contains_key(id));
                lemma_members_stay(hire.members, last.members);
                assert forall|m: MemberId|
                    is_rewarded(hire.members, m) implies #[trigger] is_rewarded(
                    last.members,
                    m,
                ) by {}
                lemma_course_stays(hire.members, last.members, hire.course);
                assert forall|b: BookingId| #[trigger]
                    last.bookings.contains_key(b) implies belongs_and_is_paid(
                    last.members,
                    last.payments,
                    b,
                    last.bookings[b],
                ) by {
                    assert(hire.bookings.contains_key(b));
                }
            }
        } else {
            // Nothing happens to a booking already collected.
            lemma_quiet_command::<Hire>(hire, routed);
        }
    }
}

} // verus!

scenario! {
    /// A member joins with a card, in a hire shop where nothing happened yet; the fact walks every
    /// member, of whom there is none.
    a_member_joins_with_a_card_nobody_holds {
        given:   initial,
        when:    Staff sends Join(MemberId(1)) { card: Card(10), card_use: CardUse::Free },
        then:    Hire { members: { MemberId(1) => Member::Joined { card: Card(10) } } },
        events:  [Member(MemberId(1)): Join::Joined { card: Card(10) }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// A second member joins with a card no other member holds; the fact walks every member and
    /// finds another card.
    a_second_member_joins_with_another_card {
        given:   after a_member_joins_with_a_card_nobody_holds,
        when:    Staff sends Join(MemberId(2)) { card: Card(20), card_use: CardUse::Free },
        then:    Hire { members: { MemberId(2) => Member::Joined { card: Card(20) } } },
        events:  [Member(MemberId(2)): Join::Joined { card: Card(20) }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// A card another member holds: the fact says so, and the decision rejects the command.
    a_card_another_member_holds_is_rejected {
        given:    after a_member_joins_with_a_card_nobody_holds,
        when:     Staff sends Join(MemberId(2)) { card: Card(10), card_use: CardUse::Taken },
        rejected: Join::CardTaken,
    }
}

scenario! {
    /// A member who joined already joins again: the frame refuses the command before any
    /// decision, since a member stands under the key it creates.
    a_member_who_joined_cannot_join_again {
        given:    after a_member_joins_with_a_card_nobody_holds,
        when:     Staff sends Join(MemberId(1)) { card: Card(30), card_use: CardUse::Free },
        rejected: AlreadyExists,
    }
}

scenario! {
    /// A review of a booking nobody asked for: the frame refuses the command before any
    /// decision, since no booking stands under its key.
    a_review_of_no_booking_is_rejected {
        given:    after a_member_joins_with_a_card_nobody_holds,
        when:     Staff sends Review(BookingId(9)) { verdict: Verdict::Quote, price: Money(5) },
        rejected: NotFound,
    }
}

scenario! {
    /// A member asks for a tool; the fact reads them by their key. The event carries the due
    /// day, which the reaction reads, and the actor waits for a review.
    a_member_asks_and_a_review_is_awaited {
        given:   after a_member_joins_with_a_card_nobody_holds,
        when:    Customer(MemberId(1)) sends Ask(BookingId(1)) { member: MemberId(1), today: Day(1), membership: Membership::Member },
        then:    Hire { bookings: { BookingId(1) => Booking::Requested { member: MemberId(1), due: Day(8) } } },
        events:  [Booking(BookingId(1)): Ask::Requested { member: MemberId(1), due: Day(8) }],
        outside: [WakeOn(BookingId(1), Day(8))],
        reply:   Waiting(Review(BookingId(1))),
    }
}

scenario! {
    /// A reviewer quotes a price; the arrow takes it from the event. The booking now waits for
    /// the member to accept, and nothing is sent: the clock asked when it was requested still
    /// wakes it on the same due day.
    a_reviewer_quotes_a_price {
        given:   after a_member_asks_and_a_review_is_awaited,
        when:    Staff sends Review(BookingId(1)) { verdict: Verdict::Quote, price: Money(5) },
        then:    Hire { bookings: { BookingId(1) => Booking::Quoted { member: MemberId(1), price: Money(5), due: Day(8) } } },
        events:  [Booking(BookingId(1)): Review::Quoted { price: Money(5) }],
        outside: [],
        reply:   Waiting(Accept(BookingId(1))),
    }
}

scenario! {
    /// The member who asked accepts the price before its due day.
    the_member_accepts_the_price {
        given:   after a_reviewer_quotes_a_price,
        when:    Customer(MemberId(1)) sends Accept(BookingId(1)) { member: MemberId(1), today: Day(2) },
        then:    Hire { bookings: { BookingId(1) => Booking::Accepted { member: MemberId(1), price: Money(5), due: Day(8) } } },
        events:  [Booking(BookingId(1)): Accept::Accepted],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// Someone else, and too late: the first error decides, and the decision rejects the command
    /// as not theirs.
    someone_else_accepting_late_is_rejected {
        given:    after a_reviewer_quotes_a_price,
        when:     Customer(MemberId(2)) sends Accept(BookingId(1)) { member: MemberId(2), today: Day(9) },
        rejected: Accept::NotTheirs,
    }
}

scenario! {
    /// A collection: the payment is taken at once at the price the event carries, the member's
    /// reward is attempted and given, and the till's settlement is put off because the till is hot.
    a_collection_is_paid_rewarded_and_settled_later {
        given:   after the_member_accepts_the_price,
        when:    Staff sends Collect(BookingId(1)),
        then:    Hire {
            members: { MemberId(1) => Member::Rewarded { card: Card(10) } },
            bookings: { BookingId(1) => Booking::Collected { member: MemberId(1), price: Money(5) } },
            payments: { BookingId(1) => Payment { amount: Money(5) } },
        },
        events:  [
            Booking(BookingId(1)): Collect::Collected { member: MemberId(1), price: Money(5) },
            Payment(BookingId(1)): Take::Taken { amount: Money(5) },
            Member(MemberId(1)): Reward::Rewarded,
        ],
        outside: [HandOver(BookingId(1))],
        later:   [Settle(TillId(1)) { amount: Money(5) } because HotAggregate],
        reply:   Done,
    }
}

scenario! {
    /// A member rewarded before: the attempted reward is rejected, leaves no trace, and the
    /// collection goes on. The context is supposed: the history to a second accepted booking would
    /// ask, review and accept it again and show nothing more.
    a_second_collection_attempts_the_reward_and_goes_on {
        given:   supposing Hire {
            members: { MemberId(1) => Member::Rewarded { card: Card(10) } },
            bookings: { BookingId(2) => Booking::Accepted { member: MemberId(1), price: Money(5), due: Day(8) } },
            rest: empty,
        },
        when:    Staff sends Collect(BookingId(2)),
        then:    Hire {
            bookings: { BookingId(2) => Booking::Collected { member: MemberId(1), price: Money(5) } },
            payments: { BookingId(2) => Payment { amount: Money(5) } },
        },
        events:  [
            Booking(BookingId(2)): Collect::Collected { member: MemberId(1), price: Money(5) },
            Payment(BookingId(2)): Take::Taken { amount: Money(5) },
        ],
        outside: [HandOver(BookingId(2))],
        later:   [Settle(TillId(1)) { amount: Money(5) } because HotAggregate],
        reply:   Done,
    }
}

scenario! {
    /// A booking already paid for: the payment taken at once is rejected, among the things the
    /// collection issues, and the whole collection with it. No command reaches this context, which
    /// breaks the invariant that a payment is only of a booking collected: it is supposed, to show
    /// the rejection.
    a_collection_already_paid_for_is_rejected_whole {
        given:    supposing Hire {
            members: { MemberId(1) => Member::Joined { card: Card(10) } },
            bookings: { BookingId(2) => Booking::Accepted { member: MemberId(1), price: Money(5), due: Day(8) } },
            payments: { BookingId(2) => Payment { amount: Money(5) } },
            rest: empty,
        },
        when:     Staff sends Collect(BookingId(2)),
        rejected: ChainRejected,
    }
}

scenario! {
    /// A quote past its due day expires, and the member is told.
    a_quote_past_its_day_expires {
        given:   after a_reviewer_quotes_a_price,
        when:    System sends Expire(BookingId(1)) { today: Day(9) },
        then:    Hire { bookings: { BookingId(1) => Booking::Expired { member: MemberId(1) } } },
        events:  [Booking(BookingId(1)): Expire::Expired],
        outside: [TellExpired(BookingId(1))],
        reply:   Done,
    }
}

scenario! {
    /// Staff open the till at the counter, which the collection put its settlement off to.
    the_counter_till_is_opened {
        given:   after a_collection_is_paid_rewarded_and_settled_later,
        when:    Staff sends Open(TillId(1)),
        then:    Hire { tills: { TillId(1) => Till { takings: Money::ZERO } } },
        events:  [Till(TillId(1)): Open::Opened],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// The settlement put off by the collection, carried out in a command of its own.
    a_collection_is_settled_into_the_till {
        given:   after the_counter_till_is_opened,
        when:    System sends Settle(TillId(1)) { amount: Money(5) },
        then:    Hire { tills: { TillId(1) => Till { takings: Money(5) } } },
        events:  [Till(TillId(1)): Settle::Settled { amount: Money(5) }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// Staff put up a rack with two tools, in a hire shop where nothing happened yet.
    a_rack_is_stocked {
        let tools = Tools([Tool { id: ToolId(1), rate: Money(5) }, Tool { id: ToolId(2), rate: Money(7) }]);
        given:   initial,
        when:    Staff sends Stock(RackId(1)) { tools },
        then:    Hire { racks: { RackId(1) => Rack { tools } } },
        events:  [Rack(RackId(1)): Stock::Stocked { tools }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// The first tool is taken off the rack; the second stays, and is the first on it now.
    a_tool_is_taken_off_its_rack {
        given:   after a_rack_is_stocked,
        when:    Staff sends Withdraw(RackId(1)) { tool: ToolId(1) },
        then:    Hire { racks: { RackId(1) => Rack { tools: Tools([Tool { id: ToolId(2), rate: Money(7) }]) } } },
        events:  [Rack(RackId(1)): Withdraw::Withdrawn { tool: ToolId(1) }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// The first tool gets a new rate, in its place; the second is as it was.
    a_tool_on_a_rack_is_repriced {
        given:   after a_rack_is_stocked,
        when:    Staff sends Reprice(RackId(1)) { tool: ToolId(1), rate: Money(6) },
        then:    Hire { racks: { RackId(1) => Rack { tools: Tools([Tool { id: ToolId(1), rate: Money(6) }, Tool { id: ToolId(2), rate: Money(7) }]) } } },
        events:  [Rack(RackId(1)): Reprice::Repriced { tool: ToolId(1), rate: Money(6) }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// Staff put the second member on the safety course; the fact reads them by their key.
    a_member_is_put_on_the_course {
        given:   after a_second_member_joins_with_another_card,
        when:    Staff sends Enrol { attendee: MemberId(2), standing: Membership::Member },
        then:    Hire { course: Course::Open { attendees: Attendees([MemberId(2)]) } },
        events:  [Course: Enrol::Enrolled { attendees: Attendees([MemberId(2)]) }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// The first member is put on the course after the second.
    a_second_member_is_put_on_the_course {
        let attendees = Attendees([MemberId(2), MemberId(1)]);
        given:   after a_member_is_put_on_the_course,
        when:    Staff sends Enrol { attendee: MemberId(1), standing: Membership::Member },
        then:    Hire { course: Course::Open { attendees } },
        events:  [Course: Enrol::Enrolled { attendees }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// The course is held: each member on it is certified at once, in the order they enrolled,
    /// each under their own key, in the same unit of work.
    the_course_is_held_and_each_member_on_it_certified {
        let attendees = Attendees([MemberId(2), MemberId(1)]);
        given:   after a_second_member_is_put_on_the_course,
        when:    Staff sends Hold,
        then:    Hire {
            members: {
                MemberId(1) => Member::Rewarded { card: Card(10) },
                MemberId(2) => Member::Rewarded { card: Card(20) },
            },
            course: Course::Held { attendees },
        },
        events:  [
            Course: Hold::Given { attendees },
            Member(MemberId(2)): Certify::Certified,
            Member(MemberId(1)): Certify::Certified,
        ],
        outside: [PrintCertificates(attendees)],
        reply:   Done,
    }
}

scenario! {
    /// A course with a member on it twice, rewarded before: their certification decides nothing,
    /// each time, and the other member's is carried out. The context is supposed: no command puts
    /// a member on the course twice in a history this short.
    a_member_on_the_course_twice_and_rewarded_before_is_left_as_they_are {
        let attendees = Attendees([MemberId(1), MemberId(2), MemberId(1)]);
        given:   supposing Hire {
            members: {
                MemberId(1) => Member::Rewarded { card: Card(10) },
                MemberId(2) => Member::Joined { card: Card(20) },
            },
            course: Course::Open { attendees },
            rest: empty,
        },
        when:    Staff sends Hold,
        then:    Hire {
            members: { MemberId(2) => Member::Rewarded { card: Card(20) } },
            course: Course::Held { attendees },
        },
        events:  [
            Course: Hold::Given { attendees },
            Member(MemberId(2)): Certify::Certified,
        ],
        outside: [PrintCertificates(attendees)],
        reply:   Done,
    }
}

scenario! {
    /// A group trained elsewhere is accredited: each member of it is certified at once, in the
    /// order the command gives them, each under their own key; the fact reads each by their key.
    a_group_trained_elsewhere_is_accredited {
        let group = Attendees([MemberId(2), MemberId(1)]);
        given:   after a_second_member_joins_with_another_card,
        when:    Staff sends Accredit { members: group, standing: Membership::Member },
        then:    Hire {
            members: {
                MemberId(1) => Member::Rewarded { card: Card(10) },
                MemberId(2) => Member::Rewarded { card: Card(20) },
            },
        },
        events:  [
            Course: Accredit::Accredited { members: group },
            Member(MemberId(2)): Certify::Certified,
            Member(MemberId(1)): Certify::Certified,
        ],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// A voucher is raised with two postings and no fee: it is written at once, and each of its
    /// postings posted to the day book at once, in order, in the same unit of work. The chain is a
    /// line that ends in a command for each element of a list, walked depth first.
    a_voucher_is_raised_written_and_each_posting_posted {
        let postings = Postings([
            Posting { tool: ToolId(1), amount: Money(5) },
            Posting { tool: ToolId(2), amount: Money(7) },
        ]);
        given:   initial,
        when:    Staff sends Raise(VoucherId(1)) { postings, fee: Money::ZERO },
        then:    Hire {
            vouchers: { VoucherId(1) => Voucher::Written { postings } },
            daybook: Daybook { total: Money(12), ..before },
        },
        events:  [
            Voucher(VoucherId(1)): Raise::Raised { postings },
            Voucher(VoucherId(1)): Write::Written { postings },
            Daybook: Post::Posted { amount: Money(5) },
            Daybook: Post::Posted { amount: Money(7) },
        ],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// A voucher is raised with a fee: its event issues two commands at once, and each leads on.
    /// The voucher is written and each of its postings posted, then the fee is charged and
    /// posted, all in the same unit of work, in the order the policies write them, depth first.
    a_voucher_with_a_fee_is_written_posted_and_its_fee_charged {
        let postings = Postings([Posting { tool: ToolId(1), amount: Money(5) }]);
        given:   after a_voucher_is_raised_written_and_each_posting_posted,
        when:    Staff sends Raise(VoucherId(2)) { postings, fee: Money(1) },
        then:    Hire {
            vouchers: { VoucherId(2) => Voucher::Written { postings } },
            daybook: Daybook { total: Money(18), fees: Money(1) },
        },
        events:  [
            Voucher(VoucherId(2)): Raise::RaisedWithFee { postings, fee: Money(1) },
            Voucher(VoucherId(2)): Write::Written { postings },
            Daybook: Post::Posted { amount: Money(5) },
            Daybook: Charge::Charged { amount: Money(1) },
            Daybook: Post::Posted { amount: Money(1) },
        ],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// The fees of the day are billed: each is charged to the day book at once, and each charge
    /// posts its fee at once, in the same unit of work. The commands of the fan lead on, so the
    /// chain is walked depth first.
    the_fees_of_the_day_are_billed_each_charged_and_posted {
        let fees = Fees([Money(2), Money(3)]);
        given:   initial,
        when:    Staff sends Bill { fees },
        then:    Hire { daybook: Daybook { total: Money(5), fees: Money(5) } },
        events:  [
            Daybook: Bill::Billed { fees },
            Daybook: Charge::Charged { amount: Money(2) },
            Daybook: Post::Posted { amount: Money(2) },
            Daybook: Charge::Charged { amount: Money(3) },
            Daybook: Post::Posted { amount: Money(3) },
        ],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// A voucher of five postings and a fee: the chain of nine events is longer than the walk of
    /// `scenario!` takes, so a lemma written by hand proves its ending, which the block states
    /// part by part, at each part's line.
    a_voucher_of_five_postings_and_a_fee_is_walked_by_hand {
        let postings = Postings([
            Posting { tool: ToolId(1), amount: Money(1) },
            Posting { tool: ToolId(2), amount: Money(2) },
            Posting { tool: ToolId(3), amount: Money(3) },
            Posting { tool: ToolId(4), amount: Money(4) },
            Posting { tool: ToolId(5), amount: Money(5) },
        ]);
        given:   initial,
        when:    Staff sends Raise(VoucherId(3)) { postings, fee: Money(1) },
        then:    Hire {
            vouchers: { VoucherId(3) => Voucher::Written { postings } },
            daybook: Daybook { total: Money(16), fees: Money(1) },
        },
        events:  [
            Voucher(VoucherId(3)): Raise::RaisedWithFee { postings, fee: Money(1) },
            Voucher(VoucherId(3)): Write::Written { postings },
            Daybook: Post::Posted { amount: Money(1) },
            Daybook: Post::Posted { amount: Money(2) },
            Daybook: Post::Posted { amount: Money(3) },
            Daybook: Post::Posted { amount: Money(4) },
            Daybook: Post::Posted { amount: Money(5) },
            Daybook: Charge::Charged { amount: Money(1) },
            Daybook: Post::Posted { amount: Money(1) },
        ],
        outside: [],
        reply:   Done,
        proved by lemma_a_voucher_of_five_postings_and_a_fee,
    }
}

scenario! {
    /// Staff rent a bay of the yard, two metres wide and three deep.
    a_bay_of_the_yard_is_rented {
        given:   initial,
        when:    Staff sends Rent(BayId(1)) { width: Metres(2), depth: Metres(3) },
        then:    Hire { bays: { BayId(1) => Bay::Rented { width: Metres(2), depth: Metres(3) } } },
        events:  [Bay(BayId(1)): Rent::Rented { width: Metres(2), depth: Metres(3) }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// Staff make the bay a metre wide.
    a_rented_bay_is_made_narrower {
        given:   after a_bay_of_the_yard_is_rented,
        when:    Staff sends Narrow(BayId(1)) { width: Metres(1) },
        then:    Hire { bays: { BayId(1) => Bay::Rented { width: Metres(1), ..before } } },
        events:  [Bay(BayId(1)): Narrow::Narrowed { width: Metres(1) }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// Staff vacate the bay.
    a_rented_bay_is_vacated {
        given:   after a_bay_of_the_yard_is_rented,
        when:    Staff sends Vacate(BayId(1)),
        then:    Hire { bays: { BayId(1) => Bay::Vacated } },
        events:  [Bay(BayId(1)): Vacate::Vacated],
        outside: [],
        reply:   Done,
    }
}

verus! {

/// A product of two numbers is at most the product of two numbers at least as large: the
/// argument of a product Verus does not find alone.
proof fn lemma_product_within(a: int, b: int, c: int, d: int)
    requires
        0 <= a <= c,
        0 <= b <= d,
    ensures
        a * b <= c * d,
{
    assert(a * b <= c * d) by (nonlinear_arith)
        requires
            0 <= a <= c,
            0 <= b <= d,
    ;
}

/// A bay rented no longer on a side than the yard covers at most a square of the yard's side:
/// the argument of the arrow of `Rent`, and of the steps left of a bay not rented.
proof fn lemma_a_rented_bay_fits_the_yard(before: Bay, after: Bay)
    ensures
        after matches Bay::Rented(bay) ==> (bay.width <= Metres::LONGEST && bay.depth
            <= Metres::LONGEST ==> bay.width.spec_area(bay.depth) <= Metres::LONGEST.spec_area(
            Metres::LONGEST,
        )),
{
    if let Bay::Rented(bay) = after {
        if bay.width <= Metres::LONGEST && bay.depth <= Metres::LONGEST {
            lemma_product_within(
                bay.width.0 as int,
                bay.depth.0 as int,
                Metres::LONGEST.0 as int,
                Metres::LONGEST.0 as int,
            );
        }
    }
}

/// A bay made no wider, as deep as before, covers no more; made narrower, at least a metre deep,
/// it covers less: the argument of the arrow of `Narrow`, of the way it goes along, and of the
/// steps left of a rented bay.
proof fn lemma_a_narrower_bay_covers_less(before: Bay, after: Bay)
    ensures
        before matches Bay::Rented(was) ==> (after matches Bay::Rented(now) ==> (now.depth
            == was.depth && now.width <= was.width ==> now.width.spec_area(now.depth)
            <= was.width.spec_area(was.depth)) && (now.depth == was.depth && now.width < was.width
            && was.depth.spec_at_least_one() ==> now.width.spec_area(now.depth)
            < was.width.spec_area(was.depth))),
{
    if let (Bay::Rented(was), Bay::Rented(now)) = (before, after) {
        let (narrower, wide, deep) = (now.width.0 as int, was.width.0 as int, was.depth.0 as int);
        if narrower <= wide {
            lemma_product_within(narrower, deep, wide, deep);
        }
        if narrower < wide && deep >= 1 {
            assert(narrower * deep < wide * deep) by (nonlinear_arith)
                requires
                    narrower < wide,
                    deep >= 1,
            ;
        }
    }
}

/// A rate times a length, where the rate is at most the limit over the length, is at most the
/// limit: the argument of the code of `times`, which counts in a `u32`.
proof fn lemma_a_rate_times_a_length_stays_within(rate: int, length: int)
    ensures
        0 <= rate && 1 <= length && rate <= Money::LIMIT.0 as int / length ==> rate * length
            <= Money::LIMIT.0 as int,
{
    let most = Money::LIMIT.0 as int;
    if 0 <= rate && 1 <= length && rate <= most / length {
        assert(rate * length <= most) by (nonlinear_arith)
            requires
                0 <= rate,
                1 <= length,
                rate <= most / length,
                0 <= most,
        ;
    }
}

} // verus!

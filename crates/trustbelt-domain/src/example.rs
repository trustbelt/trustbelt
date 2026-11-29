//! The smallest whole of two bounded contexts tied one way, written by hand, and carried out in
//! memory: what the frame proves of itself that a pair of contexts, their tie, and the working set
//! of the pair fit together. The frame holds no blocks, so it is written here without them; an
//! author writes each context with `bounded_context!`, never so.
//!
//! `Members` holds one member, whom staff enrol (`Join`) and whom another context rewards at once
//! (`Reward`, the one entry the members open). `Bookings` holds one booking, which a customer asks
//! for (`Ask`) and staff collect (`Collect`). What ties the bookings to the members, `Rewards`,
//! says three things: asking says whether the member joined, a fact read in the members; collecting
//! rewards the member at once, in the same unit of work; and the invariant across, `promised`:
//! whoever asked has joined, and once the booking is collected the member is rewarded. `Shop` is
//! the two as one bounded context, sound as every pair is (`every_history_is_sound`), and
//! `ShopWorking` carries its commands out in memory, the reward in the members with the
//! collection in the bookings.

use crate::aggregate::NoInvariant;
use crate::both::{Both, Finds, Joint, Last, Link, Open, Tie};
#[cfg(verus_only)]
use crate::both::{
    Either, ExternalOfBoth, InternalOfBoth, ThenOf, faithful, kept_by_moves, lemma_issued_one,
    lemma_left_crosses_all, lemma_left_runs_calm, routed_left,
};
use crate::context::{BoundedContext, Chained, Routed, Sound};
#[cfg(verus_only)]
use crate::context::{RoutedOf, carried, lemma_reached_is_sound, linked, reached};
use crate::pair::{Asks, BothWorking, Knit, Reaches, ThenOfWorking};
use crate::policy::Then;
use crate::work::{Completes, Held, Joinable, Over, Whole, Working};
use vstd::prelude::*;

verus! {

/// Who acts in the shop: a customer, or a member of staff.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum Someone {
    Customer,
    Staff,
}

/// What a context of the shop asks of the outside, and what its actors wait for: nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub struct Nothing;

/// The member, as the members hold them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum Member {
    /// Not enrolled.
    Absent,
    /// Enrolled by staff.
    Joined,
    /// Rewarded, once.
    Rewarded,
}

/// The members: one member.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub struct Members {
    pub member: Member,
}

/// What may start a chain in the members: staff enrol the member.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum MembersExternal {
    Join,
}

/// What only a reaction issues into the members: the member is rewarded.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum MembersInternal {
    Reward,
}

/// The kinds of the external commands of the members.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum MembersKind {
    Join,
}

/// What happens in the members.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum MembersEvent {
    Joined,
    Rewarded,
}

/// Why the members reject a command.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum MembersRejection {
    /// The member is enrolled already.
    AlreadyJoined,
    /// Only a member who joined is rewarded.
    NotJoined,
}

/// Whether the member has joined, rewarded or not.
pub open spec fn has_joined(members: Members) -> bool {
    !(members.member is Absent)
}

impl BoundedContext for Members {
    type External = MembersExternal;

    type Internal = MembersInternal;

    type ExternalKind = MembersKind;

    type DomainEvent = MembersEvent;

    type Request = Nothing;

    type Rejection = MembersRejection;

    type Actor = Someone;

    type Waiting = Nothing;

    open spec fn initial() -> Self {
        Members { member: Member::Absent }
    }

    open spec fn steady(&self) -> bool {
        true
    }

    open spec fn sound(&self) -> bool {
        true
    }

    open spec fn truthful(&self, routed: &MembersExternal) -> bool {
        true
    }

    open spec fn external_kind(routed: &MembersExternal) -> MembersKind {
        match *routed {
            MembersExternal::Join => MembersKind::Join,
        }
    }

    open spec fn step(self, routed: Routed<MembersExternal, MembersInternal>) -> Result<
        (Self, Option<MembersEvent>),
        MembersRejection,
    > {
        match routed {
            Routed::External(MembersExternal::Join) => match self.member {
                Member::Absent => Ok(
                    (Members { member: Member::Joined }, Some(MembersEvent::Joined)),
                ),
                Member::Joined | Member::Rewarded => Err(MembersRejection::AlreadyJoined),
            },
            Routed::Internal(MembersInternal::Reward) => match self.member {
                Member::Joined => Ok(
                    (Members { member: Member::Rewarded }, Some(MembersEvent::Rewarded)),
                ),
                Member::Rewarded => Ok((self, None)),
                Member::Absent => Err(MembersRejection::NotJoined),
            },
        }
    }

    open spec fn applied(self, happened: MembersEvent) -> Self {
        match happened {
            MembersEvent::Joined => Members { member: Member::Joined },
            MembersEvent::Rewarded => Members { member: Member::Rewarded },
        }
    }

    open spec fn reaction(happened: MembersEvent) -> Seq<
        Then<MembersInternal, MembersExternal, Nothing>,
    > {
        Seq::empty()
    }

    open spec fn weight(routed: Routed<MembersExternal, MembersInternal>) -> nat {
        0
    }

    open spec fn permitted(actor: &Someone, routed: &MembersExternal) -> bool {
        match *routed {
            MembersExternal::Join => *actor == Someone::Staff,
        }
    }

    open spec fn answers(request: Nothing, routed: MembersExternal) -> bool {
        false
    }

    open spec fn awaited(&self, routed: &MembersExternal) -> Option<Nothing> {
        None
    }

    open spec fn asked_for(&self, happened: MembersEvent) -> Seq<Nothing> {
        Seq::empty()
    }
}

impl Chained for Members {
    proof fn step_keeps_steady(self, routed: Routed<MembersExternal, MembersInternal>) {
    }

    proof fn step_is_what_happened(self, routed: Routed<MembersExternal, MembersInternal>) {
    }

    proof fn put_off_commands_carry_no_facts(self, happened: MembersEvent, index: int) {
    }

    proof fn issued_commands_weigh_less(
        self,
        routed: Routed<MembersExternal, MembersInternal>,
        index: int,
    ) {
    }

    proof fn waiting_is_asked_for(self, routed: Routed<MembersExternal, MembersInternal>, at: int) {
    }
}

impl Sound for Members {
    type Invariant = NoInvariant;

    open spec fn keeps(&self, invariant: NoInvariant) -> bool {
        true
    }

    open spec fn unsound_example(invariant: NoInvariant) -> Option<Self> {
        None
    }

    proof fn sound_is_every_invariant_kept(self) {
    }

    proof fn unsound_example_is_unsound(invariant: NoInvariant) {
    }

    proof fn initial_is_sound() {
    }

    proof fn command_keeps_sound(self, routed: MembersExternal) {
    }

    open spec fn carried_example(kind: MembersKind) -> (
        Seq<MembersExternal>,
        Someone,
        MembersExternal,
    ) {
        match kind {
            MembersKind::Join => (Seq::empty(), Someone::Staff, MembersExternal::Join),
        }
    }

    proof fn example_is_carried(kind: MembersKind) {
    }
}

/// The members open their one internal command, `Reward`, to the contexts tied to them, taken
/// where the member has joined; what stands for the examples of those contexts is a member who
/// joined, after `Join`.
impl Open for Members {
    open spec fn entry(command: MembersInternal) -> bool {
        true
    }

    open spec fn admits(&self, command: MembersInternal) -> bool {
        has_joined(*self)
    }

    open spec fn deepest() -> nat {
        1
    }

    open spec fn stands(&self) -> bool {
        has_joined(*self)
    }

    open spec fn stage() -> Seq<MembersExternal> {
        seq![MembersExternal::Join]
    }

    proof fn entries_weigh_less(command: MembersInternal) {
    }

    proof fn staged() {
        reveal_with_fuel(reached, 2);
        assert(Self::stage().drop_last() =~= Seq::<MembersExternal>::empty());
    }

    proof fn entered(self, command: MembersInternal) {
    }
}

/// The booking, as the bookings hold it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum Booking {
    /// Nobody asked for it yet.
    NotAsked,
    /// A member asked for it.
    Asked,
    /// Staff collected it.
    Collected,
}

/// The bookings: one booking.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub struct Bookings {
    pub booking: Booking,
}

/// Whether whoever asks is a member, a fact about the members.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum Membership {
    Member,
    NotMember,
}

/// A customer asks for the booking. `membership` says whether they joined: what ties the
/// bookings to the members states it of the members.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub struct Ask {
    pub membership: Membership,
}

/// What may start a chain in the bookings.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum BookingsExternal {
    Ask(Ask),
    Collect,
}

/// The internal command of the bookings, which route none: `step` rejects it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub struct BookingsInternal;

/// The kinds of the external commands of the bookings.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum BookingsKind {
    Ask,
    Collect,
}

/// What happens in the bookings.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum BookingsEvent {
    Asked,
    Collected,
}

/// Why the bookings reject a command.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum BookingsRejection {
    /// Only a member asks.
    NotAMember,
    /// Somebody asked already.
    AlreadyAsked,
    /// Only what was asked for and not collected is collected.
    NotOpen,
}

impl BoundedContext for Bookings {
    type External = BookingsExternal;

    type Internal = BookingsInternal;

    type ExternalKind = BookingsKind;

    type DomainEvent = BookingsEvent;

    type Request = Nothing;

    type Rejection = BookingsRejection;

    type Actor = Someone;

    type Waiting = Nothing;

    open spec fn initial() -> Self {
        Bookings { booking: Booking::NotAsked }
    }

    open spec fn steady(&self) -> bool {
        true
    }

    open spec fn sound(&self) -> bool {
        true
    }

    open spec fn truthful(&self, routed: &BookingsExternal) -> bool {
        true
    }

    open spec fn external_kind(routed: &BookingsExternal) -> BookingsKind {
        match *routed {
            BookingsExternal::Ask(_) => BookingsKind::Ask,
            BookingsExternal::Collect => BookingsKind::Collect,
        }
    }

    open spec fn step(self, routed: Routed<BookingsExternal, BookingsInternal>) -> Result<
        (Self, Option<BookingsEvent>),
        BookingsRejection,
    > {
        match routed {
            Routed::External(BookingsExternal::Ask(asking)) => match self.booking {
                Booking::NotAsked => match asking.membership {
                    Membership::Member => Ok(
                        (Bookings { booking: Booking::Asked }, Some(BookingsEvent::Asked)),
                    ),
                    Membership::NotMember => Err(BookingsRejection::NotAMember),
                },
                Booking::Asked | Booking::Collected => Err(BookingsRejection::AlreadyAsked),
            },
            Routed::External(BookingsExternal::Collect) => match self.booking {
                Booking::Asked => Ok(
                    (Bookings { booking: Booking::Collected }, Some(BookingsEvent::Collected)),
                ),
                Booking::NotAsked | Booking::Collected => Err(BookingsRejection::NotOpen),
            },
            Routed::Internal(_) => Err(BookingsRejection::NotOpen),
        }
    }

    open spec fn applied(self, happened: BookingsEvent) -> Self {
        match happened {
            BookingsEvent::Asked => Bookings { booking: Booking::Asked },
            BookingsEvent::Collected => Bookings { booking: Booking::Collected },
        }
    }

    open spec fn reaction(happened: BookingsEvent) -> Seq<
        Then<BookingsInternal, BookingsExternal, Nothing>,
    > {
        Seq::empty()
    }

    open spec fn weight(routed: Routed<BookingsExternal, BookingsInternal>) -> nat {
        0
    }

    open spec fn permitted(actor: &Someone, routed: &BookingsExternal) -> bool {
        match *routed {
            BookingsExternal::Ask(_) => *actor == Someone::Customer,
            BookingsExternal::Collect => *actor == Someone::Staff,
        }
    }

    open spec fn answers(request: Nothing, routed: BookingsExternal) -> bool {
        false
    }

    open spec fn awaited(&self, routed: &BookingsExternal) -> Option<Nothing> {
        None
    }

    open spec fn asked_for(&self, happened: BookingsEvent) -> Seq<Nothing> {
        Seq::empty()
    }
}

impl Chained for Bookings {
    proof fn step_keeps_steady(self, routed: Routed<BookingsExternal, BookingsInternal>) {
    }

    proof fn step_is_what_happened(self, routed: Routed<BookingsExternal, BookingsInternal>) {
    }

    proof fn put_off_commands_carry_no_facts(self, happened: BookingsEvent, index: int) {
    }

    proof fn issued_commands_weigh_less(
        self,
        routed: Routed<BookingsExternal, BookingsInternal>,
        index: int,
    ) {
    }

    proof fn waiting_is_asked_for(
        self,
        routed: Routed<BookingsExternal, BookingsInternal>,
        at: int,
    ) {
    }
}

impl Sound for Bookings {
    type Invariant = NoInvariant;

    open spec fn keeps(&self, invariant: NoInvariant) -> bool {
        true
    }

    open spec fn unsound_example(invariant: NoInvariant) -> Option<Self> {
        None
    }

    proof fn sound_is_every_invariant_kept(self) {
    }

    proof fn unsound_example_is_unsound(invariant: NoInvariant) {
    }

    proof fn initial_is_sound() {
    }

    proof fn command_keeps_sound(self, routed: BookingsExternal) {
    }

    open spec fn carried_example(kind: BookingsKind) -> (
        Seq<BookingsExternal>,
        Someone,
        BookingsExternal,
    ) {
        match kind {
            BookingsKind::Ask => (
                Seq::empty(),
                Someone::Customer,
                BookingsExternal::Ask(Ask { membership: Membership::Member }),
            ),
            BookingsKind::Collect => (
                seq![BookingsExternal::Ask(Ask { membership: Membership::Member })],
                Someone::Staff,
                BookingsExternal::Collect,
            ),
        }
    }

    proof fn example_is_carried(kind: BookingsKind) {
        reveal_with_fuel(reached, 2);
        let history = Self::carried_example(kind).0;
        match kind {
            BookingsKind::Ask => {},
            BookingsKind::Collect => {
                assert(history.drop_last() =~= Seq::<BookingsExternal>::empty());
            },
        }
    }
}

/// The bookings open nothing to the contexts tied to them.
impl Open for Bookings {
    open spec fn entry(command: BookingsInternal) -> bool {
        false
    }

    open spec fn admits(&self, command: BookingsInternal) -> bool {
        false
    }

    open spec fn deepest() -> nat {
        0
    }

    open spec fn stands(&self) -> bool {
        true
    }

    open spec fn stage() -> Seq<BookingsExternal> {
        Seq::empty()
    }

    proof fn entries_weigh_less(command: BookingsInternal) {
    }

    proof fn staged() {
    }

    proof fn entered(self, command: BookingsInternal) {
    }
}

/// What ties the bookings to the members, wherever the members stand in what follows the
/// bookings (`F`).
pub struct Rewards<F> {
    pub at: core::marker::PhantomData<F>,
}

/// The invariants across the bookings and the members.
pub enum Across {
    Promised,
}

/// Whoever asked for the booking has joined, and once it is collected the member is rewarded.
pub open spec fn promised(left: Bookings, right: Members) -> bool {
    match left.booking {
        Booking::NotAsked => true,
        Booking::Asked => has_joined(right),
        Booking::Collected => right.member is Rewarded,
    }
}

/// The invariant across, as what the members keep.
pub open spec fn promised_of(left: Bookings) -> spec_fn(Members) -> bool {
    |right: Members| promised(left, right)
}

/// The commands of the bookings whose chains never reach the members: every one but `Collect`.
pub open spec fn calm() -> spec_fn(RoutedOf<Bookings>) -> bool {
    |routed: RoutedOf<Bookings>| !(routed matches Routed::External(BookingsExternal::Collect))
}

impl<T: Open, F: Finds<Members, T>> Tie<Bookings, T> for Rewards<F> {
    type Invariant = Across;

    open spec fn keeps(left: Bookings, right: T, invariant: Across) -> bool {
        match invariant {
            Across::Promised => promised(left, F::part(right)),
        }
    }

    open spec fn holds(left: Bookings, right: T) -> bool {
        promised(left, F::part(right))
    }

    open spec fn broken(invariant: Across) -> Option<(Bookings, T)> {
        match invariant {
            Across::Promised => Some((Bookings { booking: Booking::Collected }, T::initial())),
        }
    }

    /// `Ask` says whether its member joined.
    open spec fn fact(right: T, command: BookingsExternal) -> bool {
        match command {
            BookingsExternal::Ask(asking) => (asking.membership == Membership::Member)
                == has_joined(F::part(right)),
            BookingsExternal::Collect => true,
        }
    }

    /// What is collected rewards the member, at once.
    open spec fn then_left(happened: BookingsEvent) -> Seq<ThenOf<T>> {
        match happened {
            BookingsEvent::Asked => Seq::empty(),
            BookingsEvent::Collected => seq![Then::Now(F::internal(MembersInternal::Reward))],
        }
    }

    open spec fn heaviest() -> nat {
        F::above() + <Members as Open>::deepest()
    }

    open spec fn calm() -> spec_fn(RoutedOf<Bookings>) -> bool {
        calm()
    }
}

impl<T: Open, F: Finds<Members, T>> Joint<Bookings, T> for Rewards<F> {
    proof fn issued_weigh_less(happened: BookingsEvent, index: int) {
        F::entry_lifts(T::initial(), MembersInternal::Reward);
    }

    proof fn put_off_left(right: T, happened: BookingsEvent, index: int) {
    }

    proof fn put_off_into_right(right: T, happened: BookingsEvent, index: int) {
    }
}

/// What the members do alone keeps the invariant across: their one command, and their one entry.
pub proof fn lemma_members_keep(left: Bookings)
    ensures
        kept_by_moves::<Members>(promised_of(left)),
{
    let kept = promised_of(left);
    assert forall|context: Members, command: MembersInternal|
        #![trigger context.admits(command), kept(context)]
        context.sound() && kept(context) && <Members as Open>::entry(command) && context.admits(
            command,
        ) implies (carried(context, Routed::Internal(command)) matches Ok(done) ==> kept(
        done.context,
    )) by {}
    assert forall|context: Members, command: MembersExternal|
        #![trigger context.truthful(&command), kept(context)]
        context.sound() && kept(context) && context.truthful(&command) implies (carried(
        context,
        Routed::External(command),
    ) matches Ok(done) ==> kept(done.context)) by {}
}

/// `Collect` in the pair: the booking is collected, and its member rewarded in the members, in
/// one unit of work. The member has joined, since whoever asked has, so the reward is never turned
/// away.
pub proof fn lemma_collecting_rewards<T: Open, F: Finds<Members, T>>(
    both: Both<Bookings, T, Rewards<F>>,
)
    requires
        both.sound(),
        both.truthful(&Either::Left(BookingsExternal::Collect)),
    ensures
        faithful(both, BookingsExternal::Collect),
{
    let routed = Routed::<BookingsExternal, BookingsInternal>::External(BookingsExternal::Collect);
    let reward = MembersInternal::Reward;
    lemma_left_crosses_all::<Bookings, T, Rewards<F>>(both, routed);
    assert(routed_left::<Bookings, T>(routed) == Routed::<
        ExternalOfBoth<Bookings, T>,
        InternalOfBoth<Bookings, T>,
    >::External(Either::Left(BookingsExternal::Collect)));
    if both.left.booking is Asked {
        let members = F::part(both.right);
        F::part_sound(both.right);
        F::entry_lifts(both.right, reward);
        F::enters(both.right, reward);
        lemma_issued_one::<T>(both.right, F::internal(reward));
        let rewarded = carried::<Members>(members, Routed::Internal(reward))->Ok_0.context;
        F::part_of_with(both.right, rewarded);
        let issued = seq![Then::<T::Internal, T::External, T::Request>::Now(F::internal(reward))];
        assert(issued.drop_first() =~= Seq::<ThenOf<T>>::empty());
        reveal_with_fuel(linked, 2);
    }
}

impl<T: Open, F: Finds<Members, T>> Link<Bookings, T> for Rewards<F> {
    proof fn holds_is_every_kept(left: Bookings, right: T) {
        if <Self as Tie<Bookings, T>>::holds(left, right) {
            assert forall|invariant: Across| #[trigger]
                <Self as Tie<Bookings, T>>::keeps(left, right, invariant) by {
                match invariant {
                    Across::Promised => {},
                }
            }
        }
        if forall|invariant: Across| #[trigger]
            <Self as Tie<Bookings, T>>::keeps(left, right, invariant) {
            assert(<Self as Tie<Bookings, T>>::keeps(left, right, Across::Promised));
        }
    }

    proof fn broken_is_broken(invariant: Across) {
        T::initial_is_sound();
        T::initial().sound_is_every_invariant_kept();
        F::part_of_initial();
    }

    proof fn initial_holds() {
    }

    proof fn calm_is_closed() {
    }

    proof fn entries_stay(command: BookingsInternal) {
    }

    proof fn left_runs(both: Both<Bookings, T, Self>, command: BookingsExternal) {
        match command {
            BookingsExternal::Ask(_) => {
                <Self as Link<Bookings, T>>::calm_is_closed();
                lemma_left_runs_calm::<Bookings, T, Self>(both, command, calm());
            },
            BookingsExternal::Collect => {
                lemma_collecting_rewards::<T, F>(both);
            },
        }
    }

    proof fn left_enters(left: Bookings, right: T, command: BookingsInternal) {
    }

    proof fn right_keeps(left: Bookings, right: T, routed: T::External) {
        lemma_members_keep(left);
        assert(promised_of(left)(F::part(right)));
        F::kept_by_command(right, routed, promised_of(left));
    }

    proof fn right_enters(left: Bookings, right: T, command: T::Internal) {
        lemma_members_keep(left);
        assert(promised_of(left)(F::part(right)));
        F::kept_by_entry(right, command, promised_of(left));
    }

    proof fn stage_fits(right: T, at: int) {
    }

    proof fn example_fits(right: T, kind: BookingsKind, at: int) {
        F::part_stands(right);
    }
}

/// The members as one unit of work sees them: the member the store showed, and the member the
/// unit of work wrote over it, if it wrote one.
pub struct MembersWorking {
    pub port: Members,
    pub member: Option<Member>,
}

impl MembersWorking {
    /// The member the unit of work sees.
    fn seen(&self) -> (member: Member)
        ensures
            member == self.view().member,
    {
        match self.member {
            Some(member) => member,
            None => self.port.member,
        }
    }
}

impl Working for MembersWorking {
    type Context = Members;

    type Writes = Option<Member>;

    open spec fn view(&self) -> Members {
        match self.member {
            Some(member) => Members { member },
            None => self.port,
        }
    }

    open spec fn opened_on(&self) -> Members {
        self.port
    }

    open spec fn written_over(opened_on: Members, writes: Option<Member>) -> Members {
        match writes {
            Some(member) => Members { member },
            None => opened_on,
        }
    }

    fn apply(&mut self, routed: &Routed<MembersExternal, MembersInternal>) -> (applied: Result<
        Option<MembersEvent>,
        MembersRejection,
    >) {
        match routed {
            Routed::External(command) => self.apply_sent(command),
            Routed::Internal(command) => self.apply_issued(command),
        }
    }

    fn react(happened: &MembersEvent) -> (then: Vec<
        Then<MembersInternal, MembersExternal, Nothing>,
    >) {
        match happened {
            MembersEvent::Joined => Vec::new(),
            MembersEvent::Rewarded => Vec::new(),
        }
    }

    fn checks(&mut self, routed: &MembersExternal) -> (truthful: bool) {
        match routed {
            MembersExternal::Join => true,
        }
    }

    fn permits(actor: &Someone, routed: &MembersExternal) -> (permitted: bool) {
        match routed {
            MembersExternal::Join => *actor == Someone::Staff,
        }
    }

    fn answering(_request: &Nothing, routed: &MembersExternal) -> (answers: bool) {
        match routed {
            MembersExternal::Join => false,
        }
    }

    fn awaiting(&mut self, routed: &MembersExternal) -> (waiting: Option<Nothing>) {
        match routed {
            MembersExternal::Join => None,
        }
    }

    fn same_command(first: &MembersExternal, second: &MembersExternal) -> (same: bool) {
        *first == *second
    }

    fn same_actor(first: &Someone, second: &Someone) -> (same: bool) {
        *first == *second
    }

    fn kept_aside(&self) -> (aside: Option<Member>) {
        self.member
    }

    fn back_to(&mut self, aside: Option<Member>) {
        self.member = aside;
    }
}

impl Joinable for MembersWorking {
    fn apply_sent(&mut self, routed: &MembersExternal) -> (applied: Result<
        Option<MembersEvent>,
        MembersRejection,
    >) {
        match routed {
            MembersExternal::Join => match self.seen() {
                Member::Absent => {
                    self.member = Some(Member::Joined);
                    Ok(Some(MembersEvent::Joined))
                },
                Member::Joined | Member::Rewarded => Err(MembersRejection::AlreadyJoined),
            },
        }
    }

    fn apply_issued(&mut self, routed: &MembersInternal) -> (applied: Result<
        Option<MembersEvent>,
        MembersRejection,
    >) {
        match routed {
            MembersInternal::Reward => match self.seen() {
                Member::Joined => {
                    self.member = Some(Member::Rewarded);
                    Ok(Some(MembersEvent::Rewarded))
                },
                Member::Rewarded => Ok(None),
                Member::Absent => Err(MembersRejection::NotJoined),
            },
        }
    }
}

impl Completes for MembersWorking {
    open spec fn sent_alike(first: MembersExternal, second: MembersExternal) -> bool {
        first == second
    }

    fn complete(&mut self, routed: MembersExternal) -> (read: MembersExternal) {
        routed
    }
}

impl Over for MembersWorking {
    type Port = Members;

    open spec fn shows(port: &Members) -> Members {
        *port
    }

    fn over(port: Members) -> (working: Self) {
        MembersWorking { port, member: None }
    }

    fn written(self) -> (port: Members) {
        match self.member {
            Some(member) => Members { member },
            None => self.port,
        }
    }
}

impl Whole for MembersWorking {

}

impl Held for MembersWorking {
    fn initial() -> (port: Members) {
        Members { member: Member::Absent }
    }

    fn copied(port: &Members) -> (copy: Members) {
        *port
    }
}

/// The bookings as one unit of work sees them: the booking the store showed, and the booking the
/// unit of work wrote over it, if it wrote one.
pub struct BookingsWorking {
    pub port: Bookings,
    pub booking: Option<Booking>,
}

impl BookingsWorking {
    /// The booking the unit of work sees.
    fn seen(&self) -> (booking: Booking)
        ensures
            booking == self.view().booking,
    {
        match self.booking {
            Some(booking) => booking,
            None => self.port.booking,
        }
    }
}

impl Working for BookingsWorking {
    type Context = Bookings;

    type Writes = Option<Booking>;

    open spec fn view(&self) -> Bookings {
        match self.booking {
            Some(booking) => Bookings { booking },
            None => self.port,
        }
    }

    open spec fn opened_on(&self) -> Bookings {
        self.port
    }

    open spec fn written_over(opened_on: Bookings, writes: Option<Booking>) -> Bookings {
        match writes {
            Some(booking) => Bookings { booking },
            None => opened_on,
        }
    }

    fn apply(&mut self, routed: &Routed<BookingsExternal, BookingsInternal>) -> (applied: Result<
        Option<BookingsEvent>,
        BookingsRejection,
    >) {
        match routed {
            Routed::External(command) => self.apply_sent(command),
            Routed::Internal(command) => self.apply_issued(command),
        }
    }

    fn react(happened: &BookingsEvent) -> (then: Vec<
        Then<BookingsInternal, BookingsExternal, Nothing>,
    >) {
        match happened {
            BookingsEvent::Asked => Vec::new(),
            BookingsEvent::Collected => Vec::new(),
        }
    }

    fn checks(&mut self, routed: &BookingsExternal) -> (truthful: bool) {
        match routed {
            BookingsExternal::Ask(_) => true,
            BookingsExternal::Collect => true,
        }
    }

    fn permits(actor: &Someone, routed: &BookingsExternal) -> (permitted: bool) {
        match routed {
            BookingsExternal::Ask(_) => *actor == Someone::Customer,
            BookingsExternal::Collect => *actor == Someone::Staff,
        }
    }

    fn answering(_request: &Nothing, routed: &BookingsExternal) -> (answers: bool) {
        match routed {
            BookingsExternal::Ask(_) => false,
            BookingsExternal::Collect => false,
        }
    }

    fn awaiting(&mut self, routed: &BookingsExternal) -> (waiting: Option<Nothing>) {
        match routed {
            BookingsExternal::Ask(_) => None,
            BookingsExternal::Collect => None,
        }
    }

    fn same_command(first: &BookingsExternal, second: &BookingsExternal) -> (same: bool) {
        *first == *second
    }

    fn same_actor(first: &Someone, second: &Someone) -> (same: bool) {
        *first == *second
    }

    fn kept_aside(&self) -> (aside: Option<Booking>) {
        self.booking
    }

    fn back_to(&mut self, aside: Option<Booking>) {
        self.booking = aside;
    }
}

impl Joinable for BookingsWorking {
    fn apply_sent(&mut self, routed: &BookingsExternal) -> (applied: Result<
        Option<BookingsEvent>,
        BookingsRejection,
    >) {
        match routed {
            BookingsExternal::Ask(asking) => match self.seen() {
                Booking::NotAsked => match asking.membership {
                    Membership::Member => {
                        self.booking = Some(Booking::Asked);
                        Ok(Some(BookingsEvent::Asked))
                    },
                    Membership::NotMember => Err(BookingsRejection::NotAMember),
                },
                Booking::Asked | Booking::Collected => Err(BookingsRejection::AlreadyAsked),
            },
            BookingsExternal::Collect => match self.seen() {
                Booking::Asked => {
                    self.booking = Some(Booking::Collected);
                    Ok(Some(BookingsEvent::Collected))
                },
                Booking::NotAsked | Booking::Collected => Err(BookingsRejection::NotOpen),
            },
        }
    }

    fn apply_issued(&mut self, routed: &BookingsInternal) -> (applied: Result<
        Option<BookingsEvent>,
        BookingsRejection,
    >) {
        match routed {
            crate::example::BookingsInternal => Err(BookingsRejection::NotOpen),
        }
    }
}

impl Completes for BookingsWorking {
    /// `membership` is the one field a fact says, and the bookings state no fact of their own.
    open spec fn sent_alike(first: BookingsExternal, second: BookingsExternal) -> bool {
        match (first, second) {
            (BookingsExternal::Ask(_), BookingsExternal::Ask(_)) => true,
            (BookingsExternal::Collect, BookingsExternal::Collect) => true,
            (BookingsExternal::Ask(_), BookingsExternal::Collect)
            | (BookingsExternal::Collect, BookingsExternal::Ask(_)) => false,
        }
    }

    fn complete(&mut self, routed: BookingsExternal) -> (read: BookingsExternal) {
        routed
    }
}

impl Over for BookingsWorking {
    type Port = Bookings;

    open spec fn shows(port: &Bookings) -> Bookings {
        *port
    }

    fn over(port: Bookings) -> (working: Self) {
        BookingsWorking { port, booking: None }
    }

    fn written(self) -> (port: Bookings) {
        match self.booking {
            Some(booking) => Bookings { booking },
            None => self.port,
        }
    }
}

// The bookings are not `Whole`: what `Ask` says of the members is checked only in the pair, by
// `Rewards`, so they are driven only as its left.
impl Held for BookingsWorking {
    fn initial() -> (port: Bookings) {
        Bookings { booking: Booking::NotAsked }
    }

    fn copied(port: &Bookings) -> (copy: Bookings) {
        *port
    }
}

/// The question the fact of `Ask` asks of the members: whether the member has joined.
pub struct HasJoined;

impl Asks<MembersWorking> for HasJoined {
    type Answer = bool;

    open spec fn answer(self, shown: Members) -> bool {
        has_joined(shown)
    }

    fn ask(self, working: &mut MembersWorking) -> (answer: bool) {
        match working.port.member {
            Member::Absent => false,
            Member::Joined | Member::Rewarded => true,
        }
    }
}

impl<WT: Working, F: Reaches<MembersWorking, WT>> Knit<BookingsWorking, WT> for Rewards<F> where
    WT::Context: Open,
 {
    fn issues(happened: &BookingsEvent) -> (then: Vec<ThenOfWorking<WT>>) {
        match happened {
            BookingsEvent::Asked => Vec::new(),
            BookingsEvent::Collected => { vec![Then::Now(F::lifted(MembersInternal::Reward))] },
        }
    }

    fn checks(right: &mut WT, routed: &BookingsExternal) -> (truthful: bool) {
        match routed {
            BookingsExternal::Ask(asking) => {
                let joined = F::ask(right, HasJoined);
                match asking.membership {
                    Membership::Member => joined,
                    Membership::NotMember => !joined,
                }
            },
            BookingsExternal::Collect => true,
        }
    }

    fn completes(left: &mut BookingsWorking, right: &mut WT, routed: BookingsExternal) -> (read:
        BookingsExternal) {
        match left.complete(routed) {
            BookingsExternal::Ask(_) => {
                let membership = if F::ask(right, HasJoined) {
                    Membership::Member
                } else {
                    Membership::NotMember
                };
                BookingsExternal::Ask(Ask { membership })
            },
            BookingsExternal::Collect => BookingsExternal::Collect,
        }
    }
}

/// The bookings and the members as one bounded context, tied by `Rewards`.
pub type Shop = Both<Bookings, Members, Rewards<Last>>;

/// The working set of `Shop`: the bookings' and the members', tied.
pub type ShopWorking = BothWorking<BookingsWorking, MembersWorking, Rewards<Last>>;

/// Every history of commands of the shop reaches a sound context: the invariant across kept.
pub proof fn every_history_is_sound(history: Seq<<Shop as BoundedContext>::External>)
    ensures
        reached::<Shop>(history) matches Some(context) ==> context.sound(),
{
    lemma_reached_is_sound::<Shop>(history);
}

} // verus!

//! Aggregates held in memory by their key: what a working set writes, over what its store shows.

use crate::aggregate::Aggregate;
#[cfg(verus_only)]
use crate::context::{
    created_in, each_consistent, handled_alone, handled_in, held_in, listed_after, refused_alone,
    refused_creating, refused_in,
};
use crate::decider::{AggregateEventOf, Changes, Creates, decide_and_evolve};
use vstd::prelude::*;

verus! {

/// What names an aggregate. A key is whatever type the domain chooses: a number, an enum of kinds,
/// a pair. The frame asks only that it can be copied and that its code can tell whether two keys
/// are the same key, proved to be equality, so it needs no hashing and no order it cannot prove.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is used as a key, but no block makes it one",
    note = "`value_objects!` writes `Key` for a number of the domain (`OrderId(u64);`), and the frame for its own `store::CommandId`; key a table with such a type, as `orders: Order by OrderId` does"
)]
pub trait Key: Copy {
    /// Whether two keys are the same key.
    fn same_key(&self, other: &Self) -> (same: bool)
        ensures
            same == (*self == *other),
    ;
}

/// The map a sequence of writes shows: for each key, the aggregate written last.
pub open spec fn shown<K, S>(rows: Seq<(K, S)>) -> Map<K, S>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Map::empty()
    } else {
        shown(rows.drop_last()).insert(rows.last().0, rows.last().1)
    }
}

/// What a unit of work shows of a table: what the store shows (`beneath`), with what the unit of
/// work wrote (`written`) over it. Opaque, so that a proof that does not read a unit of work pays
/// nothing for the maps it joins: what it gives is in the lemmas below.
#[verifier::opaque]
pub open spec fn over<K, S>(beneath: Map<K, S>, written: Map<K, S>) -> Map<K, S> {
    beneath.union_prefer_right(written)
}

/// What a unit of work reads under a key: what it wrote there, or else what the store shows.
pub proof fn lemma_read_over<K, S>(beneath: Map<K, S>, written: Map<K, S>, key: K)
    ensures
        held_in(over(beneath, written), key) == if written.contains_key(key) {
            Some(written[key])
        } else {
            held_in(beneath, key)
        },
{
    reveal(over);
}

/// A write over what the store shows is the write over what the unit of work shows.
pub proof fn lemma_write_over<K, S>(beneath: Map<K, S>, written: Map<K, S>, key: K, aggregate: S)
    ensures
        over(beneath, written.insert(key, aggregate)) == over(beneath, written).insert(
            key,
            aggregate,
        ),
{
    reveal(over);
    assert(over(beneath, written.insert(key, aggregate)) =~= over(beneath, written).insert(
        key,
        aggregate,
    ));
}

/// The list of a table's keys (`listed in`) as a unit of work shows it: the list the store shows
/// (`keys`), then the key of each write that stored an aggregate under a key not shown before, in
/// the order written, as its creation lists it (`context::listed_after`).
pub open spec fn listed_through<K, S>(keys: Seq<K>, beneath: Map<K, S>, rows: Seq<(K, S)>) -> Seq<K>
    decreases rows.len(),
{
    if rows.len() == 0 {
        keys
    } else {
        let before = rows.drop_last();
        listed_after(
            listed_through(keys, beneath, before),
            over(beneath, shown(before)),
            rows.last().0,
        )
    }
}

/// One write more, over what the store shows: the table shows the aggregate written under its
/// key, and the list adds the key where the table did not show it.
pub proof fn lemma_one_write_more<K, S>(
    keys: Seq<K>,
    beneath: Map<K, S>,
    rows: Seq<(K, S)>,
    row: (K, S),
)
    ensures
        shown(rows.push(row)) == shown(rows).insert(row.0, row.1),
        over(beneath, shown(rows.push(row))) == over(beneath, shown(rows)).insert(row.0, row.1),
        listed_through(keys, beneath, rows.push(row)) == listed_after(
            listed_through(keys, beneath, rows),
            over(beneath, shown(rows)),
            row.0,
        ),
{
    assert(rows.push(row).drop_last() =~= rows);
    lemma_write_over(beneath, shown(rows), row.0, row.1);
}

/// The writes up to a place, and the one there: what a store's loop that puts each write through
/// its port reads, one write at a time.
pub proof fn lemma_written_up_to<K, S>(keys: Seq<K>, beneath: Map<K, S>, rows: Seq<(K, S)>, at: int)
    requires
        0 <= at < rows.len(),
    ensures
        over(beneath, shown(rows.take(at + 1))) == over(beneath, shown(rows.take(at))).insert(
            rows[at].0,
            rows[at].1,
        ),
        listed_through(keys, beneath, rows.take(at + 1)) == listed_after(
            listed_through(keys, beneath, rows.take(at)),
            over(beneath, shown(rows.take(at))),
            rows[at].0,
        ),
{
    assert(rows.take(at + 1) =~= rows.take(at).push(rows[at]));
    lemma_one_write_more(keys, beneath, rows.take(at), rows[at]);
}

/// A table of no writes over what the store shows shows what the store shows.
pub proof fn lemma_nothing_over<K, S>(beneath: Map<K, S>)
    ensures
        over(beneath, Map::<K, S>::empty()) == beneath,
{
    reveal(over);
    assert(over(beneath, Map::<K, S>::empty()) =~= beneath);
}

/// Nothing written shows what the store shows.
pub proof fn lemma_nothing_written<K, S>(keys: Seq<K>, beneath: Map<K, S>, rows: Seq<(K, S)>)
    ensures
        over(beneath, shown(rows.take(0))) == beneath,
        listed_through(keys, beneath, rows.take(0)) == keys,
        rows.take(rows.len() as int) == rows,
{
    assert(rows.take(0) =~= Seq::<(K, S)>::empty());
    lemma_nothing_over(beneath);
    assert(rows.take(rows.len() as int) =~= rows);
}

/// Where no write from `from` on names the key, the writes before `from` decide what it shows.
proof fn lemma_later_writes_leave<K, S>(rows: Seq<(K, S)>, key: K, from: int)
    requires
        0 <= from <= rows.len(),
        forall|row: int| from <= row < rows.len() ==> (#[trigger] rows[row]).0 != key,
    ensures
        shown(rows).contains_key(key) == shown(rows.take(from)).contains_key(key),
        shown(rows).contains_key(key) ==> shown(rows)[key] == shown(rows.take(from))[key],
    decreases rows.len() - from,
{
    if from == rows.len() {
        assert(rows.take(from) =~= rows);
    } else {
        let before = rows.drop_last();
        assert(rows.last() == rows[rows.len() - 1]);
        assert forall|row: int| from <= row < before.len() implies (#[trigger] before[row]).0
            != key by {
            assert(before[row] == rows[row]);
        }
        lemma_later_writes_leave(before, key, from);
        assert(before.take(from) =~= rows.take(from));
    }
}

/// A key is shown exactly when some write names it.
proof fn lemma_shown_keys<K, S>(rows: Seq<(K, S)>, key: K)
    ensures
        shown(rows).contains_key(key) <==> exists|row: int|
            0 <= row < rows.len() && (#[trigger] rows[row]).0 == key,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let before = rows.drop_last();
        lemma_shown_keys(before, key);
        if shown(rows).contains_key(key) {
            if rows.last().0 == key {
                assert(rows[rows.len() - 1].0 == key);
            } else {
                let row = choose|row: int|
                    0 <= row < before.len() && (#[trigger] before[row]).0 == key;
                assert(rows[row] == before[row]);
            }
        }
        if exists|row: int| 0 <= row < rows.len() && (#[trigger] rows[row]).0 == key {
            let row = choose|row: int| 0 <= row < rows.len() && (#[trigger] rows[row]).0 == key;
            if row < rows.len() - 1 {
                assert(before[row] == rows[row]);
            }
        }
    }
}

/// Aggregates held in memory, each under its key: what a unit of work wrote of one table, which it
/// shows over what its store shows (`over`), and the whole table where the reference store holds
/// a bounded context in memory. It shows itself as the map of the last aggregate written under
/// each key.
///
/// A write is appended and the last write of a key is the one shown, so a table can be copied, a
/// write never has to find the row it replaces, and a store is given the writes in the order they
/// were made.
pub struct Table<K: Key, S> {
    pub rows: Vec<(K, S)>,
}

impl<K: Key, S> View for Table<K, S> {
    type V = Map<K, S>;

    open spec fn view(&self) -> Map<K, S> {
        shown(self.rows@)
    }
}

impl<K: Key, S> Table<K, S> {
    /// A table that holds nothing.
    pub fn new() -> (table: Self)
        ensures
            table@ == Map::<K, S>::empty(),
            table.rows@ == Seq::<(K, S)>::empty(),
    {
        Table { rows: Vec::new() }
    }

    /// The aggregate under a key.
    pub fn get(&self, key: &K) -> (found: Option<&S>)
        ensures
            match found {
                Some(aggregate) => self@.contains_key(*key) && *aggregate == self@[*key],
                None => !self@.contains_key(*key),
            },
    {
        let mut row: usize = self.rows.len();
        while row > 0
            invariant
                row <= self.rows@.len(),
                forall|later: int|
                    row <= later < self.rows@.len() ==> (#[trigger] self.rows@[later]).0 != *key,
            decreases row,
        {
            row -= 1;
            if self.rows[row].0.same_key(key) {
                proof {
                    lemma_later_writes_leave(self.rows@, *key, row as int + 1);
                    let upto = self.rows@.take(row as int + 1);
                    assert(upto.last() == self.rows@[row as int]);
                }
                return Some(&self.rows[row].1);
            }
        }
        proof {
            lemma_later_writes_leave(self.rows@, *key, 0);
            assert(self.rows@.take(0).len() == 0);
        }
        None
    }

    /// The keys the table holds an aggregate under, each once. A check of a fact about every
    /// aggregate of a kind walks these.
    pub fn keys(&self) -> (keys: Vec<K>)
        ensures
            forall|key: K| keys@.contains(key) <==> self@.contains_key(key),
            forall|first: int, second: int|
                0 <= first < second < keys@.len() ==> keys@[first] != keys@[second],
    {
        let mut keys: Vec<K> = Vec::new();
        let mut row: usize = 0;
        while row < self.rows.len()
            invariant
                row <= self.rows@.len(),
                forall|key: K|
                    keys@.contains(key) <==> exists|earlier: int|
                        0 <= earlier < row && (#[trigger] self.rows@[earlier]).0 == key,
                forall|first: int, second: int|
                    0 <= first < second < keys@.len() ==> keys@[first] != keys@[second],
            decreases self.rows@.len() - row,
        {
            let key = self.rows[row].0;
            let mut seen: usize = 0;
            let mut found = false;
            while seen < keys.len()
                invariant
                    seen <= keys@.len(),
                    found <==> exists|at: int| 0 <= at < seen && keys@[at] == key,
                decreases keys@.len() - seen,
            {
                if keys[seen].same_key(&key) {
                    found = true;
                }
                seen += 1;
            }
            let ghost before = keys@;
            if !found {
                keys.push(key);
            }
            proof {
                assert forall|other: K|
                    keys@.contains(other) <==> exists|earlier: int|
                        0 <= earlier < row + 1 && (#[trigger] self.rows@[earlier]).0 == other by {
                    if keys@.contains(other) {
                        if before.contains(other) {
                            let earlier = choose|earlier: int|
                                0 <= earlier < row && (#[trigger] self.rows@[earlier]).0 == other;
                            assert(self.rows@[earlier].0 == other);
                        } else {
                            assert(other == key);
                            assert(self.rows@[row as int].0 == other);
                        }
                    }
                    if exists|earlier: int|
                        0 <= earlier < row + 1 && (#[trigger] self.rows@[earlier]).0 == other {
                        let earlier = choose|earlier: int|
                            0 <= earlier < row + 1 && (#[trigger] self.rows@[earlier]).0 == other;
                        if earlier < row {
                            assert(before.contains(other));
                            let at = choose|at: int| 0 <= at < before.len() && before[at] == other;
                            assert(keys@[at] == other);
                        } else if found {
                            let at = choose|at: int| 0 <= at < before.len() && before[at] == key;
                            assert(keys@[at] == other);
                        } else {
                            assert(keys@[keys@.len() - 1] == other);
                        }
                    }
                }
            }
            row += 1;
        }
        proof {
            assert forall|key: K| keys@.contains(key) <==> self@.contains_key(key) by {
                lemma_shown_keys(self.rows@, key);
            }
        }
        keys
    }

    /// Whether some aggregate of the table satisfies a condition: the walk a fact about every
    /// aggregate of a kind needs, proved once. The condition is written twice by its caller, as
    /// code (`test`) and as a formula (`holds`), and the caller proves that they agree.
    pub fn any<F: Fn(&S) -> bool>(
        &self,
        test: F,
        Ghost(holds): Ghost<spec_fn(S) -> bool>,
    ) -> (found: bool)
        requires
            forall|aggregate: &S| #[trigger] test.requires((aggregate,)),
            forall|aggregate: &S, found: bool|
                test.ensures((aggregate,), found) ==> found == holds(*aggregate),
        ensures
            found == exists|key: K| #[trigger] self@.contains_key(key) && holds(self@[key]),
    {
        let keys = self.keys();
        let mut at: usize = 0;
        while at < keys.len()
            invariant
                at <= keys@.len(),
                forall|key: K| keys@.contains(key) <==> self@.contains_key(key),
                forall|earlier: int| 0 <= earlier < at ==> !holds(self@[#[trigger] keys@[earlier]]),
                forall|aggregate: &S| #[trigger] test.requires((aggregate,)),
                forall|aggregate: &S, found: bool|
                    test.ensures((aggregate,), found) ==> found == holds(*aggregate),
            decreases keys@.len() - at,
        {
            let key = keys[at];
            assert(keys@.contains(key));
            let found = match self.get(&key) {
                Some(aggregate) => test(aggregate),
                None => false,
            };
            if found {
                return true;
            }
            at += 1;
        }
        proof {
            assert forall|key: K| #[trigger] self@.contains_key(key) implies !holds(self@[key]) by {
                assert(keys@.contains(key));
                let earlier = choose|earlier: int|
                    0 <= earlier < keys@.len() && keys@[earlier] == key;
                assert(!holds(self@[keys@[earlier]]));
            }
        }
        false
    }

    /// Puts an aggregate under a key, in place of any aggregate already there.
    pub fn put(&mut self, key: K, aggregate: S)
        ensures
            final(self)@ == old(self)@.insert(key, aggregate),
            final(self).rows@ == old(self).rows@.push((key, aggregate)),
    {
        self.rows.push((key, aggregate));
        assert(self.rows@.drop_last() =~= old(self).rows@);
    }
}

impl<K: Key, S: Aggregate> Table<K, S> {
    /// A copy of the table: what a unit of work keeps aside of its writes, to return to when an
    /// attempt is rejected, and what the reference store copies of what it holds for each unit of
    /// work it opens.
    pub fn duplicate(&self) -> (copy: Self)
        ensures
            copy@ == self@,
            copy.rows@ == self.rows@,
    {
        let mut rows: Vec<(K, S)> = Vec::new();
        let mut row: usize = 0;
        while row < self.rows.len()
            invariant
                row <= self.rows@.len(),
                rows@ =~= self.rows@.take(row as int),
            decreases self.rows@.len() - row,
        {
            rows.push((self.rows[row].0, self.rows[row].1));
            row += 1;
        }
        assert(self.rows@.take(row as int) =~= self.rows@);
        Table { rows }
    }
}

/// What happens in a bounded context, made of an event of one of its aggregates and the key of
/// that aggregate.
#[diagnostic::on_unimplemented(
    message = "`{Self}` cannot be made of this event and key",
    note = "`bounded_context!` writes `Happens` for each table it names, from the aggregate and the key on its line (`orders: Order by OrderId`); the aggregate of this event has no table there, or is keyed by another type"
)]
pub trait Happens<K, E>: Sized {
    spec fn of(key: K, event: E) -> Self;

    fn made(key: K, event: E) -> (happened: Self)
        ensures
            happened == Self::of(key, event),
    ;
}

/// Why a table could not carry a command out: `context::refused_in`, `refused_creating`, as
/// code. `bounded_context!` gives each in its `Rejection`.
pub enum NotHandled<Error> {
    /// No aggregate is stored under the key.
    Unknown,
    /// An aggregate is already stored under the key.
    Taken,
    /// The decider rejected the command.
    Rejected(Error),
}

/// A command handled by the aggregate under a key: `handled_in`, as code, on what a unit of work
/// shows of the table, the writes of `table` over what the store shows (`beneath`). `found` is the
/// aggregate under the key, read by the caller where the unit of work wrote it or else through the
/// store's port. A decision of nothing stores nothing. What happened is the one event, named by the
/// key, or nothing; an event writes the aggregate after it at the end of `table`.
pub fn handle_in<K: Key, D: Changes, H: Happens<K, AggregateEventOf<D>>>(
    table: &mut Table<K, D::Aggregate>,
    Ghost(beneath): Ghost<Map<K, D::Aggregate>>,
    key: K,
    found: Option<D::Aggregate>,
    command: &D,
) -> (result: Result<Option<H>, NotHandled<D::Error>>)
    requires
        each_consistent(over(beneath, old(table)@)),
        found == held_in(over(beneath, old(table)@), key),
    ensures
        match result {
            Ok(happened) => handled_in::<K, D, H>(
                over(beneath, old(table)@),
                key,
                *command,
            ) matches Some(done) && done.0 == over(beneath, final(table)@) && done.1 == happened,
            Err(why) => handled_in::<K, D, H>(over(beneath, old(table)@), key, *command) is None
                && why == refused_in::<K, D>(over(beneath, old(table)@), key, *command),
        },
        match result {
            Ok(Some(_)) => final(table).rows@ == old(table).rows@.push((key, final(table)@[key])),
            Ok(None) | Err(_) => final(table).rows@ == old(table).rows@,
        },
{
    let aggregate = match found {
        Some(aggregate) => aggregate,
        None => {
            return Err(NotHandled::Unknown);
        },
    };
    let (after, decision) = decide_and_evolve::<D>(aggregate, command);
    match decision {
        Err(error) => Err(NotHandled::Rejected(error)),
        Ok(None) => Ok(None),
        Ok(Some(event)) => {
            table.put(key, after);
            proof {
                lemma_write_over(beneath, old(table)@, key, after);
            }
            Ok(Some(H::made(key, event)))
        },
    }
}

/// A command handled by an aggregate that stands alone, named by no key: `handled_alone`, as
/// code. What happens to it is named by `()`. An internal command a policy issues and an external
/// command an actor sends are handled alike.
pub fn handle_alone<D: Changes, H: Happens<(), AggregateEventOf<D>>>(
    aggregate: &mut D::Aggregate,
    command: &D,
) -> (result: Result<Option<H>, D::Error>)
    requires
        old(aggregate).consistent(),
    ensures
        match result {
            Ok(happened) => handled_alone::<D, H>(*old(aggregate), *command) matches Some(done)
                && done.0 == *final(aggregate) && done.1 == happened,
            Err(error) => handled_alone::<D, H>(*old(aggregate), *command) is None && error
                == refused_alone::<D>(*old(aggregate), *command) && *final(aggregate) == *old(
                aggregate,
            ),
        },
{
    let (after, decision) = decide_and_evolve::<D>(*aggregate, command);
    match decision {
        Err(error) => Err(error),
        Ok(event) => {
            *aggregate = after;
            match event {
                Some(event) => Ok(Some(H::made((), event))),
                None => Ok(None),
            }
        },
    }
}

/// A command handled by an aggregate that does not exist yet: `created_in`, as code, on what a
/// unit of work shows of the table, as `handle_in` reads it. `found` is what is under the key,
/// read as there: a command that creates is rejected where something is. A decision of nothing
/// stores nothing.
pub fn create_in<K: Key, D: Creates, H: Happens<K, AggregateEventOf<D>>>(
    table: &mut Table<K, D::Aggregate>,
    Ghost(beneath): Ghost<Map<K, D::Aggregate>>,
    key: K,
    found: Option<D::Aggregate>,
    command: &D,
) -> (result: Result<Option<H>, NotHandled<D::Error>>)
    requires
        found == held_in(over(beneath, old(table)@), key),
    ensures
        match result {
            Ok(happened) => created_in::<K, D, H>(
                over(beneath, old(table)@),
                key,
                *command,
            ) matches Some(done) && done.0 == over(beneath, final(table)@) && done.1 == happened,
            Err(why) => created_in::<K, D, H>(over(beneath, old(table)@), key, *command) is None
                && why == refused_creating::<K, D>(over(beneath, old(table)@), key, *command),
        },
        match result {
            Ok(Some(_)) => final(table).rows@ == old(table).rows@.push((key, final(table)@[key])),
            Ok(None) | Err(_) => final(table).rows@ == old(table).rows@,
        },
{
    if found.is_some() {
        return Err(NotHandled::Taken);
    }
    let aggregate = D::Aggregate::new();
    proof {
        D::Aggregate::initial_is_consistent();
    }
    let (after, decision) = decide_and_evolve::<D>(aggregate, command);
    match decision {
        Err(error) => Err(NotHandled::Rejected(error)),
        Ok(None) => Ok(None),
        Ok(Some(event)) => {
            table.put(key, after);
            proof {
                lemma_write_over(beneath, old(table)@, key, after);
            }
            Ok(Some(H::made(key, event)))
        },
    }
}

} // verus!

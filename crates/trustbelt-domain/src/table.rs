//! Aggregates held in memory by their key: what a working set is made of.

use crate::aggregate::Aggregate;
#[cfg(verus_only)]
use crate::context::{created_in, each_consistent, handled_alone, handled_in};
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

/// Aggregates held in memory, each under its key. It shows itself as the map the bounded context
/// holds.
///
/// A write is appended and the last write of a key is the one shown, so a table can be copied and
/// a write never has to find the row it replaces.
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
    {
        self.rows.push((key, aggregate));
        assert(self.rows@.drop_last() =~= old(self).rows@);
    }
}

impl<K: Key, S: Aggregate> Table<K, S> {
    /// A copy of the table, to return to when an attempt is rejected.
    pub fn duplicate(&self) -> (copy: Self)
        ensures
            copy@ == self@,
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

/// Why a table could not carry a command out.
pub enum NotHandled<Error> {
    /// No aggregate is stored under the key.
    Unknown,
    /// An aggregate is already stored under the key.
    Taken,
    /// The decider rejected the command.
    Rejected(Error),
}

/// A command handled by the aggregate stored under a key: `handled_in`, as code. A decision of
/// nothing stores nothing. What happened is the one event, named by the key, or nothing.
pub fn handle_in<K: Key, D: Changes, H: Happens<K, AggregateEventOf<D>>>(
    table: &mut Table<K, D::Aggregate>,
    key: K,
    command: &D,
) -> (result: Result<Option<H>, NotHandled<D::Error>>)
    requires
        each_consistent(old(table)@),
    ensures
        match result {
            Ok(happened) => handled_in::<K, D, H>(old(table)@, key, *command) matches Some(done)
                && done.0 == final(table)@ && done.1 == happened,
            Err(_) => handled_in::<K, D, H>(old(table)@, key, *command) is None && final(table)@
                == old(table)@,
        },
{
    let aggregate = match table.get(&key) {
        Some(aggregate) => *aggregate,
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
            Err(_) => handled_alone::<D, H>(*old(aggregate), *command) is None && *final(aggregate)
                == *old(aggregate),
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

/// A command handled by an aggregate that does not exist yet: `created_in`, as code. A decision of
/// nothing stores nothing.
pub fn create_in<K: Key, D: Creates, H: Happens<K, AggregateEventOf<D>>>(
    table: &mut Table<K, D::Aggregate>,
    key: K,
    command: &D,
) -> (result: Result<Option<H>, NotHandled<D::Error>>)
    ensures
        match result {
            Ok(happened) => created_in::<K, D, H>(old(table)@, key, *command) matches Some(done)
                && done.0 == final(table)@ && done.1 == happened,
            Err(_) => created_in::<K, D, H>(old(table)@, key, *command) is None && final(table)@
                == old(table)@,
        },
{
    if table.get(&key).is_some() {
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
            Ok(Some(H::made(key, event)))
        },
    }
}

} // verus!

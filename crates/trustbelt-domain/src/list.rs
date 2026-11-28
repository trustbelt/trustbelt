//! A list a domain holds: the lines of an order. It has a closed set of operations, each a
//! formula and code proved equal to it here, once.
//!
//! A domain declares a list as a value of its own with the most it holds, `Lines(List<Line>, at
//! most 10);`, and reads it only through these operations, which the block writes for that value
//! with its bound:
//!
//! | Operation | As a formula | As code |
//! |---|---|---|
//! | the empty list | `List::EMPTY` | the same constant |
//! | the list with one more element at its end, or the list as it is once it holds its most | `spec_with` | `with` |
//! | how many it holds, a measure | `spec_count` | none: a measure is a formula only |
//! | whether it holds nothing, whether it holds its most | `spec_is_empty`, `spec_is_full` | `is_empty`, `is_full` |
//! | whether every element satisfies a condition, whether some element does | `spec_all`, `spec_any` | `all`, `any` |
//! | the elements summed from a start, each added by an operation of the domain | `spec_sum` | `sum` |
//! | the list without every element that satisfies a condition, the others in their order | `spec_without` | `without` |
//! | the list with every element that satisfies a condition replaced by what a second closure gives of it | `spec_replacing` | `replacing` |
//!
//! A list has no places a domain names: an operation that takes an element off or puts another in
//! its place takes a condition, as `all` and `any` do. What an invariant needs most of these two is
//! proved here once (`group_list`): the list without some elements, or with some replaced, holds no
//! more than the list did, and what every element of the list satisfied, every element of the list
//! without some satisfies, and of the list with some replaced when what replaces an element
//! satisfies it too (`lemma_replacing_keeps_all`, by hand).
//!
//! Beside them, what no author writes and the blocks read: the elements in their order
//! (`spec_elements`, a gap giving none) and what a closure gives of each (`spec_each`, and `each`
//! as code), for a row of `policies` that issues something for each element of a list its event
//! carries (`each`); and the two lemmas a proof of such a row reads the list by, one element
//! at a time: `all` is every element satisfying its condition, with no gap
//! (`lemma_all_is_every`), and a sum is the fold of the elements (`lemma_sum_is_fold`).
//!
//! A list holds at most `CAPACITY` elements, each in a place of its own, so that it is copied as
//! a number is and compared by Verus as a value; a domain's bound is at most that. Each formula is
//! written out over the `CAPACITY` places, not by recursion and not through an array, so that
//! Verus evaluates it on example data and carries it across an element added without a proof by
//! hand, and a condition reads a place as a field. A condition and a sum are each written twice by
//! the caller, as code and as a formula, and the caller proves that they agree, as
//! `table::Table::any` asks.
//!
//! Every operation but `EMPTY` takes the domain's bound, and reads the list through it: the
//! count is never more than the bound (`lemma_at_most`), and no operation reads a place past the
//! count. So the bound a list states holds of every list the domain reads, also of one that
//! arrives in a command: an application that makes a list by hand in a plain crate, with the
//! places public, and puts in more than the bound, gives the domain its first places up to the
//! bound and nothing after them. A gap, a place below the count with no element, satisfies no
//! condition (`all` is false, `any` does not find it), adds nothing to a sum, is not kept by
//! `without` and is kept as it is by `replacing`. Every operation
//! is total: the code gives exactly what the formula says for every list. A domain makes lists
//! only with `EMPTY`, `with`, `without` and `replacing`, and reads no field.

use vstd::prelude::*;

verus! {

/// The most elements a list holds.
pub const CAPACITY: usize = 32;

/// A list of at most `CAPACITY` elements, in the order they were added: the first `len` places,
/// each `Some`, of a list `with` made.
///
/// Verus does not yet derive `Structural` for a type with a constant parameter, so the capacity is
/// the frame's, one for every list, and a domain states its own bound below it. The places are
/// fields, not an array, so that a formula reads each as a field.
#[derive(Copy, Debug, PartialEq, Eq, Structural)]
pub struct List<T> {
    pub at0: Option<T>,
    pub at1: Option<T>,
    pub at2: Option<T>,
    pub at3: Option<T>,
    pub at4: Option<T>,
    pub at5: Option<T>,
    pub at6: Option<T>,
    pub at7: Option<T>,
    pub at8: Option<T>,
    pub at9: Option<T>,
    pub at10: Option<T>,
    pub at11: Option<T>,
    pub at12: Option<T>,
    pub at13: Option<T>,
    pub at14: Option<T>,
    pub at15: Option<T>,
    pub at16: Option<T>,
    pub at17: Option<T>,
    pub at18: Option<T>,
    pub at19: Option<T>,
    pub at20: Option<T>,
    pub at21: Option<T>,
    pub at22: Option<T>,
    pub at23: Option<T>,
    pub at24: Option<T>,
    pub at25: Option<T>,
    pub at26: Option<T>,
    pub at27: Option<T>,
    pub at28: Option<T>,
    pub at29: Option<T>,
    pub at30: Option<T>,
    pub at31: Option<T>,
    pub len: usize,
}

impl<T: Copy> Clone for List<T> {
    fn clone(&self) -> Self {
        *self
    }
}

/// Whether a place holds an element that satisfies `holds`: a gap, where an element should be,
/// does not.
pub open spec fn holds_in<T>(place: Option<T>, holds: spec_fn(T) -> bool) -> bool {
    match place {
        Some(element) => holds(element),
        None => false,
    }
}

/// Whether a place satisfies the condition, as code.
fn test_in<T: Copy, F: Fn(T) -> bool>(
    place: Option<T>,
    test: &F,
    Ghost(holds): Ghost<spec_fn(T) -> bool>,
) -> (found: bool)
    requires
        forall|element: T| #[trigger] test.requires((element,)),
        forall|element: T, found: bool| test.ensures((element,), found) ==> found == holds(element),
    ensures
        found == holds_in(place, holds),
{
    match place {
        Some(element) => test(element),
        None => false,
    }
}

/// Whether a place holds an element that satisfies `holds`: a gap does not.
pub open spec fn found_in<T>(place: Option<T>, holds: spec_fn(T) -> bool) -> bool {
    match place {
        Some(element) => holds(element),
        None => false,
    }
}

/// Whether a place holds an element that satisfies the condition, as code.
fn find_in<T: Copy, F: Fn(T) -> bool>(
    place: Option<T>,
    test: &F,
    Ghost(holds): Ghost<spec_fn(T) -> bool>,
) -> (found: bool)
    requires
        forall|element: T| #[trigger] test.requires((element,)),
        forall|element: T, found: bool| test.ensures((element,), found) ==> found == holds(element),
    ensures
        found == found_in(place, holds),
{
    match place {
        Some(element) => test(element),
        None => false,
    }
}

/// The element of a place when it satisfies `holds`, or `rest`, what the places after it give:
/// a gap gives `rest`.
pub open spec fn first_in<T>(place: Option<T>, holds: spec_fn(T) -> bool, rest: T) -> T {
    match place {
        Some(element) => if holds(element) {
            element
        } else {
            rest
        },
        None => rest,
    }
}

/// The sum so far with a place added: `before` itself at a gap.
pub open spec fn added_in<A, T>(before: A, place: Option<T>, add: spec_fn(A, T) -> A) -> A {
    match place {
        Some(element) => add(before, element),
        None => before,
    }
}

/// The sum so far with a place added, as code.
fn add_in<A, T: Copy, F: Fn(A, T) -> A>(
    before: A,
    place: Option<T>,
    add: &F,
    Ghost(added): Ghost<spec_fn(A, T) -> A>,
) -> (sum: A)
    requires
        forall|sum: A, element: T| #[trigger] add.requires((sum, element)),
        forall|sum: A, element: T, out: A|
            add.ensures((sum, element), out) ==> out == added(sum, element),
    ensures
        sum == added_in(before, place, added),
{
    match place {
        Some(element) => add(before, element),
        None => before,
    }
}

/// The list kept so far with a place read: the element added at its end unless it satisfies
/// `holds`; a gap is not kept.
pub open spec fn kept_in<T: Copy>(
    before: List<T>,
    place: Option<T>,
    holds: spec_fn(T) -> bool,
    limit: usize,
) -> List<T> {
    match place {
        Some(element) => if holds(element) {
            before
        } else {
            before.spec_with(element, limit)
        },
        None => before,
    }
}

/// The list kept so far with a place read, as code.
fn keep_in<T: Copy, F: Fn(T) -> bool>(
    before: List<T>,
    place: Option<T>,
    test: &F,
    Ghost(holds): Ghost<spec_fn(T) -> bool>,
    limit: usize,
) -> (kept: List<T>)
    requires
        forall|element: T| #[trigger] test.requires((element,)),
        forall|element: T, found: bool| test.ensures((element,), found) ==> found == holds(element),
    ensures
        kept == kept_in(before, place, holds, limit),
{
    match place {
        Some(element) => if test(element) {
            before
        } else {
            before.with(element, limit)
        },
        None => before,
    }
}

/// A place with its element replaced by what `by` gives of it when it satisfies `holds`: the
/// place as it is otherwise, a gap too.
pub open spec fn replaced_in<T>(
    place: Option<T>,
    holds: spec_fn(T) -> bool,
    by: spec_fn(T) -> T,
) -> Option<T> {
    match place {
        Some(element) => if holds(element) {
            Some(by(element))
        } else {
            place
        },
        None => place,
    }
}

/// A place with its element replaced when it satisfies the condition, as code.
fn replace_in<T: Copy, F: Fn(T) -> bool, G: Fn(T) -> T>(
    place: Option<T>,
    test: &F,
    Ghost(holds): Ghost<spec_fn(T) -> bool>,
    make: &G,
    Ghost(by): Ghost<spec_fn(T) -> T>,
) -> (replaced: Option<T>)
    requires
        forall|element: T| #[trigger] test.requires((element,)),
        forall|element: T, found: bool| test.ensures((element,), found) ==> found == holds(element),
        forall|element: T| #[trigger] make.requires((element,)),
        forall|element: T, made: T| make.ensures((element,), made) ==> made == by(element),
    ensures
        replaced == replaced_in(place, holds, by),
{
    match place {
        Some(element) => if test(element) {
            Some(make(element))
        } else {
            place
        },
        None => place,
    }
}

/// The elements of a list so far with a place read: its element pushed at the end, or nothing at
/// a gap.
pub open spec fn placed_after<T>(before: Seq<T>, place: Option<T>) -> Seq<T> {
    match place {
        Some(element) => before.push(element),
        None => before,
    }
}

/// What `make` gives of the element of a place, after what it gave of the places before, as code;
/// nothing at a gap.
fn give_in<T: Copy, U, F: Fn(T) -> U>(
    given: &mut Vec<U>,
    place: Option<T>,
    make: &F,
    Ghost(by): Ghost<spec_fn(T) -> U>,
    Ghost(before): Ghost<Seq<T>>,
)
    requires
        forall|element: T| #[trigger] make.requires((element,)),
        forall|element: T, made: U| make.ensures((element,), made) ==> made == by(element),
        old(given)@ == before.map_values(by),
    ensures
        final(given)@ == (placed_after(before, place)).map_values(by),
{
    match place {
        Some(element) => {
            let made = make(element);
            given.push(made);
            assert(given@ =~= (placed_after(before, place)).map_values(by));
        },
        None => {
            assert(placed_after(before, place) =~= before);
        },
    }
}

/// The fold of the elements so far with a place read: its element added by `add`, nothing at a
/// gap, as a sum adds it (`added_in`).
proof fn lemma_fold_placed<A, T>(
    before: Seq<T>,
    place: Option<T>,
    start: A,
    add: spec_fn(A, T) -> A,
)
    ensures
        (placed_after(before, place)).fold_left(start, add) == added_in(
            before.fold_left(start, add),
            place,
            add,
        ),
{
    let after = placed_after(before, place);
    match place {
        Some(element) => {
            assert(after.drop_last() =~= before);
            assert(after.last() == element);
        },
        None => {
            assert(after =~= before);
        },
    }
}

/// Whether each of `elements` satisfies `holds`: opaque, so that a walk of the places carries it
/// from one place to the next without Verus reading every element at each.
#[verifier::opaque]
spec fn every_element<T>(elements: Seq<T>, holds: spec_fn(T) -> bool) -> bool {
    forall|i: int| 0 <= i < elements.len() ==> holds(#[trigger] elements[i])
}

/// What `all` says of the places before `at`, with the place at `at` read: the elements read so
/// far are as many as the places, and each satisfies `holds`, exactly where every place so far
/// holds an element that does. A gap leaves the elements one short of the places for good.
proof fn lemma_all_placed<T>(
    before: Seq<T>,
    so_far: bool,
    place: Option<T>,
    at: nat,
    count: nat,
    holds: spec_fn(T) -> bool,
)
    requires
        before.len() <= at,
        before.len() <= count,
        so_far == (before.len() == (if at <= count {
            at
        } else {
            count
        }) && every_element(before, holds)),
    ensures
        ({
            let after = if count <= at {
                before
            } else {
                placed_after(before, place)
            };
            &&& after.len() <= at + 1
            &&& after.len() <= count
            &&& (so_far && (count <= at || holds_in(place, holds))) == (after.len() == (if at + 1
                <= count {
                at + 1
            } else {
                count
            }) && every_element(after, holds))
        }),
{
    reveal(every_element);
    if count > at {
        let after = placed_after(before, place);
        if let Some(element) = place {
            assert(after.len() == before.len() + 1);
            assert(after[before.len() as int] == element);
            let every_before = forall|i: int| 0 <= i < before.len() ==> holds(#[trigger] before[i]);
            let every_after = forall|i: int| 0 <= i < after.len() ==> holds(#[trigger] after[i]);
            if every_after {
                assert forall|i: int| 0 <= i < before.len() implies holds(#[trigger] before[i]) by {
                    assert(after[i] == before[i]);
                }
                assert(holds(after[before.len() as int]));
            }
            if every_before && holds(element) {
                assert forall|i: int| 0 <= i < after.len() implies holds(#[trigger] after[i]) by {
                    if i < before.len() {
                        assert(after[i] == before[i]);
                    }
                }
            }
            assert(every_after == (every_before && holds(element)));
        } else {
            assert(after =~= before);
        }
    }
}

impl<T: Copy> List<T> {
    /// The list that holds nothing.
    pub const EMPTY: List<T> = List {
        at0: None,
        at1: None,
        at2: None,
        at3: None,
        at4: None,
        at5: None,
        at6: None,
        at7: None,
        at8: None,
        at9: None,
        at10: None,
        at11: None,
        at12: None,
        at13: None,
        at14: None,
        at15: None,
        at16: None,
        at17: None,
        at18: None,
        at19: None,
        at20: None,
        at21: None,
        at22: None,
        at23: None,
        at24: None,
        at25: None,
        at26: None,
        at27: None,
        at28: None,
        at29: None,
        at30: None,
        at31: None,
        len: 0,
    };

    /// How many elements a domain whose bound is `limit` reads in the list, a measure: its
    /// length, and never more than `limit` or `CAPACITY`. A list made with `with` holds no more;
    /// one made by hand in a plain crate, longer, is read as its first `limit` places.
    pub open spec fn spec_count(self, limit: usize) -> nat {
        if self.len <= limit && self.len <= CAPACITY {
            self.len as nat
        } else if limit <= CAPACITY {
            limit as nat
        } else {
            CAPACITY as nat
        }
    }

    /// How many elements the list holds for a bound, as code: what the code of the other
    /// operations reads up to.
    fn counted(self, limit: usize) -> (count: usize)
        ensures
            count as nat == self.spec_count(limit),
    {
        if self.len <= limit && self.len <= CAPACITY {
            self.len
        } else if limit <= CAPACITY {
            limit
        } else {
            CAPACITY
        }
    }

    /// Every list holds at most its bound, whatever made it: a domain's invariant may say so of a
    /// list a command carries, and it holds.
    pub proof fn lemma_at_most(self, limit: usize)
        ensures
            self.spec_count(limit) <= limit,
            self.spec_count(limit) <= CAPACITY,
    {
    }

    /// The list `with` makes of `elements`, first to last, from the empty list: what example data
    /// writes as `Lines([a, b])`.
    pub open spec fn spec_of(elements: Seq<T>, limit: usize) -> List<T> {
        elements.fold_left(List::EMPTY, |list: List<T>, element: T| list.spec_with(element, limit))
    }

    /// The list of `elements`, first to last, or `None` when they are more than `limit` or
    /// `CAPACITY`: the application refuses a list longer than its bound where it arrives, as
    /// `Text::new` refuses a long text, and no element is lost.
    pub fn new(elements: &[T], limit: usize) -> (list: Option<List<T>>)
        ensures
            match list {
                Some(list) => elements@.len() <= limit && elements@.len() <= CAPACITY && list
                    == List::spec_of(elements@, limit) && list.spec_count(limit) == elements@.len(),
                None => elements@.len() > limit || elements@.len() > CAPACITY,
            },
    {
        broadcast use List::lemma_with_one_more;

        let count = elements.len();
        if count > limit || count > CAPACITY {
            return None;
        }
        let mut list = List::EMPTY;
        let mut at: usize = 0;
        while at < count
            invariant
                at <= count,
                count == elements@.len(),
                count <= limit,
                count <= CAPACITY,
                list.len == at,
                list == List::spec_of(elements@.take(at as int), limit),
            decreases count - at,
        {
            let element = elements[at];
            proof {
                let before = elements@.take(at as int);
                let after = elements@.take(at + 1);
                assert(after.drop_last() =~= before);
                assert(after.last() == element);
            }
            list = list.with(element, limit);
            at += 1;
        }
        proof {
            assert(elements@.take(count as int) =~= elements@);
        }
        Some(list)
    }

    /// Whether the list holds nothing.
    pub open spec fn spec_is_empty(self, limit: usize) -> bool {
        self.spec_count(limit) == 0
    }

    /// Whether the list holds nothing, as code.
    pub fn is_empty(self, limit: usize) -> (empty: bool)
        ensures
            empty == self.spec_is_empty(limit),
    {
        self.counted(limit) == 0
    }

    /// Whether the list holds `limit` elements: for a domain's bound, whether it is full.
    pub open spec fn spec_is_full(self, limit: usize) -> bool {
        self.spec_count(limit) >= limit
    }

    /// Whether the list holds `limit` elements, as code.
    pub fn is_full(self, limit: usize) -> (full: bool)
        ensures
            full == self.spec_is_full(limit),
    {
        self.counted(limit) >= limit
    }

    /// The list with `element` added at its end; the list as it is when it holds `limit`
    /// elements, or `CAPACITY`. A decision that must not lose the element asks `spec_is_full`
    /// first.
    pub open spec fn spec_with(self, element: T, limit: usize) -> List<T> {
        if self.len >= limit {
            self
        } else if self.len == 0 {
            List { at0: Some(element), len: 1, ..self }
        } else if self.len == 1 {
            List { at1: Some(element), len: 2, ..self }
        } else if self.len == 2 {
            List { at2: Some(element), len: 3, ..self }
        } else if self.len == 3 {
            List { at3: Some(element), len: 4, ..self }
        } else if self.len == 4 {
            List { at4: Some(element), len: 5, ..self }
        } else if self.len == 5 {
            List { at5: Some(element), len: 6, ..self }
        } else if self.len == 6 {
            List { at6: Some(element), len: 7, ..self }
        } else if self.len == 7 {
            List { at7: Some(element), len: 8, ..self }
        } else if self.len == 8 {
            List { at8: Some(element), len: 9, ..self }
        } else if self.len == 9 {
            List { at9: Some(element), len: 10, ..self }
        } else if self.len == 10 {
            List { at10: Some(element), len: 11, ..self }
        } else if self.len == 11 {
            List { at11: Some(element), len: 12, ..self }
        } else if self.len == 12 {
            List { at12: Some(element), len: 13, ..self }
        } else if self.len == 13 {
            List { at13: Some(element), len: 14, ..self }
        } else if self.len == 14 {
            List { at14: Some(element), len: 15, ..self }
        } else if self.len == 15 {
            List { at15: Some(element), len: 16, ..self }
        } else if self.len == 16 {
            List { at16: Some(element), len: 17, ..self }
        } else if self.len == 17 {
            List { at17: Some(element), len: 18, ..self }
        } else if self.len == 18 {
            List { at18: Some(element), len: 19, ..self }
        } else if self.len == 19 {
            List { at19: Some(element), len: 20, ..self }
        } else if self.len == 20 {
            List { at20: Some(element), len: 21, ..self }
        } else if self.len == 21 {
            List { at21: Some(element), len: 22, ..self }
        } else if self.len == 22 {
            List { at22: Some(element), len: 23, ..self }
        } else if self.len == 23 {
            List { at23: Some(element), len: 24, ..self }
        } else if self.len == 24 {
            List { at24: Some(element), len: 25, ..self }
        } else if self.len == 25 {
            List { at25: Some(element), len: 26, ..self }
        } else if self.len == 26 {
            List { at26: Some(element), len: 27, ..self }
        } else if self.len == 27 {
            List { at27: Some(element), len: 28, ..self }
        } else if self.len == 28 {
            List { at28: Some(element), len: 29, ..self }
        } else if self.len == 29 {
            List { at29: Some(element), len: 30, ..self }
        } else if self.len == 30 {
            List { at30: Some(element), len: 31, ..self }
        } else if self.len == 31 {
            List { at31: Some(element), len: 32, ..self }
        } else {
            self
        }
    }

    /// The list with `element` added at its end, as code.
    pub fn with(self, element: T, limit: usize) -> (after: List<T>)
        ensures
            after == self.spec_with(element, limit),
    {
        if self.len >= limit || self.len >= CAPACITY {
            return self;
        }
        let mut after = self;
        after.len = self.len + 1;
        if self.len == 0 {
            after.at0 = Some(element);
        } else if self.len == 1 {
            after.at1 = Some(element);
        } else if self.len == 2 {
            after.at2 = Some(element);
        } else if self.len == 3 {
            after.at3 = Some(element);
        } else if self.len == 4 {
            after.at4 = Some(element);
        } else if self.len == 5 {
            after.at5 = Some(element);
        } else if self.len == 6 {
            after.at6 = Some(element);
        } else if self.len == 7 {
            after.at7 = Some(element);
        } else if self.len == 8 {
            after.at8 = Some(element);
        } else if self.len == 9 {
            after.at9 = Some(element);
        } else if self.len == 10 {
            after.at10 = Some(element);
        } else if self.len == 11 {
            after.at11 = Some(element);
        } else if self.len == 12 {
            after.at12 = Some(element);
        } else if self.len == 13 {
            after.at13 = Some(element);
        } else if self.len == 14 {
            after.at14 = Some(element);
        } else if self.len == 15 {
            after.at15 = Some(element);
        } else if self.len == 16 {
            after.at16 = Some(element);
        } else if self.len == 17 {
            after.at17 = Some(element);
        } else if self.len == 18 {
            after.at18 = Some(element);
        } else if self.len == 19 {
            after.at19 = Some(element);
        } else if self.len == 20 {
            after.at20 = Some(element);
        } else if self.len == 21 {
            after.at21 = Some(element);
        } else if self.len == 22 {
            after.at22 = Some(element);
        } else if self.len == 23 {
            after.at23 = Some(element);
        } else if self.len == 24 {
            after.at24 = Some(element);
        } else if self.len == 25 {
            after.at25 = Some(element);
        } else if self.len == 26 {
            after.at26 = Some(element);
        } else if self.len == 27 {
            after.at27 = Some(element);
        } else if self.len == 28 {
            after.at28 = Some(element);
        } else if self.len == 29 {
            after.at29 = Some(element);
        } else if self.len == 30 {
            after.at30 = Some(element);
        } else if self.len == 31 {
            after.at31 = Some(element);
        }
        after
    }

    /// Whether every element satisfies `holds`.
    pub open spec fn spec_all(self, holds: spec_fn(T) -> bool, limit: usize) -> bool {
        (self.spec_count(limit) <= 0 || holds_in(self.at0, holds)) && (self.spec_count(limit) <= 1
            || holds_in(self.at1, holds)) && (self.spec_count(limit) <= 2 || holds_in(
            self.at2,
            holds,
        )) && (self.spec_count(limit) <= 3 || holds_in(self.at3, holds)) && (self.spec_count(limit)
            <= 4 || holds_in(self.at4, holds)) && (self.spec_count(limit) <= 5 || holds_in(
            self.at5,
            holds,
        )) && (self.spec_count(limit) <= 6 || holds_in(self.at6, holds)) && (self.spec_count(limit)
            <= 7 || holds_in(self.at7, holds)) && (self.spec_count(limit) <= 8 || holds_in(
            self.at8,
            holds,
        )) && (self.spec_count(limit) <= 9 || holds_in(self.at9, holds)) && (self.spec_count(limit)
            <= 10 || holds_in(self.at10, holds)) && (self.spec_count(limit) <= 11 || holds_in(
            self.at11,
            holds,
        )) && (self.spec_count(limit) <= 12 || holds_in(self.at12, holds)) && (self.spec_count(
            limit,
        ) <= 13 || holds_in(self.at13, holds)) && (self.spec_count(limit) <= 14 || holds_in(
            self.at14,
            holds,
        )) && (self.spec_count(limit) <= 15 || holds_in(self.at15, holds)) && (self.spec_count(
            limit,
        ) <= 16 || holds_in(self.at16, holds)) && (self.spec_count(limit) <= 17 || holds_in(
            self.at17,
            holds,
        )) && (self.spec_count(limit) <= 18 || holds_in(self.at18, holds)) && (self.spec_count(
            limit,
        ) <= 19 || holds_in(self.at19, holds)) && (self.spec_count(limit) <= 20 || holds_in(
            self.at20,
            holds,
        )) && (self.spec_count(limit) <= 21 || holds_in(self.at21, holds)) && (self.spec_count(
            limit,
        ) <= 22 || holds_in(self.at22, holds)) && (self.spec_count(limit) <= 23 || holds_in(
            self.at23,
            holds,
        )) && (self.spec_count(limit) <= 24 || holds_in(self.at24, holds)) && (self.spec_count(
            limit,
        ) <= 25 || holds_in(self.at25, holds)) && (self.spec_count(limit) <= 26 || holds_in(
            self.at26,
            holds,
        )) && (self.spec_count(limit) <= 27 || holds_in(self.at27, holds)) && (self.spec_count(
            limit,
        ) <= 28 || holds_in(self.at28, holds)) && (self.spec_count(limit) <= 29 || holds_in(
            self.at29,
            holds,
        )) && (self.spec_count(limit) <= 30 || holds_in(self.at30, holds)) && (self.spec_count(
            limit,
        ) <= 31 || holds_in(self.at31, holds))
    }

    /// Whether every element satisfies a condition, as code: `test` is the condition as code and
    /// `holds` as a formula, which the caller proves they agree.
    pub fn all<F: Fn(T) -> bool>(
        self,
        test: F,
        Ghost(holds): Ghost<spec_fn(T) -> bool>,
        limit: usize,
    ) -> (all: bool)
        requires
            forall|element: T| #[trigger] test.requires((element,)),
            forall|element: T, found: bool|
                test.ensures((element,), found) ==> found == holds(element),
        ensures
            all == self.spec_all(holds, limit),
    {
        let count = self.counted(limit);
        if count > 0 && !test_in(self.at0, &test, Ghost(holds)) {
            return false;
        }
        if count > 1 && !test_in(self.at1, &test, Ghost(holds)) {
            return false;
        }
        if count > 2 && !test_in(self.at2, &test, Ghost(holds)) {
            return false;
        }
        if count > 3 && !test_in(self.at3, &test, Ghost(holds)) {
            return false;
        }
        if count > 4 && !test_in(self.at4, &test, Ghost(holds)) {
            return false;
        }
        if count > 5 && !test_in(self.at5, &test, Ghost(holds)) {
            return false;
        }
        if count > 6 && !test_in(self.at6, &test, Ghost(holds)) {
            return false;
        }
        if count > 7 && !test_in(self.at7, &test, Ghost(holds)) {
            return false;
        }
        if count > 8 && !test_in(self.at8, &test, Ghost(holds)) {
            return false;
        }
        if count > 9 && !test_in(self.at9, &test, Ghost(holds)) {
            return false;
        }
        if count > 10 && !test_in(self.at10, &test, Ghost(holds)) {
            return false;
        }
        if count > 11 && !test_in(self.at11, &test, Ghost(holds)) {
            return false;
        }
        if count > 12 && !test_in(self.at12, &test, Ghost(holds)) {
            return false;
        }
        if count > 13 && !test_in(self.at13, &test, Ghost(holds)) {
            return false;
        }
        if count > 14 && !test_in(self.at14, &test, Ghost(holds)) {
            return false;
        }
        if count > 15 && !test_in(self.at15, &test, Ghost(holds)) {
            return false;
        }
        if count > 16 && !test_in(self.at16, &test, Ghost(holds)) {
            return false;
        }
        if count > 17 && !test_in(self.at17, &test, Ghost(holds)) {
            return false;
        }
        if count > 18 && !test_in(self.at18, &test, Ghost(holds)) {
            return false;
        }
        if count > 19 && !test_in(self.at19, &test, Ghost(holds)) {
            return false;
        }
        if count > 20 && !test_in(self.at20, &test, Ghost(holds)) {
            return false;
        }
        if count > 21 && !test_in(self.at21, &test, Ghost(holds)) {
            return false;
        }
        if count > 22 && !test_in(self.at22, &test, Ghost(holds)) {
            return false;
        }
        if count > 23 && !test_in(self.at23, &test, Ghost(holds)) {
            return false;
        }
        if count > 24 && !test_in(self.at24, &test, Ghost(holds)) {
            return false;
        }
        if count > 25 && !test_in(self.at25, &test, Ghost(holds)) {
            return false;
        }
        if count > 26 && !test_in(self.at26, &test, Ghost(holds)) {
            return false;
        }
        if count > 27 && !test_in(self.at27, &test, Ghost(holds)) {
            return false;
        }
        if count > 28 && !test_in(self.at28, &test, Ghost(holds)) {
            return false;
        }
        if count > 29 && !test_in(self.at29, &test, Ghost(holds)) {
            return false;
        }
        if count > 30 && !test_in(self.at30, &test, Ghost(holds)) {
            return false;
        }
        if count > 31 && !test_in(self.at31, &test, Ghost(holds)) {
            return false;
        }
        true
    }

    /// Whether some element satisfies `holds`.
    pub open spec fn spec_any(self, holds: spec_fn(T) -> bool, limit: usize) -> bool {
        (self.spec_count(limit) > 0 && found_in(self.at0, holds)) || (self.spec_count(limit) > 1
            && found_in(self.at1, holds)) || (self.spec_count(limit) > 2 && found_in(
            self.at2,
            holds,
        )) || (self.spec_count(limit) > 3 && found_in(self.at3, holds)) || (self.spec_count(limit)
            > 4 && found_in(self.at4, holds)) || (self.spec_count(limit) > 5 && found_in(
            self.at5,
            holds,
        )) || (self.spec_count(limit) > 6 && found_in(self.at6, holds)) || (self.spec_count(limit)
            > 7 && found_in(self.at7, holds)) || (self.spec_count(limit) > 8 && found_in(
            self.at8,
            holds,
        )) || (self.spec_count(limit) > 9 && found_in(self.at9, holds)) || (self.spec_count(limit)
            > 10 && found_in(self.at10, holds)) || (self.spec_count(limit) > 11 && found_in(
            self.at11,
            holds,
        )) || (self.spec_count(limit) > 12 && found_in(self.at12, holds)) || (self.spec_count(limit)
            > 13 && found_in(self.at13, holds)) || (self.spec_count(limit) > 14 && found_in(
            self.at14,
            holds,
        )) || (self.spec_count(limit) > 15 && found_in(self.at15, holds)) || (self.spec_count(limit)
            > 16 && found_in(self.at16, holds)) || (self.spec_count(limit) > 17 && found_in(
            self.at17,
            holds,
        )) || (self.spec_count(limit) > 18 && found_in(self.at18, holds)) || (self.spec_count(limit)
            > 19 && found_in(self.at19, holds)) || (self.spec_count(limit) > 20 && found_in(
            self.at20,
            holds,
        )) || (self.spec_count(limit) > 21 && found_in(self.at21, holds)) || (self.spec_count(limit)
            > 22 && found_in(self.at22, holds)) || (self.spec_count(limit) > 23 && found_in(
            self.at23,
            holds,
        )) || (self.spec_count(limit) > 24 && found_in(self.at24, holds)) || (self.spec_count(limit)
            > 25 && found_in(self.at25, holds)) || (self.spec_count(limit) > 26 && found_in(
            self.at26,
            holds,
        )) || (self.spec_count(limit) > 27 && found_in(self.at27, holds)) || (self.spec_count(limit)
            > 28 && found_in(self.at28, holds)) || (self.spec_count(limit) > 29 && found_in(
            self.at29,
            holds,
        )) || (self.spec_count(limit) > 30 && found_in(self.at30, holds)) || (self.spec_count(limit)
            > 31 && found_in(self.at31, holds))
    }

    /// Whether some element satisfies a condition, as code: `test` is the condition as code and
    /// `holds` as a formula, which the caller proves they agree.
    pub fn any<F: Fn(T) -> bool>(
        self,
        test: F,
        Ghost(holds): Ghost<spec_fn(T) -> bool>,
        limit: usize,
    ) -> (any: bool)
        requires
            forall|element: T| #[trigger] test.requires((element,)),
            forall|element: T, found: bool|
                test.ensures((element,), found) ==> found == holds(element),
        ensures
            any == self.spec_any(holds, limit),
    {
        let count = self.counted(limit);
        if count > 0 && find_in(self.at0, &test, Ghost(holds)) {
            return true;
        }
        if count > 1 && find_in(self.at1, &test, Ghost(holds)) {
            return true;
        }
        if count > 2 && find_in(self.at2, &test, Ghost(holds)) {
            return true;
        }
        if count > 3 && find_in(self.at3, &test, Ghost(holds)) {
            return true;
        }
        if count > 4 && find_in(self.at4, &test, Ghost(holds)) {
            return true;
        }
        if count > 5 && find_in(self.at5, &test, Ghost(holds)) {
            return true;
        }
        if count > 6 && find_in(self.at6, &test, Ghost(holds)) {
            return true;
        }
        if count > 7 && find_in(self.at7, &test, Ghost(holds)) {
            return true;
        }
        if count > 8 && find_in(self.at8, &test, Ghost(holds)) {
            return true;
        }
        if count > 9 && find_in(self.at9, &test, Ghost(holds)) {
            return true;
        }
        if count > 10 && find_in(self.at10, &test, Ghost(holds)) {
            return true;
        }
        if count > 11 && find_in(self.at11, &test, Ghost(holds)) {
            return true;
        }
        if count > 12 && find_in(self.at12, &test, Ghost(holds)) {
            return true;
        }
        if count > 13 && find_in(self.at13, &test, Ghost(holds)) {
            return true;
        }
        if count > 14 && find_in(self.at14, &test, Ghost(holds)) {
            return true;
        }
        if count > 15 && find_in(self.at15, &test, Ghost(holds)) {
            return true;
        }
        if count > 16 && find_in(self.at16, &test, Ghost(holds)) {
            return true;
        }
        if count > 17 && find_in(self.at17, &test, Ghost(holds)) {
            return true;
        }
        if count > 18 && find_in(self.at18, &test, Ghost(holds)) {
            return true;
        }
        if count > 19 && find_in(self.at19, &test, Ghost(holds)) {
            return true;
        }
        if count > 20 && find_in(self.at20, &test, Ghost(holds)) {
            return true;
        }
        if count > 21 && find_in(self.at21, &test, Ghost(holds)) {
            return true;
        }
        if count > 22 && find_in(self.at22, &test, Ghost(holds)) {
            return true;
        }
        if count > 23 && find_in(self.at23, &test, Ghost(holds)) {
            return true;
        }
        if count > 24 && find_in(self.at24, &test, Ghost(holds)) {
            return true;
        }
        if count > 25 && find_in(self.at25, &test, Ghost(holds)) {
            return true;
        }
        if count > 26 && find_in(self.at26, &test, Ghost(holds)) {
            return true;
        }
        if count > 27 && find_in(self.at27, &test, Ghost(holds)) {
            return true;
        }
        if count > 28 && find_in(self.at28, &test, Ghost(holds)) {
            return true;
        }
        if count > 29 && find_in(self.at29, &test, Ghost(holds)) {
            return true;
        }
        if count > 30 && find_in(self.at30, &test, Ghost(holds)) {
            return true;
        }
        if count > 31 && find_in(self.at31, &test, Ghost(holds)) {
            return true;
        }
        false
    }

    /// The first element that satisfies `holds`, or `otherwise` where none does: what a domain
    /// reads of one element, found by a condition, as `without` and `replacing` find theirs. Where
    /// several satisfy it, the first; where none does, what the domain writes.
    pub open spec fn spec_first(self, holds: spec_fn(T) -> bool, otherwise: T, limit: usize) -> T {
        let count = self.spec_count(limit);
        let from31 = if count > 31 {
            first_in(self.at31, holds, otherwise)
        } else {
            otherwise
        };
        let from30 = if count > 30 {
            first_in(self.at30, holds, from31)
        } else {
            otherwise
        };
        let from29 = if count > 29 {
            first_in(self.at29, holds, from30)
        } else {
            otherwise
        };
        let from28 = if count > 28 {
            first_in(self.at28, holds, from29)
        } else {
            otherwise
        };
        let from27 = if count > 27 {
            first_in(self.at27, holds, from28)
        } else {
            otherwise
        };
        let from26 = if count > 26 {
            first_in(self.at26, holds, from27)
        } else {
            otherwise
        };
        let from25 = if count > 25 {
            first_in(self.at25, holds, from26)
        } else {
            otherwise
        };
        let from24 = if count > 24 {
            first_in(self.at24, holds, from25)
        } else {
            otherwise
        };
        let from23 = if count > 23 {
            first_in(self.at23, holds, from24)
        } else {
            otherwise
        };
        let from22 = if count > 22 {
            first_in(self.at22, holds, from23)
        } else {
            otherwise
        };
        let from21 = if count > 21 {
            first_in(self.at21, holds, from22)
        } else {
            otherwise
        };
        let from20 = if count > 20 {
            first_in(self.at20, holds, from21)
        } else {
            otherwise
        };
        let from19 = if count > 19 {
            first_in(self.at19, holds, from20)
        } else {
            otherwise
        };
        let from18 = if count > 18 {
            first_in(self.at18, holds, from19)
        } else {
            otherwise
        };
        let from17 = if count > 17 {
            first_in(self.at17, holds, from18)
        } else {
            otherwise
        };
        let from16 = if count > 16 {
            first_in(self.at16, holds, from17)
        } else {
            otherwise
        };
        let from15 = if count > 15 {
            first_in(self.at15, holds, from16)
        } else {
            otherwise
        };
        let from14 = if count > 14 {
            first_in(self.at14, holds, from15)
        } else {
            otherwise
        };
        let from13 = if count > 13 {
            first_in(self.at13, holds, from14)
        } else {
            otherwise
        };
        let from12 = if count > 12 {
            first_in(self.at12, holds, from13)
        } else {
            otherwise
        };
        let from11 = if count > 11 {
            first_in(self.at11, holds, from12)
        } else {
            otherwise
        };
        let from10 = if count > 10 {
            first_in(self.at10, holds, from11)
        } else {
            otherwise
        };
        let from9 = if count > 9 {
            first_in(self.at9, holds, from10)
        } else {
            otherwise
        };
        let from8 = if count > 8 {
            first_in(self.at8, holds, from9)
        } else {
            otherwise
        };
        let from7 = if count > 7 {
            first_in(self.at7, holds, from8)
        } else {
            otherwise
        };
        let from6 = if count > 6 {
            first_in(self.at6, holds, from7)
        } else {
            otherwise
        };
        let from5 = if count > 5 {
            first_in(self.at5, holds, from6)
        } else {
            otherwise
        };
        let from4 = if count > 4 {
            first_in(self.at4, holds, from5)
        } else {
            otherwise
        };
        let from3 = if count > 3 {
            first_in(self.at3, holds, from4)
        } else {
            otherwise
        };
        let from2 = if count > 2 {
            first_in(self.at2, holds, from3)
        } else {
            otherwise
        };
        let from1 = if count > 1 {
            first_in(self.at1, holds, from2)
        } else {
            otherwise
        };
        let from0 = if count > 0 {
            first_in(self.at0, holds, from1)
        } else {
            otherwise
        };
        from0
    }

    /// The first element that satisfies a condition, or `otherwise`, as code: `test` is the
    /// condition as code and `holds` as a formula, which the caller proves they agree.
    pub fn first<F: Fn(T) -> bool>(
        self,
        test: F,
        Ghost(holds): Ghost<spec_fn(T) -> bool>,
        otherwise: T,
        limit: usize,
    ) -> (first: T)
        requires
            forall|element: T| #[trigger] test.requires((element,)),
            forall|element: T, found: bool|
                test.ensures((element,), found) ==> found == holds(element),
        ensures
            first == self.spec_first(holds, otherwise, limit),
    {
        let count = self.counted(limit);
        if count > 0 && find_in(self.at0, &test, Ghost(holds)) {
            return self.at0.unwrap();
        }
        if count > 1 && find_in(self.at1, &test, Ghost(holds)) {
            return self.at1.unwrap();
        }
        if count > 2 && find_in(self.at2, &test, Ghost(holds)) {
            return self.at2.unwrap();
        }
        if count > 3 && find_in(self.at3, &test, Ghost(holds)) {
            return self.at3.unwrap();
        }
        if count > 4 && find_in(self.at4, &test, Ghost(holds)) {
            return self.at4.unwrap();
        }
        if count > 5 && find_in(self.at5, &test, Ghost(holds)) {
            return self.at5.unwrap();
        }
        if count > 6 && find_in(self.at6, &test, Ghost(holds)) {
            return self.at6.unwrap();
        }
        if count > 7 && find_in(self.at7, &test, Ghost(holds)) {
            return self.at7.unwrap();
        }
        if count > 8 && find_in(self.at8, &test, Ghost(holds)) {
            return self.at8.unwrap();
        }
        if count > 9 && find_in(self.at9, &test, Ghost(holds)) {
            return self.at9.unwrap();
        }
        if count > 10 && find_in(self.at10, &test, Ghost(holds)) {
            return self.at10.unwrap();
        }
        if count > 11 && find_in(self.at11, &test, Ghost(holds)) {
            return self.at11.unwrap();
        }
        if count > 12 && find_in(self.at12, &test, Ghost(holds)) {
            return self.at12.unwrap();
        }
        if count > 13 && find_in(self.at13, &test, Ghost(holds)) {
            return self.at13.unwrap();
        }
        if count > 14 && find_in(self.at14, &test, Ghost(holds)) {
            return self.at14.unwrap();
        }
        if count > 15 && find_in(self.at15, &test, Ghost(holds)) {
            return self.at15.unwrap();
        }
        if count > 16 && find_in(self.at16, &test, Ghost(holds)) {
            return self.at16.unwrap();
        }
        if count > 17 && find_in(self.at17, &test, Ghost(holds)) {
            return self.at17.unwrap();
        }
        if count > 18 && find_in(self.at18, &test, Ghost(holds)) {
            return self.at18.unwrap();
        }
        if count > 19 && find_in(self.at19, &test, Ghost(holds)) {
            return self.at19.unwrap();
        }
        if count > 20 && find_in(self.at20, &test, Ghost(holds)) {
            return self.at20.unwrap();
        }
        if count > 21 && find_in(self.at21, &test, Ghost(holds)) {
            return self.at21.unwrap();
        }
        if count > 22 && find_in(self.at22, &test, Ghost(holds)) {
            return self.at22.unwrap();
        }
        if count > 23 && find_in(self.at23, &test, Ghost(holds)) {
            return self.at23.unwrap();
        }
        if count > 24 && find_in(self.at24, &test, Ghost(holds)) {
            return self.at24.unwrap();
        }
        if count > 25 && find_in(self.at25, &test, Ghost(holds)) {
            return self.at25.unwrap();
        }
        if count > 26 && find_in(self.at26, &test, Ghost(holds)) {
            return self.at26.unwrap();
        }
        if count > 27 && find_in(self.at27, &test, Ghost(holds)) {
            return self.at27.unwrap();
        }
        if count > 28 && find_in(self.at28, &test, Ghost(holds)) {
            return self.at28.unwrap();
        }
        if count > 29 && find_in(self.at29, &test, Ghost(holds)) {
            return self.at29.unwrap();
        }
        if count > 30 && find_in(self.at30, &test, Ghost(holds)) {
            return self.at30.unwrap();
        }
        if count > 31 && find_in(self.at31, &test, Ghost(holds)) {
            return self.at31.unwrap();
        }
        otherwise
    }

    /// The elements summed from `start`, first to last, each added by `add`: a total, in the
    /// value and by the operation the domain chooses, which says what happens at its bound.
    pub open spec fn spec_sum<A>(self, start: A, add: spec_fn(A, T) -> A, limit: usize) -> A {
        let sum0 = start;
        let sum1 = if self.spec_count(limit) <= 0 {
            sum0
        } else {
            added_in(sum0, self.at0, add)
        };
        let sum2 = if self.spec_count(limit) <= 1 {
            sum1
        } else {
            added_in(sum1, self.at1, add)
        };
        let sum3 = if self.spec_count(limit) <= 2 {
            sum2
        } else {
            added_in(sum2, self.at2, add)
        };
        let sum4 = if self.spec_count(limit) <= 3 {
            sum3
        } else {
            added_in(sum3, self.at3, add)
        };
        let sum5 = if self.spec_count(limit) <= 4 {
            sum4
        } else {
            added_in(sum4, self.at4, add)
        };
        let sum6 = if self.spec_count(limit) <= 5 {
            sum5
        } else {
            added_in(sum5, self.at5, add)
        };
        let sum7 = if self.spec_count(limit) <= 6 {
            sum6
        } else {
            added_in(sum6, self.at6, add)
        };
        let sum8 = if self.spec_count(limit) <= 7 {
            sum7
        } else {
            added_in(sum7, self.at7, add)
        };
        let sum9 = if self.spec_count(limit) <= 8 {
            sum8
        } else {
            added_in(sum8, self.at8, add)
        };
        let sum10 = if self.spec_count(limit) <= 9 {
            sum9
        } else {
            added_in(sum9, self.at9, add)
        };
        let sum11 = if self.spec_count(limit) <= 10 {
            sum10
        } else {
            added_in(sum10, self.at10, add)
        };
        let sum12 = if self.spec_count(limit) <= 11 {
            sum11
        } else {
            added_in(sum11, self.at11, add)
        };
        let sum13 = if self.spec_count(limit) <= 12 {
            sum12
        } else {
            added_in(sum12, self.at12, add)
        };
        let sum14 = if self.spec_count(limit) <= 13 {
            sum13
        } else {
            added_in(sum13, self.at13, add)
        };
        let sum15 = if self.spec_count(limit) <= 14 {
            sum14
        } else {
            added_in(sum14, self.at14, add)
        };
        let sum16 = if self.spec_count(limit) <= 15 {
            sum15
        } else {
            added_in(sum15, self.at15, add)
        };
        let sum17 = if self.spec_count(limit) <= 16 {
            sum16
        } else {
            added_in(sum16, self.at16, add)
        };
        let sum18 = if self.spec_count(limit) <= 17 {
            sum17
        } else {
            added_in(sum17, self.at17, add)
        };
        let sum19 = if self.spec_count(limit) <= 18 {
            sum18
        } else {
            added_in(sum18, self.at18, add)
        };
        let sum20 = if self.spec_count(limit) <= 19 {
            sum19
        } else {
            added_in(sum19, self.at19, add)
        };
        let sum21 = if self.spec_count(limit) <= 20 {
            sum20
        } else {
            added_in(sum20, self.at20, add)
        };
        let sum22 = if self.spec_count(limit) <= 21 {
            sum21
        } else {
            added_in(sum21, self.at21, add)
        };
        let sum23 = if self.spec_count(limit) <= 22 {
            sum22
        } else {
            added_in(sum22, self.at22, add)
        };
        let sum24 = if self.spec_count(limit) <= 23 {
            sum23
        } else {
            added_in(sum23, self.at23, add)
        };
        let sum25 = if self.spec_count(limit) <= 24 {
            sum24
        } else {
            added_in(sum24, self.at24, add)
        };
        let sum26 = if self.spec_count(limit) <= 25 {
            sum25
        } else {
            added_in(sum25, self.at25, add)
        };
        let sum27 = if self.spec_count(limit) <= 26 {
            sum26
        } else {
            added_in(sum26, self.at26, add)
        };
        let sum28 = if self.spec_count(limit) <= 27 {
            sum27
        } else {
            added_in(sum27, self.at27, add)
        };
        let sum29 = if self.spec_count(limit) <= 28 {
            sum28
        } else {
            added_in(sum28, self.at28, add)
        };
        let sum30 = if self.spec_count(limit) <= 29 {
            sum29
        } else {
            added_in(sum29, self.at29, add)
        };
        let sum31 = if self.spec_count(limit) <= 30 {
            sum30
        } else {
            added_in(sum30, self.at30, add)
        };
        let sum32 = if self.spec_count(limit) <= 31 {
            sum31
        } else {
            added_in(sum31, self.at31, add)
        };
        sum32
    }

    /// The elements summed from `start`, as code: `add` is the step as code and `added` as a
    /// formula, which the caller proves they agree.
    pub fn sum<A, F: Fn(A, T) -> A>(
        self,
        start: A,
        add: F,
        Ghost(added): Ghost<spec_fn(A, T) -> A>,
        limit: usize,
    ) -> (sum: A)
        requires
            forall|sum: A, element: T| #[trigger] add.requires((sum, element)),
            forall|sum: A, element: T, out: A|
                add.ensures((sum, element), out) ==> out == added(sum, element),
        ensures
            sum == self.spec_sum(start, added, limit),
    {
        let count = self.counted(limit);
        let sum0 = start;
        let sum1 = if count == 0 {
            sum0
        } else {
            add_in(sum0, self.at0, &add, Ghost(added))
        };
        let sum2 = if count <= 1 {
            sum1
        } else {
            add_in(sum1, self.at1, &add, Ghost(added))
        };
        let sum3 = if count <= 2 {
            sum2
        } else {
            add_in(sum2, self.at2, &add, Ghost(added))
        };
        let sum4 = if count <= 3 {
            sum3
        } else {
            add_in(sum3, self.at3, &add, Ghost(added))
        };
        let sum5 = if count <= 4 {
            sum4
        } else {
            add_in(sum4, self.at4, &add, Ghost(added))
        };
        let sum6 = if count <= 5 {
            sum5
        } else {
            add_in(sum5, self.at5, &add, Ghost(added))
        };
        let sum7 = if count <= 6 {
            sum6
        } else {
            add_in(sum6, self.at6, &add, Ghost(added))
        };
        let sum8 = if count <= 7 {
            sum7
        } else {
            add_in(sum7, self.at7, &add, Ghost(added))
        };
        let sum9 = if count <= 8 {
            sum8
        } else {
            add_in(sum8, self.at8, &add, Ghost(added))
        };
        let sum10 = if count <= 9 {
            sum9
        } else {
            add_in(sum9, self.at9, &add, Ghost(added))
        };
        let sum11 = if count <= 10 {
            sum10
        } else {
            add_in(sum10, self.at10, &add, Ghost(added))
        };
        let sum12 = if count <= 11 {
            sum11
        } else {
            add_in(sum11, self.at11, &add, Ghost(added))
        };
        let sum13 = if count <= 12 {
            sum12
        } else {
            add_in(sum12, self.at12, &add, Ghost(added))
        };
        let sum14 = if count <= 13 {
            sum13
        } else {
            add_in(sum13, self.at13, &add, Ghost(added))
        };
        let sum15 = if count <= 14 {
            sum14
        } else {
            add_in(sum14, self.at14, &add, Ghost(added))
        };
        let sum16 = if count <= 15 {
            sum15
        } else {
            add_in(sum15, self.at15, &add, Ghost(added))
        };
        let sum17 = if count <= 16 {
            sum16
        } else {
            add_in(sum16, self.at16, &add, Ghost(added))
        };
        let sum18 = if count <= 17 {
            sum17
        } else {
            add_in(sum17, self.at17, &add, Ghost(added))
        };
        let sum19 = if count <= 18 {
            sum18
        } else {
            add_in(sum18, self.at18, &add, Ghost(added))
        };
        let sum20 = if count <= 19 {
            sum19
        } else {
            add_in(sum19, self.at19, &add, Ghost(added))
        };
        let sum21 = if count <= 20 {
            sum20
        } else {
            add_in(sum20, self.at20, &add, Ghost(added))
        };
        let sum22 = if count <= 21 {
            sum21
        } else {
            add_in(sum21, self.at21, &add, Ghost(added))
        };
        let sum23 = if count <= 22 {
            sum22
        } else {
            add_in(sum22, self.at22, &add, Ghost(added))
        };
        let sum24 = if count <= 23 {
            sum23
        } else {
            add_in(sum23, self.at23, &add, Ghost(added))
        };
        let sum25 = if count <= 24 {
            sum24
        } else {
            add_in(sum24, self.at24, &add, Ghost(added))
        };
        let sum26 = if count <= 25 {
            sum25
        } else {
            add_in(sum25, self.at25, &add, Ghost(added))
        };
        let sum27 = if count <= 26 {
            sum26
        } else {
            add_in(sum26, self.at26, &add, Ghost(added))
        };
        let sum28 = if count <= 27 {
            sum27
        } else {
            add_in(sum27, self.at27, &add, Ghost(added))
        };
        let sum29 = if count <= 28 {
            sum28
        } else {
            add_in(sum28, self.at28, &add, Ghost(added))
        };
        let sum30 = if count <= 29 {
            sum29
        } else {
            add_in(sum29, self.at29, &add, Ghost(added))
        };
        let sum31 = if count <= 30 {
            sum30
        } else {
            add_in(sum30, self.at30, &add, Ghost(added))
        };
        if count <= 31 {
            sum31
        } else {
            add_in(sum31, self.at31, &add, Ghost(added))
        }
    }

    /// The elements the list holds, first to last, as a domain whose bound is `limit` reads them:
    /// each place up to the count in turn, and nothing for a gap, as a sum adds nothing for one.
    pub open spec fn spec_elements(self, limit: usize) -> Seq<T> {
        let elements0 = Seq::<T>::empty();
        let elements1 = if self.spec_count(limit) <= 0 {
            elements0
        } else {
            placed_after(elements0, self.at0)
        };
        let elements2 = if self.spec_count(limit) <= 1 {
            elements1
        } else {
            placed_after(elements1, self.at1)
        };
        let elements3 = if self.spec_count(limit) <= 2 {
            elements2
        } else {
            placed_after(elements2, self.at2)
        };
        let elements4 = if self.spec_count(limit) <= 3 {
            elements3
        } else {
            placed_after(elements3, self.at3)
        };
        let elements5 = if self.spec_count(limit) <= 4 {
            elements4
        } else {
            placed_after(elements4, self.at4)
        };
        let elements6 = if self.spec_count(limit) <= 5 {
            elements5
        } else {
            placed_after(elements5, self.at5)
        };
        let elements7 = if self.spec_count(limit) <= 6 {
            elements6
        } else {
            placed_after(elements6, self.at6)
        };
        let elements8 = if self.spec_count(limit) <= 7 {
            elements7
        } else {
            placed_after(elements7, self.at7)
        };
        let elements9 = if self.spec_count(limit) <= 8 {
            elements8
        } else {
            placed_after(elements8, self.at8)
        };
        let elements10 = if self.spec_count(limit) <= 9 {
            elements9
        } else {
            placed_after(elements9, self.at9)
        };
        let elements11 = if self.spec_count(limit) <= 10 {
            elements10
        } else {
            placed_after(elements10, self.at10)
        };
        let elements12 = if self.spec_count(limit) <= 11 {
            elements11
        } else {
            placed_after(elements11, self.at11)
        };
        let elements13 = if self.spec_count(limit) <= 12 {
            elements12
        } else {
            placed_after(elements12, self.at12)
        };
        let elements14 = if self.spec_count(limit) <= 13 {
            elements13
        } else {
            placed_after(elements13, self.at13)
        };
        let elements15 = if self.spec_count(limit) <= 14 {
            elements14
        } else {
            placed_after(elements14, self.at14)
        };
        let elements16 = if self.spec_count(limit) <= 15 {
            elements15
        } else {
            placed_after(elements15, self.at15)
        };
        let elements17 = if self.spec_count(limit) <= 16 {
            elements16
        } else {
            placed_after(elements16, self.at16)
        };
        let elements18 = if self.spec_count(limit) <= 17 {
            elements17
        } else {
            placed_after(elements17, self.at17)
        };
        let elements19 = if self.spec_count(limit) <= 18 {
            elements18
        } else {
            placed_after(elements18, self.at18)
        };
        let elements20 = if self.spec_count(limit) <= 19 {
            elements19
        } else {
            placed_after(elements19, self.at19)
        };
        let elements21 = if self.spec_count(limit) <= 20 {
            elements20
        } else {
            placed_after(elements20, self.at20)
        };
        let elements22 = if self.spec_count(limit) <= 21 {
            elements21
        } else {
            placed_after(elements21, self.at21)
        };
        let elements23 = if self.spec_count(limit) <= 22 {
            elements22
        } else {
            placed_after(elements22, self.at22)
        };
        let elements24 = if self.spec_count(limit) <= 23 {
            elements23
        } else {
            placed_after(elements23, self.at23)
        };
        let elements25 = if self.spec_count(limit) <= 24 {
            elements24
        } else {
            placed_after(elements24, self.at24)
        };
        let elements26 = if self.spec_count(limit) <= 25 {
            elements25
        } else {
            placed_after(elements25, self.at25)
        };
        let elements27 = if self.spec_count(limit) <= 26 {
            elements26
        } else {
            placed_after(elements26, self.at26)
        };
        let elements28 = if self.spec_count(limit) <= 27 {
            elements27
        } else {
            placed_after(elements27, self.at27)
        };
        let elements29 = if self.spec_count(limit) <= 28 {
            elements28
        } else {
            placed_after(elements28, self.at28)
        };
        let elements30 = if self.spec_count(limit) <= 29 {
            elements29
        } else {
            placed_after(elements29, self.at29)
        };
        let elements31 = if self.spec_count(limit) <= 30 {
            elements30
        } else {
            placed_after(elements30, self.at30)
        };
        let elements32 = if self.spec_count(limit) <= 31 {
            elements31
        } else {
            placed_after(elements31, self.at31)
        };
        elements32
    }

    /// What `by` gives of each element, first to last: what a row of `policies` issues for each
    /// element of a list an event carries (`each`), in the list's order. A gap gives none.
    pub open spec fn spec_each<U>(self, by: spec_fn(T) -> U, limit: usize) -> Seq<U> {
        self.spec_elements(limit).map_values(by)
    }

    /// What `make` gives of each element, first to last, as code: `make` is the closure as code and
    /// `by` as a formula, which the caller proves they agree.
    pub fn each<U, F: Fn(T) -> U>(
        self,
        make: F,
        Ghost(by): Ghost<spec_fn(T) -> U>,
        limit: usize,
    ) -> (each: Vec<U>)
        requires
            forall|element: T| #[trigger] make.requires((element,)),
            forall|element: T, made: U| make.ensures((element,), made) ==> made == by(element),
        ensures
            each@ == self.spec_each(by, limit),
    {
        let count = self.counted(limit);
        let mut each: Vec<U> = Vec::new();
        let ghost elements0 = Seq::<T>::empty();
        assert(each@ =~= elements0.map_values(by));
        if count > 0 {
            give_in(&mut each, self.at0, &make, Ghost(by), Ghost(elements0));
        }
        let ghost elements1 = if self.spec_count(limit) <= 0 {
            elements0
        } else {
            placed_after(elements0, self.at0)
        };
        if count > 1 {
            give_in(&mut each, self.at1, &make, Ghost(by), Ghost(elements1));
        }
        let ghost elements2 = if self.spec_count(limit) <= 1 {
            elements1
        } else {
            placed_after(elements1, self.at1)
        };
        if count > 2 {
            give_in(&mut each, self.at2, &make, Ghost(by), Ghost(elements2));
        }
        let ghost elements3 = if self.spec_count(limit) <= 2 {
            elements2
        } else {
            placed_after(elements2, self.at2)
        };
        if count > 3 {
            give_in(&mut each, self.at3, &make, Ghost(by), Ghost(elements3));
        }
        let ghost elements4 = if self.spec_count(limit) <= 3 {
            elements3
        } else {
            placed_after(elements3, self.at3)
        };
        if count > 4 {
            give_in(&mut each, self.at4, &make, Ghost(by), Ghost(elements4));
        }
        let ghost elements5 = if self.spec_count(limit) <= 4 {
            elements4
        } else {
            placed_after(elements4, self.at4)
        };
        if count > 5 {
            give_in(&mut each, self.at5, &make, Ghost(by), Ghost(elements5));
        }
        let ghost elements6 = if self.spec_count(limit) <= 5 {
            elements5
        } else {
            placed_after(elements5, self.at5)
        };
        if count > 6 {
            give_in(&mut each, self.at6, &make, Ghost(by), Ghost(elements6));
        }
        let ghost elements7 = if self.spec_count(limit) <= 6 {
            elements6
        } else {
            placed_after(elements6, self.at6)
        };
        if count > 7 {
            give_in(&mut each, self.at7, &make, Ghost(by), Ghost(elements7));
        }
        let ghost elements8 = if self.spec_count(limit) <= 7 {
            elements7
        } else {
            placed_after(elements7, self.at7)
        };
        if count > 8 {
            give_in(&mut each, self.at8, &make, Ghost(by), Ghost(elements8));
        }
        let ghost elements9 = if self.spec_count(limit) <= 8 {
            elements8
        } else {
            placed_after(elements8, self.at8)
        };
        if count > 9 {
            give_in(&mut each, self.at9, &make, Ghost(by), Ghost(elements9));
        }
        let ghost elements10 = if self.spec_count(limit) <= 9 {
            elements9
        } else {
            placed_after(elements9, self.at9)
        };
        if count > 10 {
            give_in(&mut each, self.at10, &make, Ghost(by), Ghost(elements10));
        }
        let ghost elements11 = if self.spec_count(limit) <= 10 {
            elements10
        } else {
            placed_after(elements10, self.at10)
        };
        if count > 11 {
            give_in(&mut each, self.at11, &make, Ghost(by), Ghost(elements11));
        }
        let ghost elements12 = if self.spec_count(limit) <= 11 {
            elements11
        } else {
            placed_after(elements11, self.at11)
        };
        if count > 12 {
            give_in(&mut each, self.at12, &make, Ghost(by), Ghost(elements12));
        }
        let ghost elements13 = if self.spec_count(limit) <= 12 {
            elements12
        } else {
            placed_after(elements12, self.at12)
        };
        if count > 13 {
            give_in(&mut each, self.at13, &make, Ghost(by), Ghost(elements13));
        }
        let ghost elements14 = if self.spec_count(limit) <= 13 {
            elements13
        } else {
            placed_after(elements13, self.at13)
        };
        if count > 14 {
            give_in(&mut each, self.at14, &make, Ghost(by), Ghost(elements14));
        }
        let ghost elements15 = if self.spec_count(limit) <= 14 {
            elements14
        } else {
            placed_after(elements14, self.at14)
        };
        if count > 15 {
            give_in(&mut each, self.at15, &make, Ghost(by), Ghost(elements15));
        }
        let ghost elements16 = if self.spec_count(limit) <= 15 {
            elements15
        } else {
            placed_after(elements15, self.at15)
        };
        if count > 16 {
            give_in(&mut each, self.at16, &make, Ghost(by), Ghost(elements16));
        }
        let ghost elements17 = if self.spec_count(limit) <= 16 {
            elements16
        } else {
            placed_after(elements16, self.at16)
        };
        if count > 17 {
            give_in(&mut each, self.at17, &make, Ghost(by), Ghost(elements17));
        }
        let ghost elements18 = if self.spec_count(limit) <= 17 {
            elements17
        } else {
            placed_after(elements17, self.at17)
        };
        if count > 18 {
            give_in(&mut each, self.at18, &make, Ghost(by), Ghost(elements18));
        }
        let ghost elements19 = if self.spec_count(limit) <= 18 {
            elements18
        } else {
            placed_after(elements18, self.at18)
        };
        if count > 19 {
            give_in(&mut each, self.at19, &make, Ghost(by), Ghost(elements19));
        }
        let ghost elements20 = if self.spec_count(limit) <= 19 {
            elements19
        } else {
            placed_after(elements19, self.at19)
        };
        if count > 20 {
            give_in(&mut each, self.at20, &make, Ghost(by), Ghost(elements20));
        }
        let ghost elements21 = if self.spec_count(limit) <= 20 {
            elements20
        } else {
            placed_after(elements20, self.at20)
        };
        if count > 21 {
            give_in(&mut each, self.at21, &make, Ghost(by), Ghost(elements21));
        }
        let ghost elements22 = if self.spec_count(limit) <= 21 {
            elements21
        } else {
            placed_after(elements21, self.at21)
        };
        if count > 22 {
            give_in(&mut each, self.at22, &make, Ghost(by), Ghost(elements22));
        }
        let ghost elements23 = if self.spec_count(limit) <= 22 {
            elements22
        } else {
            placed_after(elements22, self.at22)
        };
        if count > 23 {
            give_in(&mut each, self.at23, &make, Ghost(by), Ghost(elements23));
        }
        let ghost elements24 = if self.spec_count(limit) <= 23 {
            elements23
        } else {
            placed_after(elements23, self.at23)
        };
        if count > 24 {
            give_in(&mut each, self.at24, &make, Ghost(by), Ghost(elements24));
        }
        let ghost elements25 = if self.spec_count(limit) <= 24 {
            elements24
        } else {
            placed_after(elements24, self.at24)
        };
        if count > 25 {
            give_in(&mut each, self.at25, &make, Ghost(by), Ghost(elements25));
        }
        let ghost elements26 = if self.spec_count(limit) <= 25 {
            elements25
        } else {
            placed_after(elements25, self.at25)
        };
        if count > 26 {
            give_in(&mut each, self.at26, &make, Ghost(by), Ghost(elements26));
        }
        let ghost elements27 = if self.spec_count(limit) <= 26 {
            elements26
        } else {
            placed_after(elements26, self.at26)
        };
        if count > 27 {
            give_in(&mut each, self.at27, &make, Ghost(by), Ghost(elements27));
        }
        let ghost elements28 = if self.spec_count(limit) <= 27 {
            elements27
        } else {
            placed_after(elements27, self.at27)
        };
        if count > 28 {
            give_in(&mut each, self.at28, &make, Ghost(by), Ghost(elements28));
        }
        let ghost elements29 = if self.spec_count(limit) <= 28 {
            elements28
        } else {
            placed_after(elements28, self.at28)
        };
        if count > 29 {
            give_in(&mut each, self.at29, &make, Ghost(by), Ghost(elements29));
        }
        let ghost elements30 = if self.spec_count(limit) <= 29 {
            elements29
        } else {
            placed_after(elements29, self.at29)
        };
        if count > 30 {
            give_in(&mut each, self.at30, &make, Ghost(by), Ghost(elements30));
        }
        let ghost elements31 = if self.spec_count(limit) <= 30 {
            elements30
        } else {
            placed_after(elements30, self.at30)
        };
        if count > 31 {
            give_in(&mut each, self.at31, &make, Ghost(by), Ghost(elements31));
        }
        let ghost elements32 = if self.spec_count(limit) <= 31 {
            elements31
        } else {
            placed_after(elements31, self.at31)
        };
        assert(elements32 == self.spec_elements(limit));
        each
    }

    /// The elements summed from `start` are their fold, first to last (`Seq::fold_left`): what a
    /// proof that walks the elements one at a time, as a fan of commands does, reads a sum by.
    pub proof fn lemma_sum_is_fold<A>(self, start: A, add: spec_fn(A, T) -> A, limit: usize)
        ensures
            self.spec_sum(start, add, limit) == self.spec_elements(limit).fold_left(start, add),
    {
        let elements0 = Seq::<T>::empty();
        let sum0 = start;
        assert(elements0.fold_left(start, add) == sum0);
        lemma_fold_placed(elements0, self.at0, start, add);
        let elements1 = if self.spec_count(limit) <= 0 {
            elements0
        } else {
            placed_after(elements0, self.at0)
        };
        let sum1 = if self.spec_count(limit) <= 0 {
            sum0
        } else {
            added_in(sum0, self.at0, add)
        };
        assert(elements1.fold_left(start, add) == sum1);
        lemma_fold_placed(elements1, self.at1, start, add);
        let elements2 = if self.spec_count(limit) <= 1 {
            elements1
        } else {
            placed_after(elements1, self.at1)
        };
        let sum2 = if self.spec_count(limit) <= 1 {
            sum1
        } else {
            added_in(sum1, self.at1, add)
        };
        assert(elements2.fold_left(start, add) == sum2);
        lemma_fold_placed(elements2, self.at2, start, add);
        let elements3 = if self.spec_count(limit) <= 2 {
            elements2
        } else {
            placed_after(elements2, self.at2)
        };
        let sum3 = if self.spec_count(limit) <= 2 {
            sum2
        } else {
            added_in(sum2, self.at2, add)
        };
        assert(elements3.fold_left(start, add) == sum3);
        lemma_fold_placed(elements3, self.at3, start, add);
        let elements4 = if self.spec_count(limit) <= 3 {
            elements3
        } else {
            placed_after(elements3, self.at3)
        };
        let sum4 = if self.spec_count(limit) <= 3 {
            sum3
        } else {
            added_in(sum3, self.at3, add)
        };
        assert(elements4.fold_left(start, add) == sum4);
        lemma_fold_placed(elements4, self.at4, start, add);
        let elements5 = if self.spec_count(limit) <= 4 {
            elements4
        } else {
            placed_after(elements4, self.at4)
        };
        let sum5 = if self.spec_count(limit) <= 4 {
            sum4
        } else {
            added_in(sum4, self.at4, add)
        };
        assert(elements5.fold_left(start, add) == sum5);
        lemma_fold_placed(elements5, self.at5, start, add);
        let elements6 = if self.spec_count(limit) <= 5 {
            elements5
        } else {
            placed_after(elements5, self.at5)
        };
        let sum6 = if self.spec_count(limit) <= 5 {
            sum5
        } else {
            added_in(sum5, self.at5, add)
        };
        assert(elements6.fold_left(start, add) == sum6);
        lemma_fold_placed(elements6, self.at6, start, add);
        let elements7 = if self.spec_count(limit) <= 6 {
            elements6
        } else {
            placed_after(elements6, self.at6)
        };
        let sum7 = if self.spec_count(limit) <= 6 {
            sum6
        } else {
            added_in(sum6, self.at6, add)
        };
        assert(elements7.fold_left(start, add) == sum7);
        lemma_fold_placed(elements7, self.at7, start, add);
        let elements8 = if self.spec_count(limit) <= 7 {
            elements7
        } else {
            placed_after(elements7, self.at7)
        };
        let sum8 = if self.spec_count(limit) <= 7 {
            sum7
        } else {
            added_in(sum7, self.at7, add)
        };
        assert(elements8.fold_left(start, add) == sum8);
        lemma_fold_placed(elements8, self.at8, start, add);
        let elements9 = if self.spec_count(limit) <= 8 {
            elements8
        } else {
            placed_after(elements8, self.at8)
        };
        let sum9 = if self.spec_count(limit) <= 8 {
            sum8
        } else {
            added_in(sum8, self.at8, add)
        };
        assert(elements9.fold_left(start, add) == sum9);
        lemma_fold_placed(elements9, self.at9, start, add);
        let elements10 = if self.spec_count(limit) <= 9 {
            elements9
        } else {
            placed_after(elements9, self.at9)
        };
        let sum10 = if self.spec_count(limit) <= 9 {
            sum9
        } else {
            added_in(sum9, self.at9, add)
        };
        assert(elements10.fold_left(start, add) == sum10);
        lemma_fold_placed(elements10, self.at10, start, add);
        let elements11 = if self.spec_count(limit) <= 10 {
            elements10
        } else {
            placed_after(elements10, self.at10)
        };
        let sum11 = if self.spec_count(limit) <= 10 {
            sum10
        } else {
            added_in(sum10, self.at10, add)
        };
        assert(elements11.fold_left(start, add) == sum11);
        lemma_fold_placed(elements11, self.at11, start, add);
        let elements12 = if self.spec_count(limit) <= 11 {
            elements11
        } else {
            placed_after(elements11, self.at11)
        };
        let sum12 = if self.spec_count(limit) <= 11 {
            sum11
        } else {
            added_in(sum11, self.at11, add)
        };
        assert(elements12.fold_left(start, add) == sum12);
        lemma_fold_placed(elements12, self.at12, start, add);
        let elements13 = if self.spec_count(limit) <= 12 {
            elements12
        } else {
            placed_after(elements12, self.at12)
        };
        let sum13 = if self.spec_count(limit) <= 12 {
            sum12
        } else {
            added_in(sum12, self.at12, add)
        };
        assert(elements13.fold_left(start, add) == sum13);
        lemma_fold_placed(elements13, self.at13, start, add);
        let elements14 = if self.spec_count(limit) <= 13 {
            elements13
        } else {
            placed_after(elements13, self.at13)
        };
        let sum14 = if self.spec_count(limit) <= 13 {
            sum13
        } else {
            added_in(sum13, self.at13, add)
        };
        assert(elements14.fold_left(start, add) == sum14);
        lemma_fold_placed(elements14, self.at14, start, add);
        let elements15 = if self.spec_count(limit) <= 14 {
            elements14
        } else {
            placed_after(elements14, self.at14)
        };
        let sum15 = if self.spec_count(limit) <= 14 {
            sum14
        } else {
            added_in(sum14, self.at14, add)
        };
        assert(elements15.fold_left(start, add) == sum15);
        lemma_fold_placed(elements15, self.at15, start, add);
        let elements16 = if self.spec_count(limit) <= 15 {
            elements15
        } else {
            placed_after(elements15, self.at15)
        };
        let sum16 = if self.spec_count(limit) <= 15 {
            sum15
        } else {
            added_in(sum15, self.at15, add)
        };
        assert(elements16.fold_left(start, add) == sum16);
        lemma_fold_placed(elements16, self.at16, start, add);
        let elements17 = if self.spec_count(limit) <= 16 {
            elements16
        } else {
            placed_after(elements16, self.at16)
        };
        let sum17 = if self.spec_count(limit) <= 16 {
            sum16
        } else {
            added_in(sum16, self.at16, add)
        };
        assert(elements17.fold_left(start, add) == sum17);
        lemma_fold_placed(elements17, self.at17, start, add);
        let elements18 = if self.spec_count(limit) <= 17 {
            elements17
        } else {
            placed_after(elements17, self.at17)
        };
        let sum18 = if self.spec_count(limit) <= 17 {
            sum17
        } else {
            added_in(sum17, self.at17, add)
        };
        assert(elements18.fold_left(start, add) == sum18);
        lemma_fold_placed(elements18, self.at18, start, add);
        let elements19 = if self.spec_count(limit) <= 18 {
            elements18
        } else {
            placed_after(elements18, self.at18)
        };
        let sum19 = if self.spec_count(limit) <= 18 {
            sum18
        } else {
            added_in(sum18, self.at18, add)
        };
        assert(elements19.fold_left(start, add) == sum19);
        lemma_fold_placed(elements19, self.at19, start, add);
        let elements20 = if self.spec_count(limit) <= 19 {
            elements19
        } else {
            placed_after(elements19, self.at19)
        };
        let sum20 = if self.spec_count(limit) <= 19 {
            sum19
        } else {
            added_in(sum19, self.at19, add)
        };
        assert(elements20.fold_left(start, add) == sum20);
        lemma_fold_placed(elements20, self.at20, start, add);
        let elements21 = if self.spec_count(limit) <= 20 {
            elements20
        } else {
            placed_after(elements20, self.at20)
        };
        let sum21 = if self.spec_count(limit) <= 20 {
            sum20
        } else {
            added_in(sum20, self.at20, add)
        };
        assert(elements21.fold_left(start, add) == sum21);
        lemma_fold_placed(elements21, self.at21, start, add);
        let elements22 = if self.spec_count(limit) <= 21 {
            elements21
        } else {
            placed_after(elements21, self.at21)
        };
        let sum22 = if self.spec_count(limit) <= 21 {
            sum21
        } else {
            added_in(sum21, self.at21, add)
        };
        assert(elements22.fold_left(start, add) == sum22);
        lemma_fold_placed(elements22, self.at22, start, add);
        let elements23 = if self.spec_count(limit) <= 22 {
            elements22
        } else {
            placed_after(elements22, self.at22)
        };
        let sum23 = if self.spec_count(limit) <= 22 {
            sum22
        } else {
            added_in(sum22, self.at22, add)
        };
        assert(elements23.fold_left(start, add) == sum23);
        lemma_fold_placed(elements23, self.at23, start, add);
        let elements24 = if self.spec_count(limit) <= 23 {
            elements23
        } else {
            placed_after(elements23, self.at23)
        };
        let sum24 = if self.spec_count(limit) <= 23 {
            sum23
        } else {
            added_in(sum23, self.at23, add)
        };
        assert(elements24.fold_left(start, add) == sum24);
        lemma_fold_placed(elements24, self.at24, start, add);
        let elements25 = if self.spec_count(limit) <= 24 {
            elements24
        } else {
            placed_after(elements24, self.at24)
        };
        let sum25 = if self.spec_count(limit) <= 24 {
            sum24
        } else {
            added_in(sum24, self.at24, add)
        };
        assert(elements25.fold_left(start, add) == sum25);
        lemma_fold_placed(elements25, self.at25, start, add);
        let elements26 = if self.spec_count(limit) <= 25 {
            elements25
        } else {
            placed_after(elements25, self.at25)
        };
        let sum26 = if self.spec_count(limit) <= 25 {
            sum25
        } else {
            added_in(sum25, self.at25, add)
        };
        assert(elements26.fold_left(start, add) == sum26);
        lemma_fold_placed(elements26, self.at26, start, add);
        let elements27 = if self.spec_count(limit) <= 26 {
            elements26
        } else {
            placed_after(elements26, self.at26)
        };
        let sum27 = if self.spec_count(limit) <= 26 {
            sum26
        } else {
            added_in(sum26, self.at26, add)
        };
        assert(elements27.fold_left(start, add) == sum27);
        lemma_fold_placed(elements27, self.at27, start, add);
        let elements28 = if self.spec_count(limit) <= 27 {
            elements27
        } else {
            placed_after(elements27, self.at27)
        };
        let sum28 = if self.spec_count(limit) <= 27 {
            sum27
        } else {
            added_in(sum27, self.at27, add)
        };
        assert(elements28.fold_left(start, add) == sum28);
        lemma_fold_placed(elements28, self.at28, start, add);
        let elements29 = if self.spec_count(limit) <= 28 {
            elements28
        } else {
            placed_after(elements28, self.at28)
        };
        let sum29 = if self.spec_count(limit) <= 28 {
            sum28
        } else {
            added_in(sum28, self.at28, add)
        };
        assert(elements29.fold_left(start, add) == sum29);
        lemma_fold_placed(elements29, self.at29, start, add);
        let elements30 = if self.spec_count(limit) <= 29 {
            elements29
        } else {
            placed_after(elements29, self.at29)
        };
        let sum30 = if self.spec_count(limit) <= 29 {
            sum29
        } else {
            added_in(sum29, self.at29, add)
        };
        assert(elements30.fold_left(start, add) == sum30);
        lemma_fold_placed(elements30, self.at30, start, add);
        let elements31 = if self.spec_count(limit) <= 30 {
            elements30
        } else {
            placed_after(elements30, self.at30)
        };
        let sum31 = if self.spec_count(limit) <= 30 {
            sum30
        } else {
            added_in(sum30, self.at30, add)
        };
        assert(elements31.fold_left(start, add) == sum31);
        lemma_fold_placed(elements31, self.at31, start, add);
        let elements32 = if self.spec_count(limit) <= 31 {
            elements31
        } else {
            placed_after(elements31, self.at31)
        };
        let sum32 = if self.spec_count(limit) <= 31 {
            sum31
        } else {
            added_in(sum31, self.at31, add)
        };
        assert(elements32.fold_left(start, add) == sum32);
        assert(elements32 == self.spec_elements(limit));
        assert(sum32 == self.spec_sum(start, add, limit));
    }

    /// Every element satisfies `holds` exactly when the list has no gap below its count and each
    /// of its elements, first to last, satisfies it: what a proof that walks the elements one at a
    /// time reads `all` by, and gives `all` back by.
    pub proof fn lemma_all_is_every(self, holds: spec_fn(T) -> bool, limit: usize)
        ensures
            self.spec_all(holds, limit) == (self.spec_elements(limit).len() == self.spec_count(
                limit,
            ) && forall|at: int|
                0 <= at < self.spec_elements(limit).len() ==> holds(
                    #[trigger] self.spec_elements(limit)[at],
                )),
    {
        self.lemma_all_is_every_element(holds, limit);
        reveal(every_element);
    }

    /// `lemma_all_is_every`, with what each element satisfies said by `every_element`, which a
    /// walk of the places carries from one to the next. Long, and near the solver's limit: proved
    /// by a solver of its own, so that what the module proves before it does not tip it over.
    #[verifier::spinoff_prover]
    proof fn lemma_all_is_every_element(self, holds: spec_fn(T) -> bool, limit: usize)
        ensures
            self.spec_all(holds, limit) == (self.spec_elements(limit).len() == self.spec_count(
                limit,
            ) && every_element(self.spec_elements(limit), holds)),
    {
        assert(every_element(Seq::<T>::empty(), holds)) by {
            reveal(every_element);
        }
        self.lemma_at_most(limit);
        let elements0 = Seq::<T>::empty();
        let all0 = true;
        lemma_all_placed(elements0, all0, self.at0, 0, self.spec_count(limit), holds);
        let elements1 = if self.spec_count(limit) <= 0 {
            elements0
        } else {
            placed_after(elements0, self.at0)
        };
        let all1 = (self.spec_count(limit) <= 0 || holds_in(self.at0, holds));
        lemma_all_placed(elements1, all1, self.at1, 1, self.spec_count(limit), holds);
        let elements2 = if self.spec_count(limit) <= 1 {
            elements1
        } else {
            placed_after(elements1, self.at1)
        };
        let all2 = all1 && (self.spec_count(limit) <= 1 || holds_in(self.at1, holds));
        lemma_all_placed(elements2, all2, self.at2, 2, self.spec_count(limit), holds);
        let elements3 = if self.spec_count(limit) <= 2 {
            elements2
        } else {
            placed_after(elements2, self.at2)
        };
        let all3 = all2 && (self.spec_count(limit) <= 2 || holds_in(self.at2, holds));
        lemma_all_placed(elements3, all3, self.at3, 3, self.spec_count(limit), holds);
        let elements4 = if self.spec_count(limit) <= 3 {
            elements3
        } else {
            placed_after(elements3, self.at3)
        };
        let all4 = all3 && (self.spec_count(limit) <= 3 || holds_in(self.at3, holds));
        lemma_all_placed(elements4, all4, self.at4, 4, self.spec_count(limit), holds);
        let elements5 = if self.spec_count(limit) <= 4 {
            elements4
        } else {
            placed_after(elements4, self.at4)
        };
        let all5 = all4 && (self.spec_count(limit) <= 4 || holds_in(self.at4, holds));
        lemma_all_placed(elements5, all5, self.at5, 5, self.spec_count(limit), holds);
        let elements6 = if self.spec_count(limit) <= 5 {
            elements5
        } else {
            placed_after(elements5, self.at5)
        };
        let all6 = all5 && (self.spec_count(limit) <= 5 || holds_in(self.at5, holds));
        lemma_all_placed(elements6, all6, self.at6, 6, self.spec_count(limit), holds);
        let elements7 = if self.spec_count(limit) <= 6 {
            elements6
        } else {
            placed_after(elements6, self.at6)
        };
        let all7 = all6 && (self.spec_count(limit) <= 6 || holds_in(self.at6, holds));
        lemma_all_placed(elements7, all7, self.at7, 7, self.spec_count(limit), holds);
        let elements8 = if self.spec_count(limit) <= 7 {
            elements7
        } else {
            placed_after(elements7, self.at7)
        };
        let all8 = all7 && (self.spec_count(limit) <= 7 || holds_in(self.at7, holds));
        lemma_all_placed(elements8, all8, self.at8, 8, self.spec_count(limit), holds);
        let elements9 = if self.spec_count(limit) <= 8 {
            elements8
        } else {
            placed_after(elements8, self.at8)
        };
        let all9 = all8 && (self.spec_count(limit) <= 8 || holds_in(self.at8, holds));
        lemma_all_placed(elements9, all9, self.at9, 9, self.spec_count(limit), holds);
        let elements10 = if self.spec_count(limit) <= 9 {
            elements9
        } else {
            placed_after(elements9, self.at9)
        };
        let all10 = all9 && (self.spec_count(limit) <= 9 || holds_in(self.at9, holds));
        lemma_all_placed(elements10, all10, self.at10, 10, self.spec_count(limit), holds);
        let elements11 = if self.spec_count(limit) <= 10 {
            elements10
        } else {
            placed_after(elements10, self.at10)
        };
        let all11 = all10 && (self.spec_count(limit) <= 10 || holds_in(self.at10, holds));
        lemma_all_placed(elements11, all11, self.at11, 11, self.spec_count(limit), holds);
        let elements12 = if self.spec_count(limit) <= 11 {
            elements11
        } else {
            placed_after(elements11, self.at11)
        };
        let all12 = all11 && (self.spec_count(limit) <= 11 || holds_in(self.at11, holds));
        lemma_all_placed(elements12, all12, self.at12, 12, self.spec_count(limit), holds);
        let elements13 = if self.spec_count(limit) <= 12 {
            elements12
        } else {
            placed_after(elements12, self.at12)
        };
        let all13 = all12 && (self.spec_count(limit) <= 12 || holds_in(self.at12, holds));
        lemma_all_placed(elements13, all13, self.at13, 13, self.spec_count(limit), holds);
        let elements14 = if self.spec_count(limit) <= 13 {
            elements13
        } else {
            placed_after(elements13, self.at13)
        };
        let all14 = all13 && (self.spec_count(limit) <= 13 || holds_in(self.at13, holds));
        lemma_all_placed(elements14, all14, self.at14, 14, self.spec_count(limit), holds);
        let elements15 = if self.spec_count(limit) <= 14 {
            elements14
        } else {
            placed_after(elements14, self.at14)
        };
        let all15 = all14 && (self.spec_count(limit) <= 14 || holds_in(self.at14, holds));
        lemma_all_placed(elements15, all15, self.at15, 15, self.spec_count(limit), holds);
        let elements16 = if self.spec_count(limit) <= 15 {
            elements15
        } else {
            placed_after(elements15, self.at15)
        };
        let all16 = all15 && (self.spec_count(limit) <= 15 || holds_in(self.at15, holds));
        lemma_all_placed(elements16, all16, self.at16, 16, self.spec_count(limit), holds);
        let elements17 = if self.spec_count(limit) <= 16 {
            elements16
        } else {
            placed_after(elements16, self.at16)
        };
        let all17 = all16 && (self.spec_count(limit) <= 16 || holds_in(self.at16, holds));
        lemma_all_placed(elements17, all17, self.at17, 17, self.spec_count(limit), holds);
        let elements18 = if self.spec_count(limit) <= 17 {
            elements17
        } else {
            placed_after(elements17, self.at17)
        };
        let all18 = all17 && (self.spec_count(limit) <= 17 || holds_in(self.at17, holds));
        lemma_all_placed(elements18, all18, self.at18, 18, self.spec_count(limit), holds);
        let elements19 = if self.spec_count(limit) <= 18 {
            elements18
        } else {
            placed_after(elements18, self.at18)
        };
        let all19 = all18 && (self.spec_count(limit) <= 18 || holds_in(self.at18, holds));
        lemma_all_placed(elements19, all19, self.at19, 19, self.spec_count(limit), holds);
        let elements20 = if self.spec_count(limit) <= 19 {
            elements19
        } else {
            placed_after(elements19, self.at19)
        };
        let all20 = all19 && (self.spec_count(limit) <= 19 || holds_in(self.at19, holds));
        lemma_all_placed(elements20, all20, self.at20, 20, self.spec_count(limit), holds);
        let elements21 = if self.spec_count(limit) <= 20 {
            elements20
        } else {
            placed_after(elements20, self.at20)
        };
        let all21 = all20 && (self.spec_count(limit) <= 20 || holds_in(self.at20, holds));
        lemma_all_placed(elements21, all21, self.at21, 21, self.spec_count(limit), holds);
        let elements22 = if self.spec_count(limit) <= 21 {
            elements21
        } else {
            placed_after(elements21, self.at21)
        };
        let all22 = all21 && (self.spec_count(limit) <= 21 || holds_in(self.at21, holds));
        lemma_all_placed(elements22, all22, self.at22, 22, self.spec_count(limit), holds);
        let elements23 = if self.spec_count(limit) <= 22 {
            elements22
        } else {
            placed_after(elements22, self.at22)
        };
        let all23 = all22 && (self.spec_count(limit) <= 22 || holds_in(self.at22, holds));
        lemma_all_placed(elements23, all23, self.at23, 23, self.spec_count(limit), holds);
        let elements24 = if self.spec_count(limit) <= 23 {
            elements23
        } else {
            placed_after(elements23, self.at23)
        };
        let all24 = all23 && (self.spec_count(limit) <= 23 || holds_in(self.at23, holds));
        lemma_all_placed(elements24, all24, self.at24, 24, self.spec_count(limit), holds);
        let elements25 = if self.spec_count(limit) <= 24 {
            elements24
        } else {
            placed_after(elements24, self.at24)
        };
        let all25 = all24 && (self.spec_count(limit) <= 24 || holds_in(self.at24, holds));
        lemma_all_placed(elements25, all25, self.at25, 25, self.spec_count(limit), holds);
        let elements26 = if self.spec_count(limit) <= 25 {
            elements25
        } else {
            placed_after(elements25, self.at25)
        };
        let all26 = all25 && (self.spec_count(limit) <= 25 || holds_in(self.at25, holds));
        lemma_all_placed(elements26, all26, self.at26, 26, self.spec_count(limit), holds);
        let elements27 = if self.spec_count(limit) <= 26 {
            elements26
        } else {
            placed_after(elements26, self.at26)
        };
        let all27 = all26 && (self.spec_count(limit) <= 26 || holds_in(self.at26, holds));
        lemma_all_placed(elements27, all27, self.at27, 27, self.spec_count(limit), holds);
        let elements28 = if self.spec_count(limit) <= 27 {
            elements27
        } else {
            placed_after(elements27, self.at27)
        };
        let all28 = all27 && (self.spec_count(limit) <= 27 || holds_in(self.at27, holds));
        lemma_all_placed(elements28, all28, self.at28, 28, self.spec_count(limit), holds);
        let elements29 = if self.spec_count(limit) <= 28 {
            elements28
        } else {
            placed_after(elements28, self.at28)
        };
        let all29 = all28 && (self.spec_count(limit) <= 28 || holds_in(self.at28, holds));
        lemma_all_placed(elements29, all29, self.at29, 29, self.spec_count(limit), holds);
        let elements30 = if self.spec_count(limit) <= 29 {
            elements29
        } else {
            placed_after(elements29, self.at29)
        };
        let all30 = all29 && (self.spec_count(limit) <= 29 || holds_in(self.at29, holds));
        lemma_all_placed(elements30, all30, self.at30, 30, self.spec_count(limit), holds);
        let elements31 = if self.spec_count(limit) <= 30 {
            elements30
        } else {
            placed_after(elements30, self.at30)
        };
        let all31 = all30 && (self.spec_count(limit) <= 30 || holds_in(self.at30, holds));
        lemma_all_placed(elements31, all31, self.at31, 31, self.spec_count(limit), holds);
        let elements32 = if self.spec_count(limit) <= 31 {
            elements31
        } else {
            placed_after(elements31, self.at31)
        };
        let all32 = all31 && (self.spec_count(limit) <= 31 || holds_in(self.at31, holds));
        assert(all32 == (elements32.len() == self.spec_count(limit) && every_element(
            elements32,
            holds,
        )));
    }

    /// The list without every element that satisfies `holds`, the others in the order they
    /// were: each place read in turn, and kept by `with` unless it satisfies `holds`. A gap is not
    /// kept.
    pub open spec fn spec_without(self, holds: spec_fn(T) -> bool, limit: usize) -> List<T> {
        let kept0 = List::EMPTY;
        let kept1 = if self.spec_count(limit) <= 0 {
            kept0
        } else {
            kept_in(kept0, self.at0, holds, limit)
        };
        let kept2 = if self.spec_count(limit) <= 1 {
            kept1
        } else {
            kept_in(kept1, self.at1, holds, limit)
        };
        let kept3 = if self.spec_count(limit) <= 2 {
            kept2
        } else {
            kept_in(kept2, self.at2, holds, limit)
        };
        let kept4 = if self.spec_count(limit) <= 3 {
            kept3
        } else {
            kept_in(kept3, self.at3, holds, limit)
        };
        let kept5 = if self.spec_count(limit) <= 4 {
            kept4
        } else {
            kept_in(kept4, self.at4, holds, limit)
        };
        let kept6 = if self.spec_count(limit) <= 5 {
            kept5
        } else {
            kept_in(kept5, self.at5, holds, limit)
        };
        let kept7 = if self.spec_count(limit) <= 6 {
            kept6
        } else {
            kept_in(kept6, self.at6, holds, limit)
        };
        let kept8 = if self.spec_count(limit) <= 7 {
            kept7
        } else {
            kept_in(kept7, self.at7, holds, limit)
        };
        let kept9 = if self.spec_count(limit) <= 8 {
            kept8
        } else {
            kept_in(kept8, self.at8, holds, limit)
        };
        let kept10 = if self.spec_count(limit) <= 9 {
            kept9
        } else {
            kept_in(kept9, self.at9, holds, limit)
        };
        let kept11 = if self.spec_count(limit) <= 10 {
            kept10
        } else {
            kept_in(kept10, self.at10, holds, limit)
        };
        let kept12 = if self.spec_count(limit) <= 11 {
            kept11
        } else {
            kept_in(kept11, self.at11, holds, limit)
        };
        let kept13 = if self.spec_count(limit) <= 12 {
            kept12
        } else {
            kept_in(kept12, self.at12, holds, limit)
        };
        let kept14 = if self.spec_count(limit) <= 13 {
            kept13
        } else {
            kept_in(kept13, self.at13, holds, limit)
        };
        let kept15 = if self.spec_count(limit) <= 14 {
            kept14
        } else {
            kept_in(kept14, self.at14, holds, limit)
        };
        let kept16 = if self.spec_count(limit) <= 15 {
            kept15
        } else {
            kept_in(kept15, self.at15, holds, limit)
        };
        let kept17 = if self.spec_count(limit) <= 16 {
            kept16
        } else {
            kept_in(kept16, self.at16, holds, limit)
        };
        let kept18 = if self.spec_count(limit) <= 17 {
            kept17
        } else {
            kept_in(kept17, self.at17, holds, limit)
        };
        let kept19 = if self.spec_count(limit) <= 18 {
            kept18
        } else {
            kept_in(kept18, self.at18, holds, limit)
        };
        let kept20 = if self.spec_count(limit) <= 19 {
            kept19
        } else {
            kept_in(kept19, self.at19, holds, limit)
        };
        let kept21 = if self.spec_count(limit) <= 20 {
            kept20
        } else {
            kept_in(kept20, self.at20, holds, limit)
        };
        let kept22 = if self.spec_count(limit) <= 21 {
            kept21
        } else {
            kept_in(kept21, self.at21, holds, limit)
        };
        let kept23 = if self.spec_count(limit) <= 22 {
            kept22
        } else {
            kept_in(kept22, self.at22, holds, limit)
        };
        let kept24 = if self.spec_count(limit) <= 23 {
            kept23
        } else {
            kept_in(kept23, self.at23, holds, limit)
        };
        let kept25 = if self.spec_count(limit) <= 24 {
            kept24
        } else {
            kept_in(kept24, self.at24, holds, limit)
        };
        let kept26 = if self.spec_count(limit) <= 25 {
            kept25
        } else {
            kept_in(kept25, self.at25, holds, limit)
        };
        let kept27 = if self.spec_count(limit) <= 26 {
            kept26
        } else {
            kept_in(kept26, self.at26, holds, limit)
        };
        let kept28 = if self.spec_count(limit) <= 27 {
            kept27
        } else {
            kept_in(kept27, self.at27, holds, limit)
        };
        let kept29 = if self.spec_count(limit) <= 28 {
            kept28
        } else {
            kept_in(kept28, self.at28, holds, limit)
        };
        let kept30 = if self.spec_count(limit) <= 29 {
            kept29
        } else {
            kept_in(kept29, self.at29, holds, limit)
        };
        let kept31 = if self.spec_count(limit) <= 30 {
            kept30
        } else {
            kept_in(kept30, self.at30, holds, limit)
        };
        let kept32 = if self.spec_count(limit) <= 31 {
            kept31
        } else {
            kept_in(kept31, self.at31, holds, limit)
        };
        kept32
    }

    /// The list without every element that satisfies a condition, as code: `test` is the
    /// condition as code and `holds` as a formula, which the caller proves they agree.
    pub fn without<F: Fn(T) -> bool>(
        self,
        test: F,
        Ghost(holds): Ghost<spec_fn(T) -> bool>,
        limit: usize,
    ) -> (without: List<T>)
        requires
            forall|element: T| #[trigger] test.requires((element,)),
            forall|element: T, found: bool|
                test.ensures((element,), found) ==> found == holds(element),
        ensures
            without == self.spec_without(holds, limit),
    {
        let count = self.counted(limit);
        let kept0 = List::EMPTY;
        let kept1 = if count == 0 {
            kept0
        } else {
            keep_in(kept0, self.at0, &test, Ghost(holds), limit)
        };
        let kept2 = if count <= 1 {
            kept1
        } else {
            keep_in(kept1, self.at1, &test, Ghost(holds), limit)
        };
        let kept3 = if count <= 2 {
            kept2
        } else {
            keep_in(kept2, self.at2, &test, Ghost(holds), limit)
        };
        let kept4 = if count <= 3 {
            kept3
        } else {
            keep_in(kept3, self.at3, &test, Ghost(holds), limit)
        };
        let kept5 = if count <= 4 {
            kept4
        } else {
            keep_in(kept4, self.at4, &test, Ghost(holds), limit)
        };
        let kept6 = if count <= 5 {
            kept5
        } else {
            keep_in(kept5, self.at5, &test, Ghost(holds), limit)
        };
        let kept7 = if count <= 6 {
            kept6
        } else {
            keep_in(kept6, self.at6, &test, Ghost(holds), limit)
        };
        let kept8 = if count <= 7 {
            kept7
        } else {
            keep_in(kept7, self.at7, &test, Ghost(holds), limit)
        };
        let kept9 = if count <= 8 {
            kept8
        } else {
            keep_in(kept8, self.at8, &test, Ghost(holds), limit)
        };
        let kept10 = if count <= 9 {
            kept9
        } else {
            keep_in(kept9, self.at9, &test, Ghost(holds), limit)
        };
        let kept11 = if count <= 10 {
            kept10
        } else {
            keep_in(kept10, self.at10, &test, Ghost(holds), limit)
        };
        let kept12 = if count <= 11 {
            kept11
        } else {
            keep_in(kept11, self.at11, &test, Ghost(holds), limit)
        };
        let kept13 = if count <= 12 {
            kept12
        } else {
            keep_in(kept12, self.at12, &test, Ghost(holds), limit)
        };
        let kept14 = if count <= 13 {
            kept13
        } else {
            keep_in(kept13, self.at13, &test, Ghost(holds), limit)
        };
        let kept15 = if count <= 14 {
            kept14
        } else {
            keep_in(kept14, self.at14, &test, Ghost(holds), limit)
        };
        let kept16 = if count <= 15 {
            kept15
        } else {
            keep_in(kept15, self.at15, &test, Ghost(holds), limit)
        };
        let kept17 = if count <= 16 {
            kept16
        } else {
            keep_in(kept16, self.at16, &test, Ghost(holds), limit)
        };
        let kept18 = if count <= 17 {
            kept17
        } else {
            keep_in(kept17, self.at17, &test, Ghost(holds), limit)
        };
        let kept19 = if count <= 18 {
            kept18
        } else {
            keep_in(kept18, self.at18, &test, Ghost(holds), limit)
        };
        let kept20 = if count <= 19 {
            kept19
        } else {
            keep_in(kept19, self.at19, &test, Ghost(holds), limit)
        };
        let kept21 = if count <= 20 {
            kept20
        } else {
            keep_in(kept20, self.at20, &test, Ghost(holds), limit)
        };
        let kept22 = if count <= 21 {
            kept21
        } else {
            keep_in(kept21, self.at21, &test, Ghost(holds), limit)
        };
        let kept23 = if count <= 22 {
            kept22
        } else {
            keep_in(kept22, self.at22, &test, Ghost(holds), limit)
        };
        let kept24 = if count <= 23 {
            kept23
        } else {
            keep_in(kept23, self.at23, &test, Ghost(holds), limit)
        };
        let kept25 = if count <= 24 {
            kept24
        } else {
            keep_in(kept24, self.at24, &test, Ghost(holds), limit)
        };
        let kept26 = if count <= 25 {
            kept25
        } else {
            keep_in(kept25, self.at25, &test, Ghost(holds), limit)
        };
        let kept27 = if count <= 26 {
            kept26
        } else {
            keep_in(kept26, self.at26, &test, Ghost(holds), limit)
        };
        let kept28 = if count <= 27 {
            kept27
        } else {
            keep_in(kept27, self.at27, &test, Ghost(holds), limit)
        };
        let kept29 = if count <= 28 {
            kept28
        } else {
            keep_in(kept28, self.at28, &test, Ghost(holds), limit)
        };
        let kept30 = if count <= 29 {
            kept29
        } else {
            keep_in(kept29, self.at29, &test, Ghost(holds), limit)
        };
        let kept31 = if count <= 30 {
            kept30
        } else {
            keep_in(kept30, self.at30, &test, Ghost(holds), limit)
        };
        if count <= 31 {
            kept31
        } else {
            keep_in(kept31, self.at31, &test, Ghost(holds), limit)
        }
    }

    /// The list without some elements holds no more than the list did: within its bound if the
    /// list was, and no more for `count`.
    pub broadcast proof fn lemma_without_holds_no_more(
        self,
        holds: spec_fn(T) -> bool,
        limit: usize,
    )
        ensures
            #[trigger] self.spec_without(holds, limit).spec_count(limit) <= self.spec_count(limit),
    {
        // What each place adds is read of its length alone (`lemma_with_one_more`): `spec_with`,
        // a case for each of the 32 places, is not unfolded at each of them.
        hide(List::spec_with);
        broadcast use List::lemma_with_one_more;

        let kept0 = List::<T>::EMPTY;
        let kept1 = if self.spec_count(limit) <= 0 {
            kept0
        } else {
            kept_in(kept0, self.at0, holds, limit)
        };
        assert(kept1.len <= 1 && kept1.len <= self.spec_count(limit));
        let kept2 = if self.spec_count(limit) <= 1 {
            kept1
        } else {
            kept_in(kept1, self.at1, holds, limit)
        };
        assert(kept2.len <= 2 && kept2.len <= self.spec_count(limit));
        let kept3 = if self.spec_count(limit) <= 2 {
            kept2
        } else {
            kept_in(kept2, self.at2, holds, limit)
        };
        assert(kept3.len <= 3 && kept3.len <= self.spec_count(limit));
        let kept4 = if self.spec_count(limit) <= 3 {
            kept3
        } else {
            kept_in(kept3, self.at3, holds, limit)
        };
        assert(kept4.len <= 4 && kept4.len <= self.spec_count(limit));
        let kept5 = if self.spec_count(limit) <= 4 {
            kept4
        } else {
            kept_in(kept4, self.at4, holds, limit)
        };
        assert(kept5.len <= 5 && kept5.len <= self.spec_count(limit));
        let kept6 = if self.spec_count(limit) <= 5 {
            kept5
        } else {
            kept_in(kept5, self.at5, holds, limit)
        };
        assert(kept6.len <= 6 && kept6.len <= self.spec_count(limit));
        let kept7 = if self.spec_count(limit) <= 6 {
            kept6
        } else {
            kept_in(kept6, self.at6, holds, limit)
        };
        assert(kept7.len <= 7 && kept7.len <= self.spec_count(limit));
        let kept8 = if self.spec_count(limit) <= 7 {
            kept7
        } else {
            kept_in(kept7, self.at7, holds, limit)
        };
        assert(kept8.len <= 8 && kept8.len <= self.spec_count(limit));
        let kept9 = if self.spec_count(limit) <= 8 {
            kept8
        } else {
            kept_in(kept8, self.at8, holds, limit)
        };
        assert(kept9.len <= 9 && kept9.len <= self.spec_count(limit));
        let kept10 = if self.spec_count(limit) <= 9 {
            kept9
        } else {
            kept_in(kept9, self.at9, holds, limit)
        };
        assert(kept10.len <= 10 && kept10.len <= self.spec_count(limit));
        let kept11 = if self.spec_count(limit) <= 10 {
            kept10
        } else {
            kept_in(kept10, self.at10, holds, limit)
        };
        assert(kept11.len <= 11 && kept11.len <= self.spec_count(limit));
        let kept12 = if self.spec_count(limit) <= 11 {
            kept11
        } else {
            kept_in(kept11, self.at11, holds, limit)
        };
        assert(kept12.len <= 12 && kept12.len <= self.spec_count(limit));
        let kept13 = if self.spec_count(limit) <= 12 {
            kept12
        } else {
            kept_in(kept12, self.at12, holds, limit)
        };
        assert(kept13.len <= 13 && kept13.len <= self.spec_count(limit));
        let kept14 = if self.spec_count(limit) <= 13 {
            kept13
        } else {
            kept_in(kept13, self.at13, holds, limit)
        };
        assert(kept14.len <= 14 && kept14.len <= self.spec_count(limit));
        let kept15 = if self.spec_count(limit) <= 14 {
            kept14
        } else {
            kept_in(kept14, self.at14, holds, limit)
        };
        assert(kept15.len <= 15 && kept15.len <= self.spec_count(limit));
        let kept16 = if self.spec_count(limit) <= 15 {
            kept15
        } else {
            kept_in(kept15, self.at15, holds, limit)
        };
        assert(kept16.len <= 16 && kept16.len <= self.spec_count(limit));
        let kept17 = if self.spec_count(limit) <= 16 {
            kept16
        } else {
            kept_in(kept16, self.at16, holds, limit)
        };
        assert(kept17.len <= 17 && kept17.len <= self.spec_count(limit));
        let kept18 = if self.spec_count(limit) <= 17 {
            kept17
        } else {
            kept_in(kept17, self.at17, holds, limit)
        };
        assert(kept18.len <= 18 && kept18.len <= self.spec_count(limit));
        let kept19 = if self.spec_count(limit) <= 18 {
            kept18
        } else {
            kept_in(kept18, self.at18, holds, limit)
        };
        assert(kept19.len <= 19 && kept19.len <= self.spec_count(limit));
        let kept20 = if self.spec_count(limit) <= 19 {
            kept19
        } else {
            kept_in(kept19, self.at19, holds, limit)
        };
        assert(kept20.len <= 20 && kept20.len <= self.spec_count(limit));
        let kept21 = if self.spec_count(limit) <= 20 {
            kept20
        } else {
            kept_in(kept20, self.at20, holds, limit)
        };
        assert(kept21.len <= 21 && kept21.len <= self.spec_count(limit));
        let kept22 = if self.spec_count(limit) <= 21 {
            kept21
        } else {
            kept_in(kept21, self.at21, holds, limit)
        };
        assert(kept22.len <= 22 && kept22.len <= self.spec_count(limit));
        let kept23 = if self.spec_count(limit) <= 22 {
            kept22
        } else {
            kept_in(kept22, self.at22, holds, limit)
        };
        assert(kept23.len <= 23 && kept23.len <= self.spec_count(limit));
        let kept24 = if self.spec_count(limit) <= 23 {
            kept23
        } else {
            kept_in(kept23, self.at23, holds, limit)
        };
        assert(kept24.len <= 24 && kept24.len <= self.spec_count(limit));
        let kept25 = if self.spec_count(limit) <= 24 {
            kept24
        } else {
            kept_in(kept24, self.at24, holds, limit)
        };
        assert(kept25.len <= 25 && kept25.len <= self.spec_count(limit));
        let kept26 = if self.spec_count(limit) <= 25 {
            kept25
        } else {
            kept_in(kept25, self.at25, holds, limit)
        };
        assert(kept26.len <= 26 && kept26.len <= self.spec_count(limit));
        let kept27 = if self.spec_count(limit) <= 26 {
            kept26
        } else {
            kept_in(kept26, self.at26, holds, limit)
        };
        assert(kept27.len <= 27 && kept27.len <= self.spec_count(limit));
        let kept28 = if self.spec_count(limit) <= 27 {
            kept27
        } else {
            kept_in(kept27, self.at27, holds, limit)
        };
        assert(kept28.len <= 28 && kept28.len <= self.spec_count(limit));
        let kept29 = if self.spec_count(limit) <= 28 {
            kept28
        } else {
            kept_in(kept28, self.at28, holds, limit)
        };
        assert(kept29.len <= 29 && kept29.len <= self.spec_count(limit));
        let kept30 = if self.spec_count(limit) <= 29 {
            kept29
        } else {
            kept_in(kept29, self.at29, holds, limit)
        };
        assert(kept30.len <= 30 && kept30.len <= self.spec_count(limit));
        let kept31 = if self.spec_count(limit) <= 30 {
            kept30
        } else {
            kept_in(kept30, self.at30, holds, limit)
        };
        assert(kept31.len <= 31 && kept31.len <= self.spec_count(limit));
        let kept32 = if self.spec_count(limit) <= 31 {
            kept31
        } else {
            kept_in(kept31, self.at31, holds, limit)
        };
        assert(kept32.len <= 32 && kept32.len <= self.spec_count(limit));
        assert(kept32 == self.spec_without(holds, limit));
    }

    /// What every element of the list satisfies, every element of the list without some of them
    /// satisfies.
    pub broadcast proof fn lemma_without_keeps_all(
        self,
        holds: spec_fn(T) -> bool,
        every: spec_fn(T) -> bool,
        limit: usize,
    )
        requires
            self.spec_all(every, limit),
        ensures
            #[trigger] self.spec_without(holds, limit).spec_all(every, limit),
    {
        // What each place keeps is read of the element it adds alone (`lemma_with_keeps_all`):
        // `spec_with`, a case for each of the 32 places, is not unfolded at each of them.
        hide(List::spec_with);
        broadcast use List::lemma_with_keeps_all;

        let kept0 = List::<T>::EMPTY;
        let kept1 = if self.spec_count(limit) <= 0 {
            kept0
        } else {
            kept_in(kept0, self.at0, holds, limit)
        };
        assert(kept1.spec_all(every, limit));
        let kept2 = if self.spec_count(limit) <= 1 {
            kept1
        } else {
            kept_in(kept1, self.at1, holds, limit)
        };
        assert(kept2.spec_all(every, limit));
        let kept3 = if self.spec_count(limit) <= 2 {
            kept2
        } else {
            kept_in(kept2, self.at2, holds, limit)
        };
        assert(kept3.spec_all(every, limit));
        let kept4 = if self.spec_count(limit) <= 3 {
            kept3
        } else {
            kept_in(kept3, self.at3, holds, limit)
        };
        assert(kept4.spec_all(every, limit));
        let kept5 = if self.spec_count(limit) <= 4 {
            kept4
        } else {
            kept_in(kept4, self.at4, holds, limit)
        };
        assert(kept5.spec_all(every, limit));
        let kept6 = if self.spec_count(limit) <= 5 {
            kept5
        } else {
            kept_in(kept5, self.at5, holds, limit)
        };
        assert(kept6.spec_all(every, limit));
        let kept7 = if self.spec_count(limit) <= 6 {
            kept6
        } else {
            kept_in(kept6, self.at6, holds, limit)
        };
        assert(kept7.spec_all(every, limit));
        let kept8 = if self.spec_count(limit) <= 7 {
            kept7
        } else {
            kept_in(kept7, self.at7, holds, limit)
        };
        assert(kept8.spec_all(every, limit));
        let kept9 = if self.spec_count(limit) <= 8 {
            kept8
        } else {
            kept_in(kept8, self.at8, holds, limit)
        };
        assert(kept9.spec_all(every, limit));
        let kept10 = if self.spec_count(limit) <= 9 {
            kept9
        } else {
            kept_in(kept9, self.at9, holds, limit)
        };
        assert(kept10.spec_all(every, limit));
        let kept11 = if self.spec_count(limit) <= 10 {
            kept10
        } else {
            kept_in(kept10, self.at10, holds, limit)
        };
        assert(kept11.spec_all(every, limit));
        let kept12 = if self.spec_count(limit) <= 11 {
            kept11
        } else {
            kept_in(kept11, self.at11, holds, limit)
        };
        assert(kept12.spec_all(every, limit));
        let kept13 = if self.spec_count(limit) <= 12 {
            kept12
        } else {
            kept_in(kept12, self.at12, holds, limit)
        };
        assert(kept13.spec_all(every, limit));
        let kept14 = if self.spec_count(limit) <= 13 {
            kept13
        } else {
            kept_in(kept13, self.at13, holds, limit)
        };
        assert(kept14.spec_all(every, limit));
        let kept15 = if self.spec_count(limit) <= 14 {
            kept14
        } else {
            kept_in(kept14, self.at14, holds, limit)
        };
        assert(kept15.spec_all(every, limit));
        let kept16 = if self.spec_count(limit) <= 15 {
            kept15
        } else {
            kept_in(kept15, self.at15, holds, limit)
        };
        assert(kept16.spec_all(every, limit));
        let kept17 = if self.spec_count(limit) <= 16 {
            kept16
        } else {
            kept_in(kept16, self.at16, holds, limit)
        };
        assert(kept17.spec_all(every, limit));
        let kept18 = if self.spec_count(limit) <= 17 {
            kept17
        } else {
            kept_in(kept17, self.at17, holds, limit)
        };
        assert(kept18.spec_all(every, limit));
        let kept19 = if self.spec_count(limit) <= 18 {
            kept18
        } else {
            kept_in(kept18, self.at18, holds, limit)
        };
        assert(kept19.spec_all(every, limit));
        let kept20 = if self.spec_count(limit) <= 19 {
            kept19
        } else {
            kept_in(kept19, self.at19, holds, limit)
        };
        assert(kept20.spec_all(every, limit));
        let kept21 = if self.spec_count(limit) <= 20 {
            kept20
        } else {
            kept_in(kept20, self.at20, holds, limit)
        };
        assert(kept21.spec_all(every, limit));
        let kept22 = if self.spec_count(limit) <= 21 {
            kept21
        } else {
            kept_in(kept21, self.at21, holds, limit)
        };
        assert(kept22.spec_all(every, limit));
        let kept23 = if self.spec_count(limit) <= 22 {
            kept22
        } else {
            kept_in(kept22, self.at22, holds, limit)
        };
        assert(kept23.spec_all(every, limit));
        let kept24 = if self.spec_count(limit) <= 23 {
            kept23
        } else {
            kept_in(kept23, self.at23, holds, limit)
        };
        assert(kept24.spec_all(every, limit));
        let kept25 = if self.spec_count(limit) <= 24 {
            kept24
        } else {
            kept_in(kept24, self.at24, holds, limit)
        };
        assert(kept25.spec_all(every, limit));
        let kept26 = if self.spec_count(limit) <= 25 {
            kept25
        } else {
            kept_in(kept25, self.at25, holds, limit)
        };
        assert(kept26.spec_all(every, limit));
        let kept27 = if self.spec_count(limit) <= 26 {
            kept26
        } else {
            kept_in(kept26, self.at26, holds, limit)
        };
        assert(kept27.spec_all(every, limit));
        let kept28 = if self.spec_count(limit) <= 27 {
            kept27
        } else {
            kept_in(kept27, self.at27, holds, limit)
        };
        assert(kept28.spec_all(every, limit));
        let kept29 = if self.spec_count(limit) <= 28 {
            kept28
        } else {
            kept_in(kept28, self.at28, holds, limit)
        };
        assert(kept29.spec_all(every, limit));
        let kept30 = if self.spec_count(limit) <= 29 {
            kept29
        } else {
            kept_in(kept29, self.at29, holds, limit)
        };
        assert(kept30.spec_all(every, limit));
        let kept31 = if self.spec_count(limit) <= 30 {
            kept30
        } else {
            kept_in(kept30, self.at30, holds, limit)
        };
        assert(kept31.spec_all(every, limit));
        let kept32 = if self.spec_count(limit) <= 31 {
            kept31
        } else {
            kept_in(kept31, self.at31, holds, limit)
        };
        assert(kept32.spec_all(every, limit));
        assert(kept32 == self.spec_without(holds, limit));
    }

    /// The list with one more element is one longer, unless it holds its bound or `CAPACITY`.
    broadcast proof fn lemma_with_one_more(self, element: T, limit: usize)
        ensures
            #[trigger] self.spec_with(element, limit).len == if self.len < limit && self.len
                < CAPACITY {
                self.len + 1
            } else {
                self.len as int
            },
    {
    }

    /// What every element of the list satisfies, every element of the list with one more
    /// element that satisfies it satisfies.
    broadcast proof fn lemma_with_keeps_all(
        self,
        element: T,
        every: spec_fn(T) -> bool,
        limit: usize,
    )
        requires
            self.spec_all(every, limit),
            every(element),
        ensures
            #[trigger] self.spec_with(element, limit).spec_all(every, limit),
    {
    }

    /// The list with every element that satisfies `holds` replaced by what `by` gives of it, the
    /// others as they were, in the same order: it holds as many as the list did.
    pub open spec fn spec_replacing(
        self,
        holds: spec_fn(T) -> bool,
        by: spec_fn(T) -> T,
        limit: usize,
    ) -> List<T> {
        List {
            at0: if self.spec_count(limit) <= 0 {
                self.at0
            } else {
                replaced_in(self.at0, holds, by)
            },
            at1: if self.spec_count(limit) <= 1 {
                self.at1
            } else {
                replaced_in(self.at1, holds, by)
            },
            at2: if self.spec_count(limit) <= 2 {
                self.at2
            } else {
                replaced_in(self.at2, holds, by)
            },
            at3: if self.spec_count(limit) <= 3 {
                self.at3
            } else {
                replaced_in(self.at3, holds, by)
            },
            at4: if self.spec_count(limit) <= 4 {
                self.at4
            } else {
                replaced_in(self.at4, holds, by)
            },
            at5: if self.spec_count(limit) <= 5 {
                self.at5
            } else {
                replaced_in(self.at5, holds, by)
            },
            at6: if self.spec_count(limit) <= 6 {
                self.at6
            } else {
                replaced_in(self.at6, holds, by)
            },
            at7: if self.spec_count(limit) <= 7 {
                self.at7
            } else {
                replaced_in(self.at7, holds, by)
            },
            at8: if self.spec_count(limit) <= 8 {
                self.at8
            } else {
                replaced_in(self.at8, holds, by)
            },
            at9: if self.spec_count(limit) <= 9 {
                self.at9
            } else {
                replaced_in(self.at9, holds, by)
            },
            at10: if self.spec_count(limit) <= 10 {
                self.at10
            } else {
                replaced_in(self.at10, holds, by)
            },
            at11: if self.spec_count(limit) <= 11 {
                self.at11
            } else {
                replaced_in(self.at11, holds, by)
            },
            at12: if self.spec_count(limit) <= 12 {
                self.at12
            } else {
                replaced_in(self.at12, holds, by)
            },
            at13: if self.spec_count(limit) <= 13 {
                self.at13
            } else {
                replaced_in(self.at13, holds, by)
            },
            at14: if self.spec_count(limit) <= 14 {
                self.at14
            } else {
                replaced_in(self.at14, holds, by)
            },
            at15: if self.spec_count(limit) <= 15 {
                self.at15
            } else {
                replaced_in(self.at15, holds, by)
            },
            at16: if self.spec_count(limit) <= 16 {
                self.at16
            } else {
                replaced_in(self.at16, holds, by)
            },
            at17: if self.spec_count(limit) <= 17 {
                self.at17
            } else {
                replaced_in(self.at17, holds, by)
            },
            at18: if self.spec_count(limit) <= 18 {
                self.at18
            } else {
                replaced_in(self.at18, holds, by)
            },
            at19: if self.spec_count(limit) <= 19 {
                self.at19
            } else {
                replaced_in(self.at19, holds, by)
            },
            at20: if self.spec_count(limit) <= 20 {
                self.at20
            } else {
                replaced_in(self.at20, holds, by)
            },
            at21: if self.spec_count(limit) <= 21 {
                self.at21
            } else {
                replaced_in(self.at21, holds, by)
            },
            at22: if self.spec_count(limit) <= 22 {
                self.at22
            } else {
                replaced_in(self.at22, holds, by)
            },
            at23: if self.spec_count(limit) <= 23 {
                self.at23
            } else {
                replaced_in(self.at23, holds, by)
            },
            at24: if self.spec_count(limit) <= 24 {
                self.at24
            } else {
                replaced_in(self.at24, holds, by)
            },
            at25: if self.spec_count(limit) <= 25 {
                self.at25
            } else {
                replaced_in(self.at25, holds, by)
            },
            at26: if self.spec_count(limit) <= 26 {
                self.at26
            } else {
                replaced_in(self.at26, holds, by)
            },
            at27: if self.spec_count(limit) <= 27 {
                self.at27
            } else {
                replaced_in(self.at27, holds, by)
            },
            at28: if self.spec_count(limit) <= 28 {
                self.at28
            } else {
                replaced_in(self.at28, holds, by)
            },
            at29: if self.spec_count(limit) <= 29 {
                self.at29
            } else {
                replaced_in(self.at29, holds, by)
            },
            at30: if self.spec_count(limit) <= 30 {
                self.at30
            } else {
                replaced_in(self.at30, holds, by)
            },
            at31: if self.spec_count(limit) <= 31 {
                self.at31
            } else {
                replaced_in(self.at31, holds, by)
            },
            len: self.len,
        }
    }

    /// The list with every element that satisfies a condition replaced, as code: `test` is the
    /// condition as code and `holds` as a formula, `make` the replacement as code and `by` as a
    /// formula, which the caller proves agree.
    pub fn replacing<F: Fn(T) -> bool, G: Fn(T) -> T>(
        self,
        test: F,
        Ghost(holds): Ghost<spec_fn(T) -> bool>,
        make: G,
        Ghost(by): Ghost<spec_fn(T) -> T>,
        limit: usize,
    ) -> (replacing: List<T>)
        requires
            forall|element: T| #[trigger] test.requires((element,)),
            forall|element: T, found: bool|
                test.ensures((element,), found) ==> found == holds(element),
            forall|element: T| #[trigger] make.requires((element,)),
            forall|element: T, made: T| make.ensures((element,), made) ==> made == by(element),
        ensures
            replacing == self.spec_replacing(holds, by, limit),
    {
        let count = self.counted(limit);
        let mut after = self;
        if count > 0 {
            after.at0 = replace_in(self.at0, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 1 {
            after.at1 = replace_in(self.at1, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 2 {
            after.at2 = replace_in(self.at2, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 3 {
            after.at3 = replace_in(self.at3, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 4 {
            after.at4 = replace_in(self.at4, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 5 {
            after.at5 = replace_in(self.at5, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 6 {
            after.at6 = replace_in(self.at6, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 7 {
            after.at7 = replace_in(self.at7, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 8 {
            after.at8 = replace_in(self.at8, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 9 {
            after.at9 = replace_in(self.at9, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 10 {
            after.at10 = replace_in(self.at10, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 11 {
            after.at11 = replace_in(self.at11, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 12 {
            after.at12 = replace_in(self.at12, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 13 {
            after.at13 = replace_in(self.at13, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 14 {
            after.at14 = replace_in(self.at14, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 15 {
            after.at15 = replace_in(self.at15, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 16 {
            after.at16 = replace_in(self.at16, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 17 {
            after.at17 = replace_in(self.at17, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 18 {
            after.at18 = replace_in(self.at18, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 19 {
            after.at19 = replace_in(self.at19, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 20 {
            after.at20 = replace_in(self.at20, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 21 {
            after.at21 = replace_in(self.at21, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 22 {
            after.at22 = replace_in(self.at22, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 23 {
            after.at23 = replace_in(self.at23, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 24 {
            after.at24 = replace_in(self.at24, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 25 {
            after.at25 = replace_in(self.at25, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 26 {
            after.at26 = replace_in(self.at26, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 27 {
            after.at27 = replace_in(self.at27, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 28 {
            after.at28 = replace_in(self.at28, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 29 {
            after.at29 = replace_in(self.at29, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 30 {
            after.at30 = replace_in(self.at30, &test, Ghost(holds), &make, Ghost(by));
        }
        if count > 31 {
            after.at31 = replace_in(self.at31, &test, Ghost(holds), &make, Ghost(by));
        }
        after
    }

    /// The list with some elements replaced holds as many as the list did.
    pub broadcast proof fn lemma_replacing_holds_as_many(
        self,
        holds: spec_fn(T) -> bool,
        by: spec_fn(T) -> T,
        limit: usize,
    )
        ensures
            #[trigger] self.spec_replacing(holds, by, limit).spec_count(limit) == self.spec_count(
                limit,
            ),
    {
    }

    /// What every element of the list satisfies, every element of the list with some replaced
    /// satisfies, when what replaces an element that satisfies it satisfies it too.
    pub proof fn lemma_replacing_keeps_all(
        self,
        holds: spec_fn(T) -> bool,
        by: spec_fn(T) -> T,
        every: spec_fn(T) -> bool,
        limit: usize,
    )
        requires
            self.spec_all(every, limit),
            forall|element: T| holds(element) && every(element) ==> #[trigger] every(by(element)),
        ensures
            self.spec_replacing(holds, by, limit).spec_all(every, limit),
    {
    }

    /// The first element that satisfies `holds` satisfies it, where some element does; where none
    /// does, it is `otherwise`.
    pub broadcast proof fn lemma_first_satisfies(
        self,
        holds: spec_fn(T) -> bool,
        otherwise: T,
        limit: usize,
    )
        ensures
            self.spec_any(holds, limit) ==> holds(
                #[trigger] self.spec_first(holds, otherwise, limit),
            ),
            !self.spec_any(holds, limit) ==> self.spec_first(holds, otherwise, limit) == otherwise,
    {
    }

    /// What every element of the list satisfies, the first element that satisfies a condition
    /// satisfies, where some element does or `otherwise` satisfies it too.
    pub broadcast proof fn lemma_first_keeps_all(
        self,
        holds: spec_fn(T) -> bool,
        otherwise: T,
        every: spec_fn(T) -> bool,
        limit: usize,
    )
        requires
            #[trigger] self.spec_all(every, limit),
            self.spec_any(holds, limit) || every(otherwise),
        ensures
            every(#[trigger] self.spec_first(holds, otherwise, limit)),
    {
    }
}

/// What an invariant of a domain needs most of a list without some elements or with some
/// replaced: it holds no more than the list did, and what every element satisfied, every element
/// of the list without some still satisfies. The blocks use it in the proofs of a block that
/// writes `without` or `replacing`.
pub broadcast group group_list {
    List::lemma_without_holds_no_more,
    List::lemma_without_keeps_all,
    List::lemma_replacing_holds_as_many,
    List::lemma_first_satisfies,
    List::lemma_first_keeps_all,
}

} // verus!

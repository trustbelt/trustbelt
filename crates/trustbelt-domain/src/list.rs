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
//! condition (`all` is false, `any` does not find it) and adds nothing to a sum. Every operation
//! is total: the code gives exactly what the formula says for every list. A domain makes lists
//! only with `EMPTY` and `with`, and reads no field.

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
}

} // verus!

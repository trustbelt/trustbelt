//! A bay of the yard: rented, made narrower and vacated, and the arguments of a product the
//! blocks name after `proved by`.

use crate::values::Metres;
use trustbelt_macros::{aggregate, command};
use vstd::prelude::*;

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
pub proof fn lemma_a_rented_bay_fits_the_yard(before: Bay, after: Bay)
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
pub proof fn lemma_a_narrower_bay_covers_less(before: Bay, after: Bay)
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

} // verus!

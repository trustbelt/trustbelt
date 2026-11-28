//! A bay of the yard rented, made narrower and vacated.

#[cfg(verus_only)]
use crate::context::{Actor, Awaited, DomainEvent, External, Hire, Rejection, group_context};
#[cfg(verus_only)]
use crate::values::{BayId, Metres};
#[cfg(verus_only)]
use crate::yard::{
    Bay, BayEvent, Narrow, NarrowEvent, Rent, RentEvent, RentedBay, Vacate, VacateEvent,
};
use trustbelt_macros::scenario;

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

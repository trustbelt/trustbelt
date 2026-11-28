//! A rack stocked, a tool taken off it and a tool repriced on it.

#[cfg(verus_only)]
use crate::context::{Actor, Awaited, DomainEvent, External, Hire, Rejection, group_context};
#[cfg(verus_only)]
use crate::rack::{
    Rack, RackEvent, Reprice, RepriceEvent, Stock, StockEvent, Withdraw, WithdrawEvent,
};
#[cfg(verus_only)]
use crate::values::{Money, RackId, Tool, ToolId, Tools};
use trustbelt_macros::scenario;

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

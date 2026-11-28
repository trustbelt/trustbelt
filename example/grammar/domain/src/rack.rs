//! A rack of tools: stocked, a tool taken off it and a tool repriced on it, by a condition.

use crate::values::{Money, Tool, ToolId, Tools};
use trustbelt_macros::{aggregate, command};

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

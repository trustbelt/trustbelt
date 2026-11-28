//! The racks of the tool hire: the tools staff stock, each at its rate. No other context reads
//! them, and they read none: in the tool hire they stand untied.

use hire_values::{Rate, ToolId};
use trustbelt_macros::{aggregate, bounded_context, command, scenario};

aggregate! {
    /// A tool on a rack.
    Tool {
        /// Not stocked yet.
        NotStocked,
        /// On a rack, hired out at its rate.
        Stocked { rate: Rate },
    }
    handles: Stock,
    initial: NotStocked,
    terminal: none,
    may become {
        NotStocked => itself | Stocked,
        Stocked(before) => itself(after): after.rate == before.rate,
    }
}

command! {
    /// Staff put a tool on a rack, at its rate.
    Stock { rate: Rate } creates Tool;

    events {
        /// The tool is stocked.
        Stocked { rate: Rate }: NotStocked => Stocked { rate },
    }
    errors: none,

    decide {
        NotStocked => Stocked { rate: command.rate },
    }

    examples {
        Stocked: given NotStocked, when Stock { rate: Rate(5) };
    }
}

bounded_context! {
    /// The tools of the tool hire, by their number.
    Racks {
        tools: Tool by ToolId,
    }

    actors {
        /// A member of staff, signed in.
        Staff,
    }

    commands {
        external Stock(id) creates tools, sent by Staff, facts: none,
            shown by a_tool_is_stocked;
    }

    requests {
        /// Tell staff a tool is on a rack.
        TellStaff(ToolId), answered by nothing;
    }

    waiting {
        Tool(id) {
            Stocked => nothing;
        }
    }

    policies {
        Tool(id) {
            Stock::Stocked => outside TellStaff(id);
        }
    }

    invariants: none,

    open: nothing,
}

scenario! {
    /// Staff stock the first tool at five pence a day.
    a_tool_is_stocked {
        given:   initial,
        when:    Staff sends Stock(ToolId(1)) { rate: Rate(5) },
        then:    Racks { tools: { ToolId(1) => Tool::Stocked { rate: Rate(5) } } },
        events:  [Tool(ToolId(1)): Stock::Stocked { rate: Rate(5) }],
        outside: [TellStaff(ToolId(1))],
        reply:   Done,
    }
}

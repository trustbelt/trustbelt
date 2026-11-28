//! The payment of a collection and the till it settles into.

use crate::values::Money;
use trustbelt_macros::{aggregate, command};

aggregate! {
    /// What was paid for one collected booking.
    Payment of one state { amount: Money },
    handles: Take,
    initial: Payment { amount: Money::ZERO },
    terminal: none,
    may become {
        Payment => itself,
    }
}

aggregate! {
    /// A till: what it has taken. Staff open it, and every collection settles into it later.
    Till of one state { takings: Money }
        invariant takings <= Money::LIMIT
        refuses { takings: Money(2000000) },
    handles: Open, Settle,
    initial: Till { takings: Money::ZERO },
    terminal: none,
    may become {
        Till(before) => itself(after): before.takings <= after.takings,
    }
}

command! {
    /// The payment for a collected booking.
    Take { amount: Money } creates Payment;

    events {
        /// The payment is taken, of the amount the command carries.
        Taken { amount: Money }: Payment => Payment { amount },
    }
    errors: none,

    decide {
        Payment => Taken { amount: command.amount },
    }

    examples {
        Taken: given Payment { amount: Money::ZERO }, when Take { amount: Money(5) };
    }
}

command! {
    /// Staff open a till.
    Open creates Till;

    events {
        /// The till is opened, holding what it held: nothing, for a new one.
        Opened: Till(till) => Till { takings: till.takings },
    }
    errors: none,

    decide {
        Till => Opened,
    }

    examples {
        Opened: given Till { takings: Money::ZERO }, when Open;
    }
}

command! {
    /// A collection settled into the till.
    Settle { amount: Money } changes Till;

    events {
        /// The amount is added to the till's takings.
        Settled { amount: Money }: Till(till) => Till { takings: till.takings.plus(amount) },
    }
    errors {
        /// The till would go over its limit.
        Full,
    }

    decide {
        Till(till) =>
            if till.takings.can_take(command.amount) { Settled { amount: command.amount } }
            else { reject Full },
    }

    examples {
        Settled:     given Till { takings: Money::ZERO }, when Settle { amount: Money(5) };
        reject Full: given Till { takings: Money::LIMIT }, when Settle { amount: Money(5) };
    }
}

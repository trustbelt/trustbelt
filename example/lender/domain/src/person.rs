//! A person the lender knows, and their registration.

use crate::facts::PanUse;
#[cfg(verus_only)]
use crate::value_objects::DigestHalf;
use crate::value_objects::PanDigest;
use trustbelt_macros::{aggregate, bounded_context, command};

aggregate! {
    /// A person: not registered yet, so the lender knows nothing of them, or registered with the
    /// digest of their PAN.
    Person {
        /// Not registered: the lender knows nothing of this person.
        NotRegistered,
        /// Registered with the digest of their PAN, which never changes.
        Registered { pan: PanDigest },
    }
    handles: Register,
    initial: NotRegistered,
    terminal: none,
    may become {
        NotRegistered => itself | Registered,
        // The PAN of a registered person never changes. The lender identifies a person by it, so
        // a changed PAN would make them a different person under the same record.
        Registered(before) => itself(after): after.pan == before.pan,
    }
}

command! {
    /// A person registers with the digest of their PAN, carrying whether someone already
    /// registered it; the unit of work checks the fact against every registered person.
    Register { pan: PanDigest, taken: PanUse from facts } creates Person;

    events {
        /// The person is registered with their PAN.
        Registered { pan: PanDigest }: NotRegistered => Registered { pan },
    }
    errors {
        /// A PAN belongs to one person: two records with the same PAN would let one person hold
        /// two loans at once.
        PanTaken,
    }

    decide {
        NotRegistered =>
            if command.taken == PanUse::Taken { reject PanTaken }
            else { Registered { pan: command.pan } },
    }

    examples {
        let register = Register { pan: PanDigest { high: DigestHalf(1), low: DigestHalf(2) }, taken: PanUse::Free };

        Registered:      given NotRegistered, when register;
        reject PanTaken: given NotRegistered, when Register { taken: PanUse::Taken, ..register };
    }
}

bounded_context! {
    /// What the lender does with a person: the system registers them, once for each PAN.
    part people of Lender;

    commands {
        /// Whether a registered person holds the PAN already, as the command says: the fact walks
        /// every person.
        external Register(id) creates people, sent by System,
            facts: (command.taken == PanUse::Taken) == people.any(|person| match person {
                Registered(registered) => registered.pan == command.pan,
                NotRegistered => false,
            }),
            shown by registering_records_the_person;
    }

    waiting {
        Person(id) {
            Registered => nothing;
        }
    }

    policies {
        Person(id) {
            Register::Registered => nothing;
        }
    }
}

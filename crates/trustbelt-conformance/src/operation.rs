//! The operations of a run, and how a random sequence of them is drawn.
//!
//! The sequence is drawn by `proptest-state-machine`: the generator's state is a `Plan`, which
//! remembers how many identifiers were used and what the domain's own plan learned, so that a
//! command sent again comes only after one was sent and commands aim at what earlier commands
//! created. Shrinking removes operations and keeps a sequence whose preconditions hold.
//!
//! An operation names earlier things by a number (`pick`) that the run reads modulo what exists
//! when it gets there, so a sequence stays meaningful after shrinking.

use crate::model::{Call, Model};
use core::marker::PhantomData;
use proptest::prelude::{Just, any};
use proptest::prop_oneof;
use proptest::sample::select;
use proptest::strategy::{BoxedStrategy, Strategy};
use proptest_state_machine::ReferenceStateMachine;

/// What another writer carries out between the opening of a unit of work and its write.
#[derive(Clone, Copy, Debug)]
pub enum Alongside<Actor, External> {
    /// Another command, under an identifier of its own.
    Other(Call<Actor, External>),
    /// The same command under the same identifier, as an actor that sent it twice at once: the
    /// repeat must answer the reply the other writer stored.
    Twin,
    /// Another command under the same identifier: the repeat must answer `IdentifierTaken` when
    /// the other writer stored a reply.
    Rival(Call<Actor, External>),
}

/// What the store that misbehaves on purpose does while an operation's command is carried out.
#[derive(Clone, Copy, Debug)]
pub struct Trouble<Actor, External> {
    /// How many writes fail with a conflict.
    pub conflicts: u8,
    /// What another writer carries out at the first write, which then fails.
    pub between: Option<Alongside<Actor, External>>,
}

/// One operation of a run.
#[derive(Clone, Copy, Debug)]
pub enum Operation<Actor, External> {
    /// A command under a new identifier.
    Send {
        call: Call<Actor, External>,
        trouble: Trouble<Actor, External>,
    },
    /// An identifier used before, a command's or an answer's, sent again with the same command
    /// and actor.
    Resend { pick: usize },
    /// An identifier used before, sent with another command.
    Reuse {
        pick: usize,
        call: Call<Actor, External>,
    },
    /// An identifier used before, sent with the same command by another actor (`Model::ACTORS`,
    /// from `actor` on).
    OtherActor { pick: usize, actor: usize },
    /// An actor sends a command under the identifier of the answer to a place.
    Reserved {
        place: u8,
        call: Call<Actor, External>,
    },
    /// The first request not delivered is delivered.
    Deliver,
    /// A place this far past the end of the outbox is delivered: nothing changes.
    DeliverBeyond { past: u8 },
    /// A delivered request that has answers is answered through `answer`.
    Answer {
        pick: usize,
        choice: usize,
        trouble: Trouble<Actor, External>,
    },
    /// A place this far past the end of the outbox is answered: there is no request there.
    AnswerBeyond {
        past: u8,
        call: Call<Actor, External>,
    },
    /// A delivered request is answered through `answer` with a command drawn as an actor's: one
    /// that does not answer the request is refused (`NotAnAnswer`).
    Misanswer {
        pick: usize,
        call: Call<Actor, External>,
    },
}

/// An operation of the run of the domain `M`.
pub type OperationOf<M> = Operation<<M as Model>::Actor, <M as Model>::External>;

/// What the generator knows while it draws a sequence.
#[derive(Clone, Debug)]
pub struct Plan<P> {
    /// How many identifiers the operations so far may have used.
    pub used: usize,
    /// What the domain's generator learned.
    pub domain: P,
}

/// The generator of a run's sequences for the domain `M`.
pub struct Generation<M>(PhantomData<M>);

fn trouble<M: Model>(
    plan: &M::Plan,
) -> impl Strategy<Value = Trouble<M::Actor, M::External>> + use<M> {
    let most = M::TRIES.count.saturating_add(1);
    let conflicts = prop_oneof![
        12 => Just(0_u8),
        2 => 1..=M::TRIES.count.max(1),
        1 => Just(most),
    ];
    let between = prop_oneof![
        24 => Just(None),
        2 => M::draw(plan).prop_map(|call| Some(Alongside::Other(call))),
        1 => Just(Some(Alongside::Twin)),
        1 => M::draw(plan).prop_map(|call| Some(Alongside::Rival(call))),
    ];
    (conflicts, between).prop_map(|(conflicts, between)| Trouble { conflicts, between })
}

/// How many identifiers of its own the command in between uses.
fn own_identifiers<Actor, External>(trouble: &Trouble<Actor, External>) -> usize {
    match trouble.between {
        Some(Alongside::Other(_)) => 1,
        Some(Alongside::Twin | Alongside::Rival(_)) | None => 0,
    }
}

impl<M: Model> ReferenceStateMachine for Generation<M> {
    type State = Plan<M::Plan>;
    type Transition = OperationOf<M>;

    fn init_state() -> BoxedStrategy<Self::State> {
        Just(Plan {
            used: 0,
            domain: M::plan(),
        })
        .boxed()
    }

    fn transitions(state: &Self::State) -> BoxedStrategy<Self::Transition> {
        // The command in between is drawn from what the generator knows after the command itself,
        // so that it can aim at what the command creates: the repeat then meets a changed bounded
        // context.
        let domain = state.domain.clone();
        let send = M::draw(&state.domain)
            .prop_flat_map(move |call| {
                let mut after = domain.clone();
                M::planned(&mut after, &call);
                (Just(call), trouble::<M>(&after))
            })
            .prop_map(|(call, trouble)| Operation::Send { call, trouble });
        let answer = (any::<usize>(), any::<usize>(), trouble::<M>(&state.domain)).prop_map(
            |(pick, choice, trouble)| Operation::Answer {
                pick,
                choice,
                trouble,
            },
        );
        let reserved = (0_u8..4, M::draw(&state.domain))
            .prop_map(|(place, call)| Operation::Reserved { place, call });
        let deliver_beyond = (0_u8..3).prop_map(|past| Operation::DeliverBeyond { past });
        let answer_beyond = (0_u8..3, M::draw(&state.domain))
            .prop_map(|(past, call)| Operation::AnswerBeyond { past, call });
        let misanswer = (any::<usize>(), M::draw(&state.domain))
            .prop_map(|(pick, call)| Operation::Misanswer { pick, call });
        if state.used == 0 {
            return prop_oneof![
                8 => send,
                6 => Just(Operation::Deliver),
                6 => answer,
                1 => reserved,
                1 => deliver_beyond,
                1 => answer_beyond,
                1 => misanswer,
            ]
            .boxed();
        }
        let resend = any::<usize>().prop_map(|pick| Operation::Resend { pick });
        let reuse = (any::<usize>(), M::draw(&state.domain))
            .prop_map(|(pick, call)| Operation::Reuse { pick, call });
        let indexes: Vec<usize> = (0..M::ACTORS.len()).collect();
        let other_actor = (any::<usize>(), select(indexes))
            .prop_map(|(pick, actor)| Operation::OtherActor { pick, actor });
        prop_oneof![
            11 => send,
            6 => Just(Operation::Deliver),
            6 => answer,
            2 => resend,
            1 => reuse,
            1 => other_actor,
            1 => reserved,
            1 => deliver_beyond,
            1 => answer_beyond,
            1 => misanswer,
        ]
        .boxed()
    }

    fn apply(mut state: Self::State, transition: &Self::Transition) -> Self::State {
        match transition {
            Operation::Send { call, trouble } => {
                M::planned(&mut state.domain, call);
                state.used += 1 + own_identifiers(trouble);
                if let Some(Alongside::Other(other)) = &trouble.between {
                    M::planned(&mut state.domain, other);
                }
            }
            Operation::Answer {
                pick: _,
                choice: _,
                trouble,
            } => {
                state.used += 1 + own_identifiers(trouble);
                if let Some(Alongside::Other(other)) = &trouble.between {
                    M::planned(&mut state.domain, other);
                }
            }
            Operation::Resend { pick: _ }
            | Operation::Reuse { pick: _, call: _ }
            | Operation::OtherActor { pick: _, actor: _ }
            | Operation::Reserved { place: _, call: _ }
            | Operation::Deliver
            | Operation::DeliverBeyond { past: _ }
            | Operation::AnswerBeyond { past: _, call: _ } => {}
            // A command that answers the request is carried out and may create what later
            // commands aim at, as an answer does.
            Operation::Misanswer { pick: _, call } => {
                state.used += 1;
                M::planned(&mut state.domain, call);
            }
        }
        state
    }

    fn preconditions(state: &Self::State, transition: &Self::Transition) -> bool {
        match transition {
            Operation::Resend { pick: _ }
            | Operation::Reuse { pick: _, call: _ }
            | Operation::OtherActor { pick: _, actor: _ } => state.used > 0,
            Operation::Send {
                call: _,
                trouble: _,
            }
            | Operation::Reserved { place: _, call: _ }
            | Operation::Deliver
            | Operation::DeliverBeyond { past: _ }
            | Operation::Answer {
                pick: _,
                choice: _,
                trouble: _,
            }
            | Operation::AnswerBeyond { past: _, call: _ }
            | Operation::Misanswer { pick: _, call: _ } => true,
        }
    }
}

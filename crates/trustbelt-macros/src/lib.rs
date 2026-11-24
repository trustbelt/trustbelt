//! The macros a TrustBelt domain is written in. Each one hands its input to `trustbelt-dsl`,
//! which parses it and writes the implementations of the frame's traits inside `verus!`, so that
//! Verus proves what a macro writes against the frame's obligations.

use proc_macro::TokenStream;

/// The types of the numbers and texts of a domain, with their constants and operations.
#[proc_macro]
pub fn value_objects(input: TokenStream) -> TokenStream {
    trustbelt_dsl::value_objects(input.into()).into()
}

/// An aggregate: its states, their invariants, where it starts and ends, and what no event changes.
#[proc_macro]
pub fn aggregate(input: TokenStream) -> TokenStream {
    trustbelt_dsl::aggregate(input.into()).into()
}

/// A command: its events, its errors, the decision and an example of each.
#[proc_macro]
pub fn command(input: TokenStream) -> TokenStream {
    trustbelt_dsl::command(input.into()).into()
}

/// The bounded context: its tables, actors, commands, requests, the policy of each event, and its
/// invariants; or a part of it, written in another file of the crate (`part loans of Lender;`),
/// which the block that declares the context names in `parts` and reads where it stands.
#[proc_macro]
pub fn bounded_context(input: TokenStream) -> TokenStream {
    trustbelt_dsl::bounded_context(input.into()).into()
}

/// A scenario: a context, a command, and what carrying it out gives.
#[proc_macro]
pub fn scenario(input: TokenStream) -> TokenStream {
    trustbelt_dsl::scenario(input.into()).into()
}

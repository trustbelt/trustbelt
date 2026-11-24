//! What Verus says where an obligation a block writes at the author's line fails.
//!
//! A block writes the obligations an author's text can break as assertions at the line of the
//! text they are about: the value `refuses` of a state, an arrow, an example, a row of `steps
//! left` or of `policies`, a part of a scenario's ending, the arithmetic an operation of a number
//! gives (that it stays inside its integer). Each carries a message of its own in the words of the
//! block, Verus's `#[verifier::custom_err("..")]`, which Verus prints in place of its bare
//! `assertion failed`, at the same line. The attribute is metadata: Verus proves the condition it
//! stands on exactly as it would without it, and `--no-cheating` accepts it.
//!
//! `docs/failures.md` quotes each message, with what it means and what to do; a test of the tool
//! (`each_message_the_page_of_failures_quotes_is_read_by_a_test`) finds each quote in the tests
//! that read the message from a run. A message changed here is changed there too.
//!
//! A lemma's `ensures` takes no message: Verus then does not give the clause to the lemmas that
//! call it (the pinned release guards a clause with a message by a label the solver may leave
//! false), so a lemma of a scenario asserts each of its parts at the end of its body, with the
//! message, and states it in `ensures` without one.
//!
//! Verus does not open a condition that carries a message (`--expand-errors` shows it as
//! `with_diagnostic(..)`), so `trustbelt verify --explain` sets [`EXPLAINING`] for the build it
//! runs, and the blocks then write each condition bare, for Verus to open into its parts.

use proc_macro2::{Group, Span, TokenStream, TokenTree};
use quote::quote_spanned;

/// The variable of the environment that `trustbelt verify --explain` sets for the build it runs,
/// where the blocks write their conditions without a message, so that Verus opens each that fails
/// into its parts.
pub const EXPLAINING: &str = "TRUSTBELT_EXPLAIN";

/// Whether the build is one `trustbelt verify --explain` runs.
fn explaining() -> bool {
    std::env::var_os(EXPLAINING).is_some()
}

/// `assert(condition);` at `span`, which Verus reports as `message` where it fails. Every token of
/// the condition is placed at `span` and keeps how it resolves, so that Verus reports the
/// condition at the author's line even where the block wrote it of its own tokens.
pub(crate) fn assert(span: Span, message: &str, condition: &TokenStream) -> TokenStream {
    let condition = placed(condition, span);
    if explaining() {
        quote_spanned! {span=> assert(#condition); }
    } else {
        let text = syn::LitStr::new(message, span);
        quote_spanned! {span=> #[verifier::custom_err(#text)] assert(#condition); }
    }
}

/// The tokens, each placed at `span`, resolved as before.
fn placed(tokens: &TokenStream, span: Span) -> TokenStream {
    tokens
        .clone()
        .into_iter()
        .map(|tree| match tree {
            TokenTree::Group(group) => {
                let mut placed_group = Group::new(group.delimiter(), placed(&group.stream(), span));
                placed_group.set_span(group.span().located_at(span));
                TokenTree::Group(placed_group)
            }
            mut other => {
                other.set_span(other.span().located_at(span));
                other
            }
        })
        .collect()
}

/// The author's text of anything that is tokens, on one line, as a message quotes it.
pub(crate) fn code(tokens: &impl quote::ToTokens) -> String {
    crate::document::text::code(tokens)
}

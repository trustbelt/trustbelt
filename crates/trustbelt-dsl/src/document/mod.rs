//! The document generated from a domain's blocks: what a reader who has never seen the code reads
//! to understand how each aggregate moves, what happens when someone sends a command, and which
//! invariants hold. Markdown with Mermaid diagrams, in files: an index, `DOMAIN.md`, with the
//! whole bounded context, its invariants, its helper formulas and its value objects, and a file
//! for each aggregate in `DOMAIN/` beside it (`write.rs`), whatever the parts the context is
//! written in.
//!
//! It is a function of the blocks as this crate's own parser reads them and of the helper
//! formulas they name, and of nothing else: it does not expand a block, and of hand-written
//! `verus!` it reads only the names the blocks give after `proved by` and `shown by` and the helpers
//! the tool hands it (`ByHand`), each `spec fn` a block calls, directly or through another, with
//! its doc comment and as written; never a `proof fn`, nor the body of the code of a formula. It
//! transforms text only in the ways of `text.rs`. The blocks are read into a plain model
//! (`model.rs`), the processes are drawn from the model (`process.rs`), and the document is
//! written from both (`write.rs`), in the Mermaid forms of `mermaid.rs` and no other. The
//! document is never an input to a proof or a rule.

pub mod mermaid;
pub mod model;
pub mod process;
pub(crate) mod text;
pub mod tied;
mod write;

pub use model::{
    Block, ByHand, Helper, Lemma, Model, Refusal, SharedValues, calls, named_helpers,
    undocumented_helper, undocumented_shared_helper,
};
pub use write::{DIRECTORY, INDEX, Page, file_of, slug};

/// The model of a crate's blocks, given in the order of its files, and of the helper formulas
/// they name; `None` when the crate has no `bounded_context!`, whose document it would be.
pub fn model(package: &str, blocks: &[Block], by_hand: &ByHand) -> Result<Option<Model>, Refusal> {
    model::model(package, blocks, by_hand)
}

/// The document written from a model: the index first, then the file of each aggregate.
pub fn write(model: &Model) -> Result<Vec<Page>, Refusal> {
    write::write(model)
}

/// The document of a crate's blocks, given in the order of its files, and of the helper formulas
/// they name, the index first; `None` when the crate has no `bounded_context!`.
pub fn document(
    package: &str,
    blocks: &[Block],
    by_hand: &ByHand,
) -> Result<Option<Vec<Page>>, Refusal> {
    match model::model(package, blocks, by_hand)? {
        Some(model) => write::write(&model).map(Some),
        None => Ok(None),
    }
}

/// The document of a crate of shared values, given its blocks in the order of its files and its
/// helper formulas: one file, `DOMAIN.md`, of its values and its helpers; `None` when the crate
/// holds no block, or a block of a bounded context.
pub fn values_document(
    package: &str,
    blocks: &[Block],
    by_hand: &ByHand,
) -> Result<Option<Vec<Page>>, Refusal> {
    Ok(model::values_model(package, blocks, by_hand)?.map(|values| vec![write::values(&values)]))
}

#[cfg(test)]
mod complete;
#[cfg(test)]
mod tests;

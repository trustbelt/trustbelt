//! One block of a crate, read by its own parser: what the rule `known` (`across`), the document's
//! model and the shape the tool's rules read (`shape`) all start from, so that a block is read in
//! one place. Each reader then takes what it needs, and says in its own words what does not
//! parse.

use proc_macro2::{Ident, TokenStream};

use crate::aggregate::Aggregate;
use crate::bounded_context::{BoundedContext, Declaring, Part};
use crate::command::Command;
use crate::scenario::Scenario;
use crate::value_objects::ValueObjects;

/// A block as its parser reads it, or why it does not parse. A `bounded_context!` is read from
/// its head first, so that what it is stands even when the rest of it does not parse. Each block
/// read is boxed, as the blocks differ in size.
pub(crate) enum Parsed {
    ValueObjects(syn::Result<Box<ValueObjects>>),
    Aggregate(syn::Result<Box<Aggregate>>),
    Command(syn::Result<Box<Command>>),
    Scenario(syn::Result<Box<Scenario>>),
    /// A `bounded_context!` whose head does not parse.
    Headless(syn::Error),
    /// The block that declares a context: its name and each part its `parts` names, from its
    /// head, and the whole block.
    Declaring {
        name: Ident,
        parts: Vec<crate::PartPath>,
        read: syn::Result<Box<Declaring>>,
    },
    /// A part, `part loans of Lender;`: its name and its context's, from its head, and the whole
    /// part.
    Part {
        name: Ident,
        of: Ident,
        read: syn::Result<Box<Part>>,
    },
    /// `@gathered [..] { .. }`, the form only the blocks write, read as the whole context; refused
    /// while a part is still to visit.
    Gathered(syn::Result<Box<BoundedContext>>),
    /// A tie, `tie of Bookings to Members;`, read whole.
    Tie(syn::Result<Box<crate::tie::Tie>>),
    /// Several contexts joined, `Hire joins { .. }`, read whole.
    Joins(syn::Result<Box<crate::joins::Joins>>),
    /// A macro that is none of the frame's blocks.
    Other,
}

/// A block, given the name of its macro and its tokens, read by its own parser.
pub(crate) fn block(macro_name: &str, tokens: &TokenStream) -> Parsed {
    let tokens = tokens.clone();
    match macro_name {
        "value_objects" => Parsed::ValueObjects(syn::parse2(tokens).map(Box::new)),
        "aggregate" => Parsed::Aggregate(syn::parse2(tokens).map(Box::new)),
        "command" => Parsed::Command(syn::parse2(tokens).map(Box::new)),
        "scenario" => Parsed::Scenario(syn::parse2(tokens).map(Box::new)),
        "bounded_context" => match crate::bounded_context::head(tokens.clone()) {
            Err(error) => Parsed::Headless(error),
            Ok(crate::ContextBlock::Declaring { name, parts }) => Parsed::Declaring {
                name,
                parts,
                read: syn::parse2(tokens).map(Box::new),
            },
            Ok(crate::ContextBlock::Part { name, of }) => Parsed::Part {
                name,
                of,
                read: syn::parse2(tokens).map(Box::new),
            },
            Ok(crate::ContextBlock::Gathered) => {
                Parsed::Gathered(syn::parse2(tokens).map(Box::new))
            }
            Ok(crate::ContextBlock::Tie { .. }) => Parsed::Tie(syn::parse2(tokens).map(Box::new)),
            Ok(crate::ContextBlock::Joins { .. }) => {
                Parsed::Joins(syn::parse2(tokens).map(Box::new))
            }
        },
        _ => Parsed::Other,
    }
}

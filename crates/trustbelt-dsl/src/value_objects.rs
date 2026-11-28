//! `value_objects!`: every number and text of a domain has a type, with its constants and
//! operations.
//!
//! ```text
//! value_objects! {
//!     /// The number of an order.
//!     OrderId(u64);
//!     /// How many attempts to pay are left.
//!     Attempts(u8) {
//!         const THREE = 3;
//!         fn more_than_one(self) -> bool { self > 1 }
//!         fn one_fewer(self) -> Attempts { if self > 0 { self - 1 } else { self } }
//!         fn count(self) -> nat { self }
//!     }
//!     /// What the payment provider answered.
//!     Payment { Succeeded, Failed }
//!     /// Where the parcel goes.
//!     Address(Text);
//!     /// The lines of an order.
//!     Lines(List<Line>, at most 10);
//! }
//! ```
//!
//! A text (`Address(Text);`) wraps the frame's `trustbelt_domain::text::Text`, which a domain
//! stores, copies and compares and never looks into, so it has no operations. A list (`Lines(List<Line>,
//! at most 10);`) wraps the frame's `trustbelt_domain::list::List` of a value of the domain, with
//! the most it holds, at most the frame's `CAPACITY`; its operations are the frame's, written
//! for it with its bound, each a formula and code proved equal in the frame: `EMPTY`, `with`,
//! `count` (a measure), `is_empty`, `is_full`, `has`, `all`, `any`, `sum`, `without` and
//! `replacing`. Each reads the list through its bound, so that `count` is never more than the
//! bound, also of a list that arrives longer from an application that made it by hand. A list has
//! no places a domain names: `without` takes an element off and `replacing` puts another in its
//! place by a condition, as `all` and `any` read one.
//!
//! Inside an operation, `self` and every parameter of the type stand for the number they hold.
//! The operation is written once and becomes a formula, counting in mathematical integers, and
//! code, counting in the type's own integer, proved equal: the code must not overflow, which
//! Verus checks, and the formula's result is taken back into the type with `as`. An operation
//! that gives `nat` or `int` is a measure: a formula only.
//!
//! A number wraps one machine integer alone, so `Flag(bool)` is refused: a choice says what each
//! case means. A field of a record or of a variant and a parameter of an operation are values of
//! the domain, never a bare type (`fields::bare_in`), and an operation gives `bool` for a
//! condition, `nat` or `int` for a measure, or a value, never a bare integer.

use proc_macro2::{Delimiter, TokenStream};
use quote::{quote, quote_spanned};
use syn::parse::{Parse, ParseStream};
use syn::{Attribute, Ident, LitInt, Token, Type};

use crate::fields::{
    Bare, INTEGERS, Place, bare_in, declare, docs, documented, is_word, named_field, named_type,
    once, upper_camel,
};
use crate::formula::replaced;

pub(crate) struct ValueObjects {
    pub(crate) items: Vec<Value>,
}

pub(crate) enum Value {
    /// A number: a wrapper of one integer, its constants and its operations.
    Number(Box<Number>),
    /// A choice among names: an enum whose variants carry nothing, or values named by their
    /// fields (`Borrower { person: PersonId }`).
    Choice {
        docs: Vec<Attribute>,
        name: Ident,
        variants: Vec<Variant>,
    },
    /// A record: values held together, each named (`Terms { principal: Paise }`).
    Record {
        docs: Vec<Attribute>,
        name: Ident,
        fields: Vec<(Vec<Attribute>, Ident, Type)>,
    },
    /// A text, stored and compared and never looked into (`Address(Text);`).
    Text { docs: Vec<Attribute>, name: Ident },
    /// A list of a value of the domain, with the most it holds (`Lines(List<Line>, at most
    /// 10);`).
    List {
        docs: Vec<Attribute>,
        name: Ident,
        element: Box<Type>,
        most: LitInt,
    },
}

/// The most elements a list holds, the frame's `trustbelt_domain::list::CAPACITY`: a domain's
/// bound is at most this. A test holds the two to one number.
pub(crate) const LIST_CAPACITY: u64 = 32;

/// A variant of a choice: its doc comments, its name, and what it carries, each field with its
/// type.
type Variant = (Vec<Attribute>, Ident, Vec<(Ident, Type)>);

pub(crate) struct Number {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    pub(crate) holds: Type,
    pub(crate) constants: Vec<(Vec<Attribute>, Ident, LitInt)>,
    pub(crate) operations: Vec<Operation>,
}

pub(crate) struct Operation {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    pub(crate) parameters: Vec<(Ident, Type)>,
    pub(crate) gives: Type,
    /// The lemma written by hand after what the operation gives (`proved by lemma_..`), which
    /// the code calls first, with `self` and each parameter as the operation reads them, so that
    /// Verus sees that the code stays inside its integer and equals the formula.
    pub(crate) proved: Option<Ident>,
    pub(crate) body: TokenStream,
}

/// An operation with the lemma by hand its code calls, for the messages.
const PROVED_OPERATION: &str = "fn times(self, count: Pieces) -> Price proved by lemma_a_price_times_a_count_stays_within { if count >= 1 && self <= LIMIT / count { self * count } else { LIMIT } }";

impl Parse for ValueObjects {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let mut items = Vec::new();
        while !input.is_empty() {
            items.push(value(input)?);
        }
        Ok(ValueObjects { items })
    }
}

/// The forms of a value, for the messages.
const FORMS: &str =
    "OrderId(u64);    Payment { Succeeded, Failed }    Line { item: ItemId, quantity: Quantity }";

fn value(input: ParseStream<'_>) -> syn::Result<Value> {
    let docs = docs(input)?;
    let name = Place::new("value_objects", "in a value", FORMS)
        .name(input, "the name of a value after its doc comment")?;
    {
        use syn::ext::IdentExt;
        if name.unraw() == "Text" || name.unraw() == "List" {
            return Err(syn::Error::new(
                name.span(),
                format!(
                    "a value of the domain is not called `{name}`, the name of the frame's own \
                     type that a text or a list wraps: name it for what it means, as the shop's \
                     `Address(Text);` and `Lines(List<Line>, at most 10);`"
                ),
            ));
        }
    }
    if input.peek(syn::token::Paren) {
        let inside;
        syn::parenthesized!(inside in input);
        let place = Place::new(
            "value_objects",
            format!("in what `{name}` wraps"),
            format!("{name}(u64);    {name}(Text);    {name}(List<Line>, at most 10);"),
        );
        let holds = place.ty(&inside)?;
        if is_type(&holds, "Text") {
            if !inside.is_empty() {
                return Err(crate::fields::here(
                    &inside,
                    format!("a text holds nothing more: write it `{name}(Text);`"),
                ));
            }
            no_members(
                input,
                &name,
                "a text",
                "it is stored, copied and compared, and never looked into: it has no length, no characters and no way to join two",
            )?;
            return Ok(Value::Text { docs, name });
        }
        if let Some(element) = list_of(&holds) {
            let element = element.clone();
            let form = format!("`{name}(List<{}>, at most 10);`", quote! { #element });
            if !inside.peek(Token![,]) {
                return Err(syn::Error::new(
                    syn::spanned::Spanned::span(&holds),
                    format!(
                        "a list states the most it holds, so that its code can neither overflow \
                         nor run without end: write {form}, with the most it may hold, at most \
                         {LIST_CAPACITY}"
                    ),
                ));
            }
            let _comma: Token![,] = inside.parse()?;
            let bound = format!("a list states the most it holds after `at most`, as in {form}");
            crate::fields::word(&inside, "at", &bound)?;
            crate::fields::word(&inside, "most", &bound)?;
            let most: LitInt = inside
                .parse()
                .map_err(|e| syn::Error::new(e.span(), &bound))?;
            let value: u64 = most.base10_parse()?;
            if value == 0 || value > LIST_CAPACITY || !most.suffix().is_empty() {
                // More than the frame holds in place is a table, which holds any number.
                let larger = if value > LIST_CAPACITY {
                    format!(
                        ". More elements than {LIST_CAPACITY} are a table of the bounded context, \
                         one aggregate for each, keyed by their owner and a number: a schedule of \
                         many instalments is `instalments: Instalment by InstalmentKey` with \
                         `InstalmentKey {{ loan: LoanId, number: InstalmentNumber }}` in \
                         `value_objects!`, and what a decision must know of them arrives as a fact"
                    )
                } else {
                    String::new()
                };
                return Err(syn::Error::new(
                    most.span(),
                    format!(
                        "`{name}` holds at most `{most}`: a list holds at least one element and at \
                         most {LIST_CAPACITY}, the frame's `list::CAPACITY`, each held in place; \
                         write a number from 1 to {LIST_CAPACITY} without a suffix, as in {form}\
                         {larger}"
                    ),
                ));
            }
            if !inside.is_empty() {
                return Err(crate::fields::here(
                    &inside,
                    format!("nothing follows the most a list holds: {form}"),
                ));
            }
            element_of_a_list(&name, &element)?;
            no_members(
                input,
                &name,
                "a list",
                "its operations are the frame's, written for it with its bound: `EMPTY`, `with`, `count`, `is_empty`, `is_full`, `has`, `all`, `any`, `sum`, `without` and `replacing`",
            )?;
            return Ok(Value::List {
                docs,
                name,
                element: Box::new(element),
                most,
            });
        }
        wraps_an_integer(&name, &holds)?;
        let mut constants = Vec::new();
        let mut operations = Vec::new();
        if input.peek(Token![;]) {
            let _semi: Token![;] = input.parse()?;
        } else {
            let place = Place::new(
                "value_objects",
                format!("in the number `{name}`"),
                format!(
                    "{name}({}) {{ const THREE = 3; fn at_least_one(self) -> bool {{ self >= 1 }} }}",
                    quote! { #holds }
                ),
            );
            place.group(
                input,
                Delimiter::Brace,
                &format!(
                    "`;` after `{name}({})`, or its constants and operations in braces",
                    quote! { #holds }
                ),
            )?;
            let members;
            syn::braced!(members in input);
            while !members.is_empty() {
                let member_docs = crate::fields::docs(&members)?;
                if members.peek(Token![const]) {
                    let _const: Token![const] = members.parse()?;
                    let constant =
                        place.name(&members, "the name of the constant after `const`")?;
                    let _equals: Token![=] =
                        place.token(&members, &format!("`=` and the number after `{constant}`"))?;
                    let number: LitInt = place.token(
                        &members,
                        &format!("the number `{constant}` stands for, a literal such as `3`"),
                    )?;
                    let _semi: Token![;] =
                        place.token(&members, &format!("`;` after the number of `{constant}`"))?;
                    if let Some(range) = beyond(&holds, &number) {
                        return Err(syn::Error::new(
                            number.span(),
                            format!(
                                "`{constant}` of `{name}` stands for {}, which a `{}` does not \
                                 hold: its numbers are {range}; write a number in that range, or \
                                 let `{name}` wrap a wider integer",
                                number.base10_digits(),
                                quote! { #holds }
                            ),
                        ));
                    }
                    constants.push((member_docs, constant, number));
                } else if members.peek(Token![fn]) {
                    operations.push(operation(&members, member_docs, &name, &place)?);
                } else {
                    return Err(crate::fields::here(
                        &members,
                        "a number holds `const NAME = 3;` and `fn name(self, ..) -> Type { .. }`",
                    ));
                }
            }
            constants_read_by_name(&name, &constants, &operations)?;
        }
        Ok(Value::Number(Box::new(Number {
            docs,
            name,
            holds,
            constants,
            operations,
        })))
    } else if input.peek(syn::token::Brace) {
        let inside;
        syn::braced!(inside in input);
        let place = Place::new(
            "value_objects",
            format!("in the choice or the record `{name}`"),
            format!(
                "{name} {{ Succeeded, Failed }}    or    {name} {{ item: ItemId, quantity: Quantity }}"
            ),
        );
        // A record names its fields with their types, `{ principal: Paise }`; a choice names its
        // variants, `{ Free, Taken }`.
        let record = {
            let ahead = inside.fork();
            let _ = crate::fields::docs(&ahead);
            ahead.parse::<Ident>().is_ok() && ahead.peek(Token![:]) && !ahead.peek(Token![::])
        };
        if record {
            let fields = named_fields(&inside, &name, &format!("the record `{name}`"))?;
            if fields.is_empty() {
                return Err(syn::Error::new(
                    name.span(),
                    "a record names at least one field",
                ));
            }
            return Ok(Value::Record { docs, name, fields });
        }
        let mut variants = Vec::new();
        while !inside.is_empty() {
            let variant_docs = crate::fields::docs(&inside)?;
            let variant = place.name(&inside, "the name of a variant")?;
            let fields = if inside.peek(syn::token::Brace) {
                let held;
                syn::braced!(held in inside);
                let whose = format!("the variant `{variant}` of `{name}`");
                let fields: Vec<(Ident, Type)> = named_fields(&held, &variant, &whose)?
                    .into_iter()
                    .map(|(_, field, ty)| (field, ty))
                    .collect();
                if fields.is_empty() {
                    return Err(syn::Error::new(
                        variant.span(),
                        format!(
                            "`{variant}` carries nothing: write it `{variant}`, without braces"
                        ),
                    ));
                }
                fields
            } else {
                Vec::new()
            };
            variants.push((variant_docs, variant, fields));
            if inside.peek(Token![,]) {
                let _comma: Token![,] = inside.parse()?;
            }
        }
        if variants.is_empty() {
            return Err(syn::Error::new(
                name.span(),
                "a choice names at least one variant",
            ));
        }
        Ok(Value::Choice {
            docs,
            name,
            variants,
        })
    } else {
        Err(crate::fields::here(
            input,
            format!(
                "`{name}` is written as a number, `{name}(u64);`, as a choice, `{name} {{ A, B }}`, \
             or as a record, `{name} {{ first: A, second: B }}`"
            ),
        ))
    }
}

/// Refuses, in the operations of the number `name`, a parameter named as one of its constants,
/// which the operation reads as the constant's number, and a literal equal to the number of one of
/// them: an operation reads a constant by its name (`other <= LIMIT`), so that a changed constant
/// changes the operation with it.
fn constants_read_by_name(
    name: &Ident,
    constants: &[(Vec<Attribute>, Ident, LitInt)],
    operations: &[Operation],
) -> syn::Result<()> {
    fn literals(tokens: &TokenStream, out: &mut Vec<LitInt>) {
        for tree in tokens.clone() {
            match tree {
                proc_macro2::TokenTree::Literal(literal) => {
                    if let Ok(number) = syn::parse2::<LitInt>(quote! { #literal }) {
                        out.push(number);
                    }
                }
                proc_macro2::TokenTree::Group(group) => literals(&group.stream(), out),
                proc_macro2::TokenTree::Ident(_) | proc_macro2::TokenTree::Punct(_) => {}
            }
        }
    }
    let value = |number: &LitInt| number.base10_parse::<u128>().ok();
    for operation in operations {
        let op = &operation.name;
        for (parameter, _) in &operation.parameters {
            if constants.iter().any(|(_, c, _)| c == parameter) {
                return Err(syn::Error::new(
                    parameter.span(),
                    format!(
                        "the parameter `{parameter}` of `{op}` is named as the constant \
                         `{parameter}` of `{name}`, which an operation reads by its name: name \
                         the parameter for what it is, as in `fn {op}(self, other: {name}) -> ..`"
                    ),
                ));
            }
        }
        let mut found = Vec::new();
        literals(&operation.body, &mut found);
        for literal in found {
            let Some(number) = value(&literal) else {
                continue;
            };
            if let Some((_, constant, _)) = constants
                .iter()
                .find(|(_, _, written)| value(written) == Some(number))
            {
                return Err(syn::Error::new(
                    literal.span(),
                    format!(
                        "`{literal}` in `{op}` is the number of the constant `{constant}` of \
                         `{name}`: write `{constant}`, which an operation reads as its number \
                         (`other <= LIMIT`), so that the operation follows the constant when it \
                         changes"
                    ),
                ));
            }
        }
    }
    Ok(())
}

/// Reads the `;` after a text or a list, refusing the members a number takes in braces.
fn no_members(input: ParseStream<'_>, name: &Ident, what: &str, why: &str) -> syn::Result<()> {
    if input.peek(syn::token::Brace) {
        return Err(crate::fields::here(
            input,
            format!(
                "`{name}` is {what}, which takes no constants and no operations: {why}. Write it \
             with `;` after it"
            ),
        ));
    }
    if !input.peek(Token![;]) {
        return Err(crate::fields::here(
            input,
            format!("write `;` after `{name}`, {what}"),
        ));
    }
    let _semi: Token![;] = input.parse()?;
    Ok(())
}

/// What a list holds, when `ty` is the frame's `List<..>` written alone: `List<Line>` holds
/// `Line`.
fn list_of(ty: &Type) -> Option<&Type> {
    use syn::ext::IdentExt;
    let Type::Path(path) = ty else {
        return None;
    };
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return None;
    }
    let segment = &path.path.segments[0];
    if segment.ident.unraw() != "List" {
        return None;
    }
    match &segment.arguments {
        syn::PathArguments::AngleBracketed(arguments) if arguments.args.len() == 1 => {
            match &arguments.args[0] {
                syn::GenericArgument::Type(element) => Some(element),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Refuses what a list may not hold, at its type: a bare type, the frame's `Text` or `List`
/// written in place of a value of the domain.
fn element_of_a_list(name: &Ident, element: &Type) -> syn::Result<()> {
    let singular = {
        let text = name.to_string();
        text.strip_suffix('s')
            .filter(|rest| !rest.is_empty())
            .map_or(format!("{text}Element"), str::to_string)
    };
    named_type(element, |bare, kind| match kind {
        Bare::Text if bare.plain() == "Text" => format!(
            "`{name}` holds `Text`, the frame's own type: a list holds values of the domain, so \
             declare the text as one, `{singular}(Text);`, and write `{name}(List<{singular}>, at \
             most 10);`"
        ),
        Bare::List => format!(
            "`{name}` holds `{bare}`, a collection: a list holds values of the domain, so \
             declare what it holds as a value of its own, a list too if it is one \
             (`{singular}(List<..>, at most 10);`), and write `{name}(List<{singular}>, at most \
             10);`"
        ),
        Bare::Flag
        | Bare::Nothing
        | Bare::Integer
        | Bare::Measure
        | Bare::Text
        | Bare::Map
        | Bare::Set
        | Bare::Time => format!(
            "`{name}` holds the bare type `{bare}`: a list holds values of the domain, with a \
             name that says what each is. {}; and write `{name}(List<{singular}>, at most 10);`",
            declare(bare, kind, &singular),
        ),
    })
}

/// Fields named with their types, `first: A, second: B`, each with its doc comments.
fn named_fields(
    input: ParseStream<'_>,
    of: &Ident,
    whose: &str,
) -> syn::Result<Vec<(Vec<Attribute>, Ident, Type)>> {
    let mut fields = Vec::new();
    while !input.is_empty() {
        let field_docs = crate::fields::docs(input)?;
        let field = Place::new(
            "value_objects",
            format!("in the fields of `{of}`"),
            format!("{of} {{ item: ItemId, quantity: Quantity }}"),
        )
        .name(input, "the name of a field")?;
        let _colon: Token![:] = input.parse().map_err(|e| {
            syn::Error::new(
                e.span(),
                format!("each field of `{of}` names its type: `{field}: Paise`"),
            )
        })?;
        let ty = Place::new(
            "value_objects",
            format!("in the type of the field `{field}` of `{of}`"),
            format!("{of} {{ {field}: ItemId }}"),
        )
        .ty(input)?;
        named_field(&field, &ty, whose)?;
        if fields
            .iter()
            .any(|(_, f, _): &(Vec<Attribute>, Ident, Type)| *f == field)
        {
            return Err(syn::Error::new(
                field.span(),
                format!("`{of}` names the field `{field}` twice"),
            ));
        }
        fields.push((field_docs, field, ty));
        if input.peek(Token![,]) {
            let _comma: Token![,] = input.parse()?;
        }
    }
    Ok(fields)
}

fn operation(
    input: ParseStream<'_>,
    docs: Vec<Attribute>,
    own: &Ident,
    place: &Place,
) -> syn::Result<Operation> {
    let _fn: Token![fn] = input.parse()?;
    let name = place.name(input, "the name of the operation after `fn`")?;
    let place = place.at(
        format!("in the operation `{name}` of `{own}`"),
        format!("fn {name}(self, other: {own}) -> bool {{ self <= other }}"),
    );
    place.group(
        input,
        Delimiter::Parenthesis,
        &format!("the parameters of `{name}` in parentheses, `self` first"),
    )?;
    let inside;
    syn::parenthesized!(inside in input);
    let _self: Token![self] = inside
        .parse()
        .map_err(|e| syn::Error::new(e.span(), "an operation takes `self` first"))?;
    let mut parameters = Vec::new();
    while inside.peek(Token![,]) {
        let _comma: Token![,] = inside.parse()?;
        if inside.is_empty() {
            break;
        }
        let parameter = place.name(&inside, "the name of a parameter after `,`")?;
        // The code of an operation names what it gives `out`, and Verus refuses a parameter of
        // that name, whatever the hygiene of either: the block says so at the parameter.
        if parameter == "out" {
            return Err(syn::Error::new(
                parameter.span(),
                format!(
                    "a parameter of `{name}` is named `out`, the name the block gives what the \
                     operation's code gives (`-> (out: ..) ensures out == self.spec_{name}(..)`), \
                     which a parameter may not share: name it for what it is, as in `fn \
                     {name}(self, other: Attempts) -> ..`"
                ),
            ));
        }
        let _colon: Token![:] = place.token(
            &inside,
            &format!("`:` and the type of `{parameter}` after its name"),
        )?;
        let ty = place.ty(&inside)?;
        named_type(&ty, |bare, kind| {
            let camel = upper_camel(&parameter.to_string());
            format!(
                "the parameter `{parameter}` of `{name}` is of the bare type `{bare}`: a \
                 parameter of an operation is a value of the domain, with a name that says what \
                 it means, and a number of the block is read inside as the number it holds. {}; \
                 and write `{parameter}: {camel}` here, or a value declared already, as in \
                 `fn {name}(self, {parameter}: {own}) -> ..`",
                declare(bare, kind, &camel),
            )
        })?;
        parameters.push((parameter, ty));
    }
    place.ended(
        &inside,
        "`,` and the next parameter, or nothing more in the parentheses",
    )?;
    let _arrow: Token![->] = place.token(
        input,
        &format!("`->` and what `{name}` gives after its parameters"),
    )?;
    let gives = place.ty(input)?;
    // A condition gives `bool`, which invariants and decisions read; a measure gives `nat` or
    // `int`, a formula only. Anything else an operation gives is a value of the domain.
    let condition_or_measure = ["bool", "nat", "int"]
        .iter()
        .any(|allowed| is_type(&gives, allowed));
    if !condition_or_measure {
        named_type(&gives, |bare, _| {
            format!(
                "`{name}` gives the bare type `{bare}`: an operation gives `bool` for a \
                 condition (`fn at_least_one(self) -> bool`), `nat` or `int` for a measure, a \
                 formula only (`fn count(self) -> nat`), or a value of `value_objects!` (`fn \
                 one_fewer(self) -> {own}`, or a choice or a record of the block). Write one of \
                 these: `fn {name}(..) -> {own}` gives a value of this number, `-> nat` a measure"
            )
        })?;
    }
    // The lemma by hand the code calls, after what the operation gives: `proved by` stands in
    // no list here, so no comma comes before it.
    let proved = if is_word(input, "proved") {
        let proved: Ident = input.parse()?;
        let place = place.at(
            format!("in `proved by` of the operation `{name}` of `{own}`"),
            PROVED_OPERATION,
        );
        place.word(
            input,
            "by",
            "`by` after `proved`, then the lemma written by hand",
        )?;
        let lemma = place.name(input, "the lemma written by hand after `proved by`")?;
        if !lemma.to_string().starts_with("lemma_") {
            return Err(syn::Error::new(
                lemma.span(),
                format!(
                    "`proved by` names a lemma written by hand, a `proof fn` whose name begins \
                     with `lemma_`, not `{lemma}`; as in\n    {PROVED_OPERATION}"
                ),
            ));
        }
        if !has_code_of(&gives) {
            return Err(syn::Error::new(
                proved.span(),
                format!(
                    "`{name}` gives a measure, a formula only, which has no code and so nothing \
                     to prove: delete `proved by {lemma}`"
                ),
            ));
        }
        Some(lemma)
    } else {
        if input.peek(Token![,]) && {
            let ahead = input.fork();
            let _comma: Token![,] = ahead.parse()?;
            is_word(&ahead, "proved")
        } {
            let comma: Token![,] = input.parse()?;
            return Err(syn::Error::new(
                comma.span,
                format!(
                    "an operation stands in no list, so no comma comes before `proved by`: write \
                     it after what the operation gives, as in\n    {PROVED_OPERATION}"
                ),
            ));
        }
        None
    };
    place.group(
        input,
        Delimiter::Brace,
        &format!("the body of `{name}` in braces after what it gives"),
    )?;
    let body;
    syn::braced!(body in input);
    let body: TokenStream = body.parse()?;
    let _ = own;
    Ok(Operation {
        docs,
        name,
        parameters,
        gives,
        proved,
        body,
    })
}

/// Refuses a number of `value_objects!` that wraps anything but a machine integer, at what it
/// wraps: `Flag(bool)` is a choice, and a value made of other values is a record.
fn wraps_an_integer(name: &Ident, holds: &Type) -> syn::Result<()> {
    if INTEGERS.iter().any(|integer| is_type(holds, integer)) {
        return Ok(());
    }
    let integers = INTEGERS.map(|integer| format!("`{integer}`")).join(", ");
    let written = quote! { #holds }.to_string().replace(' ', "");
    let (at, message) = match bare_in(holds) {
        Some((bare, Bare::Flag)) => (
            bare.span(),
            format!(
                "`{name}({written})` wraps a `bool`, which says yes or no and not what either means: \
                 write `{name}` as a choice whose variants name each case, as the shop's `Payment \
                 {{ Succeeded, Failed }}` names the answers to a payment"
            ),
        ),
        Some((bare, Bare::Nothing)) => (
            bare.span(),
            format!(
                "`{name}({written})` wraps `()`, which holds nothing: a number wraps one machine \
                 integer, `{name}(u64);`, one of {integers}; a value with no number is a choice \
                 whose variants name each case, as the shop's `Payment {{ Succeeded, Failed }}`"
            ),
        ),
        Some((bare, Bare::Measure)) => (
            bare.span(),
            format!(
                "`{name}({written})` wraps a mathematical integer, which only a formula holds: a \
                 number wraps the machine integer its code counts in, `{name}(u64);`, one of \
                 {integers}; a measure is what an operation gives, `fn count(self) -> nat`"
            ),
        ),
        Some((bare, Bare::Text)) => (
            bare.span(),
            format!(
                "`{name}({written})` wraps text of Rust: a text of the domain wraps the frame's \
                 own, which it stores and compares and never looks into, `{name}(Text);`"
            ),
        ),
        Some((bare, Bare::List)) => (
            bare.span(),
            format!(
                "`{name}({written})` wraps a collection: a list of the domain wraps the frame's \
                 own, with a value of the block for what it holds and the most it holds, \
                 `{name}(List<Line>, at most 10);`"
            ),
        ),
        Some((bare, kind @ (Bare::Map | Bare::Set | Bare::Time))) => (
            bare.span(),
            format!(
                "`{name}({written})` wraps `{bare}`: {}",
                declare(&bare, kind, &name.to_string())
            ),
        ),
        Some((bare, Bare::Integer)) => (
            bare.span(),
            format!(
                "`{name}` wraps `{written}`: a number wraps one machine integer, written alone, \
                 `{name}(u64);`, one of {integers}"
            ),
        ),
        None => (
            syn::spanned::Spanned::span(holds),
            format!(
                "`{name}` wraps `{written}`, which is no machine integer: a number wraps one, \
                 `{name}(u64);`, one of {integers}; a value made of other values is a record, \
                 `{name} {{ first: A, second: B }}`"
            ),
        ),
    };
    Err(syn::Error::new(at, message))
}

/// Whether `ty` is the type `name` written alone, spelled plain or raw (`r#u8` is `u8`).
/// Whether an operation is written as code beside its formula: one that gives a measure (`nat`,
/// `int`) is a formula alone.
pub(crate) fn has_code(operation: &Operation) -> bool {
    has_code_of(&operation.gives)
}

/// Whether an operation that gives `gives` has code: all but a measure, `nat` or `int`.
fn has_code_of(gives: &Type) -> bool {
    !(is_type(gives, "nat") || is_type(gives, "int"))
}

fn is_type(ty: &Type, name: &str) -> bool {
    use syn::ext::IdentExt;
    matches!(ty, Type::Path(path) if path.qself.is_none()
    && path.path.get_ident().is_some_and(|ident| {
        ident.unraw() == name.strip_prefix("r#").unwrap_or(name)
    }))
}

impl ValueObjects {
    /// Refuses a value type without a doc comment: the document names each.
    pub fn documented(&self) -> syn::Result<()> {
        for item in &self.items {
            let (docs, name) = match item {
                Value::Number(number) => (&number.docs, &number.name),
                Value::Choice { docs, name, .. }
                | Value::Record { docs, name, .. }
                | Value::Text { docs, name }
                | Value::List { docs, name, .. } => (docs, name),
            };
            documented(
                docs,
                name,
                "value_objects",
                "the value type",
                "/// How many attempts to pay are left.\n    Attempts(u8) { .. }",
            )?;
        }
        Ok(())
    }
}

pub fn expand(value_objects: ValueObjects) -> syn::Result<TokenStream> {
    value_objects.documented()?;
    // Each name once: the values of the block, and in each its constants and operations, the
    // parameters of an operation, the variants of a choice.
    let named = |item: &Value| -> Ident {
        match item {
            Value::Number(n) => n.name.clone(),
            Value::Choice { name, .. }
            | Value::Record { name, .. }
            | Value::Text { name, .. }
            | Value::List { name, .. } => name.clone(),
        }
    };
    let names: Vec<Ident> = value_objects.items.iter().map(named).collect();
    once(&names, "`value_objects!`")?;
    for item in &value_objects.items {
        match item {
            Value::Number(number) => {
                let members = number
                    .constants
                    .iter()
                    .map(|(_, c, _)| c)
                    .chain(number.operations.iter().map(|o| &o.name));
                once(
                    members,
                    &format!("the constants and operations of `{}`", number.name),
                )?;
                for operation in &number.operations {
                    once(
                        operation.parameters.iter().map(|(p, _)| p),
                        &format!("the parameters of `{}`", operation.name),
                    )?;
                }
            }
            Value::Choice { name, variants, .. } => {
                once(
                    variants.iter().map(|(_, v, _)| v),
                    &format!("the variants of `{name}`"),
                )?;
                for (_, variant, fields) in variants {
                    once(
                        fields.iter().map(|(f, _)| f),
                        &format!("the fields of `{variant}`"),
                    )?;
                }
            }
            Value::Record { .. } | Value::Text { .. } | Value::List { .. } => {}
        }
    }
    // The numbers of the block, each with the integer it holds: an operation reads a parameter
    // of any of them as its number.
    let numbers: Vec<(Ident, Type)> = value_objects
        .items
        .iter()
        .filter_map(|item| match item {
            Value::Number(n) => Some((n.name.clone(), n.holds.clone())),
            Value::Choice { .. }
            | Value::Record { .. }
            | Value::Text { .. }
            | Value::List { .. } => None,
        })
        .collect();
    let mut out = TokenStream::new();
    for item in value_objects.items {
        out.extend(match item {
            Value::Number(n) => number(
                &n.docs,
                &n.name,
                &n.holds,
                &n.constants,
                &n.operations,
                &numbers,
            ),
            Value::Choice {
                docs,
                name,
                variants,
            } => {
                // A choice of two variants that carry nothing: each is the other's other, which a
                // fact that says when a field is one of them reads where it is not.
                let two = match variants.as_slice() {
                    [(_, first, none), (_, second, nothing)]
                        if none.is_empty() && nothing.is_empty() =>
                    {
                        quote_spanned! {name.span()=>
                            impl ::trustbelt_domain::decider::ChoiceOfTwo for #name {
                                fn other(self) -> (other: Self) {
                                    match self {
                                        #name::#first => #name::#second,
                                        #name::#second => #name::#first,
                                    }
                                }
                            }
                        }
                    }
                    _ => quote! {},
                };
                let variants = variants.iter().map(|(docs, variant, fields)| {
                    if fields.is_empty() {
                        quote! { #(#docs)* #variant }
                    } else {
                        let fields = fields.iter().map(|(field, ty)| quote! { #field: #ty });
                        quote! { #(#docs)* #variant { #(#fields),* } }
                    }
                });
                quote_spanned! {name.span()=>
                    #(#docs)*
                    #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
                    pub enum #name { #(#variants),* }

                    #two
                }
            }
            Value::Record { docs, name, fields } => {
                let fields = fields
                    .iter()
                    .map(|(docs, field, ty)| quote! { #(#docs)* pub #field: #ty });
                quote_spanned! {name.span()=>
                    #(#docs)*
                    #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
                    pub struct #name { #(#fields),* }

                    impl ::trustbelt_domain::table::Key for #name {
                        fn same_key(&self, other: &Self) -> (same: bool) {
                            *self == *other
                        }
                    }
                }
            }
            Value::Text { docs, name } => quote_spanned! {name.span()=>
                #(#docs)*
                #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
                pub struct #name(pub ::trustbelt_domain::text::Text);

                impl ::trustbelt_domain::table::Key for #name {
                    fn same_key(&self, other: &Self) -> (same: bool) {
                        *self == *other
                    }
                }
            },
            Value::List {
                docs,
                name,
                element,
                most,
            } => list(&docs, &name, &element, &most),
        });
    }
    let traits = crate::names::spec_traits();
    // The types stand where the block does; their implementations, which carry what Verus
    // proves of the values, in a module of the block's own, named after its first value.
    let (types, impls) = crate::apart::impls_apart(out);
    let apart = match names.first() {
        Some(first) => crate::apart::module(
            &crate::apart::named(first, "values"),
            "What `value_objects!` writes for its values beside their types: their operations, as formula and as code, and the frame's traits.",
            impls,
        ),
        None => impls,
    };
    Ok(quote! { ::vstd::prelude::verus! { #traits #types #apart } })
}

/// A list of `element`, holding at most `most`: the frame's list, and each of its operations for
/// this list and its bound, a formula and its code, which the frame proves equal.
/// The numbers a machine integer holds, `0 to 255`, when `number` is not one of them; `None` when
/// it is, or when the integer or the number cannot be read (refused elsewhere).
fn beyond(holds: &Type, number: &LitInt) -> Option<String> {
    let Type::Path(path) = holds else {
        return None;
    };
    let (low, high): (i128, u128) = match path.path.get_ident()?.to_string().as_str() {
        "u8" => (0, u8::MAX.into()),
        "u16" => (0, u16::MAX.into()),
        "u32" => (0, u32::MAX.into()),
        "u64" | "usize" => (0, u64::MAX.into()),
        "u128" => (0, u128::MAX),
        "i8" => (i8::MIN.into(), i8::MAX.unsigned_abs().into()),
        "i16" => (i16::MIN.into(), i16::MAX.unsigned_abs().into()),
        "i32" => (i32::MIN.into(), i32::MAX.unsigned_abs().into()),
        "i64" | "isize" => (i64::MIN.into(), i64::MAX.unsigned_abs().into()),
        "i128" => (i128::MIN, i128::MAX.unsigned_abs()),
        _ => return None,
    };
    let value: u128 = number.base10_parse().ok()?;
    (value > high).then(|| format!("{low} to {high}"))
}

fn list(docs: &[Attribute], name: &Ident, element: &Type, most: &LitInt) -> TokenStream {
    let bound = LitInt::new(&format!("{}usize", most.base10_digits()), most.span());
    let implies = crate::formula::implies();
    let list = quote_spanned! {name.span()=> ::trustbelt_domain::list::List };
    let full = format!(" Whether the list holds {most} elements, the most it holds.");
    let count = format!(
        " How many elements the list holds, a measure: never more than {most}, the first {most} \
         of a list made longer by hand being all the domain reads of it."
    );
    let with = format!(
        " The list with `element` added at its end, or the list as it is once it holds {most}."
    );
    let new = format!(
        " The list of `elements`, first to last, or `None` when they are more than {most}: the \
         application makes a list it receives with it, so that one longer than its bound is \
         refused where it arrives and no element is lost."
    );
    quote_spanned! {name.span()=>
        #(#docs)*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
        pub struct #name(pub #list<#element>);

        impl #name {
            /// The list that holds nothing.
            pub const EMPTY: #name = #name(#list::EMPTY);

            #[doc = #new]
            pub fn new(elements: &[#element]) -> (out: ::core::option::Option<#name>)
                ensures
                    match out {
                        ::core::option::Option::Some(list) => elements@.len() <= #bound
                            && list == #name(#list::spec_of(elements@, #bound))
                            && list.spec_count() == elements@.len(),
                        ::core::option::Option::None => elements@.len() > #bound,
                    },
            {
                match #list::new(elements, #bound) {
                    ::core::option::Option::Some(list) => ::core::option::Option::Some(#name(list)),
                    ::core::option::Option::None => ::core::option::Option::None,
                }
            }

            #[doc = #with]
            pub open spec fn spec_with(self, element: #element) -> #name {
                #name(self.0.spec_with(element, #bound))
            }

            #[doc = #with]
            pub fn with(self, element: #element) -> (out: #name)
                ensures
                    out == self.spec_with(element),
            {
                #name(self.0.with(element, #bound))
            }

            #[doc = #count]
            pub open spec fn spec_count(self) -> ::vstd::prelude::nat {
                self.0.spec_count(#bound)
            }

            /// Whether the list holds nothing.
            pub open spec fn spec_is_empty(self) -> bool {
                self.0.spec_is_empty(#bound)
            }

            /// Whether the list holds nothing.
            pub fn is_empty(self) -> (out: bool)
                ensures
                    out == self.spec_is_empty(),
            {
                self.0.is_empty(#bound)
            }

            #[doc = #full]
            pub open spec fn spec_is_full(self) -> bool {
                self.0.spec_is_full(#bound)
            }

            #[doc = #full]
            pub fn is_full(self) -> (out: bool)
                ensures
                    out == self.spec_is_full(),
            {
                self.0.is_full(#bound)
            }

            /// Whether the list holds `element`.
            pub open spec fn spec_has(self, element: #element) -> bool {
                self.0.spec_any(|held: #element| held == element, #bound)
            }

            /// Whether the list holds `element`.
            pub fn has(self, element: #element) -> (out: bool)
                ensures
                    out == self.spec_has(element),
            {
                self.0.any(
                    |held: #element| -> (same: bool)
                        ensures
                            same == (held == element),
                    { held == element },
                    Ghost(|held: #element| held == element),
                    #bound,
                )
            }

            /// Whether every element satisfies the condition.
            pub open spec fn spec_all(self, holds: spec_fn(#element) -> bool) -> bool {
                self.0.spec_all(holds, #bound)
            }

            /// Whether every element satisfies the condition: `test` as code, `holds` as a formula.
            pub fn all<F: Fn(#element) -> bool>(
                self,
                test: F,
                Ghost(holds): ::vstd::prelude::Ghost<spec_fn(#element) -> bool>,
            ) -> (out: bool)
                requires
                    forall|element: #element| #[trigger] test.requires((element,)),
                    forall|element: #element, found: bool|
                        test.ensures((element,), found) #implies found == holds(element),
                ensures
                    out == self.spec_all(holds),
            {
                self.0.all(test, Ghost(holds), #bound)
            }

            /// Whether some element satisfies the condition.
            pub open spec fn spec_any(self, holds: spec_fn(#element) -> bool) -> bool {
                self.0.spec_any(holds, #bound)
            }

            /// Whether some element satisfies the condition: `test` as code, `holds` as a formula.
            pub fn any<F: Fn(#element) -> bool>(
                self,
                test: F,
                Ghost(holds): ::vstd::prelude::Ghost<spec_fn(#element) -> bool>,
            ) -> (out: bool)
                requires
                    forall|element: #element| #[trigger] test.requires((element,)),
                    forall|element: #element, found: bool|
                        test.ensures((element,), found) #implies found == holds(element),
                ensures
                    out == self.spec_any(holds),
            {
                self.0.any(test, Ghost(holds), #bound)
            }

            /// The first element that satisfies the condition, or `otherwise` where none does.
            pub open spec fn spec_first(self, holds: spec_fn(#element) -> bool, otherwise: #element) -> #element {
                self.0.spec_first(holds, otherwise, #bound)
            }

            /// The first element that satisfies the condition, or `otherwise` where none does:
            /// `test` as code, `holds` as a formula.
            pub fn first<F: Fn(#element) -> bool>(
                self,
                test: F,
                Ghost(holds): ::vstd::prelude::Ghost<spec_fn(#element) -> bool>,
                otherwise: #element,
            ) -> (out: #element)
                requires
                    forall|element: #element| #[trigger] test.requires((element,)),
                    forall|element: #element, found: bool|
                        test.ensures((element,), found) #implies found == holds(element),
                ensures
                    out == self.spec_first(holds, otherwise),
            {
                self.0.first(test, Ghost(holds), otherwise, #bound)
            }

            /// The elements summed from `start`, first to last, each added by `add`.
            pub open spec fn spec_sum<A>(self, start: A, add: spec_fn(A, #element) -> A) -> A {
                self.0.spec_sum(start, add, #bound)
            }

            /// The elements, first to last: what a proof of a row of `policies` that issues a
            /// thing for each element (`each`) walks.
            pub open spec fn spec_elements(self) -> ::vstd::prelude::Seq<#element> {
                self.0.spec_elements(#bound)
            }

            /// What `by` gives of each element, first to last: the reaction of a row of
            /// `policies` that issues a thing for each element (`each`), which the block
            /// writes; no operation of a domain.
            pub open spec fn spec_each<U>(self, by: spec_fn(#element) -> U) -> ::vstd::prelude::Seq<U> {
                self.0.spec_each(by, #bound)
            }

            /// What `make` gives of each element, first to last: the code of a row of `policies`
            /// that issues a command for each element, `make` as code, `by` as a formula.
            pub fn each<U, F: Fn(#element) -> U>(
                self,
                make: F,
                Ghost(by): ::vstd::prelude::Ghost<spec_fn(#element) -> U>,
            ) -> (out: Vec<U>)
                requires
                    forall|element: #element| #[trigger] make.requires((element,)),
                    forall|element: #element, made: U|
                        make.ensures((element,), made) #implies made == by(element),
                ensures
                    out@ == self.spec_each(by),
            {
                self.0.each(make, Ghost(by), #bound)
            }

            /// Every element satisfies `holds` exactly when the list has no gap and each of its
            /// elements does: `List::lemma_all_is_every` with the list's bound.
            pub proof fn lemma_all_is_every(self, holds: spec_fn(#element) -> bool)
                ensures
                    self.spec_all(holds) == (self.spec_elements().len() == self.spec_count()
                        && forall|at: ::vstd::prelude::int| 0 <= at < self.spec_elements().len() #implies holds(#[trigger] self.spec_elements()[at])),
            {
                self.0.lemma_all_is_every(holds, #bound);
            }

            /// The elements summed from `start` are their fold, first to last:
            /// `List::lemma_sum_is_fold` with the list's bound.
            pub proof fn lemma_sum_is_fold<A>(self, start: A, add: spec_fn(A, #element) -> A)
                ensures
                    self.spec_sum(start, add) == self.spec_elements().fold_left(start, add),
            {
                self.0.lemma_sum_is_fold(start, add, #bound);
            }

            /// The elements summed from `start`: `add` as code, `added` as a formula.
            pub fn sum<A, F: Fn(A, #element) -> A>(
                self,
                start: A,
                add: F,
                Ghost(added): ::vstd::prelude::Ghost<spec_fn(A, #element) -> A>,
            ) -> (out: A)
                requires
                    forall|sum: A, element: #element| #[trigger] add.requires((sum, element)),
                    forall|sum: A, element: #element, after: A|
                        add.ensures((sum, element), after) #implies after == added(sum, element),
                ensures
                    out == self.spec_sum(start, added),
            {
                self.0.sum(start, add, Ghost(added), #bound)
            }

            /// The list without every element that satisfies the condition, the others in the
            /// order they were.
            pub open spec fn spec_without(self, holds: spec_fn(#element) -> bool) -> #name {
                #name(self.0.spec_without(holds, #bound))
            }

            /// The list without every element that satisfies the condition: `test` as code,
            /// `holds` as a formula.
            pub fn without<F: Fn(#element) -> bool>(
                self,
                test: F,
                Ghost(holds): ::vstd::prelude::Ghost<spec_fn(#element) -> bool>,
            ) -> (out: #name)
                requires
                    forall|element: #element| #[trigger] test.requires((element,)),
                    forall|element: #element, found: bool|
                        test.ensures((element,), found) #implies found == holds(element),
                ensures
                    out == self.spec_without(holds),
            {
                #name(self.0.without(test, Ghost(holds), #bound))
            }

            /// The list with every element that satisfies the condition replaced by what `by`
            /// gives of it, the others as they were, in the same order.
            pub open spec fn spec_replacing(self, holds: spec_fn(#element) -> bool, by: spec_fn(#element) -> #element) -> #name {
                #name(self.0.spec_replacing(holds, by, #bound))
            }

            /// The list with every element that satisfies the condition replaced: `test` and
            /// `make` as code, `holds` and `by` as formulas.
            pub fn replacing<F: Fn(#element) -> bool, G: Fn(#element) -> #element>(
                self,
                test: F,
                Ghost(holds): ::vstd::prelude::Ghost<spec_fn(#element) -> bool>,
                make: G,
                Ghost(by): ::vstd::prelude::Ghost<spec_fn(#element) -> #element>,
            ) -> (out: #name)
                requires
                    forall|element: #element| #[trigger] test.requires((element,)),
                    forall|element: #element, found: bool|
                        test.ensures((element,), found) #implies found == holds(element),
                    forall|element: #element| #[trigger] make.requires((element,)),
                    forall|element: #element, made: #element|
                        make.ensures((element,), made) #implies made == by(element),
                ensures
                    out == self.spec_replacing(holds, by),
            {
                #name(self.0.replacing(test, Ghost(holds), make, Ghost(by), #bound))
            }
        }
    }
}

fn number(
    docs: &[Attribute],
    name: &Ident,
    holds: &Type,
    constants: &[(Vec<Attribute>, Ident, LitInt)],
    operations: &[Operation],
    numbers: &[(Ident, Type)],
) -> TokenStream {
    let constant_list = constants;
    let constants = constants.iter().map(|(docs, constant, number)| {
        quote_spanned! {constant.span()=>
            #(#docs)*
            pub const #constant: #name = #name(#number);
        }
    });
    let own = name.to_string();
    let operations = operations.iter().map(|operation| {
        let Operation {
            docs,
            name: op,
            parameters,
            gives,
            proved,
            body,
        } = operation;
        // `self`, each parameter that is a number of the block, and each constant of this number
        // stand for the number they hold. In the code, a number held in another integer is taken
        // into this one's.
        let mut read: Vec<(Ident, bool)> = vec![(Ident::new("self", op.span()), true)];
        for (parameter, ty) in parameters {
            if let Some((_, other)) = numbers.iter().find(|(n, _)| is_type(ty, &n.to_string())) {
                let same = quote! { #other }.to_string() == quote! { #holds }.to_string();
                read.push((parameter.clone(), same));
            }
        }
        let constant_names: Vec<&Ident> = constant_list.iter().map(|(_, c, _)| c).collect();
        let body = &own_constants_bare(body, name, &constant_names);
        let mut names: Vec<Ident> = read.iter().map(|(n, _)| n.clone()).collect();
        names.extend(constant_names.iter().map(|c| (*c).clone()));
        let is_constant = |n: &Ident| constant_names.contains(&n);
        let formula_body = replaced(
            body,
            &names,
            &|n| {
                if is_constant(n) {
                    let own = Ident::new(&name.to_string(), n.span());
                    quote_spanned! {n.span()=> #own::#n.0 as ::vstd::prelude::int }
                } else {
                    quote_spanned! {n.span()=> #n.0 as ::vstd::prelude::int }
                }
            },
            true,
        );
        let code_body = replaced(
            body,
            &names,
            &|n| {
                let same = is_constant(n) || read.iter().any(|(r, same)| r == n && *same);
                // A constant is written by its path at the place of its name, where Verus reports
                // what the operation does with it.
                let own = Ident::new(&name.to_string(), n.span());
                match (is_constant(n), same) {
                    (true, _) => quote_spanned! {n.span()=> #own::#n.0 },
                    (false, true) => quote_spanned! {n.span()=> #n.0 },
                    (false, false) => quote_spanned! {n.span()=> (#n.0 as #holds) },
                }
            },
            false,
        );
        let code_body = bounded(code_body, op, name, holds);
        // The lemma by hand, where the operation names one: called first, with `self` and each
        // parameter as the operation reads them, a number of the block as the number it holds.
        let code_body = &match proved {
            Some(lemma) => {
                let operands = std::iter::once(
                    quote_spanned! {lemma.span()=> self.0 as ::vstd::prelude::int },
                )
                .chain(parameters.iter().map(|(parameter, ty)| {
                    if numbers.iter().any(|(n, _)| is_type(ty, &n.to_string())) {
                        quote_spanned! {lemma.span()=> #parameter.0 as ::vstd::prelude::int }
                    } else {
                        quote_spanned! {lemma.span()=> #parameter }
                    }
                }));
                quote_spanned! {lemma.span()=>
                    {
                        proof {
                            #lemma(#(#operands),*);
                        }
                        #code_body
                    }
                }
            }
            None => code_body,
        };
        let spec = crate::names::formula_of(op);
        let parameter_list = parameters.iter().map(|(p, ty)| quote! { #p: #ty });
        let parameter_list2 = parameter_list.clone();
        let arguments = parameters.iter().map(|(p, _)| p);
        if !has_code(operation) {
            // A measure, `nat` or `int`, is `vstd`'s, written by its path so that the file
            // imports nothing for it.
            let measure = match gives {
                Type::Path(path) if path.qself.is_none() && path.path.get_ident().is_some() => {
                    let ident = path.path.segments[0].ident.clone();
                    quote_spanned! {ident.span()=> ::vstd::prelude::#ident }
                }
                other => quote! { #other },
            };
            quote_spanned! {op.span()=>
                #(#docs)*
                pub open spec fn #spec(self #(, #parameter_list)*) -> #measure {
                    (#formula_body) as #measure
                }
            }
        } else if is_type(gives, &own) {
            quote_spanned! {op.span()=>
                #(#docs)*
                pub open spec fn #spec(self #(, #parameter_list)*) -> #gives {
                    #name((#formula_body) as #holds)
                }
                #(#docs)*
                pub fn #op(self #(, #parameter_list2)*) -> (out: #gives)
                    ensures
                        out == self.#spec(#(#arguments),*),
                {
                    #name(#code_body)
                }
            }
        } else {
            quote_spanned! {op.span()=>
                #(#docs)*
                pub open spec fn #spec(self #(, #parameter_list)*) -> #gives {
                    #formula_body
                }
                #(#docs)*
                pub fn #op(self #(, #parameter_list2)*) -> (out: #gives)
                    ensures
                        out == self.#spec(#(#arguments),*),
                {
                    #code_body
                }
            }
        }
    });
    // Two values of this number compare as the numbers they hold, `<`, `<=`, `>` and `>=` as `==`
    // does: in a formula, Verus reads `a < b` as `a.spec_lt(b)`, which these formulas are; in
    // code, Rust reads it as `PartialOrd`, whose code the frame's `vstd` holds to the order these
    // formulas say (`partial_cmp_spec`), so the code of a comparison is proved equal to its
    // formula as an operation's is.
    let compared = [
        ("spec_lt", quote! { < }),
        ("spec_le", quote! { <= }),
        ("spec_gt", quote! { > }),
        ("spec_ge", quote! { >= }),
    ]
    .map(|(formula, operator)| {
        let formula = Ident::new(formula, name.span());
        let doc = format!(
            " Whether this value is `{operator}` the other, as the numbers they hold: `a {operator} b` \
             in a formula."
        );
        quote_spanned! {name.span()=>
            #[doc = #doc]
            pub open spec fn #formula(self, other: #name) -> bool {
                self.0 #operator other.0
            }
        }
    });
    let ordering = quote_spanned! {name.span()=> ::core::cmp::Ordering };
    let order = quote_spanned! {name.span()=>
        if self.0 < other.0 {
            ::core::option::Option::Some(#ordering::Less)
        } else if self.0 == other.0 {
            ::core::option::Option::Some(#ordering::Equal)
        } else {
            ::core::option::Option::Some(#ordering::Greater)
        }
    };
    quote_spanned! {name.span()=>
        #(#docs)*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
        pub struct #name(pub #holds);

        impl ::trustbelt_domain::table::Key for #name {
            fn same_key(&self, other: &Self) -> (same: bool) {
                *self == *other
            }
        }

        impl #name {
            #(#constants)*
            #(#compared)*
            #(#operations)*
        }

        // `vstd` has its specifications of `std` only when Verus builds the crate.
        #[cfg(verus_only)]
        impl ::vstd::std_specs::cmp::PartialOrdSpecImpl for #name {
            open spec fn obeys_partial_cmp_spec() -> bool {
                true
            }

            open spec fn partial_cmp_spec(&self, other: &#name) -> ::core::option::Option<#ordering> {
                #order
            }
        }

        impl ::core::cmp::PartialOrd for #name {
            fn partial_cmp(&self, other: &#name) -> ::core::option::Option<#ordering> {
                #order
            }
        }
    }
}

/// The code of an operation of `own` with, at each `+`, `-` or `*` it gives directly (the whole
/// body, or the result of a branch of `if`) between two numbers it reads (`self`, a parameter, a
/// constant) or a number written, an assertion with its own message, at the author's operator,
/// that the result stays inside the integer `own` holds: what Verus asks there, in its own words
/// "possible arithmetic underflow/overflow". Arithmetic nested in a condition or in another
/// operation is left to Verus.
fn bounded(code: TokenStream, op: &Ident, own: &Ident, holds: &Type) -> TokenStream {
    let Ok(mut block) = syn::parse2::<syn::Block>(quote! { { #code } }) else {
        return code;
    };
    let Some(syn::Stmt::Expr(tail, None)) = block.stmts.last_mut() else {
        return code;
    };
    given(tail, op, own, holds);
    let stmts = &block.stmts;
    quote! { #(#stmts)* }
}

/// The result an expression gives, with the assertion of `bounded` at each direct `+`, `-` or
/// `*`.
fn given(expr: &mut syn::Expr, op: &Ident, own: &Ident, holds: &Type) {
    use syn::{BinOp, Expr};
    match expr {
        Expr::If(branch) => {
            if let Some(syn::Stmt::Expr(tail, None)) = branch.then_branch.stmts.last_mut() {
                given(tail, op, own, holds);
            }
            if let Some((_, otherwise)) = &mut branch.else_branch {
                given(otherwise, op, own, holds);
            }
        }
        Expr::Block(inner) => {
            if let Some(syn::Stmt::Expr(tail, None)) = inner.block.stmts.last_mut() {
                given(tail, op, own, holds);
            }
        }
        Expr::Paren(paren) => given(&mut paren.expr, op, own, holds),
        Expr::Binary(binary) => {
            let (sign, span, example) = match binary.op {
                BinOp::Sub(minus) => (
                    "-",
                    minus.span,
                    "as the shop's `Attempts` does: `if self > NONE { self - ONE } else { self }`",
                ),
                BinOp::Add(plus) => (
                    "+",
                    plus.span,
                    "as the shop's `Quantity` does: `if other <= MOST - self { self + other } \
                     else { MOST }`",
                ),
                BinOp::Mul(star) => (
                    "*",
                    star.span,
                    "where the product would pass the most it holds: a constant for that most and \
                     a condition before the product, as the shop's `Quantity` does for a sum, `if \
                     other <= MOST - self { self + other } else { MOST }`",
                ),
                _ => return,
            };
            let (Some(left), Some(right)) = (read(&binary.left), read(&binary.right)) else {
                return;
            };
            let holds_text = quote! { #holds }.to_string();
            let message = format!(
                "`{op}` of `{own}` can leave the `{holds_text}` it holds here: for some value it is \
                 given, `{left} {sign} {right}` is a number a `{holds_text}` does not hold, and an \
                 operation's code counts in that integer; write the case at the edge, {example}. \
                 Where the condition before it already keeps the result inside, Verus needs an \
                 argument it does not find alone (a product, a quotient): write a lemma by hand \
                 that gives it, `proof fn lemma_{op}_stays_within(..)`, which takes `self` and \
                 each parameter as the operation reads them, a number as the `int` it holds, and \
                 name it after what `{op}` gives: `fn {op}(..) -> .. proved by \
                 lemma_{op}_stays_within {{ .. }}`"
            );
            let int = quote! { ::vstd::prelude::int };
            let condition = quote! {
                (#holds::MIN as #int) <= (#binary) && (#binary) <= (#holds::MAX as #int)
            };
            let assertion = crate::told::assert(span, &message, &condition);
            *expr = syn::parse_quote_spanned! {span=> { #assertion #binary } };
        }
        _ => {}
    }
}

/// A number an operation's code reads, as the author wrote it: `self` or a parameter (`self.0`,
/// `(other.0 as u16)` in the code), a constant of its own (`Attempts::ONE.0`), or a number
/// written. `None` for anything else.
fn read(expr: &syn::Expr) -> Option<String> {
    use syn::Expr;
    match expr {
        Expr::Lit(literal) => Some(quote! { #literal }.to_string()),
        Expr::Paren(paren) => match &*paren.expr {
            Expr::Cast(cast) => read(&cast.expr),
            other => read(other),
        },
        Expr::Field(field) if matches!(&field.member, syn::Member::Unnamed(i) if i.index == 0) => {
            let Expr::Path(path) = &*field.base else {
                return None;
            };
            if path.qself.is_some() || path.path.segments.len() > 2 {
                return None;
            }
            path.path.segments.last().map(|s| s.ident.to_string())
        }
        _ => None,
    }
}

/// The body of an operation with each constant of its own number written by its path,
/// `Money::LIMIT` or `Self::LIMIT`, as the constant's name alone, which the operation reads as the
/// number it stands for.
fn own_constants_bare(body: &TokenStream, own: &Ident, constants: &[&Ident]) -> TokenStream {
    use proc_macro2::TokenTree;
    let trees: Vec<TokenTree> = body.clone().into_iter().collect();
    let mut out: Vec<TokenTree> = Vec::new();
    let mut at = 0;
    while at < trees.len() {
        let path = match (
            &trees[at],
            trees.get(at + 1),
            trees.get(at + 2),
            trees.get(at + 3),
        ) {
            (
                TokenTree::Ident(ty),
                Some(TokenTree::Punct(first)),
                Some(TokenTree::Punct(second)),
                Some(TokenTree::Ident(constant)),
            ) if (ty == own || ty == "Self")
                && first.as_char() == ':'
                && second.as_char() == ':'
                && constants.contains(&constant) =>
            {
                Some(constant.clone())
            }
            _ => None,
        };
        if let Some(constant) = path {
            out.push(TokenTree::Ident(constant));
            at += 4;
            continue;
        }
        match &trees[at] {
            TokenTree::Group(group) => out.push(crate::formula::regroup(
                group,
                own_constants_bare(&group.stream(), own, constants),
            )),
            other => out.push(other.clone()),
        }
        at += 1;
    }
    out.into_iter().collect()
}

//! The port of a bounded context, which `bounded_context!` writes from what its blocks already
//! say: the one way a domain reaches a store, and the one way a store is represented in it.
//!
//! A store is reached through named methods that take parameters, and nothing else: for each
//! table, one that reads an aggregate by its key and one that writes it (`order`, `put_order`),
//! an aggregate alone read and written under no key (`book`, `put_book`), and, for each walk a
//! fact makes of a whole table, a question that takes what the walk reads and answers it
//! (`join_any_member`). Each states one `ensures` against `shows`, the context at the point of the
//! order the unit of work was opened on, and none has a body: the author of an adapter writes the
//! body of each, with the query of their choice. The working set reads through the port where its
//! own writes do not answer, caches nothing, and gives the port its writes at the commit. The
//! port that holds the whole context in memory, the reference store's, answers each method from
//! what it holds, a question by walking every aggregate, each proved against its `ensures`.

use proc_macro2::{Span, TokenStream};
use quote::quote;
use syn::Ident;

use crate::bounded_context::Table;
use crate::fact::{Question, answer};
use crate::fields::own;

/// The names the port reads and writes a table by.
pub(crate) struct Named {
    /// The method that reads one aggregate by its key, or the aggregate alone: `order`, `book`.
    pub(crate) read: Ident,
    /// The method that writes it: `put_order`, `put_book`.
    pub(crate) put: Ident,
    /// What a question over the whole table is named after: `member` in `join_any_member`.
    pub(crate) singular: String,
    /// The function of the working set that reads it as the unit of work sees it: `read_order`.
    pub(crate) seen: Ident,
    /// The function of the working set that gives the port what the unit of work wrote of it:
    /// `write_order`.
    pub(crate) write: Ident,
}

/// A name written in Rust's way for a function: `OrderLine` is `order_line`.
fn snake(name: &Ident) -> String {
    let mut out = String::new();
    for (at, c) in name.to_string().chars().enumerate() {
        if c.is_uppercase() {
            if at > 0 {
                out.push('_');
            }
            out.extend(c.to_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}

/// The names of each table's methods, in the order of the tables. A table is named after its
/// aggregate, which is the singular the block knows without guessing a plural (`orders` holds
/// `Order`, so `order` and `put_order`); where two tables hold the same aggregate, after the table
/// (`drafts_at`, `put_drafts`).
pub(crate) fn names(tables: &[Table]) -> Vec<Named> {
    tables
        .iter()
        .map(|t| {
            let alone = tables.iter().filter(|o| o.aggregate == t.aggregate).count() == 1;
            let span = t.name.span();
            let singular = if alone {
                snake(&t.aggregate)
            } else {
                t.name.to_string()
            };
            let read = match (&t.key, alone) {
                (Some(_), false) => format!("{}_at", t.name),
                (Some(_), true) | (None, true) | (None, false) => singular.clone(),
            };
            Named {
                read: Ident::new(&read, span),
                put: Ident::new(&format!("put_{singular}"), span),
                seen: Ident::new(&format!("read_{singular}"), span),
                write: Ident::new(&format!("write_{singular}"), span),
                singular,
            }
        })
        .collect()
}

/// The parts of the bounded context the port speaks of.
pub(crate) struct Ported<'a> {
    pub(crate) name: &'a Ident,
    pub(crate) working: &'a Ident,
    pub(crate) port: &'a Ident,
    pub(crate) in_memory: &'a Ident,
    pub(crate) tables: &'a [Table],
    pub(crate) named: &'a [Named],
    /// The questions each external command's fact asks, by command.
    pub(crate) questions: &'a [(Ident, Vec<Question>)],
    /// A command whose fact a tie states, if any: such a context is driven only joined, and is
    /// no `Whole` alone.
    pub(crate) tied: Option<&'a Ident>,
}

impl Ported<'_> {
    fn each(&self) -> impl Iterator<Item = (&Table, &Named)> {
        self.tables.iter().zip(self.named.iter())
    }

    /// The port: its formula, a read and a write for each table, and a question for each walk of
    /// a whole table a fact makes.
    pub(crate) fn port_trait(&self) -> TokenStream {
        let (name, port) = (self.name, self.port);
        let shown = quote! { ::vstd::prelude::old(self).shows() };
        let unchanged = quote! { final(self).shows() == ::vstd::prelude::old(self).shows() };
        let key = Ident::new("key", Span::call_site());
        let found = answer();
        let mut reads = Vec::new();
        let mut puts = Vec::new();
        for (t, n) in self.each() {
            let (table, aggregate, read, put) = (&t.name, &t.aggregate, &n.read, &n.put);
            let value = Ident::new(&snake(aggregate), Span::call_site());
            match &t.key {
                Some(key_type) => {
                    let doc = format!(" The `{aggregate}` of `{table}` under this key, or none.");
                    reads.push(quote! {
                        #[doc = #doc]
                        fn #read(&mut self, #key: #key_type) -> (#found: Option<#aggregate>)
                            ensures
                                #found == ::trustbelt_domain::context::held_in(#shown.#table, #key),
                                #unchanged;
                    });
                    let (doc, listed) = match &t.list {
                        Some(list) => (
                            format!(
                                " Writes the `{aggregate}` a command created or changed, under its \
                                 key in `{table}`. A key not stored before is added at the end of \
                                 `{list}`, a list the proofs keep and a store need not."
                            ),
                            quote! { #list: ::trustbelt_domain::context::listed_after(#shown.#list, #shown.#table, #key), },
                        ),
                        None => (
                            format!(
                                " Writes the `{aggregate}` a command created or changed, under its \
                                 key in `{table}`."
                            ),
                            quote! {},
                        ),
                    };
                    puts.push(quote! {
                        #[doc = #doc]
                        fn #put(&mut self, #key: #key_type, #value: #aggregate)
                            ensures
                                final(self).shows() == (#name {
                                    #table: #shown.#table.insert(#key, #value),
                                    #listed
                                    ..#shown
                                });
                    });
                }
                None => {
                    let doc = format!(" The `{aggregate}`, the aggregate alone `{table}`.");
                    reads.push(quote! {
                        #[doc = #doc]
                        fn #read(&mut self) -> (#found: #aggregate)
                            ensures
                                #found == #shown.#table,
                                #unchanged;
                    });
                    let doc = format!(" Writes the `{aggregate}` a command changed.");
                    puts.push(quote! {
                        #[doc = #doc]
                        fn #put(&mut self, #value: #aggregate)
                            ensures
                                final(self).shows() == (#name { #table: #value, ..#shown });
                    });
                }
            }
        }
        let questions = self.questions.iter().flat_map(|(_, asked)| asked).map(|q| {
            let (doc, question, parameters, ensures) = (&q.doc, &q.name, &q.parameters, &q.ensures);
            quote! {
                #[doc = #doc]
                fn #question(&mut self, #parameters) -> (#found: bool)
                    ensures
                        #ensures,
                        #unchanged;
            }
        });
        let doc = format!(
            " The port of `{name}`: the named methods through which a unit of work reads a store \
             and writes to it, and nothing else. A store writes the body of each, with the query \
             of its choice, held to its `ensures` against `shows`."
        );
        quote! {
            #[doc = #doc]
            pub trait #port {
                /// What the store shows: the context at the point of the order the unit of work
                /// was opened on, with what was written through this port since.
                spec fn shows(&self) -> #name;

                #(#reads)*

                #(#questions)*

                #(#puts)*
            }
        }
    }

    /// The working set, over a port: what the unit of work wrote of each table, and nothing it
    /// read.
    pub(crate) fn working_struct(&self) -> TokenStream {
        let (name, working) = (self.name, self.working);
        let fields = self.tables.iter().map(|t| {
            let (table, aggregate) = (&t.name, &t.aggregate);
            match &t.key {
                Some(key) => {
                    let doc = format!(" What the unit of work wrote of `{table}`, in order.");
                    quote! { #[doc = #doc] pub #table: ::trustbelt_domain::table::Table<#key, #aggregate> }
                }
                None => {
                    let doc = format!(" The `{aggregate}` the unit of work wrote, if it wrote one.");
                    quote! { #[doc = #doc] pub #table: Option<#aggregate> }
                }
            }
        });
        let doc = format!(
            " `{name}` as one unit of work sees it: what the store shows through its port, with \
             what the unit of work wrote over it, table by table. It keeps nothing it read: a read \
             that no write of the unit of work answers asks the port."
        );
        quote! {
            #[doc = #doc]
            pub struct #working<R> {
                /// The store's port, at the point of the order the unit of work was opened on.
                pub port: R,
                #(#fields),*
            }
        }
    }

    /// What the unit of work shows of each field of the context, from the writes `writes(table)`
    /// gives over the context `at` gives.
    fn shown_over(
        &self,
        at: &TokenStream,
        writes: &dyn Fn(usize, &Ident) -> TokenStream,
    ) -> TokenStream {
        let name = self.name;
        let fields = self.tables.iter().enumerate().map(|(index, t)| {
            let table = &t.name;
            let written = writes(index, table);
            match (&t.key, &t.list) {
                (Some(_), Some(list)) => quote! {
                    #table: ::trustbelt_domain::table::over(#at.#table, #written@),
                    #list: ::trustbelt_domain::table::listed_through(#at.#list, #at.#table, #written.rows@)
                },
                (Some(_), None) => quote! {
                    #table: ::trustbelt_domain::table::over(#at.#table, #written@)
                },
                (None, _) => {
                    let w = own("written");
                    quote! {
                        #table: match #written { Some(#w) => #w, None => #at.#table }
                    }
                }
            }
        });
        quote! { #name { #(#fields),* } }
    }

    /// The items of `Working` that speak of the port and the writes: the type of the writes, the
    /// view, what the store showed, the view over other writes, and going back to writes kept
    /// aside.
    pub(crate) fn working_items(&self) -> TokenStream {
        let types = self.tables.iter().map(|t| {
            let aggregate = &t.aggregate;
            match &t.key {
                Some(key) => quote! { ::trustbelt_domain::table::Table<#key, #aggregate> },
                None => quote! { Option<#aggregate> },
            }
        });
        let opened = quote! { self.port.shows() };
        let view = self.shown_over(&opened, &|_, table| quote! { self.#table });
        let at = own("opened_on");
        let writes = own("writes");
        let over = self.shown_over(&quote! { #at }, &|index, _| {
            let index = syn::Index::from(index);
            quote! { #writes.#index }
        });
        let aside = self.tables.iter().map(|t| {
            let table = &t.name;
            match &t.key {
                Some(_) => quote! { self.#table.duplicate() },
                None => quote! { self.#table },
            }
        });
        let parts: Vec<Ident> = self
            .tables
            .iter()
            .map(|t| own(&format!("kept_{}", t.name)))
            .collect();
        let tables: Vec<&Ident> = self.tables.iter().map(|t| &t.name).collect();
        let name = self.name;
        quote! {
            type Writes = (#(#types,)*);

            open spec fn view(&self) -> #name {
                #view
            }

            open spec fn opened_on(&self) -> #name {
                #opened
            }

            open spec fn written_over(#at: #name, #writes: Self::Writes) -> #name {
                #over
            }

            fn kept_aside(&self) -> (aside: Self::Writes) {
                (#(#aside,)*)
            }

            fn back_to(&mut self, aside: Self::Writes) {
                let (#(#parts,)*) = aside;
                #(self.#tables = #parts;)*
            }
        }
    }

    /// The functions of the working set that read one table as the unit of work sees it: what it
    /// wrote, or else what the store holds, through the port.
    pub(crate) fn reads(&self) -> Vec<TokenStream> {
        let port = self.port;
        let fns = self.each().map(|(t, n)| {
            let (table, aggregate, read, seen) = (&t.name, &t.aggregate, &n.read, &n.seen);
            let (the_port, written, key, found) =
                (own("port"), own("written"), own("key"), own("found"));
            match &t.key {
                Some(key_type) => {
                    let doc = format!(
                        " The `{aggregate}` under a key as the unit of work sees it: what it \
                         wrote of `{table}`, or else what the store holds, through the port."
                    );
                    quote! {
                        #[doc = #doc]
                        fn #seen(#the_port: &mut R, #written: &::trustbelt_domain::table::Table<#key_type, #aggregate>, #key: #key_type) -> (#found: Option<#aggregate>)
                            ensures
                                #found == ::trustbelt_domain::context::held_in(
                                    ::trustbelt_domain::table::over(::vstd::prelude::old(#the_port).shows().#table, #written@),
                                    #key,
                                ),
                                final(#the_port).shows() == ::vstd::prelude::old(#the_port).shows(),
                        {
                            proof {
                                ::trustbelt_domain::table::lemma_read_over(#the_port.shows().#table, #written@, #key);
                            }
                            match #written.get(&#key) {
                                Some(#found) => Some(*#found),
                                None => <R as #port>::#read(#the_port, #key),
                            }
                        }
                    }
                }
                None => {
                    let doc = format!(
                        " The `{aggregate}` as the unit of work sees it: what it wrote, or else \
                         what the store holds, through the port."
                    );
                    quote! {
                        #[doc = #doc]
                        fn #seen(#the_port: &mut R, #written: &Option<#aggregate>) -> (#found: #aggregate)
                            ensures
                                #found == match *#written {
                                    Some(#found) => #found,
                                    None => ::vstd::prelude::old(#the_port).shows().#table,
                                },
                                final(#the_port).shows() == ::vstd::prelude::old(#the_port).shows(),
                        {
                            match #written {
                                Some(#found) => *#found,
                                None => <R as #port>::#read(#the_port),
                            }
                        }
                    }
                }
            }
        });
        fns.collect()
    }

    /// The functions of the working set that give the port what the unit of work wrote of one
    /// table, each a function of its own (`write_order`): so that `written` reads one `ensures`
    /// for each table, and the loop over a table's writes, with what it states of the lists of
    /// writes, is proved once in a function that names no other table. Proved in `written`, the
    /// loops of every table weighed on each other, and a context of seventeen tables met the
    /// solver's limit there.
    pub(crate) fn writes(&self) -> Vec<TokenStream> {
        let (name, port) = (self.name, self.port);
        let the_port = own("port");
        let written = own("written");
        let (at, key, value) = (own("at"), own("key"), own("aggregate"));
        let fns = self.each().map(|(t, n)| {
            let (table, aggregate, put, write) = (&t.name, &t.aggregate, &n.put, &n.write);
            let start = own("before");
            match &t.key {
                Some(key_type) => {
                    let (keys, listed, wrote) = match &t.list {
                        Some(list) => (
                            quote! { #start.#list },
                            quote! { #list: ::trustbelt_domain::table::listed_through(#start.#list, #start.#table, #written.rows@.take(#at as ::vstd::prelude::int)), },
                            quote! { #list: ::trustbelt_domain::table::listed_through(::vstd::prelude::old(#the_port).shows().#list, ::vstd::prelude::old(#the_port).shows().#table, #written.rows@), },
                        ),
                        None => (quote! { ::vstd::prelude::Seq::empty() }, quote! {}, quote! {}),
                    };
                    let doc = format!(
                        " Gives the port each `{aggregate}` the unit of work wrote of `{table}`, in \
                         the order written."
                    );
                    quote! {
                        #[doc = #doc]
                        fn #write(#the_port: &mut R, #written: &::trustbelt_domain::table::Table<#key_type, #aggregate>)
                            ensures
                                final(#the_port).shows() == (#name {
                                    #table: ::trustbelt_domain::table::over(::vstd::prelude::old(#the_port).shows().#table, #written@),
                                    #wrote
                                    ..::vstd::prelude::old(#the_port).shows()
                                }),
                        {
                            let ghost #start = #the_port.shows();
                            proof {
                                ::trustbelt_domain::table::lemma_nothing_written(#keys, #start.#table, #written.rows@);
                            }
                            let mut #at: usize = 0;
                            while #at < #written.rows.len()
                                invariant
                                    #at <= #written.rows@.len(),
                                    #the_port.shows() == (#name {
                                        #table: ::trustbelt_domain::table::over(#start.#table, ::trustbelt_domain::table::shown(#written.rows@.take(#at as ::vstd::prelude::int))),
                                        #listed
                                        ..#start
                                    }),
                                decreases #written.rows@.len() - #at,
                            {
                                proof {
                                    ::trustbelt_domain::table::lemma_written_up_to(#keys, #start.#table, #written.rows@, #at as ::vstd::prelude::int);
                                }
                                let (#key, #value) = #written.rows[#at];
                                <R as #port>::#put(#the_port, #key, #value);
                                #at += 1;
                            }
                        }
                    }
                }
                None => {
                    let doc =
                        format!(" Gives the port the `{aggregate}` the unit of work wrote, if it wrote one.");
                    quote! {
                        #[doc = #doc]
                        fn #write(#the_port: &mut R, #written: Option<#aggregate>)
                            ensures
                                final(#the_port).shows() == match #written {
                                    Some(#value) => #name { #table: #value, ..::vstd::prelude::old(#the_port).shows() },
                                    None => ::vstd::prelude::old(#the_port).shows(),
                                },
                        {
                            match #written {
                                Some(#value) => <R as #port>::#put(#the_port, #value),
                                None => {}
                            }
                        }
                    }
                }
            }
        });
        fns.collect()
    }

    /// `Over` for the working set over every port of the context: made over a port with nothing
    /// written, and giving the port each write, table by table, in the order written, through
    /// the function of each table (`writes`).
    pub(crate) fn over(&self) -> TokenStream {
        let (name, working, port) = (self.name, self.working, self.port);
        let the_port = own("port");
        let made = own("working");
        let empty = self.tables.iter().map(|t| {
            let table = &t.name;
            match &t.key {
                Some(_) => quote! { #table: ::trustbelt_domain::table::Table::new() },
                None => quote! { #table: None },
            }
        });
        let nothing = self.tables.iter().filter(|t| t.key.is_some()).map(|t| {
            let table = &t.name;
            quote! { ::trustbelt_domain::table::lemma_nothing_over(#made.port.shows().#table); }
        });
        let tables: Vec<&Ident> = self.tables.iter().map(|t| &t.name).collect();
        let bound: Vec<Ident> = self
            .tables
            .iter()
            .map(|t| own(&format!("written_{}", t.name)))
            .collect();
        let calls = self.each().zip(bound.iter()).map(|((t, n), written)| {
            let write = &n.write;
            match &t.key {
                Some(_) => quote! { Self::#write(&mut #the_port, &#written); },
                None => quote! { Self::#write(&mut #the_port, #written); },
            }
        });
        quote! {
            impl<R: #port> ::trustbelt_domain::work::Over for #working<R> {
                type Port = R;

                open spec fn shows(#the_port: &R) -> #name {
                    #the_port.shows()
                }

                fn over(#the_port: R) -> (#made: Self) {
                    let #made = #working { port: #the_port, #(#empty),* };
                    proof {
                        #(#nothing)*
                    }
                    #made
                }

                fn written(self) -> (#the_port: R) {
                    let #working { port: mut #the_port, #(#tables: #bound),* } = self;
                    #(#calls)*
                    #the_port
                }
            }
        }
    }

    /// The port that holds the whole context in memory, the reference store's, each method proved
    /// against its `ensures`, and `Whole` for the working set over it: the type, and its
    /// implementations.
    pub(crate) fn in_memory(&self) -> (TokenStream, TokenStream) {
        let (name, working, port, in_memory) = (self.name, self.working, self.port, self.in_memory);
        let key = Ident::new("key", Span::call_site());
        let found = own("found");
        let fields = self.tables.iter().map(|t| {
            let (table, aggregate) = (&t.name, &t.aggregate);
            match (&t.key, &t.list) {
                (Some(key), Some(list)) => quote! {
                    pub #table: ::trustbelt_domain::table::Table<#key, #aggregate>,
                    pub #list: ::vstd::prelude::Ghost<::vstd::prelude::Seq<#key>>
                },
                (Some(key), None) => {
                    quote! { pub #table: ::trustbelt_domain::table::Table<#key, #aggregate> }
                }
                (None, _) => quote! { pub #table: #aggregate },
            }
        });
        let shown = self.tables.iter().map(|t| {
            let table = &t.name;
            match (&t.key, &t.list) {
                (Some(_), Some(list)) => quote! { #table: self.#table@, #list: self.#list@ },
                (Some(_), None) => quote! { #table: self.#table@ },
                (None, _) => quote! { #table: self.#table },
            }
        });
        let mut methods = Vec::new();
        for (t, n) in self.each() {
            let (table, aggregate, read, put) = (&t.name, &t.aggregate, &n.read, &n.put);
            let value = Ident::new(&snake(aggregate), Span::call_site());
            match &t.key {
                Some(key_type) => {
                    methods.push(quote! {
                        fn #read(&mut self, #key: #key_type) -> (#found: Option<#aggregate>) {
                            match self.#table.get(&#key) {
                                Some(#found) => Some(*#found),
                                None => None,
                            }
                        }
                    });
                    let listing = match &t.list {
                        Some(list) => quote! {
                            self.#list = Ghost(::trustbelt_domain::context::listed_after(self.#list@, self.#table@, #key));
                        },
                        None => quote! {},
                    };
                    methods.push(quote! {
                        fn #put(&mut self, #key: #key_type, #value: #aggregate) {
                            #listing
                            self.#table.put(#key, #value);
                        }
                    });
                }
                None => {
                    methods.push(quote! {
                        fn #read(&mut self) -> (#found: #aggregate) {
                            self.#table
                        }
                    });
                    methods.push(quote! {
                        fn #put(&mut self, #value: #aggregate) {
                            self.#table = #value;
                        }
                    });
                }
            }
        }
        let answer = answer();
        for q in self.questions.iter().flat_map(|(_, asked)| asked) {
            let (question, parameters, held) = (&q.name, &q.parameters, &q.held);
            methods.push(quote! {
                fn #question(&mut self, #parameters) -> (#answer: bool) {
                    #held
                }
            });
        }
        let initial = self.tables.iter().map(|t| {
            let (table, aggregate) = (&t.name, &t.aggregate);
            match (&t.key, &t.list) {
                (Some(_), Some(list)) => quote! {
                    #table: ::trustbelt_domain::table::Table::new(),
                    #list: Ghost(::vstd::prelude::Seq::empty())
                },
                (Some(_), None) => quote! { #table: ::trustbelt_domain::table::Table::new() },
                (None, _) => {
                    quote! { #table: <#aggregate as ::trustbelt_domain::aggregate::Aggregate>::new() }
                }
            }
        });
        let the_port = own("port");
        let copied = self.tables.iter().map(|t| {
            let table = &t.name;
            match (&t.key, &t.list) {
                (Some(_), Some(list)) => quote! {
                    #table: #the_port.#table.duplicate(),
                    #list: Ghost(#the_port.#list@)
                },
                (Some(_), None) => quote! { #table: #the_port.#table.duplicate() },
                (None, _) => quote! { #table: #the_port.#table },
            }
        });
        let doc = format!(
            " The port that holds `{name}` whole in memory: the reference store's \
             (`Memory` of `trustbelt-application`). It answers each named method from the whole context it holds, a \
             question over a whole table by walking every aggregate, each proved against its \
             `ensures`."
        );
        // A context with a fact a tie states is driven only joined: its working set is held in
        // memory as a side of the pair, and no store drives it alone.
        let whole = match self.tied {
            None => quote! { impl<R: #port> ::trustbelt_domain::work::Whole for #working<R> {} },
            Some(_) => quote! {},
        };
        let held = quote! {
            #[doc = #doc]
            pub struct #in_memory {
                #(#fields),*
            }
        };
        let implemented = quote! {
            impl #port for #in_memory {
                open spec fn shows(&self) -> #name {
                    #name { #(#shown),* }
                }

                #(#methods)*
            }

            #whole

            impl ::trustbelt_domain::work::Held for #working<#in_memory> {
                fn initial() -> (#the_port: #in_memory) {
                    #in_memory { #(#initial),* }
                }

                fn copied(#the_port: &#in_memory) -> (copy: #in_memory) {
                    #in_memory { #(#copied),* }
                }
            }
        };
        (held, implemented)
    }
}

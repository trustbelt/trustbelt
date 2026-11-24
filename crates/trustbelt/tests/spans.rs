//! Where what a block becomes stands in the author's text: an assertion the frame's macros write
//! for a row is placed at the state as the row names it, so that Verus reports a failure there.
//! The macros' own tests compare what a block becomes as text, which carries no place; this crate
//! reads places (`span-locations`). It tests the frame's macros, so it is left out of the
//! published package.

use proc_macro2::TokenStream;

/// The shop's order written with rows of several states and `itself`.
const AGGREGATE_SHORT: &str = r#"
    /// An order.
    Order {
        /// Open.
        Open { attempts: Attempts } invariant attempts.at_least_one() refuses { attempts: Attempts::NONE },
        /// Paid.
        Paid,
        /// Closed.
        Closed,
    }
    handles: RecordPayment,
    initial: Open { attempts: Attempts::THREE },
    terminal: Paid | Closed,
    steps left {
        Open(order) => order.attempts.count() + 1,
    }
    may become {
        Open(before) => itself(after): after.attempts <= before.attempts,
        Open => Paid | Closed,
    }
"#;

/// Each place in the author's text: the line and the column of each token named `word` in the
/// body of the function `function` of what a block becomes.
fn placed_in(out: &TokenStream, function: &str, word: &str) -> Vec<(usize, usize)> {
    use proc_macro2::TokenTree;
    fn inside(stream: TokenStream, word: &str, out: &mut Vec<(usize, usize)>) {
        for tree in stream {
            match tree {
                TokenTree::Ident(found) if found == word => {
                    let at = found.span().start();
                    out.push((at.line, at.column));
                }
                TokenTree::Group(group) => inside(group.stream(), word, out),
                TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
            }
        }
    }
    fn find(stream: TokenStream, function: &str, word: &str, out: &mut Vec<(usize, usize)>) {
        let trees: Vec<TokenTree> = stream.into_iter().collect();
        for (at, tree) in trees.iter().enumerate() {
            match tree {
                TokenTree::Ident(name) if name == function && at > 0 => {
                    let after_fn = matches!(&trees[at - 1], TokenTree::Ident(f) if f == "fn");
                    let body = trees[at..].iter().find_map(|t| match t {
                        TokenTree::Group(g) if g.delimiter() == proc_macro2::Delimiter::Brace => {
                            Some(g.stream())
                        }
                        _ => None,
                    });
                    if let (true, Some(body)) = (after_fn, body) {
                        inside(body, word, out);
                    }
                }
                TokenTree::Group(group) => find(group.stream(), function, word, out),
                TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
            }
        }
    }
    let mut found = Vec::new();
    find(out.clone(), function, word, &mut found);
    found
}

/// Where the author's text names a word: each line and column of `word` on the line that holds
/// `row`, at the place a token's span reports.
fn written_at(text: &str, row: &str, word: &str) -> Vec<(usize, usize)> {
    let (index, line) = text
        .lines()
        .enumerate()
        .find(|(_, line)| line.contains(row))
        .unwrap_or_else(|| panic!("no line holds `{row}`"));
    line.match_indices(word)
        .map(|(column, _)| (index + 1, column))
        .collect()
}

/// That the steps left fall is asserted at each state as its row of `steps left` names it, and
/// that `may become` is transitive at each state as the first row that names it does; a terminal
/// state, whose rows the block writes, is asserted at the state as `terminal` names it, also where
/// `terminal` names several: a failure is reported at the state in the row that says it.
#[test]
fn a_row_of_several_states_asserts_at_each_state_as_the_row_names_it() {
    let out = trustbelt_dsl::expand_aggregate(
        AGGREGATE_SHORT.parse().expect("the sample is Rust tokens"),
    )
    .expect("accepted");
    let ended = written_at(AGGREGATE_SHORT, "terminal: Paid | Closed", "Paid")
        .into_iter()
        .chain(written_at(
            AGGREGATE_SHORT,
            "terminal: Paid | Closed",
            "Closed",
        ))
        .collect::<Vec<_>>();
    let advances = placed_in(&out, "advances", "assert");
    assert_eq!(advances.len(), 3, "{advances:?}");
    assert_eq!(advances[1..].to_vec(), ended, "{advances:?}");
    assert_eq!(
        advances[0],
        written_at(AGGREGATE_SHORT, "Open(order) => order", "Open")[0]
    );
    let transitive = placed_in(&out, "transition_is_transitive", "assert");
    assert_eq!(transitive.len(), 3, "{transitive:?}");
    assert_eq!(transitive[1..].to_vec(), ended, "{transitive:?}");
    // The state `Open` is transitive at its first row, `Open(before) => itself(after)`.
    assert_eq!(
        transitive[0],
        written_at(AGGREGATE_SHORT, "Open(before) => itself(after)", "Open")[0]
    );
}

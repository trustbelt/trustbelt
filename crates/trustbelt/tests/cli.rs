//! Transcripts of the command line, kept in `tests/cmd/`. Regenerate them with
//! `TRYCMD=overwrite cargo test -p trustbelt --test cli` and read the difference.

#[test]
fn transcripts() {
    trycmd::TestCases::new().case("tests/cmd/*.trycmd");
}

//! Text a domain stores and compares and never looks into: a name, an address.
//!
//! A domain declares a text as a value of its own, `Address(Text);`, and does three things with
//! it: it stores it, copies it, and compares two for equality. It has no length, no characters
//! and no way to join two, so a decision cannot read anything in it, and what the type holds
//! underneath is the frame's to choose. Today it holds the text itself, as UTF-8, inline and of a
//! bounded length, so that it can be copied as a number is and compared by Verus as a value; an
//! application that keeps personal data outside the domain could one day give a token in its
//! place, and no block would change.
//!
//! The application makes a text with `Text::new`, which refuses one longer than `BYTES`, and reads
//! it back with `bytes`. Example data writes a text with its content (`Address("12 Mill Lane")`),
//! which a block writes as `Text::spec_written` of its bytes: the text `Text::new` gives for that
//! content, proved. The formulas of a text are closed, so that a domain reads nothing in one;
//! `group_written` gives Verus what example data needs of them, that a text holds the content it
//! was written with and that two contents differ where a byte does, and the blocks use it in each
//! proof of example data that writes a text.

use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

/// The most bytes of UTF-8 a text holds.
pub const BYTES: usize = 255;

/// A text: at most `BYTES` bytes of UTF-8, held in place, so that it is copied as a number is.
///
/// Its fields are its own: a domain reads nothing of it, and two texts are equal exactly when
/// they hold the same bytes, since every byte past its length is zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub struct Text {
    bytes: [u8; 255],
    len: u8,
}

/// The bytes of a text in place: the first `count` of `content`, and zero after them.
pub closed spec fn filled(content: Seq<u8>, count: nat) -> [u8; 255]
    decreases count,
{
    if count == 0 {
        vstd::array::spec_array_fill_for_copy_type(0u8)
    } else {
        vstd::array::spec_array_update(
            filled(content, (count - 1) as nat),
            count - 1,
            content[count - 1],
        )
    }
}

impl Text {
    /// The text of these bytes, as example data writes it: what `new` gives for a content of
    /// these bytes. A content longer than `BYTES` is cut at `BYTES`, which `new` refuses.
    pub closed spec fn spec_written(content: Seq<u8>) -> Text {
        let count: nat = if content.len() <= BYTES {
            content.len()
        } else {
            BYTES as nat
        };
        Text { bytes: filled(content, count), len: count as u8 }
    }

    /// The bytes the text holds.
    pub closed spec fn spec_bytes(self) -> Seq<u8> {
        self.bytes@.take(self.len as int)
    }

    /// The text of a content, or `None` when it is longer than `BYTES`: the application refuses
    /// such a text where it arrives.
    pub fn new(content: &str) -> (text: Option<Text>)
        ensures
            match text {
                Some(text) => content.spec_bytes().len() <= BYTES && text == Text::spec_written(
                    content.spec_bytes(),
                ) && text.spec_bytes() == content.spec_bytes(),
                None => content.spec_bytes().len() > BYTES,
            },
    {
        let given = content.as_bytes();
        let count = given.len();
        if count > BYTES {
            return None;
        }
        let mut bytes: [u8; 255] = [0u8;255];
        proof {
            assert(bytes == filled(content.spec_bytes(), 0));
        }
        let mut at: usize = 0;
        while at < count
            invariant
                at <= count,
                count == given@.len(),
                given@ == content.spec_bytes(),
                count <= BYTES,
                bytes == filled(content.spec_bytes(), at as nat),
                forall|earlier: int| 0 <= earlier < at ==> bytes@[earlier] == given@[earlier],
            decreases count - at,
        {
            let ghost before = bytes;
            bytes[at] = given[at];
            proof {
                assert(bytes =~= vstd::array::spec_array_update(
                    before,
                    at as int,
                    given@[at as int],
                ));
            }
            at += 1;
        }
        let text = Text { bytes, len: count as u8 };
        proof {
            assert(text.spec_bytes() =~= content.spec_bytes());
        }
        Some(text)
    }

    /// The places of a text written from `content`, before its `count`th: the content's bytes.
    proof fn lemma_filled(content: Seq<u8>, count: nat)
        requires
            count <= content.len(),
            count <= BYTES,
        ensures
            forall|at: int|
                0 <= at < count ==> #[trigger] filled(content, count)@[at] == content[at],
        decreases count,
    {
        broadcast use vstd::array::group_array_axioms;

        if count > 0 {
            Text::lemma_filled(content, (count - 1) as nat);
            let before = filled(content, (count - 1) as nat);
            assert(filled(content, count)@ == before@.update(count - 1, content[count - 1]));
        }
    }

    /// A text written from a content of at most `BYTES` bytes holds that content, so two texts
    /// written from different contents are different texts: what a domain's example data needs to
    /// show the branch of a decision where two texts differ.
    pub broadcast proof fn lemma_written_holds_its_content(content: Seq<u8>)
        requires
            content.len() <= BYTES,
        ensures
            (#[trigger] Text::spec_written(content)).spec_bytes() == content,
    {
        broadcast use vstd::array::group_array_axioms;

        Text::lemma_filled(content, content.len());
        assert(Text::spec_written(content).spec_bytes() =~= content);
    }

    /// Two contents of bytes written one byte after another are equal only when they end in the
    /// same byte after equal contents: with it, Verus tells two contents of example data apart,
    /// byte by byte, though the same length.
    pub broadcast proof fn lemma_bytes_pushed(
        before: Seq<u8>,
        byte: u8,
        other: Seq<u8>,
        other_byte: u8,
    )
        ensures
            #[trigger] before.push(byte) == #[trigger] other.push(other_byte) ==> before == other
                && byte == other_byte,
    {
        if before.push(byte) == other.push(other_byte) {
            assert(before.push(byte)[before.len() as int] == byte);
            assert(other.push(other_byte)[other.len() as int] == other_byte);
            assert(before =~= before.push(byte).drop_last());
            assert(other =~= other.push(other_byte).drop_last());
        }
    }

    /// The bytes the text holds, for the application to read back: valid UTF-8 for a text `new`
    /// made.
    pub fn bytes(&self) -> (bytes: &[u8])
        ensures
            bytes@ == self.spec_bytes(),
    {
        vstd::slice::slice_subrange(self.bytes.as_slice(), 0, self.len as usize)
    }
}

/// What example data needs of the texts it writes: that each holds its content, and that two
/// contents written byte by byte differ where a byte does. The blocks use it in every proof of
/// example data.
pub broadcast group group_written {
    Text::lemma_written_holds_its_content,
    Text::lemma_bytes_pushed,
}

} // verus!

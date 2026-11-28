//! BLAKE3, the hash rustc writes in the dep-info of a crate for each file it read
//! (`# checksum:blake3=<hex> file_len:<n> <path>`), and keyed, the seal of a record of a proof.
//!
//! The record of a proof (`proved`) compares the hash of each file as it stands with the one rustc
//! wrote for the text it read, so that a file changed while Verus ran, and changed back, is never
//! taken for the text proved. It is the specification's own construction, written plainly: a
//! tree of chunks of 1024 bytes, each compressed a block of 64 bytes at a time, and held to the
//! test vectors the specification publishes.

const BLOCK_LEN: usize = 64;
const CHUNK_LEN: usize = 1024;

const CHUNK_START: u32 = 1 << 0;
const CHUNK_END: u32 = 1 << 1;
const PARENT: u32 = 1 << 2;
const ROOT: u32 = 1 << 3;
const KEYED_HASH: u32 = 1 << 4;

const IV: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];

const PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

fn g(state: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, x: u32, y: u32) {
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(x);
    state[d] = (state[d] ^ state[a]).rotate_right(16);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(12);
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(y);
    state[d] = (state[d] ^ state[a]).rotate_right(8);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(7);
}

fn round(state: &mut [u32; 16], m: &[u32; 16]) {
    g(state, 0, 4, 8, 12, m[0], m[1]);
    g(state, 1, 5, 9, 13, m[2], m[3]);
    g(state, 2, 6, 10, 14, m[4], m[5]);
    g(state, 3, 7, 11, 15, m[6], m[7]);
    g(state, 0, 5, 10, 15, m[8], m[9]);
    g(state, 1, 6, 11, 12, m[10], m[11]);
    g(state, 2, 7, 8, 13, m[12], m[13]);
    g(state, 3, 4, 9, 14, m[14], m[15]);
}

fn compress(
    chaining: &[u32; 8],
    block: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let mut state = [
        chaining[0],
        chaining[1],
        chaining[2],
        chaining[3],
        chaining[4],
        chaining[5],
        chaining[6],
        chaining[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len,
        flags,
    ];
    let mut m = *block;
    for index in 0..7 {
        round(&mut state, &m);
        if index < 6 {
            let mut permuted = [0; 16];
            for (to, from) in PERMUTATION.iter().enumerate() {
                permuted[to] = m[*from];
            }
            m = permuted;
        }
    }
    for i in 0..8 {
        state[i] ^= state[i + 8];
        state[i + 8] ^= chaining[i];
    }
    state
}

fn first_eight(words: [u32; 16]) -> [u32; 8] {
    let mut out = [0; 8];
    out.copy_from_slice(&words[..8]);
    out
}

fn words_of(bytes: &[u8; BLOCK_LEN]) -> [u32; 16] {
    let mut words = [0; 16];
    for (word, four) in words.iter_mut().zip(bytes.as_chunks::<4>().0) {
        *word = u32::from_le_bytes(*four);
    }
    words
}

/// What a node of the tree compresses to, kept until it is known whether it is the root.
struct Output {
    chaining: [u32; 8],
    block: [u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
}

impl Output {
    fn chaining_value(&self) -> [u32; 8] {
        first_eight(compress(
            &self.chaining,
            &self.block,
            self.counter,
            self.block_len,
            self.flags,
        ))
    }

    fn root(&self) -> [u8; 32] {
        let words = compress(
            &self.chaining,
            &self.block,
            0,
            self.block_len,
            self.flags | ROOT,
        );
        let mut out = [0; 32];
        for (four, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(words.iter()) {
            four.copy_from_slice(&word.to_le_bytes());
        }
        out
    }
}

struct Chunk {
    chaining: [u32; 8],
    counter: u64,
    block: [u8; BLOCK_LEN],
    block_len: usize,
    blocks_compressed: usize,
    flags: u32,
}

impl Chunk {
    fn new(key: [u32; 8], counter: u64, flags: u32) -> Chunk {
        Chunk {
            chaining: key,
            counter,
            block: [0; BLOCK_LEN],
            block_len: 0,
            blocks_compressed: 0,
            flags,
        }
    }

    fn len(&self) -> usize {
        BLOCK_LEN * self.blocks_compressed + self.block_len
    }

    fn start(&self) -> u32 {
        if self.blocks_compressed == 0 {
            CHUNK_START
        } else {
            0
        }
    }

    fn update(&mut self, mut input: &[u8]) {
        while !input.is_empty() {
            if self.block_len == BLOCK_LEN {
                self.chaining = first_eight(compress(
                    &self.chaining,
                    &words_of(&self.block),
                    self.counter,
                    BLOCK_LEN as u32,
                    self.flags | self.start(),
                ));
                self.blocks_compressed += 1;
                self.block = [0; BLOCK_LEN];
                self.block_len = 0;
            }
            let take = (BLOCK_LEN - self.block_len).min(input.len());
            self.block[self.block_len..self.block_len + take].copy_from_slice(&input[..take]);
            self.block_len += take;
            input = &input[take..];
        }
    }

    fn output(&self) -> Output {
        Output {
            chaining: self.chaining,
            block: words_of(&self.block),
            counter: self.counter,
            block_len: self.block_len as u32,
            flags: self.flags | self.start() | CHUNK_END,
        }
    }
}

fn parent(left: [u32; 8], right: [u32; 8], key: [u32; 8], flags: u32) -> Output {
    let mut block = [0; 16];
    block[..8].copy_from_slice(&left);
    block[8..].copy_from_slice(&right);
    Output {
        chaining: key,
        block,
        counter: 0,
        block_len: BLOCK_LEN as u32,
        flags: PARENT | flags,
    }
}

/// A hash taken a piece at a time.
pub struct Hasher {
    chunk: Chunk,
    key: [u32; 8],
    stack: Vec<[u32; 8]>,
    flags: u32,
}

impl Hasher {
    pub fn new() -> Hasher {
        Hasher {
            chunk: Chunk::new(IV, 0, 0),
            key: IV,
            stack: Vec::new(),
            flags: 0,
        }
    }

    /// The keyed hash, a seal only the holder of the key can make.
    pub fn keyed(key: &[u8; 32]) -> Hasher {
        let mut words = [0; 8];
        for (word, four) in words.iter_mut().zip(key.as_chunks::<4>().0) {
            *word = u32::from_le_bytes(*four);
        }
        Hasher {
            chunk: Chunk::new(words, 0, KEYED_HASH),
            key: words,
            stack: Vec::new(),
            flags: KEYED_HASH,
        }
    }

    pub fn update(&mut self, mut input: &[u8]) -> &mut Hasher {
        while !input.is_empty() {
            if self.chunk.len() == CHUNK_LEN {
                let mut chaining = self.chunk.output().chaining_value();
                let mut total = self.chunk.counter + 1;
                while total & 1 == 0 {
                    let left = self.stack.pop().unwrap_or(IV);
                    chaining = parent(left, chaining, self.key, self.flags).chaining_value();
                    total >>= 1;
                }
                self.stack.push(chaining);
                self.chunk = Chunk::new(self.key, self.chunk.counter + 1, self.flags);
            }
            let take = (CHUNK_LEN - self.chunk.len()).min(input.len());
            self.chunk.update(&input[..take]);
            input = &input[take..];
        }
        self
    }

    pub fn finalize(&self) -> [u8; 32] {
        let mut output = self.chunk.output();
        for left in self.stack.iter().rev() {
            output = parent(*left, output.chaining_value(), self.key, self.flags);
        }
        output.root()
    }

    /// The hash in lower-case hexadecimal, as the dep-info writes it.
    pub fn hex(&self) -> String {
        crate::record::hex(&self.finalize())
    }
}

/// The hash of `bytes`, in lower-case hexadecimal.
pub fn hex(bytes: &[u8]) -> String {
    Hasher::new().update(bytes).hex()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The input of the specification's test vectors: the bytes 0 to 250, over and over.
    fn input(len: usize) -> Vec<u8> {
        (0..len).map(|i| (i % 251) as u8).collect()
    }

    /// From `test_vectors/test_vectors.json` of the BLAKE3 repository: the hash and the hash keyed
    /// with `whats the Elvish word for friend`, of lengths on each side of a block, a chunk and
    /// trees of chunks of every shape.
    const VECTORS: [(usize, &str, &str); 11] = [
        (
            0,
            "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
            "92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26",
        ),
        (
            1,
            "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213",
            "6d7878dfff2f485635d39013278ae14f1454b8c0a3a2d34bc1ab38228a80c95b",
        ),
        (
            1023,
            "10108970eeda3eb932baac1428c7a2163b0e924c9a9e25b35bba72b28f70bd11",
            "c951ecdf03288d0fcc96ee3413563d8a6d3589547f2c2fb36d9786470f1b9d6e",
        ),
        (
            1024,
            "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7",
            "75c46f6f3d9eb4f55ecaaee480db732e6c2105546f1e675003687c31719c7ba4",
        ),
        (
            1025,
            "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444",
            "357dc55de0c7e382c900fd6e320acc04146be01db6a8ce7210b7189bd664ea69",
        ),
        (
            2048,
            "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a",
            "879cf1fa2ea0e79126cb1063617a05b6ad9d0b696d0d757cf053439f60a99dd1",
        ),
        (
            2049,
            "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030",
            "9f29700902f7c86e514ddc4df1e3049f258b2472b6dd5267f61bf13983b78dd5",
        ),
        (
            3072,
            "b98cb0ff3623be03326b373de6b9095218513e64f1ee2edd2525c7ad1e5cffd2",
            "044a0e7b172a312dc02a4c9a818c036ffa2776368d7f528268d2e6b5df191770",
        ),
        (
            8193,
            "bab6c09cb8ce8cf459261398d2e7aef35700bf488116ceb94a36d0f5f1b7bc3b",
            "954a2a75420c8d6547e3ba5b98d963e6fa6491addc8c023189cc519821b4a1f5",
        ),
        (
            31744,
            "62b6960e1a44bcc1eb1a611a8d6235b6b4b78f32e7abc4fb4c6cdcce94895c47",
            "efa53b389ab67c593dba624d898d0f7353ab99e4ac9d42302ee64cbf9939a419",
        ),
        (
            102400,
            "bc3e3d41a1146b069abffad3c0d44860cf664390afce4d9661f7902e7943e085",
            "1c35d1a5811083fd7119f5d5d1ba027b4d01c0c6c49fb6ff2cf75393ea5db4a7",
        ),
    ];

    #[test]
    fn the_hashes_are_the_specifications() {
        let key = *b"whats the Elvish word for friend";
        for (len, hash, keyed) in VECTORS {
            let bytes = input(len);
            assert_eq!(super::hex(&bytes), hash, "{len} bytes");
            assert_eq!(
                Hasher::keyed(&key).update(&bytes).hex(),
                keyed,
                "{len} bytes keyed"
            );
            // Fed in pieces of every size that crosses a block and a chunk.
            for piece in [1, 63, 64, 65, 1000, 1024, 4097] {
                let mut hasher = Hasher::new();
                for part in bytes.chunks(piece) {
                    hasher.update(part);
                }
                assert_eq!(hasher.hex(), hash, "{len} bytes in pieces of {piece}");
            }
        }
    }
}

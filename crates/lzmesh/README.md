# lzmesh

Apple LZMESH (`COMPRESSION_LZMESH`, `0xE05`) encoder and decoder for `crush-lz`,
in safe Rust (`#![forbid(unsafe_code)]`). Streams decode with macOS
`libcompression`, and the decoder reads Apple's own streams. The format notes
are in [`docs/lzmesh-format-notes.md`](../../docs/lzmesh-format-notes.md).

```rust
let packed = lzmesh::compress(b"hello hello hello hello", lzmesh::Level::DEFAULT).unwrap();
assert_eq!(lzmesh::decompress(&packed).unwrap(), b"hello hello hello hello");
```

For many small inputs, such as 64 KiB blocks, keep an `Encoder` and a
`Decoder`: they hold their tables and buffers between calls instead of
allocating them each time.

## Levels

Levels range from -2 to 10; the default is 0. Out-of-range levels are clamped.

[500 MiB corpus](../../README.md#reproducing-the-corpus) in 64 KiB blocks, one
Apple M5 Max Super core. `saved%` is the percentage reduction in size. Decode
columns measure each row's output with this crate's decoder (`ours`) and
`libcompression` (`apple`). [Benchmark data](../../docs/bench-run.txt).

<!-- TABLE:results:lzmesh -->
| level | saved% | enc MB/s | dec MB/s (ours) | dec MB/s (apple) |
|---|---|---|---|---|
| -2 | 69.19% | 274 | 2476 | 3095 |
| -1 | 72.45% | 218 | 2327 | 2948 |
| **0 (def)** | **72.87%** | **200** | **2467** | **3117** |
| *Apple* | *72.68%* | *373* | *2131* | *2697* |
| 1 | 73.24% | 159 | 2436 | 3098 |
| 2 | 73.39% | 146 | 2471 | 3149 |
| 3 | 73.50% | 125 | 2484 | 3165 |
| 4 | 73.61% | 94.44 | 2518 | 3193 |
| 5 | 73.67% | 77.87 | 2517 | 3208 |
| 6 | 74.11% | 17.82 | 2530 | 3198 |
| 7 | 74.22% | 15.26 | 2529 | 3196 |
| 8 | 74.39% | 10.35 | 2539 | 3237 |
| 9 | 74.44% | 7.891 | 2535 | 3232 |
| 10 | 74.45% | 7.177 | 2541 | 3239 |
<!-- /TABLE:results:lzmesh -->

## Strategies and settings

Each level runs one of three strategies. A strategy's table lists only the
settings that change between its levels.

### Fast (levels -2 to 0)

- Probes three hash tables (5, 8 and 3 bytes, the last for distances under
  4 KiB) and the four repeat distances at each position, and picks by
  estimated bit savings.
- Indexes `max_depth` positions inside each match, counted from each end.
- After a run of 2^`lookahead` literals, the search step grows by a byte.
- A match shorter than `search_depth` bytes is checked against one found at
  the next position (0 means greedy).

<!-- TABLE:settings:lzmesh:Fast -->
| level | hash_bits | max_depth | lookahead | search_depth |
|---|---|---|---|---|
| -2 | 14 | 2 | 3 | 0 |
| -1 | 16 | 8 | 6 | 0 |
| **0 (def)** | 16 | 8 | 6 | 12 |
<!-- /TABLE:settings:lzmesh:Fast -->

### Lazy (levels 1 to 5)

- Lazy parse over a `hash_bits` table, following up to `max_depth`
  candidates per position.
- Searches a hash chain up to depth 8 and hash rows above it.

<!-- TABLE:settings:lzmesh:Lazy -->
| level | hash_bits | max_depth |
|---|---|---|
| 1 | 17 | 2 |
| 2 | 17 | 4 |
| 3 | 17 | 8 |
| 4 | 18 | 24 |
| 5 | 18 | 64 |
<!-- /TABLE:settings:lzmesh:Lazy -->

### Optimal (levels 6 to 10)

- Optimal parse over a binary tree, visiting up to `search_depth` nodes per
  position and accepting any match of `lookahead` bytes or longer at once.
- Parses in 64 KiB chunks. The first chunk is priced from a greedy parse of
  its matches, each later one from the chunk before.
- An input of one chunk runs `iterations` passes, each priced from the
  previous pass, and keeps the cheapest. Larger inputs take one pass per chunk.

<!-- TABLE:settings:lzmesh:Optimal -->
| level | hash_bits | search_depth | lookahead | iterations |
|---|---|---|---|---|
| 6 | 17 | 8 | 64 | 1 |
| 7 | 17 | 16 | 96 | 1 |
| 8 | 18 | 16 | 128 | 2 |
| 9 | 18 | 32 | 128 | 3 |
| 10 | 18 | 128 | 192 | 3 |
<!-- /TABLE:settings:lzmesh:Optimal -->

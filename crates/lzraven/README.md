# lzraven

Apple LZRAVEN (`COMPRESSION_LZRAVEN`, `0xD05`) encoder and decoder for
`crush-lz`, in safe Rust. Streams decode with macOS `libcompression`, and the
decoder reads Apple's own streams.

```rust
let packed = lzraven::compress(input, lzraven::Level(0))?;
assert_eq!(lzraven::decompress(&packed)?, input);
```

`compress_into` and `decompress_into` work on caller buffers;
`compress_bound` gives the largest stream an input can produce. Inputs up to
4 GiB are accepted.

## Levels

Levels range from -5 to 6; the default is 0. Out-of-range levels are an error.

Whole files of the [500 MiB corpus](../../README.md#reproducing-the-corpus),
one Apple M5 Max Super core. `saved%` is the percentage reduction in size.
LZMESH rows use the [`lzmesh`](../lzmesh) crate on the same files. Measured
with `examples/bench.rs`, one engine per process.

| level | saved% | enc MB/s |
|---|---|---|
| -5 | 77.04% | 69.1 |
| -4 | 77.73% | 56.1 |
| -3 | 78.11% | 36.0 |
| -2 | 78.76% | 20.5 |
| -1 | 79.16% | 16.9 |
| **0 (def)** | **79.59%** | **12.6** |
| *Apple* | *80.19%* | *11.3* |
| 1 | 79.86% | 10.5 |
| 2 | 80.10% | 8.74 |
| 3 | 80.18% | 7.70 |
| 4 | 80.21% | 6.89 |
| 5 | 80.24% | 6.15 |
| 6 | 80.25% | 5.43 |

LZMESH on the same files, for comparison:

| LZMESH level | saved% | enc MB/s |
|---|---|---|
| 0 | 75.08% | 219.6 |
| 4 | 76.24% | 94.6 |
| 6 | 77.08% | 14.9 |
| 7 | 77.40% | 11.8 |
| 10 | 77.51% | 9.80 |

Decoding, MB/s, of Apple's streams:

| decoder | MB/s |
|---|---|
| lzraven | 406 |
| *Apple* | *491* |

LZMESH decodes the same corpus at 2301 MB/s.

## Strategies and settings

- Lazy (levels -5 to -3): one-step lazy matching over a hash chain, priced
  from the live model.
- Optimal (levels -2 and up): a forward optimal parse in chunks of up to 4096
  positions, priced from the live model. Each position carries its own state
  and repeat distances, and the parse also tries a match or repeat followed by
  a literal and a repeat. Levels -2 and -1 find matches with a hash chain,
  the rest with a binary tree.
- `depth` is the candidates visited per position and `nice` the match length
  that ends the search. Every level matches up to 16 MiB back.
- Branch filters (ARM64 and x86) are chosen per 512 KiB block by counting
  how many branch targets repeat once made absolute.

| level | strategy | depth | nice |
|---|---|---|---|
| -5 | lazy | 4 | 16 |
| -4 | lazy | 16 | 32 |
| -3 | lazy | 64 | 64 |
| -2 | optimal, chain | 4 | 24 |
| -1 | optimal, chain | 8 | 32 |
| **0 (def)** | optimal, tree | 8 | 32 |
| 1 | optimal, tree | 12 | 48 |
| 2 | optimal, tree | 24 | 64 |
| 3 | optimal, tree | 32 | 96 |
| 4 | optimal, tree | 64 | 128 |
| 5 | optimal, tree | 96 | 192 |
| 6 | optimal, tree | 128 | 273 |

## Memory

The match finder takes about 8 bytes (binary tree) or 4 bytes (hash chain) per
input byte, rounded up to a power of two, plus up to 16 MiB of hash heads: at
most 148 MiB once inputs pass the 16 MiB window. Encoding also copies the
input. Decoding allocates only the output.

## License

MPL-2.0.

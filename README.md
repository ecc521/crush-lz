# crush-lz

LZFSE, LZVN, LZBITMAP, LZ4, LZMESH and LZRAVEN encoders and decoders for
Apple-compatible compression streams. Written in C and Rust, with Rust bindings and a CLI. Higher
compression levels target smaller output for APFS filesystem compression.

To compress files on APFS with these encoders, see
[apfscompress](https://github.com/ecc521/apfscompress).

| crate | contents | license | docs |
|---|---|---|---|
| [`crushlzfse`](crates/crushlzfse) | LZFSE and LZVN encoders and decoders | MPL-2.0 AND BSD-3-Clause | [crates.io](https://crates.io/crates/crushlzfse) · [docs.rs](https://docs.rs/crushlzfse) |
| [`lzbitmap`](crates/lzbitmap) | LZBITMAP encoder and decoder | MPL-2.0 AND MIT | [crates.io](https://crates.io/crates/lzbitmap) · [docs.rs](https://docs.rs/lzbitmap) |
| [`crushlz4`](crates/crushlz4) | LZ4 encoder and decoder | MPL-2.0 AND BSD-2-Clause | [crates.io](https://crates.io/crates/crushlz4) · [docs.rs](https://docs.rs/crushlz4) |
| [`lzmesh`](crates/lzmesh) | LZMESH encoder and decoder | MPL-2.0 | [crates.io](https://crates.io/crates/lzmesh) · [docs.rs](https://docs.rs/lzmesh) |
| [`lzraven`](crates/lzraven) | LZRAVEN encoder and decoder | MPL-2.0 | [crates.io](https://crates.io/crates/lzraven) · [docs.rs](https://docs.rs/lzraven) |
| [`crushlz`](crates/crushlz) | Combined Rust API and CLI | MPL-2.0 AND MIT AND BSD-2-Clause AND BSD-3-Clause | [crates.io](https://crates.io/crates/crushlz) · [docs.rs](https://docs.rs/crushlz) |

## Compatibility

CrushLZ must decode streams produced by Apple's encoders, and its output must
be readable by Apple's decoders. See the [compatibility contract](CONTRIBUTING.md#compatibility-contract)
for requirements and exceptions.

## Results

[500 MiB corpus](#reproducing-the-corpus) in 64 KiB blocks, one Apple M5 Max
Super core. Cells show `saved% / encode MB/s`; `saved%` is the percentage reduction in size.
Level 0 is the default. 

<!-- TABLE:results:all -->
| level | LZFSE | LZVN | LZBITMAP | LZ4 | LZMESH |
|---|---|---|---|---|---|
| -5 | 65.48% / 1057 | 58.66% / 1315 | 60.22% / 835 | 22.53% / 4823 | n/a |
| -4 | 67.28% / 944 | 62.14% / 984 | 63.83% / 795 | 31.57% / 3331 | n/a |
| -3 | 68.55% / 846 | 63.12% / 745 | 64.82% / 666 | 40.39% / 2326 | n/a |
| -2 | 69.43% / 701 | 64.23% / 231 | 65.56% / 602 | 47.12% / 1773 | 69.19% / 273 |
| -1 | 70.21% / 502 | 65.50% / 183 | 66.48% / 503 | 54.28% / 1299 | 72.45% / 217 |
| **0 (def)** | 70.54% / 330 | 66.31% / 146 | 66.63% / 459 | 58.53% / 1089 | 72.87% / 201 |
| *Apple* | *70.58% / 198* | *66.32% / 136* | *66.28% / 514* | *57.81% / 1209* | *72.68% / 370* |
| 1 | 71.13% / 262 | 66.78% / 110 | 66.84% / 402 | 61.70% / 459 | 73.24% / 159 |
| 2 | 71.41% / 226 | 67.15% / 89.26 | 67.22% / 336 | 64.04% / 250 | 73.39% / 145 |
| 3 | 71.59% / 185 | 67.37% / 72.48 | 67.56% / 261 | 64.41% / 223 | 73.50% / 123 |
| 4 | 71.72% / 149 | 67.51% / 59.66 | 67.81% / 193 | 64.63% / 197 | 73.61% / 94.5 |
| 5 | 71.79% / 126 | 67.51% / 59.87 | 67.92% / 152 | 64.76% / 170 | 73.67% / 78.15 |
| 6 | 72.35% / 28.78 | 67.51% / 59.94 | 67.99% / 101 | 64.83% / 150 | 74.11% / 17.86 |
| 7 | 72.89% / 20.28 | 67.51% / 59.98 | 68.65% / 19.38 | 64.89% / 111 | 74.22% / 15.42 |
| 8 | 73.22% / 13.21 | 68.22% / 14.01 | 68.85% / 17.17 | 64.94% / 61.24 | 74.39% / 10.24 |
| 9 | 73.56% / 8.982 | 68.59% / 9.97 | 69.00% / 13.09 | 65.05% / 33.22 | 74.44% / 7.842 |
| 10 | 73.69% / 6.741 | 68.71% / 7.59 | 69.19% / 7.255 | 65.07% / 28.27 | 74.45% / 7.172 |
| 11 | 73.75% / 3.745 | n/a | 69.26% / 4.666 | n/a | n/a |
| 12 | n/a | n/a | 69.29% / 2.75 | n/a | n/a |
<!-- /TABLE:results:all -->

Decompression, MB/s. Measured using the corpus compressed at crush-lz level 0. 

<!-- TABLE:decode:all -->
| decoder | LZFSE | LZVN | LZBITMAP | LZ4 | LZMESH |
|---|---|---|---|---|---|
| crush-lz | 2835 | 2212 | 7717 | 6016 | 2456 |
| *Apple* | *2457* | *2197* | *6086* | *7134* | *3106* |
<!-- /TABLE:decode:all -->

[Measurements](docs/bench-run.txt) · [Reproduction instructions](CONTRIBUTING.md#regenerating-the-readme-tables)

LZMESH and LZRAVEN are written in safe Rust and are not decmpfs algorithms. LZRAVEN is a whole-stream format rather than 64 KiB blocks, so its results are in the [lzraven README](crates/lzraven/README.md).

## CLI

```bash
cargo install crushlz
crushlz encode input.bin output.lzfse --algo lzfse --level 9
crushlz decode output.lzfse recovered.bin
```

LZFSE and LZVN encoding accepts up to 64 KiB per call or input file.
LZBITMAP and LZ4 encode larger inputs as independent chunks; LZMESH takes
inputs of any size, and LZRAVEN up to 4 GiB.
Output uses the codec's stream format without an additional container.
Decoding detects LZFSE, LZBITMAP, LZ4 and LZRAVEN automatically; raw LZVN and LZMESH
require `--algo lzvn` or `--algo lzmesh`.

| command | purpose |
|---|---|
| `crushlz encode` (`c`) | Compress with `--level`, `--algo`, `--verify`, `--threads` |
| `crushlz decode` (`d`) | Decompress |
| `crushlz test` (`t`) | Decode and discard; report format and size |
| `crushlz info` | Identify the format without decoding |
| `crushlz limits` | List algorithms and level ranges |

See the [CLI and Rust API guide](crates/crushlz/README.md) for options and examples.

## Using the Rust bindings

`crushlz` covers every format behind one function pair:

```toml
[dependencies]
crushlz = "0.1"
```

```rust
use crushlz::{Algo, decode, decode_as, encode};

let input = b"example input";

// LZFSE, LZBITMAP, LZ4 and LZRAVEN streams carry a magic, so `decode` finds the format.
let packed = encode(Algo::Lzbitmap, input, 0)?;
assert_eq!(decode(&packed)?, input);

// Raw LZVN and LZMESH have none; name the format to decode them.
let packed = encode(Algo::Lzmesh, input, 6)?;
assert_eq!(decode_as(Algo::Lzmesh, &packed)?, input);
```

Each codec is also its own crate, with per-codec settings, scratch reuse and
encoding into caller buffers:

```rust
let packed = lzbitmap::compress(input, lzbitmap::Level(7))?;
assert_eq!(lzbitmap::decompress(&packed)?, input);
```

See the READMEs of [crushlzfse](crates/crushlzfse), [lzbitmap](crates/lzbitmap),
[crushlz4](crates/crushlz4), [lzmesh](crates/lzmesh) and [lzraven](crates/lzraven).

## Using the C libraries

```bash
cmake -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build
cmake --install build --prefix /usr/local
```

This installs `libcrushlzfse`, `liblzbitmap`, `libcrushlz4`, their headers and
`pkg-config` files. LZMESH and LZRAVEN are available from Rust and the CLI only. For
example, an LZBITMAP round trip:

```c
#include <crushlzbitmap.h>
#include <stdlib.h>
#include <string.h>

int main(void) {
    const char input[] = "example input";
    const size_t input_size = sizeof(input) - 1;
    const size_t capacity = crushlzbitmap_encode_bound(input_size);
    void *packed = malloc(capacity);
    if (packed == NULL) return 1;

    size_t packed_size = crushlzbitmap_encode_buffer(
        packed, capacity, input, input_size,
        NULL, 0, CRUSHLZBITMAP_LEVEL_DEFAULT);
    if (packed_size == 0) {
        free(packed);
        return 1;
    }

    char restored[sizeof(input) - 1];
    size_t restored_size = 0;
    int status = crushlzbitmap_decode_buffer(
        restored, sizeof(restored), packed, packed_size, &restored_size);
    free(packed);
    return status != 0 || restored_size != input_size ||
           memcmp(restored, input, input_size) != 0;
}
```

```bash
cc -o mytool mytool.c $(pkg-config --cflags --libs lzbitmap)
```

API declarations and parameter constraints:

- [LZFSE](crates/crushlzfse/csrc/crushlzfse.h) and [LZVN](crates/crushlzfse/csrc/crushlzvn.h)
- [LZBITMAP](crates/lzbitmap/csrc/crushlzbitmap.h)
- [LZ4](crates/crushlz4/csrc/crushlz4.h)

See [memory requirements](docs/memory.md) for scratch sizing and reuse.

## Benchmarking

```bash
make -C harness
harness/build/bench --list
harness/build/bench manifest.txt --sequential --engines crushlzfse:8,apple-lzfse,zstd:19
```

The [harness guide](harness/README.md) describes benchmark options, output,
conformance tests and fuzzing. Apple's codecs require macOS; `zstd` and
`zopfli` are optional benchmark baselines.

## Reproducing the corpus

```bash
cargo run -p xtask -- corpus fetch
cargo run -p xtask -- corpus build
cargo run -p xtask -- corpus manifest > manifest.txt
```

Source hashes are pinned in `corpus/oss.lock.toml`; sampling uses a fixed seed.

## Testing

```bash
cargo test
make -C harness check
make -C harness sanitize
```

See [CONTRIBUTING.md](CONTRIBUTING.md) for fuzzing and release checks.

## License

Project code is licensed under MPL-2.0. Apple-derived code also carries
BSD-3-Clause terms, Corellium-derived code MIT terms, and vendored LZ4 code
BSD-2-Clause terms. See [THIRD-PARTY.md](THIRD-PARTY.md) for scope and notices.

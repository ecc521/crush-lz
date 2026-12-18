# Proof-integration benchmark (2026-12-17)

A/B of the interim release (`origin/main`, 34373f4) against the proof
branch's C sources (rounds 1 and 2: the `run_dp_range` split, the LZVN
optimal-parse validation and `lzvn_pareto_backtrack`, the
`write_uncompressed_block` NULL-source guard; see `CSRC_CHANGES.md`).
Same machine, `--sequential --jobs 1 --block 65536`, the full 500-file
`manifest.txt` (8000 blocks), every LZFSE and LZVN level. Each run was wrapped
in benchmark-guard (all 32 runs 100% on fast cores at 4.27 to 4.31 GHz).
Two passes, the second in reverse order; the table shows the best of the two
for each build.

Every level's `saved%` is identical between the two builds in every run, with
no refused or failed blocks, so encoder output is unchanged. Encode speed is
within 1% at every level, inside the pass-to-pass spread of a single binary
(LZFSE 7: base 20.33 and 20.62 MB/s across the two passes). LZBITMAP's
shipping source compiles to identical assembly on both trees and was not
re-measured; LZ4, LZMESH and LZRAVEN did not change.

| engine | saved% | main enc MB/s | proofs enc MB/s | ratio | main dec MB/s | proofs dec MB/s |
|---|---|---|---|---|---|---|
| crushlzfse:-5 | 65.48% | 1050.00 | 1053.00 | 1.003 | 2861 | 2862 |
| crushlzfse:-4 | 67.28% | 945.10 | 943.10 | 0.998 | 2884 | 2882 |
| crushlzfse:-3 | 68.55% | 844.50 | 844.20 | 1.000 | 2857 | 2857 |
| crushlzfse:-2 | 69.43% | 700.30 | 699.90 | 0.999 | 2974 | 2976 |
| crushlzfse:-1 | 70.21% | 498.60 | 498.20 | 0.999 | 2897 | 2896 |
| crushlzfse:0 | 70.54% | 330.00 | 329.80 | 0.999 | 2835 | 2835 |
| crushlzfse:1 | 71.13% | 261.80 | 261.70 | 1.000 | 2951 | 2953 |
| crushlzfse:2 | 71.41% | 225.40 | 224.90 | 0.998 | 3014 | 3015 |
| crushlzfse:3 | 71.59% | 184.10 | 183.90 | 0.999 | 3062 | 3060 |
| crushlzfse:4 | 71.72% | 149.10 | 149.20 | 1.001 | 3093 | 3094 |
| crushlzfse:5 | 71.79% | 125.80 | 125.90 | 1.001 | 3123 | 3121 |
| crushlzfse:6 | 72.35% | 28.55 | 28.54 | 1.000 | 2685 | 2683 |
| crushlzfse:7 | 72.89% | 20.62 | 20.45 | 0.992 | 2823 | 2820 |
| crushlzfse:8 | 73.22% | 13.33 | 13.28 | 0.996 | 2781 | 2782 |
| crushlzfse:9 | 73.56% | 9.00 | 8.95 | 0.995 | 2760 | 2761 |
| crushlzfse:10 | 73.69% | 6.65 | 6.64 | 0.999 | 2716 | 2717 |
| crushlzfse:11 | 73.75% | 3.69 | 3.68 | 0.999 | 2713 | 2711 |
| crushlzvn:-5 | 58.66% | 1310.00 | 1326.00 | 1.012 | 3362 | 3424 |
| crushlzvn:-4 | 62.14% | 961.50 | 967.70 | 1.006 | 2305 | 2342 |
| crushlzvn:-3 | 63.12% | 730.80 | 729.50 | 0.998 | 2377 | 2428 |
| crushlzvn:-2 | 64.23% | 228.30 | 227.70 | 0.997 | 2093 | 2123 |
| crushlzvn:-1 | 65.50% | 180.00 | 179.40 | 0.997 | 2140 | 2162 |
| crushlzvn:0 | 66.31% | 143.20 | 142.90 | 0.998 | 2179 | 2193 |
| crushlzvn:1 | 66.78% | 108.20 | 108.20 | 1.000 | 2193 | 2216 |
| crushlzvn:2 | 67.15% | 87.15 | 86.99 | 0.998 | 2208 | 2231 |
| crushlzvn:3 | 67.37% | 70.65 | 70.53 | 0.998 | 2227 | 2249 |
| crushlzvn:4 | 67.51% | 57.76 | 58.15 | 1.007 | 2248 | 2268 |
| crushlzvn:5 | 67.51% | 58.25 | 58.17 | 0.999 | 2237 | 2263 |
| crushlzvn:6 | 67.51% | 58.28 | 58.13 | 0.997 | 2248 | 2268 |
| crushlzvn:7 | 67.51% | 58.28 | 58.16 | 0.998 | 2249 | 2272 |
| crushlzvn:8 | 68.22% | 13.61 | 13.69 | 1.006 | 2352 | 2360 |
| crushlzvn:9 | 68.59% | 9.50 | 9.58 | 1.008 | 2341 | 2350 |
| crushlzvn:10 | 68.71% | 7.17 | 7.12 | 0.993 | 2351 | 2370 |

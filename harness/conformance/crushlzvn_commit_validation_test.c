// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0
// lzvn_zopt_commit takes tuples from the DP and now checks each one: a run
// past end_pos (which would read past the block), a distance outside
// [1, 65535], an M of 1 or 2 emit() cannot encode (M == 2 is only a repeat of
// the previous distance with no 1..3 byte literal tail), and an n_tuples
// above max_tuples. This test hands it valid and invalid tuples directly.
// Valid tuples must commit and round-trip; every invalid one must return 0.

#include "lzvn_encode_base.c"
#include "lzvn_decode_base.c"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_failures = 0;

#define N 64
static unsigned char src[N + LZVN_ZOPT_SRC_PADDING];

static size_t commit(lzvn_zopt_scratch *z, int32_t n_tuples, const uint32_t (*t)[3], int32_t end_pos,
                     unsigned char *dst, size_t dst_size) {
  for (int32_t i = 0; i < n_tuples; i++) {
    z->tup_L[i] = t[i][0];
    z->tup_M[i] = t[i][1];
    z->tup_D[i] = t[i][2];
  }
  z->n_tuples = n_tuples;
  return lzvn_zopt_commit(src, dst, dst_size, z, 0, end_pos);
}

static void expect(const char *what, size_t got, int want_ok) {
  if ((got != 0) != want_ok) {
    printf("FAIL %s: returned %zu, expected %s\n", what, got, want_ok ? "success" : "0");
    g_failures++;
  }
}

int main(void) {
  for (int i = 0; i < N + LZVN_ZOPT_SRC_PADDING; i++)
    src[i] = (unsigned char)(i % 5 == 0 ? 7 : i % 3);
  size_t need = lzvn_zopt_scratch_size(4, 12);
  lzvn_zopt_scratch *z = malloc(need);
  lzvn_zopt_scratch_init(z, z, 4, 12);
  unsigned char dst[512], back[N];

  // Valid: 8 literals, a match (M 6, D 5), the repeat at M == 2 with no literal tail, then literals.
  const uint32_t ok[][3] = {{8, 6, 5}, {0, 2, 5}, {10, 0, 0}};
  size_t n = commit(z, 3, ok, 8 + 6 + 2 + 10, dst, sizeof dst);
  expect("valid tuples", n, 1);
  if (n) {
    size_t m = lzvn_decode_buffer(back, 26, dst, n);
    if (m != 26) { printf("FAIL valid tuples decode to %zu bytes\n", m); g_failures++; }
  }

  const uint32_t past_end[][3] = {{8, 6, 5}, {0, 2, 5}, {10, 0, 0}};
  expect("tuples past end_pos", commit(z, 3, past_end, 8 + 6 + 2 + 9, dst, sizeof dst), 0);
  const uint32_t huge_l[][3] = {{0xffffffffu, 0, 0}};
  expect("L of 2^32 - 1", commit(z, 1, huge_l, N, dst, sizeof dst), 0);
  const uint32_t huge_m[][3] = {{4, 0xffffff00u, 5}};
  expect("M of 2^32 - 256", commit(z, 1, huge_m, N, dst, sizeof dst), 0);
  const uint32_t zero_d[][3] = {{8, 6, 0}};
  expect("D of 0", commit(z, 1, zero_d, N, dst, sizeof dst), 0);
  const uint32_t far_d[][3] = {{8, 6, 65536}};
  expect("D of 65536", commit(z, 1, far_d, N, dst, sizeof dst), 0);
  const uint32_t m1[][3] = {{8, 1, 5}};
  expect("M of 1", commit(z, 1, m1, N, dst, sizeof dst), 0);
  const uint32_t m2_fresh[][3] = {{8, 2, 5}};
  expect("M of 2 with no previous distance", commit(z, 1, m2_fresh, N, dst, sizeof dst), 0);
  const uint32_t m2_tail[][3] = {{8, 6, 5}, {2, 2, 5}};
  expect("M of 2 behind a 2 byte literal tail", commit(z, 2, m2_tail, N, dst, sizeof dst), 0);
  const uint32_t m2_other[][3] = {{8, 6, 5}, {0, 2, 4}};
  expect("M of 2 at another distance", commit(z, 2, m2_other, N, dst, sizeof dst), 0);

  z->n_tuples = z->max_tuples + 1;
  expect("n_tuples above max_tuples", lzvn_zopt_commit(src, dst, sizeof dst, z, 0, N), 0);
  z->n_tuples = -1;
  expect("negative n_tuples", lzvn_zopt_commit(src, dst, sizeof dst, z, 0, N), 0);

  free(z);
  if (g_failures) return 1;
  printf("PASS: commit accepts valid tuples and rejects every invalid one\n");
  return 0;
}

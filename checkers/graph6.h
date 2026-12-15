#ifndef MATHSPARK_GRAPH6_H
#define MATHSPARK_GRAPH6_H

#include <stdint.h>
#include <string.h>

/* Decode a single graph6 line into 64-bit adjacency rows. Return 0 on error. */
static int read_graph6(const char *line, uint64_t rows[64]) {
  const unsigned char *p = (const unsigned char *)line;
  if (strncmp(line, ">>graph6<<", 10) == 0) p += 10;
  if (*p < 64 || *p > 126) return 0;
  int n = *p++ - 63;
  if (n == 63) {
    n = 0;
    for (int i = 0; i < 3; i++) {
      if (*p < 63 || *p > 126) return 0;
      n = (n << 6) | (*p++ - 63);
    }
    if (n < 63 || n > 64) return 0;
  }

  memset(rows, 0, 64 * sizeof *rows);
  int bits = 0, value = 0;
  for (int j = 1; j < n; j++) {
    for (int i = 0; i < j; i++) {
      if (!bits) {
        if (*p < 63 || *p > 126) return 0;
        value = *p++ - 63;
        bits = 6;
      }
      if ((value >> --bits) & 1) {
        rows[i] |= UINT64_C(1) << j;
        rows[j] |= UINT64_C(1) << i;
      }
    }
  }
  if (*p || (value & ((1 << bits) - 1))) return 0;
  return n;
}

#endif

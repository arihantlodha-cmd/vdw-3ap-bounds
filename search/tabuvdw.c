// Tabucol for r-colourings of [N] with no monochromatic 3-AP, grown one point at a time.
// usage: tabuvdw infile r target seconds_per_point seed outfile [both]
// both=1: alternate appending at the end and prepending at the start.
// infile: colours (one per line) of points 1..N0 (need not be valid). Appends points with the
// colour of least conflict, repairs to 0 conflicts, saves each new valid N to outfile, continues
// to target. Gain table G[t][k] = #APs through t whose other two points both have colour k.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>
#define MAXN 12000
static int N, R, col[MAXN + 2];
static int *G;               // G[t*R+k], t in 1..N
#define GG(t,k) G[(size_t)(t)*R+(k)]
static uint64_t rs;
static inline uint64_t rnd(void){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

// apply f to the two "other" points of every AP through t within [1,N]
static void add_point_gains(int t, int sign) {
  // t participates: as first (t,t+d,t+2d), middle (t-d,t,t+d), last (t-2d,t-d,t)
  int c = col[t];
  for (int d = 1; t + 2 * d <= N; d++) { int a = t + d, b = t + 2 * d;
    if (col[b] == c) GG(a, c) += sign; if (col[a] == c) GG(b, c) += sign; }
  for (int d = 1; t - d >= 1 && t + d <= N; d++) { int a = t - d, b = t + d;
    if (col[b] == c) GG(a, c) += sign; if (col[a] == c) GG(b, c) += sign; }
  for (int d = 1; t - 2 * d >= 1; d++) { int a = t - 2 * d, b = t - d;
    if (col[b] == c) GG(a, c) += sign; if (col[a] == c) GG(b, c) += sign; }
}
static void build(void) {
  memset(G, 0, sizeof(int) * (size_t)(N + 2) * R);
  for (int t = 1; t <= N; t++) {
    for (int d = 1; t + 2 * d <= N; d++) if (col[t + d] == col[t + 2 * d]) GG(t, col[t + d])++;
    for (int d = 1; t - d >= 1 && t + d <= N; d++) if (col[t - d] == col[t + d]) GG(t, col[t - d])++;
    for (int d = 1; t - 2 * d >= 1; d++) if (col[t - 2 * d] == col[t - d]) GG(t, col[t - d])++;
  }
}
static long conflicts(void) { long s = 0; for (int t = 1; t <= N; t++) s += GG(t, col[t]); return s / 3; }

static int repair(double secs, long *tabu) {
  clock_t t0 = clock(); long step = 0; long f = conflicts(), best = f;
  int *cand = malloc(sizeof(int) * (N + 1));
  while (f > 0) {
    step++;
    if ((step & 127) == 0 && (double)(clock() - t0) / CLOCKS_PER_SEC > secs) { free(cand); return 0; }
    int nc = 0; for (int t = 1; t <= N; t++) if (GG(t, col[t]) > 0) cand[nc++] = t;
    int bt = -1, bk = -1, bd = 1 << 30, ties = 0;
    for (int q = 0; q < nc; q++) { int t = cand[q]; int g0 = GG(t, col[t]);
      for (int k = 0; k < R; k++) if (k != col[t]) { int d = GG(t, k) - g0;
        if (tabu[(size_t)t * R + k] > step && !(f + d < best)) continue;
        if (d < bd) { bd = d; bt = t; bk = k; ties = 1; } else if (d == bd && rnd() % ++ties == 0) { bt = t; bk = k; } } }
    if (bt < 0) { bt = cand[rnd() % nc]; bk = rnd() % R; if (bk == col[bt]) bk = (bk + 1) % R; bd = GG(bt, bk) - GG(bt, col[bt]); }
    int old = col[bt];
    add_point_gains(bt, -1); col[bt] = bk; add_point_gains(bt, +1);
    f += bd; tabu[(size_t)bt * R + old] = step + (long)(0.6 * nc) + rnd() % 10;
    if (f < best) best = f;
  }
  free(cand); return 1;
}

int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "usage: tabuvdw infile r target secs_per_point seed outfile\n"); return 1; }
  FILE *f = fopen(argv[1], "r"); R = atoi(argv[2]); int target = atoi(argv[3]); double secs = atof(argv[4]);
  rs = strtoull(argv[5], 0, 10) * 2654435761ULL + 88172645463325252ULL; const char *outf = argv[6];
  N = 0; int c; while (fscanf(f, "%d", &c) == 1 && N < MAXN) col[++N] = c % R; fclose(f);
  G = malloc(sizeof(int) * (size_t)(MAXN + 2) * R);
  long *tabu = calloc((size_t)(MAXN + 2) * R, sizeof(long));
  build();
  if (conflicts() > 0 && !repair(secs * 10, tabu)) { printf("INPUT_NOT_REPAIRED conflicts=%ld\n", conflicts()); return 0; }
  printf("start N=%d valid\n", N); fflush(stdout);
  int fails = 0; int both = argc > 7 ? atoi(argv[7]) : 0; int front = 0;
  while (N < target) {
    front = both ? !front : 0;
    int pos;
    if (front) { memmove(&col[2], &col[1], sizeof(int) * N); N++; pos = 1; }
    else { N++; pos = N; }
    col[pos] = 0; build();
    int bk = 0; for (int k = 1; k < R; k++) if (GG(pos, k) < GG(pos, bk)) bk = k;
    col[pos] = bk; build();
    memset(tabu, 0, sizeof(long) * (size_t)(N + 2) * R);
    if (repair(secs, tabu)) {
      FILE *o = fopen(outf, "w"); for (int t = 1; t <= N; t++) fprintf(o, "%d\n", col[t]); fclose(o);
      printf("N=%d valid\n", N); fflush(stdout); fails = 0;
    } else { printf("stuck at N=%d conflicts=%ld (%s)\n", N, conflicts(), front ? "front" : "end"); fflush(stdout);
      // restore last valid colouring from outfile
      FILE *r2 = fopen(outf, "r"); if (r2) { int M = 0, cc; while (fscanf(r2, "%d", &cc) == 1) col[++M] = cc; fclose(r2); N = M; } else N--;
      build(); if (++fails >= 6) break; }
  }
  printf("BEST N=%d\n", N);
  return 0;
}

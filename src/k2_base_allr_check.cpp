// Checks the all-R K=2, C'=2 base-case arithmetic: for R<=N and all P<=b with
// Pb>=R, R<=P*b, s=sigma_2(R)=min{x+y: xy>=R}: 6R>=s^2 and
// 2(Pb-R) <= 2R + 2D^2 where D=P+b-s, assuming every slice <= 2^(d-1).
#include <algorithm>
#include <cstdio>
#include <cstdlib>
int main(int argc, char **argv) {
  const int N = argc > 1 ? atoi(argv[1]) : 400;
  long bad = 0;
  for (int R = 1; R <= N; ++R) {
    int s = 1 << 30;
    for (int x = 1; x <= R; ++x)
      s = std::min(s, x + (R + x - 1) / x);
    if (s * s > 6 * R) { ++bad; printf("s^2>6R at %d\n", R); }
    int d = 0;
    while ((1 << d) < R) ++d;
    for (int P = 1; P <= R; ++P)
      for (int b = P; b <= R && (long)P * b <= 4L * R * R; ++b) {
        if ((long)P * b < R) continue;
        // slices all <= 2^(d-1) feasible only if P<=2^(d-1) or b>=2^(d-1)+1
        int D = P + b - s;
        if (b >= 2 && 2L * (P * b - R) > 2L * R + 2L * D * D) {
          ++bad;
          printf("fail R=%d P=%d b=%d\n", R, P, b);
        }
      }
  }
  printf("violations: %ld\n", bad);
  return bad != 0;
}

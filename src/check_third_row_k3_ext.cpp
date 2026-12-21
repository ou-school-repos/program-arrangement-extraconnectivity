// Case table of the third-row step at s in {m-2, m-1}
// (docs/2026-12-20-third-row.md, Q2(a)). Part A: arithmetic lemmas ar1..ar8 of
// ThirdRowStep for k' = j+2 >= 3 (j >= 1) and the k'=2 -> 3 step
//         with the size-aware middle-slice bound B(q) (M0 + 2 up to 3m+2 words,
//         M0 beyond).
// Part B: exact minimum over the middle sizes of the M/H/L cases at k = 3.
// Usage: check_third_row_k3_ext [mmax]
#include <algorithm>
#include <cstdio>
#include <cstdlib>
typedef long long ll;
static ll GZ(ll m, ll x) {
    if (x <= m + 1)
        return x * (x - 1);
    if (x <= 2 * m + 1)
        return (m + 1) * m + (x - m) * (x - m - 1);
    ll t = x - 2 * m - 2;
    return 2 * m * m + 4 * m + t * t + 3 * t;
}
static ll Wk(ll m, ll s, ll k) {
    ll D = 2 * m + 2 + s, T0 = 2 * m * m + 4 * m + s * s + 3 * s;
    return D * k * m - T0;
}
int main(int argc, char **argv) {
    int mmax = argc > 1 ? atoi(argv[1]) : 120;
    long fails = 0;
    auto fail = [&](const char *what, ll m, ll s, ll j, ll extra) {
        if (fails < 60)
            printf("FAIL %s m=%lld s=%lld j=%lld extra=%lld\n", what, m, s, j,
                   extra);
        fails++;
    };
    for (ll m = 4; m <= mmax; m++)
        for (int d = 1; d <= 2; d++) {
            ll s = m - d, D = 2 * m + 2 + s;
            if (s < 1)
                continue;
            // Part A: ar lemmas for j >= 1 (k' >= 3)
            for (ll j = 1; j <= 80; j++) {
                ll W = Wk(m, s, j + 2);
                if (m * D > 2 * W)
                    fail("ar1", m, s, j, 0);
                if (m * D > W)
                    fail("ar2", m, s, j, 0);
                if (D > W)
                    fail("ar3", m, s, j, 0);
                if (m * D > W + m * (m + 1))
                    fail("ar4", m, s, j, 0);
                if (m * D > 3 * ((m + 1) * m))
                    fail("ar5", m, s, j, 0);
                ll Nmin = (m + j + 2) * ((m + 1) * (j + 1));
                if (W + m * D + (m - 3) * (2 * m + 1 + s) > m * Nmin)
                    fail("ar6", m, s, j, 0);
                ll F = (m + 1) * m * (j + 1);
                if (W + m * D > 6 * F)
                    fail("ar7", m, s, j, 0);
            }
            // slice loss up to 3m+1 and the all-small arithmetic (k >= 3, R >=
            // 6m)
            // slice bound ((k'-1)m-1) q <= bdry for q <= 3m needs GZ(q) <=
            // (m+1) q (k' = 2); slice_bdry_three needs GZ(q) <= (2m-3) q
            for (ll q = 0; q <= 3 * m; q++) {
                if (GZ(m, q) > (m + 1) * q)
                    fail("slice(m+1)", m, s, q, 0);
                if (GZ(m, q) > (2 * m - 3) * q)
                    fail("slice3", m, s, q, 0);
            }
            for (ll k = 3; k <= 40; k++)
                for (ll R = 6 * m; R <= 6 * m + 60; R++) {
                    ll lhs = (k - 1) * Wk(m, s, k),
                       rhs = k * ((k - 2) * m * R - R);
                    if (lhs > rhs)
                        fail("allsmall", m, s, k, R);
                }
            // ar8 at j = 0 shape: N = (m+2)(m+1)
            {
                ll N = (m + 2) * (m + 1);
                // exists X with (m+1)(N-(2m+1+s)) + 2D <= X and 2X <= (m+3)N ?
                // must be impossible
                ll X = (m + 1) * (N - (2 * m + 1 + s)) + 2 * D;
                if (2 * X <= (m + 3) * N)
                    fail("ar8", m, s, 0, X);
            }
            // Part B: k = 3 step.  N = (m+2)(m+1), n' = m+3 slices, W3 =
            // W_s(3), M0 = 3m^2-3m.
            ll N = (m + 2) * (m + 1), M0 = 3 * m * m - 3 * m, W3 = Wk(m, s, 3);
            auto B = [&](ll q) {
                ll c = std::min(q, N - q);
                return c <= 3 * m + 2 ? M0 + 2 : M0;
            };
            // M >= 3
            if (3 * M0 < W3)
                fail("M>=3", m, s, 0, 0);
            // M = 2, H = 0: B(qa)+B(qb)+ m qa - qb  (Sigma = 0) over D <= qb <=
            // qa <= N-D
            for (ll qa = D; qa <= N - D; qa++)
                for (ll qb = D; qb <= qa; qb++)
                    if (B(qa) + B(qb) + m * qa - qb < W3)
                        fail("M2H0", m, s, qa, qb);
            // M = 2, H >= 1: B+B+m(m+1)
            if (2 * M0 + m * (m + 1) < W3)
                fail("M2H1", m, s, 0, 0);
            // M = 1, H = 0: B(q0) + m q0
            for (ll q0 = D; q0 <= N - D; q0++)
                if (B(q0) + m * q0 < W3)
                    fail("M1H0", m, s, q0, 0);
            // M = 1, H >= 1: B + 3 m (m+1)
            if (M0 + 3 * m * (m + 1) < W3)
                fail("M1H1", m, s, 0, 0);
            // M = 0, H = 1: m N - (m-3)(2m+1+s) >= W3 (ar6 at j = 0 reads
            // W(2)+mD = W3)
            if (m * N - (m - 3) * (2 * m + 1 + s) < W3)
                fail("M0H1", m, s, 0, 0);
            // M = 0, H >= 2: 6 pairs of m(m+1)
            if (6 * m * (m + 1) < W3)
                fail("M0H2", m, s, 0, 0);
        }
    printf("failures %ld\n", fails);
    return 0;
}

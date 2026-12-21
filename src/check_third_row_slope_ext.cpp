// Checks the shifted-slope split inequality F_s(a)+F_s(R-a)+2(R-a) <= F_s(R)
// for s in {m-2, m-1}, R_s < R <= 6m, 4a >= 3m+5, a < R
// (docs/2026-12-20-third-row.md, Q2(a)). Reports failures grouped by m.  Usage:
// check_third_row_slope_ext [mmax]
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
static ll FZ(ll m, ll s, ll x) {
    ll Rs = 2 * m + 2 + s;
    return x <= Rs ? GZ(m, x) : GZ(m, Rs) + 3 * m * (x - Rs);
}
int main(int argc, char **argv) {
    int mmax = argc > 1 ? atoi(argv[1]) : 200;
    long fails = 0, checked = 0;
    for (ll m = 4; m <= mmax; m++)
        for (int d = 1; d <= 2; d++) {
            ll s = m - d;
            ll Rs = 2 * m + 2 + s;
            for (ll R = Rs + 1; R <= 6 * m; R++)
                for (ll a = 1; a < R; a++) {
                    if (4 * a < 3 * m + 5)
                        continue;
                    checked++;
                    ll lhs = FZ(m, s, a) + FZ(m, s, R - a) + 2 * (R - a);
                    // Lemma Z with cap a: a(2e+2R) <= a^2 R + R^2, so 2e <=
                    // floor((a^2 R + R^2)/a) - 2R
                    ll zb = (a * a * R + R * R) / a - 2 * R;
                    bool zok = zb <= FZ(m, s, R);
                    if (lhs > FZ(m, s, R) && !zok) {
                        if (fails < 40)
                            printf("FAIL m=%lld s=%lld R=%lld a=%lld "
                                   "excess=%lld\n",
                                   m, s, R, a, lhs - FZ(m, s, R));
                        fails++;
                    }
                }
        }
    printf("checked %ld, failures %ld\n", checked, fails);
    return 0;
}

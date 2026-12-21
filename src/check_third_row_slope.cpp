// Shifted slope lemma anchored at the third-row profile
// (docs/2026-12-20-third-row.md).
//
// With s >= 1 the anchor is R_s = 2m+2+s, F_s(x) = G(x) for x <= R_s and
// F_s(x) = G(R_s) + 3m(x-R_s) beyond, where G is P below 2m+2 and
// 2m^2+4m+t^2+3t at 2m+2+t.  The step "delete a word of degree <= 3m/2 or split
// along a largest slice a with 4a >= 3m+5" needs
//   F_s(a) + F_s(b) + 2b <= F_s(R),  b = R - a,
// for all (3m+5)/4 <= a < R.  For each (m, s) print the largest R_max such that
// the inequality holds for every R_s < R <= R_max.
//
// usage: check_third_row_slope [mmax]
#include <algorithm>
#include <cstdio>
#include <cstdlib>

namespace {

using ll = long long;

ll g(ll m, ll x) {
    if (x <= m)
        return x * (x - 1);
    if (x <= 2 * m + 1)
        return (m + 1) * m + (x - m) * (x - m - 1);
    const ll t = x - 2 * m - 2;
    return 2 * m * m + 4 * m + t * t + 3 * t;
}

ll f(ll m, ll s, ll x) {
    const ll rs = 2 * m + 2 + s;
    if (x <= rs)
        return g(m, x);
    return g(m, rs) + 3 * m * (x - rs);
}

ll tau(ll m) {
    ll t = 0;
    while (2 * m * m - 4 * (t + 1) * m - (t + 1) * (t + 1) - 3 * (t + 1) - 4 >=
           0)
        ++t;
    return t;
}

} // namespace

int main(int argc, char **argv) {
    const ll mmax = argc > 1 ? std::atoll(argv[1]) : 40;
    int bad = 0;
    for (ll m = 4; m <= mmax; ++m) {
        for (ll s = 1; s <= tau(m); ++s) {
            const ll rs = 2 * m + 2 + s;
            ll rmax = rs;
            for (ll r = rs + 1; r <= 8 * m; ++r) {
                bool ok = f(m, s, r - 1) + 3 * m >= f(m, s, r);
                for (ll a = (3 * m + 5 + 3) / 4; ok && a < r; ++a)
                    ok =
                        f(m, s, a) + f(m, s, r - a) + 2 * (r - a) <= f(m, s, r);
                if (!ok)
                    break;
                rmax = r;
            }
            if (rmax < 3 * m) {
                std::printf("m=%lld s=%lld rmax=%lld < 3m\n", m, s, rmax);
                ++bad;
            }
            if (m % 10 == 4 && s == tau(m))
                std::printf("m=%lld s=%lld R_s=%lld rmax=%lld (3m=%lld)\n", m,
                            s, rs, rmax, 3 * m);
        }
    }
    std::printf("slope range shortfalls: %d\n", bad);
    return bad == 0 ? 0 : 1;
}

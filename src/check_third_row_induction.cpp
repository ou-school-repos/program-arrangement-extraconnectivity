// Exact-integer sweep of the k-induction for the third row (h = 2m+1+s):
//   W(k) = D k m - T0,  D = 2m+2+s,  T0 = 2m^2+4m+s^2+3s,  s <= min(tau(m),
//   m-3).
// Checks (all must print OK):
//   small   all slices <= h and R > R1: k((k-2)mR - eps*floor(R/(2m+1))) >=
//   (k-1)W(k),
//           eps = max slice loss over x <= h; reports the least R1 needed vs
//           8m.
//   hml     H/M/L step inequalities for k' = j+2 (see
//   docs/2026-12-20-third-row.md). base    k = 2: profile B(R) >= W(2) for R >=
//   2m+2+s.
//
// usage: check_third_row_induction [mmax] [kmax]
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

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

ll tau(ll m) {
    ll t = 0;
    while (2 * m * m - 4 * (t + 1) * m - (t + 1) * (t + 1) - 3 * (t + 1) - 4 >=
           0)
        ++t;
    return t;
}

ll fall(ll n, ll k) {
    ll r = 1;
    for (ll i = 0; i < k; ++i)
        r *= (n - i);
    return r;
}

struct Fail {
    std::string name;
    ll m = 0, s = 0, k = 0;
};

} // namespace

int main(int argc, char **argv) {
    const ll mmax = argc > 1 ? std::atoll(argv[1]) : 40;
    const ll kmax = argc > 2 ? std::atoll(argv[2]) : 8;
    std::vector<Fail> bad;
    double worst_r1 = 0;
    auto add = [&](bool ok, const char *name, ll m, ll s, ll k) {
        if (!ok)
            bad.push_back({name, m, s, k});
    };
    for (ll m = 4; m <= mmax; ++m) {
        for (ll s = 1; s <= std::min(tau(m), m - 3); ++s) {
            const ll d = 2 * m + 2 + s;
            const ll t0 = 2 * m * m + 4 * m + s * s + 3 * s;
            const ll h = 2 * m + 1 + s;
            auto w = [&](ll k) { return d * k * m - t0; };
            ll eps = 0;
            for (ll x = 1; x <= h; ++x)
                eps = std::max(eps, g(m, x) - m * x);
            // k = 2 base: row-filled profile, n = m+2, sizes R in [2m+2+s,
            // half]
            {
                const ll n = m + 2;
                const ll half = n * (n - 1) / 2;
                for (ll r = 2 * m + 2 + s; r <= half; ++r) {
                    const ll q = r / (n - 1), t = r % (n - 1);
                    const ll gq = q * ((n - 1) * (n - 1) + 1) +
                                  (n - 2) * q * q + t * t + (2 * q - 1) * t +
                                  2 * std::min(t, n - 1 - q);
                    add((2 * m + 2) * r - gq >= w(2), "base", m, s, 2);
                }
            }
            for (ll k = 3; k <= kmax; ++k) {
                // smallest R1 from which the all-small inequality holds for all
                // larger R
                ll r1 = 2 * m + 2 + s;
                for (ll r = 2 * m + 2 + s; r <= 40 * m; ++r)
                    if (k * ((k - 2) * m * r - eps * (r / (2 * m + 1))) <
                        (k - 1) * w(k))
                        r1 = r + 1;
                worst_r1 = std::max(worst_r1, static_cast<double>(r1) / m);
                add(r1 <= 8 * m, "small R1<=8m", m, s, k);
                // slope surplus is (k-3)m(R-R_s) >= 0: nothing to check.
                const ll j = k - 3; // k' = j+2, slice volume N, n' = m+j+2
                const ll np = m + j + 2;
                const ll nn = fall(np, j + 2);
                const ll delta = w(k) - w(k - 1);
                add(delta == m * d, "increment", m, s, k);
                // light slice of q words: (j+1) m q - loss >= c q with c = 3
                for (ll x = 1; x <= h; ++x) {
                    const ll loss = std::max<ll>(0, g(m, x) - m * x);
                    add((j + 1) * m * x - loss >= 3 * x, "light", m, s, k);
                }
                if (j >= 1) {
                    add(w(j + 2) >= delta, "b>=2 j>=1", m, s, k);
                    add(2 * w(j + 2) >= w(j + 3), "2W(k-1)>=W(k)", m, s, k);
                    // b = 0, a = 1: m N' - m >= W(k)
                    add(m * fall(m + j + 2, j + 2) - m >= w(k), "a=1", m, s, k);
                    // |H|<=n'-1: (n'-1)^2 > 2h
                    add((np - 1) * (np - 1) > 2 * h, "H<=n'-1", m, s, k);
                    // two disjoint pairs, each adds (n'-2)_{k'-?}: at least
                    // m(m+1)(m+2)
                    add(2 * fall(np - 1, j + 2) >= w(k), "b=0 two pairs", m, s,
                        k);
                    add(fall(np - 1, j + 2) >= delta, "b=1 one pair", m, s, k);
                } else {
                    // k = 3 (k' = 2, n' = m+2, N = (m+2)(m+1))
                    const ll sigma = w(3) - 2 * w(2);
                    add(3 * w(2) >= w(3), "b>=3", m, s, k);
                    add(2 * w(2) + (m - 1) * (h + 1) >= w(3), "b=2 H=0", m, s,
                        k);
                    add(2 * w(2) + (m + 1) * m >= w(3), "b=2 H>0 pair", m, s,
                        k);
                    // |H| >= m+1 impossible: (m+1)(N-h) + 2(h+1) > (m+3)N/2
                    add(2 * ((m + 1) * (nn - h) + 2 * (h + 1)) > (m + 3) * nn,
                        "|H|<=m", m, s, k);
                    // b = 1: three pairs (m+1)m each, each slice in <= 3 pairs
                    add(w(2) + 3 * (m + 1) * m >= w(3), "b=1 three pairs", m, s,
                        k);
                    add(m * (h + 1) >= delta, "b=1 H=0 cross", m, s, k);
                    // b = 0, a = 1 and |H|>=2,|L|>=2: six pairs (2x3 grid, c <=
                    // 3)
                    add(m * nn - m >= w(3), "a=1", m, s, k);
                    add(6 * (m + 1) * m >= w(3), "b=0 six pairs", m, s, k);
                    (void)sigma;
                }
            }
        }
    }
    std::printf("worst R1/m = %.3f\n", worst_r1);
    std::vector<std::string> names;
    for (const auto &f : bad)
        if (std::find(names.begin(), names.end(), f.name) == names.end())
            names.push_back(f.name);
    for (const auto &nm : names) {
        int cnt = 0;
        Fail first{};
        for (const auto &f : bad)
            if (f.name == nm) {
                if (cnt == 0)
                    first = f;
                ++cnt;
            }
        std::printf("FAIL %-18s x%d first m=%lld s=%lld k=%lld\n", nm.c_str(),
                    cnt, first.m, first.s, first.k);
    }
    std::printf("%s\n", bad.empty() ? "all OK" : "failures above");
    return bad.empty() ? 0 : 1;
}

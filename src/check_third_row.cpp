// Checks behind the third-row profile (docs/2026-12-20-third-row.md).
//
// G(R) = P(R) for R <= 2m+1 (P(x) = x(x-1) for x <= m, else
// m(m+1)+(x-m)(x-m-1)) and G(2m+2+t) = 2m^2+4m+t^2+3t for 0 <= t <= tau(m),
// tau(m) the largest t with 2m^2-4tm-t^2-3t-4 >= 0.
//
//   split   largest-slice split G(a)+G(b)+2b <= G(R), over a >= amin, where a
//           maximum degree >= ceil((G(R)+1)/R) forces 2a-2 >= degree.
//   capped  same split with b bounded by the capped recursion V(b, a), the
//   least
//           X such that every largest slice a' in [amin(X), min(s, R-1)] has
//           V(a',a') + V(R-a',a') + 2(R-a') <= X.
//   rookfine closed two-level form of the same bound (no recursion), m <= mmax.
//   rookdp  recursive line-count bound for the same grid, all m <= mmax.
//   rook    exhaustive: B inside the (m+1)x(m+1) grid minus its diagonal, with
//           b = m+1+t cells, has sum r(r-1) + sum c(c-1) <= P(b) - 2.
//
// usage: check_third_row split|capped|rook|rookdp|rookfine [mmax]
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <utility>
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

int tau(ll m) {
    int t = 0;
    while (2 * m * m - 4 * (t + 1) * m - (t + 1) * (t + 1) - 3 * (t + 1) - 4 >=
           0)
        ++t;
    return t;
}

ll amin_of(ll x, ll r) {
    const ll deg = (x + 1 + r - 1) / r;
    return std::max<ll>((deg + 3) / 2, 1);
}

struct Capped {
    ll m = 0;
    std::map<std::pair<ll, ll>, ll> memo;
    ll v(ll r, ll s) {
        const ll top = std::min(g(m, r), r * (r - 1));
        if (r <= s || r <= 1)
            return top;
        auto key = std::make_pair(r, s);
        auto it = memo.find(key);
        if (it != memo.end())
            return it->second;
        ll res = top;
        for (ll x = 0; x <= top; ++x) {
            bool ok = true;
            for (ll a = amin_of(x, r); a <= std::min(s, r - 1); ++a) {
                if (v(a, a) + v(r - a, a) + 2 * (r - a) > x) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                res = x;
                break;
            }
        }
        memo[key] = res;
        return res;
    }
};

int run_split(int mmax, bool capped) {
    int total = 0;
    for (int m = 4; m <= mmax; ++m) {
        Capped cap;
        cap.m = m;
        const int ta = tau(m);
        std::vector<std::pair<int, ll>> bad;
        for (int t = 1; t <= ta; ++t) {
            const ll r = 2 * m + 2 + t;
            const ll x = g(m, r);
            for (ll a = amin_of(x, r); a < r; ++a) {
                const ll b = r - a;
                const ll gb = capped ? cap.v(b, a) : g(m, b);
                const ll ga = capped ? cap.v(a, a) : g(m, a);
                const ll ex = ga + gb + 2 * b - x;
                if (ex > 0)
                    bad.emplace_back(static_cast<int>(a), ex);
            }
        }
        const int other = static_cast<int>(
            std::count_if(bad.begin(), bad.end(), [m](const auto &f) {
                return f.first != m + 1 || f.second != 2;
            }));
        std::printf("m=%d tau=%d failures=%zu other=%d", m, ta, bad.size(),
                    other);
        for (size_t i = 0; i < bad.size() && i < 6; ++i)
            std::printf(" (a=%d,+%lld)", bad[i].first, bad[i].second);
        std::printf("\n");
        total += other;
    }
    return total;
}

// Exhaustive choose of b cells; track row and column counts incrementally.
struct Rook {
    int m = 0;
    int b = 0;
    std::vector<std::pair<int, int>> cells;
    std::vector<int> rows, cols;
    ll best = 0;
    void rec(size_t from, int left, ll cur) {
        if (left == 0) {
            best = std::max(best, cur);
            return;
        }
        for (size_t i = from; i + left <= cells.size(); ++i) {
            const auto [r, c] = cells[i];
            const ll add = 2 * rows[r] + 2 * cols[c];
            ++rows[r];
            ++cols[c];
            rec(i + 1, left - 1, cur + add);
            --rows[r];
            --cols[c];
        }
    }
};

int run_rook() {
    int fails = 0;
    const std::vector<std::pair<int, std::vector<int>>> cases = {
        {4, {1, 2}}, {5, {1, 2}}, {6, {1, 2}}, {7, {1}}};
    for (const auto &[m, ts] : cases) {
        for (int t : ts) {
            Rook rk;
            rk.m = m;
            rk.b = m + 1 + t;
            for (int i = 0; i <= m; ++i)
                for (int j = 0; j <= m; ++j)
                    if (i != j)
                        rk.cells.emplace_back(i, j);
            rk.rows.assign(m + 1, 0);
            rk.cols.assign(m + 1, 0);
            rk.rec(0, rk.b, 0);
            const ll p =
                static_cast<ll>(m) * (m + 1) + static_cast<ll>(t + 1) * t;
            const bool ok = rk.best <= p - 2;
            std::printf("m=%d t=%d max=%lld P-2=%lld %s\n", m, t, rk.best,
                        p - 2, ok ? "OK" : "FAIL");
            fails += ok ? 0 : 1;
        }
    }
    return fails;
}

} // namespace

// Recursive rook bound H(b, q): 2e of b cells of a grid whose lines have at
// most q cells.  With q' the largest line, 2e <= q'(q'-1) + 2(b-q') + H(b-q',
// q'), and 2e <= 2(q'-1)b; take the best of the two.  Checks H(b, m) <= P(b) -
// 2 for b = m+1+t, 1 <= t <= tau(m).
int run_rookdp(int mmax) {
    int fails = 0;
    for (int m = 4; m <= mmax; ++m) {
        const int ta = tau(m);
        const int bmax = m + 1 + ta;
        std::vector<std::vector<ll>> h(bmax + 1, std::vector<ll>(m + 1, 0));
        for (int b = 0; b <= bmax; ++b) {
            for (int q = 1; q <= m; ++q) {
                ll best = 0;
                for (int qq = 1; qq <= q; ++qq) {
                    if (qq > b && b > 0)
                        break;
                    const ll deg = 2LL * (qq - 1) * b;
                    ll rec = deg;
                    if (b > 0 && qq <= b)
                        rec = std::min<ll>(
                            deg, static_cast<ll>(qq) * (qq - 1) +
                                     2LL * (b - qq) +
                                     (b - qq > 0 ? h[b - qq][qq] : 0));
                    best = std::max(best, rec);
                }
                h[b][q] = b == 0 ? 0 : best;
            }
        }
        int bad = 0;
        for (int t = 1; t <= ta; ++t) {
            const int b = m + 1 + t;
            const ll p =
                static_cast<ll>(m) * (m + 1) + static_cast<ll>(t + 1) * t;
            if (h[b][m] > p - 2)
                ++bad;
        }
        if (bad != 0)
            std::printf("m=%d: %d failing t\n", m, bad);
        fails += bad;
    }
    std::printf("rookdp failures: %d\n", fails);
    return fails;
}

// Closed two-level rook bound: for every largest line q <= m,
// min(2(q-1)b, q(q-1) + 2r + min(r(r-1), 2(q-1)r)) <= P(b) - 2 with r = b-q.
int run_rookfine(int mmax) {
    int fails = 0;
    for (ll m = 4; m <= mmax; ++m) {
        for (ll t = 1; t <= tau(m); ++t) {
            const ll b = m + 1 + t;
            const ll p = m * (m + 1) + (t + 1) * t;
            for (ll q = 1; q <= m; ++q) {
                const ll r = b - q;
                const ll d = 2 * (q - 1) * b;
                const ll rec = q * (q - 1) + 2 * r +
                               std::min(r * (r - 1), 2 * (q - 1) * r);
                if (std::min(d, rec) > p - 2)
                    ++fails;
            }
        }
    }
    std::printf("rookfine failures: %d\n", fails);
    return fails;
}

int main(int argc, char **argv) {
    if (argc < 2)
        return 2;
    const std::string mode = argv[1];
    const int mmax = argc > 2 ? std::atoi(argv[2]) : 30;
    if (mode == "split")
        return run_split(mmax, false) == 0 ? 0 : 1;
    if (mode == "capped")
        return run_split(mmax, true) == 0 ? 0 : 1;
    if (mode == "rookfine")
        return run_rookfine(mmax) == 0 ? 0 : 1;
    if (mode == "rookdp")
        return run_rookdp(mmax) == 0 ? 0 : 1;
    if (mode == "rook")
        return run_rook() == 0 ? 0 : 1;
    return 2;
}

// K=3 rook-form test including the slice overlap / delta term. For each set S
// and coordinate q: slices Q_s in P (rook graph), L_q = sum_s |dQ_s|,
// delta = Delta(S) - sum Delta(Q_s), overlap = R - |P|. Reports the smallest c
// such that  L_q <= drop + c (delta^2 + 2 delta sum Delta(Q_s))  at the best
// coordinate (a lower bound of the telescoping budget Delta^2-sum Delta^2), and
// the pool slack  b|P| - R - L_q.  Usage: lq_rook_delta_check [iters] [seed]
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <iterator>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using ll = long long;
using W = std::vector<int>;
static const ll CAP = 1LL << 40;
static ll mul(ll a, ll b) { return (a && b > CAP / a) ? CAP : a * b; }
static ll ipw(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r = mul(r, b);
    return r;
}
static ll chain(int n, ll t) {
    const int i = static_cast<int>(t % n);
    return mul(ipw(t / n + 1, i), ipw(t / n, n - i));
}
static ll sigma(int n, ll m) {
    if (m == 0)
        return 0;
    if (n == 1)
        return 1;
    ll lo = 0, hi = n * (m + 1);
    while (lo < hi) {
        ll mid = (lo + hi + 1) / 2;
        if (chain(n, mid) <= m)
            lo = mid;
        else
            hi = mid - 1;
    }
    ll s = lo / n, r = 0;
    int i = static_cast<int>(lo % n);
    if (i > 0)
        r += i * ipw(s + 1, i - 1) * ipw(s, n - i);
    r += (n - i) * ipw(s + 1, i) * ipw(s, n - i - 1);
    return r + sigma(n - 1, m - chain(n, lo));
}
static ll CL(ll a) {
    ll l = 0;
    while ((1LL << l) < a)
        ++l;
    return a * l;
}
static ll rootsum(const std::set<W> &S, int K) {
    ll U = 0;
    for (int p = 0; p < K; ++p) {
        std::set<W> r;
        for (W w : S) {
            w[p] = -1;
            r.insert(w);
        }
        U += static_cast<ll>(r.size());
    }
    return U;
}
#include <array>
#include <random>
#include <string>
static ll bdIn(const std::set<std::pair<int, int>> &P,
               const std::set<std::pair<int, int>> &Q) {
    std::set<int> rows, cols;
    for (const auto &y : Q) {
        rows.insert(y.first);
        cols.insert(y.second);
    }
    return static_cast<ll>(
        std::count_if(P.begin(), P.end(), [&Q, &rows, &cols](const auto &y) {
            return !Q.count(y) && (rows.count(y.first) || cols.count(y.second));
        }));
}
static ll sig2(ll m) { return sigma(2, m); }
static ll rs2(const std::set<std::pair<int, int>> &Q) {
    std::set<int> a, b;
    for (const auto &y : Q) {
        a.insert(y.first);
        b.insert(y.second);
    }
    return static_cast<ll>(a.size() + b.size());
}
struct Out {
    double need = 1e18;
    ll slackMin = 1LL << 40;
};
static Out evalSet(const std::set<W> &S) {
    Out o;
    const ll R = static_cast<ll>(S.size());
    const ll D = rootsum(S, 3) - sigma(3, R);
    ll d = 0;
    while ((1LL << d) < R)
        ++d;
    for (int q = 0; q < 3; ++q) {
        const int a = (q + 1) % 3, b = (q + 2) % 3;
        std::set<std::pair<int, int>> P;
        std::map<int, std::set<std::pair<int, int>>> Q;
        for (const W &w : S) {
            const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                        w[static_cast<std::size_t>(b)]};
            P.insert(y);
            Q[w[static_cast<std::size_t>(q)]].insert(y);
        }
        ll L = 0, sumD = 0, drop = 0;
        for (const auto &kv : Q) {
            const ll sz = static_cast<ll>(kv.second.size());
            L += bdIn(P, kv.second);
            sumD += rs2(kv.second) - sig2(sz);
            drop -= CL(sz);
        }
        drop += CL(R);
        const ll delta = D - sumD;
        const ll bud = delta * delta + 2 * delta * sumD;
        const ll slack =
            static_cast<ll>(Q.size()) * static_cast<ll>(P.size()) - R - L;
        o.slackMin = std::min(o.slackMin, slack);
        double need = 0;
        if (L > drop)
            need = bud <= 0 ? 1e9
                            : static_cast<double>(L - drop) /
                                  static_cast<double>(bud);
        o.need = std::min(o.need, need);
    }
    return o;
}
// Max over case-B coordinates of the c in L <= drop + c(delta^2+2 delta sumD);
// 1e9 if some case-B coordinate has L > drop with zero budget; -1 if no case B.
static bool g_useLP = false, g_noD = false;
static double caseNeed(const std::set<W> &S, bool wantB) {
    const ll R = static_cast<ll>(S.size());
    const ll D = rootsum(S, 3) - sigma(3, R);
    ll d = 0;
    while ((1LL << d) < R)
        ++d;
    double worst = -1;
    for (int q = 0; q < 3; ++q) {
        const int a = (q + 1) % 3, b = (q + 2) % 3;
        std::set<std::pair<int, int>> P;
        std::map<int, std::set<std::pair<int, int>>> Q;
        for (const W &w : S) {
            const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                        w[static_cast<std::size_t>(b)]};
            P.insert(y);
            Q[w[static_cast<std::size_t>(q)]].insert(y);
        }
        ll L = 0, sumD = 0, drop = CL(R), mx = 0;
        for (const auto &kv : Q) {
            const ll sz = static_cast<ll>(kv.second.size());
            if (g_useLP) {
                std::set<int> rr, cc;
                for (const auto &y : kv.second) {
                    rr.insert(y.first);
                    cc.insert(y.second);
                }
                ll lp = -2 * sz;
                for (const auto &y : P) {
                    lp += rr.count(y.first) ? 1 : 0;
                    lp += cc.count(y.second) ? 1 : 0;
                }
                L += std::max(lp, 0LL);
            } else
                L += bdIn(P, kv.second);
            sumD += rs2(kv.second) - sig2(sz);
            drop -= CL(sz);
            mx = std::max(mx, sz);
        }
        if ((mx <= (1LL << (d - 1))) == wantB)
            continue;
        worst = std::max(worst, 0.0);
        const ll delta = D - sumD;
        const ll bud = delta * delta + (g_noD ? 0 : 2 * delta * sumD);
        if (L <= drop)
            continue;
        worst = std::max(worst, bud <= 0 ? 1e9
                                         : static_cast<double>(L - drop) /
                                               static_cast<double>(bud));
    }
    return worst;
}
// Max over case-A coordinates of (pool - drop)^+ / delta^2 where pool =
// sum_s(|P| - a_s); 1e9 if delta <= 0 with pool > drop. dmin tracks the
// smallest delta seen (case-A coords).
static double poolNeed(const std::set<W> &S, ll &dmin) {
    const ll R = static_cast<ll>(S.size());
    const ll D = rootsum(S, 3) - sigma(3, R);
    ll d = 0;
    while ((1LL << d) < R)
        ++d;
    double worst = 0;
    for (int q = 0; q < 3; ++q) {
        const int a = (q + 1) % 3, b = (q + 2) % 3;
        std::set<std::pair<int, int>> P;
        std::map<int, std::set<std::pair<int, int>>> Q;
        for (const W &w : S) {
            const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                        w[static_cast<std::size_t>(b)]};
            P.insert(y);
            Q[w[static_cast<std::size_t>(q)]].insert(y);
        }
        ll pool = 0, sumD = 0, drop = CL(R), big = 0;
        for (const auto &kv : Q) {
            const ll sz = static_cast<ll>(kv.second.size());
            pool += static_cast<ll>(P.size()) - sz;
            sumD += rs2(kv.second) - sig2(sz);
            drop -= CL(sz);
            big = std::max(big, sz);
        }
        if (d == 0 || big > (1LL << (d - 1)))
            continue;
        const ll delta = D - sumD;
        dmin = std::min(dmin, delta);
        if (pool > drop)
            worst = std::max(
                worst, delta <= 0 ? 1e9
                                  : static_cast<double>(pool - drop) /
                                        static_cast<double>(delta * delta));
    }
    return worst;
}
// Case-A coordinates with 0 <= delta <= dmax: returns max (pool - drop); sets
// bd to its delta, bp to its pool. Returns -1e9 when no such coordinate exists.
static double stabVal(const std::set<W> &S, ll dmax, ll &bd, ll &bp) {
    const ll R = static_cast<ll>(S.size());
    const ll D = rootsum(S, 3) - sigma(3, R);
    ll d = 0;
    while ((1LL << d) < R)
        ++d;
    double best = -1e9;
    for (int q = 0; q < 3; ++q) {
        const int a = (q + 1) % 3, b = (q + 2) % 3;
        std::set<std::pair<int, int>> P;
        std::map<int, std::set<std::pair<int, int>>> Q;
        for (const W &w : S) {
            const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                        w[static_cast<std::size_t>(b)]};
            P.insert(y);
            Q[w[static_cast<std::size_t>(q)]].insert(y);
        }
        ll pool = 0, sumD = 0, drop = CL(R), big = 0;
        for (const auto &kv : Q) {
            const ll sz = static_cast<ll>(kv.second.size());
            pool += static_cast<ll>(P.size()) - sz;
            sumD += rs2(kv.second) - sig2(sz);
            drop -= CL(sz);
            big = std::max(big, sz);
        }
        if (d == 0 || big > (1LL << (d - 1)))
            continue;
        const ll delta = D - sumD;
        if (delta < 0 || delta > dmax)
            continue;
        if (static_cast<double>(pool - drop) > best) {
            best = static_cast<double>(pool - drop);
            bd = delta;
            bp = pool;
        }
    }
    return best;
}
static double caseBNeed(const std::set<W> &S) { return caseNeed(S, true); }
int main(int argc, char **argv) {
    const int iters = argc > 1 ? atoi(argv[1]) : 4000;
    std::mt19937 rng(argc > 2 ? static_cast<unsigned>(atoi(argv[2])) : 1u);
    const std::string mode3 = argc > 3 ? argv[3] : "";
    g_useLP = argc > 6 && std::string(argv[6]) == "lp";
    g_noD = argc > 7 && std::string(argv[7]) == "nod";
    if (mode3 == "fam") {
        // line + singletons + light row-slices, R pinned to 2^k (argv[4]=k)
        const int k = argc > 4 ? atoi(argv[4]) : 5;
        double worst = 0;
        for (int it = 0; it < iters; ++it) {
            const int l = 2 + static_cast<int>(rng() % 12);
            const int c = 1 + static_cast<int>(rng() % 6);
            std::set<W> S;
            for (int x = 0; x < l; ++x)
                S.insert(W{x, 0, 0});
            for (int j = 1; j <= c; ++j) {
                const int m = 1 + static_cast<int>(rng() % 4);
                const int o = static_cast<int>(rng() % l);
                for (int i = 0; i < m && o + i < l; ++i)
                    S.insert(W{o + i, j, 0});
            }
            const int s = (1 << k) - static_cast<int>(S.size());
            if (s < 0)
                continue;
            for (int i = 0; i < s; ++i)
                S.insert(W{100 + i, 0, 100 + i});
            const Out o = evalSet(S);
            if (o.need > worst) {
                worst = o.need;
                printf("k=%d l=%d c=%d s=%d best-coord c = %.3f\n", k, l, c, s,
                       worst);
            }
        }
        return 0;
    }
    if (mode3 == "delta") {
        // delta vs |P|-max a_s (known lower bound) and vs overlap R-|P|.
        ll minLam = 1LL << 40, minGap = 1LL << 40, maxOvAtZero = -1, rows = 0,
           zeroDelta = 0;
        double maxOvPerD = 0;
        for (int it = 0; it < iters; ++it) {
            std::set<W> S;
            const int sz = 3 + static_cast<int>(rng() % 60);
            const int sym = 2 + static_cast<int>(rng() % 5);
            for (int i = 0; i < sz; ++i)
                S.insert(
                    W{static_cast<int>(rng() % static_cast<unsigned>(sym)),
                      static_cast<int>(rng() % static_cast<unsigned>(sym)),
                      static_cast<int>(rng() % static_cast<unsigned>(sym))});
            const ll R = static_cast<ll>(S.size());
            const ll D = rootsum(S, 3) - sigma(3, R);
            for (int q = 0; q < 3; ++q) {
                const int a = (q + 1) % 3, b = (q + 2) % 3;
                std::set<std::pair<int, int>> P;
                std::map<int, std::set<std::pair<int, int>>> Q;
                for (const W &w : S) {
                    const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                                w[static_cast<std::size_t>(b)]};
                    P.insert(y);
                    Q[w[static_cast<std::size_t>(q)]].insert(y);
                }
                ll sumD = 0, mx = 0;
                for (const auto &kv : Q) {
                    sumD += rs2(kv.second) -
                            sig2(static_cast<ll>(kv.second.size()));
                    mx = std::max(mx, static_cast<ll>(kv.second.size()));
                }
                const ll sumSig = std::accumulate(
                    Q.begin(), Q.end(), 0LL, [](ll acc, const auto &kv) {
                        return acc + sig2(static_cast<ll>(kv.second.size()));
                    });
                const ll lam = mx + sumSig - sigma(3, R);
                minLam = std::min(minLam, D - sumD - lam);
                const ll delta = D - sumD, ov = R - static_cast<ll>(P.size());
                ++rows;
                minGap =
                    std::min(minGap, delta - (static_cast<ll>(P.size()) - mx));
                if (delta == 0) {
                    ++zeroDelta;
                    maxOvAtZero = std::max(maxOvAtZero, ov);
                }
                if (delta > 0)
                    maxOvPerD =
                        std::max(maxOvPerD, static_cast<double>(ov) /
                                                static_cast<double>(delta));
            }
        }
        printf("min(delta - lambda) = %lld (lambda = max a + sum sigma2(a_s) - "
               "sigma3(R)); ",
               minLam);
        printf("rows %lld; min(delta-(|P|-max a)) = %lld (must be >=0); rows "
               "with delta=0: %lld, max overlap there %lld; max overlap/delta "
               "(delta>0) %.2f\n",
               rows, minGap, zeroDelta, maxOvAtZero, maxOvPerD);
        return 0;
    }
    if (mode3 == "caseb") {
        // Per-coordinate (not best-coordinate) test on case-B coordinates only:
        // L_q <= drop + c (delta^2 + 2 delta sumD). Reports max c and the
        // number of coordinates with L>drop but zero budget.
        double worst = 0;
        ll rows = 0, viol = 0;
        std::set<W> wS;
        for (int it = 0; it < iters; ++it) {
            std::set<W> S;
            const int sz = 4 + static_cast<int>(rng() % 50);
            const int sym = 3 + static_cast<int>(rng() % 12);
            const int mode = static_cast<int>(rng() % 3);
            for (int i = 0; i < sz; ++i) {
                W w(3, 0);
                if (mode == 0 || i < sz / 4)
                    for (int j = 0; j < 3; ++j)
                        w[static_cast<std::size_t>(j)] = static_cast<int>(
                            rng() % static_cast<unsigned>(sym));
                else {
                    const int ch =
                        1 + static_cast<int>(rng() % (mode == 1 ? 1 : 2));
                    for (int k = 0; k < ch; ++k)
                        w[rng() % 3] = static_cast<int>(
                            rng() % static_cast<unsigned>(sym));
                }
                S.insert(w);
            }
            if (S.size() < 3)
                continue;
            const ll R = static_cast<ll>(S.size());
            const ll D = rootsum(S, 3) - sigma(3, R);
            ll d = 0;
            while ((1LL << d) < R)
                ++d;
            for (int q = 0; q < 3; ++q) {
                const int a = (q + 1) % 3, b = (q + 2) % 3;
                std::set<std::pair<int, int>> P;
                std::map<int, std::set<std::pair<int, int>>> Q;
                for (const W &w : S) {
                    const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                                w[static_cast<std::size_t>(b)]};
                    P.insert(y);
                    Q[w[static_cast<std::size_t>(q)]].insert(y);
                }
                ll L = 0, sumD = 0, drop = CL(R), mx = 0;
                for (const auto &kv : Q) {
                    const ll sz2 = static_cast<ll>(kv.second.size());
                    L += bdIn(P, kv.second);
                    sumD += rs2(kv.second) - sig2(sz2);
                    drop -= CL(sz2);
                    mx = std::max(mx, sz2);
                }
                if (mx <= (1LL << (d - 1)))
                    continue;
                ++rows;
                const ll delta = D - sumD;
                const ll bud = delta * delta + 2 * delta * sumD;
                if (L <= drop)
                    continue;
                if (bud <= 0) {
                    ++viol;
                    continue;
                }
                const double c =
                    static_cast<double>(L - drop) / static_cast<double>(bud);
                if (c > worst) {
                    worst = c;
                    wS = S;
                }
            }
        }
        printf("case-B coordinates: %lld; zero-budget violations %lld; max c "
               "%.3f (|S|=%zu)\n",
               rows, viol, worst, wS.size());
        return 0;
    }
    if (mode3 == "cbfam") {
        const int k = argc > 4 ? atoi(argv[4]) : 5;
        double worst = -1;
        for (int it = 0; it < iters; ++it) {
            const int l = 2 + static_cast<int>(rng() % 12);
            const int c = 1 + static_cast<int>(rng() % 6);
            std::set<W> S;
            for (int x = 0; x < l; ++x)
                S.insert(W{x, 0, 0});
            for (int j = 1; j <= c; ++j) {
                const int m = 1 + static_cast<int>(rng() % 4);
                const int o = static_cast<int>(rng() % l);
                for (int i = 0; i < m && o + i < l; ++i)
                    S.insert(W{o + i, j, 0});
            }
            const int s = (1 << k) - static_cast<int>(S.size());
            if (s < 0)
                continue;
            for (int i = 0; i < s; ++i)
                S.insert(W{100 + i, 0, 100 + i});
            const double v = caseBNeed(S);
            if (v > worst) {
                worst = v;
                printf("k=%d l=%d c=%d s=%d case-B c = %.3f\n", k, l, c, s, v);
            }
        }
        return 0;
    }
    if (mode3 == "small") {
        // Heavy planar slice of a0 points (coordinate 2 = 0) in an m x m grid
        // plus t light points (coordinate 2 = 1..t', any symbols). Swap-climb
        // maximizing the max case-B c over coordinates. a0 = argv[4], t =
        // argv[5].
        const int a0 = argc > 4 ? atoi(argv[4]) : 9;
        const int tt = argc > 5 ? atoi(argv[5]) : 6;
        const int m = 2 + static_cast<int>(std::ceil(
                              std::sqrt(static_cast<double>(a0 + tt))));
        auto rp = [&] {
            return std::pair<int, int>{
                static_cast<int>(rng() % static_cast<unsigned>(m)),
                static_cast<int>(rng() % static_cast<unsigned>(m))};
        };
        auto build = [&](const std::set<std::pair<int, int>> &Q0,
                         const std::vector<std::array<int, 3>> &Ls) {
            std::set<W> S;
            std::transform(Q0.begin(), Q0.end(), std::inserter(S, S.end()),
                           [](const std::pair<int, int> &y) {
                               return W{y.first, y.second, 0};
                           });
            std::transform(Ls.begin(), Ls.end(), std::inserter(S, S.end()),
                           [](const std::array<int, 3> &l) {
                               return W{l[0], l[1], l[2]};
                           });
            return S;
        };
        std::set<std::pair<int, int>> Q0;
        while (static_cast<int>(Q0.size()) < a0)
            Q0.insert(rp());
        std::vector<std::array<int, 3>> Ls;
        for (int i = 0; i < tt; ++i) {
            const auto y = rp();
            Ls.push_back({y.first, y.second, 1 + static_cast<int>(rng() % 3)});
        }
        double cur = caseBNeed(build(Q0, Ls)), best = cur;
        for (int it = 0; it < iters; ++it) {
            auto Q1 = Q0;
            auto L1 = Ls;
            if (rng() % 2) {
                Q1.erase(std::next(Q1.begin(),
                                   static_cast<long>(rng() % Q1.size())));
                while (static_cast<int>(Q1.size()) < a0)
                    Q1.insert(rp());
            } else {
                const auto y = rp();
                L1[rng() % L1.size()] = {y.first, y.second,
                                         1 + static_cast<int>(rng() % 3)};
            }
            const auto S1 = build(Q1, L1);
            if (static_cast<int>(S1.size()) != a0 + tt)
                continue;
            const double v = caseBNeed(S1);
            if (v >= cur || rng() % 50 == 0) {
                Q0 = Q1;
                Ls = L1;
                cur = v;
                best = std::max(best, v);
            }
        }
        printf("small a0=%d t=%d: max case-B c = %.3f\n", a0, tt, best);
        return 0;
    }
    if (mode3 == "cafam") {
        // Structured case-A families: Latin squares, cube + even half, boxes,
        // box unions, lines.
        double worst = -1;
        for (int it = 0; it < iters; ++it) {
            std::set<W> S;
            const int fam = static_cast<int>(rng() % 6);
            const int m = 2 + static_cast<int>(rng() % 6);
            if (fam == 0) {
                const int sh = static_cast<int>(rng() % m);
                for (int x = 0; x < m; ++x)
                    for (int y = 0; y < m; ++y)
                        S.insert(W{x, y, (x + y + sh) % m});
            } else if (fam == 1) {
                const int c = 2 + static_cast<int>(rng() % 3);
                for (int x = 0; x < c; ++x)
                    for (int y = 0; y < c; ++y)
                        for (int z = 0; z < c; ++z)
                            S.insert(W{x, y, z});
                const int h = 2 + static_cast<int>(rng() % 4);
                const int o = static_cast<int>(rng() % 3);
                for (int x = 0; x < h; ++x)
                    for (int y = 0; y < h; ++y)
                        for (int z = 0; z < h; ++z)
                            if ((x + y + z) % 2 == 0)
                                S.insert(W{x + o, y + o, z + o + c});
            } else if (fam == 2) {
                const int a = 1 + static_cast<int>(rng() % 5),
                          b = 1 + static_cast<int>(rng() % 5),
                          c = 1 + static_cast<int>(rng() % 5);
                for (int x = 0; x < a; ++x)
                    for (int y = 0; y < b; ++y)
                        for (int z = 0; z < c; ++z)
                            if (rng() % 8 != 0)
                                S.insert(W{x, y, z});
            } else if (fam == 3) {
                for (int u = 0; u < 2; ++u) {
                    const int a = 1 + static_cast<int>(rng() % 4),
                              b = 1 + static_cast<int>(rng() % 4),
                              c = 1 + static_cast<int>(rng() % 4);
                    const int ox = static_cast<int>(rng() % 3),
                              oy = static_cast<int>(rng() % 3),
                              oz = static_cast<int>(rng() % 3);
                    for (int x = 0; x < a; ++x)
                        for (int y = 0; y < b; ++y)
                            for (int z = 0; z < c; ++z)
                                S.insert(W{x + ox, y + oy, z + oz});
                }
            } else if (fam == 4) {
                // line + singletons spread over other slices
                const int l = 2 + static_cast<int>(rng() % 12);
                for (int x = 0; x < l; ++x)
                    S.insert(W{x, 0, 0});
                const int c = 1 + static_cast<int>(rng() % 8);
                for (int j = 1; j <= c; ++j)
                    S.insert(W{static_cast<int>(rng() % l),
                               static_cast<int>(rng() % 3), j});
            } else {
                // two lines in different directions plus a diagonal
                for (int x = 0; x < m + 3; ++x) {
                    S.insert(W{x, 0, 0});
                    S.insert(W{0, x, 1});
                    S.insert(W{x, x, 2});
                }
            }
            if (S.size() < 3 || S.size() > 160)
                continue;
            const double v = caseNeed(S, false);
            if (v > worst) {
                worst = v;
                printf("fam=%d m=%d |S|=%zu case-A c = %.3f\n", fam, m,
                       S.size(), v);
            }
        }
        return 0;
    }
    if (mode3 == "cachain") {
        // Relaxation chain at case-A coordinates: for each relaxation of L_q
        // (exact boundary, line-pool r+c-2a, pool |P|-a) report the max over
        // sets of (L-drop)^+/budget for budget = delta^2 and delta^2+2 delta
        // sumD. Usage: rd iters seed cachain
        const bool cube = argc > 4 && std::string(argv[4]) == "cube";
        double mx[3][2] = {{0, 0}, {0, 0}, {0, 0}};
        char worstDesc[96] = "";
        long cnt = 0;
        for (int it = 0; it < iters; ++it) {
            std::set<W> S;
            char desc[96] = "";
            if (cube) {
                // cube-like: every slice a dense random subset of one full m1 x
                // m2 box
                const int m1 = 2 + static_cast<int>(rng() % 9),
                          m2 = 2 + static_cast<int>(rng() % 9);
                const int bb = 2 + static_cast<int>(rng() % 9);
                const int dens = 25 * (1 + static_cast<int>(rng() % 4));
                for (int s = 0; s < bb; ++s)
                    for (int x = 0; x < m1; ++x)
                        for (int y = 0; y < m2; ++y)
                            if (dens == 100 ||
                                static_cast<int>(rng() % 100) < dens)
                                S.insert(W{x, y, s});
                std::snprintf(desc, sizeof desc, "box %dx%d b=%d dens=%d%%", m1,
                              m2, bb, dens);
            } else {
                const int gm = 3 + static_cast<int>(rng() % 5);
                const int N = 6 + static_cast<int>(rng() % 70);
                for (int i = 0; i < 6 * N && static_cast<int>(S.size()) < N;
                     ++i)
                    S.insert(
                        W{static_cast<int>(rng() % static_cast<unsigned>(gm)),
                          static_cast<int>(rng() % static_cast<unsigned>(gm)),
                          static_cast<int>(rng() % static_cast<unsigned>(gm))});
            }
            const ll R = static_cast<ll>(S.size());
            if (R < 3 || R > 400)
                continue;
            const ll D = rootsum(S, 3) - sigma(3, R);
            ll d = 0;
            while ((1LL << d) < R)
                ++d;
            for (int q = 0; q < 3; ++q) {
                const int a = (q + 1) % 3, b = (q + 2) % 3;
                std::set<std::pair<int, int>> P;
                std::map<int, std::set<std::pair<int, int>>> Q;
                for (const W &w : S) {
                    const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                                w[static_cast<std::size_t>(b)]};
                    P.insert(y);
                    Q[w[static_cast<std::size_t>(q)]].insert(y);
                }
                ll Lx = 0, Ll = 0, Lp = 0, sumD = 0, drop = CL(R), big = 0;
                for (const auto &kv : Q) {
                    const ll sz = static_cast<ll>(kv.second.size());
                    std::set<int> rr, cc;
                    for (const auto &y : kv.second) {
                        rr.insert(y.first);
                        cc.insert(y.second);
                    }
                    ll lp = -2 * sz;
                    for (const auto &y : P) {
                        lp += rr.count(y.first) ? 1 : 0;
                        lp += cc.count(y.second) ? 1 : 0;
                    }
                    Lx += bdIn(P, kv.second);
                    Ll += std::max(lp, 0LL);
                    Lp += static_cast<ll>(P.size()) - sz;
                    sumD += rs2(kv.second) - sig2(sz);
                    drop -= CL(sz);
                    big = std::max(big, sz);
                }
                if (big > (1LL << (d - 1)))
                    continue;
                ++cnt;
                const ll delta = D - sumD;
                const ll bud[2] = {delta * delta,
                                   delta * delta + 2 * delta * sumD};
                const ll Ls[3] = {Lx, Ll, Lp};
                for (int r = 0; r < 3; ++r)
                    for (int u = 0; u < 2; ++u)
                        if (Ls[r] > drop && bud[u] > 0) {
                            const double v = static_cast<double>(Ls[r] - drop) /
                                             static_cast<double>(bud[u]);
                            if (v > mx[r][u]) {
                                mx[r][u] = v;
                                if (r == 2 && u == 0)
                                    std::snprintf(worstDesc, sizeof worstDesc,
                                                  "%s |S|=%lld", desc, R);
                            }
                        }
            }
        }
        const char *nm[3] = {"exact boundary", "line-pool    ",
                             "pool |P|-a   "};
        printf(
            "case-A coordinates tested: %ld; worst pool-vs-delta^2 set: %s\n",
            cnt, worstDesc);
        for (int r = 0; r < 3; ++r)
            printf("%s: max c vs delta^2 = %.3f ; vs delta^2+2 delta sumD = "
                   "%.3f\n",
                   nm[r], mx[r][0], mx[r][1]);
        return 0;
    }
    if (mode3 == "capool") {
        // Climb on sets near full products (small delta) maximizing the
        // pool-form need (pool - drop)/delta^2 at case-A coordinates. Usage: rd
        // iters seed capool m restarts
        const int m = argc > 4 ? atoi(argv[4]) : 4;
        const int restarts = argc > 5 ? atoi(argv[5]) : 20;
        double best = 0;
        ll gdmin = 1LL << 40;
        for (int rs = 0; rs < restarts; ++rs) {
            const int ma = 1 +
                           static_cast<int>(rng() % static_cast<unsigned>(m)),
                      mb = 1 +
                           static_cast<int>(rng() % static_cast<unsigned>(m)),
                      mc = 1 +
                           static_cast<int>(rng() % static_cast<unsigned>(m));
            std::set<W> S;
            for (int x = 0; x < ma; ++x)
                for (int y = 0; y < mb; ++y)
                    for (int z = 0; z < mc; ++z)
                        if (rng() % 10 != 0)
                            S.insert(W{x, y, z});
            ll dm = 1LL << 40;
            double cur = S.size() >= 3 ? poolNeed(S, dm) : 0;
            gdmin = std::min(gdmin, dm);
            for (int it = 0; it < iters; ++it) {
                auto T = S;
                const int mv = static_cast<int>(rng() % 3);
                const W w{
                    static_cast<int>(rng() % static_cast<unsigned>(m + 1)),
                    static_cast<int>(rng() % static_cast<unsigned>(m + 1)),
                    static_cast<int>(rng() % static_cast<unsigned>(m + 1))};
                if (mv != 1 && T.size() > 4)
                    T.erase(std::next(T.begin(),
                                      static_cast<long>(rng() % T.size())));
                if (mv != 0 && T.size() < 300)
                    T.insert(w);
                if (T.size() < 4)
                    continue;
                ll d2 = 1LL << 40;
                const double v = poolNeed(T, d2);
                gdmin = std::min(gdmin, d2);
                if (v >= cur || rng() % 50 == 0) {
                    S = T;
                    cur = v;
                    if (v > best) {
                        best = v;
                        printf("restart %d it %d |S|=%zu pool-form c = %.3f\n",
                               rs, it, S.size(), v);
                    }
                }
            }
        }
        printf("best pool-form c = %.3f ; smallest case-A delta seen = %lld\n",
               best, gdmin);
        return 0;
    }
    if (mode3 == "dzero") {
        // Enumerate every subset of [g]^3 with <= maxsz points; at each case-A
        // coordinate with delta = |P| + sum sigma2(a_s) - sigma3(R) = 0, record
        // the slice profile and whether pool = b|P| - R exceeds drop. Usage: rd
        // 0 0 dzero maxsz g
        const int maxsz = argc > 4 ? atoi(argv[4]) : 8;
        const int g = argc > 5 ? atoi(argv[5]) : 3;
        const int cells = g * g * g;
        std::map<std::string, long> prof;
        long sets = 0, zeros = 0, viol = 0;
        std::vector<int> cur;
        auto eval = [&]() {
            std::set<W> S;
            std::transform(
                cur.begin(), cur.end(), std::inserter(S, S.end()),
                [g](int c) { return W{c / (g * g), (c / g) % g, c % g}; });
            const ll R = static_cast<ll>(S.size());
            if (R < 3)
                return;
            ++sets;
            const ll D = rootsum(S, 3) - sigma(3, R);
            ll d = 0;
            while ((1LL << d) < R)
                ++d;
            for (int q = 0; q < 3; ++q) {
                const int a = (q + 1) % 3, b = (q + 2) % 3;
                std::set<std::pair<int, int>> P;
                std::map<int, std::set<std::pair<int, int>>> Q;
                for (const W &w : S) {
                    const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                                w[static_cast<std::size_t>(b)]};
                    P.insert(y);
                    Q[w[static_cast<std::size_t>(q)]].insert(y);
                }
                ll sumD = 0, drop = CL(R), big = 0;
                std::vector<ll> sz;
                for (const auto &kv : Q) {
                    const ll s = static_cast<ll>(kv.second.size());
                    sumD += rs2(kv.second) - sig2(s);
                    drop -= CL(s);
                    big = std::max(big, s);
                    sz.push_back(s);
                }
                if (big > (1LL << (d - 1)))
                    continue;
                if (D - sumD != 0)
                    continue;
                ++zeros;
                std::sort(sz.begin(), sz.end());
                const ll pool =
                    static_cast<ll>(sz.size()) * static_cast<ll>(P.size()) - R;
                if (pool > drop)
                    ++viol;
                std::string key = "R=" + std::to_string(R) +
                                  " |P|=" + std::to_string(P.size()) +
                                  " slices=";
                for (ll s : sz)
                    key += std::to_string(s) + ",";
                key += " pool=" + std::to_string(pool) +
                       " drop=" + std::to_string(drop) +
                       (pool > drop ? " VIOLATES" : "");
                ++prof[key];
            }
        };
        std::function<void(int)> rec = [&](int from) {
            eval();
            if (static_cast<int>(cur.size()) == maxsz)
                return;
            for (int c = from; c < cells; ++c) {
                cur.push_back(c);
                rec(c + 1);
                cur.pop_back();
            }
        };
        rec(0);
        for (const auto &kv : prof)
            printf("%6ld x  %s\n", kv.second, kv.first.c_str());
        printf("sets %ld; case-A coordinates with delta=0: %ld; pool>drop "
               "among them: %ld\n",
               sets, zeros, viol);
        return 0;
    }
    if (mode3 == "stab") {
        // Stability test: climb to maximize pool - drop over sets with a case-A
        // coordinate of delta <= dmax, started near a cube [s]^3. Usage: rd
        // iters seed stab dmax s restarts
        const ll dmax = argc > 4 ? atoll(argv[4]) : 2;
        const int s0 = argc > 5 ? atoi(argv[5]) : 4;
        const int restarts = argc > 6 ? atoi(argv[6]) : 10;
        double best = -1e9;
        for (int rs = 0; rs < restarts; ++rs) {
            const int s = std::max(2, s0 - static_cast<int>(rng() % 2));
            std::set<W> S;
            for (int x = 0; x < s; ++x)
                for (int y = 0; y < s; ++y)
                    for (int z = 0; z < s; ++z)
                        S.insert(W{x, y, z});
            ll bd = 0, bp = 0;
            double cur = stabVal(S, dmax, bd, bp);
            for (int it = 0; it < iters; ++it) {
                auto T = S;
                const int mv = static_cast<int>(rng() % 3);
                const W w{
                    static_cast<int>(rng() % static_cast<unsigned>(s + 1)),
                    static_cast<int>(rng() % static_cast<unsigned>(s + 1)),
                    static_cast<int>(rng() % static_cast<unsigned>(s + 1))};
                if (mv != 1 && T.size() > 8)
                    T.erase(std::next(T.begin(),
                                      static_cast<long>(rng() % T.size())));
                if (mv != 0 && T.size() < 300)
                    T.insert(w);
                ll d2 = 0, p2 = 0;
                const double v = stabVal(T, dmax, d2, p2);
                if (v > -1e8 && (v >= cur || cur < -1e8 || rng() % 40 == 0)) {
                    S = T;
                    cur = v;
                    if (v > best) {
                        best = v;
                        printf("restart %d it %d R=%zu delta=%lld pool=%lld "
                               "pool-drop=%.0f\n",
                               rs, it, S.size(), d2, p2, v);
                    }
                }
            }
        }
        printf("dmax=%lld: best pool-drop = %.0f\n", dmax, best);
        return 0;
    }
    if (mode3 == "cubeplus") {
        // Closed form for S = [s]^3 plus r singleton slices at distinct cells
        // of P = [s]^2 (cells taken row-major), slice coordinate q = third.
        // Exact delta, drop, pool and boundary L (a singleton at (x,y) has
        // (s-1)+(s-1) neighbors in the full square, plus none among other
        // singletons' cells beyond P itself). Reports, per r, the needed c in
        // X <= drop + c delta^2 for X = pool |P|-a and X = exact L; prints the
        // max over r. Usage: rd 0 0 cubeplus s
        const ll s = argc > 4 ? atoll(argv[4]) : 16;
        double bestPool = 0, bestL = 0;
        ll rPool = 0, rL = 0;
        for (ll r = 1; r <= s * s; ++r) {
            const ll R = s * s * s + r;
            ll d = 0;
            while ((1LL << d) < R)
                ++d;
            const ll m = s * s;
            if (m > (1LL << (d - 1)))
                continue;
            const ll delta =
                m + s * sigma(2, m) + r * sigma(2, 1) - sigma(3, R);
            ll drop = CL(R) - s * CL(m);
            const ll pool = r * (m - 1);
            // exact boundary of a singleton at any cell of the full square:
            // 2(s-1)
            const ll L = r * 2 * (s - 1);
            if (delta <= 0)
                continue;
            const double dd =
                static_cast<double>(delta) * static_cast<double>(delta);
            const double cp = static_cast<double>(pool - drop) / dd;
            const double cl = static_cast<double>(L - drop) / dd;
            if (cp > bestPool) {
                bestPool = cp;
                rPool = r;
            }
            if (cl > bestL) {
                bestL = cl;
                rL = r;
            }
        }
        printf("s=%lld: max c for pool bound = %.3f (r=%lld); for exact "
               "boundary = %.3f (r=%lld)\n",
               s, bestPool, rPool, bestL, rL);
        return 0;
    }
    if (mode3 == "ellchain") {
        // Tests the line-length reduction L <= drop + C delta ell (ell =
        // longest row/column of P), which with AM-GM (delta ell <= c delta^2 +
        // ell^2/(4c)) would reduce case A to ell^2 <~ drop. Reports max
        // (L-drop)^+/(delta ell), max ell^2/drop, and the largest
        // (L-drop)^+/delta^2 at case-A coordinates. Usage: rd iters seed
        // ellchain [cube]
        const bool cube = argc > 4 && std::string(argv[4]) == "cube";
        const bool lineFam = argc > 4 && std::string(argv[4]) == "line";
        double m1 = 0, m2 = 0, m3 = 0, m4 = 0;
        long cnt = 0, zeroD = 0, zeroL = 0;
        for (int it = 0; it < iters; ++it) {
            std::set<W> S;
            if (lineFam) {
                // nearly planar / long-line sets: x in {0..xr-1} with xr
                // in 1..3, long y range, few slices, random density
                const int xr = 1 + static_cast<int>(rng() % 3);
                const int yr = 4 + static_cast<int>(rng() % 40);
                const int bb = 2 + static_cast<int>(rng() % 6);
                const int dens = 10 + static_cast<int>(rng() % 90);
                for (int s = 0; s < bb; ++s)
                    for (int x = 0; x < xr; ++x)
                        for (int y = 0; y < yr; ++y)
                            if (static_cast<int>(rng() % 100) < dens)
                                S.insert(W{x, y, s});
            } else if (cube) {
                const int mm1 = 2 + static_cast<int>(rng() % 9),
                          mm2 = 2 + static_cast<int>(rng() % 9);
                const int bb = 2 + static_cast<int>(rng() % 9);
                const int dens = 25 * (1 + static_cast<int>(rng() % 4));
                for (int s = 0; s < bb; ++s)
                    for (int x = 0; x < mm1; ++x)
                        for (int y = 0; y < mm2; ++y)
                            if (dens == 100 ||
                                static_cast<int>(rng() % 100) < dens)
                                S.insert(W{x, y, s});
            } else {
                const int gm = 3 + static_cast<int>(rng() % 5);
                const int N = 6 + static_cast<int>(rng() % 70);
                for (int i = 0; i < 6 * N && static_cast<int>(S.size()) < N;
                     ++i)
                    S.insert(
                        W{static_cast<int>(rng() % static_cast<unsigned>(gm)),
                          static_cast<int>(rng() % static_cast<unsigned>(gm)),
                          static_cast<int>(rng() % static_cast<unsigned>(gm))});
            }
            const ll R = static_cast<ll>(S.size());
            if (R < 3 || R > 400)
                continue;
            const ll D = rootsum(S, 3) - sigma(3, R);
            ll d = 0;
            while ((1LL << d) < R)
                ++d;
            for (int q = 0; q < 3; ++q) {
                const int a = (q + 1) % 3, b = (q + 2) % 3;
                std::set<std::pair<int, int>> P;
                std::map<int, std::set<std::pair<int, int>>> Q;
                for (const W &w : S) {
                    const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                                w[static_cast<std::size_t>(b)]};
                    P.insert(y);
                    Q[w[static_cast<std::size_t>(q)]].insert(y);
                }
                std::map<int, ll> rowLen, colLen;
                for (const auto &y : P) {
                    ++rowLen[y.first];
                    ++colLen[y.second];
                }
                const ll ell = std::max(
                    std::accumulate(rowLen.begin(), rowLen.end(), 0LL,
                                    [](ll acc, const auto &kv) {
                                        return std::max(acc, kv.second);
                                    }),
                    std::accumulate(colLen.begin(), colLen.end(), 0LL,
                                    [](ll acc, const auto &kv) {
                                        return std::max(acc, kv.second);
                                    }));
                ll L = 0, sumD = 0, drop = CL(R), big = 0;
                for (const auto &kv : Q) {
                    const ll sz = static_cast<ll>(kv.second.size());
                    L += bdIn(P, kv.second);
                    sumD += rs2(kv.second) - sig2(sz);
                    drop -= CL(sz);
                    big = std::max(big, sz);
                }
                if (d == 0 || big > (1LL << (d - 1)))
                    continue;
                ++cnt;
                const ll delta = D - sumD;
                m2 = std::max(m2, static_cast<double>(ell * ell) /
                                      static_cast<double>(drop));
                if (L > 0 && delta <= 0)
                    ++zeroL;
                if (L > 0 && delta > 0)
                    m4 = std::max(m4, static_cast<double>(L) /
                                          (static_cast<double>(delta) *
                                           static_cast<double>(ell)));
                if (L > drop) {
                    if (delta <= 0) {
                        ++zeroD;
                        continue;
                    }
                    m1 = std::max(m1, static_cast<double>(L - drop) /
                                          (static_cast<double>(delta) *
                                           static_cast<double>(ell)));
                    m3 = std::max(m3, static_cast<double>(L - drop) /
                                          (static_cast<double>(delta) *
                                           static_cast<double>(delta)));
                }
            }
        }
        printf("case-A coordinates %ld; L>drop with delta<=0: %ld; L>0 with "
               "delta<=0: %ld\n",
               cnt, zeroD, zeroL);
        printf("max (L-drop)+/(delta ell) = %.3f ; max L/(delta ell) = %.3f ; "
               "max ell^2/drop = %.3f ; "
               "max (L-drop)+/delta^2 = %.3f\n",
               m1, m4, m2, m3);
        return 0;
    }
    if (mode3 == "compress") {
        // Does down-compression (push each axis-parallel line's points to the
        // smallest values) raise the case-A need c = (L-drop)^+/delta^2 (exact
        // boundary)? If the worst sets are down-sets, a proof can restrict to
        // staircases. Usage: rd iters seed compress
        g_useLP = false;
        g_noD = true;
        auto compressAll = [&](std::set<W> S) {
            for (int rep = 0; rep < 4; ++rep)
                for (int c = 0; c < 3; ++c) {
                    std::map<std::pair<int, int>, int> cnt;
                    std::set<W> T;
                    for (const W &w : S) {
                        const std::pair<int, int> key{
                            w[static_cast<std::size_t>((c + 1) % 3)],
                            w[static_cast<std::size_t>((c + 2) % 3)]};
                        W u(3, 0);
                        u[static_cast<std::size_t>((c + 1) % 3)] = key.first;
                        u[static_cast<std::size_t>((c + 2) % 3)] = key.second;
                        u[static_cast<std::size_t>(c)] = cnt[key]++;
                        T.insert(u);
                    }
                    S = T;
                }
            return S;
        };
        long n = 0, up = 0, down = 0;
        double mo = 0, mc = 0, maxRise = 0;
        for (int it = 0; it < iters; ++it) {
            std::set<W> S;
            const int gm = 3 + static_cast<int>(rng() % 6);
            const int N = 6 + static_cast<int>(rng() % 90);
            for (int i = 0; i < 6 * N && static_cast<int>(S.size()) < N; ++i)
                S.insert(
                    W{static_cast<int>(rng() % static_cast<unsigned>(gm)),
                      static_cast<int>(rng() % static_cast<unsigned>(gm)),
                      static_cast<int>(rng() % static_cast<unsigned>(gm))});
            if (S.size() < 4)
                continue;
            const double a = caseNeed(S, false);
            const double b = caseNeed(compressAll(S), false);
            if (a < 0 || a > 1e8 || b > 1e8)
                continue;
            ++n;
            mo = std::max(mo, a);
            mc = std::max(mc, b);
            if (b > a + 1e-12) {
                ++up;
                maxRise = std::max(maxRise, b - a);
            } else if (b < a - 1e-12)
                ++down;
        }
        printf("sets %ld: compression raised c in %ld, lowered in %ld; max c "
               "original %.3f, "
               "compressed %.3f, largest rise %.3f\n",
               n, up, down, mo, mc, maxRise);
        return 0;
    }
    if (mode3 == "bands") {
        // Bin case-A coordinates by rho = ell^2/|P| (ell = longest row/column
        // of P) and report, per bin, the count, max (L-drop)^+/delta^2 and max
        // (L-drop)^+/(delta ell). Mixed generators.
        const int NB = 6;
        double mc[NB] = {0}, ml[NB] = {0};
        long cn[NB] = {0};
        long bad = 0;
        for (int it = 0; it < iters; ++it) {
            std::set<W> S;
            const int fam = static_cast<int>(rng() % 3);
            if (fam == 0) {
                const int gm = 3 + static_cast<int>(rng() % 5);
                const int N = 6 + static_cast<int>(rng() % 70);
                for (int i = 0; i < 6 * N && static_cast<int>(S.size()) < N;
                     ++i)
                    S.insert(
                        W{static_cast<int>(rng() % static_cast<unsigned>(gm)),
                          static_cast<int>(rng() % static_cast<unsigned>(gm)),
                          static_cast<int>(rng() % static_cast<unsigned>(gm))});
            } else if (fam == 1) {
                const int mm1 = 2 + static_cast<int>(rng() % 9),
                          mm2 = 2 + static_cast<int>(rng() % 9);
                const int bb = 2 + static_cast<int>(rng() % 9);
                const int dens = 25 * (1 + static_cast<int>(rng() % 4));
                for (int s = 0; s < bb; ++s)
                    for (int x = 0; x < mm1; ++x)
                        for (int y = 0; y < mm2; ++y)
                            if (dens == 100 ||
                                static_cast<int>(rng() % 100) < dens)
                                S.insert(W{x, y, s});
            } else {
                const int xr = 1 + static_cast<int>(rng() % 4);
                const int yr = 4 + static_cast<int>(rng() % 40);
                const int bb = 2 + static_cast<int>(rng() % 6);
                const int dens = 10 + static_cast<int>(rng() % 90);
                for (int s = 0; s < bb; ++s)
                    for (int x = 0; x < xr; ++x)
                        for (int y = 0; y < yr; ++y)
                            if (static_cast<int>(rng() % 100) < dens)
                                S.insert(W{x, y, s});
            }
            const ll R = static_cast<ll>(S.size());
            if (R < 3 || R > 400)
                continue;
            const ll D = rootsum(S, 3) - sigma(3, R);
            ll d = 0;
            while ((1LL << d) < R)
                ++d;
            for (int q = 0; q < 3; ++q) {
                const int a = (q + 1) % 3, b = (q + 2) % 3;
                std::set<std::pair<int, int>> P;
                std::map<int, std::set<std::pair<int, int>>> Q;
                for (const W &w : S) {
                    const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                                w[static_cast<std::size_t>(b)]};
                    P.insert(y);
                    Q[w[static_cast<std::size_t>(q)]].insert(y);
                }
                std::map<int, ll> rl, cl;
                for (const auto &y : P) {
                    ++rl[y.first];
                    ++cl[y.second];
                }
                const ll ell = std::max(
                    std::accumulate(rl.begin(), rl.end(), 0LL,
                                    [](ll acc, const auto &kv) {
                                        return std::max(acc, kv.second);
                                    }),
                    std::accumulate(cl.begin(), cl.end(), 0LL,
                                    [](ll acc, const auto &kv) {
                                        return std::max(acc, kv.second);
                                    }));
                ll L = 0, sumD = 0, drop = CL(R), big = 0;
                for (const auto &kv : Q) {
                    const ll sz = static_cast<ll>(kv.second.size());
                    L += bdIn(P, kv.second);
                    sumD += rs2(kv.second) - sig2(sz);
                    drop -= CL(sz);
                    big = std::max(big, sz);
                }
                if (d == 0 || big > (1LL << (d - 1)))
                    continue;
                const ll delta = D - sumD;
                const double rho = static_cast<double>(ell * ell) /
                                   static_cast<double>(P.size());
                int bin = 0;
                for (double th = 2; th <= rho && bin < NB - 1; th *= 2)
                    ++bin;
                ++cn[bin];
                if (L > drop) {
                    if (delta <= 0) {
                        ++bad;
                        continue;
                    }
                    mc[bin] =
                        std::max(mc[bin], static_cast<double>(L - drop) /
                                              (static_cast<double>(delta) *
                                               static_cast<double>(delta)));
                    ml[bin] =
                        std::max(ml[bin], static_cast<double>(L - drop) /
                                              (static_cast<double>(delta) *
                                               static_cast<double>(ell)));
                }
            }
        }
        const char *nm[NB] = {"rho<2     ", "2-4      ", "4-8      ",
                              "8-16     ",  "16-32    ", ">=32     "};
        for (int i = 0; i < NB; ++i)
            printf(
                "%s count %8ld  max c(delta^2) %.3f  max c(delta*ell) %.3f\n",
                nm[i], cn[i], mc[i], ml[i]);
        printf("L>drop with delta<=0: %ld\n", bad);
        return 0;
    }
    if (mode3 == "sliceind") {
        // Induction on slices: Phi(S,q) = 2 drop + delta^2 - 2 L (>= 0 is the
        // case-A target with c = 1/2). Compare Phi before and after deleting
        // the smallest slice at coordinate q. Reports how often Phi decreases
        // and the worst decrease, and the min Phi seen. Usage: rd iters seed
        // sliceind
        auto phi = [&](const std::set<W> &S, int q, bool &caseA, ll &sz0) {
            const ll R = static_cast<ll>(S.size());
            const ll D = rootsum(S, 3) - sigma(3, R);
            ll d = 0;
            while ((1LL << d) < R)
                ++d;
            const int a = (q + 1) % 3, b = (q + 2) % 3;
            std::set<std::pair<int, int>> P;
            std::map<int, std::set<std::pair<int, int>>> Q;
            for (const W &w : S) {
                const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                            w[static_cast<std::size_t>(b)]};
                P.insert(y);
                Q[w[static_cast<std::size_t>(q)]].insert(y);
            }
            ll L = 0, sumD = 0, drop = CL(R), big = 0;
            sz0 = 1 << 30;
            for (const auto &kv : Q) {
                const ll sz = static_cast<ll>(kv.second.size());
                L += bdIn(P, kv.second);
                sumD += rs2(kv.second) - sig2(sz);
                drop -= CL(sz);
                big = std::max(big, sz);
                sz0 = std::min(sz0, sz);
            }
            caseA = d > 0 && big <= (1LL << (d - 1));
            const ll delta = D - sumD;
            return 2 * drop + delta * delta - 2 * L;
        };
        long n = 0, dec = 0;
        ll worst = 0, minPhi = 1LL << 40;
        for (int it = 0; it < iters; ++it) {
            std::set<W> S;
            const int gm = 3 + static_cast<int>(rng() % 5);
            const int N = 8 + static_cast<int>(rng() % 60);
            for (int i = 0; i < 6 * N && static_cast<int>(S.size()) < N; ++i)
                S.insert(
                    W{static_cast<int>(rng() % static_cast<unsigned>(gm)),
                      static_cast<int>(rng() % static_cast<unsigned>(gm)),
                      static_cast<int>(rng() % static_cast<unsigned>(gm))});
            for (int q = 0; q < 3; ++q) {
                bool ca = false, cb = false;
                ll s0 = 0, s1 = 0;
                const ll p0 = phi(S, q, ca, s0);
                if (!ca)
                    continue;
                minPhi = std::min(minPhi, p0);
                // delete the smallest slice
                std::map<int, int> cnt;
                for (const W &w : S)
                    ++cnt[w[static_cast<std::size_t>(q)]];
                int smallKey = -1;
                ll smallSz = 1 << 30;
                for (const auto &kv : cnt)
                    if (kv.second < smallSz) {
                        smallSz = kv.second;
                        smallKey = kv.first;
                    }
                if (cnt.size() < 3)
                    continue;
                std::set<W> T;
                for (const W &w : S)
                    if (w[static_cast<std::size_t>(q)] != smallKey)
                        T.insert(w);
                if (T.size() < 3)
                    continue;
                const ll p1 = phi(T, q, cb, s1);
                if (!cb)
                    continue;
                ++n;
                if (p0 < p1) {
                    ++dec;
                    worst = std::max(worst, p1 - p0);
                }
            }
        }
        printf("pairs %ld; Phi decreased (S worse than S minus smallest slice) "
               "in %ld; worst "
               "decrease %lld; min Phi over case-A coordinates %lld\n",
               n, dec, worst, minPhi);
        return 0;
    }
    if (mode3 == "planehole") {
        // Route 6: plane-hole decomposition. Checks (i) L <= H_a + H_b (holes
        // of the plane sections S_a, S_b), (ii) the 2D hole bound hole(T) <=
        // D^2/4 + sigma2 D/2 + sqrt|T| + 1/4, (iii) sum_b Delta(S_b) = E -
        // delta^(b), and measures how Da, Db compare with delta^(q) and sum
        // Delta_s. Usage: rd iters seed planehole
        long n = 0, badL = 0, badH = 0, badId = 0, dq0 = 0, dq0pos = 0;
        double maxDaRatio = 0;
        for (int it = 0; it < iters; ++it) {
            std::set<W> S;
            const int gm = 3 + static_cast<int>(rng() % 5);
            const int N = 6 + static_cast<int>(rng() % 70);
            for (int i = 0; i < 6 * N && static_cast<int>(S.size()) < N; ++i)
                S.insert(
                    W{static_cast<int>(rng() % static_cast<unsigned>(gm)),
                      static_cast<int>(rng() % static_cast<unsigned>(gm)),
                      static_cast<int>(rng() % static_cast<unsigned>(gm))});
            const ll R = static_cast<ll>(S.size());
            if (R < 4)
                continue;
            const ll U = rootsum(S, 3);
            const ll E = U - sigma(3, R);
            // plane data along coordinate c: sum of Delta(S_v), sum of holes,
            // sum sigma2(|S_v|)
            ll PD[3] = {0, 0, 0}, PH[3] = {0, 0, 0}, PS[3] = {0, 0, 0};
            ll PR[3] = {0, 0, 0};
            for (int c = 0; c < 3; ++c) {
                std::map<int, std::set<std::pair<int, int>>> pl;
                for (const W &w : S)
                    pl[w[static_cast<std::size_t>(c)]].insert(
                        {w[static_cast<std::size_t>((c + 1) % 3)],
                         w[static_cast<std::size_t>((c + 2) % 3)]});
                for (const auto &kv : pl) {
                    std::set<int> p1, p2;
                    for (const auto &y : kv.second) {
                        p1.insert(y.first);
                        p2.insert(y.second);
                    }
                    const ll m = static_cast<ll>(kv.second.size());
                    const ll u2 = static_cast<ll>(p1.size() + p2.size());
                    const ll dd = u2 - sig2(m);
                    const ll hole = static_cast<ll>(p1.size()) *
                                        static_cast<ll>(p2.size()) -
                                    m;
                    PD[c] += dd;
                    PH[c] += hole;
                    PS[c] += sig2(m);
                    // (ii): 4 hole <= D^2 + 2 sigma2 D + 4 sqrt(m) + 1
                    if (4.0 * static_cast<double>(hole) >
                        static_cast<double>(dd * dd + 2 * sig2(m) * dd) +
                            4.0 * std::sqrt(static_cast<double>(m)) + 1.0 +
                            1e-9)
                        ++badH;
                    PR[c] += m;
                }
                // (iii): E - delta^(c) = sum Delta(S_v), with delta^(c) =
                // |pi_hat_c S| + sum sigma2 - sigma3
                std::set<std::pair<int, int>> pc;
                std::transform(
                    S.begin(), S.end(), std::inserter(pc, pc.end()),
                    [c](const W &w) {
                        return std::pair<int, int>{
                            w[static_cast<std::size_t>((c + 1) % 3)],
                            w[static_cast<std::size_t>((c + 2) % 3)]};
                    });
                const ll deltaC =
                    static_cast<ll>(pc.size()) + PS[c] - sigma(3, R);
                if (E - deltaC != PD[c])
                    ++badId;
            }
            ll d = 0;
            while ((1LL << d) < R)
                ++d;
            for (int q = 0; q < 3; ++q) {
                const int a = (q + 1) % 3, b = (q + 2) % 3;
                std::set<std::pair<int, int>> P;
                std::map<int, std::set<std::pair<int, int>>> Q;
                for (const W &w : S) {
                    const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                                w[static_cast<std::size_t>(b)]};
                    P.insert(y);
                    Q[w[static_cast<std::size_t>(q)]].insert(y);
                }
                ll L = 0, SD = 0, drop = CL(R), big = 0;
                for (const auto &kv : Q) {
                    const ll sz = static_cast<ll>(kv.second.size());
                    L += bdIn(P, kv.second);
                    SD += rs2(kv.second) - sig2(sz);
                    drop -= CL(sz);
                    big = std::max(big, sz);
                }
                if (d == 0 || big > (1LL << (d - 1)))
                    continue;
                ++n;
                if (L > PH[a] + PH[b])
                    ++badL;
                const ll dq = E - SD;
                const ll Dab = std::max(PD[a], PD[b]);
                if (dq == 0) {
                    ++dq0;
                    if (Dab > 0)
                        ++dq0pos;
                } else
                    maxDaRatio =
                        std::max(maxDaRatio, static_cast<double>(Dab) /
                                                 static_cast<double>(dq));
            }
        }
        printf("case-A coords %ld; (i) L>Ha+Hb: %ld; (ii) hole bound bad: %ld; "
               "(iii) identity bad: %ld\n",
               n, badL, badH, badId);
        printf("delta^(q)=0 coords: %ld, of which max(Da,Db)>0: %ld; max "
               "max(Da,Db)/delta^(q) = %.3f\n",
               dq0, dq0pos, maxDaRatio);
        return 0;
    }
    if (mode3 == "avgq") {
        // Route 7: coordinate averaging. For each set compare sum_q L_q with
        // sum_q drop_q + c sum_q B_q (B_q = E^2 - sum_s Delta(Q_s)^2, all three
        // coordinates, case A or B). Usage: rd iters seed avgq
        double worst = 0, worstB = 0;
        long n = 0, zeroBad = 0;
        for (int it = 0; it < iters; ++it) {
            std::set<W> S;
            const int fam = static_cast<int>(rng() % 3);
            if (fam == 0) {
                const int gm = 3 + static_cast<int>(rng() % 5);
                const int N = 6 + static_cast<int>(rng() % 70);
                for (int i = 0; i < 6 * N && static_cast<int>(S.size()) < N;
                     ++i)
                    S.insert(
                        W{static_cast<int>(rng() % static_cast<unsigned>(gm)),
                          static_cast<int>(rng() % static_cast<unsigned>(gm)),
                          static_cast<int>(rng() % static_cast<unsigned>(gm))});
            } else if (fam == 1) {
                const int mm1 = 2 + static_cast<int>(rng() % 9),
                          mm2 = 2 + static_cast<int>(rng() % 9);
                const int bb = 2 + static_cast<int>(rng() % 9);
                const int dens = 25 * (1 + static_cast<int>(rng() % 4));
                for (int s = 0; s < bb; ++s)
                    for (int x = 0; x < mm1; ++x)
                        for (int y = 0; y < mm2; ++y)
                            if (dens == 100 ||
                                static_cast<int>(rng() % 100) < dens)
                                S.insert(W{x, y, s});
            } else {
                const int cs = 2 + static_cast<int>(rng() % 5);
                for (int x = 0; x < cs; ++x)
                    for (int y = 0; y < cs; ++y)
                        for (int z = 0; z < cs; ++z)
                            S.insert(W{x, y, z});
                const int r =
                    static_cast<int>(rng() % static_cast<unsigned>(2 * cs + 1));
                for (int j = 0; j < r; ++j)
                    S.insert(
                        W{static_cast<int>(rng() % static_cast<unsigned>(cs)),
                          static_cast<int>(rng() % static_cast<unsigned>(cs)),
                          cs + j});
            }
            const ll R = static_cast<ll>(S.size());
            if (R < 4 || R > 400)
                continue;
            const ll E = rootsum(S, 3) - sigma(3, R);
            ll sumL = 0, sumDrop = 0, sumB = 0;
            for (int q = 0; q < 3; ++q) {
                const int a = (q + 1) % 3, b = (q + 2) % 3;
                std::set<std::pair<int, int>> P;
                std::map<int, std::set<std::pair<int, int>>> Q;
                for (const W &w : S) {
                    const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                                w[static_cast<std::size_t>(b)]};
                    P.insert(y);
                    Q[w[static_cast<std::size_t>(q)]].insert(y);
                }
                ll L = 0, SD = 0, SD2 = 0, drop = CL(R);
                for (const auto &kv : Q) {
                    const ll sz = static_cast<ll>(kv.second.size());
                    L += bdIn(P, kv.second);
                    const ll dd = rs2(kv.second) - sig2(sz);
                    SD += dd;
                    SD2 += dd * dd;
                    drop -= CL(sz);
                }
                (void)SD;
                sumL += L;
                sumDrop += drop;
                sumB += E * E - SD2;
            }
            ++n;
            if (sumL > sumDrop) {
                if (sumB <= 0)
                    ++zeroBad;
                else
                    worst =
                        std::max(worst, static_cast<double>(sumL - sumDrop) /
                                            static_cast<double>(sumB));
            }
            worstB = std::max(worstB, 0.0);
        }
        printf("sets %ld; sum L > sum drop with sum B <= 0: %ld; max "
               "(sumL-sumDrop)+/sumB = %.3f\n",
               n, zeroBad, worst);
        return 0;
    }
    if (mode3 == "dall") {
        // Enumerate subsets of [g]^3 (<= maxsz points) with delta^(c) = 0 for
        // all three coordinates c; print (R, E = Delta(S), sum L, sum drop)
        // profiles and count those with E > 0. Usage: rd 0 0 dall maxsz g
        const int maxsz = argc > 4 ? atoi(argv[4]) : 8;
        const int g = argc > 5 ? atoi(argv[5]) : 3;
        const int cells = g * g * g;
        std::map<std::string, long> prof;
        long sets = 0, allz = 0, posE = 0;
        std::vector<int> cur;
        auto eval = [&]() {
            std::set<W> S;
            std::transform(
                cur.begin(), cur.end(), std::inserter(S, S.end()),
                [g](int c) { return W{c / (g * g), (c / g) % g, c % g}; });
            const ll R = static_cast<ll>(S.size());
            if (R < 3)
                return;
            ++sets;
            const ll E = rootsum(S, 3) - sigma(3, R);
            ll sumL = 0, sumDrop = 0;
            bool all0 = true;
            for (int q = 0; q < 3 && all0; ++q) {
                const int a = (q + 1) % 3, b = (q + 2) % 3;
                std::set<std::pair<int, int>> P;
                std::map<int, std::set<std::pair<int, int>>> Q;
                for (const W &w : S) {
                    const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                                w[static_cast<std::size_t>(b)]};
                    P.insert(y);
                    Q[w[static_cast<std::size_t>(q)]].insert(y);
                }
                ll sS = 0, drop = CL(R), L = 0;
                for (const auto &kv : Q) {
                    const ll sz = static_cast<ll>(kv.second.size());
                    sS += sig2(sz);
                    drop -= CL(sz);
                    L += bdIn(P, kv.second);
                }
                if (static_cast<ll>(P.size()) + sS - sigma(3, R) != 0)
                    all0 = false;
                sumL += L;
                sumDrop += drop;
            }
            if (!all0)
                return;
            ++allz;
            if (E > 0)
                ++posE;
            std::string key = "R=" + std::to_string(R) +
                              " E=" + std::to_string(E) +
                              " sumL=" + std::to_string(sumL) +
                              " sumDrop=" + std::to_string(sumDrop) +
                              (sumL > sumDrop ? " VIOLATES" : "");
            ++prof[key];
        };
        std::function<void(int)> rec = [&](int from) {
            eval();
            if (static_cast<int>(cur.size()) == maxsz)
                return;
            for (int c = from; c < cells; ++c) {
                cur.push_back(c);
                rec(c + 1);
                cur.pop_back();
            }
        };
        rec(0);
        for (const auto &kv : prof)
            printf("%6ld x  %s\n", kv.second, kv.first.c_str());
        printf("sets %ld; all three delta=0: %ld; of which E>0: %ld\n", sets,
               allz, posE);
        return 0;
    }
    if (mode3 == "lemS") {
        // Lemma S test: E = Delta(S) <= C sum_c delta^(c) + C'. Reports max
        // E/(sum delta^(c)) (sum > 0), max E when the sum is 0, and the largest
        // E - 2 sum delta seen.
        double maxRatio = 0;
        ll maxE0 = 0, maxExcess = -(1LL << 40), bestR = 1LL << 40;
        long n = 0, holderBad = 0;
        for (int it = 0; it < iters; ++it) {
            std::set<W> S;
            const int fam = static_cast<int>(rng() % 5);
            if (fam == 0) {
                const int gm = 3 + static_cast<int>(rng() % 5);
                const int N = 6 + static_cast<int>(rng() % 70);
                for (int i = 0; i < 6 * N && static_cast<int>(S.size()) < N;
                     ++i)
                    S.insert(
                        W{static_cast<int>(rng() % static_cast<unsigned>(gm)),
                          static_cast<int>(rng() % static_cast<unsigned>(gm)),
                          static_cast<int>(rng() % static_cast<unsigned>(gm))});
            } else if (fam == 1) {
                const int a = 1 + static_cast<int>(rng() % 6),
                          b = 1 + static_cast<int>(rng() % 6),
                          c = 1 + static_cast<int>(rng() % 6);
                for (int x = 0; x < a; ++x)
                    for (int y = 0; y < b; ++y)
                        for (int z = 0; z < c; ++z)
                            if (rng() % 10 != 0)
                                S.insert(W{x, y, z});
            } else if (fam == 2) {
                const int cs = 2 + static_cast<int>(rng() % 5);
                for (int x = 0; x < cs; ++x)
                    for (int y = 0; y < cs; ++y)
                        for (int z = 0; z < cs; ++z)
                            S.insert(W{x, y, z});
                const int r =
                    static_cast<int>(rng() % static_cast<unsigned>(3 * cs + 1));
                for (int j = 0; j < r; ++j)
                    S.insert(W{
                        static_cast<int>(rng() % static_cast<unsigned>(cs + 1)),
                        static_cast<int>(rng() % static_cast<unsigned>(cs + 1)),
                        static_cast<int>(rng() %
                                         static_cast<unsigned>(cs + 1))});
            } else if (fam == 3) {
                const int m = 2 + static_cast<int>(rng() % 7);
                const int sh =
                    static_cast<int>(rng() % static_cast<unsigned>(m));
                for (int x = 0; x < m; ++x)
                    for (int y = 0; y < m; ++y)
                        S.insert(W{x, y, (x + y + sh) % m});
            } else {
                const int l = 2 + static_cast<int>(rng() % 12);
                for (int x = 0; x < l; ++x)
                    S.insert(W{x, 0, 0});
                const int c = 1 + static_cast<int>(rng() % 8);
                for (int j = 1; j <= c; ++j)
                    S.insert(
                        W{static_cast<int>(rng() % static_cast<unsigned>(l)),
                          static_cast<int>(rng() % 3), j});
            }
            const ll R = static_cast<ll>(S.size());
            if (R < 3 || R > 400)
                continue;
            const ll E = rootsum(S, 3) - sigma(3, R);
            ll sumDelta = 0;
            for (int c = 0; c < 3; ++c) {
                std::map<int, std::set<std::pair<int, int>>> pl;
                std::set<std::pair<int, int>> pc;
                for (const W &w : S) {
                    const std::pair<int, int> y{
                        w[static_cast<std::size_t>((c + 1) % 3)],
                        w[static_cast<std::size_t>((c + 2) % 3)]};
                    pl[w[static_cast<std::size_t>(c)]].insert(y);
                    pc.insert(y);
                }
                const ll ss = std::accumulate(
                    pl.begin(), pl.end(), 0LL, [](ll acc, const auto &kv) {
                        return acc + sig2(static_cast<ll>(kv.second.size()));
                    });
                sumDelta += static_cast<ll>(pc.size()) + ss - sigma(3, R);
            }
            ++n;
            {
                // Theorem H: sum_c delta^(c) >= E - 2 (sigma_3(R) - 3 R^(2/3))
                const double g3 =
                    2.0 * (static_cast<double>(sigma(3, R)) -
                           3.0 * std::pow(static_cast<double>(R), 2.0 / 3.0));
                if (static_cast<double>(sumDelta) <
                    static_cast<double>(E) - g3 - 1e-9)
                    ++holderBad;
            }
            if (E - 2 * sumDelta >= 1 && static_cast<ll>(S.size()) < bestR) {
                bestR = static_cast<ll>(S.size());
                printf("tight example R=%lld E=%lld sum delta=%lld:", R, E,
                       sumDelta);
                for (const W &w : S)
                    printf(" (%d,%d,%d)", w[0], w[1], w[2]);
                printf("\n");
            }
            maxExcess = std::max(maxExcess, E - 2 * sumDelta);
            if (sumDelta > 0)
                maxRatio =
                    std::max(maxRatio, static_cast<double>(E) /
                                           static_cast<double>(sumDelta));
            else
                maxE0 = std::max(maxE0, E);
        }
        printf(
            "sets %ld; max E/(sum delta) = %.3f; max E when sum delta = 0: "
            "%lld; max (E - 2 sum delta) = %lld; Theorem H violations: %ld\n",
            n, maxRatio, maxE0, maxExcess, holderBad);
        return 0;
    }
    if (mode3 == "g3scan") {
        // g3(R) = 2 (sigma_3(R) - 3 R^(2/3)): max of g3/R^(1/3) and of g3 over
        // R <= N, and the smallest R0 such that g3(R) <= c1 R^(1/3) + c2 for
        // the printed (c1, c2). Usage: rd 0 0 g3scan N
        const ll N = argc > 4 ? atoll(argv[4]) : 3000;
        double mr = 0, mg = 0;
        ll rmr = 0;
        for (ll R = 2; R <= N; ++R) {
            const double g3 =
                2.0 * (static_cast<double>(sigma(3, R)) -
                       3.0 * std::pow(static_cast<double>(R), 2.0 / 3.0));
            const double r = g3 / std::cbrt(static_cast<double>(R));
            if (r > mr) {
                mr = r;
                rmr = R;
            }
            mg = std::max(mg, g3);
        }
        printf("R<=%lld: max g3/R^(1/3) = %.3f (at R=%lld); max g3 = %.3f\n", N,
               mr, rmr, mg);
        return 0;
    }
    if (mode3 == "closure") {
        // Sufficient-condition scan for the all-case-A averaged inequality
        // (route 7):
        //  (a) 2 hole0(m) <= (2/3) m for all m <= N, hole0(m) =
        //  floor(sigma2(m)^2/4) - m; (b) for each R: Emax = largest integer E <
        //  2 g3(R); M* = largest M with M + 2R/sqrt(M) <=
        //      sigma3(R) + Emax; the residual regime closes iff 3
        //      (sigma2(M*)+1/2) Emax + 1.5 Emax^2 <= R.
        // Reports the largest failing R <= N and how many R fail. Usage: rd 0 0
        // closure N
        const ll N = argc > 4 ? atoll(argv[4]) : 100000;
        ll bad1 = 0;
        for (ll m = 1; m <= N; ++m) {
            const ll s = sig2(m);
            const ll h = (s * s) / 4 - m;
            if (3 * h > m)
                ++bad1;
        }
        ll fails = 0, lastFail = 0;
        for (ll R = 3; R <= N; ++R) {
            const double g3 =
                2.0 * (static_cast<double>(sigma(3, R)) -
                       3.0 * std::pow(static_cast<double>(R), 2.0 / 3.0));
            ll Emax = static_cast<ll>(std::ceil(2.0 * g3)) - 1;
            if (2.0 * g3 <= 0.0 || Emax < 0)
                continue;
            Emax = std::max<ll>(Emax, 0);
            const double target = static_cast<double>(sigma(3, R) + Emax);
            // largest M with M + 2R/sqrt(M) <= target, M >= R^(2/3): bisection
            // on [R^(2/3), R]
            double lo = std::pow(static_cast<double>(R), 2.0 / 3.0),
                   hi = static_cast<double>(R);
            for (int it = 0; it < 60; ++it) {
                const double mid = 0.5 * (lo + hi);
                if (mid + 2.0 * static_cast<double>(R) / std::sqrt(mid) <=
                    target)
                    lo = mid;
                else
                    hi = mid;
            }
            const double Mstar = lo;
            const double sM = std::ceil(2.0 * std::sqrt(Mstar));
            const double lhs =
                3.0 * (sM + 0.5) * static_cast<double>(Emax) +
                1.5 * static_cast<double>(Emax) * static_cast<double>(Emax);
            if (lhs > static_cast<double>(R)) {
                ++fails;
                lastFail = R;
            }
        }
        printf("(a) violations of 3 hole0(m) <= m for m <= %lld: %lld\n", N,
               bad1);

        // (c)/(d): residual regime refined by sum delta. Sum delta >= max(0, E
        // - g3), B >= E sum delta.
        //  (d) sum delta = 0 forces E <= g3: closes iff 3 (sigma2(M*)+1/2) E
        //  + 1.5 E^2 <= R at E = floor(g3). (c) sum delta >= 1: needed c = max
        //  over E in [1, 2g3) of the deficit / (E max(1, E - g3)).
        ll failZero = 0, lastFailZero = 0;
        double cmax = 0;
        ll cmaxR = 0;
        auto Mstar = [&](ll R, ll E) {
            const double target = static_cast<double>(sigma(3, R) + E);
            double lo = std::pow(static_cast<double>(R), 2.0 / 3.0),
                   hi = static_cast<double>(R);
            for (int it = 0; it < 60; ++it) {
                const double mid = 0.5 * (lo + hi);
                if (mid + 2.0 * static_cast<double>(R) / std::sqrt(mid) <=
                    target)
                    lo = mid;
                else
                    hi = mid;
            }
            return lo;
        };
        for (ll R = 3; R <= std::min<ll>(N, 20000); ++R) {
            const double g3 =
                2.0 * (static_cast<double>(sigma(3, R)) -
                       3.0 * std::pow(static_cast<double>(R), 2.0 / 3.0));
            const ll Ez = static_cast<ll>(std::floor(g3 + 1e-9));
            if (Ez >= 1) {
                const double sM = std::ceil(2.0 * std::sqrt(Mstar(R, Ez)));
                const double lhs =
                    3.0 * (sM + 0.5) * static_cast<double>(Ez) +
                    1.5 * static_cast<double>(Ez) * static_cast<double>(Ez);
                if (lhs > static_cast<double>(R)) {
                    ++failZero;
                    lastFailZero = R;
                }
            }
            const ll Ehi = static_cast<ll>(std::ceil(2.0 * g3)) - 1;
            for (ll E = 1; E <= Ehi; ++E) {
                const double sM = std::ceil(2.0 * std::sqrt(Mstar(R, E)));
                const double lhs =
                    3.0 * (sM + 0.5) * static_cast<double>(E) +
                    1.5 * static_cast<double>(E) * static_cast<double>(E) -
                    static_cast<double>(R);
                if (lhs <= 0)
                    continue;
                const double den = static_cast<double>(E) *
                                   std::max(1.0, static_cast<double>(E) - g3);
                if (lhs / den > cmax) {
                    cmax = lhs / den;
                    cmaxR = R;
                }
            }
        }
        printf("(d) sum delta = 0 residual (E <= g3) not closed for %lld "
               "values of R <= 20000; largest = %lld\n",
               failZero, lastFailZero);
        printf("(c) sum delta >= 1 residual: needed c (for R <= 20000) = %.1f "
               "at R = %lld\n",
               cmax, cmaxR);
        printf("(b) R in [3,%lld] where the residual regime is NOT closed: "
               "%lld; largest such R = %lld\n",
               N, fails, lastFail);
        return 0;
    }
    if (mode3 == "rigid") {
        // Climb for rigid sets (all three delta^(c) = 0) with large E =
        // Delta(S): maximize E - 4 sum delta over sets in [g]^3, started from
        // boxes with a few holes/extras. Reports the best E with sum delta = 0
        // and the best score. Usage: rd iters seed rigid g restarts
        const int g = argc > 4 ? atoi(argv[4]) : 5;
        const int restarts = argc > 5 ? atoi(argv[5]) : 10;
        auto score = [&](const std::set<W> &S, ll &Eout, ll &sdOut) {
            const ll R = static_cast<ll>(S.size());
            const ll E = rootsum(S, 3) - sigma(3, R);
            ll sd = 0;
            for (int c = 0; c < 3; ++c) {
                std::map<int, ll> cnt;
                std::set<std::pair<int, int>> pc;
                for (const W &w : S) {
                    ++cnt[w[static_cast<std::size_t>(c)]];
                    pc.insert({w[static_cast<std::size_t>((c + 1) % 3)],
                               w[static_cast<std::size_t>((c + 2) % 3)]});
                }
                const ll ss = std::accumulate(cnt.begin(), cnt.end(), 0LL,
                                              [](ll acc, const auto &kv) {
                                                  return acc + sig2(kv.second);
                                              });
                sd += static_cast<ll>(pc.size()) + ss - sigma(3, R);
            }
            Eout = E;
            sdOut = sd;
            return E - 4 * sd;
        };
        ll bestE0 = 0, bestScore = -(1LL << 40);
        for (int rs = 0; rs < restarts; ++rs) {
            const int a = 2 + static_cast<int>(rng() %
                                               static_cast<unsigned>(g - 1)),
                      b = 2 + static_cast<int>(rng() %
                                               static_cast<unsigned>(g - 1)),
                      c = 2 + static_cast<int>(rng() %
                                               static_cast<unsigned>(g - 1));
            std::set<W> S;
            for (int x = 0; x < a; ++x)
                for (int y = 0; y < b; ++y)
                    for (int z = 0; z < c; ++z)
                        S.insert(W{x, y, z});
            ll E = 0, sd = 0;
            ll cur = score(S, E, sd);
            for (int it = 0; it < iters; ++it) {
                auto T = S;
                const int mv = static_cast<int>(rng() % 3);
                if (mv != 1 && T.size() > 6)
                    T.erase(std::next(T.begin(),
                                      static_cast<long>(rng() % T.size())));
                if (mv != 0)
                    T.insert(
                        W{static_cast<int>(rng() % static_cast<unsigned>(g)),
                          static_cast<int>(rng() % static_cast<unsigned>(g)),
                          static_cast<int>(rng() % static_cast<unsigned>(g))});
                ll E2 = 0, sd2 = 0;
                const ll v = score(T, E2, sd2);
                if (v >= cur || rng() % 60 == 0) {
                    S = T;
                    cur = v;
                    if (sd2 == 0 && E2 > bestE0)
                        bestE0 = E2;
                    bestScore = std::max(bestScore, v);
                }
            }
        }
        printf("best E with sum delta = 0: %lld ; best score E - 4 sum delta = "
               "%lld\n",
               bestE0, bestScore);
        return 0;
    }
    if (mode3 == "casea") {
        // Case-A coordinates (all slices <= 2^(d-1)); cube-like P: slices are
        // random subsets of a box [m1]x[m2] (coordinate 2 = slice index
        // 0..b-1). Per-coordinate max c.
        double worst = -1;
        std::set<W> wS;
        for (int it = 0; it < iters; ++it) {
            const int m1 = 2 + static_cast<int>(rng() % 6),
                      m2 = 2 + static_cast<int>(rng() % 6);
            const int b = 2 + static_cast<int>(rng() % 6);
            std::set<W> S;
            const double dens =
                0.2 + 0.8 * static_cast<double>(rng() % 100) / 100.0;
            for (int s = 0; s < b; ++s) {
                const double dd = (rng() % 3 == 0) ? 1.0 : dens;
                for (int x = 0; x < m1; ++x)
                    for (int y = 0; y < m2; ++y)
                        if (static_cast<double>(rng() % 1000) / 1000.0 < dd)
                            S.insert(W{x, y, s});
            }
            if (S.size() < 3 || S.size() > 150)
                continue;
            const double v = caseNeed(S, false);
            if (v > worst) {
                worst = v;
                wS = S;
            }
        }
        printf("case-A coordinates: max c = %.3f (|S|=%zu)\n", worst,
               wS.size());
        return 0;
    }
    if (mode3 == "capin") {
        const int N = argc > 4 ? atoi(argv[4]) : 16;
        const int gm = argc > 5 && atoi(argv[5]) > 1 ? atoi(argv[5]) : 4;
        auto rw = [&] {
            W w(3, 0);
            for (int k = 0; k < 3; ++k)
                w[static_cast<std::size_t>(k)] =
                    static_cast<int>(rng() % static_cast<unsigned>(gm));
            return w;
        };
        std::set<W> S;
        while (static_cast<int>(S.size()) < N)
            S.insert(rw());
        double cur = caseNeed(S, false), best = cur;
        for (int it = 0; it < iters; ++it) {
            auto T = S;
            T.erase(std::next(T.begin(), static_cast<long>(rng() % T.size())));
            T.insert(rw());
            if (static_cast<int>(T.size()) != N)
                continue;
            const double v = caseNeed(T, false);
            if (v >= cur || rng() % 40 == 0) {
                S = T;
                cur = v;
                best = std::max(best, v);
            }
        }
        printf("capin N=%d: max case-A c = %.3f\n", N, best);
        return 0;
    }
    if (mode3 == "cbpin") {
        const int N = argc > 4 ? atoi(argv[4]) : 16;
        auto rw = [&] {
            W w(3, 0);
            const int ch = 1 + static_cast<int>(rng() % 2);
            for (int k = 0; k < ch; ++k)
                w[rng() % 3] = static_cast<int>(rng() % 12);
            return w;
        };
        std::set<W> S;
        S.insert(W(3, 0));
        for (int i = 0; static_cast<int>(S.size()) < N; ++i) {
            W w(3, 0);
            w[static_cast<std::size_t>(i % 3)] = 1 + i / 3;
            S.insert(w);
        }
        double cur = caseBNeed(S), best = cur;
        for (int it = 0; it < iters; ++it) {
            auto T = S;
            T.erase(std::next(T.begin(), static_cast<long>(rng() % T.size())));
            T.insert(rw());
            if (static_cast<int>(T.size()) != N)
                continue;
            const double v = caseBNeed(T);
            if (v >= cur || rng() % 40 == 0) {
                S = T;
                cur = v;
                best = std::max(best, v);
            }
        }
        printf("cbpin N=%d: max case-B c = %.3f\n", N, best);
        return 0;
    }
    if (mode3 == "pin") {
        // swap-only climb at fixed size N (argv[4]) maximizing the best-coord c
        const int N = argc > 4 ? atoi(argv[4]) : 16;
        auto rw = [&] {
            W w(3, 0);
            const int ch = 1 + static_cast<int>(rng() % 2);
            for (int k = 0; k < ch; ++k)
                w[rng() % 3] = static_cast<int>(rng() % 12);
            return w;
        };
        std::set<W> S;
        S.insert(W(3, 0));
        for (int i = 0; static_cast<int>(S.size()) < N; ++i) {
            W w(3, 0);
            w[static_cast<std::size_t>(i % 3)] = 1 + i / 3;
            S.insert(w);
        }
        double cur = evalSet(S).need, best = cur;
        for (int it = 0; it < iters; ++it) {
            auto T = S;
            T.erase(std::next(T.begin(), static_cast<long>(rng() % T.size())));
            T.insert(rw());
            if (static_cast<int>(T.size()) != N)
                continue;
            const double v = evalSet(T).need;
            if (v >= cur || rng() % 40 == 0) {
                S = T;
                cur = v;
                best = std::max(best, v);
            }
        }
        printf("pin N=%d: best best-coord c = %.3f\n", N, best);
        return 0;
    }
    double worst = 0;
    std::set<W> wS;
    for (int it = 0; it < iters; ++it) {
        std::set<W> S;
        const int sz = 3 + static_cast<int>(rng() % 40);
        const int sym = 2 + static_cast<int>(rng() % 8);
        const int mode = static_cast<int>(rng() % 3);
        for (int i = 0; i < sz; ++i) {
            W w(3, 0);
            for (int j = 0; j < 3; ++j)
                w[static_cast<std::size_t>(j)] =
                    static_cast<int>(rng() % static_cast<unsigned>(sym));
            if (mode >= 1) {
                W c(3, 0);
                const int ch =
                    1 + static_cast<int>(rng() % (mode == 1 ? 1 : 2));
                for (int k = 0; k < ch; ++k)
                    c[rng() % 3] =
                        static_cast<int>(rng() % static_cast<unsigned>(sym));
                w = c;
            }
            S.insert(w);
        }
        if (S.size() < 3)
            continue;
        const Out o = evalSet(S);
        if (o.need > worst) {
            worst = o.need;
            wS = S;
        }
    }
    printf("max over sets of best-coord c in L<=drop+c(d^2+2 d sumD): %.3f "
           "(|S|=%zu)\n",
           worst, wS.size());
    return 0;
}

// K>=3 heavy-slice lemma probe. For each set S and coordinate q with
// d = ceil(log2 R): case A = all slices <= 2^(d-1) (CL-drop >= R); case B =
// some slice > 2^(d-1). Reports, over random and heavy-biased sets, the worst
// C' needed at the BEST coordinate (min over q) split by whether a case-A
// coordinate exists, plus max L_light/drop_light in case B.
// Usage: lq_heavy_probe K SYM ITERS SEED
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <map>
#include <numeric>
#include <random>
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
static std::vector<std::set<W>> sliceSets(const std::set<W> &S, int q,
                                          std::set<W> &Pset) {
    std::map<int, std::set<W>> m;
    for (const W &w : S) {
        W x = w;
        const int s = x[q];
        x.erase(x.begin() + q);
        m[s].insert(x);
        Pset.insert(x);
    }
    std::vector<std::set<W>> out;
    std::transform(m.begin(), m.end(), std::back_inserter(out),
                   [](const auto &kv) { return kv.second; });
    return out;
}
static ll boundaryIn(const std::set<W> &Pset, const std::set<W> &Q, int k) {
    ll c = 0;
    for (const W &y : Pset) {
        if (Q.count(y))
            continue;
        bool adj = false;
        for (int p = 0; p < k && !adj; ++p) {
            for (const W &x : Q) {
                bool ok = true;
                for (int j = 0; j < k; ++j)
                    if (j != p && x[j] != y[j])
                        ok = false;
                if (ok) {
                    adj = true;
                    break;
                }
            }
        }
        if (adj)
            ++c;
    }
    return c;
}
struct Stat {
    bool hasA = false;
    double needBest = 1e18, needBestA = 1e18;
    double maxLightRatio = 0, needLast = 0;
    bool heavyOk = true;
};
static Stat probe(const std::set<W> &S, int K) {
    Stat st;
    const ll R = static_cast<ll>(S.size());
    const ll D = rootsum(S, K) - sigma(K, R);
    ll d = 0;
    while ((1LL << d) < R)
        ++d;
    for (int q = 0; q < K; ++q) {
        std::set<W> Pset;
        auto sl = sliceSets(S, q, Pset);
        ll mx = 0, sumCL = 0, sumD2 = 0, L = 0, drop_light = 0, Llight = 0;
        mx = std::accumulate(
            sl.begin(), sl.end(), mx, [](ll acc, const std::set<W> &Q) {
                return std::max(acc, static_cast<ll>(Q.size()));
            });
        for (const auto &Q : sl) {
            const ll a = static_cast<ll>(Q.size());
            const ll dq = rootsum(Q, K - 1) - sigma(K - 1, a);
            sumCL += CL(a);
            sumD2 += dq * dq;
            const ll bd = boundaryIn(Pset, Q, K - 1);
            L += bd;
            if (a == mx && (1LL << (d - 1)) < a) {
                if (bd > static_cast<ll>(Pset.size()) - a)
                    st.heavyOk = false;
            } else {
                Llight += bd;
                drop_light += CL(a) == 0 ? 0 : a * (d - (CL(a) / a));
            }
        }
        const bool A = mx <= (1LL << (d - 1));
        const ll base = 2 * (CL(R) - sumCL), den = D * D - sumD2;
        double need = 0;
        if (2 * L > base)
            need = den <= 0 ? 1e9
                            : static_cast<double>(2 * L - base) /
                                  static_cast<double>(den);
        if (q == K - 1)
            st.needLast = need;
        st.hasA = st.hasA || A;
        st.needBest = std::min(st.needBest, need);
        if (A)
            st.needBestA = std::min(st.needBestA, need);
        if (!A && drop_light > 0)
            st.maxLightRatio = std::max(
                st.maxLightRatio, static_cast<double>(Llight) / drop_light);
    }
    return st;
}
struct Fit {
    double mx[5] = {0, 0, 0, 0, 0};
    ll viol[5] = {0, 0, 0, 0, 0};
    ll rows = 0;
};
// Case-B rows: fit L_light <= c * denominator for candidate denominators.
static void fitRows(const std::set<W> &S, int K, Fit &f) {
    const ll R = static_cast<ll>(S.size());
    const ll D = rootsum(S, K) - sigma(K, R);
    ll d = 0;
    while ((1LL << d) < R)
        ++d;
    for (int q = 0; q < K; ++q) {
        std::set<W> Pset;
        auto sl = sliceSets(S, q, Pset);
        ll mx = 0, sumD = 0, Llight = 0, dropL = 0, D0 = 0;
        std::size_t hv = 0;
        for (std::size_t i = 0; i < sl.size(); ++i) {
            const ll a = static_cast<ll>(sl[i].size());
            sumD += rootsum(sl[i], K - 1) - sigma(K - 1, a);
            if (a > mx) {
                mx = a;
                hv = i;
            }
        }
        if (mx <= (1LL << (d - 1)))
            continue;
        const ll delta = D - sumD;
        for (std::size_t i = 0; i < sl.size(); ++i) {
            const ll a = static_cast<ll>(sl[i].size());
            if (i == hv) {
                D0 = rootsum(sl[i], K - 1) - sigma(K - 1, a);
                continue;
            }
            Llight += boundaryIn(Pset, sl[i], K - 1);
            ll lg = 0;
            while ((1LL << lg) < a)
                ++lg;
            dropL += a * (d - lg);
        }
        const ll den[5] = {dropL, dropL + delta, dropL + delta + delta * D0,
                           dropL + delta * delta + delta * D0,
                           dropL + delta * delta + delta * D0 + D0 * D0};
        ++f.rows;
        for (int c = 0; c < 5; ++c) {
            if (Llight == 0)
                continue;
            if (den[c] <= 0)
                ++f.viol[c];
            else
                f.mx[c] = std::max(f.mx[c], static_cast<double>(Llight) /
                                                static_cast<double>(den[c]));
        }
    }
}
int main(int argc, char **argv) {
    const int K = argc > 1 ? atoi(argv[1]) : 3;
    const int sym = argc > 2 ? atoi(argv[2]) : 4;
    const int iters = argc > 3 ? atoi(argv[3]) : 3000;
    std::mt19937 rng(argc > 4 ? static_cast<unsigned>(atoi(argv[4])) : 1u);
    if (argc > 5 && std::string(argv[5]) == "cube") {
        // P = box [m1]x..x[m_{K-1}] (heavy slice, symbol 0); light symbols
        // 1..T each carry a few random grid points. Last coordinate = symbol.
        double wBest = 0, wLast = 0;
        std::set<W> wBestS, wLastS;
        for (int it = 0; it < iters; ++it) {
            std::vector<int> side(static_cast<std::size_t>(K - 1));
            std::generate(side.begin(), side.end(), [&rng, sym]() {
                return 2 + static_cast<int>(rng() % static_cast<unsigned>(sym));
            });
            std::set<W> S;
            std::vector<int> idx(static_cast<std::size_t>(K - 1), 0);
            auto emit = [&](const W &y, int s) {
                W w = y;
                w.push_back(s);
                S.insert(w);
            };
            for (;;) {
                emit(idx, 0);
                std::size_t c = 0;
                while (c < idx.size() && ++idx[c] == side[c])
                    idx[c++] = 0;
                if (c == idx.size())
                    break;
            }
            const int T = 1 + static_cast<int>(rng() % 6);
            for (int s = 1; s <= T; ++s) {
                const int sz = 1 + static_cast<int>(rng() % 4);
                W base(static_cast<std::size_t>(K - 1));
                for (std::size_t j = 0; j < base.size(); ++j)
                    base[j] = static_cast<int>(rng() %
                                               static_cast<unsigned>(side[j]));
                for (int i = 0; i < sz; ++i) {
                    W y = base;
                    // spread along one random axis (a line) or random point
                    const std::size_t ax = rng() % y.size();
                    y[ax] = static_cast<int>(rng() %
                                             static_cast<unsigned>(side[ax]));
                    emit(y, s);
                }
            }
            if (S.size() > 400)
                continue;
            const Stat st = probe(S, K);
            if (st.needBest > wBest) {
                wBest = st.needBest;
                wBestS = S;
            }
            if (st.needLast > wLast) {
                wLast = st.needLast;
                wLastS = S;
            }
        }
        printf("cube K=%d: worst best-coord C' %.3f (|S|=%zu), worst "
               "heavy-coord C' %.3f (|S|=%zu)\n",
               K, wBest, wBestS.size(), wLast, wLastS.size());
        return 0;
    }
    if (argc > 5 && std::string(argv[5]) == "fitclimb") {
        // Climb the max ratio L_light/(drop+delta+delta*D0) over case-B rows.
        auto rw = [&] {
            W w(static_cast<std::size_t>(K), 0);
            const int ch = 1 + static_cast<int>(rng() % 3);
            for (int c = 0; c < ch; ++c)
                w[rng() % static_cast<unsigned>(K)] =
                    static_cast<int>(rng() % static_cast<unsigned>(sym));
            return w;
        };
        auto score = [&](const std::set<W> &T) {
            Fit f;
            fitRows(T, K, f);
            return f.viol[2] > 0 ? 1e9 : f.mx[2];
        };
        std::set<W> S;
        S.insert(W(static_cast<std::size_t>(K), 0));
        for (int j = 0; j < K; ++j)
            for (int s = 1; s <= 2; ++s) {
                W w(static_cast<std::size_t>(K), 0);
                w[static_cast<std::size_t>(j)] = s;
                S.insert(w);
            }
        double cur = score(S), best = cur;
        std::set<W> bestS = S;
        for (int it = 0; it < iters; ++it) {
            auto T = S;
            const unsigned r = rng() % 3;
            auto at = [&] {
                return std::next(T.begin(),
                                 static_cast<long>(rng() % T.size()));
            };
            if (r == 0 || T.size() < 4)
                T.insert(rw());
            else if (r == 1)
                T.erase(at());
            else {
                T.erase(at());
                T.insert(rw());
            }
            if (T.size() < 3 || T.size() > 80)
                continue;
            const double v = score(T);
            if (v >= cur || rng() % 40 == 0) {
                S = T;
                cur = v;
                if (v > best) {
                    best = v;
                    bestS = T;
                }
            }
        }
        printf(
            "fitclimb K=%d sym=%d: max L_light/(drop+d+d*D0) = %.3f, |S|=%zu\n",
            K, sym, best, bestS.size());
        for (const W &w : bestS) {
            for (int c : w)
                printf("%d ", c);
            printf("\n");
        }
        return 0;
    }
    if (argc > 5 && std::string(argv[5]) == "family2" && K == 3) {
        // Same family, R pinned to 2^k by choosing the singleton count s.
        // argv[2]=k (log2 R). Random l, c, light sizes/offsets.
        const int k = sym;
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
            Fit f;
            fitRows(S, K, f);
            if (f.viol[2] > 0 || f.mx[2] > worst) {
                worst = f.viol[2] > 0 ? 1e9 : f.mx[2];
                const Stat st = probe(S, K);
                printf("k=%d l=%d c=%d s=%d ratio %.3f | whole step: "
                       "best-coord C' %.3f, heavy-coord C' %.3f, caseA %d\n",
                       k, l, c, s, worst, st.needBest, st.needLast,
                       st.hasA ? 1 : 0);
            }
        }
        return 0;
    }
    if (argc > 5 && std::string(argv[5]) == "family" && K == 3) {
        // Heavy slice (middle coord 0): a row z=0 with l points x=0..l-1 plus s
        // isolated singletons (x=100+i, z=100+i). Light slices (middle coord
        // 1..c): m_i consecutive row points starting at offset o_i.
        double worst = 0;
        for (int l = sym; l <= sym; ++l)
            for (int s = iters; s <= iters + 22; ++s)
                for (int c = 1; c <= 4; ++c)
                    for (int it = 0; it < 60; ++it) {
                        std::set<W> S;
                        for (int x = 0; x < l; ++x)
                            S.insert(W{x, 0, 0});
                        for (int i = 0; i < s; ++i)
                            S.insert(W{100 + i, 0, 100 + i});
                        for (int j = 1; j <= c; ++j) {
                            const int m = 1 + static_cast<int>(rng() % 3);
                            const int o = static_cast<int>(rng() % l);
                            for (int i = 0; i < m && o + i < l; ++i)
                                S.insert(W{o + i, j, 0});
                        }
                        Fit f;
                        fitRows(S, K, f);
                        if (f.viol[2] > 0 || f.mx[2] > worst) {
                            worst = f.viol[2] > 0 ? 1e9 : f.mx[2];
                            printf("l=%d s=%d c=%d |S|=%zu ratio %.3f\n", l, s,
                                   c, S.size(), worst);
                        }
                    }
        return 0;
    }
    if (argc > 5 && std::string(argv[5]) == "fit") {
        Fit f;
        for (int it = 0; it < iters; ++it) {
            std::set<W> S;
            const int sz = 4 + static_cast<int>(rng() % 40);
            for (int i = 0; i < sz; ++i) {
                W w(static_cast<std::size_t>(K), 0);
                const int ch = 1 + static_cast<int>(rng() % 2);
                for (int c = 0; c < ch; ++c)
                    w[rng() % static_cast<unsigned>(K)] =
                        static_cast<int>(rng() % static_cast<unsigned>(sym));
                S.insert(w);
            }
            if (S.size() >= 3)
                fitRows(S, K, f);
        }
        printf("fit K=%d: %lld case-B rows. max L_light/den (violations when "
               "den<=0):\n",
               K, f.rows);
        const char *nm[5] = {"drop", "drop+d", "drop+d+d*D0", "drop+d^2+d*D0",
                             "drop+d^2+d*D0+D0^2"};
        for (int c = 0; c < 5; ++c)
            printf("  %-20s max %.3f viol %lld\n", nm[c], f.mx[c], f.viol[c]);
        return 0;
    }
    if (argc > 6 && std::string(argv[5]) == "pinclimb") {
        // Size-pinned hill-climb (swap moves only) from a star of N points,
        // over sets with no case-A coordinate. N = argv[6].
        const int N = atoi(argv[6]);
        auto rw = [&] {
            W w(static_cast<std::size_t>(K), 0);
            const int ch = 1 + static_cast<int>(rng() % 2);
            for (int c = 0; c < ch; ++c)
                w[rng() % static_cast<unsigned>(K)] =
                    static_cast<int>(rng() % static_cast<unsigned>(sym));
            return w;
        };
        std::set<W> S;
        S.insert(W(static_cast<std::size_t>(K), 0));
        for (int i = 0; static_cast<int>(S.size()) < N; ++i) {
            W w(static_cast<std::size_t>(K), 0);
            w[static_cast<std::size_t>(i % K)] = 1 + i / K;
            S.insert(w);
        }
        const bool any = argc > 7 && std::string(argv[7]) == "any";
        double cur = (!any && probe(S, K).hasA) ? -1 : probe(S, K).needBest,
               best = cur;
        std::set<W> bestS = S;
        for (int it = 0; it < iters; ++it) {
            auto T = S;
            T.erase(std::next(T.begin(), static_cast<long>(rng() % T.size())));
            T.insert(rw());
            if (static_cast<int>(T.size()) != N)
                continue;
            const Stat st = probe(T, K);
            if (st.hasA && !any)
                continue;
            if (st.needBest >= cur || rng() % 40 == 0) {
                S = T;
                cur = st.needBest;
                if (cur > best) {
                    best = cur;
                    bestS = T;
                }
            }
        }
        printf(
            "pinclimb K=%d N=%d any=%d: best whole-step best-coord C' = %.3f\n",
            K, N, any ? 1 : 0, best);
        for (const W &w : bestS) {
            for (int c : w)
                printf("%d ", c);
            printf("; ");
        }
        printf("\n");
        return 0;
    }
    if (argc > 5 && std::string(argv[5]) == "climb") {
        // Hill-climb the best-coordinate C' restricted to sets with NO case-A
        // coordinate (every coordinate has a slice > 2^(d-1)). Seeded by a
        // star.
        auto rw = [&] {
            W w(static_cast<std::size_t>(K), 0);
            const int ch = 1 + static_cast<int>(rng() % 2);
            for (int c = 0; c < ch; ++c)
                w[rng() % static_cast<unsigned>(K)] =
                    static_cast<int>(rng() % static_cast<unsigned>(sym));
            return w;
        };
        std::set<W> S;
        S.insert(W(static_cast<std::size_t>(K), 0));
        for (int j = 0; j < K; ++j)
            for (int s = 1; s <= 2; ++s) {
                W w(static_cast<std::size_t>(K), 0);
                w[static_cast<std::size_t>(j)] = s;
                S.insert(w);
            }
        double cur = -1, best = -1;
        std::set<W> bestS;
        for (int it = 0; it < iters; ++it) {
            auto T = S;
            const unsigned r = rng() % 3;
            auto at = [&] {
                return std::next(T.begin(),
                                 static_cast<long>(rng() % T.size()));
            };
            if (r == 0 || T.size() < 4)
                T.insert(rw());
            else if (r == 1)
                T.erase(at());
            else {
                T.erase(at());
                T.insert(rw());
            }
            if (T.size() < 3 || T.size() > 100)
                continue;
            const Stat st = probe(T, K);
            if (st.hasA)
                continue;
            if (st.needBest >= cur || rng() % 40 == 0) {
                S = T;
                cur = st.needBest;
                if (cur > best) {
                    best = cur;
                    bestS = T;
                }
            }
        }
        printf(
            "climb K=%d sym=%d: best no-case-A best-coord C' = %.3f, |S|=%zu\n",
            K, sym, best, bestS.size());
        for (const W &w : bestS) {
            for (int c : w)
                printf("%d ", c);
            printf("\n");
        }
        return 0;
    }
    double worst = 0, worstA = 0, worstNoA = 0, lr = 0;
    int nA = 0, nNoA = 0, badHeavy = 0;
    std::set<W> wS;
    for (int it = 0; it < iters; ++it) {
        std::set<W> S;
        const int sz = 3 + static_cast<int>(rng() % 40);
        const int mode = static_cast<int>(rng() % 4);
        // mode 1: heavy box in coordinate 0 (first symbol), extras random.
        for (int i = 0; i < sz; ++i) {
            W w(static_cast<std::size_t>(K));
            for (int j = 0; j < K; ++j)
                w[static_cast<std::size_t>(j)] =
                    static_cast<int>(rng() % static_cast<unsigned>(sym));
            if (mode == 1 && i < sz * 2 / 3)
                w[0] = 0;
            if (mode == 2 && i < sz / 2)
                w[1] = 0, w[0] = static_cast<int>(rng() % 2);
            if (mode == 3) {
                // star-like: mostly agree with center 0, change 1-2 coords
                for (int j = 0; j < K; ++j)
                    w[static_cast<std::size_t>(j)] = 0;
                const int ch = 1 + static_cast<int>(rng() % 2);
                for (int c = 0; c < ch; ++c)
                    w[rng() % static_cast<unsigned>(K)] =
                        static_cast<int>(rng() % static_cast<unsigned>(sym));
            }
            S.insert(w);
        }
        if (S.size() < 2)
            continue;
        const Stat st = probe(S, K);
        if (!st.heavyOk)
            ++badHeavy;
        if (st.hasA) {
            ++nA;
            worstA = std::max(worstA, st.needBestA);
        } else {
            ++nNoA;
            if (st.needBest > worstNoA) {
                worstNoA = st.needBest;
                wS = S;
            }
        }
        worst = std::max(worst, st.needBest);
        lr = std::max(lr, st.maxLightRatio);
    }
    printf("K=%d sym=%d: sets with case-A coord %d, without %d\n", K, sym, nA,
           nNoA);
    printf("worst best-coord C' overall %.3f | A-coord %.3f | no-A %.3f\n",
           worst, worstA, worstNoA);
    printf("heavy bound L_heavy<=|P|-a0 violations %d; max Llight/droplight "
           "%.3f\n",
           badHeavy, lr);
    printf("worst no-A set size %zu\n", wS.size());
    return 0;
}

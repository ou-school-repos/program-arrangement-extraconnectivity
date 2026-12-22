// Exact C_max(K,R): the largest cross-collision count among maximum-defect
// R-sets of A(K*R,K) (collisionMax at maxRealizedDefect).
//
// Generator (complete up to symmetry). Slicing by the last coordinate,
// D(S) = (R - |pool|) + sum D(slice_i), |pool| >= largest slice, D <= F_{K-1}.
// So D(S) = F_K(R) iff every slice lies in the largest one, every slice has
// maximum defect, and the slice sizes are an equality partition. Sets are
// deduplicated with nauty under symbol and position permutations.
//
// Build: g++ -O2 -std=c++17 -o cmax_exact src/cmax_exact.cpp -lnauty
// Usage: cmax_exact table K RMIN RMAX
//        cmax_exact joint K RMIN RMAX   (C_max by the joint recursion over one
//        shared projection P; checks it against the table)
//        cmax_exact bound K R LIMIT     (an upper bound for C_max(K,R) by the
//        joint formula; y_P(x) exact when C(|P|,x) <= LIMIT, else
//        min(C_max(K-1,x) + |P| - x, line count of lem:u-linecount); for
//        |P| > 58 only sizes are used)
//        cmax_exact trade K A            (for maximum-defect P of A points in
//        dimension K: the largest y_P(x) for each value of X(P))
//        cmax_exact dist K R LAYERS   (deficit counts by distance from the
//        maximum-defect sets)
//        cmax_exact near K R DMAX     (all sets of deficit 1 and 2, and their
//        distance in moves to a maximum-defect set, up to DMAX)
//        cmax_exact brute N K R      (all R-subsets of A(N,K); checks the
//        table)
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iterator>
#include <map>
#include <nauty/nauty.h>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

using std::vector;
using Pt = uint64_t; // 8 bits per position
using Set = vector<Pt>;

static inline int sym(Pt v, int p) { return (v >> (8 * p)) & 255; }
static inline Pt put(Pt v, int p, int s) {
    return (v & ~(Pt(255) << (8 * p))) | (Pt(s) << (8 * p));
}

static int defectOf(const Set &S, int K) {
    int d = (int)S.size() * K;
    vector<Pt> r(S.size());
    for (int p = 0; p < K; p++) {
        for (size_t i = 0; i < S.size(); i++)
            r[i] = put(S[i], p, 255);
        std::sort(r.begin(), r.end());
        d -= std::unique(r.begin(), r.end()) - r.begin();
    }
    return d;
}

// X = sum over external vertices w of (number of coordinates reaching w) - 1.
// Vertices using an unused symbol are reached through one coordinate only.
static long collisions(const Set &S, int K) {
    bool used[256] = {false};
    for (Pt v : S)
        for (int p = 0; p < K; p++)
            used[sym(v, p)] = true;
    std::unordered_map<Pt, unsigned> mask;
    Set sorted = S;
    std::sort(sorted.begin(), sorted.end());
    for (Pt v : S)
        for (int p = 0; p < K; p++)
            for (int s = 0; s < 255; s++) {
                if (!used[s])
                    continue;
                bool clash = false;
                for (int q = 0; q < K; q++)
                    clash |= sym(v, q) == s;
                if (clash)
                    continue;
                Pt w = put(v, p, s);
                if (!std::binary_search(sorted.begin(), sorted.end(), w))
                    mask[w] |= 1u << p;
            }
    long x = 0;
    for (auto &e : mask)
        x += __builtin_popcount(e.second) - 1;
    return x;
}

// Canonical key. If markLast, position K-1 is not interchangeable.
static std::string canon(const Set &S, int K, bool markLast) {
    int ids[256];
    std::fill(ids, ids + 256, -1);
    int ns = 0;
    for (Pt v : S)
        for (int p = 0; p < K; p++)
            if (ids[sym(v, p)] < 0)
                ids[sym(v, p)] = ns++;
    int R = S.size(), n = R + R * K + ns + K;
    int m = SETWORDSNEEDED(n);
    vector<graph> g((size_t)m * n, 0), cg((size_t)m * n, 0);
    int incBase = R, symBase = R + R * K, posBase = symBase + ns;
    for (int i = 0; i < R; i++)
        for (int p = 0; p < K; p++) {
            int inc = incBase + i * K + p;
            ADDONEEDGE(g.data(), inc, i, m);
            ADDONEEDGE(g.data(), inc, symBase + ids[sym(S[i], p)], m);
            ADDONEEDGE(g.data(), inc, posBase + p, m);
        }
    vector<int> lab(n), ptn(n, 1), orbits(n);
    for (int i = 0; i < n; i++)
        lab[i] = i;
    auto cut = [&](int end) { ptn[end - 1] = 0; };
    cut(R);
    cut(symBase);
    cut(posBase);
    if (markLast && K > 1)
        cut(n - 1);
    cut(n);
    static DEFAULTOPTIONS_GRAPH(options);
    options.getcanon = TRUE;
    options.defaultptn = FALSE;
    statsblk stats;
    densenauty(g.data(), lab.data(), ptn.data(), orbits.data(), &options,
               &stats, m, n, cg.data());
    std::string key(reinterpret_cast<const char *>(cg.data()),
                    cg.size() * sizeof(graph));
    key += char(R);
    key += char(ns);
    return key;
}

static constexpr int MAX_R = 127;
static long F[8][MAX_R + 1];
static void initF() {
    for (int K = 0; K < 7; K++) {
        const int N = MAX_R;
        // G[m][c]: best sum of F[K] over partitions of m into parts <= c
        static long G[MAX_R + 1][MAX_R + 1];
        for (int m = 0; m <= N; m++)
            for (int c = 0; c <= N; c++) {
                G[m][c] = m == 0 ? 0 : -1000000;
                for (int a = 1; a <= std::min(c, m); a++)
                    G[m][c] = std::max(G[m][c], F[K][a] + G[m - a][a]);
            }
        F[K + 1][0] = 0;
        for (int R = 1; R <= N; R++)
            for (int a = 1; a <= R; a++)
                F[K + 1][R] =
                    std::max(F[K + 1][R], F[K][a] + G[R - a][a] + R - a);
    }
}

static int symCount(const Set &S, int K) {
    int u = 0;
    for (Pt v : S)
        for (int p = 0; p < K; p++)
            u = std::max(u, sym(v, p) + 1);
    return u;
}

static void partitions(int K, long need, int left, int cap, vector<int> &cur,
                       vector<vector<int>> &out) {
    if (left == 0) {
        if (need == 0)
            out.push_back(cur);
        return;
    }
    for (int a = std::min(cap, left); a >= 1; a--) {
        cur.push_back(a);
        partitions(K, need - F[K][a], left - a, a, cur, out);
        cur.pop_back();
    }
}

static const size_t STATE_CAP = 3000000;

// All maximum-defect R-sets of dimension K up to symmetry.
static const vector<Set> &maxSets(int K, int R) {
    static std::map<std::pair<int, int>, vector<Set>> memo;
    auto it = memo.find({K, R});
    if (it != memo.end())
        return it->second;
    vector<Set> res;
    if (K == 1) {
        Set S;
        for (int i = 0; i < R; i++)
            S.push_back(i);
        res.push_back(S);
        return memo[{K, R}] = res;
    }
    std::set<std::string> seenFinal;
    for (int a1 = R; a1 >= 1; a1--) {
        vector<vector<int>> parts;
        vector<int> cur;
        partitions(K - 1, F[K][R] - (R - a1) - F[K - 1][a1], R - a1, a1, cur,
                   parts);
        if (parts.empty())
            continue;
        const vector<Set> &pools = maxSets(K - 1, a1);
        for (size_t qi = 0; qi < pools.size(); qi++) {
            const Set &Q = pools[qi];
            std::map<int, vector<Set>> subs; // maximum-defect subsets by size
            auto subsets = [&](int a) -> const vector<Set> & {
                auto f = subs.find(a);
                if (f != subs.end())
                    return f->second;
                vector<Set> &out = subs[a];
                vector<int> pick(a1, 0);
                std::fill(pick.end() - a, pick.end(), 1);
                do {
                    Set T;
                    for (int i = 0; i < a1; i++)
                        if (pick[i])
                            T.push_back(Q[i]);
                    if (defectOf(T, K - 1) == F[K - 1][a])
                        out.push_back(T);
                } while (std::next_permutation(pick.begin(), pick.end()));
                return out;
            };
            for (const auto &part : parts) {
                int s1 = symCount(Q, K - 1);
                struct State {
                    Set S;
                    vector<int> last;
                };
                State init;
                for (Pt v : Q)
                    init.S.push_back(put(v, K - 1, s1));
                init.last = {s1};
                vector<State> layer = {init};
                for (int a : part) {
                    vector<State> next;
                    std::set<std::string> seen;
                    const vector<Set> &ts = subsets(a);
                    for (const State &st : layer) {
                        int u = symCount(st.S, K);
                        for (const Set &T : ts) {
                            bool inT[256] = {false};
                            for (Pt v : T)
                                for (int p = 0; p < K - 1; p++)
                                    inT[sym(v, p)] = true;
                            for (int s = 0; s <= u; s++) {
                                if (inT[s] || std::count(st.last.begin(),
                                                         st.last.end(), s))
                                    continue;
                                State t = st;
                                for (Pt v : T)
                                    t.S.push_back(put(v, K - 1, s));
                                t.last.push_back(s);
                                if (seen.insert(canon(t.S, K, true)).second)
                                    next.push_back(std::move(t));
                                if (next.size() > STATE_CAP) {
                                    fprintf(stderr, "state cap K=%d R=%d\n", K,
                                            R);
                                    exit(2);
                                }
                            }
                        }
                    }
                    layer.swap(next);
                }
                for (const State &st : layer)
                    if (seenFinal.insert(canon(st.S, K, false)).second) {
                        if (defectOf(st.S, K) != F[K][R] ||
                            (int)st.S.size() != R) {
                            fprintf(stderr, "bad set K=%d R=%d\n", K, R);
                            exit(3);
                        }
                        res.push_back(st.S);
                    }
            }
        }
    }
    return memo[{K, R}] = res;
}

static void row(int K, int R) {
    const vector<Set> &sets = maxSets(K, R);
    long cmax = -1, cmin = 1L << 60;
    for (const Set &S : sets) {
        long x = collisions(S, K);
        cmax = std::max(cmax, x);
        cmin = std::min(cmin, x);
    }
    long D = F[K][R], sg = (long)R * K - D, gap = (long)R * R - R - cmax;
    printf("K=%d R=%d D=%ld sets=%zu Cmin=%ld Cmax=%ld mu_lo=%ld mu_hi=%ld "
           "mu_up=%ld\n",
           K, R, D, sets.size(), cmin, cmax, D ? (gap + D - 1) / D : 0, gap,
           (sg * sg + 2 * sg + D + 1) / 2);
    fflush(stdout);
}

// Joint recursion over one shared projection. Let S have maximum defect, P its
// largest slice along the last coordinate, and let the other slices T_i lie
// inside P (the generator above shows that they do), each with a fresh symbol.
// A word (w, s_i) outside S is reached in the last direction iff w is in P, and
// in m_i(w) other directions, where m_i(w) counts directions with a neighbor in
// T_i. So, exactly,
//   X(S) = X(P) + sum_i y_P(T_i),   y_P(T) = X(T) + |boundary of T in G[P]|,
// and C_max(K, R) is the maximum of X(P) + sum_i max_T y_P(T) over P, over
// tight partitions with largest part |P|, and over maximum-defect T in P of
// each size.
static long boundaryIn(const Set &T, const Set &P, int k) {
    long b = 0;
    for (Pt w : P) {
        if (std::find(T.begin(), T.end(), w) != T.end())
            continue;
        bool adj = false;
        for (Pt v : T) {
            int diff = 0;
            for (int p = 0; p < k && diff < 2; p++)
                diff += sym(v, p) != sym(w, p);
            adj |= diff == 1;
        }
        b += adj;
    }
    return b;
}
// y[x] = max over maximum-defect x-subsets T of P of X(T) + |bd T|; -1 if none
static vector<long> yTable(const Set &P, int k, int xmax) {
    const int a = (int)P.size();
    vector<long> y(a + 1, -1);
    y[a] = collisions(P, k);
    for (int x = 1; x < a && x <= xmax; x++) {
        vector<int> pick(a, 0);
        std::fill(pick.end() - x, pick.end(), 1);
        do {
            Set T;
            for (int i = 0; i < a; i++)
                if (pick[i])
                    T.push_back(P[i]);
            if (defectOf(T, k) == F[k][x])
                y[x] = std::max(y[x], collisions(T, k) + boundaryIn(T, P, k));
        } while (std::next_permutation(pick.begin(), pick.end()));
    }
    return y;
}
static long jointMax(int K, int R) {
    if (K == 1 || R == 1)
        return 0;
    long best = -1;
    for (int a1 = R; a1 >= 1; a1--) {
        vector<vector<int>> parts;
        vector<int> cur;
        partitions(K - 1, F[K][R] - (R - a1) - F[K - 1][a1], R - a1, a1, cur,
                   parts);
        if (parts.empty())
            continue;
        const int xmax = std::accumulate(
            parts.begin(), parts.end(), 0,
            [a1](int acc, const vector<int> &pt) {
                return std::accumulate(
                    pt.begin(), pt.end(), acc,
                    [a1](int m, int x) { return std::max(m, x < a1 ? x : 0); });
            });
        for (const Set &P : maxSets(K - 1, a1)) {
            const vector<long> y = yTable(P, K - 1, xmax);
            for (const auto &pt : parts) {
                long v = std::accumulate(
                    pt.begin(), pt.end(), y[a1], [&y](long acc, int x) {
                        return y[x] < 0 || acc < 0 ? -1 : acc + y[x];
                    });
                best = std::max(best, v);
            }
        }
    }
    return best;
}
static double choose(int n, int r) {
    double c = 1;
    for (int i = 1; i <= r; i++)
        c = c * (n - r + i) / i;
    return c;
}
// tau_k(R) of Proposition prop:u-tight
static long tauOf(int k, long R) {
    if (k == 1 || R <= 1)
        return 0;
    long s = 1;
    auto pw = [](long b, int e) {
        long r = 1;
        while (e--)
            r *= b;
        return r;
    };
    while (pw(s + 1, k) <= R)
        s++;
    long I = pw(s, k);
    while (I / s * (s + 1) <= R)
        I = I / s * (s + 1);
    const long x = R - I;
    return x ? I / s - x + tauOf(k - 1, x) : 0;
}
static void boundMode(int K, int R, double limit) {
    // exact C_max in dimension K-1 where the table reaches, else tau
    vector<long> cm(R + 1, 0);
    for (int x = 1; x <= R; x++) {
        cm[x] = tauOf(K - 1, x);
        if ((K - 1) * x <= 256 && x <= 64 && K - 1 <= 4) {
            const vector<Set> &sets = maxSets(K - 1, x);
            long c = std::accumulate(
                sets.begin(), sets.end(), 0L, [K](long acc, const Set &S) {
                    return std::max(acc, collisions(S, K - 1));
                });
            cm[x] = c;
        }
    }
    long best = -1;
    for (int a1 = R; a1 >= 1; a1--) {
        vector<vector<int>> parts;
        vector<int> cur;
        partitions(K - 1, F[K][R] - (R - a1) - F[K - 1][a1], R - a1, a1, cur,
                   parts);
        if (parts.empty())
            continue;
        std::set<int> need;
        for (const auto &pt : parts)
            for (int x : pt)
                if (x < a1)
                    need.insert(x);
        long bestA = -1;
        if ((K - 1) * a1 > 256 || a1 > 64) { // too large to enumerate P
            for (const auto &pt : parts) {
                long v = std::accumulate(
                    pt.begin(), pt.end(), cm[a1], [&cm, a1](long acc, int x) {
                        return acc + (x == a1 ? cm[a1] : cm[x] + a1 - x);
                    });
                bestA = std::max(bestA, v);
            }
            printf("  a=%d: size-only bound %ld\n", a1, bestA);
            best = std::max(best, bestA);
            continue;
        }
        for (const Set &P : maxSets(K - 1, a1)) {
            vector<long> y(a1 + 1, -1);
            y[a1] = collisions(P, K - 1);
            for (int x : need) {
                if (choose(a1, x) > limit) {
                    // Lemma lem:u-linecount: y <= sum_c h_c |pi_c(T)| - k x,
                    // with |pi_c(T)| <= x and sum_c |pi_c(T)| = sigma(x)
                    // (Delta(T) = 0); put the largest projections on the
                    // largest ranges h_c of P.
                    vector<int> h;
                    for (int c = 0; c < K - 1; c++) {
                        std::set<int> vals;
                        std::transform(P.begin(), P.end(),
                                       std::inserter(vals, vals.end()),
                                       [c](Pt v) { return sym(v, c); });
                        h.push_back((int)vals.size());
                    }
                    // and |pi_c(T)| >= x / h_c, as a line has <= h_c points
                    std::sort(h.rbegin(), h.rend());
                    long left = (long)(K - 1) * x - F[K - 1][x], lc = 0;
                    vector<long> pc(h.size());
                    for (size_t c = 0; c < h.size(); c++) {
                        pc[c] = (x + h[c] - 1) / h[c];
                        left -= pc[c];
                    }
                    for (size_t c = 0; c < h.size() && left > 0; c++) {
                        const long add = std::min<long>(x - pc[c], left);
                        pc[c] += add;
                        left -= add;
                    }
                    for (size_t c = 0; c < h.size(); c++)
                        lc += h[c] * pc[c];
                    if (left < 0) // the lower limits alone exceed sigma(x)
                        lc = -1;
                    y[x] = lc < 0 ? -1
                                  : std::min(cm[x] + a1 - x,
                                             lc - (long)(K - 1) * x);
                    continue;
                }
                vector<int> pick(a1, 0);
                std::fill(pick.end() - x, pick.end(), 1);
                do {
                    Set T;
                    for (int i = 0; i < a1; i++)
                        if (pick[i])
                            T.push_back(P[i]);
                    if (defectOf(T, K - 1) == F[K - 1][x])
                        y[x] = std::max(y[x], collisions(T, K - 1) +
                                                  boundaryIn(T, P, K - 1));
                } while (std::next_permutation(pick.begin(), pick.end()));
            }
            for (const auto &pt : parts) {
                long v = std::accumulate(
                    pt.begin(), pt.end(), y[a1], [&y](long acc, int x) {
                        return y[x] < 0 || acc < 0 ? -1 : acc + y[x];
                    });
                bestA = std::max(bestA, v);
            }
        }
        if (bestA >= 0)
            printf("  a=%d: %zu sets P, %zu partitions, best %ld\n", a1,
                   maxSets(K - 1, a1).size(), parts.size(), bestA);
        fflush(stdout);
        best = std::max(best, bestA);
    }
    printf("bound K=%d R=%d: C_max <= %ld (tau %ld)\n", K, R, best,
           tauOf(K, R));
}
static void trade(int k, int a) {
    std::map<long, vector<long>> byX; // X(P) -> max y_P(x) over P
    for (const Set &P : maxSets(k, a)) {
        const vector<long> y = yTable(P, k, a - 1);
        vector<long> &m = byX[y[a]];
        m.resize(a, -1);
        for (int x = 1; x < a; x++)
            m[x] = std::max(m[x], y[x]);
    }
    for (const auto &e : byX) {
        printf("k=%d a=%d X(P)=%ld  y(x), x=1..%d:", k, a, e.first, a - 1);
        for (int x = 1; x < a; x++)
            printf(" %ld", e.second[x]);
        printf("\n");
    }
}

static void brute(int N, int K, int R) {
    vector<Pt> V;
    vector<int> t(K, 0);
    long total = 1;
    for (int p = 0; p < K; p++)
        total *= N;
    for (long c = 0; c < total; c++) {
        long x = c;
        Pt v = 0;
        std::set<int> s;
        for (int p = 0; p < K; p++, x /= N) {
            v = put(v, p, x % N);
            s.insert(x % N);
        }
        if ((int)s.size() == K)
            V.push_back(v);
    }
    long best = -1, cmax = -1, cmin = 1L << 60;
    Set S = {V[0]}; // vertex-transitive: pin one vertex
    auto rec = [&](auto &&self, size_t from) -> void {
        if ((int)S.size() == R) {
            long d = defectOf(S, K);
            if (d < best)
                return;
            long x = collisions(S, K);
            if (d > best) {
                best = d;
                cmax = cmin = x;
            }
            cmax = std::max(cmax, x);
            cmin = std::min(cmin, x);
            return;
        }
        for (size_t i = from; i + (R - S.size()) <= V.size(); i++) {
            S.push_back(V[i]);
            self(self, i + 1);
            S.pop_back();
        }
    };
    rec(rec, 1);
    printf("brute N=%d K=%d R=%d D=%ld (F=%ld) Cmin=%ld Cmax=%ld\n", N, K, R,
           best, F[K][R], cmin, cmax);
}

// All R-sets of dimension K with deficit F_K(R) - D at most 2, up to symmetry,
// indexed by deficit. Slice by the last coordinate: slices T_i, pool Q = union
// of the T_i, D(S) = (R - |Q|) + sum D(T_i). With P a largest slice, every
// unit of |Q| - |P| costs one unit of deficit, so Q is P plus e <= 2 words, and
// the deficit is s0 + sum deficit(T_i) with s0 = F_K(R) - (R - |Q|) -
// sum F_{K-1}(|T_i|) >= 0.
using Low = std::array<vector<Set>, 3>;
static const Low &lowSets(int K, int R) {
    static std::map<std::pair<int, int>, Low> memo;
    auto it = memo.find({K, R});
    if (it != memo.end())
        return it->second;
    Low res;
    if (K == 1) { // every R-set of dimension 1 is the same, deficit 0
        Set S;
        for (int i = 0; i < R; i++)
            S.push_back(i);
        res[0].push_back(S);
        return memo[{K, R}] = res;
    }
    std::set<std::string> seenFinal;
    const int k = K - 1;
    for (int a1 = R; a1 >= 1; a1--)
        for (int e = 0; e <= 2 && a1 + e <= R; e++) {
            const int q = a1 + e;
            // base: F_K(R) - (R - q) - F(a1) - sum_{rest} F(t) = s0 >= 0
            const long base = F[K][R] - (R - q) - F[k][a1];
            // partitions of R - a1 into parts <= a1 with sum F >= base - 2
            vector<vector<int>> parts;
            vector<int> cur;
            vector<vector<long>> maxF(R + 1, vector<long>(R + 1, 0));
            for (int l = 1; l <= R; l++)
                for (int c = 1; c <= R; c++) {
                    maxF[l][c] = -1000000;
                    for (int t = 1; t <= std::min(l, c); t++)
                        maxF[l][c] =
                            std::max(maxF[l][c], F[k][t] + maxF[l - t][t]);
                }
            std::function<void(int, int, long)> gen = [&](int left, int cap,
                                                          long got) {
                // exact maximum of sum F over partitions of left into parts
                // <= cap (greedy filling is not an upper bound)
                const long best = got + maxF[left][cap];
                if (best < base - 2)
                    return;
                if (left == 0) {
                    if (got <= base)
                        parts.push_back(cur);
                    return;
                }
                for (int t = std::min(cap, left); t >= 1; t--) {
                    cur.push_back(t);
                    gen(left - t, t, got + F[k][t]);
                    cur.pop_back();
                }
            };
            gen(R - a1, a1, 0);
            if (parts.empty())
                continue;
            for (int d1 = 0; d1 <= 2; d1++)
                for (const Set &P : lowSets(k, a1)[d1]) {
                    // pools: P plus e words outside P
                    vector<Set> pools;
                    {
                        std::set<std::string> ps;
                        vector<Set> layer = {P};
                        for (int j = 0; j < e; j++) {
                            vector<Set> nx;
                            for (const Set &B : layer) {
                                const int u = symCount(B, k);
                                std::set<Pt> in(B.begin(), B.end());
                                std::function<void(int, Pt)> rec = [&](int p,
                                                                       Pt v) {
                                    if (p == k) {
                                        if (in.count(v))
                                            return;
                                        Set N(B);
                                        N.push_back(v);
                                        // P stays first: key on the
                                        // sorted extra words only
                                        Set ex(N.begin() + a1, N.end());
                                        std::sort(ex.begin(), ex.end());
                                        if (ps
                                                .insert(std::string(
                                                    reinterpret_cast<
                                                        const char *>(
                                                        ex.data()),
                                                    ex.size() * sizeof(Pt)))
                                                .second)
                                            nx.push_back(N);
                                        return;
                                    }
                                    for (int s2 = 0; s2 < u + p + 1; s2++) {
                                        bool dup = false;
                                        for (int r = 0; r < p; r++)
                                            dup |= sym(v, r) == s2;
                                        if (!dup)
                                            rec(p + 1, put(v, p, s2));
                                    }
                                };
                                rec(0, 0);
                            }
                            layer.swap(nx);
                        }
                        pools = layer;
                    }
                    for (const Set &Q : pools) {
                        // subsets of Q by size, with their deficit <= 2
                        std::map<int, vector<std::pair<Set, int>>> subs;
                        auto subsets =
                            [&](int t) -> const vector<std::pair<Set, int>> & {
                            auto f = subs.find(t);
                            if (f != subs.end())
                                return f->second;
                            auto &out = subs[t];
                            vector<int> pick(q, 0);
                            std::fill(pick.end() - t, pick.end(), 1);
                            do {
                                Set T;
                                for (int i = 0; i < q; i++)
                                    if (pick[i])
                                        T.push_back(Q[i]);
                                const long d = F[k][t] - defectOf(T, k);
                                if (d <= 2)
                                    out.push_back({T, (int)d});
                            } while (std::next_permutation(pick.begin(),
                                                           pick.end()));
                            return out;
                        };
                        // P is the first slice; the extra words of Q must be
                        // covered by the other slices
                        const Set extra(Q.begin() + a1, Q.end());
                        for (const auto &part : parts) {
                            const long sumF = std::accumulate(
                                part.begin(), part.end(), 0L,
                                [k](long acc, int t) { return acc + F[k][t]; });
                            const int s0 = (int)(base - sumF);
                            if (s0 + d1 > 2)
                                continue;
                            struct St {
                                Set S;
                                vector<int> last;
                                int def = 0;
                            };
                            vector<St> layer;
                            {
                                bool inP[256] = {false};
                                for (Pt v : P)
                                    for (int p = 0; p < k; p++)
                                        inP[sym(v, p)] = true;
                                const int u = symCount(Q, k);
                                for (int sP = 0; sP <= u; sP++) {
                                    if (inP[sP])
                                        continue;
                                    St st;
                                    for (Pt v : P)
                                        st.S.push_back(put(v, k, sP));
                                    st.last = {sP};
                                    st.def = s0 + d1;
                                    layer.push_back(st);
                                }
                            }
                            for (int t : part) {
                                vector<St> next;
                                std::set<std::string> seen;
                                for (const St &st : layer) {
                                    // fresh: beyond the symbols of S and Q
                                    const int u = std::max(symCount(st.S, K),
                                                           symCount(Q, k));
                                    for (const auto &[T, dT] : subsets(t)) {
                                        if (st.def + dT > 2)
                                            continue;
                                        bool inT[256] = {false};
                                        for (Pt v : T)
                                            for (int p = 0; p < k; p++)
                                                inT[sym(v, p)] = true;
                                        for (int sl = 0; sl <= u; sl++) {
                                            if (inT[sl] ||
                                                std::count(st.last.begin(),
                                                           st.last.end(), sl))
                                                continue;
                                            St n = st;
                                            for (Pt v : T)
                                                n.S.push_back(put(v, k, sl));
                                            n.last.push_back(sl);
                                            n.def += dT;
                                            // the extra words of Q are not
                                            // in n.S yet, so canon would
                                            // merge states that differ on
                                            // them: add them, marked by an
                                            // unused last symbol
                                            Set m(n.S);
                                            std::transform(
                                                extra.begin(), extra.end(),
                                                std::back_inserter(m),
                                                [k](Pt w) {
                                                    return put(w, k, 250);
                                                });
                                            std::string key = canon(m, K, true);
                                            key += char(n.def);
                                            if (seen.insert(key).second)
                                                next.push_back(std::move(n));
                                            if (next.size() > STATE_CAP) {
                                                fprintf(stderr,
                                                        "state cap K=%d R=%d\n",
                                                        K, R);
                                                exit(2);
                                            }
                                        }
                                    }
                                }
                                layer.swap(next);
                            }
                            for (const St &st : layer) {
                                // pool must be exactly Q: every extra word used
                                bool ok = true;
                                for (Pt w : extra) {
                                    bool hit = false;
                                    for (Pt v : st.S)
                                        hit |= put(v, k, 0) == put(w, k, 0);
                                    ok &= hit;
                                }
                                if (!ok)
                                    continue;
                                const long d = F[K][R] - defectOf(st.S, K);
                                if (d != st.def) {
                                    fprintf(stderr,
                                            "deficit mismatch K=%d "
                                            "R=%d\n",
                                            K, R);
                                    exit(3);
                                }
                                if (seenFinal.insert(canon(st.S, K, false))
                                        .second)
                                    res[d].push_back(st.S);
                            }
                        }
                    }
                }
        }
    return memo[{K, R}] = res;
}

// For every set of deficit 1 and 2: the fewest moves (drop a point, add a
// word) to a maximum-defect set, searched up to DMAX moves.
static bool extendsToMax(const Set &U, int K, int R, int need) {
    if (need == 0)
        return defectOf(U, K) == F[K][R];
    if (defectOf(U, K) + (long)K * need < F[K][R])
        return false;
    const int u = symCount(U, K);
    std::set<Pt> in(U.begin(), U.end());
    bool found = false;
    std::function<void(int, Pt)> rec = [&](int p, Pt v) {
        if (found)
            return;
        if (p == K) {
            if (in.count(v))
                return;
            Set N(U);
            N.push_back(v);
            found = extendsToMax(N, K, R, need - 1);
            return;
        }
        for (int s2 = 0; s2 < u + p + 1; s2++) {
            bool dup = false;
            for (int r = 0; r < p; r++)
                dup |= sym(v, r) == s2;
            if (!dup)
                rec(p + 1, put(v, p, s2));
        }
    };
    rec(0, 0);
    return found;
}

static int distToMax(const Set &S, int K, int R, int dmax) {
    const int n = (int)S.size();
    for (int d = 1; d <= dmax; d++) {
        vector<int> pick(n, 0);
        std::fill(pick.end() - d, pick.end(), 1);
        do {
            Set U;
            for (int i = 0; i < n; i++)
                if (!pick[i])
                    U.push_back(S[i]);
            if (extendsToMax(U, K, R, d))
                return d;
        } while (std::next_permutation(pick.begin(), pick.end()));
    }
    return dmax + 1;
}

// Check of lowSets and distToMax against a 2-move breadth-first search: every
// deficit <= 2 set the search meets must be generated, at the same distance.
static void nearCheck(int K, int R) {
    std::map<std::string, int> layerOf;
    std::set<std::string> lowKeys;
    std::map<std::string, Set> lowSet;
    vector<Set> cur;
    const vector<Set> &sets = maxSets(K, R);
    std::copy_if(sets.begin(), sets.end(), std::back_inserter(cur),
                 [&layerOf, K](const Set &S) {
                     return layerOf.emplace(canon(S, K, false), 0).second;
                 });
    for (int t = 1; t <= 2; t++) {
        vector<Set> nxt;
        for (const Set &S : cur) {
            const int u = symCount(S, K);
            for (size_t i = 0; i < S.size(); i++) {
                Set B(S);
                B.erase(B.begin() + (long)i);
                std::set<Pt> in(B.begin(), B.end());
                std::function<void(int, Pt)> rec = [&](int p, Pt v) {
                    if (p == K) {
                        if (in.count(v))
                            return;
                        Set N(B);
                        N.push_back(v);
                        const std::string key = canon(N, K, false);
                        if (layerOf.emplace(key, t).second) {
                            if (F[K][R] - defectOf(N, K) <= 2) {
                                lowKeys.insert(key);
                                lowSet[key] = N;
                            }
                            nxt.push_back(N);
                        }
                        return;
                    }
                    for (int s2 = 0; s2 < u + p + 1; s2++) {
                        bool dup = false;
                        for (int q = 0; q < p; q++)
                            dup |= sym(v, q) == s2;
                        if (!dup)
                            rec(p + 1, put(v, p, s2));
                    }
                };
                rec(0, 0);
            }
        }
        cur.swap(nxt);
    }
    const Low &L = lowSets(K, R);
    std::map<std::string, int> gen;
    long bad = 0;
    for (int d = 0; d <= 2; d++)
        for (const Set &S : L[d]) {
            const std::string key = canon(S, K, false);
            gen[key] = d;
            auto f = layerOf.find(key);
            const int dist = distToMax(S, K, R, 2);
            const int bfs = f == layerOf.end() ? 3 : f->second;
            if (d > 0 && dist != bfs) {
                ++bad;
                printf("distance differs: deficit %d, distToMax %d, bfs %d\n",
                       d, dist, bfs);
            }
        }
    long missing = 0;
    missing =
        std::count_if(lowKeys.begin(), lowKeys.end(),
                      [&](const std::string &key) { return !gen.count(key); });
    for (const auto &key : lowKeys)
        if (!gen.count(key)) {
            printf("not generated (deficit %ld):",
                   F[K][R] - defectOf(lowSet[key], K));
            for (Pt v : lowSet[key]) {
                printf(" ");
                for (int p = 0; p < K; p++)
                    printf("%d%s", sym(v, p), p + 1 < K ? "." : "");
            }
            printf("\n");
        }
    printf("K=%d R=%d searched %zu sets, %zu of deficit <= 2; generated %zu; "
           "not generated: %ld; distance mismatches: %ld\n",
           K, R, layerOf.size(), lowKeys.size(), gen.size(), missing, bad);
}

static void nearMode(int K, int R, int dmax) {
    const Low &L = lowSets(K, R);
    const long cmax = std::accumulate(
        L[0].begin(), L[0].end(), -1L, [K](long acc, const Set &S) {
            return std::max(acc, collisions(S, K));
        });
    printf("K=%d R=%d sets by deficit: 0:%zu 1:%zu 2:%zu (maxSets %zu), "
           "C_max=%ld\n",
           K, R, L[0].size(), L[1].size(), L[2].size(), maxSets(K, R).size(),
           cmax);
    for (int d = 1; d <= 2; d++) {
        std::map<int, long> hist;
        long shown = 0;
        std::map<int, long> topX; // largest X at each distance
        for (const Set &S : L[d]) {
            const int m = distToMax(S, K, R, dmax);
            hist[m]++;
            topX[m] = std::max(topX.count(m) ? topX[m] : -1, collisions(S, K));
            if (d == 1 && m > dmax && shown++ < 5) { // print far examples
                printf("  far, deficit 1, X=%ld:", collisions(S, K));
                for (Pt v : S) {
                    printf(" ");
                    for (int p = 0; p < K; p++)
                        printf("%d%s", sym(v, p), p + 1 < K ? "." : "");
                }
                printf("\n");
            }
        }
        printf("  deficit %d: moves:count(max X)", d);
        for (const auto &e : hist)
            printf(" %d%s:%ld(%ld)", std::min(e.first, dmax),
                   e.first > dmax ? "+" : "", e.second, topX[e.first]);
        printf("\n");
    }
    fflush(stdout);
}

// Distance to maximum defect: breadth-first search over R-sets from the
// maximum-defect ones, one move = drop a point and add a word whose symbols
// are used ones or one fresh symbol. Layer t holds the sets (up to symmetry)
// exactly t moves from every maximum-defect set; for each layer, print how
// many sets have deficit F_K(R) - D = 0, 1, 2, ... .
static void distMode(int K, int R, int layers) {
    const long FK = F[K][R];
    std::set<std::string> seen;
    vector<Set> cur;
    const vector<Set> &top = maxSets(K, R);
    std::copy_if(
        top.begin(), top.end(), std::back_inserter(cur),
        [&](const Set &S) { return seen.insert(canon(S, K, false)).second; });
    for (int t = 0; t <= layers && !cur.empty(); t++) {
        std::map<long, long> hist;
        for (const Set &S : cur)
            hist[FK - defectOf(S, K)]++;
        printf("K=%d R=%d layer %d: %zu sets; deficit:count", K, R, t,
               cur.size());
        for (const auto &e : hist)
            printf(" %ld:%ld", e.first, e.second);
        printf("\n");
        fflush(stdout);
        if (t == layers)
            break;
        vector<Set> nxt;
        for (const Set &S : cur) {
            const int u = symCount(S, K); // fresh symbol: u
            vector<int> w(K);
            for (size_t i = 0; i < S.size(); i++) {
                Set B(S);
                B.erase(B.begin() + (long)i);
                std::set<Pt> in(B.begin(), B.end());
                // all words over symbols 0..u with distinct entries
                std::function<void(int, Pt)> rec = [&](int p, Pt v) {
                    if (p == K) {
                        if (in.count(v) || v == S[i])
                            return;
                        Set N(B);
                        N.push_back(v);
                        if (seen.insert(canon(N, K, false)).second)
                            nxt.push_back(N);
                        return;
                    }
                    for (int s2 = 0; s2 < u + p + 1; s2++) {
                        bool dup = false;
                        for (int q = 0; q < p; q++)
                            dup |= sym(v, q) == s2;
                        if (!dup)
                            rec(p + 1, put(v, p, s2));
                    }
                };
                rec(0, 0);
            }
            if (nxt.size() > STATE_CAP) {
                printf("state cap reached at layer %d\n", t + 1);
                return;
            }
        }
        cur.swap(nxt);
    }
}

int main(int argc, char **argv) {
    initF();
    if (argc == 5 && !strcmp(argv[1], "table")) {
        int K = atoi(argv[2]);
        int rmin = atoi(argv[3]), rmax = atoi(argv[4]);
        if (K < 1 || K > 7 || rmin < 1 || rmax > MAX_R || rmin > rmax ||
            K * rmax > 256) {
            fprintf(stderr, "table supports 1<=K<=7, 1<=R<=%d, and K*R<=256\n",
                    MAX_R);
            return 2;
        }
        for (int R = rmin; R <= rmax; R++)
            row(K, R);
    } else if (argc == 5 && !strcmp(argv[1], "joint")) {
        const int K = atoi(argv[2]);
        for (int R = atoi(argv[3]); R <= atoi(argv[4]); R++) {
            const vector<Set> &sets = maxSets(K, R);
            long cm = std::accumulate(
                sets.begin(), sets.end(), -1L, [K](long acc, const Set &S) {
                    return std::max(acc, collisions(S, K));
                });
            const long j = jointMax(K, R);
            printf("K=%d R=%d Cmax=%ld joint=%ld%s\n", K, R, cm, j,
                   cm == j ? "" : "  MISMATCH");
            fflush(stdout);
        }
    } else if (argc == 5 && !strcmp(argv[1], "bound")) {
        boundMode(atoi(argv[2]), atoi(argv[3]), atof(argv[4]));
    } else if (argc == 4 && !strcmp(argv[1], "trade")) {
        trade(atoi(argv[2]), atoi(argv[3]));
    } else if (argc == 4 && !strcmp(argv[1], "nearcheck")) {
        nearCheck(atoi(argv[2]), atoi(argv[3]));
    } else if (argc == 5 && !strcmp(argv[1], "near")) {
        nearMode(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]));
    } else if (argc == 5 && !strcmp(argv[1], "dist")) {
        distMode(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]));
    } else if (argc == 5 && !strcmp(argv[1], "brute")) {
        brute(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]));
    } else {
        fprintf(stderr, "usage: table K RMIN RMAX | joint K RMIN RMAX | bound "
                        "K R LIMIT | trade K A | dist K R LAYERS | near K R "
                        "DMAX | brute N K R\n");
        return 1;
    }
}

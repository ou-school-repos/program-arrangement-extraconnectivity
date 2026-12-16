// Adversarial test of the one-slice step for a K-uniform slope bound.
//
// Slice S along coordinate p: Q_s (= `sliceAt`, coordinate p deleted), P their
// union (= `projectionPool`), b_s = |sliceBoundary s Q_s cap P|, so that
// X(S) = sum_s X(Q_s) + sum_s b_s (`cross_collisions_slice_recurrence`).
// D(S) = U(S) - sigma_K(|S|), D_s the same for Q_s in K-1 coordinates.
// M = largest slice size, E(R) = popcounts of 0..R-1 (`E_seq`).
//
// Per-step columns (best coordinate p for each set):
//   STEP_LG:   2 sum b_s / (R lg R - sum r_s lg r_s + D^2 - sum D_s^2)
//   STEP_E:    2 sum b_s / (2E(R) - sum 2E(r_s)     + D^2 - sum D_s^2)
//   STEP_FREE: 2 sum b_s / (R - M                   + D^2 - sum D_s^2)
//   SPLIT:     sum_{s != s0} b_s / ((R - M) lg R + D_{s0})
// A step column bounded by C telescopes to the global bound with constant C.
// (STEP_FREE telescopes to a sum over the slicing tree, not to a log-free one.)
// Global columns (no slicing; a value above C rules out constant C outright):
//   ALL_LG: 2X / (R lg R + D^2)      ALL_E: 2X / (2E(R) + D^2)
// STEP_BL / ALL_BL use f = `sum_bit_length`, STEP_CL / ALL_CL f = R clog2 R.
// Coordinate-summed columns (sum over all active coordinates p, ratio of sums):
//   AVG_f: 2 sum_p B_p / sum_p (f(R) - sum_s f(r_{p,s}) + D^2 - sum_s
//   D_{p,s}^2)
// for f = R lg R (AVG_LG), 2E(R) (AVG_E), BL(R) (AVG_BL), CL(R) (AVG_CL).
// "inf" means a positive numerator over a non-positive denominator.
//
// Cells with K R <= 12 are exhaustive up to relabelling of symbols (exact
// maxima); the rest are hill-climbed (lower bounds only).
//
// Build: g++ -O2 -std=c++17 -o slice_step_search src/slice_step_search.cpp
// Usage: slice_step_search ITERS [SEED]
//
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using ll = long long;
using W = std::string; // one byte per coordinate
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
static bool injective(const W &v) {
    bool seen[256] = {};
    for (unsigned char c : v) {
        if (seen[c])
            return false;
        seen[c] = true;
    }
    return true;
}
static void eval(const std::vector<W> &S, ll &D, ll &X, ll sig) {
    int K = static_cast<int>(S[0].size());
    ll U = 0;
    for (int p = 0; p < K; p++) {
        std::unordered_set<W> roots;
        for (W v : S) {
            v[p] = '\xff';
            roots.insert(v);
        }
        U += roots.size();
    }
    D = U - sig;
    std::unordered_set<W> in(S.begin(), S.end());
    std::unordered_map<W, unsigned> ext;
    for (size_t a = 0; a < S.size(); a++)
        for (size_t b = 0; b < S.size(); b++) {
            int d[3], nd = 0;
            for (int p = 0; p < K && nd < 3; p++)
                if (S[a][p] != S[b][p])
                    d[nd++] = p;
            if (nd != 2)
                continue;
            for (int k = 0; k < 2; k++) { // corner: a changed at d[k] to b
                W w = S[a];
                w[d[k]] = S[b][d[k]];
                if (injective(w) && !in.count(w)) {
                    ext[w] |= 1u << d[k];
                    ext[w] |= 1u << d[1 - k];
                }
            }
        }
    X = 0;
    for (auto &e : ext)
        X += __builtin_popcount(e.second) - 1;
}
constexpr int NC = 14;
static const char *NAME[NC] = {
    "STEP_LG", "STEP_E", "STEP_FREE", "SPLIT",  "ALL_LG", "ALL_E",  "STEP_BL",
    "STEP_CL", "ALL_BL", "ALL_CL",    "AVG_LG", "AVG_E",  "AVG_BL", "AVG_CL"};
using Vals = std::array<double, NC>;
static ll Eseq(ll R) {
    ll e = 0;
    for (ll i = 0; i < R; i++)
        e += __builtin_popcountll(i);
    return e;
}
// sum of the binary lengths of 0..R-1 (`sum_bit_length`)
static ll BL(ll R) {
    ll e = 0;
    for (ll i = 0; i < R; i++)
        e += i ? 64 - __builtin_clzll(i) : 0;
    return e;
}
static ll CL(ll R) { // R * clog2 R
    int c = 0;
    while ((1LL << c) < R)
        c++;
    return R * c;
}
static double ratio(double num, double den) {
    if (num <= 0)
        return 0;
    return den <= 1e-9 ? INFINITY : num / den;
}
struct Step {
    ll B = 0, B0 = 0, M = 0, D0 = 0;
    double ent = 0, entE = 0, entB = 0, entC = 0, sq = 0;
};
static ll roots(const std::vector<W> &S) {
    if (S.empty())
        return 0;
    ll U = 0;
    for (size_t p = 0; p < S[0].size(); p++) {
        std::unordered_set<W> r;
        for (W v : S) {
            v[p] = '\xff';
            r.insert(v);
        }
        U += r.size();
    }
    return U;
}
// ratios for slicing along p; false if the coordinate is constant
static bool step(const std::vector<W> &S, int p, ll D, Step &out,
                 std::map<unsigned char, std::vector<W>> *keep) {
    const int K = static_cast<int>(S[0].size());
    const int R = static_cast<int>(S.size());
    std::map<unsigned char, std::vector<W>> Q;
    std::unordered_set<W> P;
    for (const W &v : S) {
        W q = v;
        q.erase(p, 1);
        Q[static_cast<unsigned char>(v[p])].push_back(q);
        P.insert(q);
    }
    if (Q.size() < 2)
        return false;
    out = Step();
    ll &B = out.B, &B0 = out.B0, &M = out.M, &D0 = out.D0;
    double &ent = out.ent, &sq = out.sq;
    ent = static_cast<double>(R) * std::log2(double(R));
    out.entE = 2.0 * static_cast<double>(Eseq(R));
    out.entB = static_cast<double>(BL(R));
    out.entC = static_cast<double>(CL(R));
    sq = double(D) * double(D);
    for (auto &kv : Q) {
        const char s = static_cast<char>(kv.first);
        const auto &q = kv.second;
        const ll r = q.size();
        const ll d = roots(q) - sigma(K - 1, r);
        std::unordered_set<W> in(q.begin(), q.end());
        ll b = 0;
        for (const W &w : P) {
            if (in.count(w) || w.find(s) != W::npos)
                continue;
            for (const W &u : q) {
                int diff = 0;
                for (int i = 0; i < K - 1 && diff < 2; i++)
                    diff += u[i] != w[i];
                if (diff == 1) {
                    b++;
                    break;
                }
            }
        }
        B += b;
        ent -= static_cast<double>(r) * std::log2(double(r));
        out.entE -= 2.0 * static_cast<double>(Eseq(r));
        out.entB -= static_cast<double>(BL(r));
        out.entC -= static_cast<double>(CL(r));
        sq -= double(d) * double(d);
        if (r > M)
            M = r, B0 = b, D0 = d;
    }
    if (keep)
        *keep = Q;
    return true;
}
static void eval(const std::vector<W> &S, ll &D, ll &X, ll sig);
static Vals score(const std::vector<W> &S) {
    const int K = static_cast<int>(S[0].size());
    const double R = static_cast<double>(S.size());
    ll D, X;
    eval(S, D, X, sigma(K, S.size()));
    Vals v;
    v.fill(INFINITY);
    bool any = false;
    double sumB = 0, sumDenLG = 0, sumDenE = 0, sumDenBL = 0, sumDenCL = 0;
    for (int p = 0; p < K; p++) {
        Step t;
        if (!step(S, p, D, t, nullptr))
            continue;
        any = true;
        const double num = 2.0 * static_cast<double>(t.B);
        v[0] = std::min(v[0], ratio(num, t.ent + t.sq));
        v[1] = std::min(v[1], ratio(num, t.entE + t.sq));
        v[2] = std::min(v[2], ratio(num, R - static_cast<double>(t.M) + t.sq));
        v[3] =
            std::min(v[3], ratio(double(t.B - t.B0),
                                 (R - static_cast<double>(t.M)) * std::log2(R) +
                                     static_cast<double>(t.D0)));
        v[6] = std::min(v[6], ratio(num, t.entB + t.sq));
        v[7] = std::min(v[7], ratio(num, t.entC + t.sq));
        sumB += static_cast<double>(t.B);
        sumDenLG += t.ent + t.sq;
        sumDenE += t.entE + t.sq;
        sumDenBL += t.entB + t.sq;
        sumDenCL += t.entC + t.sq;
    }
    if (!any)
        v.fill(0);
    else {
        v[10] = ratio(2.0 * sumB, sumDenLG);
        v[11] = ratio(2.0 * sumB, sumDenE);
        v[12] = ratio(2.0 * sumB, sumDenBL);
        v[13] = ratio(2.0 * sumB, sumDenCL);
    }
    v[4] = ratio(2.0 * static_cast<double>(X),
                 R * std::log2(R) +
                     static_cast<double>(D) * static_cast<double>(D));
    v[5] = ratio(2.0 * static_cast<double>(X),
                 2.0 * static_cast<double>(Eseq(S.size())) +
                     static_cast<double>(D) * static_cast<double>(D));
    const double d2 = static_cast<double>(D) * static_cast<double>(D);
    v[8] = ratio(2.0 * static_cast<double>(X),
                 static_cast<double>(BL(S.size())) + d2);
    v[9] = ratio(2.0 * static_cast<double>(X),
                 static_cast<double>(CL(S.size())) + d2);
    return v;
}
// X(S) = sum X(Q_s) + sum b_s on every coordinate of S
static bool recurrence_holds(const std::vector<W> &S) {
    const int K = static_cast<int>(S[0].size());
    ll D, X;
    eval(S, D, X, sigma(K, S.size()));
    for (int p = 0; p < K; p++) {
        Step t;
        std::map<unsigned char, std::vector<W>> Q;
        if (!step(S, p, D, t, &Q))
            continue;
        ll B = t.B;
        for (const auto &kv : Q) {
            ll d, x;
            eval(kv.second, d, x, 0);
            B += x;
        }
        if (B != X)
            return false;
    }
    return true;
}
struct Best {
    Vals v{};
    std::vector<W> wit[NC];
    void add(const std::vector<W> &S, const Vals &t) {
        for (int c = 0; c < NC; c++)
            if (t[c] > v[c] + 1e-12)
                v[c] = t[c], wit[c] = S;
    }
};
// every R-set up to relabelling: symbols are numbered by first appearance
static void exhaust(int K, int R, std::vector<W> &S, W &cur, int used,
                    Best &best) {
    if ((int)cur.size() == K) {
        if (std::find(S.begin(), S.end(), cur) != S.end())
            return;
        S.push_back(cur);
        if ((int)S.size() == R)
            best.add(S, score(S));
        else {
            W next;
            exhaust(K, R, S, next, used, best);
        }
        S.pop_back();
        return;
    }
    for (int c = 0; c <= used; c++) {
        if (cur.find(char(c)) != W::npos)
            continue;
        cur.push_back(char(c));
        exhaust(K, R, S, cur, std::max(used, c + 1), best);
        cur.pop_back();
    }
}
static void climb(int K, int R, long iters, std::mt19937 &rng, Best &best) {
    for (int obj : {0, 1, 2, 5})
        for (int rs = 0; rs < 2; rs++) {
            int b = 2 + rs;
            while (ipw(b, K) < R)
                b++;
            auto sym = [&](int p) { return char(p * b + rng() % b); };
            std::vector<W> S;
            std::unordered_set<W> have;
            while ((int)S.size() < R) {
                W v(K, 0);
                size_t i = S.size();
                for (int p = 0; p < K; p++) {
                    v[p] = char(p * b + i % b);
                    i /= b;
                }
                while (!have.insert(v).second) {
                    int p = static_cast<int>(rng() % K);
                    v[p] = sym(p);
                }
                S.push_back(v);
            }
            Vals t = score(S);
            best.add(S, t);
            double cur = t[obj];
            for (long it = 0; it < iters; it++) {
                auto T = S;
                const int moves = 1 + rng() % 2;
                for (int m = 0; m < moves; m++) {
                    int i = static_cast<int>(rng() % R),
                        j = static_cast<int>(rng() % R),
                        p = static_cast<int>(rng() % K);
                    W v = T[j];
                    v[p] = rng() % 4 ? sym(p) : T[rng() % R][rng() % K];
                    if (rng() % 2) {
                        int q = static_cast<int>(rng() % K);
                        v[q] = sym(q);
                    }
                    if (injective(v) &&
                        std::find(T.begin(), T.end(), v) == T.end())
                        T[i] = v;
                }
                t = score(T);
                best.add(T, t);
                if (t[obj] >= cur)
                    S = T, cur = t[obj];
            }
        }
}
// Stars with R-1 leaves spread evenly over the K coordinates: a base word,
// plus leaves each changing one coordinate to a fresh coordinate-local symbol.
// Single stars (R = K+1) are the extremal sets for the coordinate-summed
// columns at K = 8, 16, 32.
static void stars(int K, int R, Best &best) {
    const int leaves = R - 1;
    const int maxm = (leaves + K - 1) / K;
    if (K * (maxm + 1) > 250)
        return;
    const int stride = maxm + 1;
    W base(K, 0);
    for (int p = 0; p < K; p++)
        base[p] = static_cast<char>(p * stride);
    std::vector<W> S{base};
    std::vector<int> seen(K, 0);
    for (int l = 0; l < leaves; l++) {
        int p = l % K;
        W v = base;
        v[p] = static_cast<char>(p * stride + 1 + seen[p]++);
        S.push_back(v);
    }
    best.add(S, score(S));
}
// Lopsided sets: R-1 points of a box plus one point with a new symbol in
// coordinate 0, the rest of its word chosen greedily to maximise the score.
static void lopsided(int K, int R, std::mt19937 &rng, Best &best) {
    auto draw = [&rng]() { return rng(); };
    for (int b = 2; b <= 3; b++) {
        if (ipw(b, K) < R - 1)
            continue;
        std::vector<W> S;
        for (int i = 0; i < R - 1; i++) {
            W v(K, 0);
            int x = i;
            for (int p = 0; p < K; p++) {
                v[p] = char(p * b + x % b);
                x /= b;
            }
            S.push_back(v);
        }
        for (int trial = 0; trial < 400; trial++) {
            W v = S[draw() % (R - 1)];
            v[0] = char(K * b);
            const int m = static_cast<int>(draw() % 3);
            for (int j = 0; j < m; j++) {
                int p = 1 + static_cast<int>(draw() % (K - 1));
                int q = static_cast<int>(draw() % K);
                v[p] = char(q * b + draw() % b);
            }
            if (!injective(v))
                continue;
            auto T = S;
            T.push_back(v);
            best.add(T, score(T));
        }
    }
}
int main(int argc, char **argv) {
    const long iters = argc > 1 ? atol(argv[1]) : 2000;
    std::mt19937 rng(argc > 2 ? atoi(argv[2]) : 1);
    printf(" K  R mode ");
    for (const char *n : NAME)
        printf(" %9s", n);
    printf("  recurrence\n");
    for (int R : {2,  3,  4,  5,  6,  7,  8,  9,  10, 12, 15,
                  16, 17, 18, 24, 32, 33, 34, 40, 48, 64})
        for (int K : {2, 3, 4, 6, 8, 12, 16, 32}) {
            Best best;
            const bool exact = K * R <= 12;
            if (exact) {
                std::vector<W> S;
                W cur;
                exhaust(K, R, S, cur, 0, best);
            } else {
                long eff = R > 16 || K > 8 ? iters / 4 : iters;
                if (K > 16)
                    eff = std::max(1L, iters / 16);
                climb(K, R, eff, rng, best);
            }
            stars(K, R, best);
            if (!exact)
                lopsided(K, R, rng, best);
            bool ok = true;
            for (const auto &w : best.wit)
                if (!w.empty())
                    ok = ok && recurrence_holds(w);
            printf("%2d %2d %s", K, R, exact ? "all  " : "climb");
            for (double x : best.v)
                printf(" %9.3f", x);
            printf("  %s\n", ok ? "ok" : "FAIL");
            if (getenv("DUMP") && K == 4 && R == 5 && !best.wit[0].empty()) {
                for (const auto &v : best.wit[0]) {
                    printf("    (");
                    for (unsigned char c : v)
                        printf(" %d", c);
                    printf(" )\n");
                }
            }
            for (int col : {4, 10, 13}) {
                const double thr = col == 13 ? 4.0 / 3.0 : 1.0;
                if (best.v[col] > thr + 1e-12 && !best.wit[col].empty()) {
                    printf("WITNESS %s K=%d R=%d ratio=%.9f mode=%s\n",
                           NAME[col], K, R, best.v[col],
                           exact ? "exact" : "climb");
                    for (const auto &v : best.wit[col]) {
                        printf("  (");
                        for (unsigned char c : v)
                            printf(" %d", c);
                        printf(" )\n");
                    }
                }
            }
            fflush(stdout);
        }
}

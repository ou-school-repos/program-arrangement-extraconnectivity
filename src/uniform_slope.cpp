// Checks for docs/k-uniform-slope.md (dimension-uniform collision bound).
// f(m) = max edges of an m-point hypercube set, e(S) = K R - U(S),
// D*(S) = f(R) - e(S), Delta(S) = U(S) - sigma_K(R).
// Mode "arith N": f(a) >= a log2(a)/2 - 0.2076 a and f(a) <= a log2(a)/2 (a <=
// N);
//   K R - f(R) <= sigma_K(R), equality iff R <= 3*2^(K-1); sigma_K(R) <= 3 K R
//   / 4 for R >= 2^K; ceil(log2 R)^2 <= 1.8 R.
// Mode "box d1 d2 ...": every nonempty subset; "rand K n seed": random sets.
// For each set:
//   (U1) every degree in G[S] <= 2 ceil(log2 R) + 6 D*;
//   (U2) if every coordinate has a slice > 7R/8 then D* >= 0.29 R, and
//        Delta >= K R / 8 when R >= 2^K;
//   (U3) every b_q <= 3 + 4 delta*_q, and b_q <= 3 + 8 R^(1/K) + 8 delta_q (K
//   >= 2); (U4) max_c P_c <= max(24 sigma_K(R)/K, 2 Delta)   (K >= 2); (U5)
//   sum_c (longest c-line - 1) <= 44 (sqrt R + Delta) if K <= 4 or R >= 2^K;
//   (U6) D*(P) <= D*(S), Delta(P) <= Delta(S) for the projections P;
//   (U7) X <= 37 CL(R) + 12 D*^2, and X <= R^2;
//   (U8) 3 X <= 2 R if D* = 0, else X <= R (24 log2 D* + 42) + 12 D*^2;
//   (U9) for each z, slicing along the directions of its long lines: every
//        run of steps inside one dyadic scale has sum delta* >= f(N + 1) (N
//        pieces cut off), every drop step has delta* >= f(b) - b + 1, and the
//        sum of all delta* is <= D*;
//   (U10) every degree g in G[S] satisfies
//        D* >= (g/2) log2(g/(2d+1)) - 1.21 g - 0.21 (2d+1) and
//        g <= 64 (2d+1) + 8 D* / log2(2 + D*/(2d+1)), d = ceil(log2 R);
//   (U11) X(S) <= sum_s X(Q_s) + y (1 + maxdeg G[P]) for every q, with y = R
//        minus the largest slice;
//   (U12) X <= R d (128 d + 65) + 48 R D* / log2(D*/(2d+1)) if D* >=
//        16 (2d+1), and X <= R (24 log2 Delta + 42) + 289 R Delta / d if
//        R <= 3*2^(K-1) and Delta >= 1;
//   (U13) X <= R (11000 log2 Delta + 17000) + 4224 Delta^2 if Delta >= 1;
//   (U14) X <= XI(K, R) + 74000 d (d + D*) D*, where for R = 2^r + b,
//        0 <= b <= 2^r, xi(R) = r b - 2 f(b) and XI = xi(R) - max(0, R - 2^K);
//   (U15) for every slice Q of S with projection P and every r <= K:
//        X(Q) + |bd Q in G[P]| <= X(P) + W_r(P) + r |Q| - 2 D(Q),
//        W_r(P) = sum over v in P of max(0, deg(v) - r);
//   (U16) X + W_r <= 4200 d (d + D*) (|h| + 6 D*) where R = 2^r + h;
// and reports the largest X / (CL(R) + Delta^2), and the largest
// X / (R d + R D* / log2(2 + D*/d)) (heavy-path shape with constants 1).
// Mode "stack N": f(sum x) >= sum f(x_i) + sum_i popcount(i) x_i for every
// partition x_0 >= x_1 >= ... of every n <= N.
// Mode "stable N": the partition lemmas behind (U14); see stable().
// Mode "small K rmax n seed": local search for sets with small D* >= 1 and
// large (X - XI)/D*, started from edited binary segments; see small().
// Mode "cut N" (arithmetic inside Lemma 7), "sec4 K n seed" (random sets with
// R > 2^K, K >= 3: anisotropic boxes, slabs, spikes, two boxes); see check4.
// Mode "window K rmax n seed": local search above the ternary range for the
// window 1 <= Delta < K log2 K; reports max (X - X0(R)) K / (R Delta), where
// X0(R) is the largest X found at Delta = 0 (a lower bound for C_max(K, R)).
// Mode "pstab k Rlo Rhi": every partition of R in (Rlo, Rhi] into parts x_0 >=
// x_1 >= ..., with excess t = x_0 + sum sigma_k(x_i) - sigma_{k+1}(R); reports
// max over t >= 1 of dist / t, where dist is the l1 distance (sorted, padded)
// to the nearest partition with t = 0.
// Mode "degree k n seed": the degree lemma (Lemma 28) and its chain of sections.
// Mode "frec Kmax Rmax Dmax [g]": the recursive bound F(K, R, Delta) >= X(S). By
// (eq:u-rec) and |bd Q_s| <= P - a_s, F(1, R, D) = 0 and F(K, R, D) is the max
// over P, parts a_s <= P and deficits D_s of sum (F(K-1, a_s, D_s) + P - a_s),
// subject to P + sum (sigma_{K-1}(a_s) + D_s) = sigma_K(R) + D. Reports, above
// the ternary range, max (F(K,R,D) - F(K,R,0)) K / (R D) over 1 <= D <= Dmax.
// With g > 0 the boundary term is min(P - a_s, g K a_s) (degree cap, heuristic).
// Mode "blocks N n seed": block merging and the slice count b <= 2 2^p +
// 32 4^p a^(1/k) / p + 20 delta / p on slice sizes; see blocks().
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
typedef long long ll;
typedef std::vector<int> Pt;
static std::vector<std::vector<ll>> sg; // sg[k][m] = sigma_k(m)
static std::vector<ll> f;
static ll ipw(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r *= b;
    return r;
}
static void build(int K, int N) {
    f.assign(static_cast<size_t>(N) + 1, 0);
    for (int m = 1; m <= N; ++m)
        f[m] = f[m - 1] + __builtin_popcount(static_cast<unsigned>(m - 1));
    sg.assign(static_cast<size_t>(K) + 1,
              std::vector<ll>(static_cast<size_t>(N) + 1, 0));
    for (int k = 1; k <= K; ++k) {
        ll s = 1, box = 1, u = k;
        int i = 0;
        for (int m = 1; m <= N; ++m) {
            while (m >= box / s * (s + 1)) {
                box = box / s * (s + 1);
                if (++i == k) {
                    i = 0;
                    ++s;
                }
                u = (k - i) * ipw(s + 1, i) * ipw(s, k - i - 1);
                if (i > 0)
                    u += i * ipw(s + 1, i - 1) * ipw(s, k - i);
            }
            sg[k][m] = u + (m > box && k > 1 ? sg[k - 1][m - box] : 0);
        }
    }
}
static int clog(ll a) {
    int d = 0;
    while ((1LL << d) < a)
        ++d;
    return d;
}
static ll fails[17], nsets, nstuck;
static double worst = 0, worstH = 0;
// largest left side / right side of (U13), (U14), (U16) with all constants 1
static double unit13 = 0, unit14 = 0, unit16 = 0;
static ll worstR = 0, worstD = 0;
static ll xi(ll n) { // n >= 1
    int r = 0;
    while ((2LL << r) <= n)
        ++r;
    const ll b = n - (1LL << r);
    return r * b - 2 * f[b];
}
static ll Xi(int K, ll n) {
    return xi(n) - std::max(0LL, n - (K < 40 ? 1LL << K : n));
}
static Pt drop(const Pt &v, int c) {
    Pt w = v;
    w.erase(w.begin() + c);
    return w;
}
static ll usum(const std::set<Pt> &S, int K) {
    ll U = 0;
    for (int c = 0; c < K; ++c) {
        std::set<Pt> p;
        std::transform(S.begin(), S.end(), std::inserter(p, p.end()),
                       [c](const Pt &v) { return drop(v, c); });
        U += static_cast<ll>(p.size());
    }
    return U;
}
// X(S) = sum over w outside S of (directions with a neighbor in S) - 1.
static ll xof(const std::set<Pt> &S, int K) {
    std::vector<std::set<Pt>> line(K);
    std::vector<std::set<int>> val(K);
    for (int c = 0; c < K; ++c)
        for (const Pt &v : S) {
            line[c].insert(drop(v, c));
            val[c].insert(v[c]);
        }
    std::map<Pt, int> cnt;
    for (int c = 0; c < K; ++c)
        for (const Pt &r : line[c])
            for (int y : val[c]) { // only used values can give two directions
                Pt w(static_cast<size_t>(K));
                for (int j = 0; j < K; ++j)
                    w[j] = j == c ? y : r[j < c ? j : j - 1];
                if (!S.count(w))
                    ++cnt[w];
            }
    const ll X = std::accumulate(
        cnt.begin(), cnt.end(), 0LL,
        [](ll acc, const auto &kv) { return acc + kv.second - 1; });
    return X;
}
static std::set<Pt> project(const std::set<Pt> &S, int c) {
    std::set<Pt> P;
    std::transform(S.begin(), S.end(), std::inserter(P, P.end()),
                   [c](const Pt &v) { return drop(v, c); });
    return P;
}
static ll degree(const std::set<Pt> &S, int K, const Pt &z) {
    ll g = 0;
    for (const Pt &v : S) {
        int diff = 0;
        for (int c = 0; c < K && diff < 2; ++c)
            diff += v[c] != z[c];
        g += diff == 1;
    }
    return g;
}
static ll wsum(const std::set<Pt> &S, int K, int r) {
    return std::accumulate(S.begin(), S.end(), 0LL, [&](ll acc, const Pt &z) {
        return acc + std::max(0LL, degree(S, K, z) - r);
    });
}
static ll maxdeg(const std::set<Pt> &S, int K) {
    return std::accumulate(S.begin(), S.end(), 0LL, [&](ll acc, const Pt &z) {
        return std::max(acc, degree(S, K, z));
    });
}
// (U9) for the point z of S; returns the number of failed inequalities.
static ll chain(const std::set<Pt> &S, int K, const Pt &z, ll Ds) {
    ll bad = 0, total = 0, runDelta = 0, runN = 0;
    std::set<Pt> A = S;
    for (int c = 0; c < K; ++c) {
        int len = 0;
        for (const Pt &v : S) {
            int diff = 0;
            for (int j = 0; j < K; ++j)
                diff += j != c && v[j] != z[j];
            len += diff == 0;
        }
        if (len < 2)
            continue;
        std::map<int, ll> sz;
        for (const Pt &v : A)
            ++sz[v[c]];
        const ll n0 = static_cast<ll>(A.size()), b = static_cast<ll>(sz.size());
        const ll ds = std::accumulate(
            sz.begin(), sz.end(),
            static_cast<ll>(project(A, c).size()) - n0 + f[n0],
            [](ll acc, const auto &kv) { return acc - f[kv.second]; });
        total += ds;
        std::set<Pt> B;
        std::copy_if(A.begin(), A.end(), std::inserter(B, B.end()),
                     [&](const Pt &v) { return v[c] == z[c]; });
        const ll n1 = static_cast<ll>(B.size());
        if (clog(n1) < clog(n0)) { // drop step closes the current run
            bad += runDelta < f[runN + 1];
            runDelta = runN = 0;
            bad += ds < f[b] - b + 1;
        } else {
            runDelta += ds;
            runN += b - 1;
        }
        A.swap(B);
    }
    bad += runDelta < f[runN + 1];
    bad += total > Ds;
    return bad;
}
static void check(const std::set<Pt> &S, int K) {
    const ll R = static_cast<ll>(S.size());
    if (R < 2)
        return;
    ++nsets;
    const double eps = 1e-9, r = static_cast<double>(R);
    std::vector<std::map<Pt, int>> line(K);
    std::vector<std::map<int, int>> sl(K);
    ll U = 0, M = 0, lam = 0;
    for (int c = 0; c < K; ++c) {
        int longest = 0;
        for (const Pt &v : S) {
            longest = std::max(longest, ++line[c][drop(v, c)]);
            ++sl[c][v[c]];
        }
        U += static_cast<ll>(line[c].size());
        M = std::max(M, static_cast<ll>(line[c].size()));
        lam += longest - 1;
    }
    const ll Ds = f[R] - (K * R - U), D = U - sg[K][R];
    const bool big = R >= (1LL << K);
    bool stuck = true;
    for (int q = 0; q < K; ++q) {
        ll top = 0;
        const ll P = static_cast<ll>(line[q].size());
        ll ds = P - R + f[R], dl = P - sg[K][R];
        for (const auto &kv : sl[q]) {
            top = std::max(top, static_cast<ll>(kv.second));
            ds -= f[kv.second];
            dl += K > 1 ? sg[K - 1][kv.second] : 0;
        }
        stuck = stuck && 8 * (R - top) < R;
        const ll b = static_cast<ll>(sl[q].size());
        fails[3] += b > 3 + 4 * ds;
        fails[3] += K >= 2 && static_cast<double>(b) >
                                  3 + 8 * std::pow(r, 1.0 / K) +
                                      8 * static_cast<double>(dl) + eps;
        if (K > 1) {
            std::set<Pt> pr;
            std::transform(line[q].begin(), line[q].end(),
                           std::inserter(pr, pr.end()),
                           [](const auto &kv) { return kv.first; });
            const ll up = usum(pr, K - 1);
            fails[6] += f[P] - ((K - 1) * P - up) > Ds || up - sg[K - 1][P] > D;
        }
    }
    for (const Pt &v : S) {
        ll dg = 0;
        for (int c = 0; c < K; ++c)
            dg += line[c][drop(v, c)] - 1;
        fails[1] += dg > 2 * clog(R) + 6 * Ds;
    }
    if (stuck) {
        ++nstuck;
        fails[2] +=
            static_cast<double>(Ds) < 0.29 * r || (big && 8 * D < K * R);
    }
    if (K >= 2)
        fails[4] += static_cast<double>(M) >
                    std::max(24.0 * static_cast<double>(sg[K][R]) / K,
                             2.0 * static_cast<double>(D)) +
                        eps;
    if (K >= 2 && (K <= 4 || big))
        fails[5] += static_cast<double>(lam) >
                    44 * (std::sqrt(r) + static_cast<double>(D));
    // X = sum over w outside S of (directions with a neighbor in S) - 1
    std::map<Pt, int> cnt;
    for (int c = 0; c < K; ++c)
        for (const auto &kv : line[c])
            for (const auto &sv : sl[c]) {
                // only used values can give two directions
                Pt w(static_cast<size_t>(K));
                for (int j = 0; j < K; ++j)
                    w[j] = j == c ? sv.first : kv.first[j < c ? j : j - 1];
                if (!S.count(w))
                    ++cnt[w];
            }
    const ll X = std::accumulate(
        cnt.begin(), cnt.end(), 0LL,
        [](ll acc, const auto &kv) { return acc + kv.second - 1; });
    const ll cl = R * clog(R);
    fails[7] += X > 37 * cl + 12 * Ds * Ds || X > R * R;
    const double es = static_cast<double>(Ds);
    fails[8] += Ds == 0
                    ? 3 * X > 2 * R
                    : static_cast<double>(X) >
                          r * (24 * std::log2(es) + 42) + 12 * es * es + eps;
    // (U9), (U10)
    const int d = clog(R);
    const double a = 2.0 * d + 1, dsd = static_cast<double>(Ds);
    for (const Pt &v : S) {
        fails[9] += chain(S, K, v, Ds);
        const double g = static_cast<double>(degree(S, K, v));
        if (g > 0)
            fails[10] +=
                dsd < 0.5 * g * std::log2(g / a) - 1.21 * g - 0.21 * a - eps;
        fails[10] += g > 64 * a + 8 * dsd / std::log2(2 + dsd / a) + eps;
    }
    // (U11)
    for (int q = 0; q < K && K >= 2; ++q) {
        if (sl[q].size() < 2)
            continue;
        std::map<int, std::set<Pt>> Q;
        for (const Pt &v : S)
            Q[v[q]].insert(v);
        ll sumX = 0, top = 0;
        for (const auto &kv : Q) {
            sumX += xof(kv.second, K);
            top = std::max(top, static_cast<ll>(kv.second.size()));
        }
        fails[11] += X > sumX + (R - top) * (1 + maxdeg(project(S, q), K - 1));
    }
    // (U12)
    if (Ds >= 16 * (2 * d + 1))
        fails[12] +=
            static_cast<double>(X) >
            r * d * (128.0 * d + 65) + 48 * r * dsd / std::log2(dsd / a) + eps;
    if (R <= 3 * (1LL << (K - 1)) && D >= 1)
        fails[12] += static_cast<double>(X) >
                     r * (24 * std::log2(static_cast<double>(D)) + 42) +
                         289.0 * r * static_cast<double>(D) / d + eps;
    if (Ds >= 1) {
        const double h =
            static_cast<double>(X) /
            (r * d + r * dsd / std::log2(2 + dsd / std::max(1, d)));
        worstH = std::max(worstH, h);
    }
    // (U13), (U14), (U16)
    if (D >= 1) {
        const double lg = std::log2(static_cast<double>(D)),
                     sq = static_cast<double>(D * D);
        fails[13] +=
            static_cast<double>(X) > r * (11000 * lg + 17000) + 4224 * sq;
        unit13 = std::max(unit13, static_cast<double>(X) / (r * (lg + 1) + sq));
    }
    const ll poly = d * (d + Ds), gap = X - Xi(K, R);
    fails[14] += gap > 74000 * poly * Ds;
    if (Ds >= 1)
        unit14 = std::max(unit14, static_cast<double>(gap) /
                                      static_cast<double>((d + Ds) * Ds));
    for (int e = d - 1; e <= d; ++e) {
        const ll lhs = X + wsum(S, K, e),
                 rhs = std::abs(R - (1LL << e)) + 6 * Ds;
        fails[16] += lhs > 4200 * poly * rhs;
        if (rhs > 0)
            unit16 = std::max(unit16, static_cast<double>(lhs) /
                                          static_cast<double>(d * rhs));
    }
    // (U15)
    for (int q = 0; q < K && K >= 2; ++q) {
        std::map<int, std::set<Pt>> Q;
        for (const Pt &v : S)
            Q[v[q]].insert(drop(v, q));
        const std::set<Pt> P = project(S, q);
        const ll XP = xof(P, K - 1);
        std::vector<ll> W(static_cast<size_t>(K) + 1);
        for (int e = 0; e <= K; ++e)
            W[e] = wsum(P, K - 1, e);
        for (const auto &kv : Q) {
            const ll n = static_cast<ll>(kv.second.size()),
                     DQ = (K - 1) * n - usum(kv.second, K - 1);
            const ll bd = std::count_if(P.begin(), P.end(), [&](const Pt &w) {
                return !kv.second.count(w) && degree(kv.second, K - 1, w) > 0;
            });
            const ll lhs = xof(kv.second, K - 1) + bd;
            for (int e = 0; e <= K; ++e)
                fails[15] += lhs > XP + W[e] + e * n - 2 * DQ;
        }
    }
    const double ratio =
        static_cast<double>(X) / static_cast<double>(cl + D * D);
    if (ratio > worst) {
        worst = ratio;
        worstR = R;
        worstD = D;
    }
}
// ---- Section 4 (R > 2^K) ----
static ll f4[5], n4[5]; // failures and cases: Lemma 7 (a >= 10^k), 7 (all),
                        // Lemma 9, Proposition 10, Lemma 24 (k >= 4)
static double w4[5];    // largest left side / right side
static double unit10;   // largest L_q / (R + E^2 - sum E_s^2)
static double unit24;   // largest Lambda / (sqrt(R) + Delta(P) / k)
static void rec4(int i, double lhs, double rhs) {
    ++n4[i];
    f4[i] += lhs > rhs + 1e-6;
    w4[i] = std::max(w4[i], lhs / rhs);
}
struct Geo { // lines and projections of a set in dimension k
    ll a = 0, U = 0, M = 0, lam = 0;
    std::vector<std::vector<std::vector<int>>> lines; // [c][line] -> point ids
    std::vector<std::vector<int>> on;                 // [c][point] -> line
    Geo(const std::vector<Pt> &Q, int k) : a(static_cast<ll>(Q.size())) {
        lines.resize(k);
        on.assign(k, std::vector<int>(Q.size()));
        for (int c = 0; c < k; ++c) {
            std::map<Pt, int> id;
            size_t top = 0;
            for (size_t i = 0; i < Q.size(); ++i) {
                const auto it =
                    id.emplace(drop(Q[i], c), static_cast<int>(id.size()))
                        .first;
                if (it->second == static_cast<int>(lines[c].size()))
                    lines[c].emplace_back();
                lines[c][it->second].push_back(static_cast<int>(i));
                on[c][i] = it->second;
                top = std::max(top, lines[c][it->second].size());
            }
            const ll P = static_cast<ll>(id.size());
            U += P;
            M = std::max(M, P);
            lam += static_cast<ll>(top) - 1;
        }
    }
};
static void lemma7(const Geo &g, int k) {
    const double rhs = 24.0 * static_cast<double>(sg[k][g.a]) / k +
                       2.0 * static_cast<double>(g.U - sg[k][g.a]);
    rec4(1, static_cast<double>(g.M), rhs);
    if (g.a >= ipw(10, k))
        rec4(0, static_cast<double>(g.M), rhs);
}
static void check4(const std::set<Pt> &S, int K) {
    const std::vector<Pt> V(S.begin(), S.end());
    const ll R = static_cast<ll>(V.size());
    if (K < 3 || R <= (1LL << K))
        return;
    ++nsets;
    const int k = K - 1;
    const Geo g(V, K);
    const double E = static_cast<double>(g.U - sg[K][R]),
                 r = static_cast<double>(R);
    lemma7(g, K);
    for (int q = 0; q < K; ++q) {
        std::set<Pt> pr;
        std::map<int, std::vector<Pt>> sl;
        for (const Pt &v : V) {
            pr.insert(drop(v, q));
            sl[v[q]].push_back(drop(v, q));
        }
        const std::vector<Pt> P(pr.begin(), pr.end());
        const Geo gp(P, k);
        lemma7(gp, k);
        rec4(2, static_cast<double>(gp.lam),
             44 * (std::sqrt(r) + static_cast<double>(gp.U - sg[k][gp.a])));
        if (k >= 4) {
            const double dp = static_cast<double>(gp.U - sg[k][gp.a]) / k,
                         lam = static_cast<double>(gp.lam);
            rec4(4, lam, 600 * std::sqrt(r) + 2560 * dp);
            unit24 = std::max(unit24, lam / (std::sqrt(r) + dp));
        }
        const size_t top =
            std::max_element(sl.begin(), sl.end(),
                             [](const auto &x, const auto &y) {
                                 return x.second.size() < y.second.size();
                             })
                ->second.size();
        if (8 * (R - static_cast<ll>(top)) < R)
            continue;
        // L_q: points of P outside Q_s on a common line of P with Q_s
        double L = 0, sq = 0;
        std::vector<int> seen(P.size(), -1);
        int stamp = 0;
        for (const auto &kv : sl) {
            const double Es = static_cast<double>(Geo(kv.second, k).U -
                                                  sg[k][kv.second.size()]);
            sq += Es * Es;
            std::vector<int> ids(kv.second.size());
            std::transform(kv.second.begin(), kv.second.end(), ids.begin(),
                           [&P](const Pt &v) {
                               return static_cast<int>(
                                   std::lower_bound(P.begin(), P.end(), v) -
                                   P.begin());
                           });
            for (int i : ids)
                seen[i] = stamp;
            for (int c = 0; c < k; ++c) {
                std::set<int> ls;
                std::transform(ids.begin(), ids.end(),
                               std::inserter(ls, ls.end()),
                               [&gp, c](int i) { return gp.on[c][i]; });
                for (int l : ls)
                    for (int x : gp.lines[c][l])
                        if (seen[x] != stamp) {
                            seen[x] = stamp;
                            ++L;
                        }
            }
            ++stamp;
        }
        rec4(3, L, 2115 * r + 4224 * (E * E - sq));
        unit10 = std::max(unit10, L / (r + E * E - sq));
    }
}
static std::set<Pt> random4(int K, std::mt19937 &g) {
    auto rnd = [&](int m) {
        return static_cast<int>(g() % static_cast<unsigned>(m));
    };
    std::set<Pt> S;
    const int cap = 200 << rnd(5), boxes = 1 + (rnd(3) == 0);
    for (int b = 0; b < boxes; ++b) {
        Pt dim(K, 1), p(K, 0);
        ll V = 1;
        const bool flat = rnd(3) == 0; // one or two directions grow faster
        const int fast = rnd(K);
        for (int t = 0; t < 400; ++t) {
            const int c = flat && rnd(3) > 0 ? fast : rnd(K);
            if (V / dim[c] * (dim[c] + 1) > cap)
                continue;
            V = V / dim[c] * (dim[c] + 1);
            ++dim[c];
        }
        const int keep = rnd(3) == 0 ? 30 + rnd(70) : 100;
        for (;;) {
            if (rnd(100) < keep) {
                Pt v = p;
                std::transform(v.begin(), v.end(), v.begin(),
                               [b](int x) { return x + 100000 * b; });
                S.insert(v);
            }
            int c = 0;
            while (c < K && ++p[c] == dim[c])
                p[c++] = 0;
            if (c == K)
                break;
        }
    }
    const int spikes = rnd(K + 1), len = 1 + rnd(1 << rnd(9));
    for (int s = 0; s < spikes; ++s) { // long lines, one per direction
        Pt v(K, 0);
        if (rnd(2))
            v[(s + 1) % K] = 1;
        for (int j = 0; j < len; ++j) {
            v[s] = 1000 + j;
            S.insert(v);
        }
    }
    return S;
}
// Cutting claim: for 10^j <= A <= N some A1 + A2 = A, both <= 0.63 A, has
// sigma_j(A1) + sigma_j(A2) - sigma_j(A) <= 1.24 A / A^(1/j). Then Lemma 7 for
// a slice partition into parts M, ..., M, rest (a <= N, a >= 10^k).
static int cut(int N) {
    build(6, N);
    ll bad = 0, cases = 0, bad7 = 0, cases7 = 0;
    for (int j = 1; j <= 6; ++j)
        for (ll A = ipw(10, j); A <= N; A += 1 + A / 5000) {
            const double rhs =
                1.24 * std::pow(static_cast<double>(A), 1 - 1.0 / j) + 1e-6;
            bool ok = false;
            for (ll x = (A + 1) / 2; !ok && 100 * x <= 63 * A; x += 1 + A / 500)
                ok = static_cast<double>(sg[j][x] + sg[j][A - x] - sg[j][A]) <=
                     rhs;
            ++cases;
            bad += !ok;
        }
    for (int k = 2; k <= 6; ++k)
        for (ll a = ipw(10, k); a <= N; a += 1 + a / 2000)
            for (ll M = std::max(1LL, sg[k][a] / k); M <= a; M += 1 + M / 20) {
                const ll D = std::max(0LL, M + a / M * sg[k - 1][M] +
                                               sg[k - 1][a % M] - sg[k][a]);
                ++cases7;
                bad7 += k * M > 24 * sg[k][a] + 2 * k * D;
            }
    printf("cut N=%d: claim %lld/%lld failures, Lemma 7 profile %lld/%lld\n", N,
           bad, cases, bad7, cases7);
    return bad + bad7 != 0;
}
// Partition lemmas behind (U14). G(a, b) = f(a+b) - f(a) - f(b) - min(a, b).
//  (P1) b <= 2^r <= a < 2^(r+1), u = a - 2^r: G >= min(u, b) if u + b <= 2^r,
//       G >= min(2^(r+1) - a, 2^r - b) if u + b >= 2^r;
//  (P2) b <= a, 2^r <= a < 2^(r+1), v = max(0, 2^r - b) <= 2^(r-1):
//       xi(a) + xi(b) + a - b <= xi(a+b) + 2 G + v;
//  (P3) |xi(n+1) - xi(n)| < max(1, ceil(log2(n+1)));
//  (P4) parts x0 >= x1 >= ... of n <= 45, t = x0 - n + f(n) - sum f(x_i):
//       sum_{i>=3} x_i <= 2 t, G(x0, x1) <= t, and if x2 > t then
//       x0 - x1 <= t and x0 + x1 is within 2 t of a power of 2.
static int stable(int N) {
    build(1, 2 * N + 2);
    ll bad[5] = {0, 0, 0, 0, 0}, cases = 0, parts = 0;
    auto G = [](ll a, ll b) { return f[a + b] - f[a] - f[b] - std::min(a, b); };
    for (ll a = 1; a <= N; ++a) {
        ll p = 1;
        while (2 * p <= a)
            p *= 2;
        bad[3] += std::abs(xi(a + 1) - xi(a)) >= std::max(1, clog(a + 1));
        for (ll b = 1; b <= a; ++b) {
            const ll g = G(a, b), u = a - p, v = std::max(0LL, p - b);
            ++cases;
            if (b <= p) {
                bad[1] += u + b <= p && g < std::min(u, b);
                bad[1] += u + b >= p && g < std::min(2 * p - a, p - b);
            }
            if (2 * v <= p)
                bad[2] += xi(a) + xi(b) + a - b > xi(a + b) + 2 * g + v;
        }
    }
    std::vector<ll> x;
    auto rec = [&](auto &&self, ll rest, ll cap) -> void {
        if (rest == 0) {
            const ll n = std::accumulate(x.begin(), x.end(), 0LL);
            const ll t = std::accumulate(x.begin(), x.end(), x[0] - n + f[n],
                                         [](ll c, ll y) { return c - f[y]; });
            const ll tail =
                x.size() > 3 ? std::accumulate(x.begin() + 3, x.end(), 0LL) : 0;
            ++parts;
            bad[4] += t < 0 || tail > 2 * t;
            bad[4] += x.size() > 1 && G(x[0], x[1]) > t;
            if (x.size() > 2 && x[2] > t) {
                const ll A = x[0] + x[1];
                ll p = 1;
                while (2 * p <= A)
                    p *= 2;
                bad[4] += x[0] - x[1] > t || std::min(A - p, 2 * p - A) > 2 * t;
            }
            return;
        }
        for (ll y = std::min(rest, cap); y >= 1; --y) {
            x.push_back(y);
            self(self, rest - y, y);
            x.pop_back();
        }
    };
    for (ll n = 1; n <= 45; ++n)
        rec(rec, n, n);
    printf("stable N=%d: %lld pairs, %lld partitions; failures P1 %lld P2 %lld "
           "P3 %lld P4 %lld\n",
           N, cases, parts, bad[1], bad[2], bad[3], bad[4]);
    return bad[1] + bad[2] + bad[3] + bad[4] != 0;
}
// Hill climbing on (X - XI) / D* with 1 <= D* < d^2, points moved one at a
// time. Prints, per scale d, the largest (X - XI)/(D* R/d) and
// (X - XI)/(D* (d + D*)).
static int small(int K, int rmax, int n, unsigned seed) {
    std::mt19937 g(seed);
    auto rnd = [&](int m) {
        return static_cast<int>(g() % static_cast<unsigned>(m));
    };
    build(K, 2 * rmax);
    struct Best {
        double slope = -1e9, poly = -1e9;
        ll R = 0, D = 0, gap = 0;
    };
    std::map<int, Best> best;
    ll bad = 0, seen = 0;
    auto score = [&](const std::set<Pt> &S) {
        const ll R = static_cast<ll>(S.size());
        const int d = clog(R);
        const ll Ds = f[R] - (K * R - usum(S, K)), gap = xof(S, K) - Xi(K, R);
        ++seen;
        bad += Ds == 0 ? gap > 0 : gap > 74000 * d * (d + Ds) * Ds;
        if (Ds < 1 || Ds >= d * d)
            return -1e9;
        const double q = static_cast<double>(gap) / static_cast<double>(Ds),
                     sl = q * d / static_cast<double>(R);
        Best &b = best[d];
        b.poly = std::max(b.poly, q / static_cast<double>(d + Ds));
        if (sl > b.slope) {
            b.slope = sl;
            b.R = R;
            b.D = Ds;
            b.gap = gap;
        }
        return q;
    };
    for (int it = 0; it < n; ++it) {
        const int R = 4 + rnd(rmax - 3), base = std::min(K, clog(R));
        std::set<Pt> S;
        for (int i = 0; i < R; ++i) { // binary segment, third layer on top
            Pt v(K, 0);
            for (int c = 0; c < base; ++c)
                v[c] = i >> c & 1;
            if (i >> base)
                v[base - 1] = 1 + (i >> base);
            S.insert(v);
        }
        auto edit = [&](std::set<Pt> &T) {
            auto a = T.begin(), b = T.begin();
            std::advance(a, rnd(static_cast<int>(T.size())));
            std::advance(b, rnd(static_cast<int>(T.size())));
            Pt v = *b;
            const int k = 1 + rnd(3);
            for (int j = 0; j < k; ++j)
                v[rnd(K)] = rnd(4);
            if (T.count(v))
                return;
            T.erase(a);
            T.insert(v);
        };
        const int start = rnd(6);
        for (int j = 0; j < start; ++j)
            edit(S);
        double cur = score(S);
        for (int step = 0; step < 60; ++step) {
            std::set<Pt> T = S;
            edit(T);
            const double c = score(T);
            if (c >= cur || rnd(20) == 0) {
                S.swap(T);
                cur = c;
            }
        }
    }
    printf("small K=%d: %lld sets, %lld failures of (U14)\n", K, seen, bad);
    for (const auto &kv : best)
        printf("  d=%2d: max gap/(D* R/d) = %.3f (R=%lld D*=%lld gap=%lld), "
               "max gap/(D*(d+D*)) = %.3f\n",
               kv.first, kv.second.slope, kv.second.R, kv.second.D,
               kv.second.gap, kv.second.poly);
    return bad != 0;
}
static int window(int K, int rmax, int n, unsigned seed) {
    std::mt19937 g(seed);
    auto rnd = [&](int m) {
        return static_cast<int>(g() % static_cast<unsigned>(m));
    };
    const ll lo = 3LL << (K - 1);
    if (K < 2 || rmax <= lo) { // else R below is drawn from an empty range
        fprintf(stderr, "window needs K >= 2 and rmax > 3 * 2^(K-1) = %lld\n",
                lo);
        return 2;
    }
    build(K, 2 * rmax);
    const double top = K * std::log2(static_cast<double>(K));
    std::map<ll, ll> x0;                // R -> best X at Delta = 0
    std::map<std::pair<ll, ll>, ll> xd; // (R, Delta) -> best X
    auto score = [&](const std::set<Pt> &S, int phase) {
        const ll R = static_cast<ll>(S.size()), D = usum(S, K) - sg[K][R],
                 X = xof(S, K);
        if (D == 0) {
            ll &b = x0[R];
            b = std::max(b, X);
        } else if (D < top) {
            ll &b = xd[{R, D}];
            b = std::max(b, X);
        }
        // phase 0: maximize X at Delta = 0; phase 1: X with small Delta
        if (phase == 0)
            return static_cast<double>(X) - 1e3 * static_cast<double>(D);
        return D >= 1 && D < top
                   ? static_cast<double>(X - x0[R]) / static_cast<double>(D)
                   : -1e9 - static_cast<double>(D);
    };
    for (int it = 0; it < n; ++it) {
        const int R =
            static_cast<int>(lo) + 1 + rnd(rmax - static_cast<int>(lo));
        std::set<Pt> S;
        // optimal-shape start: points of a closed box in cube order (mixed
        // radix with side s or s+1), truncated to R points
        int s = 2;
        while (ipw(s + 1, K) <= R)
            ++s;
        for (int i = 0; static_cast<int>(S.size()) < R; ++i) {
            Pt v(K, 0);
            int y = i;
            for (int c = 0; c < K; ++c) {
                v[c] = y % (s + 1);
                y /= s + 1;
            }
            S.insert(v);
        }
        auto edit = [&](std::set<Pt> &T) {
            auto a = T.begin(), b = T.begin();
            std::advance(a, rnd(static_cast<int>(T.size())));
            std::advance(b, rnd(static_cast<int>(T.size())));
            Pt v = *b;
            const int k = 1 + rnd(2);
            for (int j = 0; j < k; ++j)
                v[rnd(K)] = rnd(s + 3);
            if (T.count(v))
                return;
            T.erase(a);
            T.insert(v);
        };
        for (int phase = 0; phase < 2; ++phase) {
            double cur = score(S, phase);
            for (int step = 0; step < 300; ++step) {
                std::set<Pt> T = S;
                edit(T);
                const double c = score(T, phase);
                if (c >= cur || rnd(30) == 0) {
                    S.swap(T);
                    cur = c;
                }
            }
        }
    }
    double worstQ = -1e9;
    ll wR = 0, wD = 0, wX = 0;
    for (const auto &kv : xd) {
        const ll R = kv.first.first, D = kv.first.second;
        if (!x0.count(R))
            continue;
        const double q = static_cast<double>(kv.second - x0[R]) * K /
                         (static_cast<double>(R) * static_cast<double>(D));
        if (q > worstQ) {
            worstQ = q;
            wR = R;
            wD = D;
            wX = kv.second;
        }
    }
    printf("window K=%d R in (%lld, %d]: %zu (R, Delta) cells, max (X - X0) K "
           "/ (R Delta) = %.3f at R=%lld Delta=%lld X=%lld X0=%lld\n",
           K, lo, rmax, xd.size(), worstQ, wR, wD, wX, wR ? x0[wR] : 0);
    return 0;
}
static int pstab(int k, int lo, int hi) {
    build(k + 1, hi + 1);
    double worstQ = 0;
    ll wR = 0, wt = 0, wd = 0, cases = 0;
    std::vector<int> x;
    std::vector<std::vector<int>> opt, all;
    std::vector<ll> ex;
    for (int R = lo + 1; R <= hi; ++R) {
        all.clear();
        ex.clear();
        opt.clear();
        auto rec = [&](auto &&self, int rest, int cap, ll acc) -> void {
            if (rest == 0) {
                const ll t = x[0] + acc - sg[k + 1][R];
                all.push_back(x);
                ex.push_back(t);
                if (t == 0)
                    opt.push_back(x);
                return;
            }
            for (int v = std::min(rest, cap); v >= 1; --v) {
                x.push_back(v);
                self(self, rest - v, v, acc + sg[k][v]);
                x.pop_back();
            }
        };
        rec(rec, R, R, 0);
        for (size_t i = 0; i < all.size(); ++i) {
            if (ex[i] < 1)
                continue;
            ++cases;
            ll best = 1LL << 60;
            for (const auto &y : opt) {
                ll dd = 0;
                const size_t m = std::max(y.size(), all[i].size());
                for (size_t j = 0; j < m; ++j)
                    dd += std::abs((j < y.size() ? y[j] : 0) -
                                   (j < all[i].size() ? all[i][j] : 0));
                best = std::min(best, dd);
            }
            const double q = static_cast<double>(best) / ex[i];
            if (q > worstQ) {
                worstQ = q;
                wR = R;
                wt = ex[i];
                wd = best;
            }
        }
    }
    printf("pstab k=%d R in (%d, %d]: %lld partitions with t >= 1, max dist/t "
           "= %.3f (R=%lld t=%lld dist=%lld)\n",
           k, lo, hi, cases, worstQ, wR, wt, wd);
    return 0;
}
static int frec(int Kmax, int Rmax, int Dmax, int gmul) {
    build(Kmax, Rmax + 1);
    const ll NEG = -(1LL << 50);
    // F[R][D] for the previous dimension; dimension 1: X = 0
    std::vector<std::vector<ll>> F(Rmax + 1, std::vector<ll>(Dmax + 1, 0));
    for (int K = 2; K <= Kmax; ++K) {
        // boundary of a slice of a points in G[P]: at most P - a, and at most
        // a times a degree cap gmul * K when gmul > 0 (a heuristic cap)
        auto bdry = [&](ll P, ll a) {
            return gmul > 0 ? std::min(P - a, a * gmul * K) : P - a;
        };
        std::vector<std::vector<ll>> G(Rmax + 1,
                                       std::vector<ll>(Dmax + 1, NEG));
        std::vector<ll> m(Rmax + 1); // min sum sigma_{K-1} with parts <= P
        for (int P = 1; P <= Rmax; ++P) {
            // knapsack: H[r][c], c = sum(sigma(a) + D_a) - m(r)
            std::fill(m.begin(), m.end(), 1LL << 50);
            m[0] = 0;
            for (int rr = 1; rr <= Rmax; ++rr)
                for (int a = 1; a <= std::min(P, rr); ++a)
                    m[rr] = std::min(m[rr], m[rr - a] + sg[K - 1][a]);
            std::vector<std::vector<ll>> H(Rmax + 1,
                                           std::vector<ll>(Dmax + 1, NEG));
            H[0][0] = 0;
            for (int rr = 1; rr <= Rmax; ++rr)
                for (int a = 1; a <= std::min(P, rr); ++a)
                    for (int c0 = 0; c0 <= Dmax; ++c0) {
                        const ll h0 = H[rr - a][c0];
                        if (h0 == NEG)
                            continue;
                        const ll base =
                            m[rr - a] + c0 + sg[K - 1][a] - m[rr];
                        for (int da = 0; base + da <= Dmax; ++da) {
                            const ll v = F[a][da];
                            if (v == NEG)
                                continue;
                            ll &h = H[rr][base + da];
                            h = std::max(h, h0 + v + bdry(P, a));
                        }
                    }
            for (int R = P; R <= Rmax; ++R) {
                const ll t0 = P + m[R] - sg[K][R]; // >= 0 by (eq:u-part)
                if (t0 < 0) {
                    printf("negative excess K=%d R=%d P=%d\n", K, R, P);
                    return 1;
                }
                for (int c = 0; c + t0 <= Dmax; ++c)
                    if (H[R][c] != NEG)
                        G[R][c + t0] = std::max(G[R][c + t0], H[R][c]);
            }
        }
        // cap by X <= R^2
        for (int R = 1; R <= Rmax; ++R)
            for (int D = 0; D <= Dmax; ++D)
                if (G[R][D] != NEG)
                    G[R][D] = std::min(G[R][D], static_cast<ll>(R) * R);
        F.swap(G);
        double worstQ = 0;
        int wR = 0, wD = 0;
        for (int R = (3 << (K - 1)) + 1; R <= Rmax; ++R)
            for (int D = 1; D <= Dmax; ++D)
                if (F[R][D] != NEG) {
                    const double q = static_cast<double>(F[R][D] - F[R][0]) *
                                     K / (static_cast<double>(R) * D);
                    if (q > worstQ) {
                        worstQ = q;
                        wR = R;
                        wD = D;
                    }
                }
        printf("K=%d: F(K,R,0) for R=1..min(Rmax,40):", K);
        for (int R = 1; R <= std::min(Rmax, 40); ++R)
            printf(" %lld", F[R][0]);
        printf("\n  above ternary: max (F(R,D)-F(R,0)) K/(R D) = %.3f at R=%d "
               "D=%d (F=%lld, F0=%lld)\n",
               worstQ, wR, wD, wR ? F[wR][wD] : 0, wR ? F[wR][0] : 0);
    }
    return 0;
}
// Slice sizes x_1, ..., x_b <= P in dimension k, sum a, with excess
// delta = P + sum sigma_{k-1}(x_i) - sigma_k(a). (a) merging 2^p parts, each
// >= y, along a binary tree gains >= (p 2^p / 4) y^((k-2)/(k-1)); (b) the slice
// count for every p <= k - 1. Families: equal sizes, singletons with one large
// slice, sizes just above P / 2^p, geometric sizes, random.
static int blocks(int N, int n, unsigned seed) {
    const int K = 16;
    build(K, N);
    std::mt19937 g(seed);
    auto rnd = [&](int m) {
        return static_cast<int>(g() % static_cast<unsigned>(m));
    };
    ll badA = 0, badB = 0, neg = 0, nA = 0, nB = 0;
    double low = 1e18, unit[5] = {};
    for (int it = 0; it < n; ++it) {
        const int k = 2 + rnd(K - 1), fam = it % 5;
        const int P = 1 + rnd(1 << (1 + rnd(clog(N) - 1)));
        const int want = 1 + rnd(1 << (1 + rnd(clog(N) - 1))),
                  y = std::max(1, P >> rnd(k));
        std::vector<int> x;
        ll a = 0;
        for (int i = 0; i < want; ++i) {
            int v = 1;
            if (fam == 0)
                v = y;
            else if (fam == 1)
                v = i == 0 ? P : 1;
            else if (fam == 2)
                v = std::min(P, y + 1);
            else if (fam == 3)
                v = std::max(1, P >> (i % (clog(P) + 1)));
            else
                v = 1 + rnd(P);
            if (a + v > N)
                break;
            x.push_back(v);
            a += v;
        }
        if (x.empty())
            continue;
        ll d = P - sg[k][a];
        d = std::accumulate(x.begin(), x.end(), d,
                            [k](ll acc, int v) { return acc + sg[k - 1][v]; });
        neg += d < 0;
        const double root = std::pow(static_cast<double>(a), 1.0 / k),
                     b = static_cast<double>(x.size());
        for (int p = 1; p < k; ++p) {
            const double e = std::pow(2.0, p), dp = static_cast<double>(d) / p;
            ++nB;
            badB += b > 2 * e + 32 * e * e * root / p + 20 * dp + 1e-6;
            unit[fam] = std::max(unit[fam], b / (e + e * e * root / p + dp));
            if ((1LL << p) > static_cast<ll>(x.size()))
                continue;
            const auto last = x.begin() + (1LL << p);
            const int m = *std::min_element(x.begin(), last);
            const ll sum = std::accumulate(x.begin(), last, 0LL);
            ll gain = -sg[k - 1][sum];
            gain = std::accumulate(x.begin(), last, gain, [k](ll acc, int v) {
                return acc + sg[k - 1][v];
            });
            const double rhs =
                p * e / 4 *
                std::pow(static_cast<double>(m), (k - 2.0) / (k - 1.0));
            ++nA;
            badA += static_cast<double>(gain) < rhs - 1e-6;
            low = std::min(low, static_cast<double>(gain) / rhs);
        }
    }
    printf("blocks N=%d: gain %lld cases, %lld failures, min lhs/rhs %.3f; "
           "count %lld cases, %lld failures; negative excess %lld\n",
           N, nA, badA, low, nB, badB, neg);
    printf("  count with constants 1, by family: %.3f %.3f %.3f %.3f %.3f\n",
           unit[0], unit[1], unit[2], unit[3], unit[4]);
    return badA + badB + neg != 0;
}
// The degree lemma. Along the chain of sections through z that always cuts the
// direction with the smallest projection: (a) |A_{j-1}| <= 1.5 |A_j|^(1-1/j) +
// Delta(P)/j; (b) deg(z) <= 110 k p^(1/k) + 276 Delta(P); (c) the sum of the
// |A_j|^(1/j) is <= 13.4 k p^(1/k) + 34 Delta(P).
static int degmode(int k, int n, unsigned seed) {
    build(k, 20000);
    std::mt19937 g(seed);
    ll bad[3] = {}, pts = 0;
    double unit = 0, unitS = 0;
    for (int it = 0; it < n; ++it) {
        std::set<Pt> P = random4(k, g);
        if (it % 3 == 0) { // add a long line through a point of the set
            Pt v = *P.begin();
            const int c = static_cast<int>(g() % static_cast<unsigned>(k));
            const int len = 1 + static_cast<int>(g() % 60);
            for (int i = 0; i < len; ++i) {
                v[c] = i;
                P.insert(v);
            }
        }
        const double p = static_cast<double>(P.size());
        const double D =
            static_cast<double>(usum(P, k) - sg[k][static_cast<int>(P.size())]);
        const double box = k * std::pow(p, 1.0 / k);
        // the point of largest degree and four random ones
        std::vector<Pt> zs;
        ll top = -1;
        for (const Pt &z : P) {
            const ll d = degree(P, k, z);
            if (d > top) {
                top = d;
                zs.assign(1, z);
            }
        }
        const std::vector<Pt> all(P.begin(), P.end());
        for (int i = 0; i < 4; ++i)
            zs.push_back(all[g() % all.size()]);
        for (const Pt &z : zs) {
            ++pts;
            const double dg = static_cast<double>(degree(P, k, z));
            bad[1] += dg > 110 * box + 276 * D;
            unit = std::max(unit, dg / (box + D));
            std::set<Pt> A = P;
            std::vector<int> free(k);
            for (int c = 0; c < k; ++c)
                free[c] = c;
            double sum = 0;
            for (int j = k; j >= 1; --j) {
                const double a = static_cast<double>(A.size());
                sum += std::pow(a, 1.0 / j);
                int bc = 0;
                size_t bp = static_cast<size_t>(-1);
                for (int i = 0; i < j; ++i) {
                    const size_t q = project(A, free[i]).size();
                    if (q < bp) {
                        bp = q;
                        bc = i;
                    }
                }
                const int c = free[bc];
                std::set<Pt> B;
                for (const Pt &v : A)
                    if (v[c] == z[c])
                        B.insert(v);
                free.erase(free.begin() + bc);
                bad[0] += static_cast<double>(B.size()) >
                          1.5 * std::pow(a, 1 - 1.0 / j) + D / j + 1e-9;
                A.swap(B);
            }
            bad[2] += sum > 13.4 * box + 34 * D;
            unitS = std::max(unitS, sum / (box + D));
        }
    }
    printf("degree k=%d: %lld points; failures: chain %lld, degree %lld, sum "
           "%lld; with constants 1: degree %.3f, sum %.3f\n",
           k, pts, bad[0], bad[1], bad[2], unit, unitS);
    return bad[0] + bad[1] + bad[2] != 0;
}
int main(int argc, char **argv) {
    const std::string mode = argc > 1 ? argv[1] : "arith";
    if (mode == "arith") {
        const int N = argc > 2 ? atoi(argv[2]) : 200000;
        build(12, N);
        ll bad = 0, bad27 = 0; // bad27: sigma_k(a) <= (3/2) k a^((k-1)/k)
        double top27 = 0;
        int k27 = 0, a27 = 0;
        for (int a = 1; a <= N; ++a) {
            const double h = 0.5 * a * std::log2(static_cast<double>(a));
            const double v = static_cast<double>(f[a]);
            bad += v > h + 1e-6 || v < h - 0.2076 * a - 1e-6;
            bad += static_cast<double>(clog(a)) * clog(a) > 1.8 * a + 1e-9;
            for (ll k = 1; k <= 12; ++k) {
                const ll low = k * a - f[a];
                bad += sg[k][a] < low ||
                       (a <= 3 * (1LL << (k - 1))) != (sg[k][a] == low);
                bad += a >= (1LL << k) && 4 * sg[k][a] > 3 * k * a;
                const double kk = static_cast<double>(k),
                             q = static_cast<double>(sg[k][a]) /
                                 (kk * std::pow(a, (kk - 1) / kk));
                bad27 += q > 1.5;
                if (q > top27) {
                    top27 = q;
                    k27 = static_cast<int>(k);
                    a27 = a;
                }
            }
        }
        printf("arith N=%d: %lld failures\n", N, bad);
        printf("  sigma_k(a) <= 1.5 k a^((k-1)/k): %lld failures, max ratio "
               "%.4f at k=%d, a=%d\n",
               bad27, top27, k27, a27);
        return bad + bad27 != 0;
    }
    if (mode == "stack") { // all partitions of n <= N, parts decreasing
        const int N = argc > 2 ? atoi(argv[2]) : 40;
        build(1, N);
        ll bad = 0, cases = 0;
        std::vector<int> x;
        // rec(rest, cap): extend x by parts <= cap summing to rest
        auto rec = [&](auto &&self, int rest, int cap) -> void {
            if (rest == 0) {
                ll lhs = 0, n = 0;
                for (size_t i = 0; i < x.size(); ++i) {
                    lhs +=
                        f[x[i]] + __builtin_popcount(static_cast<unsigned>(i)) *
                                      static_cast<ll>(x[i]);
                    n += x[i];
                }
                ++cases;
                bad += f[n] < lhs;
                return;
            }
            for (int p = std::min(rest, cap); p >= 1; --p) {
                x.push_back(p);
                self(self, rest - p, p);
                x.pop_back();
            }
        };
        for (int n = 1; n <= N; ++n)
            rec(rec, n, n);
        printf("stack N=%d: %lld partitions, %lld failures\n", N, cases, bad);
        return bad != 0;
    }
    if (mode == "stable")
        return stable(argc > 2 ? atoi(argv[2]) : 3000);
    if (mode == "small")
        return small(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]),
                     static_cast<unsigned>(atoi(argv[5])));
    if (mode == "cut")
        return cut(argc > 2 ? atoi(argv[2]) : 2000000);
    if (mode == "window")
        return window(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]),
                      static_cast<unsigned>(atoi(argv[5])));
    if (mode == "degree")
        return degmode(atoi(argv[2]), atoi(argv[3]),
                       static_cast<unsigned>(atoi(argv[4])));
    if (mode == "pstab")
        return pstab(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]));
    if (mode == "frec")
        return frec(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]),
                    argc > 5 ? atoi(argv[5]) : 0);
    if (mode == "blocks")
        return blocks(atoi(argv[2]), atoi(argv[3]),
                      static_cast<unsigned>(atoi(argv[4])));
    if (mode == "sec4") {
        const int K = atoi(argv[2]), n = atoi(argv[3]);
        std::mt19937 g(static_cast<unsigned>(atoi(argv[4])));
        build(K, 20000);
        for (int it = 0; it < n; ++it)
            check4(random4(K, g), K);
        const char *name[5] = {"Lemma 7 (a >= 10^k)", "Lemma 7 (all)",
                               "Lemma 9", "Prop 10", "Lemma 24"};
        printf("sec4 K=%d: %lld sets with R > 2^K\n", K, nsets);
        ll bad = 0;
        for (int i = 0; i < 5; ++i) {
            printf("  %-20s %lld cases, %lld failures, max lhs/rhs %.4f\n",
                   name[i], n4[i], f4[i], w4[i]);
            bad += f4[i];
        }
        printf("  Prop 10 with both constants 1: max lhs/rhs %.4f\n", unit10);
        printf("  Lemma 24 with both constants 1: max lhs/rhs %.4f\n", unit24);
        return bad != 0;
    }
    if (mode == "box") {
        const int K = argc - 2;
        std::vector<int> d(K);
        int V = 1;
        for (int c = 0; c < K; ++c)
            V *= d[c] = atoi(argv[2 + c]);
        build(K, V + 1);
        std::vector<Pt> all;
        for (int x = 0; x < V; ++x) {
            Pt p(K);
            int y = x;
            for (int c = 0; c < K; ++c) {
                p[c] = y % d[c];
                y /= d[c];
            }
            all.push_back(p);
        }
        for (ll m = 1; m < (1LL << V); ++m) {
            std::set<Pt> S;
            for (int x = 0; x < V; ++x)
                if (m >> x & 1)
                    S.insert(all[x]);
            check(S, K);
        }
    } else {
        const int K = atoi(argv[2]), n = atoi(argv[3]);
        std::mt19937 g(static_cast<unsigned>(atoi(argv[4])));
        auto rnd = [&](int m) {
            return static_cast<int>(g() % static_cast<unsigned>(m));
        };
        build(K, 20000);
        for (int it = 0; it < n; ++it) {
            // sparse/dense box of random active dimension, plus stars, lines,
            // far points
            std::set<Pt> S;
            const int act = 1 + rnd(K);
            Pt dim(K, 1), p(K, 0);
            ll V = 1;
            const bool star =
                K >= 8 && rnd(3) == 0; // union of a few balls, no box
            for (int j = 0; j < act && !star; ++j) {
                const int c = rnd(K),
                          w = 2 + (rnd(3) == 0 ? rnd(K <= 4 ? 5 : 2) : 0);
                if (dim[c] == 1 && V * w <= 400) {
                    dim[c] = w;
                    V *= w;
                }
            }
            const int keep = rnd(3) == 0 ? 20 + rnd(80) : 100;
            for (;;) {
                if (rnd(100) < keep)
                    S.insert(p);
                int c = 0;
                while (c < K && ++p[c] == dim[c])
                    p[c++] = 0;
                if (c == K)
                    break;
            }
            const int extra = rnd(3) == 0 ? rnd(60) : rnd(8), kind = rnd(5),
                      c0 = rnd(K);
            for (int j = 0; j < extra; ++j) {
                Pt v(K, 0);
                if (kind == 0) { // star at the corner
                    v[rnd(K)] = 1 + rnd(20);
                } else if (kind == 1) { // one long line
                    v[c0] = 1 + j;
                } else if (kind == 2) { // attached to random box points
                    for (int c = 0; c < K; ++c)
                        v[c] = rnd(dim[c]);
                    v[rnd(K)] = 10 + rnd(4);
                } else if (kind == 4) { // two steps from the center
                    v[rnd(K)] = 1 + rnd(6);
                    v[rnd(K)] = 1 + rnd(6);
                } else { // far points
                    for (int c = 0; c < K; ++c)
                        v[c] = 20 + rnd(30);
                }
                S.insert(v);
            }
            check(S, K);
        }
    }
    printf("sets %lld (stuck %lld): failures U1 %lld U2 %lld U3 %lld U4 %lld "
           "U5 %lld U6 %lld "
           "U7 %lld U8 %lld U9 %lld U10 %lld U11 %lld U12 %lld; max "
           "X/(CL+Delta^2) = %.4f (R=%lld, Delta=%lld); max heavy-shape ratio "
           "%.4f\n",
           nsets, nstuck, fails[1], fails[2], fails[3], fails[4], fails[5],
           fails[6], fails[7], fails[8], fails[9], fails[10], fails[11],
           fails[12], worst, worstR, worstD, worstH);
    printf("  U13 %lld U14 %lld U15 %lld U16 %lld; with constants 1: U13 %.3f, "
           "(X-XI)/(D*(d+D*)) %.3f, (X+W)/(d(|h|+6D*)) %.3f\n",
           fails[13], fails[14], fails[15], fails[16], unit13, unit14, unit16);
    return std::accumulate(std::begin(fails), std::end(fails), 0LL) != 0;
}

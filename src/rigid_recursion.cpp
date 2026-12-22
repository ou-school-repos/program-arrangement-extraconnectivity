// Upper recursion for C_max(K, R), the largest collision count at maximum
// defect. If Delta(S) = 0 then for every coordinate q each slice has deficit 0
// and P_q = M = max a_s (since M + sum sigma_{K-1}(a_s) >= sigma_K(R)), so
//   X(S) <= sum_s X(Q_s) + sum_s (M - a_s).
// W_1 = 0 and W_K(R) = max of sum W_{K-1}(a_s) + b M - R over partitions
//   a_1 + ... + a_b = R, M = max a_s, M + sum sigma_{K-1}(a_s) = sigma_K(R),
// satisfies C_max(K, R) <= W_K(R). Partitions with b = 1 pass to K - 1.
// Usage: rigid_recursion N Kmax. Prints max W_K(R)/R overall and by range, the
// maximizer and an optimal split. (N4) below tests the closed formula for W_K,
// the function tau_K of paper2, Section 6, and RigidCollisionTight.lean. (N1)-
// (N3) test steps of an earlier entropy argument for C_max(K, R) = O(R): with V
// = (s+1)^i s^(K-i) the least such box >= R, B = 1/(s(s+1) ln(1+1/s)), A = 1/s
// + B ln s,
//   (N1) sigma_K(R) <= A K R - B R ln V + V/s;
//   (N2) for parts x_i in (0, 1] with maximum 1 and X = sum x_i,
//        1 - A X + B X ln X + B sum x_i ln(1/x_i) >= (B/2) sum x_i ln(1/x_i).
// "rigid_recursion sets d1 d2 ...": over all subsets S of a box with deficit 0,
//   (N3) no two directions c, c' have slices A, A' such that
//        |A| + |A' minus A| <= sigma_k(R0)/k, R0 = |S minus A minus A'|,
//        A not the largest c-slice, A' not the largest c'-slice.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <set>
#include <string>
#include <vector>
typedef long long ll;
typedef std::vector<ll> Row;
// sigma_K(m) = min over partitions; computed below as the minimum itself.
struct Level {
    Row sg, w;
    std::vector<std::string> split;
};
static std::string show(const std::vector<int> &p) {
    std::string s;
    for (size_t i = 0; i < p.size();) {
        size_t j = i;
        while (j < p.size() && p[j] == p[i])
            ++j;
        s += (i ? "+" : "") + std::to_string(p[i]);
        if (j - i > 1)
            s += "x" + std::to_string(j - i);
        i = j;
    }
    return s;
}
struct Chord {
    double A, B, V, s;
};
static Chord chord(int K, ll R) { // least box (s+1)^i s^(K-i) >= R, i >= 1
    double s = 1, V = 1;
    int i = 0;
    while (V < static_cast<double>(R) || i == 0) {
        if (i == K) {
            i = 0;
            ++s;
        }
        V = V / s * (s + 1);
        ++i;
    }
    const double B = 1 / (s * (s + 1) * std::log1p(1 / s));
    return {1 / s + B * std::log(s), B, V, s};
}
static ll n2_failures() {
    std::mt19937 g(1);
    std::uniform_real_distribution<double> u(0, 1);
    ll bad = 0;
    for (int it = 0; it < 3000000; ++it) {
        const Chord c = chord(1, 2 + static_cast<ll>(g() % 12));
        const int b = 1 + static_cast<int>(g() % (3 * static_cast<int>(c.s)));
        const double pw = std::pow(10.0, 4 * u(g) - 2);
        double X = 1, H = 0;
        for (int i = 1; i < b; ++i) {
            const double x = g() % 3 ? 1.0 : std::pow(u(g), pw) + 1e-12;
            X += std::min(x, 1.0);
            H += x < 1 ? -x * std::log(x) : 0;
        }
        bad += 1 - c.A * X + c.B * X * std::log(X) + c.B * H / 2 < -1e-9;
    }
    return bad;
}
static ll usum(const std::vector<std::vector<int>> &S, int k) {
    ll U = 0;
    for (int c = 0; c < k; ++c) {
        std::set<std::vector<int>> p;
        for (std::vector<int> v : S) {
            v[c] = -1;
            p.insert(v);
        }
        U += static_cast<ll>(p.size());
    }
    return U;
}
static int sets(const std::vector<int> &d) {
    const int k = static_cast<int>(d.size());
    std::vector<std::vector<int>> all(1, std::vector<int>(k, 0));
    for (int c = 0; c < k; ++c) {
        const size_t m = all.size();
        for (int v = 1; v < d[c]; ++v)
            for (size_t i = 0; i < m; ++i) {
                all.push_back(all[i]);
                all.back()[c] = v;
            }
    }
    const int V = static_cast<int>(all.size());
    std::vector<ll> best(V + 1, 1LL << 40);
    best[0] = 0;
    std::vector<int> U(1U << V);
    for (unsigned m = 1; m < (1U << V); ++m) {
        std::vector<std::vector<int>> S;
        for (int i = 0; i < V; ++i)
            if (m >> i & 1)
                S.push_back(all[i]);
        U[m] = static_cast<int>(usum(S, k));
        best[S.size()] = std::min(best[S.size()], static_cast<ll>(U[m]));
    }
    // best[r] = sigma_k(r) as long as the box contains an optimal r-set; the
    // caller chooses boxes for which this holds up to the full volume tested.
    ll rigid = 0, pairs = 0, bad = 0;
    std::vector<std::vector<unsigned>> sl(k);
    for (int c = 0; c < k; ++c) {
        sl[c].assign(d[c], 0);
        for (int i = 0; i < V; ++i)
            sl[c][all[i][c]] |= 1U << i;
    }
    for (unsigned m = 1; m < (1U << V); ++m) {
        if (U[m] != best[__builtin_popcount(m)])
            continue;
        ++rigid;
        for (int c = 0; c < k; ++c)
            for (int e = 0; e < k; ++e) {
                const auto largest = [m](const std::vector<unsigned> &v) {
                    std::vector<int> n(v.size());
                    std::transform(
                        v.begin(), v.end(), n.begin(),
                        [m](unsigned q) { return __builtin_popcount(q & m); });
                    return *std::max_element(n.begin(), n.end());
                };
                const int tc = largest(sl[c]), te = largest(sl[e]);
                for (unsigned q : sl[c])
                    for (unsigned r : sl[e]) {
                        const unsigned a = q & m, b = r & m;
                        if (c == e || !a || !b || __builtin_popcount(a) == tc ||
                            __builtin_popcount(b) == te)
                            continue;
                        ++pairs;
                        const int r0 = __builtin_popcount(m & ~a & ~b);
                        bad += k * (__builtin_popcount(m) - r0) <= best[r0];
                    }
            }
    }
    printf("sets: %lld with deficit 0, %lld slice pairs, N3 failures %lld\n",
           rigid, pairs, bad);
    return bad != 0;
}
int main(int argc, char **argv) {
    if (argc > 2 && std::string(argv[1]) == "sets") {
        std::vector<int> d;
        for (int i = 2; i < argc; ++i)
            d.push_back(atoi(argv[i]));
        return sets(d);
    }
    const int N = argc > 1 ? atoi(argv[1]) : 400;
    const int KM = argc > 2 ? atoi(argv[2]) : 8;
    const ll INF = 1LL << 50;
    ll bad = n2_failures(), bad4 = 0;
    printf("N2 failures %lld\n", bad);
    Level cur;
    cur.sg.assign(N + 1, 1);
    cur.sg[0] = 0;
    cur.w.assign(N + 1, 0);
    for (int K = 2; K <= KM; ++K) {
        Level nx;
        nx.sg.assign(N + 1, INF);
        nx.w.assign(N + 1, -INF);
        nx.sg[0] = nx.w[0] = 0;
        nx.split.assign(N + 1, "");
        for (int M = 1; M <= N; ++M) {
            // best (sum sigma, then loss) for r into parts <= M
            Row s(N + 1, INF), l(N + 1, -INF);
            std::vector<int> from(N + 1, 0);
            s[0] = l[0] = 0;
            for (int r = 1; r <= N; ++r)
                for (int a = 1; a <= std::min(M, r); ++a) {
                    const ll t = s[r - a] + cur.sg[a];
                    const ll v = l[r - a] + cur.w[a] + M - a;
                    if (t < s[r] || (t == s[r] && v > l[r])) {
                        s[r] = t;
                        l[r] = v;
                        from[r] = a;
                    }
                }
            for (int r = M; r <= N; ++r) { // one part equal to M
                const ll t = M + cur.sg[M] + s[r - M];
                const ll v = cur.w[M] + l[r - M];
                if (t < nx.sg[r] || (t == nx.sg[r] && v > nx.w[r])) {
                    nx.sg[r] = t;
                    nx.w[r] = v;
                    std::vector<int> p(1, M);
                    for (int x = r - M; x > 0; x -= from[x])
                        p.push_back(from[x]);
                    std::sort(p.rbegin(), p.rend());
                    nx.split[r] = show(p);
                }
            }
        }
        // (N4) W_K(B + x) = B/s - x + W_{K-1}(x) for 0 < x < B/s, W_K(B) = 0,
        // B = (s+1)^i s^(K-i), i < K, the largest such box <= R = B + x.
        for (int r = 1; r <= N; ++r) {
            ll t = 1, B = 1;
            for (int i = 0; B / t * (t + 1) <= r;) {
                B = B / t * (t + 1);
                if (++i == K) {
                    i = 0;
                    ++t;
                }
            }
            const ll x = r - B;
            bad4 += nx.w[r] != (x ? B / t - x + cur.w[x] : 0);
        }
        double tight = 0;
        for (int r = 2; r <= N; ++r) { // (N1); tight = share of V/s used
            const Chord c = chord(K, r);
            const double x = static_cast<double>(nx.sg[r]) - c.A * K * r +
                             c.B * r * std::log(c.V);
            tight = std::max(tight, x * c.s / c.V);
            bad += x > c.V / c.s + 1e-6;
        }
        double best = 0, high = 0;
        int rb = 1, rh = 1;
        for (int r = 1; r <= N; ++r) {
            const double q = static_cast<double>(nx.w[r]) / r;
            if (q > best) {
                best = q;
                rb = r;
            }
            if (r > 3 * (1LL << (K - 1)) && q > high) {
                high = q;
                rh = r;
            }
        }
        printf("K=%d: max W/R %.4f at R=%d (W=%lld, %s); R>3*2^(K-1): %.4f at "
               "R=%d (W=%lld, %s); N1 uses %.3f\n",
               K, best, rb, nx.w[rb], nx.split[rb].c_str(), high, rh, nx.w[rh],
               nx.split[rh].c_str(), tight);
        cur = nx;
    }
    printf("failures %lld, N4 failures %lld\n", bad, bad4);
    return bad + bad4 != 0;
}

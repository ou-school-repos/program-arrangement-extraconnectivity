// Lower bound for C_max(K,R) from the family "box + slice", against tau_K(R).
//
// S = B0 u (Q x {new symbol}), B0 a box with sides d_c, Q inside the face of B0
// orthogonal to q, Q again of this kind, U(S) = sigma_K(R). For such S, exactly
//   X(S) = sum_{c != q} d_c |pi_c(Q)| - (K-1) |Q|.
// Products [t] x Q with U = sigma_K are included too; there X = t X(Q).
//
// Also computed: the recursion with a line count for the boundary ("sharp"),
//   H_K(R) = max over tight partitions (a_i) of R with maximum a of
//            sum_i min(H_{K-1}(a_i) + a - a_i, L(a, a_i)),
//   L(a, x) = max of sum_c d_c |pi_c(Q)| - (K-1) x over the sets Q of the
//   family with |Q| = x that fit into d, where d are the sides of the
//   smallest closed box with >= a points.
// This is NOT a proved upper bound: L uses only the family, P need not fit in
// d, and each slice is maximized separately although all lie in the same P.
//
// Usage: cmax_family KMAX RMAX          summary per K above the ternary range
//        cmax_family KMAX RMAX K        also prints R tau family sharp
// Build: g++ -O2 -std=c++17 -o cmax_family src/cmax_family.cpp
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <set>
#include <utility>
#include <vector>
using ll = long long;
using Vec = std::vector<std::pair<int, int>>; // (side of the hull, |pi_c|)
static std::vector<std::vector<int>> sg, tau, best, H;
static std::vector<std::vector<std::set<Vec>>> V;

// largest closed size I = (s+1)^i s^(k-i) <= a, and its face I / s
static void closed(int k, int a, int &I, int &face) {
    int s = 1;
    auto pw = [&](int b, int e, int cap) {
        ll r = 1;
        while (e-- && r <= cap)
            r *= b;
        return r;
    };
    while (pw(s + 1, k, a) <= a)
        ++s;
    ll x = pw(s, k, a);
    while (x / s * (s + 1) <= a)
        x = x / s * (s + 1);
    I = static_cast<int>(x);
    face = I / s;
}
static void sharp(int K, int N) {
    const int k = K - 1, NEG = -(1 << 29);
    std::vector<int> m(N + 1), h(N + 1), L(N + 1), last(k, 0);
    std::fill(H[K].begin(), H[K].end(), 0);
    for (int a = 1; a <= N; ++a) {
        int I, f;
        closed(k, a, I, f);
        if (I < a) {
            I += f;
            closed(k, I, I, f);
        }
        std::vector<int> d;
        const int s = I / f;
        int y = I;
        for (int c = 0; c < k; ++c) {
            const bool big = y % (s + 1) == 0;
            d.push_back(big ? s + 1 : s);
            y /= d.back();
        }
        std::sort(d.begin(), d.end());
        if (d != last) { // best assignment of coordinates with Q inside d
            last = d;
            std::fill(L.begin(), L.end(), 1 << 28); // no restriction if unknown
            for (int x = 1; x <= std::min(N, I); ++x) {
                int top = NEG;
                for (const Vec &v0 : V[k][x]) {
                    Vec v(v0); // sorted by hull side
                    if (v.back().first > d.back())
                        continue;
                    do {
                        int z = -k * x;
                        bool fits = true;
                        for (int c = 0; c < k && fits; ++c) {
                            fits = v[c].first <= d[c];
                            z += d[c] * v[c].second;
                        }
                        if (fits)
                            top = std::max(top, z);
                    } while (std::next_permutation(v.begin(), v.end()));
                }
                if (top > NEG)
                    L[x] = top;
            }
        }
        // m: least sum of sigma_k over parts <= a; h: best value at the least
        std::fill(m.begin(), m.end(), 1 << 28);
        std::fill(h.begin(), h.end(), NEG);
        m[0] = h[0] = 0;
        for (int r = 1; r <= N; ++r)
            for (int x = 1; x <= std::min(a, r); ++x) {
                const int c = m[r - x] + sg[k][x];
                const int v =
                    h[r - x] +
                    (x == a ? H[k][x] : std::min(H[k][x] + a - x, L[x]));
                if (c < m[r] || (c == m[r] && v > h[r])) {
                    m[r] = c;
                    h[r] = v;
                }
            }
        for (int R = a; R <= N; ++R)
            if (a + m[R] == sg[K][R])
                H[K][R] = std::max(H[K][R], h[R]);
    }
}
int main(int argc, char **argv) {
    if (argc < 3)
        return fprintf(stderr, "usage: cmax_family KMAX RMAX [K]\n"), 1;
    const int KM = atoi(argv[1]), N = atoi(argv[2]);
    const int show = argc > 3 ? atoi(argv[3]) : 0;
    sg.assign(KM + 1, std::vector<int>(N + 1, 0));
    tau = best = H = sg;
    V.resize(KM + 1);
    for (int k = 1; k <= KM; ++k) {
        V[k].resize(N + 1);
        for (int a = 1; a <= N; ++a) {
            if (k == 1) {
                sg[1][a] = 1;
                V[1][a].insert(Vec{{a, 1}});
                continue;
            }
            int I, f;
            closed(k, a, I, f);
            const int x = a - I;
            // sigma_k(I): sum of I / side
            int s = I / f, i = 0;
            for (int y = I; y % (s + 1) == 0; y /= s + 1)
                ++i;
            sg[k][a] = i * (I / (s + 1)) + (k - i) * f + sg[k - 1][x];
            tau[k][a] = x ? f - x + tau[k - 1][x] : 0;
        }
        if (k == 1)
            continue;
        // boxes d_1 <= ... <= d_k
        std::vector<int> d;
        auto rec = [&](auto &&self, int prod, int lo) -> void {
            if (static_cast<int>(d.size()) == k) {
                int U = 0;
                Vec base;
                for (int c : d) {
                    U += prod / c;
                    base.push_back({c, prod / c});
                }
                if (U != sg[k][prod]) // removing the last slice keeps Delta = 0
                    return;
                V[k][prod].insert(base);
                for (int q = 0; q < k; ++q) {
                    if (q && d[q] == d[q - 1])
                        continue;
                    std::vector<int> e(d);
                    e.erase(e.begin() + q);
                    const int F = prod / d[q];
                    for (int y = 1; y < F && prod + y <= N; ++y) {
                        const int R = prod + y;
                        if (U + sg[k - 1][y] != sg[k][R])
                            continue;
                        for (const Vec &v0 : V[k - 1][y]) {
                            Vec v(v0);
                            do {
                                bool ok = true;
                                int X = -(k - 1) * y;
                                for (int c = 0; c < k - 1; ++c) {
                                    ok = ok && v[c].first <= e[c];
                                    X += e[c] * v[c].second;
                                }
                                if (!ok)
                                    continue;
                                best[k][R] = std::max(best[k][R], X);
                                if (k == KM)
                                    continue;
                                Vec w;
                                for (int c = 0; c < k - 1; ++c)
                                    w.push_back(
                                        {e[c], prod / e[c] + v[c].second});
                                w.push_back({d[q] + 1, F});
                                std::sort(w.begin(), w.end());
                                V[k][R].insert(w);
                            } while (std::next_permutation(v.begin(), v.end()));
                        }
                    }
                }
                return;
            }
            const int left = k - static_cast<int>(d.size());
            for (int c = lo;; ++c) {
                ll p = prod;
                for (int j = 0; j < left && p <= N; ++j)
                    p *= c;
                if (p > N)
                    break;
                d.push_back(c);
                self(self, prod * c, c);
                d.pop_back();
            }
        };
        rec(rec, 1, 1);
        for (int x = 1; x <= N; ++x) // products [t] x Q
            for (int t = 2; t * x <= N; ++t)
                if (x + t * sg[k - 1][x] == sg[k][t * x]) {
                    best[k][t * x] =
                        std::max(best[k][t * x], t * best[k - 1][x]);
                    if (k < KM)
                        for (const Vec &v : V[k - 1][x]) {
                            Vec w{{t, x}};
                            std::transform(v.begin(), v.end(),
                                           std::back_inserter(w),
                                           [t](const std::pair<int, int> &e) {
                                               return std::make_pair(
                                                   e.first, t * e.second);
                                           });
                            std::sort(w.begin(), w.end());
                            V[k][t * x].insert(w);
                        }
                }
        // exact values from cmax_exact where the base is [t] x (non-box); for
        // example R = 20 is [2] x ([3]^2 minus a corner) plus a [2]^2 slice
        const int seed[][3] = {{3, 20, 6}, {3, 51, 11}, {3, 53, 11},
                               {3, 54, 9}, {4, 40, 12}, {4, 41, 13}};
        for (const int *e : seed)
            if (e[0] == k && e[1] <= N)
                best[k][e[1]] = std::max(best[k][e[1]], e[2]);
        sharp(k, N);
        double hg = 0, hr = 0;
        int hR = 0, below = 0;
        for (int R = 3 * (1 << (k - 1)) + 1; R <= N; ++R) {
            const double df = H[k][R] - best[k][R];
            below += df < 0;
            hg = std::max(hg, df * k / R);
            if (df / R > hr) {
                hr = df / R;
                hR = R;
            }
        }
        printf("K=%d: max (sharp-fam)/R = %.3f at R=%d (sharp %d, fam %d); max "
               "(sharp-fam)K/R = %.3f; sharp < fam at %d sizes\n",
               k, hr, hR, H[k][hR], best[k][hR], hg, below);
        double g = 0, gr = 0, top = 0;
        int wR = 0;
        for (int R = 3 * (1 << (k - 1)) + 1; R <= N; ++R) {
            const double df = tau[k][R] - best[k][R];
            if (df / R > gr) {
                gr = df / R;
                wR = R;
            }
            g = std::max(g, df * k / R);
            top = std::max(top, static_cast<double>(best[k][R]) / R);
        }
        printf("K=%d: max (tau-fam)/R = %.3f at R=%d (tau %d, fam %d); max "
               "(tau-fam)K/R = %.3f; max fam/R = %.3f\n",
               k, gr, wR, wR ? tau[k][wR] : 0, wR ? best[k][wR] : 0, g, top);
        fflush(stdout);
        if (k == show)
            for (int R = 1; R <= N; ++R)
                printf("%d %d %d %d\n", R, tau[k][R], best[k][R], H[k][R]);
    }
}

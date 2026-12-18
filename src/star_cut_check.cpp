// Do partial stars beat the binary Hamming ball in A(n,k)?  S = the vertex
// v0 = (0..k-1) plus j of its k(n-k) neighbours.  N(S) is a g-extra cut for
// g <= j when every component of A(n,k) - N[S] has > g points (S itself has
// j+1).  The conjectured value is kappa_g = min_{g+1<=r<=2^d} H(r),
// d = min(k,n-k), so a cut below that minimum refutes it.
//
// For each (n,k) with n^k <= MAXV: local search over the leaf set for each j
// (so "no violation" is NOT a proof), then a full BFS certifies every
// violation reported.  A leaf is (position p, unused symbol s).
//
// Build: g++ -O3 -std=c++17 -o star_cut_check src/star_cut_check.cpp
// Run:   ./star_cut_check [MAXV=20000000] [MAXK=8]
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>

// H(r) = (rk - E(r))(n-k) - C(r), C(r) = (r-1) + sum_{i<r} bitlen(i) - E(r)
static long long H(int r, int n, int k) {
    long long E = 0, BL = 0;
    for (int i = 0; i < r; i++) {
        E += __builtin_popcount(i);
        BL += i ? 32 - __builtin_clz(i) : 0;
    }
    return (long long)(r * k - E) * (n - k) - ((r - 1) + BL - E);
}

struct Graph {
    int n, k;
    std::vector<long long> P; // n^i
    std::vector<char> mark;   // 0 free, 1 in S, 2 in N(S), 3 visited
    std::vector<int> touched;
    Graph(int n_, int k_) : n(n_), k(k_), P(k + 1, 1) {
        for (int i = 1; i <= k; i++)
            P[i] = P[i - 1] * n;
        mark.assign(P[k], 0);
    }
    template <class F> void nbrs(int v, F &&f) const {
        unsigned used = 0;
        for (int p = 0, x = v; p < k; p++, x /= n)
            used |= 1u << (x % n);
        for (int p = 0, x = v; p < k; p++, x /= n) {
            const int old = x % n;
            for (int s = 0; s < n; s++)
                if (!(used >> s & 1))
                    f(int(v + (s - old) * P[p]));
        }
    }
    // marks S and N(S), returns |N(S)|
    int boundary(const std::vector<int> &S) {
        for (int v : touched)
            mark[v] = 0;
        touched.clear();
        for (int v : S)
            mark[v] = 1, touched.push_back(v);
        int b = 0;
        for (int v : S)
            nbrs(v, [&](int u) {
                if (!mark[u])
                    mark[u] = 2, touched.push_back(u), b++;
            });
        return b;
    }
    // smallest component of A(n,k) - N[S]; returns -1 if nothing is left
    long long smallest_far(const std::vector<int> &S, long long &comps) {
        boundary(S);
        std::vector<int> all, q;
        auto gen = [&](auto &&self, int p, int v, unsigned used) -> void {
            if (p == k) {
                all.push_back(v);
                return;
            }
            for (int s = 0; s < n; s++)
                if (!(used >> s & 1))
                    self(self, p + 1, int(v + s * P[p]), used | 1u << s);
        };
        gen(gen, 0, 0, 0);
        long long smallest = -1;
        comps = 0;
        for (int v : all) {
            if (mark[v])
                continue;
            q.assign(1, v);
            mark[v] = 3;
            touched.push_back(v);
            for (size_t h = 0; h < q.size(); h++)
                nbrs(q[h], [&](int u) {
                    if (!mark[u])
                        mark[u] = 3, touched.push_back(u), q.push_back(u);
                });
            comps++;
            if (smallest < 0 || (long long)q.size() < smallest)
                smallest = q.size();
        }
        return smallest;
    }
};

int main(int argc, char **argv) {
    const long long maxv = argc > 1 ? atoll(argv[1]) : 20000000;
    const int maxk = argc > 2 ? atoi(argv[2]) : 8;
    std::mt19937 rng(1);
    for (int k = 2; k <= maxk; k++)
        for (int n = k + 1; n <= 20; n++) {
            long long size = 1;
            for (int i = 0; i < k && size <= maxv; i++)
                size *= n;
            if (size > maxv)
                break;
            Graph G(n, k);
            const int m = n - k, d = std::min(k, m), L = k * m;
            const int top = std::min(1 << d, L + 1); // S has j+1 <= top points
            if (top < 2)
                continue;
            int v0 = 0;
            for (int i = 0; i < k; i++)
                v0 += int(i * G.P[i]);
            auto leaf = [&](int c) { // cell c = (p = c % k, s = k + c / k)
                const int p = c % k, s = k + c / k;
                return int(v0 + (s - p) * G.P[p]);
            };
            std::vector<std::vector<int>> best(top);
            std::vector<int> val(top, 1 << 30);
            for (int j = 1; j < top; j++) {
                for (int restart = 0; restart < 8; restart++) {
                    std::vector<int> cells(L);
                    for (int i = 0; i < L; i++)
                        cells[i] = i;
                    std::shuffle(cells.begin(), cells.end(), rng);
                    auto eval = [&] {
                        std::vector<int> S{v0};
                        for (int i = 0; i < j; i++)
                            S.push_back(leaf(cells[i]));
                        return G.boundary(S);
                    };
                    int cur = eval();
                    for (bool improved = true; improved;) {
                        improved = false;
                        for (int a = 0; a < j; a++)
                            for (int b = j; b < L; b++) {
                                std::swap(cells[a], cells[b]);
                                const int x = eval();
                                if (x < cur)
                                    cur = x, improved = true;
                                else
                                    std::swap(cells[a], cells[b]);
                            }
                    }
                    if (cur < val[j]) {
                        val[j] = cur;
                        best[j] = {v0};
                        for (int i = 0; i < j; i++)
                            best[j].push_back(leaf(cells[i]));
                    }
                }
            }
            int lo = -1, hi = -1, gapG = 0, gapStar = 0, gapH = 0, count = 0;
            int closest = 1 << 30, closestG = 0;
            for (int g = 1; g < top; g++) {
                long long ham = 1LL << 60;
                for (int r = g + 1; r <= 1 << d; r++)
                    ham = std::min(ham, H(r, n, k));
                int star = val[g];
                if (star - ham < closest)
                    closest = int(star - ham), closestG = g;
                if (star >= ham)
                    continue;
                long long comps;
                const long long small = G.smallest_far(best[g], comps);
                if (small < g + 1) {
                    printf("n=%d k=%d g=%d: smaller boundary %d < %lld but a "
                           "component has %lld points\n",
                           n, k, g, star, ham, small);
                    continue;
                }
                count++;
                if (lo < 0)
                    lo = g;
                hi = g;
                if (ham - star > gapH - gapStar)
                    gapG = g, gapStar = star, gapH = int(ham);
            }
            if (count)
                printf("REFUTED n=%d k=%d: %d values of g in [%d,%d], largest "
                       "gap at g=%d: star %d < min H %d\n",
                       n, k, count, lo, hi, gapG, gapStar, gapH);
            else
                printf("ok n=%d k=%d: star - min H >= %d (at g=%d)\n", n, k,
                       closest, closestG);
            if (top == L + 1 || 1 + L <= 1 << d) { // full star
                if ((int)best.size() > L) {
                    long long comps = 0;
                    const long long small = G.smallest_far(best[L], comps);
                    printf("   full star g=%d: |N(S)|=%d (formula %d), %lld "
                           "far component(s), smallest %lld\n",
                           L, val[L], k * (k - 1) / 2 * m * (m + 1), comps,
                           small);
                }
            }
            fflush(stdout);
        }
}

// Checks for lambda_{m+1}(A(n,k)) = T(k,m) = (m+1)(k-1)m + km - 2.
//  (a) every numeric inequality used by the induction on k;
//  (b) exact minimum edge boundaries of small A(n,k).
// Build: g++ -O2 -std=c++20 tests/test_edge_next_window.cpp -o
// bin/test_edge_next_window
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>

__extension__ using ll = __int128;
static int failures = 0;

static void need(bool ok, const char *what, int k, int m) {
    if (!ok && failures++ < 30)
        std::printf("FAIL %s at k=%d m=%d\n", what, k, m);
}
static ll T(ll k, ll m) { return (m + 1) * (k - 1) * m + k * m - 2; }
static ll falling(ll a, ll r) {
    ll p = 1;
    for (ll i = 0; i < r; ++i)
        p *= a - i;
    return p;
}

static void inequalities() {
    for (int k = 3; k <= 14; ++k)
        for (int m = 1; m <= 40; ++m) {
            if (k == 3 && m == 1)
                continue; // separate base case
            ll n = m + k, Np = falling(n - 1, k - 1), t = T(k, m),
               tp = T(k - 1, m);
            need(k * (k - 2) * (ll)m * (2 * m + 3) > (k - 1) * t, "0a", k, m);
            for (ll R = m + 2; R <= 2 * m + 2; ++R)
                need(k * R * (2 * (k - 1) * m + 3 - R) >= 2 * (k - 1) * t, "0b",
                     k, m);
            for (ll d = 1; d <= m + 1; ++d)
                need((m + 1) * (k - 1) * (ll)m + d * ((ll)k * m - d - 1) >= t,
                     "0c", k, m);
            need(2 * (n - 1) * (Np - m - 1) > n * Np, "heavy count", k, m);
            need(Np >= 2 * m + 4, "classes disjoint", k, m);
            need(tp + m * (ll)(m + 2) == t, "step", k, m);
            need(2 * tp >= t, "b>=2", k, m);
            need(m * (Np - m - 1) >= t, "b=0 a=1", k, m);
            if (k >= 4) {
                ll pair = falling(m + k - 2, k - 1);
                need(tp + pair >= t, "b=1 one pair", k, m);
                need(2 * pair >= t, "b=0 two pairs", k, m);
            } else {
                need(tp + 2 * (m + 1) * (ll)m >= t, "b=1 two pairs k=3", k, m);
                need(3 * (m + 1) * (ll)m >= t, "b=0 three pairs k=3", k, m);
            }
        }
}

struct NextWindowGraph {
    int size = 0;
    std::vector<std::vector<int>> adj;
};

static NextWindowGraph arrangement(int n, int k) {
    std::vector<std::vector<int>> words{{}};
    for (int p = 0; p < k; ++p) {
        std::vector<std::vector<int>> next;
        for (auto &w : words)
            for (int a = 0; a < n; ++a)
                if (std::find(w.begin(), w.end(), a) == w.end()) {
                    next.push_back(w);
                    next.back().push_back(a);
                }
        words.swap(next);
    }
    NextWindowGraph g{(int)words.size(), {}};
    g.adj.resize(g.size);
    for (int i = 0; i < g.size; ++i)
        for (int j = 0; j < g.size; ++j) {
            int diff = 0;
            for (int p = 0; p < k; ++p)
                diff += words[i][p] != words[j][p];
            if (diff == 1)
                g.adj[i].push_back(j);
        }
    return g;
}

// Minimum boundary over connected sets of each size <= limit containing vertex
// 0 (A(n,k) is vertex transitive). Each set is generated exactly once.
static std::vector<int> connected_minima(const NextWindowGraph &g, int limit) {
    std::vector<int> best(limit + 1, 1 << 30), inner(g.size, 0);
    std::vector<char> in(g.size, 0), seen(g.size, 0);
    int deg = (int)g.adj[0].size();
    auto rec = [&](auto &&self, std::vector<int> ext, int size,
                   int bdry) -> void {
        best[size] = std::min(best[size], bdry);
        if (size == limit)
            return;
        while (!ext.empty()) {
            int v = ext.back();
            ext.pop_back();
            std::vector<int> next = ext, added;
            for (int u : g.adj[v])
                if (!seen[u])
                    seen[u] = 1, added.push_back(u), next.push_back(u);
            int nb = bdry + deg - 2 * inner[v];
            in[v] = 1;
            for (int u : g.adj[v])
                ++inner[u];
            self(self, next, size + 1, nb);
            for (int u : g.adj[v])
                --inner[u];
            in[v] = 0;
            for (int u : added)
                seen[u] = 0;
        }
    };
    in[0] = seen[0] = 1;
    std::vector<int> ext;
    for (int u : g.adj[0])
        seen[u] = 1, ++inner[u], ext.push_back(u);
    rec(rec, ext, 1, deg);
    return best;
}

// Lower bound over all sets (disconnected ones split into components).
static void exact(int n, int k, int limit) {
    NextWindowGraph g = arrangement(n, k);
    int m = n - k;
    limit = std::min(limit, g.size / 2);
    std::vector<int> conn = connected_minima(g, limit), all = conn;
    for (int r = 2; r <= limit; ++r)
        for (int a = 1; a < r; ++a)
            all[r] = std::min(all[r], conn[a] + all[r - a]);
    int worst = 1 << 30, at = 0;
    for (int r = m + 2; r <= limit; ++r)
        if (all[r] < worst)
            worst = all[r], at = r;
    std::printf("A(%d,%d) sizes %d..%d: min boundary %d at %d, T=%d\n", n, k,
                m + 2, limit, worst, at, (int)T(k, m));
    need(worst == (int)T(k, m), "exact", k, m);
}

// With no arguments runs everything; "n k limit" runs one exact instance.
int main(int argc, char **argv) {
    std::setvbuf(stdout, nullptr, _IOLBF, 0);
    if (argc == 4) {
        exact(std::atoi(argv[1]), std::atoi(argv[2]), std::atoi(argv[3]));
    } else {
        inequalities();
        exact(4, 3, 12);
        exact(5, 3, 9);
        exact(5, 4, 12);
        exact(6, 4, 7);
        exact(6, 5, 9);
    }
    std::printf("%s (%d failures)\n", failures ? "FAILED" : "OK", failures);
    return failures != 0;
}

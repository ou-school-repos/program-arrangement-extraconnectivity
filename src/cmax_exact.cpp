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
//        cmax_exact brute N K R      (all R-subsets of A(N,K); checks the
//        table)
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <nauty/nauty.h>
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
    } else if (argc == 5 && !strcmp(argv[1], "brute")) {
        brute(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]));
    } else {
        fprintf(stderr, "usage: table K RMIN RMAX | brute N K R\n");
        return 1;
    }
}

// K=3 rook-graph form of L_q (grid model, same as the other lq_* tools).
// Direct: L_q = |dq S ∩ U_{p!=q} dp S| with dp S = {w not in S : some S-point
// agrees with w off coordinate p}.
// Rook: for slices Q_s subset P (P = projection dropping q, a set in the 2D
// rook graph), L_q = sum_s |dQ_s|, dQ_s = {y in P\Q_s : row or column shared
// with Q_s}, and by inclusion-exclusion
//   |dQ| = sum_{r in rows Q} P_r + sum_{c in cols Q} P_c
//          - |P ∩ (rows Q x cols Q)| - |Q|.
// Checks all three agree on random sets. Usage: lq_rook_check [iters] [seed]
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <set>
#include <vector>
using W = std::vector<int>;
static long direct(const std::set<W> &S, int q) {
    std::set<W> dq, others;
    for (const W &u : S)
        for (int p = 0; p < 3; ++p)
            for (int v = 0; v < 8; ++v) {
                W w = u;
                w[static_cast<std::size_t>(p)] = v;
                if (S.count(w))
                    continue;
                (p == q ? dq : others).insert(w);
            }
    long c = 0;
    for (const W &w : dq)
        c += static_cast<long>(others.count(w));
    return c;
}
static void rook(const std::set<W> &S, int q, long &sumBd, long &sumIE) {
    const int a = (q + 1) % 3, b = (q + 2) % 3;
    std::set<std::pair<int, int>> P;
    std::map<int, std::set<std::pair<int, int>>> Q;
    for (const W &w : S) {
        const std::pair<int, int> y{w[static_cast<std::size_t>(a)],
                                    w[static_cast<std::size_t>(b)]};
        P.insert(y);
        Q[w[static_cast<std::size_t>(q)]].insert(y);
    }
    std::map<int, long> Pr, Pc;
    for (const auto &y : P) {
        ++Pr[y.first];
        ++Pc[y.second];
    }
    sumBd = sumIE = 0;
    for (const auto &kv : Q) {
        std::set<int> rows, cols;
        for (const auto &y : kv.second) {
            rows.insert(y.first);
            cols.insert(y.second);
        }
        for (const auto &y : P)
            if (!kv.second.count(y) &&
                (rows.count(y.first) || cols.count(y.second)))
                ++sumBd;
        long ie = 0, cross = 0;
        for (int r : rows)
            ie += Pr[r];
        for (int c : cols)
            ie += Pc[c];
        for (const auto &y : P)
            if (rows.count(y.first) && cols.count(y.second))
                ++cross;
        sumIE += ie - cross - static_cast<long>(kv.second.size());
    }
}
int main(int argc, char **argv) {
    const int iters = argc > 1 ? atoi(argv[1]) : 3000;
    std::mt19937 rng(argc > 2 ? static_cast<unsigned>(atoi(argv[2])) : 1u);
    long bad = 0;
    for (int it = 0; it < iters; ++it) {
        std::set<W> S;
        const int sz = 2 + static_cast<int>(rng() % 30);
        const int sym = 2 + static_cast<int>(rng() % 6);
        for (int i = 0; i < sz; ++i)
            S.insert(W{static_cast<int>(rng() % static_cast<unsigned>(sym)),
                       static_cast<int>(rng() % static_cast<unsigned>(sym)),
                       static_cast<int>(rng() % static_cast<unsigned>(sym))});
        for (int q = 0; q < 3; ++q) {
            long bd, ie;
            rook(S, q, bd, ie);
            const long d = direct(S, q);
            if (d != bd || bd != ie) {
                ++bad;
                if (bad < 5)
                    printf("MISMATCH q=%d direct=%ld rook=%ld ie=%ld\n", q, d,
                           bd, ie);
            }
        }
    }
    printf("mismatches: %ld\n", bad);
    return bad != 0;
}

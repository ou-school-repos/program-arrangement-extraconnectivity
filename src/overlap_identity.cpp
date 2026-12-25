// Checks L = H_a + H_b - O for random sets in [g]^3, coordinate q = 2 dropped
// (docs/k3-case-a-lemma.md). L = sum_s |boundary of Q_s in G[P]|; H_a = sum_a
// hole(S^a); H_b = sum_b hole(S_b); O = #{(a,b,s) not in S : (a,b) in P, (a,s)
// in pi_as S, (b,s) in pi_bs S}. Usage: overlap_identity g trials seed
#include <cstdio>
#include <cstdlib>
#include <random>
#include <set>
#include <tuple>
typedef std::tuple<int, int, int> W;
int main(int argc, char **argv) {
    const int g = argc > 1 ? atoi(argv[1]) : 5,
              trials = argc > 2 ? atoi(argv[2]) : 20000;
    std::mt19937 rng(argc > 3 ? atoi(argv[3]) : 1);
    long bad = 0, maxO = 0;
    double maxFrac = 0;
    for (int t = 0; t < trials; ++t) {
        std::set<W> S;
        const int n =
            4 + static_cast<int>(rng() % static_cast<unsigned>(g * g * g / 2));
        for (int i = 0; i < n; ++i)
            S.insert(W{(int)(rng() % g), (int)(rng() % g), (int)(rng() % g)});
        std::set<std::pair<int, int>> P, AS, BS;
        for (const auto &w : S) {
            P.insert({std::get<0>(w), std::get<1>(w)});
            AS.insert({std::get<0>(w), std::get<2>(w)});
            BS.insert({std::get<1>(w), std::get<2>(w)});
        }
        long L = 0, O = 0, Ha = 0, Hb = 0;
        for (const auto &y : P)
            for (int s = 0; s < g; ++s) {
                if (S.count(W{y.first, y.second, s}))
                    continue;
                const bool r = AS.count({y.first, s}),
                           c = BS.count({y.second, s});
                if (r || c)
                    ++L;
                if (r && c)
                    ++O;
            }
        for (int a = 0; a < g; ++a) {
            std::set<int> pb, ps;
            long m = 0;
            for (const auto &w : S)
                if (std::get<0>(w) == a) {
                    pb.insert(std::get<1>(w));
                    ps.insert(std::get<2>(w));
                    ++m;
                }
            Ha += (long)pb.size() * (long)ps.size() - m;
        }
        for (int b = 0; b < g; ++b) {
            std::set<int> pa, ps;
            long m = 0;
            for (const auto &w : S)
                if (std::get<1>(w) == b) {
                    pa.insert(std::get<0>(w));
                    ps.insert(std::get<2>(w));
                    ++m;
                }
            Hb += (long)pa.size() * (long)ps.size() - m;
        }
        if (L != Ha + Hb - O)
            ++bad;
        maxO = std::max(maxO, O);
        if (Ha + Hb > 0)
            maxFrac = std::max(maxFrac, (double)O / (double)(Ha + Hb));
    }
    std::printf("g=%d trials=%d: identity violations %ld; max O %ld; max "
                "O/(Ha+Hb) %.3f\n",
                g, trials, bad, maxO, maxFrac);
    return 0;
}

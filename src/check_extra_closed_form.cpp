// Randomised check: closed form for the extra-stage small-slice allocation.
//
// Slice i has size b, pool slack S = P-b, profile phi, absorption cap qcap and
// big-slice slack x.  Allocating f_i in [0,S] incidences gives
//   res_i(f)  = max(0, phi - min(S-f, qcap))
//   use_i(f)  = min(x, max(0, min(phi, S-f) - qcap))
// The DP in a105_stage_ablation.cpp minimizes  sum res_i - min(B, sum use_i)
// over allocations with sum f_i = T.  The claimed closed form is
//   R0 + max(0, T-Z-U0) - min(B, max(0, U0 - max(0, T-Z)))
// with A=min(phi,qcap+x), M=min(phi,qcap), z=S-min(S,A), u=min(S,A)-min(S,M),
// r=min(S,M), R0=sum(phi-r), Z=sum z, U0=sum u.
// Build: g++ -O2 -std=c++17 -o check_extra_closed_form
// src/check_extra_closed_form.cpp Run:   check_extra_closed_form [trials] (exit
// 1 on any mismatch)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
struct Sl {
    int S, phi, qcap;
};

static int brute(const vector<Sl> &v, int x, int B, int T) {
    int best = 1 << 30;
    vector<int> f(v.size(), 0);
    // enumerate allocations recursively
    auto rec = [&](auto &&self, size_t i, int rem, int res, int use) -> void {
        if (i == v.size()) {
            if (rem == 0)
                best = min(best, res - min(B, use));
            return;
        }
        for (int fi = 0; fi <= min(rem, v[i].S); ++fi) {
            int slack = v[i].S - fi;
            int r = max(0, v[i].phi - min(slack, v[i].qcap));
            int u = min(x, max(0, min(v[i].phi, slack) - v[i].qcap));
            self(self, i + 1, rem - fi, res + r, use + u);
        }
    };
    rec(rec, 0, T, 0, 0);
    return best;
}

static int closed(const vector<Sl> &v, int x, int B, int T) {
    int R0 = 0, Z = 0, U0 = 0;
    for (const auto &s : v) {
        int A = min(s.phi, s.qcap + x), M = min(s.phi, s.qcap);
        int z = s.S - min(s.S, A), u = min(s.S, A) - min(s.S, M),
            r = min(s.S, M);
        R0 += s.phi - r;
        Z += z;
        U0 += u;
    }
    return R0 + max(0, T - Z - U0) - min(B, max(0, U0 - max(0, T - Z)));
}

int main(int argc, char **argv) {
    long trials = argc > 1 ? atol(argv[1]) : 200000;
    mt19937 g(12345);
    auto R = [&](int lo, int hi) { return (int)(g() % (hi - lo + 1)) + lo; };
    long bad = 0, done = 0;
    for (long t = 0; t < trials; ++t) {
        int n = R(1, 4), x = R(0, 8);
        vector<Sl> v(n);
        int tot = 0;
        for (auto &s : v) {
            s.S = R(0, 7);
            s.phi = R(0, 25);
            s.qcap = R(0, 25);
            tot += s.S;
        }
        int T = R(0, tot), B = R(0, 30);
        int a = brute(v, x, B, T), b = closed(v, x, B, T);
        ++done;
        if (a != b) {
            if (++bad <= 5)
                std::printf("MISMATCH brute=%d closed=%d n=%d x=%d B=%d T=%d\n",
                            a, b, n, x, B, T);
        }
    }
    std::printf("trials=%ld mismatches=%ld\n", done, bad);
    return bad ? 1 : 0;
}

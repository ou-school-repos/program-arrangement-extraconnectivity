// Stage ablation for the A(10,5) slice-state bounds on volumes r = 26..29.
//
// Independent C++ port of the four per-state lower bounds in
// scripts/independent_bound_audit.py:
//   plain  (S0), ordinary (S1), extra (S2), degree-augmented (S3).
// For every partition of r into at most 10 slices and every pool size P, it
// computes each stage's bound on |N(S)| and reports, for every subset of
// stages, how many states (and partition shapes) stay below the target.
//
// Table choices for the A(9,4) profile:
//   cert   Lean-proved `phi94ext` (volumes 1..26), 170 above  -- certified.
//   audit  the Python audit's PHI94 table (NOT proved in Lean) -- diagnostic.
//   low    cert, raised by Lean's coupled `low94'` on 19..26    -- certified.
//
// Build: g++ -O3 -std=c++17 -o /tmp/a105_stage_ablation
// src/a105_stage_ablation.cpp Run:   a105_stage_ablation <cert|audit|low>
// <rmin> <rmax> [target=298]
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <numeric>
#include <string>
#include <vector>

using std::vector;
static const int INF = 1000000000;
static const int N = 10;

static int PHI[64];
static const int CERT[27] = {0,   20,  34,  47,  56,  67,  76,  84,  88,
                             95,  102, 109, 116, 123, 126, 129, 128, 135,
                             141, 143, 145, 144, 152, 157, 162, 163, 168};
static const int AUDIT[27] = {0,   20,  34,  47,  56,  68,  76,  84,  88,
                              99,  104, 112, 116, 123, 126, 129, 128, 139,
                              144, 152, 156, 163, 166, 169, 168, 177, 180};
static const int BMIN[21] = {0,   15,  29,  42,  54,  66,  78,
                             89,  99,  109, 118, 127, 135, 143,
                             150, 156, 162, 168, 173, 177, 180};
static const int H[27] = {0,  10, 20, 27, 30, 31, 33, 35, 36,
                          36, 37, 37, 37, 37, 37, 37, 37, 36,
                          36, 36, 35, 35, 34, 34, 33, 33, 32};

static int comb2(int t) { return t * (t - 1) / 2; }

// Returns -1 for "none".
static int layer(int a, int d, bool inside) {
    int l1 = inside ? 20 - d : (d > 0 ? 1 : 0);
    int t = inside ? a - 1 - d : a - d;
    if (d < 0 || d > 20 || t < 0 || t >= 27)
        return -1;
    int best = INF;
    for (int t2 = 0; t2 <= t; ++t2) {
        int t3 = t - t2;
        int shadow = std::max(0, 10 * t2 - comb2(t2) - t3);
        best = std::min(best, l1 + std::max(0, BMIN[d] - t2) +
                                  std::max(shadow, H[t3]));
    }
    return best;
}

static int root_g(int a, int e) {
    int base = PHI[a];
    int best = INF;
    if (e <= a - 1) {
        int v = layer(a, e, true);
        if (v >= 0)
            best = std::min(best, std::max(base, v));
    }
    if (e <= a) {
        int v = layer(a, e, false);
        if (v >= 0)
            best = std::min(best, std::max(base, v));
    }
    if (e <= 6)
        best = std::min(best, base);
    return best == INF ? -1 : best;
}

typedef vector<int> Part;

// -1 = not applicable (Python None).
static int plain_bound(const Part &part, int P, const vector<int> &terms) {
    const int R = std::accumulate(part.begin(), part.end(), 0);
    int s = static_cast<int>(part.size());
    if (P < part[0] || R > 6 * P)
        return -1;
    int quota = 4 * P;
    int base = 0, freev = (N - s) * P;
    for (size_t i = 0; i < part.size(); ++i) {
        int c = terms[i] - P + part[i];
        base += std::max(0, c);
        freev += std::min(P - part[i], std::max(0, -c));
    }
    return 6 * P - R + base + std::max(0, quota - freev);
}

static int ordinary_bound(const Part &part, int P, const vector<int> &terms) {
    const int R = std::accumulate(part.begin(), part.end(), 0);
    int s = static_cast<int>(part.size()), a0 = part[0], x = P - a0;
    if (x < 0 || R > 6 * P)
        return -1;
    int quota = 4 * P;
    if (quota > N * P - R)
        return -1;
    int qactive = std::max(0, quota - (N - s) * P);
    int best = INF;
    for (int e = 0; e <= 20; ++e) {
        int G = root_g(a0, e);
        if (G < 0)
            continue;
        int base = 0, freev = 0;
        for (size_t i = 0; i < part.size(); ++i) {
            int value = i == 0 ? G : terms[i];
            int cap = i == 0 ? x : part[i] * std::min(16, e) + x;
            int c = value - P + part[i];
            int floor_ = std::max(0, value - cap);
            int b = std::max(floor_, c);
            base += b;
            freev += std::min(P - part[i], std::max(0, b - c));
        }
        best = std::min(best, 6 * P - R + base + std::max(0, qactive - freev));
    }
    return best == INF ? -1 : best;
}

typedef std::vector<std::pair<int, int>> Frontier; // (useful, cost)

static Frontier prune(std::map<int, int> &costs) {
    Frontier f;
    int bestc = INF;
    for (auto it = costs.rbegin(); it != costs.rend(); ++it) {
        if (it->second < bestc) {
            f.push_back({it->first, it->second});
            bestc = it->second;
        }
    }
    return f;
}

static int extra_bound(const Part &part, int P, const vector<int> &terms) {
    const int R = std::accumulate(part.begin(), part.end(), 0);
    int s = static_cast<int>(part.size()), a0 = part[0], x = P - a0, r = s - 1;
    if (x < 0 || R > 6 * P)
        return -1;
    int quota = 4 * P;
    int qactive = std::max(0, quota - (N - s) * P);
    int m0 = std::max(0, std::min(r, 5) - 1);
    int m1 = std::max(0, std::min(r, 6) - 1);
    int delta = m1 - m0;
    int f0_max = std::min(x, quota);
    const int sumcap =
        std::accumulate(part.begin() + 1, part.end(), 0,
                        [P](int total, int a) { return total + P - a; });
    int max_fs = std::min(qactive, sumcap);
    int us_cap = m0 * x + delta * f0_max;
    int best = INF;
    std::map<int, vector<Frontier>> dp_cache;
    for (int e = 0; e <= 20; ++e) {
        int G = root_g(a0, e);
        if (G < 0)
            continue;
        int cap = std::min(16, e);
        if (!dp_cache.count(cap)) {
            vector<Frontier> dp(max_fs + 1);
            dp[0] = {{0, 0}};
            for (size_t i = 1; i < part.size(); ++i) {
                int b = part[i], phi = terms[i];
                int qcap = b * cap;
                int max_fi = std::min(P - b, max_fs);
                vector<std::pair<int, int>> opts;
                for (int fi = 0; fi <= max_fi; ++fi) {
                    int slack = P - fi - b;
                    int residual = std::max(0, phi - std::min(slack, qcap));
                    int need = std::max(0, std::min(phi, slack) - qcap);
                    opts.push_back({std::min(x, need), residual});
                }
                vector<std::map<int, int>> nxt(max_fs + 1);
                for (int fs = 0; fs <= max_fs; ++fs) {
                    if (dp[fs].empty())
                        continue;
                    for (int fi = 0; fi <= std::min(max_fi, max_fs - fs);
                         ++fi) {
                        int useful = opts[fi].first, residual = opts[fi].second;
                        auto &target = nxt[fs + fi];
                        for (const auto &oc : dp[fs]) {
                            int nu = std::min(us_cap, oc.first + useful);
                            int nc = oc.second + residual;
                            auto it = target.find(nu);
                            if (it == target.end() || nc < it->second)
                                target[nu] = nc;
                        }
                    }
                }
                for (int fs = 0; fs <= max_fs; ++fs)
                    dp[fs] = nxt[fs].empty() ? Frontier() : prune(nxt[fs]);
            }
            dp_cache[cap] = dp;
        }
        const auto &dp = dp_cache[cap];
        for (int f0 = 0; f0 <= f0_max; ++f0) {
            int target_fs = std::max(0, qactive - f0);
            if (target_fs > max_fs)
                continue;
            int bigres = std::max(0, G - (x - f0));
            int extra_budget = m0 * x + delta * f0;
            int constraint = 6 * P - R + bigres;
            const int candidate = std::accumulate(
                dp[target_fs].begin(), dp[target_fs].end(), INF,
                [&](int current, const std::pair<int, int> &uc) {
                    return std::min(current,
                                    constraint + uc.second -
                                        std::min(extra_budget, uc.first));
                });
            best = std::min(best, candidate);
        }
    }
    return best == INF ? -1 : best;
}

static int degree_aug_one(const Part &part, int P, const vector<int> &terms,
                          int delta) {
    const int R = std::accumulate(part.begin(), part.end(), 0);
    int s = static_cast<int>(part.size()), largest = part[0],
        extra = P - largest;
    if (extra < 0 || R > 6 * P || delta < 0 || delta > largest - 1)
        return -1;
    int rooted = layer(largest, delta, true);
    if (rooted < 0)
        return -1;
    int per_vertex = 4 * std::min(4, delta + 1);
    int inside = std::min(20, delta);
    int quota = 4 * P;
    if (quota > N * P - R)
        return -1;
    int aq = std::max(0, quota - (N - s) * P);
    int base = 0, freev = 0;
    for (size_t i = 0; i < part.size(); ++i) {
        int a = part[i];
        int value = i == 0 ? std::max(terms[0], rooted) : terms[i];
        int cap =
            i == 0 ? extra
                   : a * inside +
                         std::min(a, extra) * std::max(0, per_vertex - inside) +
                         extra;
        int c = value - P + a;
        int b = std::max(std::max(0, value - cap), c);
        base += b;
        freev += std::min(P - a, std::max(0, b - c));
    }
    return 6 * P - R + base + std::max(0, aq - freev);
}

static int degree_aug_bound(const Part &part, int P, const vector<int> &terms) {
    int best = INF;
    for (int d = 0; d <= std::min(20, part[0] - 1); ++d) {
        int v = degree_aug_one(part, P, terms, d);
        if (v >= 0)
            best = std::min(best, v);
    }
    return best == INF ? -1 : best;
}

static void partitions(int rem, int mx, int left, Part &cur,
                       vector<Part> &out) {
    if (rem == 0) {
        out.push_back(cur);
        return;
    }
    if (left == 0)
        return;
    for (int z = std::min(rem, mx); z >= 1; --z) {
        cur.push_back(z);
        partitions(rem - z, z, left - 1, cur, out);
        cur.pop_back();
    }
}

int main(int argc, char **argv) {
    if (argc < 4) {
        std::fprintf(stderr,
                     "usage: %s <cert|audit|low> <rmin> <rmax> [target]\n",
                     argv[0]);
        return 2;
    }
    std::string mode = argv[1];
    int rmin = std::atoi(argv[2]), rmax = std::atoi(argv[3]);
    int target = argc > 4 ? std::atoi(argv[4]) : 298;
    if (mode != "cert" && mode != "audit" && mode != "low") {
        std::fprintf(stderr, "unknown mode %s\n", mode.c_str());
        return 2;
    }
    for (int a = 0; a < 64; ++a)
        PHI[a] = a <= 26 ? (mode == "audit" ? AUDIT[a] : CERT[a]) : 170;
    if (mode == "low") {
        static const int LOW[8] = {148, 155, 159, 159, 165, 168, 171, 174};
        for (int i = 0; i < 8; ++i)
            PHI[19 + i] = std::max(PHI[19 + i], LOW[i]);
    }
    const char *names[4] = {"plain", "ordinary", "extra", "degaug"};
    for (int r = rmin; r <= rmax; ++r) {
        vector<Part> parts;
        Part cur;
        partitions(r, r, N, cur, parts);
        long states = 0;
        long surv[16] = {0};
        std::map<Part, int> shape_surv[16];
        std::vector<std::pair<Part, int>> full_survivors;
        for (auto &part : parts) {
            vector<int> terms(part.size());
            std::transform(part.begin(), part.end(), terms.begin(),
                           [](int a) { return PHI[a]; });
            for (int P = part[0]; P <= r; ++P) {
                int v[4];
                v[0] = plain_bound(part, P, terms);
                if (v[0] < 0)
                    continue;
                v[1] = ordinary_bound(part, P, terms);
                v[2] = extra_bound(part, P, terms);
                v[3] = degree_aug_bound(part, P, terms);
                ++states;
                for (int mask = 1; mask < 16; ++mask) {
                    int m = -1;
                    for (int i = 0; i < 4; ++i)
                        if (mask >> i & 1)
                            m = std::max(m, v[i]);
                    if (m < target) {
                        ++surv[mask];
                        shape_surv[mask][part] = 1;
                    }
                }
                int mall = std::max(std::max(v[0], v[1]), std::max(v[2], v[3]));
                if (mall < target)
                    full_survivors.push_back({part, P});
            }
        }
        std::printf("r=%d mode=%s target=%d states=%ld\n", r, mode.c_str(),
                    target, states);
        for (int mask = 1; mask < 16; ++mask) {
            std::string label;
            for (int i = 0; i < 4; ++i)
                if (mask >> i & 1)
                    label += std::string(label.empty() ? "" : "+") + names[i];
            std::printf("  %-32s survivors=%ld shapes=%zu\n", label.c_str(),
                        surv[mask], shape_surv[mask].size());
        }
        for (auto &sp : full_survivors) {
            std::printf("  ALL-STAGE SURVIVOR P=%d [", sp.second);
            for (size_t i = 0; i < sp.first.size(); ++i)
                std::printf("%s%d", i ? "," : "", sp.first[i]);
            std::printf("]\n");
        }
    }
    return 0;
}

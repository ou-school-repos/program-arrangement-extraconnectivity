// Exact-integer ablation of the A(10,5) residual slice bounds.
//
// Reads phi94ext and low94' from the Lean source, constructs the 110 states
// left by the proved plain+symbol-exclusion bound at R=26..29, and tests all
// subsets of {ordinary, extra, degree_aug}.  This is a reproducible arithmetic
// diagnostic, not a proof of the graph-theoretic bounds' hypotheses.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <regex>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

namespace {
using Profile = std::map<int, int>;
using Part = std::vector<int>;
std::uint64_t closedFormEvals = 0;
std::uint64_t dpComparisons = 0;
long long extraDpNanos = 0;
long long extraClosedNanos = 0;
bool closedOnly = false;
// Enable the containing-slice coverage upgrade
// (`symbol_exclusion_contains_freq` at M - f0 for the secondary slices that
// carry s0) in `frequencyCoupledBound`.
bool gCoverage = false;

long long nowNanos() {
    return std::chrono::duration_cast<std::chrono::nanoseconds>(
               std::chrono::steady_clock::now().time_since_epoch())
        .count();
}

std::string partString(const Part &part) {
    std::ostringstream out;
    out << "(";
    for (std::size_t i = 0; i < part.size(); ++i) {
        if (i)
            out << ",";
        out << part[i];
    }
    out << ")";
    return out.str();
}

[[noreturn]] void closedFormMismatch(const Part &part, int R, int P, int cap,
                                     int e, int f0, int targetFs, int budget,
                                     int dpMinimum, int closedMinimum,
                                     bool a94) {
    std::ostringstream out;
    out << "closed-form " << (a94 ? "A(9,4) " : "")
        << "extra allocation disagrees with Pareto DP: part="
        << partString(part) << " R=" << R << " P=" << P << " e=" << e
        << " cap=" << cap << " f0=" << f0 << " T=" << targetFs
        << " budget=" << budget << " dp=" << dpMinimum
        << " closed=" << closedMinimum;
    throw std::runtime_error(out.str());
}

std::string readFile(const std::string &path) {
    std::ifstream in(path);
    if (!in)
        throw std::runtime_error("cannot read " + path);
    std::ostringstream out;
    out << in.rdbuf();
    return out.str();
}

// Strictly parse a numeric Lean match function. A permitted final fallback is
// checked literally; all other nonblank lines must be numeric match arms.
Profile parseFunction(const std::string &src, const std::string &name,
                      const std::string &fallback) {
    const std::string marker = "def " + name + " : ℕ → ℕ";
    auto start = src.find(marker);
    if (start == std::string::npos)
        throw std::runtime_error("missing " + name);
    auto end = src.find("\n\n", start);
    if (end == std::string::npos)
        throw std::runtime_error("unterminated " + name);
    std::istringstream lines(src.substr(start, end - start));
    std::string line;
    std::getline(lines, line);
    if (line != marker)
        throw std::runtime_error("unexpected header in " + name);
    const std::regex arm(R"(^\s*\|\s*(\d+)\s*=>\s*(\d+)\s*(?:--.*)?$)");
    Profile values;
    bool foundFallback = false;
    while (std::getline(lines, line)) {
        auto first = line.find_first_not_of(" \t\r");
        if (first == std::string::npos)
            continue;
        auto last = line.find_last_not_of(" \t\r");
        std::string text = line.substr(first, last - first + 1);
        if (text == fallback) {
            foundFallback = true;
            continue;
        }
        std::smatch m;
        if (!std::regex_match(line, m, arm))
            throw std::runtime_error("unsupported line in " + name + ": " +
                                     line);
        if (!values.emplace(std::stoi(m[1]), std::stoi(m[2])).second)
            throw std::runtime_error("duplicate arm in " + name);
    }
    if (!foundFallback)
        throw std::runtime_error("missing fallback in " + name);
    return values;
}

Profile readPhi(const std::string &root) {
    auto a105 =
        readFile(root + "/proofs/Arrangement/A105SliceClosureResearch.lean");
    auto ext =
        readFile(root + "/proofs/Arrangement/A105ProfileClosureResearch.lean");
    auto sym = readFile(root + "/proofs/Arrangement/A105SymbolExclusion.lean");
    auto freq =
        readFile(root + "/proofs/Arrangement/A105FrequencyCoupled.lean");
    auto walk = readFile(root + "/proofs/Arrangement/A105BootstrapWalk.lean");
    Profile small = parseFunction(a105, "phi94small", "| _ => 0");
    Profile extArms = parseFunction(ext, "phi94ext", "| a => phi94small a");
    Profile result;
    for (int x = 1; x <= 26; ++x) {
        auto e = extArms.find(x);
        auto s = small.find(x);
        if (e != extArms.end())
            result[x] = e->second;
        else if (s != small.end())
            result[x] = s->second;
        else
            throw std::runtime_error("phi94ext table misses volume " +
                                     std::to_string(x));
    }
    Profile raised = parseFunction(sym, "low94'", "| x => low94 x");
    for (auto [x, y] : raised)
        result[x] = y;
    // The joint f0 certificate raises Phi_{9,4}(22) from 159 to 161; mirror
    // `low94f` so the C++ profile matches the one `check105_f0` is run against.
    Profile raisedF = parseFunction(freq, "low94f", "| x => low94' x");
    for (auto [x, y] : raisedF)
        result[x] = y;
    // This is the proved A105BootstrapWalk low94 branch for 27..60.
    const std::regex lowDecl(
        R"(def low94 \(x : ℕ\) : ℕ := if x ≤ 26 then phi94ext x else if x ≤ 60 then 170 else 0)");
    if (!std::regex_search(walk, lowDecl))
        throw std::runtime_error(
            "could not verify low94 27..60 fallback in Lean source");
    for (int x = 27; x <= 29; ++x)
        result[x] = 170;
    return result;
}

Profile readPhi83(const std::string &root) {
    auto baseSrc =
        readFile(root + "/proofs/Arrangement/A94StateUniquenessResearch.lean");
    auto betterSrc =
        readFile(root + "/proofs/Arrangement/A83ProfileResearch.lean");
    Profile base = parseFunction(baseSrc, "phi83", "| _ => 0");
    Profile overrides =
        parseFunction(betterSrc, "phi83better", "| a => phi83 a");
    Profile out;
    for (int x = 1; x <= 26; ++x) {
        auto a = overrides.find(x), b = base.find(x);
        if (a != overrides.end())
            out[x] = a->second;
        else if (b != base.end())
            out[x] = b->second;
        else
            throw std::runtime_error("phi83better misses volume " +
                                     std::to_string(x));
    }
    return out;
}

int choose2(int x) { return x * (x - 1) / 2; }
int balPair(int r, int d) {
    int q = d / r, rem = d % r;
    return rem * choose2(q + 1) + (r - rem) * choose2(q);
}
int bMin(int k, int m, int d) {
    return d * (k - 1) * m - choose2(d) + balPair(k, d) + balPair(m, d);
}

// The independently dual-certified O3 boundary table used by the rooted
// layer inequality. Its certificate is scripts/check_o3_degree_codegree_lp.py.
const std::vector<int> O3 = {0,  10, 20, 27, 30, 31, 33, 35, 36,
                             36, 37, 37, 37, 37, 37, 37, 37, 36,
                             36, 36, 35, 35, 34, 34, 33, 33, 32};
const std::vector<int> O3_83 = {0,  5,  10, 12, 13, 14, 13, 14, 14,
                                14, 14, 14, 13, 13, 12, 12, 11, 11,
                                10, 10, 9,  8,  8,  7,  6,  6,  5};

int layer(int a, int d, bool inside) {
    int l1 = inside ? 20 - d : (d > 0 ? 1 : 0);
    int t = inside ? a - 1 - d : a - d;
    if (t < 0 || t >= static_cast<int>(O3.size()))
        return -1;
    int best = 1'000'000;
    for (int t2 = 0; t2 <= t; ++t2) {
        int t3 = t - t2;
        int shadow = std::max(0, 10 * t2 - choose2(t2) - t3);
        best = std::min(best, l1 + std::max(0, bMin(4, 5, d) - t2) +
                                  std::max(shadow, O3[t3]));
    }
    return best;
}
int layer83(int a, int d, bool inside = true) {
    int l1 = inside ? 15 - d : (d > 0 ? 1 : 0);
    int t = inside ? a - 1 - d : a - d;
    if (t < 0 || t >= static_cast<int>(O3_83.size()))
        return -1;
    int best = 1'000'000;
    for (int t2 = 0; t2 <= t; ++t2) {
        int t3 = t - t2;
        int shadow = std::max(0, 5 * t2 - choose2(t2) - t3);
        best = std::min(best, l1 + std::max(0, bMin(3, 5, d) - t2) +
                                  std::max(shadow, O3_83[t3]));
    }
    return best;
}

int clipped(int a, int b) { return std::max(0, a - b); }
int maxProfile(const Part &part, const Profile &phi) {
    return std::accumulate(part.begin(), part.end(), 0,
                           [&](int total, int a) { return total + phi.at(a); });
}

int plainBound(const Part &part, int R, int P, const Profile &phi) {
    const int sumPhi = maxProfile(part, phi);
    const int residual =
        std::accumulate(part.begin(), part.end(), 0, [&](int total, int a) {
            return total + clipped(phi.at(a) + a, P);
        });
    return std::max(sumPhi, 6 * P - R + residual);
}
int coupledBound(const Part &part, int R, int P, const Profile &phi) {
    int out = 6 * P - R + clipped(phi.at(part[0]) + part[0], P);
    const int B = clipped(4, P - part[0]);
    out +=
        std::accumulate(part.begin() + 1, part.end(), 0, [&](int total, int a) {
            return total + std::max(clipped(phi.at(a) + a, P), B);
        });
    return out;
}

// Joint frequency relaxation for the symbol-exclusion bound.  Fix f0, the
// number of pool prefixes containing the symbol of the largest slice.  The
// remaining occupied-symbol frequencies have total at least
// K*P - (n-t)*P - f0 (there are n-t unoccupied symbols, each with capacity P).
// Frequencies up to `free` cost no more than the per-slice floor; any excess
// raises the sum of slice-boundary lower bounds one-for-one.
// Containing-slice coverage gain.  Every pool word containing s0 sits in some
// secondary slice (the s0-slice avoids s0 and projectionPool is the union of
// the slices), so the slices hitting the containing case carry total size at
// least f0.  Each such slice may use the sharper
// `symbol_exclusion_contains_freq` floor (k-1)(n-k-1)+1 - f0 instead of the
// avoids-case k - f0.  The adversary chooses which slices to charge, so we take
// the cheapest set of secondary slices whose sizes sum to at least f0.  Both
// gains are nonnegative, so the min-cost cover is the right relaxation.
int minCoverGain(const std::vector<int> &xs, int f0,
                 const std::function<int(int)> &gain) {
    if (f0 <= 0 || xs.empty())
        return 0;
    const int cap = std::accumulate(xs.begin(), xs.end(), 0);
    if (f0 > cap)
        return 0; // Infeasible for this f0; the caller already rejected it.
    constexpr int kInf = 1 << 20;
    std::vector<int> dp(static_cast<std::size_t>(cap) + 1, kInf);
    dp[0] = 0;
    for (const int x : xs)
        for (int j = cap; j >= x; --j)
            if (dp[static_cast<std::size_t>(j - x)] != kInf)
                dp[static_cast<std::size_t>(j)] =
                    std::min(dp[static_cast<std::size_t>(j)],
                             dp[static_cast<std::size_t>(j - x)] + gain(x));
    int best = kInf;
    for (int j = f0; j <= cap; ++j)
        best = std::min(best, dp[static_cast<std::size_t>(j)]);
    return best == kInf ? 0 : best;
}

// Joint frequency relaxation for the symbol-exclusion bound.  Fix f0, the
// number of pool prefixes containing the symbol of the largest slice.  The
// remaining occupied-symbol frequencies have total at least
// K*P - (n-t)*P - f0 (there are n-t unoccupied symbols, each with capacity P).
// Frequencies up to `free` cost no more than the per-slice floor; any excess
// raises the sum of slice-boundary lower bounds one-for-one.
//
// With `coverage`, secondary slices that actually contain s0 additionally get
// the containing-case floor M - f0 (M = (K-1)(N-K)+1) rather than K - f0; see
// `minCoverGain` for the minimization over which slices those are.
int frequencyCoupledBound(const Part &part, int R, int P, const Profile &phi,
                          int N = 9, int K = 4, bool coverage = false) {
    const int n = N + 1;
    const int t = static_cast<int>(part.size());
    const int M = (K - 1) * (N - K) + 1;
    const int BctShift = M - K; // >= 0 in every configuration we call this with
    std::vector<int> rest(part.begin() + 1, part.end());
    int best = 1'000'000;
    for (int f0 = 0; f0 <= P - part.front(); ++f0) {
        const int baseA = phi.at(part.front()) + part.front() - P + f0;
        const int B = std::max(0, K - f0);
        int floorTotal = 0;
        int freeTotal = 0;
        int secondaryCapacity = 0;
        for (const int x : rest) {
            const int A = phi.at(x) + x - P;
            const int capacity = P - x;
            floorTotal += std::max({0, A, B});
            freeTotal += std::min(capacity, std::max(0, B - A));
            secondaryCapacity += capacity;
        }
        const int requiredSecondaryFrequency =
            std::max(0, K * P - (n - t) * P - f0);
        if (requiredSecondaryFrequency > secondaryCapacity)
            continue; // This (shape, pool, f0) is infeasible.
        int gainFloor = 0;
        int gainNet = 0;
        if (coverage && BctShift > 0) {
            const int Bct = std::max(
                0, M - f0); // theorem floor; B + (M-K) overstates it for f0 > K
            gainFloor = minCoverGain(rest, f0, [&](int x) {
                const int A = phi.at(x) + x - P;
                return std::max({0, A, Bct}) - std::max({0, A, B});
            });
            gainNet = minCoverGain(rest, f0, [&](int x) {
                const int A = phi.at(x) + x - P;
                const int capacity = P - x;
                const int fGain = std::max({0, A, Bct}) - std::max({0, A, B});
                const int uGain = std::min(capacity, std::max(0, Bct - A)) -
                                  std::min(capacity, std::max(0, B - A));
                return fGain - uGain;
            });
        }
        const int candidate = (N + 1 - K) * P - R + std::max(0, baseA) +
                              std::max(floorTotal + gainFloor,
                                       floorTotal + requiredSecondaryFrequency -
                                           freeTotal + gainNet);
        best = std::min(best, candidate);
    }
    return best;
}

int rootG(int a, int e, const Profile &phi) {
    int best = 1'000'000;
    if (e <= a - 1) {
        int v = layer(a, e, true);
        if (v >= 0)
            best = std::min(best, std::max(phi.at(a), v));
    }
    if (e <= a) {
        int v = layer(a, e, false);
        if (v >= 0)
            best = std::min(best, std::max(phi.at(a), v));
    }
    if (e <= 6)
        best = std::min(best, phi.at(a));
    return best == 1'000'000 ? -1 : best;
}

int incidenceBound(const Part &part, int R, int P, const Profile &phi,
                   const std::vector<int> &caps, int largestPhi, int alphabet,
                   int childDegree) {
    int quota = childDegree * P, s = static_cast<int>(part.size());
    int lead = alphabet - childDegree;
    if (R > lead * P || quota > alphabet * P - R)
        return -1;
    int active = std::max(0, quota - (alphabet - s) * P);
    int base = 0, free = 0;
    for (std::size_t i = 0; i < part.size(); ++i) {
        int a = part[i], value = i == 0 ? largestPhi : phi.at(a);
        int c = value - P + a;
        int floor = std::max(0, value - caps[i]);
        int b = std::max(floor, c);
        int u = std::min(P - a, std::max(0, b - c));
        base += b;
        free += u;
    }
    return lead * P - R + base + std::max(0, active - free);
}

int ordinaryBound(const Part &part, int R, int P, const Profile &phi) {
    int best = 1'000'000, x = P - part[0];
    if (R > 6 * P)
        return -1;
    for (int e = 0; e <= 20; ++e) {
        int G = rootG(part[0], e, phi);
        if (G < 0)
            continue;
        std::vector<int> caps{x};
        for (std::size_t i = 1; i < part.size(); ++i)
            caps.push_back(part[i] * std::min(16, e) + x);
        int v = incidenceBound(part, R, P, phi, caps, G, 10, 4);
        if (v >= 0)
            best = std::min(best, v);
    }
    return best == 1'000'000 ? -1 : best;
}

using CostMap = std::map<int, int>; // useful -> minimum residual cost
std::vector<std::vector<std::pair<int, int>>>
prune(const std::vector<CostMap> &maps) {
    std::vector<std::vector<std::pair<int, int>>> out(maps.size());
    for (std::size_t fs = 0; fs < maps.size(); ++fs) {
        int bestCost = 1'000'000;
        for (auto it = maps[fs].rbegin(); it != maps[fs].rend(); ++it) {
            if (it->second < bestCost) {
                out[fs].push_back(*it);
                bestCost = it->second;
            }
        }
    }
    return out;
}

using FrontierTable = std::vector<std::vector<std::pair<int, int>>>;

// Shared Pareto DP builder for the small-slice extra-allocation problem.
// Both the A(10,5) stage and the one-rung A(9,4) lift pass their stage
// constants through `cap`, `x`, `maxFs`, and `usCap`.
FrontierTable buildExtraFrontier(const Part &part, int P, int cap, int x,
                                 int maxFs, int usCap, const Profile &phi) {
    std::vector<CostMap> dp(maxFs + 1), next(maxFs + 1);
    dp[0][0] = 0;
    for (std::size_t i = 1; i < part.size(); ++i) {
        for (auto &m : next)
            m.clear();
        int b = part[i], qcap = b * cap;
        int maxFi = std::min(P - b, maxFs);
        for (int fs = 0; fs <= maxFs; ++fs) {
            for (const auto &[oldUs, oldCost] : dp[fs]) {
                for (int fi = 0; fi <= std::min(maxFi, maxFs - fs); ++fi) {
                    int slack = P - fi - b;
                    int residual =
                        std::max(0, phi.at(b) - std::min(slack, qcap));
                    int need = std::max(0, std::min(phi.at(b), slack) - qcap);
                    int use = std::min(x, need);
                    int nu = std::min(usCap, oldUs + use);
                    int cost = oldCost + residual;
                    auto it = next[fs + fi].find(nu);
                    if (it == next[fs + fi].end() || cost < it->second)
                        next[fs + fi][nu] = cost;
                }
            }
        }
        dp.swap(next);
    }
    return prune(dp);
}

// Closed form for the small-slice allocation problem. The old DP minimizes
// residual cost minus capped useful absorption at total incidence T.
int extraClosedForm(const Part &part, int P, int cap, int T, int budget,
                    const Profile &phi) {
    const int totalSlack =
        std::accumulate(part.begin() + 1, part.end(), 0,
                        [P](int total, int a) { return total + P - a; });
    if (T < 0 || T > totalSlack)
        throw std::runtime_error(
            "extraClosedForm precondition T <= sum(P-b) violated: part=" +
            partString(part) + " P=" + std::to_string(P) + " T=" +
            std::to_string(T) + " totalSlack=" + std::to_string(totalSlack));
    int base = 0, zeroSteps = 0, usefulSteps = 0;
    for (std::size_t i = 1; i < part.size(); ++i) {
        const int b = part[i];
        const int slack = P - b;
        const int qcap = b * cap;
        const int A = std::min(phi.at(b), qcap + (P - part[0]));
        const int M = std::min(phi.at(b), qcap);
        const int z = slack - std::min(slack, A);
        const int u = std::min(slack, A) - std::min(slack, M);
        const int r = std::min(slack, M);
        base += phi.at(b) - r;
        zeroSteps += z;
        usefulSteps += u;
    }
    const int tail = std::max(0, T - zeroSteps - usefulSteps);
    const int available = std::max(0, usefulSteps - std::max(0, T - zeroSteps));
    return base + tail - std::min(budget, available);
}

int extraBound(const Part &part, int R, int P, const Profile &phi) {
    int a0 = part[0], x = P - a0, s = static_cast<int>(part.size());
    if (R > 6 * P)
        return -1;
    int quota = 4 * P;
    int qactive = std::max(0, quota - (10 - s) * P);
    int r = s - 1;
    int m0 = std::max(0, std::min(r, 5) - 1);
    int m1 = std::max(0, std::min(r, 6) - 1);
    int delta = m1 - m0;
    int f0max = std::min(x, quota);
    const int maxFs = std::min(
        qactive,
        std::accumulate(part.begin() + 1, part.end(), 0,
                        [&](int total, int a) { return total + P - a; }));
    int usCap = m0 * x + delta * f0max;
    int best = 1'000'000;
    std::map<int, FrontierTable> cache;
    for (int e = 0; e <= 20; ++e) {
        int G = rootG(a0, e, phi);
        if (G < 0)
            continue;
        int cap = std::min(16, e);
        const FrontierTable *dpPtr = nullptr;
        if (!closedOnly) {
            auto itCache = cache.find(cap);
            if (itCache == cache.end()) {
                long long t0 = nowNanos();
                FrontierTable table =
                    buildExtraFrontier(part, P, cap, x, maxFs, usCap, phi);
                extraDpNanos += nowNanos() - t0;
                itCache = cache.emplace(cap, std::move(table)).first;
            }
            dpPtr = &itCache->second;
        }
        for (int f0 = 0; f0 <= f0max; ++f0) {
            int targetFs = std::max(0, qactive - f0);
            if (targetFs > maxFs)
                continue;
            int bigres = std::max(0, G - (x - f0));
            int extraBudget = m0 * x + delta * f0;
            int constraint = 6 * P - R + bigres;
            long long tClosed = nowNanos();
            const int closedMinimum =
                extraClosedForm(part, P, cap, targetFs, extraBudget, phi);
            extraClosedNanos += nowNanos() - tClosed;
            ++closedFormEvals;
            int candidate;
            if (closedOnly) {
                candidate = closedMinimum;
            } else {
                const auto &frontier = (*dpPtr)[targetFs];
                if (frontier.empty())
                    throw std::runtime_error(
                        "empty Pareto DP frontier at part=" + partString(part) +
                        " R=" + std::to_string(R) + " P=" + std::to_string(P) +
                        " e=" + std::to_string(e) + " f0=" +
                        std::to_string(f0) + " T=" + std::to_string(targetFs));
                int dpMinimum = 1'000'000;
                for (auto [us, cost] : frontier)
                    dpMinimum =
                        std::min(dpMinimum, cost - std::min(extraBudget, us));
                ++dpComparisons;
                if (dpMinimum != closedMinimum)
                    closedFormMismatch(part, R, P, cap, e, f0, targetFs,
                                       extraBudget, dpMinimum, closedMinimum,
                                       false);
                candidate = dpMinimum;
            }
            best = std::min(best, constraint + candidate);
        }
    }
    return best == 1'000'000 ? -1 : best;
}

int degreeAugBound(const Part &part, int R, int P, const Profile &phi) {
    int a0 = part[0], x = P - a0, best = 1'000'000;
    if (R > 6 * P)
        return -1;
    for (int d = 0; d <= std::min(20, a0 - 1); ++d) {
        int rooted = layer(a0, d, true);
        if (rooted < 0)
            continue;
        int value = std::max(phi.at(a0), rooted);
        int perVertex = 4 * std::min(4, d + 1), inside = std::min(20, d);
        std::vector<int> caps{x};
        for (std::size_t i = 1; i < part.size(); ++i) {
            int b = part[i];
            caps.push_back(b * inside +
                           std::min(b, x) * std::max(0, perVertex - inside) +
                           x);
        }
        int v = incidenceBound(part, R, P, phi, caps, value, 10, 4);
        if (v >= 0)
            best = std::min(best, v);
    }
    return best == 1'000'000 ? -1 : best;
}

void enumerateParts(int rem, int cap, int slots, Part &cur,
                    const std::function<void(const Part &)> &visit) {
    if (rem == 0) {
        visit(cur);
        return;
    }
    if (slots == 0)
        return;
    for (int x = std::min(rem, cap); x >= 1; --x) {
        if (x * slots < rem)
            break;
        cur.push_back(x);
        enumerateParts(rem - x, x, slots - 1, cur, visit);
        cur.pop_back();
    }
}

int coupledBound83to94(const Part &part, int R, int P, const Profile &phi) {
    int out = 6 * P - R + clipped(phi.at(part[0]) + part[0], P);
    const int B = clipped(3, P - part[0]);
    out +=
        std::accumulate(part.begin() + 1, part.end(), 0, [&](int total, int a) {
            return total + std::max(clipped(phi.at(a) + a, P), B);
        });
    return out;
}
int degreeAugBound83to94(const Part &part, int R, int P, const Profile &phi) {
    int a0 = part[0], x = P - a0, best = 1'000'000;
    if (R > 6 * P)
        return -1;
    for (int d = 0; d <= std::min(15, a0 - 1); ++d) {
        int rooted = layer83(a0, d);
        if (rooted < 0)
            continue;
        int value = std::max(phi.at(a0), rooted);
        int perVertex = 3 * std::min(4, d + 1), inside = std::min(15, d);
        std::vector<int> caps{x};
        for (std::size_t i = 1; i < part.size(); ++i) {
            int b = part[i];
            caps.push_back(b * inside +
                           std::min(b, x) * std::max(0, perVertex - inside) +
                           x);
        }
        int v = incidenceBound(part, R, P, phi, caps, value, 9, 3);
        if (v >= 0)
            best = std::min(best, v);
    }
    return best == 1'000'000 ? -1 : best;
}
int rootG83(int a, int e, const Profile &phi) {
    int best = 1'000'000;
    if (e <= a - 1) {
        int v = layer83(a, e);
        if (v >= 0)
            best = std::min(best, std::max(phi.at(a), v));
    }
    if (e <= a) {
        int v = layer83(a, e, false);
        if (v >= 0)
            best = std::min(best, std::max(phi.at(a), v));
        else if (e <= 6)
            best = std::min(best, phi.at(a));
    }
    if (e <= 6)
        best = std::min(best, phi.at(a));
    return best == 1'000'000 ? -1 : best;
}

int ordinaryBound83to94(const Part &part, int R, int P, const Profile &phi) {
    int best = 1'000'000, x = P - part[0];
    if (x < 0 || R > 6 * P)
        return -1;
    for (int e = 0; e <= 15; ++e) {
        int G = rootG83(part[0], e, phi);
        if (G < 0)
            continue;
        std::vector<int> caps{x};
        for (std::size_t i = 1; i < part.size(); ++i)
            caps.push_back(part[i] * std::min(15, e) + x);
        int v = incidenceBound(part, R, P, phi, caps, G, 9, 3);
        if (v >= 0)
            best = std::min(best, v);
    }
    return best == 1'000'000 ? -1 : best;
}

int extraBound83to94(const Part &part, int R, int P, const Profile &phi) {
    int a0 = part[0], x = P - a0, s = static_cast<int>(part.size());
    if (x < 0 || R > 6 * P)
        return -1;
    int quota = 3 * P;
    int qactive = std::max(0, quota - (9 - s) * P);
    int r = s - 1;
    int m0 = std::max(0, std::min(r, 5) - 1);
    int m1 = std::max(0, std::min(r, 6) - 1);
    int delta = m1 - m0;
    int f0max = std::min(x, quota);
    int maxFs = std::min(qactive, std::accumulate(part.begin() + 1, part.end(),
                                                  0, [&](int total, int b) {
                                                      return total + P - b;
                                                  }));
    int usCap = m0 * x + delta * f0max;
    int best = 1'000'000;
    std::map<int, FrontierTable> cache;
    for (int e = 0; e <= 15; ++e) {
        int G = rootG83(a0, e, phi);
        if (G < 0)
            continue;
        int cap = std::min(15, e);
        const FrontierTable *dpPtr = nullptr;
        if (!closedOnly) {
            auto it = cache.find(cap);
            if (it == cache.end()) {
                long long t0 = nowNanos();
                FrontierTable table =
                    buildExtraFrontier(part, P, cap, x, maxFs, usCap, phi);
                extraDpNanos += nowNanos() - t0;
                it = cache.emplace(cap, std::move(table)).first;
            }
            dpPtr = &it->second;
        }
        for (int f0 = 0; f0 <= f0max; ++f0) {
            int targetFs = std::max(0, qactive - f0);
            if (targetFs > maxFs)
                continue;
            int bigres = std::max(0, G - (x - f0));
            int budget = m0 * x + delta * f0;
            int constraint = 6 * P - R + bigres;
            long long tClosed = nowNanos();
            const int closedMinimum =
                extraClosedForm(part, P, cap, targetFs, budget, phi);
            extraClosedNanos += nowNanos() - tClosed;
            ++closedFormEvals;
            int candidate;
            if (closedOnly) {
                candidate = closedMinimum;
            } else {
                const auto &frontier = (*dpPtr)[targetFs];
                if (frontier.empty())
                    throw std::runtime_error(
                        "empty A(9,4) Pareto DP frontier at part=" +
                        partString(part) + " R=" + std::to_string(R) +
                        " P=" + std::to_string(P) + " e=" + std::to_string(e) +
                        " f0=" + std::to_string(f0) +
                        " T=" + std::to_string(targetFs));
                int dpMinimum = 1'000'000;
                for (auto [us, cost] : frontier)
                    dpMinimum =
                        std::min(dpMinimum, cost - std::min(budget, us));
                ++dpComparisons;
                if (dpMinimum != closedMinimum)
                    closedFormMismatch(part, R, P, cap, e, f0, targetFs, budget,
                                       dpMinimum, closedMinimum, true);
                candidate = dpMinimum;
            }
            best = std::min(best, constraint + candidate);
        }
    }
    return best == 1'000'000 ? -1 : best;
}

// Lower bound on Phi_{9,4}(R) from the A(8,3) table using only the symbol
// bounds (plain, coupled, and optionally the joint f0-frequency relaxation),
// i.e. without the ordinary / extra / degree-augmented stages.  Used to see how
// much of the one-rung lift the f0 unification alone provides.
int liftBaseOnly(const Profile &phi83, int R, bool withFrequency) {
    int best = 1'000'000;
    Part cur;
    enumerateParts(R, R, 9, cur, [&](const Part &part) {
        int firstP = std::max(part[0], (R + 5) / 6);
        for (int P = firstP; P <= R; ++P) {
            int base = std::max(plainBound(part, R, P, phi83),
                                coupledBound83to94(part, R, P, phi83));
            if (withFrequency)
                base = std::max(base, frequencyCoupledBound(part, R, P, phi83,
                                                            8, 3, gCoverage));
            best = std::min(best, base);
        }
    });
    return best;
}

// Best A(9,4) lower bound at volume R reachable from A(8,3) using every
// stage (plain, symbol-exclusion, joint f0, ordinary, extra, degree_aug).
int allStagesLift(const Profile &phi83, int R, bool withOrdinary = true,
                  bool withDegree = true) {
    int best = 1'000'000;
    Part cur;
    enumerateParts(R, R, 9, cur, [&](const Part &part) {
        int firstP = std::max(part[0], (R + 5) / 6);
        for (int P = firstP; P <= R; ++P) {
            int base = std::max(
                {plainBound(part, R, P, phi83),
                 coupledBound83to94(part, R, P, phi83),
                 frequencyCoupledBound(part, R, P, phi83, 8, 3, gCoverage)});
            int stages = base;
            if (withOrdinary)
                stages =
                    std::max(stages, ordinaryBound83to94(part, R, P, phi83));
            stages = std::max(stages, extraBound83to94(part, R, P, phi83));
            if (withDegree)
                stages =
                    std::max(stages, degreeAugBound83to94(part, R, P, phi83));
            best = std::min(best, stages);
        }
    });
    return best;
}

// Probe: for each volume in [17, 26], report the best A(9,4) lower bound the
// A(8,3) rung can reach with symbol bounds only and with all four stages,
// against the profile value Lean actually uses.  Decides whether lifting more
// Phi_9,4 entries is worth formalizing.
void probeRungLifts(const Profile &phi83, const Profile &phi) {
    std::cout << "A(9,4) rung probe (symbol-only / all-stages vs profile):\n";
    for (int R = 17; R <= 26; ++R) {
        const int symOnly = liftBaseOnly(phi83, R, true);
        const int extraOnly = allStagesLift(phi83, R, false, false);
        const int ordExtra = allStagesLift(phi83, R, true, false);
        const int allStages = allStagesLift(phi83, R, true, true);
        const int have = phi.count(R) ? phi.at(R) : 0;
        std::cout << "  R=" << R << " profile=" << have
                  << " symbol-only=" << symOnly << " extra-only=" << extraOnly
                  << " ordinary+extra=" << ordExtra
                  << " all-stages=" << allStages
                  << (allStages > have ? "  LIFT" : "") << "\n";
    }
}

Profile liftPhi94OneRung(const Profile &phi83) {
    Profile lifted;
    for (int R : {18, 20, 22}) {
        int best = 1'000'000;
        Part cur;
        enumerateParts(R, R, 9, cur, [&](const Part &part) {
            int firstP = std::max(part[0], (R + 5) / 6);
            for (int P = firstP; P <= R; ++P) {
                int base = std::max({plainBound(part, R, P, phi83),
                                     coupledBound83to94(part, R, P, phi83),
                                     frequencyCoupledBound(part, R, P, phi83, 8,
                                                           3, gCoverage)});
                int ob = ordinaryBound83to94(part, R, P, phi83);
                int eb = extraBound83to94(part, R, P, phi83);
                int db = degreeAugBound83to94(part, R, P, phi83);
                best = std::min(best, std::max({base, ob, eb, db}));
            }
        });
        if (best == 1'000'000)
            throw std::runtime_error("no feasible A(9,4) lift at R=" +
                                     std::to_string(R));
        lifted[R] = best;
    }
    return lifted;
}

struct State {
    int R = 0;
    Part part;
    int P = 0;
    int base = 0, freqCoupled = 0, ordinary = 0, extra = 0, degree = 0;
};

void runAblation(const Profile &phi, const std::string &label, bool showRows) {
    std::vector<State> open;
    for (int R = 26; R <= 29; ++R) {
        Part cur;
        enumerateParts(R, R, 10, cur, [&](const Part &part) {
            int first = std::max(part[0], (R + 5) / 6);
            for (int P = first; P <= R; ++P) {
                int base = std::max(plainBound(part, R, P, phi),
                                    coupledBound(part, R, P, phi));
                if (base >= 298)
                    continue;
                open.push_back(
                    {R, part, P, base,
                     frequencyCoupledBound(part, R, P, phi, 9, 4, gCoverage),
                     ordinaryBound(part, R, P, phi),
                     extraBound(part, R, P, phi),
                     degreeAugBound(part, R, P, phi)});
            }
        });
    }
    std::map<int, int> statesByR, shapesByR, frequencySurvivors;
    std::map<std::pair<int, Part>, bool> seenShape;
    for (const auto &s : open) {
        ++statesByR[s.R];
        if (s.freqCoupled < 298)
            ++frequencySurvivors[s.R];
        seenShape[{s.R, s.part}] = true;
    }
    for (auto [key, _] : seenShape)
        ++shapesByR[key.first];
    std::cout << "\n"
              << label << " coupled-base open states: " << open.size() << "\n";
    std::cout << "joint f0-frequency bound survivors (<298):";
    for (int R = 26; R <= 29; ++R)
        std::cout << " R" << R << "=" << frequencySurvivors[R];
    std::cout << "\n";
    for (const auto &s : open) {
        if (s.R < 28 || s.freqCoupled >= 298)
            continue;
        std::cout << "  f0 survivor R=" << s.R << " part=(";
        for (const int a : s.part)
            std::cout << a << ",";
        std::cout << ") P=" << s.P << " base=" << s.base
                  << " freq=" << s.freqCoupled << "\n";
    }
    for (int R = 26; R <= 29; ++R)
        std::cout << "R=" << R << " states=" << statesByR[R]
                  << " shapes=" << shapesByR[R] << "\n";
    std::cout << "stage subsets (coupled bound always included):\n";
    for (int mask = 0; mask < 8; ++mask) {
        int survivors = 0;
        std::map<int, int> byR;
        std::set<std::pair<int, Part>> survivorShapes;
        for (const auto &s : open) {
            int b = s.base;
            if (mask & 1)
                b = std::max(b, s.ordinary);
            if (mask & 2)
                b = std::max(b, s.extra);
            if (mask & 4)
                b = std::max(b, s.degree);
            if (b < 298) {
                ++survivors;
                ++byR[s.R];
                survivorShapes.insert({s.R, s.part});
            }
        }
        std::cout << "  ";
        if (mask == 0)
            std::cout << "none";
        else {
            if (mask & 1)
                std::cout << "ordinary ";
            if (mask & 2)
                std::cout << "extra ";
            if (mask & 4)
                std::cout << "degree_aug ";
        }
        std::cout << ": survivors=" << survivors;
        for (int R = 26; R <= 29; ++R)
            std::cout << " R" << R << "=" << byR[R];
        std::cout << " shapes=" << survivorShapes.size() << "\n";
        // The `extra` row alone decides whether `degree_aug` has to be
        // formalized at all: print its surviving states so the gap to the
        // `extra + degree_aug` row is visible.
        if (showRows && mask == 2 && survivors > 0) {
            std::cout << "    extra-only survivors:\n";
            for (const auto &s : open) {
                if (std::max(s.base, s.extra) >= 298)
                    continue;
                std::cout << "      R=" << s.R << " part=(";
                for (int x : s.part)
                    std::cout << x << ",";
                std::cout << ") P=" << s.P << " base=" << s.base
                          << " freq=" << s.freqCoupled << " extra=" << s.extra
                          << " degree=" << s.degree
                          << " ordinary=" << s.ordinary << "\n";
            }
        }
    }
    if (showRows) {
        std::cout << "remaining rows with all three stages:\n";
        for (const auto &s : open) {
            int b = std::max({s.base, s.ordinary, s.extra, s.degree});
            if (b < 298) {
                std::cout << "  R=" << s.R << " part=(";
                for (int x : s.part)
                    std::cout << x << ",";
                std::cout << ") P=" << s.P << " base=" << s.base
                          << " ordinary=" << s.ordinary << " extra=" << s.extra
                          << " degree=" << s.degree << "\n";
            }
        }
    }
}

} // namespace

int main(int argc, char **argv) {
    try {
        if (argc < 2) {
            std::cerr << "usage: a105_bound_ablation REPO_ROOT "
                         "[--closed-only] [--coverage]\n";
            return 2;
        }
        for (int i = 2; i < argc; ++i) {
            const std::string opt(argv[i]);
            if (opt == "--closed-only")
                closedOnly = true;
            else if (opt == "--coverage")
                gCoverage = true;
            else {
                std::cerr << "unknown option: " << opt << "\n";
                return 2;
            }
        }
        const auto startTime = std::chrono::steady_clock::now();
        Profile phi = readPhi(argv[1]);
        std::cout << "Lean profile input: low94'/low94f parsed from "
                     "A105SymbolExclusion.lean and A105FrequencyCoupled.lean, "
                  << "phi94ext/phi94small fallback, 170 tail from "
                     "A105BootstrapWalk.lean\n";
        std::cout << "containing-slice coverage: "
                  << (gCoverage ? "on (M - f0 on charged slices)"
                                : "off (K - f0 everywhere)")
                  << "\n";
        runAblation(phi, gCoverage ? "Lean low94f + coverage" : "Lean low94f",
                    true);
        if (closedOnly)
            std::cout << "closed-form evaluations: " << closedFormEvals
                      << " (Pareto DP skipped)\n";
        else
            std::cout << "closed-form evaluations: " << closedFormEvals
                      << ", DP comparisons: " << dpComparisons << "\n";
        Profile phi83 = readPhi83(argv[1]);
        Profile lifted = phi;
        std::cout << "\none-rung A(8,3)->A(9,4) coupled profile checks:\n";
        for (int r : {18, 20, 22})
            std::cout << "  symbol bounds only at R=" << r << ": without f0 "
                      << liftBaseOnly(phi83, r, false) << ", with f0 "
                      << liftBaseOnly(phi83, r, true) << "\n";
        Profile rung = liftPhi94OneRung(phi83);
        for (int r : {18, 20, 22}) {
            int value = rung.at(r);
            std::cout << "  Phi94(" << r << ") lower bound " << value
                      << " (existing low94'=" << phi.at(r) << ")\n";
            lifted[r] = std::max(lifted[r], value);
        }
        probeRungLifts(phi83, phi);
        Profile symbolOnly = phi;
        for (int r : {18, 20, 22})
            symbolOnly[r] =
                std::max(symbolOnly[r], liftBaseOnly(phi83, r, true));
        runAblation(symbolOnly, "with symbol-only f0 lifts", false);
        runAblation(lifted, "with one-rung profile lifts", true);
        Profile liftedFull = phi;
        Profile liftedExtra = phi;
        for (int R = 17; R <= 26; ++R) {
            const int have = phi.count(R) ? phi.at(R) : 0;
            liftedFull[R] =
                std::max(have, allStagesLift(phi83, R, true, false));
            liftedExtra[R] =
                std::max(have, allStagesLift(phi83, R, false, false));
        }
        runAblation(liftedFull,
                    "with full A(9,4) rung lifts 17..26 (ordinary+extra, no "
                    "degree_aug)",
                    true);
        runAblation(liftedExtra, "with A(9,4) extra-stage lifts only 17..26",
                    true);
        if (closedOnly) {
            std::cout << "closed-form evaluations: " << closedFormEvals
                      << " (Pareto DP skipped)\n";
        } else {
            std::cout << "closed-form evaluations: " << closedFormEvals
                      << ", DP comparisons: " << dpComparisons << "\n";
        }
        const auto elapsed =
            std::chrono::duration_cast<std::chrono::milliseconds>(
                std::chrono::steady_clock::now() - startTime);
        std::cout << "phase timings: extra_dp_ms="
                  << static_cast<double>(extraDpNanos) / 1e6
                  << " extra_closed_ms="
                  << static_cast<double>(extraClosedNanos) / 1e6 << "\n";
        std::cout << "elapsed_ms: " << elapsed.count() << " ("
                  << (closedOnly ? "closed-form-only" : "DP+closed-form check")
                  << ")\n";
    } catch (const std::exception &e) {
        std::cerr << "error: " << e.what() << "\n";
        return 1;
    }
}

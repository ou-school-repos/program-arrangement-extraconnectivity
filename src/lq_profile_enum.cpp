// Enumerate abstract coordinate-slice size profiles for the incidence-hole
// envelope H = M*b-R, using the full slice gap
//   delta = M + sum_s sigma_{K-1}(a_s) - sigma_K(R).
// For each integer partition of R and K, maximize H/(R log2(2R)+delta^2)
// over M in [max(a_s), R]. This is a profile obstruction search, not a graph
// realization or proof. Build: g++ -O2 -std=c++17 src/lq_profile_enum.cpp -o
// /tmp/lq_profile_enum ; Usage: lq_profile_enum [RMAX] [KMAX]
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <vector>
using ll = long long;

static ll ipow(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r *= b;
    return r;
}
static ll chain(int k, ll t) {
    const int i = static_cast<int>(t % k);
    const ll s = t / k;
    return ipow(s + 1, i) * ipow(s, k - i);
}
static std::map<std::pair<int, int>, ll> memo;
static ll sigma(int k, int r) {
    if (r == 0)
        return 0;
    if (k == 1)
        return 1;
    const auto key = std::make_pair(k, r);
    if (auto it = memo.find(key); it != memo.end())
        return it->second;
    ll lo = 0, hi = 1LL * k * (r + 1);
    while (lo < hi) {
        const ll mid = (lo + hi + 1) / 2;
        if (chain(k, mid) <= r)
            lo = mid;
        else
            hi = mid - 1;
    }
    const ll s = lo / k;
    const int i = static_cast<int>(lo % k);
    ll value = 0;
    if (i > 0)
        value += i * ipow(s + 1, i - 1) * ipow(s, k - i);
    value += (k - i) * ipow(s + 1, i) * ipow(s, k - i - 1);
    value += sigma(k - 1, r - static_cast<int>(chain(k, lo)));
    memo[key] = value;
    return value;
}
struct ProfileBest {
    double ratio = -1;
    int K = 0, R = 0, M = 0, b = 0;
    ll delta = 0, holes = 0;
    std::vector<int> parts;
};
static void consider(ProfileBest &best, int K, int R, int M,
                     const std::vector<int> &parts, ll sigmaChildren) {
    const int b = static_cast<int>(parts.size());
    const ll holes = 1LL * M * b - R;
    const ll delta = M + sigmaChildren - sigma(K, R);
    const double den =
        R * std::log2(2.0 * R) + static_cast<double>(delta) * delta;
    const double ratio = holes / den;
    if (ratio > best.ratio)
        best = {ratio, K, R, M, b, delta, holes, parts};
}
static void evalProfile(const std::vector<int> &parts, int R, int KMAX,
                        std::vector<ProfileBest> &bestByK,
                        std::vector<ll> &violByK) {
    const int maxPart = parts.front();
    for (int K = 2; K <= KMAX; ++K) {
        const ll sigmaChildren = std::accumulate(
            parts.begin(), parts.end(), 0LL,
            [K](ll acc, int a) { return acc + sigma(K - 1, a); });
        const ll b = static_cast<ll>(parts.size());
        const double c = R * std::log2(2.0 * R);
        const double d0 = static_cast<double>(sigmaChildren - sigma(K, R));

        // The ratio (bM-R)/(c+(M+d0)^2) has at most one interior maximum.
        // Its derivative vanishes at x=M+d0=(A+sqrt(A^2+b^2 c))/b.
        const double A = static_cast<double>(b) * d0 + R;
        const double rootX =
            (A + std::sqrt(A * A + static_cast<double>(b * b) * c)) /
            static_cast<double>(b);
        const double rootM = rootX - d0;
        std::vector<int> candidates{maxPart, R};
        for (int m : {static_cast<int>(std::floor(rootM)),
                      static_cast<int>(std::ceil(rootM))})
            if (maxPart <= m && m <= R)
                candidates.push_back(m);
        double local = -1;
        for (int M : candidates) {
            ProfileBest current;
            consider(current, K, R, M, parts, sigmaChildren);
            local = std::max(local, current.ratio);
            if (current.ratio > bestByK[K].ratio)
                bestByK[K] = current;
        }
        if (local > 1.0)
            ++violByK[K];
    }
}
static void partitions(int remaining, int cap, std::vector<int> &parts, int R,
                       int KMAX, std::vector<ProfileBest> &bestByK,
                       std::vector<ll> &violByK, ll &count) {
    if (remaining == 0) {
        ++count;
        evalProfile(parts, R, KMAX, bestByK, violByK);
        return;
    }
    for (int a = std::min(cap, remaining); a >= 1; --a) {
        parts.push_back(a);
        partitions(remaining - a, a, parts, R, KMAX, bestByK, violByK, count);
        parts.pop_back();
    }
}
static void printProfileBest(const ProfileBest &b) {
    std::printf("K=%d R=%d M=%d b=%d holes=%lld delta=%lld ratio=%.6f parts=",
                b.K, b.R, b.M, b.b, b.holes, b.delta, b.ratio);
    for (int a : b.parts)
        std::printf("%d,", a);
    std::puts("");
}
int main(int argc, char **argv) {
    const int RMAX = argc > 1 ? std::atoi(argv[1]) : 60;
    const int KMAX = argc > 2 ? std::atoi(argv[2]) : 24;
    for (int R = 2; R <= RMAX; ++R) {
        std::vector<ProfileBest> bestByK(KMAX + 1);
        std::vector<ll> violByK(KMAX + 1, 0);
        ll count = 0;
        std::vector<int> parts;
        partitions(R, R, parts, R, KMAX, bestByK, violByK, count);
        ProfileBest top;
        ll violations = 0;
        for (int K = 2; K <= KMAX; ++K) {
            violations += violByK[K];
            if (bestByK[K].ratio > top.ratio)
                top = bestByK[K];
        }
        std::printf("R=%d partitions=%lld profiles-with-ratio>1=%lld top ", R,
                    count, violations);
        printProfileBest(top);
    }
    return 0;
}

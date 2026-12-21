// Enumerates slice profiles (p; a_1 >= ... >= a_o), sum a_s = R, a_s <= p <= R,
// and tests the dense-regime target  holes := o p - R  <=  C (R log2(2R) +
// delta^2)  with
//   delta = p + sum_s sigma_{K-1}(a_s) - sigma_K(R)   (the slice gap; Delta >=
//   delta).
// Prints, per K, the worst ratio holes/(R log2(2R)+delta^2) and the violators'
// structure. Build: g++ -O2 -std=c++17 -o lq_profiles src/lq_profiles.cpp ;
// Usage: lq_profiles RMAX [K ...]
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using ll = long long;
static const ll CAP = 1LL << 40;
static ll mul(ll a, ll b) { return (a && b > CAP / a) ? CAP : a * b; }
static ll ipw(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r = mul(r, b);
    return r;
}
static ll chain(int n, ll t) {
    const int i = static_cast<int>(t % n);
    return mul(ipw(t / n + 1, i), ipw(t / n, n - i));
}
static ll sigma(int n, ll m) {
    if (m == 0)
        return 0;
    if (n == 1)
        return 1;
    ll lo = 0, hi = n * (m + 1);
    while (lo < hi) {
        ll mid = (lo + hi + 1) / 2;
        if (chain(n, mid) <= m)
            lo = mid;
        else
            hi = mid - 1;
    }
    ll s = lo / n, r = 0;
    int i = static_cast<int>(lo % n);
    if (i > 0)
        r += i * ipw(s + 1, i - 1) * ipw(s, n - i);
    r += (n - i) * ipw(s + 1, i) * ipw(s, n - i - 1);
    return r + sigma(n - 1, m - chain(n, lo));
}
struct Stat {
    long total = 0, viol = 0, violPoolZero = 0, violNegDelta = 0;
    double worst = 0;
    int wR = 0, wP = 0;
    std::vector<int> wParts;
    std::map<int, long>
        byOnes; // violators by number of singleton slices (bucketed)
};
// two-level profiles [A, b^N] with p = A + e: ratio holes / (R log2(2R) +
// delta^2) over a grid of (A, N)
static void twoLevel(int K) {
    std::printf("K=%d two-level [A, b^N], p=A:\n", K);
    for (int b : {1, 2, 4}) {
        std::printf("  b=%d\n", b);
        for (int j = 6; j <= 16; j += 2) {
            const ll A = 1LL << j;
            double best = 0;
            ll bestN = 0, lo = -1, hi = -1;
            for (ll N = 1; N <= 4 * A; N = N + std::max<ll>(1, N / 16)) {
                const ll R = A + b * N;
                const ll delta =
                    A + sigma(K - 1, A) + N * sigma(K - 1, b) - sigma(K, R);
                const double lg = std::log2(2.0 * static_cast<double>(R));
                const double den =
                    static_cast<double>(R) * lg +
                    static_cast<double>(delta) * static_cast<double>(delta);
                const double ratio = static_cast<double>((N + 1) * A - R) / den;
                if (ratio > best) {
                    best = ratio;
                    bestN = N;
                }
                if (ratio > 1.0) {
                    if (lo < 0)
                        lo = N;
                    hi = N;
                }
            }
            std::printf("    A=2^%-2d worst ratio %.2f at N=%lld;  ratio>1 for "
                        "N in [%lld, %lld]\n",
                        j, best, bestN, lo, hi);
        }
    }
}
int main(int argc, char **argv) {
    if (argc > 1 && std::string(argv[1]) == "two") {
        for (int i = 2; i < argc; ++i)
            twoLevel(std::atoi(argv[i]));
        return 0;
    }
    const int RMAX = argc > 1 ? std::atoi(argv[1]) : 40;
    std::vector<int> Ks;
    for (int i = 2; i < argc; ++i)
        Ks.push_back(std::atoi(argv[i]));
    if (Ks.empty())
        Ks = {2, 3, 4, 8, 32};
    for (int K : Ks) {
        std::vector<std::vector<ll>> sg(2, std::vector<ll>(RMAX + 1, 0));
        for (int m = 0; m <= RMAX; ++m) {
            sg[0][m] = sigma(K - 1, m);
            sg[1][m] = sigma(K, m);
        }
        Stat st;
        for (int R = 2; R <= RMAX; ++R) {
            const double lg = std::log2(2.0 * R);
            std::vector<int> parts;
            // partitions of R in non-increasing order
            auto rec = [&](auto &&self, int left, int maxPart) -> void {
                if (left == 0) {
                    const int o = static_cast<int>(parts.size());
                    const int a1 = parts[0];
                    const ll ssum = std::accumulate(
                        parts.begin(), parts.end(), 0LL,
                        [&sg](ll acc, int a) { return acc + sg[0][a]; });
                    for (int p = a1; p <= R; ++p) {
                        const ll delta = p + ssum - sg[1][R];
                        const ll holes = static_cast<ll>(o) * p - R;
                        ++st.total;
                        if (delta < 0) {
                            ++st.violNegDelta;
                            continue;
                        }
                        const double den =
                            R * lg + static_cast<double>(delta) *
                                         static_cast<double>(delta);
                        const double ratio = static_cast<double>(holes) / den;
                        if (ratio > st.worst) {
                            st.worst = ratio;
                            st.wR = R;
                            st.wP = p;
                            st.wParts = parts;
                        }
                        if (ratio > 1.0) {
                            ++st.viol;
                            if (p == a1)
                                ++st.violPoolZero;
                            const int ones = std::accumulate(
                                parts.begin(), parts.end(), 0,
                                [](int acc, int a) {
                                    return acc + (a == 1 ? 1 : 0);
                                });
                            ++st.byOnes[ones < 4 ? ones : (ones < 16 ? 4 : 16)];
                        }
                    }
                    return;
                }
                for (int a = std::min(left, maxPart); a >= 1; --a) {
                    parts.push_back(a);
                    self(self, left - a, a);
                    parts.pop_back();
                }
            };
            rec(rec, R, R);
        }
        std::printf("K=%2d R<=%d profiles=%ld  violators(ratio>1)=%ld (%.2f%%) "
                    " with p=a_1: %ld  negative delta: %ld\n",
                    K, RMAX, st.total, st.viol,
                    100.0 * static_cast<double>(st.viol) /
                        static_cast<double>(st.total),
                    st.violPoolZero, st.violNegDelta);
        std::printf("   worst ratio %.2f at R=%d p=%d parts=[", st.worst, st.wR,
                    st.wP);
        for (std::size_t i = 0; i < st.wParts.size() && i < 12; ++i)
            std::printf("%d%s", st.wParts[i],
                        i + 1 < st.wParts.size() ? "," : "");
        std::printf("%s] o=%zu\n", st.wParts.size() > 12 ? "..." : "",
                    st.wParts.size());
        std::printf("   violators by #singleton slices (0,1,2,3,4-15,16+):");
        for (int b : {0, 1, 2, 3, 4, 16})
            std::printf(" %ld", st.byOnes.count(b) ? st.byOnes[b] : 0L);
        std::printf("\n");
        std::fflush(stdout);
    }
    return 0;
}

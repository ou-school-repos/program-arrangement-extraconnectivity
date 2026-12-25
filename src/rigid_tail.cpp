// Rigid-set tail of route 8 (docs/k3-case-a-lemma.md). For a rigid case-A
// coordinate
//   L <= H_a + H_b <= 2R/3 + X,  X = E^2/2 + 4 sqrt(M) E + 3E/2,
// with E <= g3(R) (Theorem H) and M + 2R/sqrt(M) <= sigma3(R) (delta^(c)=0, P_c
// >= M, and sum_s sigma2(a_s) >= 2R/sqrt(M)). Need X <= R/3, then L <= R <=
// drop (case A). Blocks [R0, R1], R1 = R0 (1+eps): E = floor(max g3 on block),
// M from sigma3(R1) (sigma3 is nondecreasing), compared with R0/3. Usage:
// rigid_tail Rlo Rhi eps
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
typedef long long ll;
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
static double g3(ll R) {
    return 2.0 * (static_cast<double>(sigma(3, R)) -
                  3.0 * std::pow(static_cast<double>(R), 2.0 / 3.0));
}
static double mcap(double R, double s3) { // largest M with M + 2R/sqrt(M) <= s3
    double lo = std::pow(R, 2.0 / 3.0), hi = R;
    for (int it = 0; it < 60; ++it) {
        double mid = 0.5 * (lo + hi);
        if (mid + 2.0 * R / std::sqrt(mid) <= s3)
            lo = mid;
        else
            hi = mid;
    }
    return lo;
}
int main(int argc, char **argv) {
    const ll Rlo = argc > 1 ? atoll(argv[1]) : 922,
             Rhi = argc > 2 ? atoll(argv[2]) : 200000000;
    const double eps = argc > 3 ? atof(argv[3]) : 0.001;
    ll R0 = Rlo, blocks = 0, fails = 0, lastFail = 0, tight = 0;
    double minslack = 1e300;
    while (R0 <= Rhi) {
        ll R1 = std::max<ll>(
            R0, static_cast<ll>(static_cast<double>(R0) * (1.0 + eps)));
        double gm = 0;
        const ll step = std::max<ll>(1, (R1 - R0) / 4000);
        for (ll R = R0; R <= R1; R += step)
            gm = std::max(gm, g3(R));
        gm = std::max(gm, g3(R1));
        const double E = std::floor(gm + 1e-9) +
                         (step > 1 ? 2.0 : 0.0); // slack when sub-sampling
        const double M =
            mcap(static_cast<double>(R1), static_cast<double>(sigma(3, R1)));
        const double X = E * E / 2 + 4 * std::sqrt(M) * E + 1.5 * E;
        ++blocks;
        const double cap = static_cast<double>(R0) / 3.0;
        if (X > cap) {
            ++fails;
            lastFail = R1;
        } else if ((cap - X) / cap < minslack) {
            minslack = (cap - X) / cap;
            tight = R0;
        }
        R0 = R1 + 1;
    }
    std::printf("R in [%lld,%lld], eps=%g: %lld blocks, %lld not closed, "
                "largest failing block ends at %lld; min relative slack %.3g at R0=%lld\n",
                Rlo, Rhi, eps, blocks, fails, lastFail, minslack, tight);
    return 0;
}

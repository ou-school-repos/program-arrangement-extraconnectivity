// Pool dichotomy for the K=3 regime E < 2 g_3, sum delta >= 1
// (docs/k3-case-a-lemma.md, Route 15). With mu = 3u^2 + 2u^3/(u+1)^2 -
// sigma3(R) (u = R^(1/3)), Theorem PB's proof gives L_q <= R <= drop_q at any
// case-A q with delta^(q) <= mu. Otherwise every delta^(c) >= mu' = floor(mu) +
// 1, so Delta_c = E - delta^(c) <= E - mu', E >= mu', and sum B >= E max(3 mu',
// E - g_3). The averaged inequality then needs, for every integer E in [mu',
// 2 g_3):
//   3 (sigma2(sigma3 + E) + 1/2) D + 1.5 D^2 <= R + c E max(3 mu', E - g_3),
//   D = E - mu'.
// Prints per-R failures and the minimum relative slack. Usage:
// k3_pool_dichotomy Rlo Rhi c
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
int main(int argc, char **argv) {
    const ll Rlo = argc > 1 ? atoll(argv[1]) : 3,
             Rhi = argc > 2 ? atoll(argv[2]) : 200;
    const double c = argc > 3 ? atof(argv[3]) : 42.0;
    ll fails = 0, last = 0, worstR = 0;
    double minslack = 1e300;
    for (ll R = Rlo; R <= Rhi; ++R) {
        const ll s3 = sigma(3, R);
        const double u = std::cbrt(static_cast<double>(R));
        const double mu =
            3 * u * u + 2 * u * u * u / ((u + 1) * (u + 1)) - static_cast<double>(s3);
        const ll mup = static_cast<ll>(std::floor(mu)) + 1;
        const double g3 = 2.0 * (static_cast<double>(s3) - 3 * u * u);
        bool bad = false;
        for (ll E = mup; static_cast<double>(E) < 2 * g3; ++E) {
            const double D = static_cast<double>(E - mup);
            const double lhs =
                3.0 * (static_cast<double>(sigma(2, s3 + E)) + 0.5) * D + 1.5 * D * D;
            const double sb = static_cast<double>(E) *
                              std::max(3.0 * static_cast<double>(mup),
                                       static_cast<double>(E) - g3);
            const double rhs = static_cast<double>(R) + c * sb;
            const double slack = (rhs - lhs) / rhs;
            if (lhs > rhs) {
                bad = true;
                if (Rhi - Rlo < 2000)
                    std::printf("FAIL R=%lld E=%lld mu'=%lld lhs=%.2f rhs=%.2f\n",
                                R, E, mup, lhs, rhs);
            } else if (slack < minslack) {
                minslack = slack;
                worstR = R;
            }
        }
        if (bad) {
            ++fails;
            last = R;
        }
    }
    std::printf("c=%.1f R in [%lld,%lld]: failing R=%lld last=%lld; min relative "
                "slack %.3g at R=%lld\n",
                c, Rlo, Rhi, fails, last, minslack, worstR);
    return 0;
}

// Tail regime of the K=3 averaged inequality (docs/k3-case-a-lemma.md, route
// 12). For E < 2 g_3(R) (any Sigma delta), sum_q L_q <= sum_q drop_q holds when
// 6 sqrt(M) E + 4.5 E + 1.5 E^2 <= R at E = 2 g_3(R), M = sigma_3(R) + E (slice
// cap: delta^(c) >= M_c + 2R/sqrt(M_c) - sigma_3 and delta^(c) <= E give M_c <=
// sigma_3 + E), g_3 = 2(sigma_3(R) - 3 R^(2/3)). With sum delta >= 1 one has
// sum B >= E, so a constant c may be added: ... <= R + c E. Checks every R in
// [Rlo, Rhi]; prints the failures. Usage: k3_tail_regime Rlo Rhi [c]
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <map>
#include <numeric>
#include <vector>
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
    const ll lo = argc > 1 ? atoll(argv[1]) : 3,
             hi = argc > 2 ? atoll(argv[2]) : 100000;
    const double c = argc > 3 ? atof(argv[3]) : 0.0;
    ll fails = 0, last = 0, tight = 0;
    double minslack = 1e300;
    for (ll R = lo; R <= hi; ++R) {
        const double r = static_cast<double>(R);
        const double E = 4.0 * (static_cast<double>(sigma(3, R)) -
                                3.0 * std::pow(r, 2.0 / 3.0));
        const double lhs =
            6.0 * std::sqrt(static_cast<double>(sigma(3, R)) + E) * E +
            4.5 * E + 1.5 * E * E;
        const double rhs = r + c * E;
        if (lhs > rhs * (1.0 - 1e-9)) {
            ++fails;
            last = R;
        } else if ((rhs - lhs) / rhs < minslack) {
            minslack = (rhs - lhs) / rhs;
            tight = R;
        }
    }
    std::printf("R in [%lld,%lld]: %lld failures, last failing R = %lld; min "
                "relative slack over passing R = %.3g at R = %lld\n",
                lo, hi, fails, last, minslack, tight);
    return 0;
}

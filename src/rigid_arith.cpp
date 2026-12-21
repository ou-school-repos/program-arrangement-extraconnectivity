// Arithmetic closure of "L <= drop for rigid case-A coordinates" (route 8,
// docs/k3-case-a-lemma.md). Rigid: delta^(c)=0 all c. Then E = Delta(S) <=
// g3(R) (Theorem H), the largest slice M satisfies M + 2R/sqrt(M) <=
// sigma3(R)+E, L <= H_a+H_b with H = sum over plane sections of h(m,d) =
// floor((sigma2(m)+d)^2/4) - m, sum m = R, sum d <= E, m <= M (Facts 1-4). Case
// A gives drop >= R. Reports each R <= N where 2 maxH(R) > R. Usage:
// rigid_arith N
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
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
static double g3(ll R) {
    return 2.0 * (static_cast<double>(sigma(3, R)) -
                  3.0 * std::pow(static_cast<double>(R), 2.0 / 3.0));
}
static double mstar(ll R, ll E) {
    const double target = static_cast<double>(sigma(3, R) + E);
    double lo = std::pow(static_cast<double>(R), 2.0 / 3.0),
           hi = static_cast<double>(R);
    for (int it = 0; it < 60; ++it) {
        double mid = 0.5 * (lo + hi);
        if (mid + 2.0 * R / std::sqrt(mid) <= target)
            lo = mid;
        else
            hi = mid;
    }
    return lo;
}
int main(int argc, char **argv) {
    const ll N = argc > 1 ? atoll(argv[1]) : 1300;
    ll Eg = 0;
    for (ll R = 3; R <= N; ++R)
        Eg = std::max<ll>(Eg, static_cast<ll>(std::floor(g3(R) + 1e-9)));
    const ll Mc = static_cast<ll>(std::floor(mstar(N, Eg))) +
                  1; // valid cap for all R <= N (M* grows with R)
    std::printf("N=%lld  max E=%lld  slice cap M=%lld\n", N, Eg, Mc);
    const ll NEG = -(1LL << 40);
    std::vector<std::vector<ll>> f(
        N + 1, std::vector<ll>(Eg + 1, NEG)); // f[r][e]: sum m = r, sum d = e
    f[0][0] = 0;
    for (ll r = 1; r <= N; ++r)
        for (ll e = 0; e <= Eg; ++e) {
            ll best = NEG;
            for (ll m = 1; m <= std::min(r, Mc); ++m) {
                const ll s2 = sigma(2, m);
                for (ll d = 0; d <= e; ++d) {
                    if (f[r - m][e - d] == NEG)
                        continue;
                    const ll h = (s2 + d) * (s2 + d) / 4 - m;
                    best = std::max(best, f[r - m][e - d] + h);
                }
            }
            f[r][e] = best;
        }
    ll fails = 0, last = 0;
    for (ll R = 3; R <= N; ++R) {
        const ll E = static_cast<ll>(std::floor(g3(R) + 1e-9));
        ll mx = 0;
        for (ll e = 0; e <= std::min(E, Eg); ++e)
            mx = std::max(mx, f[R][e]);
        if (2 * mx > R) {
            ++fails;
            last = R;
            if (fails <= 40)
                std::printf("fail R=%lld E<=%lld  2H=%lld\n", R, E, 2 * mx);
        }
    }
    std::printf("R in [3,%lld]: %lld fail 2H<=R; largest failing R=%lld\n", N,
                fails, last);
    return 0;
}

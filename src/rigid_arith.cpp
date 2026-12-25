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
// Exact integer versions (no floating point):
// floor(g3(R)) = max k with (2 sigma3 - k)^3 >= 216 R^2  [g3 >= k/2 ... i.e.
// sigma3-3R^(2/3) >= k/2 gives g3 >= k] slice cap: largest M <= R with M <=
// sigma3 and 4 R^2 <= (sigma3 - M)^2 M  [M + 2R/sqrt(M) <= sigma3].
static ll egcap(ll R) {
    const __int128 s3 = sigma(3, R), t = static_cast<__int128>(216) * R * R;
    ll k = 0;
    while ((2 * s3 - (k + 1)) > 0 &&
           (2 * s3 - (k + 1)) * (2 * s3 - (k + 1)) * (2 * s3 - (k + 1)) >= t)
        ++k;
    return k;
}
static ll mcap(ll R) {
    const ll s3 = sigma(3, R);
    ll best = 1;
    for (ll M = 1; M <= std::min(R, s3); ++M)
        if (4 * static_cast<__int128>(R) * R <=
            static_cast<__int128>(s3 - M) * (s3 - M) * M)
            best = M;
    return best;
}
static std::vector<ll> g_emax; // optional per-R cap from rigid_profile (arg 3)
int main(int argc, char **argv) {
    if (argc > 3) {
        g_emax.assign(100000, 1LL << 40);
        FILE *f = std::fopen(argv[3], "r");
        long R0, E0;
        while (f && std::fscanf(f, "%ld %ld", &R0, &E0) == 2)
            g_emax[static_cast<std::size_t>(R0)] = E0;
        if (f)
            std::fclose(f);
    }
    // Usage: rigid_arith N [blk]. Blocks of width blk: per-block slice cap from
    // the rigid inequality M + 2R/sqrt(M) <= sigma_3(R) (no E term; delta^(c)=0
    // exactly), E <= floor(g3(R)). Case A drop lower bound R*(ceil log2 R -
    // ceil log2 M) (at least R).
    const ll N = argc > 1 ? atoll(argv[1]) : 1000;
    const ll blk = argc > 2 ? atoll(argv[2]) : 100;
    ll fails = 0, last = 0;
    for (ll hi = blk; hi < N + blk; hi += blk) {
        const ll top = std::min(hi, N), lo = hi - blk + 1;
        ll Eg = 0;
        for (ll R = 3; R <= top; ++R)
            Eg = std::max<ll>(Eg, egcap(R));
        ll Mc = 1;
        for (ll R = std::max<ll>(3, lo); R <= top; ++R)
            Mc = std::max(Mc, mcap(R));
        const ll NEG = -(1LL << 40);
        std::vector<std::vector<ll>> f(top + 1, std::vector<ll>(Eg + 1, NEG));
        f[0][0] = 0;
        for (ll r = 1; r <= top; ++r)
            for (ll e = 0; e <= Eg; ++e) {
                ll best = NEG;
                for (ll m = 1; m <= std::min(r, Mc); ++m) {
                    const ll s2 = sigma(2, m);
                    for (ll d = 0; d <= e; ++d) {
                        if (f[r - m][e - d] == NEG)
                            continue;
                        best = std::max(best, f[r - m][e - d] +
                                                  (s2 + d) * (s2 + d) / 4 - m);
                    }
                }
                f[r][e] = best;
            }
        for (ll R = std::max<ll>(3, lo); R <= top; ++R) {
            ll E = egcap(R);
            if (!g_emax.empty())
                E = std::min(E, g_emax[static_cast<std::size_t>(R)]);
            ll mx = 0;
            for (ll e = 0; e <= std::min(E, Eg); ++e)
                mx = std::max(mx, f[R][e]);
            // drop >= R (ceil log2 R - ceil log2 M): sum_s CL(a_s) <= R
            // ceil(log2 M) since a_s <= M
            const ll Mr = mcap(R);
            ll lr = 0, lm = 0;
            while ((1LL << lr) < R)
                ++lr;
            while ((1LL << lm) < Mr)
                ++lm;
            const ll dropLB = R * std::max<ll>(lr - lm, 1);
            if (2 * mx > dropLB) {
                ++fails;
                last = R;
                if (R > 3)
                    std::printf("fail R=%lld E<=%lld 2H=%lld\n", R, E, 2 * mx);
            }
        }
    }
    std::printf("R in [3,%lld]: %lld fail 2H<=R; largest failing R=%lld\n", N,
                fails, last);
    return 0;
}

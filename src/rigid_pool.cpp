// Pool bound for rigid directions (docs/k3-case-a-lemma.md, Route 14).
// L_q <= b_q P_q - R always (each slice boundary lies in P \ Q_s). If the
// direction q is rigid (delta^(q) = 0): P + sum_s sigma2(a_s) = sigma3(R),
// P >= max a_s. Claim: b P <= 2R, so L_q <= R <= drop_q in case A.
// Mode "F": for each R, min over integers P in [1, R] of
//   F(P) = P + 2R(y+2)/(y(y+1)),  y = sqrt(P)
// minus sigma3(R); F >= sigma3 for all P proves b P <= 2R by the chord bound.
// Mode "dp": exact max b for each (R, P) over partitions of R into parts <= P
// with sum sigma2 <= sigma3 - P; reports max (b P - R)/R.
// Mode "h": the closed form sigma3(R) <= 3u^2 + 2u^3/(u+1)^2 (u = R^(1/3)),
// a lower bound for min F proved by hand; prints the margin per R.
// Mode "g": max of sigma3 - 3u^2 - u/2 (Lemma G' says <= 5/3 for R >= 27).
// Usage: rigid_pool Rlo Rhi F|dp|h|g
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string>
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
    const ll Rlo = argc > 1 ? atoll(argv[1]) : 3,
             Rhi = argc > 2 ? atoll(argv[2]) : 128;
    const std::string mode = argc > 3 ? argv[3] : "F";
    double worst = 1e18, worstRatio = 0;
    ll worstR = 0, worstRR = 0, fails = 0, lastFail = 0;
    for (ll R = Rlo; R <= Rhi; ++R) {
        const ll s3 = sigma(3, R);
        if (mode == "g") {
            // Lemma G': sigma3 - 3u^2 - u/2 <= 5/3 for R >= 27 (by hand)
            const double u = std::cbrt(static_cast<double>(R));
            const double v = static_cast<double>(s3) - 3 * u * u - u / 2;
            if (v > worstRatio) {
                worstRatio = v;
                worstRR = R;
            }
            continue;
        }
        if (mode == "h") {
            const double u = std::cbrt(static_cast<double>(R));
            const double m =
                3 * u * u + 2 * u * u * u / ((u + 1) * (u + 1)) -
                static_cast<double>(s3);
            std::printf("R=%lld sigma3=%lld bound=%.4f margin=%.4f%s\n", R, s3,
                        m + static_cast<double>(s3), m, m < 0 ? " FAIL" : "");
            if (m < 0) {
                ++fails;
                lastFail = R;
            } else if (m < worst) {
                worst = m;
                worstR = R;
            }
            continue;
        }
        if (mode == "F") {
            double mn = 1e18;
            ll arg = 0;
            for (ll P = 1; P <= R; ++P) {
                const double y = std::sqrt(static_cast<double>(P));
                const double F = static_cast<double>(P) +
                                 2.0 * static_cast<double>(R) * (y + 2) /
                                     (y * (y + 1));
                if (F - static_cast<double>(s3) < mn) {
                    mn = F - static_cast<double>(s3);
                    arg = P;
                }
            }
            if (mn < 0) {
                ++fails;
                lastFail = R;
                if (Rhi - Rlo < 400)
                    std::printf("R=%lld sigma3=%lld min(F-sigma3)=%.4f at P=%lld\n",
                                R, s3, mn, arg);
            }
            if (mn >= 0 && mn < worst) {
                worst = mn;
                worstR = R;
            }
        } else {
            // best[c] = max number of parts summing to r with cost c: do a
            // 2D DP over (sum, cost) -> max parts, parts <= P.
            ll worstHere = -1;
            for (ll P = 1; P <= R; ++P) {
                const ll budget = s3 - P;
                if (budget < 0)
                    break;
                // f[r][c]: max parts, -1 = impossible
                std::vector<std::vector<int>> f(
                    R + 1, std::vector<int>(budget + 1, -1));
                f[0][0] = 0;
                for (ll a = 1; a <= P; ++a) {
                    const ll c2 = sigma(2, a);
                    for (ll r = a; r <= R; ++r)
                        for (ll c = c2; c <= budget; ++c)
                            if (f[r - a][c - c2] >= 0)
                                f[r][c] = std::max(f[r][c], f[r - a][c - c2] + 1);
                }
                int b = -1;
                for (ll c = 0; c <= budget; ++c)
                    b = std::max(b, f[R][c]);
                if (b < 0)
                    continue;
                // need a part equal to... P >= max part holds by a <= P
                const ll pool = b * P - R;
                worstHere = std::max(worstHere, pool);
            }
            const double ratio =
                static_cast<double>(worstHere) / static_cast<double>(R);
            if (ratio > 1.0) {
                ++fails;
                lastFail = R;
                std::printf("R=%lld max bP-R=%lld ratio %.3f\n", R, worstHere,
                            ratio);
            }
            if (ratio > worstRatio) {
                worstRatio = ratio;
                worstRR = R;
            }
        }
    }
    if (mode == "g")
        std::printf("g mode: max sigma3 - 3u^2 - u/2 = %.4f at R=%lld\n",
                    worstRatio, worstRR);
    else if (mode == "h")
        std::printf("h mode: fails=%lld last=%lld; min margin %.4f at R=%lld\n",
                    fails, lastFail, worst, worstR);
    else if (mode == "F")
        std::printf("F mode: fails=%lld last=%lld; min margin over passing R "
                    "%.4f at R=%lld\n",
                    fails, lastFail, worst, worstR);
    else
        std::printf("dp mode: fails(bP-R > R)=%lld last=%lld; max (bP-R)/R "
                    "%.3f at R=%lld\n",
                    fails, lastFail, worstRatio, worstRR);
    return 0;
}

// Scale of the K = 4 defect budget (docs/k3-case-a-lemma.md, "Part 2: K = 4").
// g_4(R) = 3 (sigma_4(R) - 4 R^(3/4)) bounds E for sets with sum delta = 0
// (Theorem H(K)). Prints max g_4 / sqrt(R) and max g_4 / R^(1/4) over a range,
// and (third argument "pool") the K = 4 pool margin mu_4 = min over integers
// P of F_4(P) - sigma_4(R), where z = P^(1/3) and the chord of 3 a^(2/3) on
// [1, P] gives, if b P > 2R, sigma_4 + delta > F_4 := P + (6R/z + 3R(z+1)) /
// (z^2+z+1). Mode "pooldp": exact max of b P - R over partitions of R into
// parts <= P <= 2^(d-1) with P + sum sigma_3(a_s) <= sigma_4(R), compared with
// the case-A drop lower bound R max(1, d - ceil(log2 P)).
// Mode "avg": the K = 4 averaged inequality for rigid sets with only E <= g_4:
//   Z + 6 (sigma_2(M) + 1/2) E + 3 E^2 <= 4 R max(1, d - ceil(log2 M)),
// Z = min(4R, 3.75 (sigma_4 + E)), E = floor(g_4), M = rigid slice cap (largest
// M with M + 3R/M^(1/3) <= sigma_4); evaluated on R = 2^k (1 + j/8).
// Mode "g4": checks Lemma G_4, sigma_4(R) - 4R^(3/4) <= (4/9)k^2 + 7k + 39
// (k = floor(R^(1/4))), and reports the largest value of the left side minus
// (4/9)k^2 (the size of the O(k) term actually used).
// Mode "poolL": as "pool" but the target is bP - R <= drop LB = R max(1, d -
// ceil log2 P) instead of bP <= 2R.
// Usage: k4_scale Rlo Rhi [pool|poolL|pooldp|avg|g4]
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
typedef long long ll;
static const ll CAP = 1LL << 60;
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
    const ll Rlo = argc > 1 ? atoll(argv[1]) : 16,
             Rhi = argc > 2 ? atoll(argv[2]) : 1000000;
    if (argc > 3 && std::string(argv[3]) == "g4") {
        ll viol = 0, worstR = 0;
        double worst = -1e300, maxLin = -1e300;
        ll linR = 0;
        for (ll R = Rlo; R <= Rhi; ++R) {
            ll k = static_cast<ll>(std::floor(std::pow(static_cast<double>(R), 0.25)));
            while ((k + 1) * (k + 1) * (k + 1) * (k + 1) <= R)
                ++k;
            while (k * k * k * k > R)
                --k;
            const double kk = static_cast<double>(k);
            const double lhs = static_cast<double>(sigma(4, R)) -
                               4.0 * std::pow(static_cast<double>(R), 0.75);
            const double rhs = 4.0 / 9.0 * kk * kk + 7 * kk + 39;
            if (lhs > rhs)
                ++viol;
            if (lhs - rhs > worst) {
                worst = lhs - rhs;
                worstR = R;
            }
            if ((lhs - 4.0 / 9.0 * kk * kk) / kk > maxLin && k >= 5) {
                maxLin = (lhs - 4.0 / 9.0 * kk * kk) / kk;
                linR = R;
            }
        }
        std::printf("g4: violations %lld; max lhs - rhs = %.3f at R=%lld; max "
                    "(lhs - 4k^2/9)/k for k >= 5 = %.4f at R=%lld\n",
                    viol, worst, worstR, maxLin, linR);
        return 0;
    }
    if (argc > 3 && std::string(argv[3]) == "avg") {
        ll lastFail = 0, n = 0, nf = 0;
        for (int k = 4; k <= 40; ++k)
            for (int j = 0; j < 8; ++j) {
                const ll R = (1LL << k) + j * (1LL << k) / 8;
                if (R < Rlo || R > Rhi)
                    continue;
                const double r = static_cast<double>(R);
                const ll s4 = sigma(4, R);
                const double E = std::floor(
                    3.0 * (static_cast<double>(s4) - 4.0 * std::pow(r, 0.75)));
                double M = 1;
                for (double lo = 1, hi = static_cast<double>(s4), it = 0; it < 200; ++it) {
                    const double mid = (lo + hi) / 2;
                    if (mid + 3 * r / std::cbrt(mid) <= static_cast<double>(s4)) {
                        M = mid;
                        lo = mid;
                    } else {
                        hi = mid;
                    }
                }
                ll d = 0, lm = 0;
                while ((1LL << d) < R)
                    ++d;
                while (static_cast<double>(1LL << lm) < M)
                    ++lm;
                const double Z =
                    std::min(4 * r, 3.75 * (static_cast<double>(s4) + E));
                const double s2 = std::ceil(2 * std::sqrt(M));
                const double lhs = Z + 6 * (s2 + 0.5) * E + 3 * E * E;
                const double rhs =
                    4 * r * static_cast<double>(std::max(1LL, d - lm));
                ++n;
                if (lhs > rhs) {
                    ++nf;
                    lastFail = R;
                }
                if (j == 0)
                    std::printf("R=2^%d E=%.0f lhs/R=%.2f rhs/R=%.2f\n", k, E,
                                lhs / r, rhs / r);
            }
        std::printf("avg: %lld grid points, %lld fail, last failing R=%lld\n", n,
                    nf, lastFail);
        return 0;
    }
    if (argc > 3 && std::string(argv[3]) == "pooldp") {
        ll bad = 0;
        double worst = 0;
        ll worstR = 0;
        for (ll R = Rlo; R <= Rhi; ++R) {
            const ll s4 = sigma(4, R);
            ll d = 0;
            while ((1LL << d) < R)
                ++d;
            const ll lim = std::min(s4, 1LL << (d - 1));
            // f[r][c] = max parts with sum r and cost c (items <= P), -1 none
            std::vector<std::vector<int>> f(R + 1, std::vector<int>(s4 + 1, -1));
            f[0][0] = 0;
            double worstHere = 0;
            for (ll P = 1; P <= lim; ++P) {
                const ll c3 = sigma(3, P);
                for (ll r = P; r <= R; ++r)
                    for (ll c = c3; c <= s4; ++c)
                        if (f[r - P][c - c3] >= 0)
                            f[r][c] = std::max(f[r][c], f[r - P][c - c3] + 1);
                int b = -1;
                for (ll c = 0; c + P <= s4; ++c)
                    b = std::max(b, f[R][c]);
                if (b < 0)
                    continue;
                ll lp = 0;
                while ((1LL << lp) < P)
                    ++lp;
                const double dropLB =
                    static_cast<double>(R) * static_cast<double>(std::max(1LL, d - lp));
                const double ratio =
                    static_cast<double>(b * P - R) / dropLB;
                worstHere = std::max(worstHere, ratio);
            }
            if (worstHere > 1) {
                ++bad;
                if (Rhi - Rlo < 500)
                    std::printf("R=%lld max (bP-R)/dropLB = %.3f\n", R, worstHere);
            }
            if (worstHere > worst) {
                worst = worstHere;
                worstR = R;
            }
        }
        std::printf("pooldp: R in [%lld,%lld]: sizes with bP-R > drop LB: %lld; "
                    "max ratio %.3f at R=%lld\n",
                    Rlo, Rhi, bad, worst, worstR);
        return 0;
    }
    if (argc > 3 && (std::string(argv[3]) == "pool" || std::string(argv[3]) == "poolL")) {
        const bool useL = std::string(argv[3]) == "poolL";
        ll neg = 0, firstNeg = 0;
        double worst = 1e300;
        ll worstR = 0;
        for (ll R = Rlo; R <= Rhi; ++R) {
            const ll s4 = sigma(4, R);
            const double r = static_cast<double>(R);
            double mn = 1e300;
            ll d = 0;
            while ((1LL << d) < R)
                ++d;
            for (ll P = 1; P <= s4; ++P) {
                const double z = std::cbrt(static_cast<double>(P));
                // with the drop factor: need bP <= (1 + Lf) R, Lf = max(1, d -
                // ceil log2 P); mode "pool" alone uses Lf = 1
                ll lp = 0;
                while ((1LL << lp) < P)
                    ++lp;
                const double Lf = useL ? static_cast<double>(std::max(1LL, d - lp)) : 1.0;
                const double F = static_cast<double>(P) +
                                 (3 * (1 + Lf) * r / z + 3 * r * (z + 1)) /
                                     (z * z + z + 1);
                mn = std::min(mn, F - static_cast<double>(s4));
            }
            if (mn < 0) {
                ++neg;
                if (!firstNeg)
                    firstNeg = R;
            }
            if (mn < worst) {
                worst = mn;
                worstR = R;
            }
        }
        std::printf("pool: R in [%lld,%lld]: mu_4 < 0 at %lld sizes (first "
                    "R=%lld); min mu_4 = %.3f at R=%lld\n",
                    Rlo, Rhi, neg, firstNeg, worst, worstR);
        return 0;
    }
    double mh = 0, mq = 0;
    ll ah = 0, aq = 0;
    for (ll R = Rlo; R <= Rhi; ++R) {
        const double r = static_cast<double>(R);
        const double g4 =
            3.0 * (static_cast<double>(sigma(4, R)) - 4.0 * std::pow(r, 0.75));
        if (g4 / std::sqrt(r) > mh) {
            mh = g4 / std::sqrt(r);
            ah = R;
        }
        if (g4 / std::pow(r, 0.25) > mq) {
            mq = g4 / std::pow(r, 0.25);
            aq = R;
        }
    }
    std::printf("R in [%lld,%lld]: max g4/sqrt(R) = %.4f at R=%lld; max "
                "g4/R^(1/4) = %.4f at R=%lld\n",
                Rlo, Rhi, mh, ah, mq, aq);
    // the advisor's family: R = m^4 + 8 m^3 / 27 (m divisible by 3)
    for (ll m = 3; m <= 60; m += 3) {
        const ll R = ipw(m, 4) + 8 * ipw(m, 3) / 27;
        const double r = static_cast<double>(R);
        const double g4 =
            3.0 * (static_cast<double>(sigma(4, R)) - 4.0 * std::pow(r, 0.75));
        std::printf("m=%lld R=%lld g4=%.2f g4/sqrt(R)=%.4f\n", m, R, g4,
                    g4 / std::sqrt(r));
    }
    return 0;
}

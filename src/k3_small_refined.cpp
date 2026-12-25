// K=3 case B, small heavy slice a0 <= 67: per-row refinement of the light-slice
// bound (all p1 in 0..64). Heavy slice Q0 has pia rows-values and pib
// column-values (pia*pib >= a0). A light slice of size a hits at most min(a,
// pia) occupied rows (each <= pib points, total <= a0) and at most min(a, pib)
// occupied columns, so its Q0-neighbors number
//   h(a) = min(min(a,pia)*pib, a0) + min(min(a,pib)*pia, a0),
// plus <= p1 outside Q0 per light point. For light slices with sizes (a_s), sum
// a_s = t:
//   L <= p1 + sum h(a_s) + t p1,  drop >= t,
//   delta >= max(p1, a0 + p1 + sigma2(a0) + sum sigma2(a_s) - sigma3(a0+t)),
//   Delta0 = pia + pib - sigma2(a0).
// A DP over partitions gives, for each (t, S = sum sigma2(a_s)), the max sum h.
// Reports the max over everything of c = (L-drop)^+/(delta^2 + 2 delta Delta0),
// and rows with delta<=0 and positive numerator. Usage: k3_small_refined loA
// hiA
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using ll = long long;
using W = std::vector<int>;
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
[[maybe_unused]] static ll CL(ll a) {
    ll l = 0;
    while ((1LL << l) < a)
        ++l;
    return a * l;
}
int main(int argc, char **argv) {
    const int lo = argc > 1 ? atoi(argv[1]) : 2,
              hi = argc > 2 ? atoi(argv[2]) : 67;
    const int TM = 70, SM = 2 * TM + 2;
    std::vector<ll> s2(200), s3(200);
    for (int m = 0; m < 200; ++m) {
        s2[static_cast<std::size_t>(m)] = sigma(2, m);
        s3[static_cast<std::size_t>(m)] = sigma(3, m);
    }
    double worst = 0;
    ll zero = 0;
    int wa = 0, wt = 0, wpa = 0, wpb = 0;
    for (int a0 = lo; a0 <= hi; ++a0)
        for (int pa = 1; pa <= a0; ++pa)
            for (int pb = pa; pb <= a0; ++pb) {
                if (pa * pb < a0)
                    continue;
                const ll D0 = pa + pb - s2[static_cast<std::size_t>(a0)];
                if (D0 < 0)
                    continue;
                int dd = 0;
                while ((1 << dd) < a0)
                    ++dd;
                for (int p1 = 0; p1 <= 64; ++p1) {
                    // per-slice value: min(h(a) + a*p1, |P| - a), |P| = a0 + p1
                    auto h = [&](int a) {
                        const int hh = std::min(std::min(a, pa) * pb, a0) +
                                       std::min(std::min(a, pb) * pa, a0) +
                                       a * p1;
                        int cl = 0;
                        while ((1 << cl) < a)
                            ++cl;
                        // value = boundary cap minus this slice's CL-drop a (d
                        // - ceil log2 a)
                        return std::max(0, std::min(hh, a0 + p1 - a)) -
                               a * (dd - cl);
                    };
                    std::vector<std::vector<int>> best(
                        TM + 1, std::vector<int>(SM + 1, -1000000));
                    best[0][0] = 0;
                    for (int t = 1; t <= TM; ++t)
                        for (int a = 1; a <= t; ++a) {
                            const int sa = static_cast<int>(
                                s2[static_cast<std::size_t>(a)]);
                            for (int S = sa; S <= SM; ++S) {
                                const int prev =
                                    best[static_cast<std::size_t>(t - a)]
                                        [static_cast<std::size_t>(S - sa)];
                                if (prev > -1000000) {
                                    int &cur =
                                        best[static_cast<std::size_t>(t)]
                                            [static_cast<std::size_t>(S)];
                                    cur = std::max(cur, prev + h(a));
                                }
                            }
                        }
                    for (int t = std::max(1, p1); t <= TM; ++t) {
                        if (a0 + t > (1 << dd))
                            continue;
                        for (int S = 0; S <= SM; ++S) {
                            const int N = best[static_cast<std::size_t>(t)]
                                              [static_cast<std::size_t>(S)];
                            if (N <= -1000000)
                                continue;
                            const ll L = p1 + N;
                            const ll dl = std::max<ll>(
                                p1, a0 + p1 + s2[static_cast<std::size_t>(a0)] +
                                        S -
                                        s3[static_cast<std::size_t>(a0 + t)]);
                            const ll num = L;
                            if (num <= 0)
                                continue;
                            if (dl <= 0) {
                                ++zero;
                                continue;
                            }
                            const double c =
                                static_cast<double>(num) /
                                static_cast<double>(dl * dl + 2 * dl * D0);
                            if (c > worst) {
                                worst = c;
                                wa = a0;
                                wt = t;
                                wpa = pa;
                                wpb = pb;
                            }
                        }
                    }
                }
            }
    std::printf("a0 in [%d,%d]: max c %.3f at a0=%d t=%d pia=%d pib=%d; rows "
                "delta<=0 & num>0: %lld\n",
                lo, hi, worst, wa, wt, wpa, wpb, zero);
    return 0;
}

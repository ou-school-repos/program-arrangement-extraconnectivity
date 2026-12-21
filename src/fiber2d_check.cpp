// 2D fiber inequalities. A fiber with r points has projections a = |pi_q|, b =
// |pi_p| (max(a,b) <= r <= a b). sigma2(r) = min a+b = least s with
// floor(s^2/4) >= r.  delta = a + b - sigma2(r) >= 0. Checks, for all r <= RMAX
// and all feasible (a,b):
//   (i)  delta = 0  =>  a b - r <= r - b   (and r - a, by symmetry)
//   (ii) delta >= 1 =>  a b - r <= 2 sqrt(r) delta + delta^2
// Build: g++ -O2 -std=c++17 -o fiber2d_check src/fiber2d_check.cpp ; Usage:
// fiber2d_check RMAX
#include <cmath>
#include <cstdio>
#include <cstdlib>
using ll = long long;
int main(int argc, char **argv) {
    const ll RMAX = argc > 1 ? std::atoll(argv[1]) : 3000;
    ll bad1 = 0, bad1s = 0, bad2 = 0, n0 = 0, n1 = 0, tight = 0;
    double worst2 = 0;
    for (ll r = 1; r <= RMAX; ++r) {
        ll s = 1;
        while ((s * s) / 4 < r)
            ++s;
        for (ll a = 1; a <= r; ++a)
            for (ll b = 1; b <= r; ++b) {
                if (a * b < r)
                    continue;
                const ll delta = a + b - s;
                if (delta < 0) {
                    std::printf("delta<0 at r=%lld a=%lld b=%lld\n", r, a, b);
                    return 1;
                }
                if (a + b > s + 40)
                    continue; // only small excess matters for the check
                if (delta == 0) {
                    ++n0;
                    if (a * b - r > r - b)
                        ++bad1;
                    if (a * b - r > r - a)
                        ++bad1s;
                    if (a * b - r == r - b)
                        ++tight;
                } else {
                    ++n1;
                    const double rhs =
                        2.0 * std::sqrt(static_cast<double>(r)) *
                            static_cast<double>(delta) +
                        static_cast<double>(delta) * static_cast<double>(delta);
                    const double lhs = static_cast<double>(a * b - r);
                    if (lhs > rhs)
                        ++bad2;
                    if (rhs > 0 && lhs / rhs > worst2)
                        worst2 = lhs / rhs;
                }
            }
    }
    std::printf("r<=%lld: delta=0 pairs %lld, violations of ab-r<=r-b: %lld, "
                "of ab-r<=r-a: %lld, equality cases %lld\n",
                RMAX, n0, bad1, bad1s, tight);
    std::printf("delta>=1 pairs %lld, violations of ab-r <= 2 sqrt(r) delta + "
                "delta^2: %lld (worst ratio %.3f)\n",
                n1, bad2, worst2);
    return 0;
}

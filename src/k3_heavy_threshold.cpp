// Threshold for the large-heavy-slice argument (K=3, case B):
//   L_q <= t R < 2 a0^2,  delta >= a0 - sigma_3(R) >= a0 - 3 ceil((2
//   a0)^(1/3))^2.
// Finds the least A such that for all a0 >= A (up to a bound), c*delta_lb^2 >=
// 2 a0^2 with delta_lb = a0 - 3*ceil((2 a0)^(1/3))^2, for c = 1,2,3,4. Usage:
// k3_heavy_threshold [maxA]
#include <cstdio>
#include <cstdlib>
using ll = long long;
static ll cube_ceil(ll m) {
    ll s = 1;
    while (s * s * s < m)
        ++s;
    return s;
}
int main(int argc, char **argv) {
    const ll maxA = argc > 1 ? atoll(argv[1]) : 2000000;
    for (int c = 1; c <= 4; ++c) {
        ll last_bad = 0;
        for (ll a = 1; a <= maxA; ++a) {
            const ll s = cube_ceil(2 * a);
            const ll lb = a - 3 * s * s;
            if (lb <= 0 || c * lb * lb < 2 * a * a)
                last_bad = a;
        }
        std::printf("c=%d: holds for all a0 > %lld (checked to %lld)\n", c,
                    last_bad, maxA);
    }
    return 0;
}

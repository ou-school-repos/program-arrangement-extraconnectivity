// K=2 base case of the C'=1 telescoping step, reduced to arithmetic:
//   2(P b - R) <= 2 R (ceil log2 R - ceil log2 P) + D^2,  D = P + b -
//   sigma2(R),
// over all b >= 2, P >= 1, R with max(P,b) <= R <= P b (a_s <= P, so sum
// CL(a_s) <= R ceil log2 P). Reports violations and the smallest C' that works.
// Build: g++ -O2 -std=c++17 src/k2_base_arith.cpp
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
using ll = long long;
static ll clog(ll a) {
    ll l = 0;
    while ((1LL << l) < a)
        ++l;
    return l;
}
static ll sigma2(ll R) {
    ll best = 1LL << 60;
    for (ll a = 1; a * a < 4 * R + 4 * a + 4 && a <= R; ++a) {
        const ll b = (R + a - 1) / a;
        if (a + b < best)
            best = a + b;
    }
    return best;
}
int main(int argc, char **argv) {
    const ll N = argc > 1 ? std::atoll(argv[1]) : 100;
    ll viol = 0, tot = 0;
    double worst = 0;
    ll wP = 0, wb = 0, wR = 0;
    for (ll R = 2; R <= N; ++R) {
        const ll s2 = sigma2(R);
        for (ll P = 1; P <= R; ++P) {
            // f[j][r] = max sum CL(a) over j parts in [1,P] summing to r (the
            // worst profile for the step)
            std::vector<std::vector<ll>> f(
                static_cast<size_t>(R + 1),
                std::vector<ll>(static_cast<size_t>(R + 1), -1));
            f[0][0] = 0;
            for (ll j = 1; j <= R; ++j)
                for (ll r = j; r <= R; ++r)
                    for (ll a = 1; a <= P && a < r + 1; ++a)
                        if (f[j - 1][r - a] >= 0)
                            f[j][r] = std::max(f[j][r],
                                               f[j - 1][r - a] + a * clog(a));
            for (ll b = 2; b <= R && b <= R; ++b) {
                if (P * b < R || f[b][R] < 0)
                    continue;
                const ll D = P + b - s2;
                if (D < 0)
                    continue;
                ++tot;
                const ll lhs = 2 * (P * b - R),
                         rhs0 = 2 * (R * clog(R) - f[b][R]);
                if (lhs <= rhs0)
                    continue;
                if (D == 0) {
                    ++viol;
                    continue;
                }
                const double c = static_cast<double>(lhs - rhs0) /
                                 static_cast<double>(D * D);
                if (c > worst) {
                    worst = c;
                    wP = P;
                    wb = b;
                    wR = R;
                }
                if (lhs > rhs0 + D * D)
                    ++viol;
            }
        }
    }
    std::printf("cases %lld violations(C'=1) %lld worst C' %.4f at R=%lld "
                "P=%lld b=%lld\n",
                tot, viol, worst, wR, wP, wb);
    return 0;
}

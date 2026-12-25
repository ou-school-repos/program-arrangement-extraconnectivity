// Exact profile constraint for rigid K=3 sets (docs/k3-case-a-lemma.md, route
// 8). Rigid: delta^(c)=0 => P_c = sigma3(R) - sum_s sigma2(a_s^(c)) for a
// partition (a_s) of R with max a_s <= P_c <= R. For each R let A(R) = set of
// such P. Then E = P_0+P_1+P_2 - sigma3(R) <= 3 max A(R) - sigma3(R) (also
// reports the Theorem-H cap floor(g3) for comparison). Usage: rigid_profile N
#include <algorithm>
#include <bitset>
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
int main(int argc, char **argv) {
    // Usage: rigid_profile N [outfile]. For each R <= N: Emax(R) = max E =
    // P_0+P_1+P_2-sigma3 over triples of admissible P_c with (i) a partition of
    // R into b_c parts <= P_c with sum sigma2 = sigma3 - P_c, (ii) b_c <=
    // min(P_a, P_b) (the b_c distinct c-values lie in the other two
    // projections), (iii) R^2 <= P_0 P_1 P_2 (Loomis-Whitney), (iv) 0 <= E <=
    // floor(g3(R)) (Theorem H).
    const int N = argc > 1 ? atoi(argv[1]) : 128;
    const int V = 512;
    std::vector<std::vector<std::bitset<V>>> reach(
        N + 1, std::vector<std::bitset<V>>(N + 1));
    reach[0][0][0] = 1;
    std::vector<std::vector<int>> minb(
        N + 1, std::vector<int>(N + 1, 1 << 30)); // minb[R][P]
    for (int P = 1; P <= N; ++P) {
        const int sv = static_cast<int>(sigma(2, P));
        for (int r = P; r <= N; ++r)
            for (int b = 1; b <= r; ++b)
                reach[r][b] |= (reach[r - P][b - 1] << sv);
        for (int R = 3; R <= N; ++R) {
            const ll need = sigma(3, R) - P;
            if (P > R || need < 0 || need >= V)
                continue;
            for (int b = 1; b <= R; ++b)
                if (reach[R][b][need]) {
                    minb[R][P] = b;
                    break;
                }
        }
    }
    FILE *out = argc > 2 ? std::fopen(argv[2], "w") : nullptr;
    std::printf("R floor(g3) Emax_profile\n");
    for (int R = 3; R <= N; ++R) {
        const ll s3 = sigma(3, R);
        const ll gcap = static_cast<ll>(std::floor(
            2.0 * (static_cast<double>(s3) -
                   3.0 * std::pow(static_cast<double>(R), 2.0 / 3.0)) +
            1e-9));
        ll best = -1;
        std::vector<int> Ps;
        for (int P = 1; P <= R; ++P)
            if (minb[R][P] < (1 << 30))
                Ps.push_back(P);
        for (int p0 : Ps)
            for (int p1 : Ps)
                for (int p2 : Ps) {
                    const ll E = p0 + p1 + p2 - s3;
                    if (E < 0 || E > gcap || E <= best)
                        continue;
                    if (static_cast<ll>(p0) * p1 * p2 < static_cast<ll>(R) * R)
                        continue;
                    // direction c has other projections: b_0 <= min(p1,p2), b_1
                    // <= min(p0,p2), b_2 <= min(p0,p1)
                    if (minb[R][p0] > std::min(p1, p2) ||
                        minb[R][p1] > std::min(p0, p2) ||
                        minb[R][p2] > std::min(p0, p1))
                        continue;
                    best = E;
                }
        std::printf("%d %lld %lld\n", R, gcap, best);
        if (out)
            std::fprintf(out, "%d %lld\n", R, best);
    }
    if (out)
        std::fclose(out);
    return 0;
}

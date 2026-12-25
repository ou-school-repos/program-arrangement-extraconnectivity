// Equality cases of Lev-Rudnev Theorem 2.4 just below a semi-cube.
// For M = (s+1)^i s^(K-i) (0 <= i < K) and R = M - d, d < s, lists every slice
// list (max part A, sum R) with A + sum sigma_{K-1}(a) = sigma_K(R), and checks
// the rigidity claim: for one side l in {s, s+1} occurring in M, with face
// F = M/l, F - d <= A <= F and the list has exactly l positive parts.
// Build: g++ -O2 -std=c++17 -o semicube_rigidity_check
//   src/semicube_rigidity_check.cpp
// Usage: semicube_rigidity_check KMAX MMAX [KMIN=3]
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using ll = long long;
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
    static std::map<std::pair<int, ll>, ll> memo;
    if (m == 0)
        return 0;
    if (n == 1)
        return 1;
    auto key = std::make_pair(n, m);
    auto it = memo.find(key);
    if (it != memo.end())
        return it->second;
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
    r += sigma(n - 1, m - chain(n, lo));
    return memo[key] = r;
}
int main(int argc, char **argv) {
    int kmax = argc > 1 ? atoi(argv[1]) : 5;
    int mmax = argc > 2 ? atoi(argv[2]) : 300;
    int kmin = argc > 3 ? atoi(argv[3]) : 3;
    long cases = 0, bad = 0;
    for (int K = kmin; K <= kmax; K++)
        for (ll s = 2; ipw(s, K) <= mmax; s++)
            for (int i = 0; i < K; i++) {
                ll M = ipw(s + 1, i) * ipw(s, K - i);
                if (M > mmax)
                    continue;
                for (ll d = 0; d < s; d++) {
                    ll R = M - d, target = sigma(K, R);
                    for (ll A = 1; A <= R; A++) {
                        // best[r]: min sum over parts <= A totalling r, with
                        // the min and max number of parts among optima
                        std::vector<ll> best(R - A + 1, CAP);
                        std::vector<int> lo(R - A + 1, 0), hi(R - A + 1, 0);
                        best[0] = 0;
                        for (ll a = 1; a <= std::min(A, R - A); a++) {
                            ll c = sigma(K - 1, a);
                            for (ll r = a; r <= R - A; r++) {
                                if (best[r - a] >= CAP)
                                    continue;
                                ll v = best[r - a] + c;
                                int l = lo[r - a] + 1, h = hi[r - a] + 1;
                                if (v < best[r])
                                    best[r] = v, lo[r] = l, hi[r] = h;
                                else if (v == best[r])
                                    lo[r] = std::min(lo[r], l),
                                    hi[r] = std::max(hi[r], h);
                            }
                        }
                        ll val = A + sigma(K - 1, A) + best[R - A];
                        if (val < target) {
                            printf("T24 FAILS K=%d R=%lld A=%lld\n", K, R, A);
                            return 1;
                        }
                        if (val != target)
                            continue;
                        cases++;
                        int pl = lo[R - A] + 1, ph = hi[R - A] + 1;
                        bool ok = false;
                        for (ll l = s; l <= s + 1; l++) {
                            if (l == s + 1 && i == 0)
                                continue;
                            ll F = M / l;
                            if (A >= F - d && A <= F && pl == l && ph == l)
                                ok = true;
                        }
                        if (!ok && bad++ < 15)
                            printf("K=%d M=%lld s=%lld d=%lld A=%lld parts "
                                   "%d..%d\n",
                                   K, M, s, d, A, pl, ph);
                    }
                }
            }
    printf("equality cases=%ld exceptions=%ld\n", cases, bad);
    return bad ? 1 : 0;
}

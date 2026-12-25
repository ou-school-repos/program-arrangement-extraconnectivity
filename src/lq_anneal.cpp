// Simulated annealing for sets S in A(n,K) (n = 2K symbols) maximizing the
// BEST-coordinate ratio min_q L_q / (R + Delta^2), where L_q = |bd_q(S) ∩
// ∪_{p≠q} bd_p(S)| and Delta = U - sigma_K(R). A large value would break "some
// coordinate satisfies L_q <= c (R + Delta^2)". Build: g++ -O2 -std=c++17 -o
// lq_anneal src/lq_anneal.cpp ; Usage: lq_anneal K R SECONDS SEED
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <set>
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
struct Val {
    double best = 0, worst = 0;
    ll delta = 0, Lbest = 0;
};
static Val eval(const std::set<W> &S, int n, int K) {
    ll U = 0;
    std::map<W, int> cnt;
    std::vector<std::set<W>> bd(K);
    for (int p = 0; p < K; ++p) {
        std::set<W> r;
        for (W w : S) {
            w[p] = -1;
            r.insert(w);
        }
        U += static_cast<ll>(r.size());
    }
    for (const W &w : S) {
        std::vector<char> used(n, 0);
        for (int x : w)
            used[x] = 1;
        for (int p = 0; p < K; ++p)
            for (int t = 0; t < n; ++t) {
                if (used[t])
                    continue;
                W w2 = w;
                w2[p] = t;
                if (!S.count(w2) && bd[p].insert(w2).second)
                    ++cnt[w2];
            }
    }
    const ll R = static_cast<ll>(S.size());
    Val v;
    v.delta = U - sigma(K, R);
    const double den =
        static_cast<double>(R) +
        static_cast<double>(v.delta) * static_cast<double>(v.delta);
    v.best = 1e18;
    for (int q = 0; q < K; ++q) {
        const ll L = std::count_if(bd[q].begin(), bd[q].end(),
                                   [&](const W &w) { return cnt[w] >= 2; });
        const double r = static_cast<double>(L) / den;
        if (r < v.best) {
            v.best = r;
            v.Lbest = L;
        }
        v.worst = std::max(v.worst, r);
    }
    return v;
}
int main(int argc, char **argv) {
    if (argc < 5) {
        std::fprintf(stderr, "usage: lq_anneal K R SECONDS SEED\n");
        return 1;
    }
    const int K = std::atoi(argv[1]), R = std::atoi(argv[2]), n = 2 * K;
    const double secs = std::atof(argv[3]);
    std::mt19937 rng(static_cast<unsigned>(std::atoi(argv[4])));
    auto inj = [&](const W &w) {
        std::set<int> s(w.begin(), w.end());
        return static_cast<int>(s.size()) == K;
    };
    // start: random walk cluster from the identity word
    std::set<W> S;
    W base(K);
    for (int i = 0; i < K; ++i)
        base[i] = i;
    S.insert(base);
    while (static_cast<int>(S.size()) < R) {
        auto it = S.begin();
        std::advance(it, static_cast<long>(rng() % S.size()));
        W w = *it;
        w[rng() % K] = static_cast<int>(rng() % n);
        if (inj(w))
            S.insert(w);
    }
    Val cur = eval(S, n, K), top = cur;
    std::set<W> topS = S;
    const auto t0 = std::chrono::steady_clock::now();
    ll it = 0;
    for (;; ++it) {
        const double el =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - t0)
                .count();
        if (el > secs)
            break;
        const double T = 0.05 * (1 - el / secs) + 1e-4;
        auto st = S;
        auto pick = st.begin();
        std::advance(pick, static_cast<long>(rng() % st.size()));
        st.erase(pick);
        // move: re-attach to a neighbor of another word (1 or 2 coordinate
        // edits)
        auto pk2 = st.begin();
        std::advance(pk2, static_cast<long>(rng() % st.size()));
        W x = *pk2;
        const int edits = 1 + static_cast<int>(rng() % 2);
        for (int e = 0; e < edits; ++e)
            x[rng() % K] = static_cast<int>(rng() % n);
        if (!inj(x) || st.count(x))
            continue;
        st.insert(x);
        Val nv = eval(st, n, K);
        if (nv.best >= cur.best ||
            std::exp((nv.best - cur.best) / T) >
                std::uniform_real_distribution<>(0, 1)(rng)) {
            S = st;
            cur = nv;
            if (cur.best > top.best) {
                top = cur;
                topS = S;
            }
        }
    }
    std::printf("K=%d R=%d iters=%lld  best-coordinate ratio max %.4f (L=%lld, "
                "Delta=%lld)  worst-coord at that set %.4f\n",
                K, R, it, top.best, top.Lbest, top.delta, top.worst);
    return 0;
}

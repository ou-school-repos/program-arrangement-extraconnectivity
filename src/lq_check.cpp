// Per-coordinate collision increment L_q(S) = |bd_q(S) ∩ ∪_{p≠q} bd_p(S)| on
// small arrangement graphs. Checks (i) X(S) - sum_s X(Q_s) = L_q, (ii) L_q <= c
// (R + Delta^2) (worst coordinate and best coordinate), (iii) the one-slice
// step 2 L_q <= 2 (CL(R) - sum CL(a_s)) + C' (Delta^2 - sum Delta(Q_s)^2) with
// CL(a) = a ceil(log2 a).  Delta = U - sigma_K(R). Enumerates all S with |S| <=
// RMAX (at most 32 vertices). Build: g++ -O2 -std=c++17 -o lq_check
// src/lq_check.cpp ; Usage: lq_check N K RMAX
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
using ll = long long;
using u32 = uint32_t;
static ll ipw(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r *= b;
    return r;
}
static ll chain(int n, ll t) {
    const int i = static_cast<int>(t % n);
    return ipw(t / n + 1, i) * ipw(t / n, n - i);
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
static ll CL(ll a) {
    ll l = 0;
    while ((1LL << l) < a)
        ++l;
    return a * l;
}
int main(int argc, char **argv) {
    if (argc < 4) {
        std::fprintf(stderr, "usage: lq_check N K RMAX\n");
        return 1;
    }
    const int n = std::atoi(argv[1]), k = std::atoi(argv[2]),
              RMAX = std::atoi(argv[3]);
    std::vector<std::vector<int>> words;
    std::vector<int> cur;
    auto gen = [&](auto &&self, unsigned used) -> void {
        if (static_cast<int>(cur.size()) == k) {
            words.push_back(cur);
            return;
        }
        for (int s = 0; s < n; ++s)
            if (!(used >> s & 1)) {
                cur.push_back(s);
                self(self, used | 1u << s);
                cur.pop_back();
            }
    };
    gen(gen, 0);
    const int V = static_cast<int>(words.size());
    if (V > 32) {
        std::fprintf(stderr, "too many vertices\n");
        return 1;
    }
    std::vector<std::vector<u32>> lines(k);
    for (int p = 0; p < k; ++p) {
        std::map<std::vector<int>, u32> m;
        for (int v = 0; v < V; ++v) {
            auto key = words[v];
            key[p] = -1;
            m[key] |= 1u << v;
        }
        for (auto &kv : m)
            lines[p].push_back(kv.second);
    }
    long nS = 0, idBad = 0, violB = 0, recBad = 0, poolBad = 0;
    double maxA_worst = 0, maxA_best = 0, maxCp = 0;
    auto eval = [&](u32 S) {
        const int R = __builtin_popcount(S);
        // root count U over drop-one-coordinate keys
        ll U = 0;
        std::vector<u32> bd(k, 0);
        for (int p = 0; p < k; ++p) {
            u32 occ = 0;
            for (u32 L : lines[p])
                if (L & S) {
                    ++U;
                    occ |= L;
                }
            bd[p] = occ & ~S;
        }
        const ll delta = U - sigma(k, R);
        u32 un = 0;
        ll sumbd = 0;
        for (int p = 0; p < k; ++p) {
            un |= bd[p];
            sumbd += __builtin_popcount(bd[p]);
        }
        const ll X = sumbd - __builtin_popcount(un);
        double bestRatio = 1e18;
        bool bestOk = false;
        for (int q = 0; q < k; ++q) {
            u32 oth = 0;
            for (int p = 0; p < k; ++p)
                if (p != q)
                    oth |= bd[p];
            const ll Lq = __builtin_popcount(bd[q] & oth);
            // slices at coordinate q
            std::map<int, std::vector<int>> sl;
            for (int v = 0; v < V; ++v)
                if (S >> v & 1)
                    sl[words[v][q]].push_back(v);
            ll sumX = 0, sumCL = 0, sumD2 = 0, sumD1 = 0, sumSig = 0, amax = 0;
            std::set<std::vector<int>> Pset;
            for (const auto &kv : sl) {
                const int s = kv.first;
                std::set<std::vector<int>> Q;
                for (int v : kv.second) {
                    auto w = words[v];
                    w.erase(w.begin() + q);
                    Q.insert(w);
                }
                const int a = static_cast<int>(Q.size());
                Pset.insert(Q.begin(), Q.end());
                amax = std::max<ll>(amax, a);
                std::vector<std::set<std::vector<int>>> b(k - 1);
                ll Uq = 0;
                for (int pp = 0; pp < k - 1; ++pp) {
                    std::set<std::vector<int>> roots;
                    for (auto w : Q) {
                        w[pp] = -1;
                        roots.insert(w);
                    }
                    Uq += static_cast<ll>(roots.size());
                    for (const auto &w : Q)
                        for (int t = 0; t < n; ++t) {
                            if (t == s ||
                                std::find(w.begin(), w.end(), t) != w.end())
                                continue;
                            auto w2 = w;
                            w2[pp] = t;
                            if (!Q.count(w2))
                                b[pp].insert(w2);
                        }
                }
                std::set<std::vector<int>> un2;
                ll sb = 0;
                for (auto &bb : b) {
                    sb += static_cast<ll>(bb.size());
                    un2.insert(bb.begin(), bb.end());
                }
                sumX += sb - static_cast<ll>(un2.size());
                const ll dq = Uq - sigma(k - 1, a);
                sumCL += CL(a);
                sumD2 += dq * dq;
                sumD1 += dq;
                sumSig += sigma(k - 1, a);
            }
            if (X - sumX != Lq)
                ++idBad;
            const double den =
                static_cast<double>(R) + static_cast<double>(delta * delta);
            const double ratio = den > 0 ? Lq / den : 0;
            maxA_worst = std::max(maxA_worst, ratio);
            bestRatio = std::min(bestRatio, ratio);
            bestOk = true;
            const ll num = 2 * Lq - 2 * (CL(R) - sumCL);
            const ll dd = delta * delta - sumD2;
            if (dd > 0)
                maxCp = std::max(maxCp, static_cast<double>(num) / dd);
            else if (num > 0)
                ++violB;
        }
        if (bestOk)
            maxA_best = std::max(maxA_best, bestRatio);
        ++nS;
    };
    // enumerate all subsets of size 1..RMAX by recursion
    auto rec = [&](auto &&self, int start, int left, u32 S) -> void {
        if (S)
            eval(S);
        if (left == 0)
            return;
        for (int v = start; v < V; ++v)
            self(self, v + 1, left - 1, S | 1u << v);
    };
    rec(rec, 0, RMAX, 0);
    std::printf("A(%d,%d) R<=%d: sets=%ld identity-mismatches=%ld\n", n, k,
                RMAX, nS, idBad);
    std::printf(
        "max L_q/(R+D^2): worst coordinate %.4f, best coordinate %.4f\n",
        maxA_worst, maxA_best);
    std::printf(
        "one-slice step: min C' needed %.4f, violations (den<=0, num>0) %ld\n",
        maxCp, violB);
    std::printf("recursion delta = |P| + sum sigma(a_s) - sigma(R) violations "
                "%ld; pool bound delta >= |P| - max a_s violations %ld\n",
                recBad, poolBad);
    return 0;
}

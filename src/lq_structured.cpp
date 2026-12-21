// Exact L_q / one-slice telescoping diagnostics for structured subsets of Q_K.
// Families: coordinate stars and d-cubes with small deleted binary codes.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iterator>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

using W = std::uint64_t;
using ll = long long;
static int pc(W x) { return __builtin_popcountll(x); }
static ll edgeCube(int r) {
    ll e = 0;
    for (int x = 0; x < r; ++x)
        e += pc(static_cast<W>(x));
    return e;
}
static ll sigma(int k, int r) { return 1LL * k * r - edgeCube(r); }
static ll cl(int r) {
    if (r <= 1)
        return 0;
    int l = 0;
    while ((1LL << l) < r)
        ++l;
    return 1LL * r * l;
}
static ll delta(const std::vector<W> &s, int k) {
    ll u = 0;
    for (int q = 0; q < k; ++q) {
        std::set<W> roots;
        std::transform(s.begin(), s.end(), std::inserter(roots, roots.end()),
                       [q](W x) { return x & ~(W(1) << q); });
        u += roots.size();
    }
    return u - sigma(k, static_cast<int>(s.size()));
}
static ll collisions(const std::vector<W> &s, int k) {
    std::set<W> inside(s.begin(), s.end());
    std::unordered_map<W, W> masks;
    for (W x : s)
        for (int q = 0; q < k; ++q) {
            W y = x ^ (W(1) << q);
            if (!inside.count(y))
                masks[y] |= W(1) << q;
        }
    ll X = 0;
    for (const auto &[_, mask] : masks)
        X += pc(mask) - 1;
    return X;
}
static std::vector<W> slice(const std::vector<W> &s, int q, int bit) {
    std::vector<W> out;
    const W low = (W(1) << q) - 1;
    for (W x : s)
        if (static_cast<int>((x >> q) & 1) == bit) {
            const W high = q == 63 ? 0 : x >> (q + 1);
            out.push_back((x & low) | (high << q));
        }
    return out;
}
struct Stats {
    double cWorst = 0, cBest = 1e100, cCL = 0;
    ll mismatches = 0, violations = 0;
    int qWorst = -1;
};
static Stats evaluate(const std::vector<W> &s, int k) {
    Stats st;
    const ll R = s.size(), D = delta(s, k), X = collisions(s, k);
    std::set<W> inside(s.begin(), s.end());
    std::unordered_map<W, W> masks;
    for (W x : s)
        for (int q = 0; q < k; ++q) {
            W y = x ^ (W(1) << q);
            if (!inside.count(y))
                masks[y] |= W(1) << q;
        }
    for (int q = 0; q < k; ++q) {
        ll Lq = 0;
        for (const auto &[_, mask] : masks)
            if ((mask >> q) & 1)
                Lq += pc(mask & ~(W(1) << q)) != 0;
        ll sumX = 0, sumCL = 0, sumD2 = 0;
        for (int b = 0; b < 2; ++b) {
            auto t = slice(s, q, b);
            if (t.empty())
                continue;
            const ll d = delta(t, k - 1);
            sumX += collisions(t, k - 1);
            sumCL += cl(static_cast<int>(t.size()));
            sumD2 += d * d;
        }
        if (X - sumX != Lq)
            ++st.mismatches;
        const ll num = 2 * Lq - 2 * (cl(static_cast<int>(R)) - sumCL);
        const ll clDrop = cl(static_cast<int>(R)) - sumCL;
        if (clDrop > 0)
            st.cCL = std::max(st.cCL, static_cast<double>(2 * Lq) / clDrop);
        else if (Lq > 0)
            st.cCL = 1e100;
        const ll den = D * D - sumD2;
        double cp = 0;
        if (num > 0 && den > 0)
            cp = static_cast<double>(num) / den;
        else if (num > 0 && den <= 0) {
            ++st.violations;
            cp = 1e100;
        }
        if (cp > st.cWorst)
            st.cWorst = cp, st.qWorst = q;
        st.cBest = std::min(st.cBest, cp);
    }
    return st;
}
static void report(const char *name, const std::vector<W> &s, int k) {
    auto z = evaluate(s, k);
    std::printf("%-18s K=%2d R=%3zu D=%3lld X=%4lld C_CL=%7.4f C'_at2=%7.4f "
                "bestC'_at2=%7.4f q*=%d idbad=%lld viol=%lld\n",
                name, k, s.size(), delta(s, k), collisions(s, k), z.cCL,
                z.cWorst, z.cBest, z.qWorst, z.mismatches, z.violations);
}
static std::vector<W> star(int k) {
    std::vector<W> s{0};
    for (int q = 0; q < k; ++q)
        s.push_back(W(1) << q);
    return s;
}
static std::vector<W> cubeMinus(int k, int d, const std::vector<int> &code) {
    std::set<int> gone(code.begin(), code.end());
    std::vector<W> s;
    for (int x = 0; x < (1 << d); ++x)
        if (!gone.count(x))
            s.push_back(static_cast<W>(x));
    return s;
}
int main() {
    for (int k : {2, 4, 8, 16, 32, 64})
        report("star", star(k), k);
    std::puts("cube-minus-code samples (C' is per-coordinate requirement; 2 is "
              "the CL coefficient):");
    for (int k : {2, 4, 8, 16, 32, 64})
        for (int d = 1; d <= 6 && d <= k; ++d) {
            const int n = 1 << d;
            report("minus-one", cubeMinus(k, d, {0}), k);
            if (n >= 4)
                report("minus-antipodal", cubeMinus(k, d, {0, n - 1}), k);
            if (d >= 2) {
                std::vector<int> even;
                for (int x = 0; x < n; ++x)
                    if ((pc(static_cast<W>(x)) & 1) == 0)
                        even.push_back(x);
                report("minus-even-code", cubeMinus(k, d, even), k);
            }
        }
}

// Rigid classification by exact slice partitions (docs/k3-case-a-lemma.md,
// route 10). For a rigid case-A set, direction c has slice partition lambda^c
// of R (parts <= 2^(d-1)) with P_c = sigma3(R) - Phi(lambda^c) >= max lambda^c
// (Phi = sum sigma2), E = 2 sigma3 - sum_c Phi_c. Sections perpendicular to c
// ARE the slices along c, so H_c <= Hmax(lambda^c, E) (knapsack over the parts'
// defects d_s, sum d_s <= E, hole <= floor((sigma2(a)+d)^2/4) - a), and drop_q
// is exact: CL(R) - sum CL(a_s). A triple (class Phi_0, Phi_1, Phi_2) is closed
// if for some q Hmax_a + Hmax_b <= drop_q using the worst Hmax and the least
// drop in each Phi class (a sound relaxation: the b_c <= min(P_a,P_b) condition
// and Loomis-Whitney are only applied through P). Also uses R <= b_0 b_1 b_2 (S
// sits in the product of its occupied coordinate sets). Usage: rigid_classes
// Rlo Rhi [exact]
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <map>
#include <numeric>
#include <string>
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
static ll CLf(ll a) {
    ll l = 0;
    while ((1LL << l) < a)
        ++l;
    return a * l;
}
struct Cls {
    bool any = false;
    ll minDrop = 1LL << 40;
    ll P = 0, phi = 0, b = 0;
    std::vector<ll> maxH;
};
static bool exact_ = false, table_ = false;
static ll R_, s3_, gcap_, lim_;
static std::vector<ll> parts_;
static std::map<ll, Cls> cls_;
static long long nodes_, nparts_;
static bool abort_;
static void finish(ll phi) {
    ++nparts_;
    const ll P = s3_ - phi;
    const ll drop = std::accumulate(parts_.begin(), parts_.end(), CLf(R_),
                                    [](ll acc, ll a) { return acc - CLf(a); });
    Cls &c = cls_[exact_ ? phi * 1000000 + nparts_ : phi];
    if (!c.any) {
        c.any = true;
        c.P = P;
        c.phi = phi;
        c.b = 0;
        c.maxH.assign(gcap_ + 1, 0);
    }
    c.b = std::max(c.b, static_cast<ll>(parts_.size()));
    c.minDrop = std::min(c.minDrop, drop);
    std::vector<ll> f(gcap_ + 1, 0), g(gcap_ + 1);
    for (ll a : parts_) {
        const ll s2 = sigma(2, a);
        for (ll e = 0; e <= gcap_; ++e) {
            ll best = 0;
            for (ll d = 0; d <= e; ++d)
                best = std::max(best, f[e - d] + (s2 + d) * (s2 + d) / 4 - a);
            g[e] = best;
        }
        f = g;
    }
    for (ll e = 0; e <= gcap_; ++e)
        c.maxH[e] = std::max(c.maxH[e], f[e]);
    if (table_) {
        std::printf("R=%lld P=%lld Phi=%lld b=%zu drop=%lld parts=", R_, P, phi,
                    parts_.size(), drop);
        for (ll a : parts_)
            std::printf("%lld,", a);
        std::printf(" Hmax(E=0..%lld)=", gcap_);
        for (ll e = 0; e <= gcap_; ++e)
            std::printf("%lld,", f[e]);
        std::printf("\n");
    }
}
static void dfs(ll rem, ll maxpart, ll phi, ll first) {
    if (abort_)
        return;
    if (++nodes_ > 400000000LL) {
        abort_ = true;
        return;
    }
    if (rem == 0) {
        if (phi + first <= s3_)
            finish(phi);
        return;
    }
    for (ll a = std::min(rem, maxpart); a >= 1; --a) {
        const ll nf = first ? first : a;
        const ll nphi = phi + sigma(2, a);
        if (nphi + nf > s3_)
            continue;
        // remaining parts each cost >= 1 (sigma2(1)=2): at least ceil(rem'/a)
        // parts of >= ... cheap bound
        parts_.push_back(a);
        dfs(rem - a, a, nphi, nf);
        parts_.pop_back();
    }
}
int main(int argc, char **argv) {
    // third arg "exact": per-partition triples with b_c <= min(P_a,P_b);
    // "table": print certificate
    exact_ = argc > 3 && std::string(argv[3]) == "exact";
    table_ = argc > 3 && std::string(argv[3]) == "table";
    const ll Rlo = argc > 1 ? atoll(argv[1]) : 3,
             Rhi = argc > 2 ? atoll(argv[2]) : 128;
    for (ll R = Rlo; R <= Rhi; ++R) {
        R_ = R;
        s3_ = sigma(3, R);
        gcap_ = static_cast<ll>(std::floor(
            2.0 * (static_cast<double>(s3_) -
                   3.0 * std::pow(static_cast<double>(R), 2.0 / 3.0)) +
            1e-9));
        ll dd = 0;
        while ((1LL << dd) < R)
            ++dd;
        lim_ = 1LL << (dd - 1);
        cls_.clear();
        parts_.clear();
        nodes_ = 0;
        nparts_ = 0;
        abort_ = false;
        dfs(R, lim_, 0, 0);
        if (abort_) {
            std::printf("R=%lld ABORT (node limit)\n", R);
            continue;
        }
        // triples of classes
        std::vector<ll> keys;
        std::transform(cls_.begin(), cls_.end(), std::back_inserter(keys),
                       [](const auto &kv) { return kv.first; });
        ll open = 0, ex[3] = {0, 0, 0}, exE = -1, triples = 0, maxEopen = -1;
        for (ll p0 : keys)
            for (ll p1 : keys)
                for (ll p2 : keys) {
                    const Cls &c0 = cls_[p0], &c1 = cls_[p1], &c2 = cls_[p2];
                    const ll E = 2 * s3_ - (c0.phi + c1.phi + c2.phi);
                    if (E < 0 || E > gcap_)
                        continue;
                    if (c0.P * c1.P * c2.P < R * R)
                        continue;
                    // S lies in A_x x A_y x A_z (A_c = occupied c-coordinates,
                    // |A_c| = number of slices b_c)
                    if (c0.b * c1.b * c2.b < R)
                        continue;
                    if (exact_ && (c0.b > std::min(c1.P, c2.P) ||
                                   c1.b > std::min(c0.P, c2.P) ||
                                   c2.b > std::min(c0.P, c1.P)))
                        continue;
                    ++triples;
                    const Cls *cs[3] = {&c0, &c1, &c2};
                    bool ok = false;
                    for (int q = 0; q < 3 && !ok; ++q) {
                        const Cls &a = *cs[(q + 1) % 3], &b = *cs[(q + 2) % 3],
                                  &d = *cs[q];
                        if (a.maxH[E] + b.maxH[E] <= d.minDrop)
                            ok = true;
                    }
                    if (!ok) {
                        ++open;
                        if (E > maxEopen) {
                            maxEopen = E;
                            ex[0] = c0.phi;
                            ex[1] = c1.phi;
                            ex[2] = c2.phi;
                            exE = E;
                        }
                    }
                }
        std::printf("R=%lld sigma3=%lld gcap=%lld partitions=%lld classes=%zu "
                    "triples=%lld open=%lld",
                    R, s3_, gcap_, nparts_, keys.size(), triples, open);
        if (open)
            std::printf("  e.g. E=%lld Phi=(%lld,%lld,%lld)", exE, ex[0], ex[1],
                        ex[2]);
        std::printf("\n");
    }
    return 0;
}

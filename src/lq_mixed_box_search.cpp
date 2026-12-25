// Exact L_q checks on arrangement graphs for disjoint mixed boxes and
// deleted-code subfamilies. Reports the CL coefficient and the C' needed
// when the CL coefficient is fixed at 2.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iterator>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
using ll = long long;
using W = std::string;
static ll ipow(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r *= b;
    return r;
}
static ll chain(int k, ll t, ll cap) {
    const int i = static_cast<int>(t % k), s = static_cast<int>(t / k);
    ll z = 1;
    for (int j = 0; j < i; ++j) {
        z *= s + 1;
        if (z > cap)
            return cap + 1;
    }
    for (int j = i; j < k; ++j) {
        z *= s;
        if (z > cap)
            return cap + 1;
    }
    return z;
}
static ll sigma(int k, int r) {
    if (r == 0)
        return 0;
    if (k == 1)
        return 1;
    ll lo = 0, hi = 1LL * k * (r + 1);
    while (lo < hi) {
        ll mid = (lo + hi + 1) / 2;
        if (chain(k, mid, r) <= r)
            lo = mid;
        else
            hi = mid - 1;
    }
    const int s = static_cast<int>(lo / k), i = static_cast<int>(lo % k);
    const int rem = r - static_cast<int>(chain(k, lo, r));
    ll v = 0;
    if (i > 0)
        v += i * ipow(s + 1, i - 1) * ipow(s, k - i);
    if (i < k)
        v += (k - i) * ipow(s + 1, i) * ipow(s, k - i - 1);
    return v + sigma(k - 1, rem);
}
static ll CL(int a) {
    if (a <= 1)
        return 0;
    int l = 0;
    while ((1LL << l) < a)
        ++l;
    return 1LL * a * l;
}
static W eraseAt(const W &x, int q) {
    W y = x;
    y.erase(y.begin() + q);
    return y;
}
static ll roots(const std::vector<W> &s, int k) {
    ll u = 0;
    for (int q = 0; q < k; ++q) {
        std::set<W> z;
        std::transform(s.begin(), s.end(), std::inserter(z, z.end()),
                       [q](const W &x) { return eraseAt(x, q); });
        u += z.size();
    }
    return u;
}
static ll defect(const std::vector<W> &s, int k) {
    return roots(s, k) - sigma(k, (int)s.size());
}
static std::map<W, std::uint64_t> extMasks(const std::vector<W> &s, int n,
                                           int k, int blocked = -1) {
    std::set<W> in(s.begin(), s.end());
    std::map<W, std::uint64_t> out;
    for (const auto &x : s) {
        bool used[256] = {};
        for (int p = 0; p < k; ++p)
            used[(unsigned char)x[p]] = true;
        for (int q = 0; q < k; ++q)
            for (int z = 0; z < n; ++z) {
                if (z == blocked || used[z])
                    continue;
                W y = x;
                y[q] = static_cast<char>(z);
                if (!in.count(y))
                    out[y] |= std::uint64_t(1) << q;
            }
    }
    return out;
}
static ll collisions(const std::vector<W> &s, int n, int k, int blocked = -1) {
    ll x = 0;
    for (auto &[_, m] : extMasks(s, n, k, blocked))
        x += __builtin_popcountll(m) - 1;
    return x;
}
struct LqMixedResult {
    double cCL = 0, cPrime = 0, ratio = 0;
    ll mismatches = 0, violations = 0, cpNum = 0, cpDen = 0, clNum = 0,
       clDen = 0, clL = 0, clDrop = 0, delta = 0, deltaSqDrop = 0;
    int qPrime = -1, qCL = -1;
};
static LqMixedResult eval(const std::vector<W> &s, int n, int k) {
    LqMixedResult r;
    ll R = s.size(), D = defect(s, k), X = collisions(s, n, k);
    r.delta = D;
    auto ext = extMasks(s, n, k);
    std::vector<int> coords;
    int fixed = -1;
    for (int q = 0; q < k; ++q) {
        const bool varies =
            !s.empty() &&
            std::any_of(s.begin(), s.end(), [q, first = s[0][q]](const W &x) {
                return x[q] != first;
            });
        if (varies)
            coords.push_back(q);
        else if (fixed < 0)
            fixed = q;
    }
    if (fixed >= 0)
        coords.push_back(fixed);
    for (int q : coords) {
        ll L = 0;
        for (auto &[_, m] : ext)
            if (((m >> q) & 1) && (m & ~(std::uint64_t(1) << q)))
                ++L;
        std::map<int, std::vector<W>> sl;
        for (const auto &x : s)
            sl[(unsigned char)x[q]].push_back(eraseAt(x, q));
        ll sx = 0, sc = 0, sd2 = 0;
        for (auto &[sym, Q] : sl) {
            sx += collisions(Q, n, k - 1, sym);
            sc += CL((int)Q.size());
            ll d = defect(Q, k - 1);
            sd2 += d * d;
        }
        if (X - sx != L)
            ++r.mismatches;
        ll cd = CL((int)R) - sc;
        if (cd > 0 && 2.0 * L / cd > r.cCL) {
            r.cCL = 2.0 * L / cd;
            r.clNum = 2 * L;
            r.clDen = cd;
            r.clL = L;
            r.clDrop = cd;
            r.qCL = q;
        } else if (L > 0 && cd <= 0) {
            r.cCL = 1e100;
            r.qCL = q;
        }
        ll num = 2 * L - 2 * cd, den = D * D - sd2;
        if (num > 0 && den > 0 && static_cast<double>(num) / den > r.cPrime) {
            r.cPrime = (double)num / den;
            r.cpNum = num;
            r.cpDen = den;
            r.qPrime = q;
        } else if (num > 0 && den <= 0)
            ++r.violations;
        if (num > 0 && den > 0 && static_cast<double>(num) / den == r.cPrime) {
            r.deltaSqDrop = den;
        }
        if (R + D * D > 0)
            r.ratio = std::max(r.ratio, (double)L / (R + D * D));
    }
    return r;
}
static std::vector<W> mixedBox(int K, const std::vector<int> &side) {
    int d = side.size();
    std::vector<int> base(d);
    int b = 0;
    for (int i = 0; i < d; ++i) {
        base[i] = b;
        b += side[i];
    }
    std::vector<int> fixed(K, -1);
    int z = b;
    for (int q = d; q < K; ++q)
        fixed[q] = z++;
    std::vector<W> s;
    W x(K, '\0');
    auto rec = [&](auto &&self, int q) -> void {
        if (q == d) {
            for (int p = d; p < K; ++p)
                x[p] = (char)fixed[p];
            s.push_back(x);
            return;
        }
        for (int t = 0; t < side[q]; ++t) {
            x[q] = (char)(base[q] + t);
            self(self, q + 1);
        }
    };
    rec(rec, 0);
    return s;
}
static std::vector<W> deleteCode(std::vector<W> s, int mode) {
    if (mode == 0 && !s.empty())
        s.erase(s.begin());
    else if (mode == 1 && s.size() > 1) {
        std::sort(s.begin(), s.end());
        s.erase(s.begin());
        s.pop_back();
    } else if (mode == 2) {
        std::vector<W> t;
        for (const auto &x : s) {
            const int w = std::accumulate(
                x.begin(), x.end(), 0,
                [](int acc, unsigned char c) { return acc + (c & 1); });
            if (w % 2)
                t.push_back(x);
        }
        s = std::move(t);
    }
    return s;
}
static void show(const char *tag, int K, int n, const std::vector<W> &s) {
    auto r = eval(s, n, K);
    std::printf(
        "%-18s K=%2d n=%2d R=%3zu D=%4lld X=%5lld Lratio=%7.4f C_CL=%7.4f "
        "Cprime@2=%8.5f (num=%lld den=%lld q=%d) id=%lld viol=%lld\n",
        tag, K, n, s.size(), defect(s, K), collisions(s, n, K), r.ratio, r.cCL,
        r.cPrime, r.cpNum, r.cpDen, r.qPrime, r.mismatches, r.violations);
}
int main() {
    std::vector<W> witness = {W{char(0), char(2), char(4), char(6), char(8),
                                char(9), char(10), char(11)},
                              W{char(0), char(3), char(5), char(7), char(8),
                                char(9), char(10), char(11)},
                              W{char(1), char(2), char(4), char(7), char(8),
                                char(9), char(10), char(11)},
                              W{char(0), char(3), char(4), char(6), char(8),
                                char(9), char(10), char(11)},
                              W{char(1), char(3), char(4), char(6), char(8),
                                char(9), char(10), char(11)},
                              W{char(1), char(2), char(5), char(6), char(8),
                                char(9), char(10), char(11)},
                              W{char(1), char(3), char(5), char(7), char(8),
                                char(9), char(10), char(11)},
                              W{char(0), char(2), char(4), char(7), char(8),
                                char(9), char(10), char(11)}};
    show("C_CL-witness", 8, 12, witness);
    std::vector<W> cpw = {W{char(1), char(2), char(4), char(6)},
                          W{char(0), char(2), char(5), char(6)},
                          W{char(0), char(2), char(4), char(6)},
                          W{char(1), char(3), char(5), char(6)}};
    show("Cprime-witness", 4, 7, cpw);
    std::mt19937 rng(20261220);
    double globalCp = 0, globalCcl = 0;
    std::string bestCp, bestCcl;
    std::vector<W> bestCpSet, bestCclSet;
    LqMixedResult bestCpStat, bestCclStat;
    for (int K : {4, 8, 16, 32, 64})
        for (int d = 1; d <= 4 && d <= K; ++d) {
            std::vector<int> side(d, 2);
            auto gen = [&](auto &&self, int at) -> void {
                if (at == d) {
                    auto s = mixedBox(K, side);
                    const int n =
                        K - d + std::accumulate(side.begin(), side.end(), 0);
                    show("mixed-box", K, n, s);
                    for (int mode = 0; mode < 3; ++mode) {
                        auto t = deleteCode(s, mode);
                        if (!t.empty())
                            show(mode == 0   ? "box-minus-one"
                                 : mode == 1 ? "box-minus-ends"
                                             : "box-minus-parity",
                                 K, n, t);
                    }
                    if (s.size() > 1)
                        for (int trial = 0; trial < 20; ++trial) {
                            auto t = s;
                            std::shuffle(t.begin(), t.end(), rng);
                            int nd = 1 + rng() % std::min<int>(
                                                     12, (int)s.size() - 1);
                            t.resize(t.size() - nd);
                            auto z = eval(t, n, K);
                            std::string desc =
                                "random-code K=" + std::to_string(K) +
                                " d=" + std::to_string(d) +
                                " R=" + std::to_string(t.size());
                            if (z.cPrime > globalCp) {
                                globalCp = z.cPrime;
                                bestCp = desc;
                                bestCpSet = t;
                                bestCpStat = z;
                            }
                            if (z.cCL > globalCcl) {
                                globalCcl = z.cCL;
                                bestCcl = desc;
                                bestCclSet = t;
                                bestCclStat = z;
                            }
                        }
                    return;
                }
                for (int v : {2, 3}) {
                    side[at] = v;
                    self(self, at + 1);
                }
            };
            gen(gen, 0);
        }
    std::printf("random deletion summary: max Cprime@2=%.6f (%s) q=%d num=%lld "
                "den=%lld D=%lld\n",
                globalCp, bestCp.c_str(), bestCpStat.qPrime, bestCpStat.cpNum,
                bestCpStat.cpDen, bestCpStat.delta);
    std::printf("Cprime witness words:");
    for (const auto &x : bestCpSet) {
        std::printf(" [");
        for (unsigned char c : x)
            std::printf("%u,", (unsigned)c);
        std::printf("]");
    }
    std::puts("");
    std::printf("random deletion max C_CL=%.6f (%s) q=%d 2L=%lld CLdrop=%lld "
                "D=%lld Cprime@2=%.6f num=%lld den=%lld\n",
                globalCcl, bestCcl.c_str(), bestCclStat.qCL, bestCclStat.clNum,
                bestCclStat.clDen, bestCclStat.delta, bestCclStat.cPrime,
                bestCclStat.cpNum, bestCclStat.cpDen);
    std::printf("C_CL witness words:");
    for (const auto &x : bestCclSet) {
        std::printf(" [");
        for (unsigned char c : x)
            std::printf("%u,", (unsigned)c);
        std::printf("]");
    }
    std::puts("");
}

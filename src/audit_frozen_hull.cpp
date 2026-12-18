// Exact frozen defect-collision hull of A(k*R, k) by canonical (restricted
// growth string) enumeration.
//
// For each defect d this computes collisionMax(k, R, d) = max cross_collisions
// over R-sets of A(kR,k) with defect d = R*k - sum_p |pi_p|, then reports
//   Dmax, Cmax, slopeThreshold(k,R) = least integer mu with
//     C_d <= Cmax + mu*(Dmax-d) for all feasible d < Dmax,
//   mu_diag = ceil((R^2-R-Cmax)/Dmax)   (chord to the diagonal point d = 0).
// slopeThreshold >= mu_diag is the Lean lemma slopeThreshold_diagonal_lower.
//
// Symmetry: the exact-mode canonicalizer quotients both alphabet relabeling
// and coordinate permutations. It anchors one vertex, assigns symbol labels
// by first appearance, and backtracks over the remaining vertex order with
// prefix pruning. Family-mode formulas do not use this finite enumerator.
// The enumerator holds at most MAXSYM = 128 symbols (7-bit keys), enough for
// every k <= 8, R <= 16 since k*R <= 128, and exits with status 2 at the first
// R that can need more.
//
// Components (k >= 3): two symbol-disjoint vertices differ in all k > 2
// coordinates, so they never collide, and roots of symbol-disjoint parts are
// disjoint.  Hence D and X are additive over symbol-connected components and
// the hull is the max-plus convolution of the connected hulls.  For k = 2 this
// fails (the diagonal set has X = R^2-R), so use --raw there.
//
// Usage:
//   audit_frozen_hull K RMAX [--raw]
//   audit_frozen_hull K RMAX --families
//   audit_frozen_hull 2 RMAX --k2-sanity
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iterator>
#include <numeric>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

constexpr int MAXK = 8;
constexpr int MAXR = 16;
constexpr int MAXSYM = 128; // k*R <= 8*16 symbols
constexpr int KEY_BITS = 7; // 7 bits per coordinate, 8*7 = 56 <= 64
using Vertex = std::array<std::uint8_t, MAXK>;
using Hull = std::vector<long>;

struct SetRec {
    int m = 0;
    std::array<Vertex, MAXR> vs{};
};

static std::uint64_t vertexKey(const Vertex &v, int k) {
    std::uint64_t x = 0;
    for (int i = 0; i < k; ++i)
        x = (x << KEY_BITS) | v[static_cast<std::size_t>(i)];
    return x;
}

// Complete canonical form under symbol relabeling and coordinate
// permutations.  We interface the symmetry by anchoring a vertex as
// (0,1,...,k-1), then backtracking over permutations of the remaining
// vertices in strictly increasing relabeled-key order.  Symbol labels are
// assigned on first appearance; pruning happens as soon as a prefix key
// exceeds the current best prefix.
class Canonicalizer {
  public:
    int k = 0;
    const SetRec *src = nullptr;

    std::array<int, MAXK> perm{};
    std::array<std::int8_t, MAXSYM> symMap{};
    std::array<Vertex, MAXR> curVerts{};
    std::array<Vertex, MAXR> bestVerts{};
    std::array<std::uint64_t, MAXR> curKeys{};
    std::array<std::uint64_t, MAXR> bestKeys{};
    bool hasBest = false;

    static bool lexLess(const std::array<std::uint64_t, MAXR> &a,
                        const std::array<std::uint64_t, MAXR> &b, int n) {
        for (int i = 0; i < n; ++i) {
            if (a[static_cast<std::size_t>(i)] !=
                b[static_cast<std::size_t>(i)])
                return a[static_cast<std::size_t>(i)] <
                       b[static_cast<std::size_t>(i)];
        }
        return false;
    }

    static int prefixCmp(const std::array<std::uint64_t, MAXR> &a,
                         const std::array<std::uint64_t, MAXR> &b, int n) {
        for (int i = 0; i < n; ++i) {
            if (a[static_cast<std::size_t>(i)] < b[static_cast<std::size_t>(i)])
                return -1;
            if (a[static_cast<std::size_t>(i)] > b[static_cast<std::size_t>(i)])
                return 1;
        }
        return 0;
    }

    void dfs(int depth, int m, std::uint32_t usedMask, int nextSym,
             std::uint64_t prevKey) {
        if (depth == m) {
            if (!hasBest || lexLess(curKeys, bestKeys, m)) {
                hasBest = true;
                bestKeys = curKeys;
                bestVerts = curVerts;
            }
            return;
        }
        for (int j = 0; j < m; ++j) {
            if ((usedMask & (1u << static_cast<unsigned>(j))) != 0)
                continue;
            auto nm = symMap;
            int next = nextSym;
            Vertex tv{};
            std::uint64_t key = 0;
            bool ok = true;
            for (int q = 0; q < k && q < MAXK; ++q) {
                const std::uint8_t c =
                    src->vs[static_cast<std::size_t>(j)]
                           [static_cast<std::size_t>(
                               perm[static_cast<std::size_t>(q)])];
                std::int8_t nc = nm[c];
                if (nc < 0) {
                    if (next >= MAXSYM) {
                        ok = false;
                        break;
                    }
                    nc = static_cast<std::int8_t>(next++);
                    nm[c] = nc;
                }
                tv[static_cast<std::size_t>(q)] = static_cast<std::uint8_t>(nc);
                key = (key << KEY_BITS) | static_cast<std::uint64_t>(nc);
            }
            if (!ok || key <= prevKey)
                continue;
            if (hasBest) {
                const int pc = prefixCmp(curKeys, bestKeys, depth);
                if (pc > 0)
                    continue;
                if (pc == 0 && key > bestKeys[static_cast<std::size_t>(depth)])
                    continue;
            }
            auto oldMap = symMap;
            symMap = nm;
            curVerts[static_cast<std::size_t>(depth)] = tv;
            curKeys[static_cast<std::size_t>(depth)] = key;
            dfs(depth + 1, m, usedMask | (1u << static_cast<unsigned>(j)), next,
                key);
            symMap = oldMap;
        }
    }

    struct Key {
        int len = 0;
        std::array<std::uint64_t, MAXR> keys{};
        bool operator==(const Key &o) const {
            if (len != o.len)
                return false;
            for (int i = 0; i < len; ++i) {
                if (keys[static_cast<std::size_t>(i)] !=
                    o.keys[static_cast<std::size_t>(i)])
                    return false;
            }
            return true;
        }
    };

    Key run(const SetRec &set, SetRec &out) {
        src = &set;
        const int m = set.m;
        hasBest = false;
        std::array<int, MAXK> p{};
        for (int i = 0; i < k; ++i)
            p[static_cast<std::size_t>(i)] = i;
        do {
            perm = p;
            for (int i0 = 0; i0 < m; ++i0) {
                symMap.fill(-1);
                Vertex tv{};
                std::uint64_t key = 0;
                for (int q = 0; q < k && q < MAXK; ++q) {
                    const std::uint8_t c =
                        set.vs[static_cast<std::size_t>(i0)]
                              [static_cast<std::size_t>(
                                  perm[static_cast<std::size_t>(q)])];
                    symMap[c] = static_cast<std::int8_t>(q);
                    tv[static_cast<std::size_t>(q)] =
                        static_cast<std::uint8_t>(q);
                    key = (key << KEY_BITS) | static_cast<std::uint64_t>(q);
                }
                curVerts[0] = tv;
                curKeys[0] = key;
                if (hasBest && key > bestKeys[0])
                    continue;
                dfs(1, m, 1u << static_cast<unsigned>(i0), k, key);
            }
        } while (std::next_permutation(p.begin(), p.begin() + k));
        out.m = m;
        out.vs = bestVerts;
        Key result;
        result.len = m;
        result.keys = bestKeys;
        return result;
    }
};

struct CanonKeyHash {
    std::size_t operator()(const Canonicalizer::Key &key) const noexcept {
        std::uint64_t h = 1469598103934665603ULL;
        h ^= static_cast<std::uint64_t>(key.len);
        h *= 1099511628211ULL;
        for (int i = 0; i < key.len; ++i) {
            h ^= key.keys[static_cast<std::size_t>(i)] + 0x9e3779b97f4a7c15ULL +
                 (h << 6) + (h >> 2);
            h *= 1099511628211ULL;
        }
        return static_cast<std::size_t>(h);
    }
};

// Evaluate a canonical R-set and update the exact defect-collision hull.
void evaluateSet(const SetRec &set, int k, int R, std::vector<long> &best,
                 unsigned long long &leaves) {
    ++leaves;
    std::array<std::uint64_t, MAXR> vkeys{};
    for (int i = 0; i < set.m; ++i)
        vkeys[static_cast<std::size_t>(i)] =
            vertexKey(set.vs[static_cast<std::size_t>(i)], k);
    std::sort(vkeys.begin(), vkeys.begin() + set.m);
    int used = 0;
    for (int i = 0; i < set.m; ++i) {
        for (int p = 0; p < k; ++p) {
            used = std::max(
                used, static_cast<int>(set.vs[static_cast<std::size_t>(i)]
                                             [static_cast<std::size_t>(p)]) +
                          1);
        }
    }
    long roots = 0;
    std::vector<Vertex> rs;
    std::vector<std::uint64_t> wkeys;
    rs.reserve(static_cast<std::size_t>(set.m));
    wkeys.reserve(static_cast<std::size_t>(set.m) * k * 8);
    for (int p = 0; p < k; ++p) {
        rs.clear();
        for (int i = 0; i < set.m; ++i) {
            Vertex r{};
            int j = 0;
            for (int q = 0; q < k && q < MAXK; ++q) {
                if (q != p)
                    r[static_cast<std::size_t>(j++)] =
                        set.vs[static_cast<std::size_t>(i)]
                              [static_cast<std::size_t>(q)];
            }
            rs.push_back(r);
        }
        std::sort(rs.begin(), rs.end());
        rs.erase(std::unique(rs.begin(), rs.end()), rs.end());
        roots += static_cast<long>(rs.size());
        for (const Vertex &r : rs) {
            bool inr[MAXSYM] = {false};
            for (int j = 0; j < k - 1; ++j)
                inr[r[static_cast<std::size_t>(j)]] = true;
            for (int s = 0; s < used; ++s) {
                if (inr[s])
                    continue;
                Vertex w{};
                int j = 0;
                for (int q = 0; q < k && q < MAXK; ++q) {
                    w[static_cast<std::size_t>(q)] =
                        (q == p) ? static_cast<std::uint8_t>(s)
                                 : r[static_cast<std::size_t>(j++)];
                }
                const std::uint64_t wk = vertexKey(w, k);
                if (std::binary_search(vkeys.begin(), vkeys.begin() + set.m,
                                       wk))
                    continue;
                wkeys.push_back(wk);
            }
        }
    }
    std::sort(wkeys.begin(), wkeys.end());
    long x = 0;
    for (std::size_t i = 1; i < wkeys.size(); ++i) {
        if (wkeys[i] == wkeys[i - 1])
            ++x;
    }
    const long d = static_cast<long>(R) * k - roots;
    if (static_cast<std::size_t>(d) >= best.size())
        best.resize(static_cast<std::size_t>(d) + 1, -1);
    if (best[static_cast<std::size_t>(d)] < x)
        best[static_cast<std::size_t>(d)] = x;
}

// Level-by-level orderly generation of R-sets up to S_symbols x S_k.
Hull classHull(int k, int R, bool connected, unsigned long long *classesOut) {
    if (R > MAXR) {
        std::fprintf(stderr, "R exceeds static canonical limit %d\n", MAXR);
        std::exit(2);
    }
    // Path-like sets reach this many symbols; beyond MAXSYM they would be
    // dropped (and vertexKey's 7-bit fields would collide).
    const int symbols = connected ? k + (R - 1) * (k - 1) : R * k;
    if (symbols > MAXSYM) {
        std::fprintf(stderr, "k=%d R=%d needs up to %d symbols, limit is %d\n",
                     k, R, symbols, MAXSYM);
        std::exit(2);
    }
    std::unordered_map<Canonicalizer::Key, SetRec, CanonKeyHash> level;
    Canonicalizer canon;
    canon.k = k;
    SetRec first;
    first.m = 1;
    for (int i = 0; i < k; ++i)
        first.vs[0][static_cast<std::size_t>(i)] = static_cast<std::uint8_t>(i);
    {
        SetRec c;
        auto key = canon.run(first, c);
        level.emplace(key, c);
    }
    for (int m = 1; m < R; ++m) {
        std::unordered_map<Canonicalizer::Key, SetRec, CanonKeyHash> nextLevel;
        for (const auto &entry : level) {
            const SetRec &set = entry.second;
            int used = 0;
            for (int i = 0; i < set.m; ++i) {
                for (int p = 0; p < k; ++p) {
                    used = std::max(
                        used, static_cast<int>(set.vs[static_cast<std::size_t>(
                                  i)][static_cast<std::size_t>(p)]) +
                                  1);
                }
            }
            std::array<std::uint64_t, MAXR> have{};
            for (int i = 0; i < set.m; ++i)
                have[static_cast<std::size_t>(i)] =
                    vertexKey(set.vs[static_cast<std::size_t>(i)], k);
            std::sort(have.begin(), have.begin() + set.m);
            struct Rec {
                int k, used;
                bool connected;
                const std::array<std::uint64_t, MAXR> &have;
                int haveLen;
                const SetRec &set;
                Canonicalizer &canon;
                std::unordered_map<Canonicalizer::Key, SetRec, CanonKeyHash>
                    &out;
                Rec(int k_, int used_, bool connected_,
                    const std::array<std::uint64_t, MAXR> &have_, int haveLen_,
                    const SetRec &set_, Canonicalizer &canon_,
                    std::unordered_map<Canonicalizer::Key, SetRec, CanonKeyHash>
                        &out_)
                    : k(k_), used(used_), connected(connected_), have(have_),
                      haveLen(haveLen_), set(set_), canon(canon_), out(out_) {}
                void go(int pos, int oldCount, int fresh, Vertex &tt) {
                    if (pos == k) {
                        if (connected && oldCount == 0)
                            return;
                        if (used + fresh > MAXSYM)
                            return;
                        const std::uint64_t tk = vertexKey(tt, k);
                        if (std::binary_search(have.begin(),
                                               have.begin() + haveLen, tk))
                            return;
                        SetRec ns = set;
                        ns.vs[static_cast<std::size_t>(ns.m++)] = tt;
                        SetRec canonicalSet;
                        auto keys = canon.run(ns, canonicalSet);
                        out.emplace(std::move(keys), std::move(canonicalSet));
                        return;
                    }
                    for (int c = 0; c < used; ++c) {
                        bool dup = false;
                        for (int q = 0; q < pos; ++q)
                            dup = dup || tt[static_cast<std::size_t>(q)] ==
                                             static_cast<std::uint8_t>(c);
                        if (dup)
                            continue;
                        tt[static_cast<std::size_t>(pos)] =
                            static_cast<std::uint8_t>(c);
                        go(pos + 1, oldCount + 1, fresh, tt);
                    }
                    tt[static_cast<std::size_t>(pos)] =
                        static_cast<std::uint8_t>(used + fresh);
                    go(pos + 1, oldCount, fresh + 1, tt);
                }
            } rec{k, used, connected, have, set.m, set, canon, nextLevel};
            Vertex t{};
            rec.go(0, 0, 0, t);
        }
        level = std::move(nextLevel);
    }
    if (classesOut != nullptr)
        *classesOut += level.size();
    std::vector<long> best;
    unsigned long long leaves = 0;
    for (const auto &entry : level)
        evaluateSet(entry.second, k, R, best, leaves);
    return best;
}

Hull convolve(const Hull &a, const Hull &b) {
    Hull out(a.size() + b.size() - 1, -1);
    for (std::size_t i = 0; i < a.size(); ++i) {
        if (a[i] < 0)
            continue;
        for (std::size_t j = 0; j < b.size(); ++j) {
            if (b[j] < 0)
                continue;
            out[i + j] = std::max(out[i + j], a[i] + b[j]);
        }
    }
    return out;
}

long ceilDiv(long a, long b) {
    return (a <= 0 || b <= 0) ? 0 : (a + b - 1) / b;
}

struct Point {
    long d;
    long x;
};

struct Family {
    std::string name;
    std::vector<Point> points;
};

long cubeDefect(long d) {
    if (d <= 0)
        return 0;
    const long q = 1L << d;
    return d * (q / 2);
}

int bitLength(long x) {
    int b = 0;
    while (x > 0) {
        ++b;
        x >>= 1;
    }
    return b;
}

long cumulativePopcount(int R) {
    long e = 0;
    for (int i = 0; i < R; ++i) {
        unsigned x = static_cast<unsigned>(i);
        while (x != 0) {
            e += static_cast<long>(x & 1U);
            x >>= 1U;
        }
    }
    return e;
}

// X(HB_R) = R-1 + sum_{1<=x<R} bit_length(x) - 2 E(R).
long hammingBallCollisions(int R) {
    long total = static_cast<long>(R) - 1;
    for (int x = 1; x < R; ++x)
        total += bitLength(x);
    return total - 2 * cumulativePopcount(R);
}

unsigned bitCount(unsigned x) {
    return static_cast<unsigned>(__builtin_popcount(x));
}

Point cubeMaskProfile(int d, const std::vector<unsigned> &set) {
    std::vector<unsigned> members = set;
    std::sort(members.begin(), members.end());
    long roots = 0;
    std::unordered_map<unsigned, long> boundaryMultiplicity;
    for (int p = 0; p < d; ++p) {
        std::vector<unsigned> projections;
        projections.reserve(set.size());
        std::transform(set.begin(), set.end(), std::back_inserter(projections),
                       [&](unsigned v) { return v & ~(1u << p); });
        std::sort(projections.begin(), projections.end());
        projections.erase(std::unique(projections.begin(), projections.end()),
                          projections.end());
        roots += static_cast<long>(projections.size());
        std::vector<unsigned> boundary;
        for (unsigned v : set) {
            const unsigned w = v ^ (1u << p);
            if (!std::binary_search(members.begin(), members.end(), w))
                boundary.push_back(w);
        }
        std::sort(boundary.begin(), boundary.end());
        boundary.erase(std::unique(boundary.begin(), boundary.end()),
                       boundary.end());
        for (unsigned w : boundary)
            ++boundaryMultiplicity[w];
    }
    long x = std::accumulate(
        boundaryMultiplicity.begin(), boundaryMultiplicity.end(), 0L,
        [](long acc, const auto &entry) { return acc + entry.second - 1; });
    return {static_cast<long>(d) * static_cast<long>(set.size()) - roots, x};
}

// Exact profile of the lexicographically first R vertices of a product box
// with pairwise-disjoint symbol pools of sizes `sides[0],...,sides[k-1]`.
// External neighbors that use a symbol outside its coordinate pool have
// boundary multiplicity one, so only within-product replacements can create
// cross-collisions; those are computed exactly below.
Point mixedBoxInitialProfile(const std::vector<int> &sides, int R) {
    const int k = static_cast<int>(sides.size());
    if (k <= 0 || k > MAXK)
        return {-1, -1};
    std::array<int, MAXK> off{};
    int nsym = 0;
    for (int p = 0; p < k; ++p) {
        if (sides[static_cast<std::size_t>(p)] <= 0)
            return {-1, -1};
        off[static_cast<std::size_t>(p)] = nsym;
        nsym += sides[static_cast<std::size_t>(p)];
    }
    if (nsym > MAXSYM)
        return {-1, -1};
    std::vector<std::array<unsigned char, MAXK>> verts;
    verts.reserve(static_cast<std::size_t>(R));
    std::array<unsigned char, MAXK> cur{};
    auto dfs = [&](auto &&self, int pos) -> void {
        if (static_cast<int>(verts.size()) >= R)
            return;
        if (pos == k) {
            verts.push_back(cur);
            return;
        }
        const int p = pos;
        const int side = sides[static_cast<std::size_t>(p)];
        for (int a = 0; a < side && static_cast<int>(verts.size()) < R; ++a) {
            cur[static_cast<std::size_t>(p)] = static_cast<unsigned char>(
                off[static_cast<std::size_t>(p)] + a);
            self(self, pos + 1);
        }
    };
    dfs(dfs, 0);
    if (static_cast<int>(verts.size()) != R)
        return {-1, -1};
    auto encode = [&](const std::array<unsigned char, MAXK> &v) {
        std::uint64_t key = 0;
        for (int p = 0; p < k; ++p)
            key |= static_cast<std::uint64_t>(v[static_cast<std::size_t>(p)])
                   << (KEY_BITS * p);
        return key;
    };
    std::unordered_set<std::uint64_t> members;
    members.reserve(verts.size() * 2);
    std::transform(verts.begin(), verts.end(),
                   std::inserter(members, members.end()), encode);
    long roots = 0;
    for (int p = 0; p < k; ++p) {
        std::unordered_set<std::uint64_t> proj;
        proj.reserve(verts.size() * 2);
        for (const auto &v : verts) {
            std::uint64_t key = 0;
            for (int q = 0; q < k; ++q) {
                if (q == p)
                    continue;
                key = (key << KEY_BITS) | static_cast<std::uint64_t>(
                                              v[static_cast<std::size_t>(q)]);
            }
            proj.insert(key);
        }
        roots += static_cast<long>(proj.size());
    }
    std::unordered_map<std::uint64_t, unsigned> bmult;
    for (const auto &v : verts) {
        const std::uint64_t key = encode(v);
        for (int p = 0; p < k; ++p) {
            const int side = sides[static_cast<std::size_t>(p)];
            const int curDigit =
                static_cast<int>(v[static_cast<std::size_t>(p)]) -
                off[static_cast<std::size_t>(p)];
            for (int a = 0; a < side; ++a) {
                if (a == curDigit)
                    continue;
                const std::uint64_t sym = static_cast<std::uint64_t>(
                    off[static_cast<std::size_t>(p)] + a);
                const std::uint64_t mask =
                    ~(static_cast<std::uint64_t>((1u << KEY_BITS) - 1u)
                      << (KEY_BITS * p));
                const std::uint64_t wkey =
                    (key & mask) | (sym << (KEY_BITS * p));
                if (members.find(wkey) == members.end())
                    bmult[wkey] |= (1U << p);
            }
        }
    }
    long x = std::accumulate(
        bmult.begin(), bmult.end(), 0L, [](long acc, const auto &kv) {
            const int m = __builtin_popcount(kv.second);
            return acc + (m > 1 ? static_cast<long>(m - 1) : 0L);
        });
    const long d = static_cast<long>(R) * k - roots;
    return {d, x};
}

// Family profiles below use explicit formulas for D and X; each formula is
// documented at its construction site. All comparisons are exact integers.
std::vector<Family> targetedFamilies(int k, int R) {
    std::vector<Family> out;
    const long rl = static_cast<long>(R);

    // F1: disjoint-petal partial stars S(a_1,...,a_k), fresh symbols across
    // all petals. D=R-1 and X=sum_{p<q} a_p a_q, maximized by balanced parts.
    if (R >= 1) {
        const long petals = rl - 1;
        const long b = petals / k;
        const long rem = petals % k;
        const long sumSq = (k - rem) * b * b + rem * (b + 1) * (b + 1);
        out.push_back(
            {"partial_star", {{rl - 1, (petals * petals - sumSq) / 2}}});
    }

    // F2: coordinatewise product boxes with side lengths >= 1 and product R.
    // Such boxes have D=R*k-sum_i R/a_i and X=0.
    Family boxes{"product_boxes", {}};
    std::vector<long> sides;
    auto genBoxes = [&](auto &&self, long rem, int slots,
                        long minSide) -> void {
        if (slots == 1) {
            if (rem < minSide)
                return;
            sides.push_back(rem);
            long roots =
                std::accumulate(sides.begin(), sides.end(), 0L,
                                [&](long acc, long a) { return acc + rl / a; });
            roots += static_cast<long>(k - sides.size()) * rl;
            boxes.points.push_back({rl * k - roots, 0});
            sides.pop_back();
            return;
        }
        for (long a = minSide; a <= rem; ++a) {
            if (rem % a != 0)
                continue;
            sides.push_back(a);
            self(self, rem / a, slots - 1, a);
            sides.pop_back();
        }
    };
    genBoxes(genBoxes, rl, k, 1);
    if (!boxes.points.empty())
        out.push_back(std::move(boxes));

    // F2b: lex initial segments of mixed product boxes with near-balanced
    // side lengths around R^(1/k).  These target volumes above 2^k where
    // exact-factor boxes and binary near-box punctures are too sparse (for
    // example the punctured (3,2,2,2) box at k=4, R=23).
    if (k >= 3 && R > (1 << k) && k <= MAXK) {
        Family mixed{"mixed_box_initial_segments", {}};
        auto powCapped = [&](int base, long cap) {
            long p = 1;
            for (int i = 0; i < k; ++i) {
                if (p > cap / base)
                    return cap + 1;
                p *= base;
            }
            return p;
        };
        int root = 1;
        while (powCapped(root + 1, rl) <= rl)
            ++root;
        std::vector<int> vals;
        for (int a = root; a <= root + 2; ++a)
            if (a >= 1)
                vals.push_back(a);
        const long cap = rl + rl / 3 + 4;
        std::vector<int> mixedSides;
        std::vector<std::pair<long, std::vector<int>>> seen;
        auto genMixed = [&](auto &&self, int slots, long prod, int minIdx,
                            std::vector<int> &curSides) -> void {
            if (prod > cap)
                return;
            if (slots == 0) {
                if (prod < rl)
                    return;
                if (std::any_of(seen.begin(), seen.end(), [&](const auto &pr) {
                        return pr.first == prod && pr.second == curSides;
                    }))
                    return;
                seen.push_back({prod, curSides});
                // Slice the largest side outermost: the mixed box is then
                // built as nested full binary sub-boxes, maximizing the
                // initial-segment defect.  `genMixed` produces nondecreasing
                // side tuples, so reverse it here.
                std::vector<int> outerFirst(curSides.rbegin(), curSides.rend());
                Point pt = mixedBoxInitialProfile(outerFirst, R);
                if (pt.d >= 0)
                    mixed.points.push_back(pt);
                return;
            }
            if (prod >
                cap / std::max(1, vals[static_cast<std::size_t>(minIdx)]))
                return;
            for (int i = minIdx; i < static_cast<int>(vals.size()); ++i) {
                const int a = vals[static_cast<std::size_t>(i)];
                if (prod > cap / a)
                    continue;
                curSides.push_back(a);
                self(self, slots - 1, prod * a, i, curSides);
                curSides.pop_back();
            }
        };
        genMixed(genMixed, k, 1, 0, mixedSides);
        if (!mixed.points.empty())
            out.push_back(std::move(mixed));
    }

    // F3a: Q_r x S_diag(t), with Q_r the full binary r-cube. If q=2^r,
    // R=q*t, D=t*E(q), X=q*t(t-1).
    Family boxDiag{"cube_diagonal_products", {}};
    for (int r = 0; r + 2 <= k && r < 31; ++r) {
        const long q = 1L << r;
        if (rl % q != 0)
            continue;
        const long t = rl / q;
        if (t < 1)
            continue;
        boxDiag.points.push_back({t * cubeDefect(r), q * t * (t - 1)});
    }
    if (!boxDiag.points.empty())
        out.push_back(std::move(boxDiag));

    // F3b: (2-D k=2 component) x Q_s. For m=R/2^s, enumerate k=2
    // projection sizes p1,p2 with p1*p2>=m: D0=2m-p1-p2, X0=p1*p2-m.
    // The product has D=2^s D0 + m E(2^s), X=2^s X0.
    Family box2D{"2d_box_times_cube", {}};
    for (int s = 0; s + 2 <= k && s < 31; ++s) {
        const long q = 1L << s;
        if (rl % q != 0)
            continue;
        const long m = rl / q;
        for (long p1 = 1; p1 <= m; ++p1) {
            for (long p2 = p1; p2 <= m; ++p2) {
                if (p1 * p2 < m)
                    continue;
                const long d0 = 2 * m - p1 - p2;
                const long x0 = p1 * p2 - m;
                box2D.points.push_back({q * d0 + m * cubeDefect(s), q * x0});
            }
        }
    }
    if (!box2D.points.empty())
        out.push_back(std::move(box2D));

    // F3c: initial-segment binary Hamming ball HB_R (R<=2^k). For this
    // binary-order segment D=E(R) and X=R-1+sum bl(x)-2E(R).
    if (R >= 1 && bitLength(static_cast<long>(R) - 1) <= k) {
        out.push_back({"hamming_ball",
                       {{cumulativePopcount(R), hammingBallCollisions(R)}}});
    }

    // F3d: exact near-box punctures Q_d \ B_r(1^d), computed from the cube
    // boundary incidences rather than inferred from a complement formula.
    Family punctures{"near_box_punctures", {}};
    for (int d = 1; d <= k && d < 16; ++d) {
        const unsigned cubeSize = 1u << d;
        for (int radius = 0; radius < d; ++radius) {
            std::vector<unsigned> set;
            for (unsigned v = 0; v < cubeSize; ++v) {
                if (bitCount(v ^ (cubeSize - 1u)) >
                    static_cast<unsigned>(radius))
                    set.push_back(v);
            }
            if (static_cast<int>(set.size()) == R)
                punctures.points.push_back(cubeMaskProfile(d, set));
        }
    }
    if (!punctures.points.empty())
        out.push_back(std::move(punctures));

    // F4: disjoint-symbol union Q_d ⊔ S_diag(t), k>=3. Defect and
    // collisions add across symbol-disjoint components.
    if (k >= 3) {
        Family unions{"cube_diagonal_unions", {}};
        for (int d = 0; d <= k && d < 31; ++d) {
            const long q = 1L << d;
            if (q >= rl)
                continue;
            const long t = rl - q;
            unions.points.push_back({cubeDefect(d), t * (t - 1)});
        }
        if (!unions.points.empty())
            out.push_back(std::move(unions));

        // F5: anchored box-diagonal hybrids. Take HB_{r0} (r0=R-t>=4) and add
        // t diagonal vertices (x_i,y_i,tail) using fresh x_i,y_i on coords 0,1
        // and the fixed tail c_2,... of the 2x2 face of HB_{r0}. All k roots
        // of each new vertex are fresh, so D stays E(r0); each diagonal vertex
        // adds +4 collisions against the 2x2 face, giving X(HB_{r0})+t(t+3).
        Family anchored{"anchored_hybrids", {}};
        Family disjoint{"disjoint_hb_diagonal", {}};
        for (int t = 1; t <= R - 4; ++t) {
            const int r0 = R - t;
            if (bitLength(static_cast<long>(r0) - 1) > k)
                continue;
            const long d0 = cumulativePopcount(r0);
            const long x0 = hammingBallCollisions(r0);
            anchored.points.push_back({d0, x0 + t * (t + 3L)});
            disjoint.points.push_back({d0, x0 + t * (t - 1L)});
        }
        if (!anchored.points.empty()) {
            out.push_back(std::move(anchored));
            out.push_back(std::move(disjoint));
        }
    }
    return out;
}

struct ExactTop {
    int k, R;
    long dmax, cmax;
};
const ExactTop EXACT_TOPS[] = {
    {2, 2, 1, 0}, {2, 3, 2, 1}, {2, 4, 4, 0}, {2, 5, 5, 1}, {2, 6, 7, 0},
    {2, 7, 8, 2}, {3, 2, 1, 0}, {3, 3, 2, 1}, {3, 4, 4, 0}, {3, 5, 5, 2},
    {4, 2, 1, 0}, {4, 3, 2, 1}, {4, 4, 4, 0}, {5, 2, 1, 0}, {5, 3, 2, 1},
};

void printFamilySweep(int k, int rmax) {
    std::printf(
        "# targeted families, k=%d; known top is max over family points, "
        "diagonal point, and exact top points where known\n",
        k);
    std::printf("# R family Dmax Cmax mu_family mu_diag_family points\n");
    long cases = 0;
    long trustedCases = 0;
    long protrusions = 0;
    long untrustedAbove = 0;
    long rationalAbove = 0;
    for (int R = 2; R <= rmax; ++R) {
        std::vector<Family> families = targetedFamilies(k, R);
        std::vector<Point> global;
        const long diagX = static_cast<long>(R) * (R - 1L);
        global.push_back({0, diagX});
        for (const Family &f : families)
            global.insert(global.end(), f.points.begin(), f.points.end());
        for (const ExactTop &e : EXACT_TOPS) {
            if (e.k == k && e.R == R)
                global.push_back({e.dmax, e.cmax});
        }
        long gd = 0;
        long gx = diagX;
        for (const Point &p : global) {
            if (p.d > gd || (p.d == gd && p.x > gx)) {
                gd = p.d;
                gx = p.x;
            }
        }
        // `E_seq R` is a universal upper bound on defect; any realized point
        // attaining it certifies the exact top defect even when R > 2^k.
        const bool topDefectKnown = gd > 0 && gd == cumulativePopcount(R);
        const long gdiagNum = diagX - gx;
        const long gdiagDen = gd;
        for (const Family &f : families) {
            if (f.points.empty())
                continue;
            long fd = 0;
            long fx = -1;
            for (const Point &p : f.points) {
                if (p.d > fd || (p.d == fd && p.x > fx)) {
                    fd = p.d;
                    fx = p.x;
                }
            }
            long fmu = 0;
            for (const Point &p : f.points)
                if (p.d < fd)
                    fmu = std::max(fmu, ceilDiv(p.x - fx, fd - p.d));
            const long fdiag = fd > 0 ? ceilDiv(diagX - fx, fd) : 0;
            std::printf("%d %s %ld %ld %ld %ld %zu\n", R, f.name.c_str(), fd,
                        fx, fmu, fdiag, f.points.size());
            for (const Point &p : f.points) {
                if (p.d >= gd || gd == 0)
                    continue;
                const long num = p.x - gx;
                const long den = gd - p.d;
                const bool isRationalAbove = num * gdiagDen > gdiagNum * den;
                if (isRationalAbove) {
                    ++rationalAbove;
                    std::printf("RATIONAL_ABOVE R=%d family=%s point=(%ld,%ld) "
                                "known_top=(%ld,%ld) secant=%ld/%ld "
                                "diagonal=%ld/%ld%s\n",
                                R, f.name.c_str(), p.d, p.x, gd, gx, num, den,
                                gdiagNum, gdiagDen,
                                topDefectKnown ? " [Dmax=E(R)]"
                                               : " [top candidate only]");
                }
                const long candMu = ceilDiv(num, den);
                const long diagMu = ceilDiv(gdiagNum, gdiagDen);
                if (candMu > diagMu) {
                    if (topDefectKnown)
                        ++protrusions;
                    else
                        ++untrustedAbove;
                    std::printf("ABOVE R=%d family=%s point=(%ld,%ld) "
                                "known_top=(%ld,%ld) secant=%ld/%ld "
                                "ceil=%ld diagonal_ceil=%ld%s\n",
                                R, f.name.c_str(), p.d, p.x, gd, gx, num, den,
                                candMu, diagMu,
                                topDefectKnown ? " [Dmax=E(R)]"
                                               : " [top candidate only]");
                }
            }
        }
        if (gd > 0) {
            ++cases;
            if (topDefectKnown)
                ++trustedCases;
        }
    }
    std::printf("# families: %ld R-cases (%ld with known top D=E(R)); "
                "%ld integer-slope protrusions with known D=E(R); "
                "%ld integer-slope protrusions with other known tops; "
                "%ld points strictly above the rational chord\n",
                cases, trustedCases, protrusions, untrustedAbove,
                rationalAbove);
}

void runK2Sanity(int rmax) {
    long violations = 0;
    long strictInterior = 0;
    long checked = 0;
    std::printf("# R Dmax Cmax slopeThreshold mu_diag argmax_d max_secant "
                "diag_secant\n");
    for (int R = 2; R <= rmax; ++R) {
        const long rr = static_cast<long>(R) * R - R;
        // Enumerate projection sums s=p+q. The best product is floor(s^2/4);
        // it is feasible exactly when that product is at least R.
        std::vector<long> h(static_cast<std::size_t>(2 * R + 1), -1);
        for (long s = 2; s <= 2L * R; ++s) {
            const long prod = (s / 2) * (s - s / 2);
            if (prod < R)
                continue;
            const long d = 2L * R - s;
            h[static_cast<std::size_t>(d)] = prod - R;
        }
        long dmax = 0;
        for (std::size_t d = 0; d < h.size(); ++d)
            if (h[d] >= 0)
                dmax = static_cast<long>(d);
        const long cmax = h[static_cast<std::size_t>(dmax)];
        long mu = 0;
        long argd = 0;
        long maxNum = 0;
        long maxDen = 1;
        for (long d = 0; d < dmax; ++d) {
            if (h[static_cast<std::size_t>(d)] < 0)
                continue;
            const long num = h[static_cast<std::size_t>(d)] - cmax;
            const long den = dmax - d;
            const long need = ceilDiv(num, den);
            if (need > mu) {
                mu = need;
                argd = d;
            }
            if (num * maxDen > maxNum * den) {
                maxNum = num;
                maxDen = den;
            }
        }
        const long mud = ceilDiv(rr - cmax, dmax);
        ++checked;
        std::printf("K2 %d %ld %ld %ld %ld %ld %ld/%ld %ld/%ld\n", R, dmax,
                    cmax, mu, mud, argd, maxNum, maxDen, rr - cmax, dmax);
        const long diagNum = rr - cmax;
        for (long d = 0; d < dmax; ++d) {
            if (h[static_cast<std::size_t>(d)] < 0)
                continue;
            const long num = h[static_cast<std::size_t>(d)] - cmax;
            const long den = dmax - d;
            if (num * dmax > diagNum * den) {
                ++strictInterior;
                std::printf("K2_ABOVE_DIAGONAL R=%d point=(%ld,%ld) "
                            "top=(%ld,%ld) secant=%ld/%ld diagonal=%ld/%ld\n",
                            R, d, h[static_cast<std::size_t>(d)], dmax, cmax,
                            num, den, diagNum, dmax);
            }
        }
        if (mu != mud) {
            ++violations;
            std::printf("K2_COUNTEREXAMPLE R=%d Dmax=%ld Cmax=%ld mu=%ld "
                        "mu_diag=%ld argd=%ld C_d=%ld\n",
                        R, dmax, cmax, mu, mud, argd,
                        h[static_cast<std::size_t>(argd)]);
        }
    }
    std::printf("K2_SANITY R=2..%d checked=%ld strict_interior_above=%ld "
                "ceil_threshold_mismatches=%ld\n",
                rmax, checked, strictInterior, violations);
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 3) {
        std::fprintf(stderr,
                     "usage: %s K RMAX [--raw|--families]\n"
                     "       %s 2 RMAX --k2-sanity\n",
                     argv[0], argv[0]);
        return 2;
    }
    const int k = std::atoi(argv[1]);
    const int rmax = std::atoi(argv[2]);
    const char *mode = argc > 3 ? argv[3] : "";
    const bool raw = std::strcmp(mode, "--raw") == 0;
    const bool families = std::strcmp(mode, "--families") == 0;
    const bool k2sanity = std::strcmp(mode, "--k2-sanity") == 0;
    if (k2sanity) {
        if (k != 2 || rmax < 2)
            return 2;
        runK2Sanity(rmax);
        return 0;
    }
    if (families) {
        if (k < 2 || k > 30 || rmax < 1)
            return 2;
        printFamilySweep(k, rmax);
        return 0;
    }
    if (k < 2 || k > MAXK || rmax < 1)
        return 2;
    if (!raw && k == 2) {
        std::fprintf(stderr, "k=2 needs --raw (component additivity fails)\n");
        return 2;
    }

    std::vector<Hull> conn(static_cast<std::size_t>(rmax) + 1);
    std::vector<Hull> full(static_cast<std::size_t>(rmax) + 1);
    full[0] = Hull{0};
    std::printf("# k=%d  mode=%s\n", k, raw ? "raw" : "components");
    std::printf("# R Dmax Cmax slopeThreshold mu_diag leaves\n");
    for (int R = 1; R <= rmax; ++R) {
        unsigned long long leaves = 0;
        if (raw) {
            full[static_cast<std::size_t>(R)] = classHull(k, R, false, &leaves);
        } else {
            conn[static_cast<std::size_t>(R)] = classHull(k, R, true, &leaves);
            Hull best = conn[static_cast<std::size_t>(R)];
            for (int c = 1; c < R; ++c) {
                const Hull cand =
                    convolve(conn[static_cast<std::size_t>(c)],
                             full[static_cast<std::size_t>(R - c)]);
                if (cand.size() > best.size())
                    best.resize(cand.size(), -1);
                for (std::size_t i = 0; i < cand.size(); ++i)
                    best[i] = std::max(best[i], cand[i]);
            }
            full[static_cast<std::size_t>(R)] = best;
        }
        const Hull &h = full[static_cast<std::size_t>(R)];
        long dmax = 0;
        for (std::size_t d = 0; d < h.size(); ++d) {
            if (h[d] >= 0)
                dmax = static_cast<long>(d);
        }
        const long cmax = h[static_cast<std::size_t>(dmax)];
        long mu = 0;
        std::size_t argmu = 0;
        for (long d = 0; d < dmax; ++d) {
            if (h[static_cast<std::size_t>(d)] < 0)
                continue;
            const long need =
                ceilDiv(h[static_cast<std::size_t>(d)] - cmax, dmax - d);
            if (need > mu) {
                mu = need;
                argmu = static_cast<std::size_t>(d);
            }
        }
        const long rr = static_cast<long>(R) * R - R;
        const long mudiag = dmax > 0 ? ceilDiv(rr - cmax, dmax) : 0;
        const bool diagOk = h[0] == rr || R == 1;
        std::printf("%d %ld %ld %ld %ld %llu%s%s\n", R, dmax, cmax, mu, mudiag,
                    leaves, diagOk ? "" : "  !! C_0 != R^2-R",
                    mu > mudiag ? "  (interior vertex above diag chord)" : "");
        if (mu > mudiag)
            std::printf("#   argmax d=%zu C_d=%ld\n", argmu, h[argmu]);
        std::fflush(stdout);
    }
    return 0;
}

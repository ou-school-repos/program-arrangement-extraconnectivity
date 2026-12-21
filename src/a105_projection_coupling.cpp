// Exact scalar audit of the projection-adjacency coupling for the six
// A(10,5), R=26 slice states left by the current frequency/absorption bounds.
//
// For a largest projection slice Q0 of size a and pool P of size a+x, let d
// be its maximum internal degree.  If x>0, choose an extra pool word and let
// e be its degree into Q0.  The rooted-layer table bounds |d Q0| from d/e;
// at most x of that boundary lies in the extra pool points.
// A size-two secondary slice has |d Qi| >= 34, and at most 2*max(d,e)+x of
// that boundary can be absorbed by P.  This gives a coupled bound which is
// stronger than independently minimizing the slice profiles.
//
// The (16,10), P=16 state is reported separately: the elementary cap on
// absorbed boundary is only |Q0\\Q1|=6, leaving a four-point gap.  The repo's
// A105SliceClosureResearch.slice_state_16_10_P16_ge_298 theorem closes it by
// a box/non-box split; the finite box enumeration below is an independent
// check of the box branch.

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <vector>

namespace {
constexpr int kDegree = 20;
constexpr int kSliceCoefficient = 6;
constexpr int kTarget = 298;

constexpr std::array<int, 27> kO3 = {0,  10, 20, 27, 30, 31, 33, 35, 36,
                                     36, 37, 37, 37, 37, 37, 37, 37, 36,
                                     36, 36, 35, 35, 34, 34, 33, 33, 32};

int choose2(int x) { return x * (x - 1) / 2; }

int balancedPairs(int rows, int total) {
    const int q = total / rows;
    const int r = total % rows;
    return r * choose2(q + 1) + (rows - r) * choose2(q);
}

int bMin(int degree) {
    // A neighbor of the root has only 15 vertices in its distance-two
    // layer: 20 total neighbors minus the root and its four line-mates.
    return degree * 15 - choose2(degree) + balancedPairs(4, degree) +
           balancedPairs(5, degree);
}

// Rooted layer lower bound for a set of size `size` in A(9,4).  `inside`
// distinguishes a root in the set from a root outside it.
int rootedLayer(int size, int rootDegree, bool inside,
                int t3Cap = std::numeric_limits<int>::max()) {
    const int remaining = inside ? size - 1 - rootDegree : size - rootDegree;
    if (remaining < 0 || remaining >= static_cast<int>(kO3.size()))
        return -1;
    const int firstLayer =
        inside ? kDegree - rootDegree : (rootDegree > 0 ? 1 : 0);
    int best = std::numeric_limits<int>::max();
    for (int t2 = 0; t2 <= remaining; ++t2) {
        const int t3 = remaining - t2;
        if (t3 > t3Cap)
            continue;
        const int shadow = std::max(0, 10 * t2 - choose2(t2) - t3);
        best = std::min(best, firstLayer + std::max(0, bMin(rootDegree) - t2) +
                                  std::max(shadow, kO3[t3]));
    }
    return best;
}

int profileFloor(int size) {
    switch (size) {
    case 16:
        return 128;
    case 18:
        return 141;
    case 20:
        return 155;
    case 22:
        return 161;
    default:
        return 0;
    }
}

int rootBound(int size, int insideDegree, int outsideDegree, bool hasOutside) {
    int out =
        std::max(profileFloor(size), rootedLayer(size, insideDegree, true));
    if (hasOutside)
        out = std::max(out, rootedLayer(size, outsideDegree, false));
    return out;
}

struct State {
    int largest;
    int poolExcess;
    int pairSlices;
};

void checkPairState(const State &state) {
    const int pool = state.largest + state.poolExcess;
    const int base = kSliceCoefficient * pool - 26;
    int best = std::numeric_limits<int>::max();
    int bestInside = -1;
    int bestOutside = -1;
    for (int d = 0; d < state.largest && d <= kDegree; ++d) {
        const int eMax =
            state.poolExcess == 0 ? 0 : std::min(state.largest, kDegree);
        for (int e = 0; e <= eMax; ++e) {
            const int rootBase =
                rootBound(state.largest, d, e, state.poolExcess > 0);
            // Enumerate the pair's overlap k with Q0 and the c boundary
            // vertices it absorbs there. If k>0, choose an endpoint in Q0
            // as the rooted vertex: all c absorbed boundary vertices are at
            // distance at most two from it, so at most a-k-c points of Q0
            // can occur in layer three. The endpoint-degree constraints
            // below exclude the pair edge from its own boundary count.
            std::vector<std::pair<int, int>> options;
            const int minOverlap = 2 - std::min(2, state.poolExcess);
            for (int k = minOverlap; k <= 2; ++k) {
                int cMax = 0;
                if (k == 0) {
                    cMax = 2 * e;
                } else if (k == 1) {
                    cMax = std::max(0, d + e - 1);
                } else {
                    cMax = std::max(0, 2 * d - 2);
                }
                cMax = std::min(cMax, state.largest - k);
                for (int c = 0; c <= cMax; ++c) {
                    int pairRoot = rootBase;
                    bool feasibleRoot = false;
                    const int rootMax = k == 0 ? e : d;
                    for (int r = 0; r <= rootMax; ++r) {
                        const int otherCap = k == 2 ? d : e;
                        const int edgeCorrection =
                            k == 2 ? 2 : (k == 1 ? 1 : 0);
                        if (c > r + otherCap - edgeCorrection)
                            continue;
                        const int cap = state.largest - k - c;
                        const int rooted =
                            rootedLayer(state.largest, r, k > 0, cap);
                        if (rooted < std::numeric_limits<int>::max()) {
                            pairRoot = std::max(pairRoot, rooted);
                            feasibleRoot = true;
                        }
                    }
                    if (!feasibleRoot)
                        continue;
                    options.emplace_back(
                        pairRoot, std::max(0, 34 - c - state.poolExcess));
                }
            }
            // A common Q0 boundary lower bound is shared by all pair slices.
            for (const auto &[root, ignored] : options) {
                (void)ignored;
                int bestResidual = std::numeric_limits<int>::max();
                for (const auto &[pairRoot, pairResidual] : options)
                    if (pairRoot <= root)
                        bestResidual = std::min(bestResidual, pairResidual);
                const int value = base + root - state.poolExcess +
                                  state.pairSlices * bestResidual;
                if (value < best) {
                    best = value;
                    bestInside = d;
                    bestOutside = e;
                }
            }
        }
    }
    std::cout << "shape (" << state.largest << ",2^" << state.pairSlices
              << "), pool=" << pool << ": " << best << " (margin "
              << best - kTarget << "), at d=" << bestInside;
    if (state.poolExcess > 0)
        std::cout << ", e=" << bestOutside;
    std::cout << '\n';
}

void checkNested1610() {
    // Q1 subset Q0 because |P|=|Q0|=16.  Therefore only the six points in
    // Q0\\Q1 can absorb boundary of Q1.  The certified profile floors are
    // 128 and 102, giving 70 + 128 + (102 - 6) = 294.
    constexpr int base = 6 * 16 - 26;
    constexpr int largeFloor = 128;
    constexpr int smallFloor = 102;
    constexpr int absorptionCap = 16 - 10;
    constexpr int bound = base + largeFloor + smallFloor - absorptionCap;
    std::cout << "shape (16,10), pool=16: generic cap gives " << bound
              << " (gap " << kTarget - bound
              << "); existing Lean box/non-box split closes it\n";
}

using Word = std::array<int, 4>;

int encode(const Word &w) { return ((w[0] * 9 + w[1]) * 9 + w[2]) * 9 + w[3]; }

void enumerateBoxTenSlices() {
    std::vector<Word> words;
    Word current{};
    const auto generate = [&](const auto &self, int pos, int used) -> void {
        if (pos == 4) {
            words.push_back(current);
            return;
        }
        for (int symbol = 0; symbol < 9; ++symbol) {
            if ((used & (1 << symbol)) == 0) {
                current[static_cast<std::size_t>(pos)] = symbol;
                self(self, pos + 1, used | (1 << symbol));
            }
        }
    };
    generate(generate, 0, 0);

    std::vector<int> index(9 * 9 * 9 * 9, -1);
    for (std::size_t i = 0; i < words.size(); ++i)
        index[static_cast<std::size_t>(encode(words[i]))] = static_cast<int>(i);

    std::vector<std::vector<int>> neighbours(words.size());
    for (std::size_t i = 0; i < words.size(); ++i) {
        for (int pos = 0; pos < 4; ++pos) {
            for (int symbol = 0; symbol < 9; ++symbol) {
                bool usedElsewhere = false;
                for (int other = 0; other < 4; ++other)
                    if (other != pos &&
                        words[i][static_cast<std::size_t>(other)] == symbol)
                        usedElsewhere = true;
                if (usedElsewhere ||
                    words[i][static_cast<std::size_t>(pos)] == symbol)
                    continue;
                Word next = words[i];
                next[static_cast<std::size_t>(pos)] = symbol;
                neighbours[i].push_back(
                    index[static_cast<std::size_t>(encode(next))]);
            }
        }
    }

    std::vector<int> box;
    for (int bits = 0; bits < 16; ++bits) {
        Word w{};
        for (int pos = 0; pos < 4; ++pos)
            w[static_cast<std::size_t>(pos)] = 2 * pos + ((bits >> pos) & 1);
        box.push_back(index[static_cast<std::size_t>(encode(w))]);
    }
    std::vector<char> inBox(words.size(), false);
    for (int v : box)
        inBox[static_cast<std::size_t>(v)] = true;

    int minimumOutsideBoundary = std::numeric_limits<int>::max();
    int minimizers = 0;
    for (std::uint32_t mask = 0; mask < (1U << 16); ++mask) {
        if (__builtin_popcount(mask) != 10)
            continue;
        std::vector<char> inSlice(words.size(), false);
        for (int i = 0; i < 16; ++i)
            if ((mask & (1U << i)) != 0)
                inSlice[static_cast<std::size_t>(
                    box[static_cast<std::size_t>(i)])] = true;
        std::vector<char> boundary(words.size(), false);
        for (int i = 0; i < 16; ++i) {
            if ((mask & (1U << i)) == 0)
                continue;
            const int v = box[static_cast<std::size_t>(i)];
            for (int w : neighbours[static_cast<std::size_t>(v)])
                if (!inSlice[static_cast<std::size_t>(w)])
                    boundary[static_cast<std::size_t>(w)] = true;
        }
        int outside = 0;
        for (std::size_t v = 0; v < words.size(); ++v)
            if (boundary[v] && !inBox[v])
                ++outside;
        if (outside < minimumOutsideBoundary) {
            minimumOutsideBoundary = outside;
            minimizers = 1;
        } else if (outside == minimumOutsideBoundary) {
            ++minimizers;
        }
    }
    std::cout << "binary-box 10-subsets: " << minimizers
              << " attain minimum outside boundary " << minimumOutsideBoundary
              << "; 70 + 128 + " << minimumOutsideBoundary << " = "
              << 70 + 128 + minimumOutsideBoundary << '\n';
}
} // namespace

int main() {
    checkPairState({22, 0, 2});
    checkPairState({20, 0, 3});
    checkPairState({18, 0, 4});
    checkPairState({18, 1, 4});
    checkPairState({18, 2, 4});
    checkNested1610();
    enumerateBoxTenSlices();
}

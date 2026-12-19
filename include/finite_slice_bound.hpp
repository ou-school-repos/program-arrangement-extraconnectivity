#ifndef FINITE_SLICE_BOUND_HPP
#define FINITE_SLICE_BOUND_HPP

// Slice lower bound for Phi_{n,3}(R), valid for every n >= 4.
//
// Cut S by the symbol s in the last coordinate into Q_s, a subset of A(n-1,2).
// With P = |union of the Q_s|, the slice identity reads
//   |N(S)| = (n-2)P - R + sum_s |B_s(Q_s) \ P|.           Lean: slice_identity
// Each |B_s(Q_s)| >= Phi_{n-1,2}(q_s), a word of P \ Q_s lies in at most
// c_s <= P - q_s of these boundaries, and sum_s c_s <= (n-2)P - R.
// Minimising over P and the slice sizes gives a bound that needs no scan of
// A(n,3).

#include <algorithm>
#include <cstddef>
#include <limits>
#include <stdexcept>
#include <vector>

namespace arrangement::finite {

// Exact profile of A(n,2). Lean: boundary_profile_two_small / _large.
[[nodiscard]] inline long long profile_two(const int n, const int q) {
    if (n < 2 || q < 0 || q > n * (n - 1))
        throw std::invalid_argument("profile_two out of range");
    if (q == 0)
        return 0;
    const auto s_star = [](const long long v) {
        long long s = 0;
        while (s * s < 4 * v)
            ++s;
        return s;
    };
    if (q <= n * n / 4) {
        const long long s = s_star(q);
        return (n - 1) * s - q - s * s / 4;
    }
    const long long s = s_star(q + 1 - n);
    return (n - 1) * (s + 1) - q - s * s / 4;
}

// Least coefficient of n over all branches of the bound: P + sum_s s*(q_s),
// with P = max q_s and s*(q) = ceil(2 sqrt q). For n >= max(R+2, 7) every
// branch is affine in n with such a coefficient.
[[nodiscard]] inline long long slice_min_slope_three(const int R) {
    if (R < 1)
        throw std::invalid_argument("slice_min_slope_three out of range");
    std::vector<long long> s_star(static_cast<std::size_t>(R) + 1, 0);
    for (int q = 1; q <= R; ++q) {
        long long s = s_star[static_cast<std::size_t>(q - 1)];
        while (s * s < 4LL * q)
            ++s;
        s_star[static_cast<std::size_t>(q)] = s;
    }
    long long best = -1;
    for (int largest = 1; largest <= R; ++largest) {
        // Least sum of s* over slice sizes <= largest adding to R - largest.
        std::vector<long long> sum(static_cast<std::size_t>(R - largest) + 1,
                                   -1);
        sum[0] = 0;
        for (int left = 1; left <= R - largest; ++left)
            for (int q = 1; q <= std::min(left, largest); ++q) {
                const long long value =
                    sum[static_cast<std::size_t>(left - q)] +
                    s_star[static_cast<std::size_t>(q)];
                auto &cell = sum[static_cast<std::size_t>(left)];
                if (cell < 0 || value < cell)
                    cell = value;
            }
        const long long total =
            largest + s_star[static_cast<std::size_t>(largest)] + sum.back();
        if (best < 0 || total < best)
            best = total;
    }
    return best;
}

// Lower bound on Phi_{n,3}(R). Slice sizes are partitions of R into at most n
// parts, each at most (n-1)(n-2).
[[nodiscard]] inline long long slice_bound_three(const int n, const int R) {
    if (n < 4 || R < 1 || R > n * (n - 1) * (n - 2))
        throw std::invalid_argument("slice_bound_three out of range");
    const int slice_cap = (n - 1) * (n - 2);
    long long best = -1;
    std::vector<int> parts;
    const auto evaluate = [&]() {
        const int largest = parts.front();
        const int pool_cap = std::min(R, n * (n - 1));
        for (int P = largest; P <= pool_cap; ++P) {
            const long long base = static_cast<long long>(n - 2) * P - R;
            long long all = 0;
            long long forced = base;
            for (const int q : parts) {
                const long long phi = profile_two(n - 1, q);
                all += phi;
                forced += std::max(0LL, phi - (P - q));
            }
            const long long value = std::max(all, forced);
            if (best < 0 || value < best)
                best = value;
        }
    };
    const auto split = [&](const auto &self, const int left,
                           const int cap) -> void {
        if (left == 0) {
            evaluate();
            return;
        }
        if (static_cast<int>(parts.size()) == n)
            return;
        for (int q = std::min(left, cap); q >= 1; --q) {
            parts.push_back(q);
            self(self, left - q, q);
            parts.pop_back();
        }
    };
    split(split, R, slice_cap);
    return best;
}

// Sharper form of slice_bound_three. Write A_s, B_s for the two coordinate
// projections of Q_s (sizes a, b). In A(n-1,2) the set Q_s together with its
// neighbourhood is exactly the words with first symbol in A_s or second in
// B_s. Hence
//   |B_s(Q_s)| >= (n-2)(a+b) - q - ab + max(0, a+b-(n-1)),
// and, if the union of all slices has projections of sizes alpha and beta,
//   c_s <= min(P-q, alpha*beta - (alpha-a)(beta-b) - q),
// with alpha - a <= P - q and beta - b <= P - q. For n >= max(2R+1, 7) every
// branch is affine in n with coefficient at least slice_min_slope_three(R).
[[nodiscard]] inline long long slice_bound_three_projected(const int n,
                                                           const int R) {
    if (n < 4 || R < 1 || R > n * (n - 1) * (n - 2))
        throw std::invalid_argument("slice_bound_three_projected out of range");
    const int symbols = n - 1;
    const int slice_cap = symbols * (n - 2);
    // For one slice: least boundary, and least boundary outside the pool.
    struct Slice {
        long long all = -1;
        long long outside = -1;
    };
    long long best = -1;
    int parts = 0;
    std::vector<Slice> table;
    for (int P = 1; P <= std::min(R, n * (n - 1)); ++P) {
        const int side = std::min(P, n);
        for (int alpha = 1; alpha <= side; ++alpha)
            for (int beta = alpha; beta <= side; ++beta) {
                if (alpha * beta - std::max(0, alpha + beta - n) < P)
                    continue;
                const int top = std::min(P, slice_cap);
                table.assign(static_cast<std::size_t>(top) + 1, Slice{});
                for (int q = 1; q <= top; ++q) {
                    Slice &slice = table[static_cast<std::size_t>(q)];
                    const int spare = P - q;
                    const int a_top = std::min({alpha, q, symbols});
                    const int b_top = std::min({beta, q, symbols});
                    for (int a = std::max(1, alpha - spare); a <= a_top; ++a)
                        for (int b = std::max(1, beta - spare); b <= b_top;
                             ++b) {
                            const int overlap = std::max(0, a + b - symbols);
                            if (a * b - overlap < q)
                                continue;
                            const long long all =
                                static_cast<long long>(n - 2) * (a + b) - q -
                                a * b + overlap;
                            const long long inside = std::min(
                                spare,
                                alpha * beta - (alpha - a) * (beta - b) - q);
                            const long long outside =
                                std::max(0LL, all - inside);
                            if (slice.all < 0 || all < slice.all)
                                slice.all = all;
                            if (slice.outside < 0 || outside < slice.outside)
                                slice.outside = outside;
                        }
                }
                // Optimistic forced-bound completion for any remaining volume.
                // The recurrence ignores the slice-count cap and ordering, so
                // it can only underestimate the eventual forced sum.
                constexpr long long kInf =
                    std::numeric_limits<long long>::max() / 4;
                std::vector<long long> dp_forced(
                    static_cast<std::size_t>(R) + 1, kInf);
                dp_forced[0] = 0;
                std::vector<long long> dp_all(static_cast<std::size_t>(R) + 1,
                                              kInf);
                dp_all[0] = 0;
                for (int x = 1; x <= R; ++x)
                    for (int q = 1; q <= std::min(x, top); ++q) {
                        const Slice &slice = table[static_cast<std::size_t>(q)];
                        if (slice.all >= 0 &&
                            dp_all[static_cast<std::size_t>(x - q)] < kInf)
                            dp_all[static_cast<std::size_t>(x)] = std::min(
                                dp_all[static_cast<std::size_t>(x)],
                                slice.all +
                                    dp_all[static_cast<std::size_t>(x - q)]);
                        if (slice.outside >= 0 &&
                            dp_forced[static_cast<std::size_t>(x - q)] < kInf)
                            dp_forced[static_cast<std::size_t>(x)] = std::min(
                                dp_forced[static_cast<std::size_t>(x)],
                                slice.outside +
                                    dp_forced[static_cast<std::size_t>(x - q)]);
                    }
                // Slices have at most P words, since P counts their union.
                const auto split = [&](const auto &self, const int left,
                                       const int cap, const long long all,
                                       const long long forced) -> void {
                    if (best >= 0 && std::max(all, forced) >= best)
                        return;
                    if (best >= 0 &&
                        std::max(
                            all + dp_all[static_cast<std::size_t>(left)],
                            forced +
                                dp_forced[static_cast<std::size_t>(left)]) >=
                            best)
                        return;
                    if (left == 0) {
                        best = std::max(all, forced);
                        return;
                    }
                    if (parts == n)
                        return;
                    for (int q = std::min(left, cap); q >= 1; --q) {
                        const Slice &slice = table[static_cast<std::size_t>(q)];
                        if (slice.all < 0)
                            continue;
                        ++parts;
                        self(self, left - q, q, all + slice.all,
                             forced + slice.outside);
                        --parts;
                    }
                };
                split(split, R, top, 0, static_cast<long long>(n - 2) * P - R);
            }
    }
    return best;
}

} // namespace arrangement::finite

#endif

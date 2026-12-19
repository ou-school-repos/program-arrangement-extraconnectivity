// Independent check of the A(n,2) edge profile proof in Paper 3. A is an n x n 0-1 matrix with zero
// diagonal, R ones, row sums r, column sums c and
// W = sum r^2 + sum c^2. Filling row after row maximizes W; call that value
// g_n(R).
//
// 1. For sorted r, pushing every row's ones into the rightmost off-diagonal
//    columns maximizes W, so only partitions r matter.
// 2. Deleting index 0 from that matrix leaves the rightmost matrix on n-1
//    indices, since only full rows use column 0.
// 3. The deleted part of W depends only on n, R, the largest row count a and
//    the number p of rows attaining it.
//
// So induction on n needs only g_{n-1}(R - cells) + loss <= g_n(R), an
// inequality in (n, R, a, p). The paper proves all of this; this program
// checks steps 1 to 3 and the inequality over finite ranges.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>

namespace {

using Int = long long;
using Rows = std::vector<unsigned>; // one bit mask of columns per row
using Parts = std::vector<int>;     // nonincreasing row sums

Rows rightmost(const Parts &r) {
    const int n = static_cast<int>(r.size());
    Rows rows(r.size(), 0);
    for (int i = 0; i < n; ++i)
        for (int col = n - 1, left = r[static_cast<std::size_t>(i)]; left > 0;
             --col)
            if (col != i) {
                rows[static_cast<std::size_t>(i)] |= 1U << col;
                --left;
            }
    return rows;
}

Int weight(const Rows &rows) {
    Int total = 0;
    for (std::size_t j = 0; j < rows.size(); ++j) {
        const Int column = std::accumulate(
            rows.begin(), rows.end(), Int{0},
            [j](const Int sum, const unsigned row) {
                return sum + ((row >> j) & 1U);
            });
        const Int size = __builtin_popcount(rows[j]);
        total += column * column + size * size;
    }
    return total;
}

// g_n(R): q full rows, then t ones at the right end of row q.
std::vector<Int> row_filled(const int n) {
    std::vector<Int> out;
    for (int R = 0; R <= n * (n - 1); ++R) {
        const int q = R / (n - 1);
        const int t = R % (n - 1);
        Int total =
            static_cast<Int>(q) * (n - 1) * (n - 1) + static_cast<Int>(t) * t;
        std::vector<Int> column(static_cast<std::size_t>(n), 0);
        for (int j = 0; j < n; ++j)
            column[static_cast<std::size_t>(j)] = q - (j < q ? 1 : 0);
        for (int j = n - 1, left = t; left > 0; --j)
            if (j != q) {
                ++column[static_cast<std::size_t>(j)];
                --left;
            }
        total += std::accumulate(column.begin(), column.end(), Int{0},
                                 [](const Int sum, const Int c) {
                                     return sum + c * c;
                                 });
        out.push_back(total);
    }
    return out;
}

struct Removed {
    Int cells;
    Int loss;
};

Removed deleted(const Int n, const Int R, const Int a, const Int p) {
    const Int full = a == n - 1 ? p - 1 : 0;
    return {a + full, a * a - a + full * full + (2 * n - 3) * full + 2 * R -
                          2 * std::max(Int{0}, a + p - n)};
}

// Every matrix: the rightmost one has the largest W for its row sums.
bool majorization_holds(const int n) {
    std::vector<std::pair<int, int>> cells;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if (i != j)
                cells.emplace_back(i, j);
    std::map<Parts, Int> best;
    for (unsigned long bits = 0; bits < (1UL << cells.size()); ++bits) {
        Rows rows(static_cast<std::size_t>(n), 0);
        for (std::size_t k = 0; k < cells.size(); ++k)
            if ((bits >> k) & 1UL)
                rows[static_cast<std::size_t>(cells[k].first)] |=
                    1U << cells[k].second;
        Parts key(rows.size());
        std::transform(rows.begin(), rows.end(), key.begin(),
                       [](const unsigned row) {
                           return __builtin_popcount(row);
                       });
        Int &value = best[key];
        value = std::max(value, weight(rows));
    }
    return std::all_of(best.begin(), best.end(), [](const auto &entry) {
        Parts order = entry.first;
        std::sort(order.rbegin(), order.rend());
        return weight(rightmost(order)) == entry.second;
    });
}

// Every partition: none beats row filling, and steps 2 and 3 hold.
bool partitions_hold(const int n) {
    const std::vector<Int> target = row_filled(n);
    Parts r(static_cast<std::size_t>(n), 0);
    for (;;) {
        const Rows rows = rightmost(r);
        Parts rest(r.begin() + 1, r.end());
        std::transform(rest.begin(), rest.end(), rest.begin(),
                       [n](const int x) { return std::min(x, n - 2); });
        const Rows smaller = rightmost(rest);
        const Int R = std::accumulate(r.begin(), r.end(), Int{0});
        for (std::size_t i = 1; i < rows.size(); ++i)
            if ((rows[i] >> 1) != smaller[i - 1])
                return false;
        const Removed gone =
            deleted(n, R, r[0], std::count(r.begin(), r.end(), r[0]));
        const Int left = std::accumulate(rest.begin(), rest.end(), Int{0});
        if (weight(rows) > target[static_cast<std::size_t>(R)] ||
            R - left != gone.cells ||
            weight(rows) - weight(smaller) != gone.loss)
            return false;
        // next nonincreasing sequence with entries below n
        int i = n - 1;
        while (i >= 0 &&
               r[static_cast<std::size_t>(i)] ==
                   (i == 0 ? n - 1 : r[static_cast<std::size_t>(i - 1)]))
            --i;
        if (i < 0)
            return true;
        ++r[static_cast<std::size_t>(i)];
        std::fill(r.begin() + i + 1, r.end(), 0);
    }
}

// The inequality over every (R, a, p) that some partition attains.
Int stuck_tuples(const int top_n) {
    Int bad = 0;
    std::vector<Int> smaller = row_filled(3);
    for (int n = 4; n <= top_n; ++n) {
        const std::vector<Int> target = row_filled(n);
        for (Int a = 1; a < n; ++a)
            for (Int p = 1; p <= n; ++p)
                for (Int R = p * a; R <= p * a + (n - p) * (a - 1); ++R) {
                    const Removed gone = deleted(n, R, a, p);
                    bad += smaller[static_cast<std::size_t>(R - gone.cells)] +
                               gone.loss >
                           target[static_cast<std::size_t>(R)];
                }
        smaller = target;
    }
    return bad;
}

} // namespace

int main(int argc, char **argv) {
    const int top_n = argc > 1 ? std::atoi(argv[1]) : 120;
    const int partition_n = argc > 2 ? std::atoi(argv[2]) : 11;
    bool ok = true;
    for (int n = 3; n <= 5; ++n)
        ok = majorization_holds(n) && ok;
    std::cout << "majorization n<=5: " << (ok ? "ok" : "FAILED") << std::endl;
    for (int n = 3; n <= partition_n; ++n)
        ok = partitions_hold(n) && ok;
    std::cout << "partitions n<=" << partition_n << ": "
              << (ok ? "ok" : "FAILED") << std::endl;
    const Int bad = stuck_tuples(top_n);
    std::cout << "inequality n<=" << top_n << ": " << bad << " failures"
              << std::endl;
    return ok && bad == 0 ? 0 : 1;
}

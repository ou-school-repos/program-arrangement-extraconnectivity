// Shared enumerator for plane partitions (down-sets of N^3) of size <= RMAX.
// Rows r_0, r_1, ... are partitions with each row componentwise <= the
// previous row. For a plane partition P, reports
//   U(P) = sum of row lengths + first-column sum + first-row sum,
// which is |pi_3| + |pi_2| + |pi_1| for the corresponding down-set.
#ifndef PLANE_PARTITION_ENUMERATOR_HPP
#define PLANE_PARTITION_ENUMERATOR_HPP

#include <algorithm>
#include <climits>
#include <numeric>
#include <vector>

using PlanePartition = std::vector<std::vector<int>>;

// Visits every plane partition with 1 <= |P| <= rmax exactly once, calling
// emit(const PlanePartition &P, int size, long U).
template <typename Emit>
void enumerate_plane_partitions(int rmax, Emit &&emit) {
    if (rmax < 1)
        return;
    PlanePartition cur;
    // tot: total cells so far; U parts: foot (row lengths), sumFirst
    // (first-column entries), row0sum (first-row sum).
    auto rec = [&](auto &&self, int tot, long foot, long sumFirst,
                   long row0sum) -> void {
        if (tot > 0)
            emit(cur, tot, foot + sumFirst + row0sum);
        int budget = rmax - tot;
        if (budget <= 0 || cur.empty())
            return;
        const std::vector<int> prev = cur.back();
        std::vector<int> row;
        auto gen = [&](auto &&genSelf, int pos, int sum, int lastv) -> void {
            if (!row.empty()) {
                cur.push_back(row);
                self(self, tot + sum, foot + static_cast<long>(row.size()),
                     sumFirst + row[0], row0sum);
                cur.pop_back();
            }
            if (pos >= static_cast<int>(prev.size()))
                return;
            int hi = std::min(lastv, prev[pos]);
            for (int v = 1; v <= hi && sum + v <= budget; v++) {
                row.push_back(v);
                genSelf(genSelf, pos + 1, sum + v, v);
                row.pop_back();
            }
        };
        gen(gen, 0, 0, INT_MAX);
    };
    // Build the first row r_0: any partition, then recurse on later rows.
    auto first = [&](auto &&self, int sum, std::vector<int> &r0) -> void {
        if (!r0.empty()) {
            long s0 = std::accumulate(r0.begin(), r0.end(), 0L);
            cur.assign(1, r0);
            rec(rec, sum, static_cast<long>(r0.size()), r0[0], s0);
            cur.clear();
        }
        int lastv = r0.empty() ? rmax : r0.back();
        for (int v = 1; v <= lastv && sum + v <= rmax; v++) {
            r0.push_back(v);
            self(self, sum + v, r0);
            r0.pop_back();
        }
    };
    std::vector<int> r0;
    first(first, 0, r0);
}
#endif

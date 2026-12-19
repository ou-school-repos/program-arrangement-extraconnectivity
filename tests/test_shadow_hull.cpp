// Collisions X(S) = sum_{w not in S} (mu(w) - 1)_+ of a plane partition S,
// where mu counts the coordinates p with w reset to 0 at p lying in S. Checks
// the identity against a direct count for every partition of volume <= 16.
// The hull formula is scanned through the requested maximum. The program
// prints the fewest roots U and C_max(3,R), the largest X among shapes
// attaining that root count.
//   X = sum_x a_y a_z + sum_y b_x b_z + sum_z c_x c_y - |Hull_3| - 2R
#include <algorithm>
#include <cstddef>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

namespace {

// heights[x][y], nonincreasing in both directions.
using Heights = std::vector<std::vector<int>>;

int height(const Heights &h, const int x, const int y) {
    const auto row = static_cast<std::size_t>(x);
    const auto column = static_cast<std::size_t>(y);
    return row < h.size() && column < h[row].size() ? h[row][column] : 0;
}

long long direct(const Heights &h, const int side) {
    long long total = 0;
    for (int x = 0; x < side; ++x)
        for (int y = 0; y < side; ++y)
            for (int z = 0; z < side; ++z) {
                if (z < height(h, x, y))
                    continue;
                const int mu = (z < height(h, 0, y) ? 1 : 0) +
                               (z < height(h, x, 0) ? 1 : 0) +
                               (height(h, x, y) > 0 ? 1 : 0);
                total += std::max(mu - 1, 0);
            }
    return total;
}

long long roots(const Heights &h) {
    const long long xy = std::accumulate(
        h.begin(), h.end(), 0LL, [](const long long acc, const auto &row) {
            return acc + static_cast<long long>(row.size());
        });
    const long long xz = std::accumulate(
        h.begin(), h.end(), 0LL,
        [](const long long acc, const auto &row) { return acc + row.front(); });
    const long long yz =
        std::accumulate(h.front().begin(), h.front().end(), 0LL);
    return xy + xz + yz;
}

long long shadow_hull(const Heights &h, const int R) {
    long long pairs = 0;
    long long hull = 0;
    for (int x = 0; x < static_cast<int>(h.size()); ++x)
        pairs += static_cast<long long>(h[static_cast<std::size_t>(x)].size()) *
                 height(h, x, 0);
    for (int y = 0; y < static_cast<int>(h.front().size()); ++y) {
        int length = 0;
        while (height(h, length, y) > 0)
            ++length;
        pairs += static_cast<long long>(length) * height(h, 0, y);
    }
    for (int z = 0; z < height(h, 0, 0); ++z) {
        int along_x = 0;
        int along_y = 0;
        while (height(h, along_x, 0) > z)
            ++along_x;
        while (height(h, 0, along_y) > z)
            ++along_y;
        pairs += static_cast<long long>(along_x) * along_y;
    }
    for (int x = 0; x < static_cast<int>(h.size()); ++x)
        for (int y = 0;
             y < static_cast<int>(h[static_cast<std::size_t>(x)].size()); ++y)
            hull += std::min(height(h, 0, y), height(h, x, 0));
    return pairs - hull - 2LL * R;
}

struct Scan {
    int max_volume = 0;
    Heights heights;
    std::vector<long long> best;
    std::vector<long long> fewest;
    long long count = 0;
    bool ok = true;

    void record(const int volume) {
        ++count;
        const long long value = shadow_hull(heights, volume);
        // The cubic direct count is kept to small volumes.
        if (volume <= 16)
            ok = ok && value == direct(heights, volume + 1);
        auto &slot = best[static_cast<std::size_t>(volume)];
        auto &least = fewest[static_cast<std::size_t>(volume)];
        const long long size = roots(heights);
        if (least == 0 || size < least) {
            least = size;
            slot = value;
        } else if (size == least) {
            slot = std::max(slot, value);
        }
    }

    // Append cells to the last row, or start a new row.
    void extend(const int volume) {
        record(volume);
        const int left = max_volume - volume;
        const std::size_t row = heights.size() - 1;
        const std::size_t column = heights[row].size();
        int cap = column == 0 ? left : heights[row][column - 1];
        if (row > 0)
            cap = column < heights[row - 1].size()
                      ? std::min(cap, heights[row - 1][column])
                      : 0;
        for (int v = 1; v <= std::min(cap, left); ++v) {
            heights[row].push_back(v);
            extend(volume + v);
            heights[row].pop_back();
        }
        for (int v = 1; v <= std::min(heights[row].front(), left); ++v) {
            heights.push_back({v});
            extend(volume + v);
            heights.pop_back();
        }
    }
};

} // namespace

int main(int argc, char **argv) {
    Scan scan;
    scan.max_volume = argc > 1 ? std::atoi(argv[1]) : 20;
    scan.best.assign(static_cast<std::size_t>(scan.max_volume) + 1, 0);
    scan.fewest = scan.best;
    for (int v = 1; v <= scan.max_volume; ++v) {
        scan.heights = {{v}};
        scan.extend(v);
    }
    std::cout << "plane partitions " << scan.count << "\nR:U:C_max";
    for (int R = 1; R <= scan.max_volume; ++R)
        std::cout << ' ' << R << ':' << scan.fewest[static_cast<std::size_t>(R)]
                  << ':' << scan.best[static_cast<std::size_t>(R)];
    std::cout << '\n';
    // {0,1,2}^3 with at most one coordinate equal to 2.
    const Heights stacked{{3, 3, 2}, {3, 3, 2}, {2, 2}};
    scan.ok =
        scan.ok && shadow_hull(stacked, 20) == 6 && direct(stacked, 4) == 6 &&
        roots(stacked) == 24 &&
        (scan.max_volume < 20 || (scan.fewest[20] == 24 && scan.best[20] == 6));
    std::cout << (scan.ok ? "identity holds" : "identity FAILS") << '\n';
    return scan.ok ? 0 : 1;
}

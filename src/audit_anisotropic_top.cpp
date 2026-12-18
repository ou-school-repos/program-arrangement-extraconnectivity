// Restricted-family diagnostic for the first anisotropic max-defect collision
// tie-break (NOT a full certificate; the general tie-break remains open).
// In A(42,3), use a fixed 3x2x{0,1} box and append a 2-point third slice.
// Enumerate every 2-subset of the 3x2 pool (15 pairs, this family only) and
// report its defect/collisions.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using Vertex = std::array<int, 3>;

static std::pair<int, int> profile(const std::set<Vertex> &S) {
    std::array<std::set<std::array<int, 2>>, 3> roots;
    std::map<Vertex, std::set<int>> external_mult;
    for (const auto &v : S) {
        roots[0].insert({v[1], v[2]});
        roots[1].insert({v[0], v[2]});
        roots[2].insert({v[0], v[1]});
        for (int p = 0; p < 3; ++p) {
            for (int y = 0; y < 42; ++y) {
                if (y == v[(p + 1) % 3] || y == v[(p + 2) % 3] || y == v[p])
                    continue;
                Vertex w = v;
                w[p] = y;
                if (S.find(w) == S.end())
                    external_mult[w].insert(p);
            }
        }
    }
    int collisions = 0;
    for (const auto &[w, ps] : external_mult) {
        (void)w;
        if (ps.size() > 1)
            collisions += static_cast<int>(ps.size()) - 1;
    }
    const int defect = 42 - static_cast<int>(roots[0].size() + roots[1].size() +
                                             roots[2].size());
    return {defect, collisions};
}

int main() {
    std::vector<std::array<int, 2>> pool;
    for (int x = 0; x < 3; ++x)
        for (int y = 0; y < 2; ++y)
            pool.push_back({3 * x, 3 * y + 1});

    int max_defect = -1;
    int max_defect_collision = -1;
    int max_defect_sets = 0;
    for (int i = 0; i < static_cast<int>(pool.size()); ++i) {
        for (int j = i + 1; j < static_cast<int>(pool.size()); ++j) {
            std::set<Vertex> S;
            for (const auto &q : pool)
                for (int z : {30, 31})
                    S.insert({q[0], q[1], z});
            S.insert({pool[i][0], pool[i][1], 32});
            S.insert({pool[j][0], pool[j][1], 32});
            const auto [D, X] = profile(S);
            max_defect = std::max(max_defect, D);
            if (D == 23) {
                ++max_defect_sets;
                max_defect_collision = std::max(max_defect_collision, X);
            }
            std::cout << "Q={(" << pool[i][0] << ',' << pool[i][1] << "),("
                      << pool[j][0] << ',' << pool[j][1] << ")} D=" << D
                      << " X=" << X << '\n';
        }
    }
    std::cout << "max defect=" << max_defect
              << ", max X among max-defect sets=" << max_defect_collision
              << " across " << max_defect_sets << " sets\n";
    return max_defect == 23 && max_defect_collision == 4 ? 0 : 1;
}

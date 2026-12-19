// Exact minimum of U over two non-adjacent words of A(n,k), each given h
// neighbours.  U is monotone, so this is the least U of a set of minimum degree
// at least h that is not a clique.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>

namespace {

using Word = std::vector<int>;
using Bits = std::vector<std::uint64_t>;

int distance(const Word &a, const Word &b) {
    int d = 0;
    for (std::size_t p = 0; p < a.size(); ++p)
        d += a[p] != b[p] ? 1 : 0;
    return d;
}

std::vector<Word> neighbours(const Word &w, const int n) {
    std::vector<Word> out;
    for (std::size_t p = 0; p < w.size(); ++p)
        for (int s = 0; s < n; ++s)
            if (std::find(w.begin(), w.end(), s) == w.end()) {
                Word z = w;
                z[p] = s;
                out.push_back(std::move(z));
            }
    return out;
}

// One representative of every y modulo permutations of the symbols outside x.
std::vector<Word> targets(const int n, const int k) {
    std::vector<Word> out;
    Word y;
    const std::function<void(int)> extend = [&](const int next_new) {
        if (static_cast<int>(y.size()) == k) {
            Word x(static_cast<std::size_t>(k));
            for (int p = 0; p < k; ++p)
                x[static_cast<std::size_t>(p)] = p;
            if (distance(x, y) >= 2)
                out.push_back(y);
            return;
        }
        for (int s = 0; s <= std::min(next_new, n - 1); ++s) {
            if (std::find(y.begin(), y.end(), s) != y.end())
                continue;
            y.push_back(s);
            extend(s == next_new ? next_new + 1 : next_new);
            y.pop_back();
        }
    };
    extend(k);
    return out;
}

class Roots {
  public:
    int id(const Word &w, const std::size_t p) {
        std::vector<int> key{static_cast<int>(p)};
        for (std::size_t q = 0; q < w.size(); ++q)
            if (q != p)
                key.push_back(w[q]);
        return ids_.emplace(std::move(key), static_cast<int>(ids_.size()))
            .first->second;
    }

  private:
    std::map<std::vector<int>, int> ids_;
};

// The distinct root sets of {centre} plus h of its neighbours, avoiding
// `other`.
std::vector<Bits> stars(Roots &roots, const Word &centre, const Word &other,
                        const int n, const int h, const std::size_t words) {
    std::vector<Word> near = neighbours(centre, n);
    near.erase(std::remove(near.begin(), near.end(), other), near.end());
    std::set<Bits> found;
    Bits bits(words, 0);
    const auto add = [&roots](Bits &into, const Word &w) {
        for (std::size_t p = 0; p < w.size(); ++p) {
            const int at = roots.id(w, p);
            into[static_cast<std::size_t>(at / 64)] |= std::uint64_t{1}
                                                       << (at % 64);
        }
    };
    add(bits, centre);
    const std::function<void(std::size_t, int, const Bits &)> choose =
        [&](const std::size_t from, const int left, const Bits &have) {
            if (left == 0) {
                found.insert(have);
                return;
            }
            for (std::size_t i = from; i < near.size(); ++i) {
                Bits more = have;
                add(more, near[i]);
                choose(i + 1, left - 1, more);
            }
        };
    choose(0, h, bits);
    return {found.begin(), found.end()};
}

int minimum_roots(const int n, const int k, const int h) {
    Word x(static_cast<std::size_t>(k));
    for (int p = 0; p < k; ++p)
        x[static_cast<std::size_t>(p)] = p;
    std::size_t total = static_cast<std::size_t>(k);
    for (int p = 1; p < k; ++p)
        total *= static_cast<std::size_t>(n);
    const std::size_t words = total / 64 + 1;
    Roots roots;
    int best = 1 << 30;
    for (const Word &y : targets(n, k)) {
        const auto from_x = stars(roots, x, y, n, h, words);
        const auto from_y = stars(roots, y, x, n, h, words);
        for (const Bits &a : from_x)
            for (const Bits &b : from_y) {
                int size = 0;
                for (std::size_t i = 0; i < words && size < best; ++i)
                    size += __builtin_popcountll(a[i] | b[i]);
                best = std::min(best, size);
            }
    }
    return best;
}

} // namespace

int main(int argc, char **argv) {
    const int max_h = argc > 1 ? std::atoi(argv[1]) : 3;
    for (int k = 3; k <= 4; ++k)
        for (int h = 0; h <= max_h; ++h) {
            const int n = k + h + 3;
            const int clique = k + (k - 1) * h;
            const int least = minimum_roots(n, k, h);
            std::cout << "k=" << k << " h=" << h << " n=" << n
                      << " min_U=" << least << " clique_U=" << clique
                      << " gap=" << least - clique << std::endl;
            const int expected = h == 0   ? 2 * k
                                 : h == 1 ? 3 * k - 2
                                          : (2 * k - 3) * h + 2;
            if (least != expected) {
                std::cerr << "FAIL: expected " << expected << std::endl;
                return 1;
            }
        }
}

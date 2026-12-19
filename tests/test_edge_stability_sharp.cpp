// Sharp edit bound in Paper 3. N = n-k+1 words lie on a coordinate line. For
// every set S there is a union T of full lines and a set I with no two words on
// a line such that |S xor (T u I)| <= (|dE S| - |dV S|) / floor(N/2), and the
// constant cannot be improved. Every subset of each small graph is compared
// with its true nearest set of that form.
#include "finite_edge.hpp"

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

namespace {

using Mask = std::uint32_t;

bool check(const int n, const int k) {
    const arrangement::finite::Graph graph(n, k);
    const auto all = graph.vertices();
    const std::vector<arrangement::finite::Word> words(all.begin(), all.end());
    const int V = static_cast<int>(words.size());

    std::map<arrangement::finite::Word, int> index;
    for (int v = 0; v < V; ++v)
        index[words[static_cast<std::size_t>(v)]] = v;
    std::vector<Mask> near(static_cast<std::size_t>(V), 0);
    std::map<std::pair<int, arrangement::finite::Word>, Mask> by_line;
    for (int v = 0; v < V; ++v) {
        const auto &word = words[static_cast<std::size_t>(v)];
        for (const auto &other : graph.neighbors(word))
            near[static_cast<std::size_t>(v)] |= Mask{1} << index[other];
        for (std::size_t p = 0; p < word.size(); ++p) {
            auto rest = word;
            rest[p] = 0;
            by_line[{static_cast<int>(p), rest}] |= Mask{1} << v;
        }
    }
    std::vector<Mask> lines(by_line.size());
    std::transform(by_line.begin(), by_line.end(), lines.begin(),
                   [](const auto &entry) { return entry.second; });

    const Mask count = Mask{1} << V;
    // Unions of full lines, and sets with at most one word per line.
    std::vector<bool> full(count, false);
    std::vector<Mask> full_list{0};
    full[0] = true;
    for (std::size_t head = 0; head < full_list.size(); ++head)
        for (const Mask line : lines) {
            const Mask grown = full_list[head] | line;
            if (!full[grown]) {
                full[grown] = true;
                full_list.push_back(grown);
            }
        }
    std::vector<Mask> sparse;
    for (Mask S = 0; S < count; ++S)
        if (std::all_of(lines.begin(), lines.end(), [S](const Mask line) {
                return __builtin_popcount(S & line) <= 1;
            }))
            sparse.push_back(S);

    // distance[S]: least |S xor (T u I)|, by search from every T u I.
    std::vector<std::uint8_t> distance(count, 255);
    std::vector<Mask> queue;
    for (const Mask T : full_list)
        for (const Mask I : sparse)
            if (distance[T | I] != 0) {
                distance[T | I] = 0;
                queue.push_back(T | I);
            }
    for (std::size_t head = 0; head < queue.size(); ++head)
        for (int v = 0; v < V; ++v) {
            const Mask next = queue[head] ^ (Mask{1} << v);
            if (distance[next] == 255) {
                distance[next] =
                    static_cast<std::uint8_t>(distance[queue[head]] + 1);
                queue.push_back(next);
            }
        }

    const int half = (n - k + 1) / 2;
    int violations = 0;
    bool attained = false;
    for (Mask S = 0; S < count; ++S) {
        int edges = 0;
        Mask outside = 0;
        for (Mask left = S; left != 0; left &= left - 1) {
            const Mask hits =
                near[static_cast<std::size_t>(__builtin_ctz(left))] & ~S;
            edges += __builtin_popcount(hits);
            outside |= hits;
        }
        const int gap = edges - __builtin_popcount(outside);
        violations += half * distance[S] > gap ? 1 : 0;
        attained = attained || (distance[S] > 0 && half * distance[S] == gap);
    }
    // With N = 2 every set already has the required form.
    const bool sharp = attained || n - k + 1 == 2;
    std::cout << "A(" << n << "," << k << ") N=" << n - k + 1 << ": violations "
              << violations << ", "
              << (attained ? "equality attained" : "no positive equality")
              << std::endl;
    return violations == 0 && sharp;
}

} // namespace

int main() {
    bool ok = true;
    for (const auto &[n, k] : {std::pair{3, 2}, {4, 2}, {5, 2}})
        ok = check(n, k) && ok;
    return ok ? 0 : 1;
}

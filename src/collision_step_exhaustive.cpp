// Exhaustive test of the one-step collision increment inequality over every
// maximum-defect transition S -> S u {v} in A(n,k).
//
// For a maximum-defect parent S of size R-1, adding v is a maximum-defect
// extension exactly when v has popcount(R-1) shared roots.  The tool enumerates
// every maximum-defect parent (without assuming shellability or prefix growth),
// forms every such extension, and checks
//
//   X(S u {v}) - X(S) <= 1 + bit_length(R-1) - 2*popcount(R-1).
//
// Usage: collision_step_exhaustive n k R [--all] [--tight[=N]]
//
// `--all` prints up to five violating transitions. `--tight` prints every
// tight transition, with `--tight=N` limiting the output to the first N. Each
// record includes root overlaps and parent slice sizes.
//
// Example: collision_step_exhaustive 6 3 8 --tight=10

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <iterator>
#include <map>
#include <string>
#include <vector>

namespace {

long long e_seq(int size) {
    long long total = 0;
    for (int value = 0; value < size; ++value)
        total += __builtin_popcount(static_cast<unsigned>(value));
    return total;
}

int n;
int k;
int R;
int parent_size;
int vertex_count;
int word_count;
long long parent_defect;
long long parent_roots;
long long target_delta;
bool verbose = false;
bool show_tight = false;
long long tight_limit = -1;

std::vector<std::vector<int>> vertices;
std::vector<std::vector<int>> root_id;
std::vector<std::vector<std::uint64_t>> neighbor_masks;
std::vector<std::vector<int>> parents;

struct State {
    std::vector<int> multiplicity;
    int roots = 0;

    void add(int vertex, int sign) {
        for (int position = 0; position < k; ++position) {
            int &count = multiplicity[root_id[position][vertex]];
            if (sign > 0) {
                if (count++ == 0)
                    ++roots;
            } else if (--count == 0) {
                --roots;
            }
        }
    }
};

void collect(int start, std::vector<int> &chosen, State &state) {
    if (state.roots > parent_roots)
        return;
    if (static_cast<int>(chosen.size()) == parent_size) {
        if (parent_size * k - state.roots == parent_defect)
            parents.push_back(chosen);
        return;
    }

    const int remaining = parent_size - static_cast<int>(chosen.size());
    if (state.roots + remaining * k < parent_roots)
        return;

    for (int vertex = start; vertex + remaining <= vertex_count; ++vertex) {
        chosen.push_back(vertex);
        state.add(vertex, 1);
        collect(vertex + 1, chosen, state);
        state.add(vertex, -1);
        chosen.pop_back();
    }
}

long long collisions(const std::vector<int> &chosen) {
    std::vector<std::uint64_t> external(word_count, 0);
    for (int vertex : chosen)
        for (int word = 0; word < word_count; ++word)
            external[word] |= neighbor_masks[vertex][word];
    for (int vertex : chosen)
        external[vertex >> 6] &= ~(std::uint64_t{1} << (vertex & 63));

    long long boundary = 0;
    for (std::uint64_t word : external)
        boundary += __builtin_popcountll(word);

    long long roots = 0;
    for (int position = 0; position < k; ++position) {
        std::vector<int> seen(chosen.size());
        std::transform(chosen.begin(), chosen.end(), seen.begin(),
                       [&](int vertex) { return root_id[position][vertex]; });
        std::sort(seen.begin(), seen.end());
        roots += std::unique(seen.begin(), seen.end()) - seen.begin();
    }
    return roots * (n - k + 1) - static_cast<long long>(chosen.size()) * k -
           boundary;
}

void print_vertex(int vertex) {
    std::printf("(");
    for (int position = 0; position < k; ++position)
        std::printf("%d%s", vertices[vertex][position],
                    position + 1 == k ? "" : ",");
    std::printf(")");
}

void print_set(const std::vector<int> &chosen) {
    for (int vertex : chosen) {
        std::printf(" ");
        print_vertex(vertex);
    }
    std::printf("\n");
}

// For each deleted coordinate, the number of parent vertices sharing the added
// vertex's root there. Zero means that projection is new.
void print_overlap(const std::vector<int> &count, int vertex) {
    std::printf("overlap=(");
    for (int position = 0; position < k; ++position) {
        if (position)
            std::printf(",");
        std::printf("%d", count[root_id[position][vertex]]);
    }
    std::printf(")");
}

// Fibre sizes at each coordinate, sorted largest first as size;size;...
void print_slices(const std::vector<int> &parent) {
    std::printf("slices=(");
    for (int position = 0; position < k; ++position) {
        std::map<int, int> sizes;
        for (int vertex : parent)
            ++sizes[vertices[vertex][position]];
        std::vector<int> values;
        values.reserve(sizes.size());
        std::transform(sizes.begin(), sizes.end(), std::back_inserter(values),
                       [](const auto &entry) { return entry.second; });
        std::sort(values.begin(), values.end(), std::greater<int>());
        if (position)
            std::printf(";");
        std::printf("[");
        for (std::size_t i = 0; i < values.size(); ++i)
            std::printf("%s%d", i ? "," : "", values[i]);
        std::printf("]");
    }
    std::printf(")");
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 4) {
        std::fprintf(stderr, "usage: %s n k R [--all] [--tight[=N]]\n",
                     argv[0]);
        return 2;
    }

    n = std::atoi(argv[1]);
    k = std::atoi(argv[2]);
    R = std::atoi(argv[3]);
    for (int arg = 4; arg < argc; ++arg) {
        const std::string option = argv[arg];
        if (option == "--all") {
            verbose = true;
        } else if (option == "--tight") {
            show_tight = true;
        } else if (option.rfind("--tight=", 0) == 0) {
            show_tight = true;
            char *end = nullptr;
            tight_limit = std::strtoll(option.c_str() + 8, &end, 10);
            if (end == option.c_str() + 8 || *end != '\0' || tight_limit < 0) {
                std::fprintf(stderr, "invalid tight witness limit: %s\n",
                             option.c_str());
                return 2;
            }
        } else {
            std::fprintf(stderr, "unknown option: %s\n", option.c_str());
            return 2;
        }
    }
    parent_size = R - 1;

    std::vector<int> prefix;
    std::vector<int> used(n, 0);
    std::function<void()> generate = [&]() {
        if (static_cast<int>(prefix.size()) == k) {
            vertices.push_back(prefix);
            return;
        }
        for (int symbol = 0; symbol < n; ++symbol) {
            if (used[symbol])
                continue;
            used[symbol] = 1;
            prefix.push_back(symbol);
            generate();
            prefix.pop_back();
            used[symbol] = 0;
        }
    };
    generate();

    vertex_count = static_cast<int>(vertices.size());
    word_count = (vertex_count + 63) / 64;

    root_id.assign(k, std::vector<int>(vertex_count));
    int root_count = 0;
    for (int position = 0; position < k; ++position) {
        std::map<std::vector<int>, int> ids;
        for (int vertex = 0; vertex < vertex_count; ++vertex) {
            std::vector<int> root;
            for (int other = 0; other < k; ++other)
                if (other != position)
                    root.push_back(vertices[vertex][other]);
            auto inserted = ids.emplace(root, root_count);
            if (inserted.second)
                ++root_count;
            root_id[position][vertex] = inserted.first->second;
        }
    }

    std::map<std::vector<int>, int> vertex_ids;
    for (int vertex = 0; vertex < vertex_count; ++vertex)
        vertex_ids[vertices[vertex]] = vertex;

    neighbor_masks.assign(vertex_count,
                          std::vector<std::uint64_t>(word_count, 0));
    for (int vertex = 0; vertex < vertex_count; ++vertex) {
        std::vector<int> used_symbols(n, 0);
        for (int symbol : vertices[vertex])
            used_symbols[symbol] = 1;
        for (int position = 0; position < k; ++position) {
            for (int symbol = 0; symbol < n; ++symbol) {
                if (used_symbols[symbol])
                    continue;
                std::vector<int> neighbor = vertices[vertex];
                neighbor[position] = symbol;
                const int id = vertex_ids[neighbor];
                neighbor_masks[vertex][id >> 6] |= std::uint64_t{1}
                                                   << (id & 63);
            }
        }
    }

    parent_defect = e_seq(parent_size);
    parent_roots = static_cast<long long>(parent_size) * k - parent_defect;
    const int p = __builtin_popcount(static_cast<unsigned>(R - 1));
    target_delta = 1 + 32 - __builtin_clz(static_cast<unsigned>(R - 1)) - 2 * p;

    std::fprintf(stderr,
                 "A(%d,%d) transition R-1=%d -> R=%d parents_target_D=%lld "
                 "shared_roots=%d target_dX=%lld\n",
                 n, k, parent_size, R, parent_defect, p, target_delta);

    State state;
    state.multiplicity.assign(root_count, 0);
    std::vector<int> chosen;
    collect(0, chosen, state);

    long long transitions = 0;
    long long violations = 0;
    long long tight_transitions = 0;
    int tight_shown = 0;
    long long maximum_delta = -1000000000;
    std::vector<int> best_parent;
    int best_vertex = -1;
    long long best_parent_x = 0;

    std::vector<int> count(root_count, 0);
    for (const auto &parent : parents) {
        std::fill(count.begin(), count.end(), 0);
        for (int vertex : parent)
            for (int position = 0; position < k; ++position)
                ++count[root_id[position][vertex]];

        const long long parent_x = collisions(parent);

        for (int vertex = 0; vertex < vertex_count; ++vertex) {
            if (std::find(parent.begin(), parent.end(), vertex) != parent.end())
                continue;
            const int shared = static_cast<int>(
                std::count_if(root_id.begin(), root_id.end(),
                              [&](const auto &coordinate_roots) {
                                  return count[coordinate_roots[vertex]] >= 1;
                              }));
            if (shared != p)
                continue;

            std::vector<int> child = parent;
            child.push_back(vertex);
            std::sort(child.begin(), child.end());
            const long long child_x = collisions(child);
            const long long delta = child_x - parent_x;
            ++transitions;

            if (delta == target_delta) {
                ++tight_transitions;
                if (show_tight &&
                    (tight_limit < 0 || tight_shown < tight_limit)) {
                    ++tight_shown;
                    std::printf("TIGHT parentX=%lld childX=%lld delta=%lld "
                                "shared=%d ",
                                parent_x, child_x, delta, shared);
                    print_overlap(count, vertex);
                    std::printf(" ");
                    print_slices(parent);
                    std::printf(" parent:");
                    for (int member : parent) {
                        std::printf(" ");
                        print_vertex(member);
                    }
                    std::printf(" added: ");
                    print_vertex(vertex);
                    std::printf("\n");
                }
            }

            if (delta > maximum_delta) {
                maximum_delta = delta;
                best_parent = parent;
                best_vertex = vertex;
                best_parent_x = parent_x;
            }
            if (delta > target_delta) {
                ++violations;
                if (verbose && violations <= 5) {
                    std::printf("VIOLATION delta=%lld target=%lld parentX=%lld "
                                "childX=%lld parent:",
                                delta, target_delta, parent_x, child_x);
                    print_set(parent);
                    std::printf("child:");
                    print_set(child);
                }
            }
        }
    }

    std::printf("RESULT n=%d k=%d R=%d parents=%zu transitions=%lld "
                "maxDelta=%lld target=%lld tight=%lld violations=%lld\n",
                n, k, R, parents.size(), transitions, maximum_delta,
                target_delta, tight_transitions, violations);
    if (maximum_delta > -1000000000) {
        std::printf("best parentX=%lld parent:", best_parent_x);
        print_set(best_parent);
        std::printf("added vertex: (");
        for (int position = 0; position < k; ++position)
            std::printf("%d%s", vertices[best_vertex][position],
                        position + 1 == k ? "" : ",");
        std::printf(")\n");
    }
    return violations == 0 ? 0 : 1;
}

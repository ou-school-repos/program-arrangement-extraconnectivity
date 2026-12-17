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
// Usage: collision_step_exhaustive n k R [--all] [--tight[=N]] [--split[=N]]
//
// `--all` prints up to five violating transitions. `--tight` prints every
// tight transition, with `--tight=N` limiting the output to the first N. Each
// record includes root overlaps and parent slice sizes.
//
// `--split[=N]` decomposes every step.  Write N_q(S) for the vertices outside
// S on the direction-q lines through S, and Ext(S) for their union.  Then
// X(S) = sum_q |N_q(S)| - |Ext(S)|, and for a step with p covered roots
//
//   delta_dir_q = n-k  if v's q-root is new,  -1  if it is covered,
//   delta_ext   = (new external vertices) - [p >= 1],
//   delta       = [p >= 1] - p + sum_{q new} c_q,
//
// where c_q counts vertices of v's new q-line already in Ext(S).  The tool
// checks this identity on every step and prints a histogram of sum c_q.  For
// each parent with a tight step it prints every step (tight and not) of that
// parent, up to N parents.
//
// Whenever a step joins a smaller slice and the large slice has a power-of-two
// size, the checker tests every hit for a large-slice witness (equivalently,
// pi_p(w) in pi_p(L)). The check runs with or without --split; SPLIT_SUMMARY
// reports its counts and the tool exits nonzero on any failure, including a
// failure of the split identity above.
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

// Number of bits in `value`; 0 for 0, where __builtin_clz is undefined.
int bit_length(unsigned value) {
    return value == 0 ? 0 : 32 - __builtin_clz(value);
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
bool show_split = false;
long long split_limit = -1;

std::vector<std::vector<int>> vertices;
std::vector<std::vector<int>> root_id;
std::vector<std::vector<std::uint64_t>> neighbor_masks;
std::vector<std::vector<int>> parents;
std::map<std::vector<int>, int> vertex_ids;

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

std::vector<std::uint64_t> external_mask(const std::vector<int> &chosen) {
    std::vector<std::uint64_t> external(word_count, 0);
    for (int vertex : chosen)
        for (int word = 0; word < word_count; ++word)
            external[word] |= neighbor_masks[vertex][word];
    for (int vertex : chosen)
        external[vertex >> 6] &= ~(std::uint64_t{1} << (vertex & 63));
    return external;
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
        std::fprintf(stderr,
                     "usage: %s n k R [--all] [--tight[=N]] [--split[=N]]\n",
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
        } else if (option == "--split") {
            show_split = true;
        } else if (option.rfind("--split=", 0) == 0) {
            show_split = true;
            char *end = nullptr;
            split_limit = std::strtoll(option.c_str() + 8, &end, 10);
            if (end == option.c_str() + 8 || *end != '\0' || split_limit < 0) {
                std::fprintf(stderr, "invalid split parent limit: %s\n",
                             option.c_str());
                return 2;
            }
        } else {
            std::fprintf(stderr, "unknown option: %s\n", option.c_str());
            return 2;
        }
    }
    if (R < 1) {
        std::fprintf(stderr, "R must be at least 1\n");
        return 2;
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
    target_delta = 1 + bit_length(static_cast<unsigned>(R - 1)) - 2 * p;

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
    long long split_identity_failures = 0;
    long long split_parents_shown = 0;
    long long projection_checks = 0;
    long long projection_failures = 0;
    std::map<long long, long long> sum_c_histogram;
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
        const std::vector<std::uint64_t> external = external_mask(parent);
        bool parent_tight = false;
        bool parent_has_slice_case = false;
        std::vector<std::string> split_lines;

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

            // Collisions c_q on each new line of v, and the identity check.
            std::vector<int> c(k, -1);
            std::vector<std::vector<int>> hit_vertices(k);
            long long sum_c = 0;
            for (int position = 0; position < k; ++position) {
                if (count[root_id[position][vertex]] >= 1)
                    continue;
                std::vector<int> used_symbols(n, 0);
                for (int other = 0; other < k; ++other)
                    if (other != position)
                        used_symbols[vertices[vertex][other]] = 1;
                c[position] = 0;
                std::vector<int> word = vertices[vertex];
                for (int symbol = 0; symbol < n; ++symbol) {
                    if (used_symbols[symbol] ||
                        symbol == vertices[vertex][position])
                        continue;
                    word[position] = symbol;
                    const int id = vertex_ids[word];
                    if (external[id >> 6] >> (id & 63) & 1) {
                        ++c[position];
                        hit_vertices[position].push_back(id);
                    }
                }
                sum_c += c[position];
            }
            const long long predicted = (p >= 1 ? 1 : 0) - p + sum_c;
            if (predicted != delta)
                ++split_identity_failures;
            ++sum_c_histogram[sum_c];
            if (delta == target_delta)
                parent_tight = true;

            // Check the projection form of the large-slice witness lemma even
            // when diagnostic output is disabled. A hit's p-projection must
            // occur among the large slice's p-projections.
            for (int position = 0; position < k; ++position) {
                std::map<int, int> child_slices;
                for (int member : parent)
                    ++child_slices[vertices[member][position]];
                ++child_slices[vertices[vertex][position]];
                if (child_slices.size() != 2)
                    continue;
                const int own_symbol = vertices[vertex][position];
                const int own_size = child_slices[own_symbol];
                int large_symbol = -1;
                int large_size = 0;
                for (const auto &[symbol, size] : child_slices)
                    if (symbol != own_symbol) {
                        large_symbol = symbol;
                        large_size = size;
                    }
                if (own_size <= 1 || large_size <= own_size ||
                    (large_size & (large_size - 1)) != 0)
                    continue;

                for (int q = 0; q < k; ++q) {
                    if (c[q] < 0)
                        continue;
                    for (int hit : hit_vertices[q]) {
                        ++projection_checks;
                        const bool projected_to_large = std::any_of(
                            parent.begin(), parent.end(), [&](int member) {
                                return vertices[member][position] ==
                                           large_symbol &&
                                       root_id[position][member] ==
                                           root_id[position][hit];
                            });
                        if (!projected_to_large) {
                            ++projection_failures;
                            if (projection_failures <= 5) {
                                std::printf(
                                    "PROJECTION_FAIL p=%d q=%d M=%d a=%d hit=",
                                    position, q, large_size, own_size);
                                print_vertex(hit);
                            }
                        }
                    }
                }
            }

            if (show_split) {
                std::string line =
                    "SPLIT delta=" + std::to_string(delta) +
                    (delta == target_delta
                         ? " tight"
                         : " slack=" + std::to_string(target_delta - delta)) +
                    " dir=(";
                for (int position = 0; position < k; ++position) {
                    if (position)
                        line += ",";
                    line += std::to_string(c[position] < 0 ? -1 : n - k);
                }
                line += ") c=(";
                for (int position = 0; position < k; ++position) {
                    if (position)
                        line += ",";
                    line += c[position] < 0 ? "-" : std::to_string(c[position]);
                }
                line += ") sum_c=" + std::to_string(sum_c);
                for (int position = 0; position < k; ++position) {
                    std::map<int, int> child_slices;
                    for (int member : parent)
                        ++child_slices[vertices[member][position]];
                    ++child_slices[vertices[vertex][position]];
                    if (child_slices.size() != 2)
                        continue;
                    const int own_symbol = vertices[vertex][position];
                    const int own_size = child_slices[own_symbol];
                    int large_symbol = -1;
                    int large_size = 0;
                    for (const auto &[symbol, size] : child_slices)
                        if (symbol != own_symbol) {
                            large_symbol = symbol;
                            large_size = size;
                        }
                    if (own_size <= 1 || large_size <= own_size)
                        continue;
                    parent_has_slice_case = true;

                    long long big_only_hits = 0;
                    long long own_only_hits = 0;
                    long long both_slice_hits = 0;
                    for (int q = 0; q < k; ++q) {
                        if (c[q] < 0)
                            continue;
                        for (int hit : hit_vertices[q]) {
                            bool has_big_witness = false;
                            bool has_own_witness = false;
                            for (int member : parent) {
                                if (!(neighbor_masks[hit][member >> 6] &
                                      (std::uint64_t{1} << (member & 63))))
                                    continue;
                                if (vertices[member][position] == large_symbol)
                                    has_big_witness = true;
                                if (vertices[member][position] == own_symbol)
                                    has_own_witness = true;
                            }
                            big_only_hits +=
                                has_big_witness && !has_own_witness;
                            own_only_hits +=
                                !has_big_witness && has_own_witness;
                            both_slice_hits +=
                                has_big_witness && has_own_witness;
                        }
                    }
                    line += " SRCp=" + std::to_string(position) + " sizes=(" +
                            std::to_string(large_size) + "," +
                            std::to_string(own_size) +
                            ") big_only=" + std::to_string(big_only_hits) +
                            " own_only=" + std::to_string(own_only_hits) +
                            " both=" + std::to_string(both_slice_hits);
                }
                line += " added=(";
                for (int position = 0; position < k; ++position)
                    line += std::to_string(vertices[vertex][position]) +
                            (position + 1 == k ? ")" : ",");
                split_lines.push_back(line);
            }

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
        if (show_split && (parent_tight || parent_has_slice_case) &&
            (split_limit < 0 || split_parents_shown < split_limit)) {
            ++split_parents_shown;
            std::printf("SPLIT_PARENT parentX=%lld slice_case=%d ", parent_x,
                        parent_has_slice_case);
            print_slices(parent);
            std::printf(" parent:");
            print_set(parent);
            for (const auto &line : split_lines)
                std::printf("%s\n", line.c_str());
        }
    }

    std::printf("SPLIT_SUMMARY R=%d bound_sum_c=%d identity_failures=%lld "
                "projection_checks=%lld projection_failures=%lld "
                "sum_c_histogram:",
                R, bit_length(static_cast<unsigned>(R - 1)) - p,
                split_identity_failures, projection_checks,
                projection_failures);
    for (const auto &entry : sum_c_histogram)
        std::printf(" %lld:%lld", entry.first, entry.second);
    std::printf("\n");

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
    return violations == 0 && split_identity_failures == 0 &&
                   projection_failures == 0
               ? 0
               : 1;
}

// Exhaustive search for maximum-defect R-sets in A(n,k), with no
// shellability assumption.
//
// The repository's max_defect_audit.py grows sets only through
// maximum-defect prefixes. This tool instead enumerates every R-subset of
// A(n,k), prunes on the monotone root count U, and reports:
//   * the number of maximum-defect sets (D = E_seq(R)),
//   * the number of such sets that are not one-step shellable,
//   * the maximum collision excess X, compared with Hamming X_H.
// A set is one-step shellable if some vertex has exactly popcount(R-1)
// shared roots; by E_seq(R)-E_seq(R-1)=popcount(R-1), removing that vertex
// leaves a maximum-defect (R-1)-set.
//
// Usage: max_defect_exhaustive n k R [--all] [--binary] [--orbits] [--dump-max]
//   --orbits  also count maximum-defect sets and leftover checks up to the
//             symmetry group S_n x S_k (symbols x positions).
//
// A(6,3) R=6 is feasible in a few seconds.  Larger hosts grow quickly.

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <iterator>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>

namespace {

long long e_seq(int size) {
    long long total = 0;
    for (int value = 0; value < size; ++value)
        total += __builtin_popcount(static_cast<unsigned>(value));
    return total;
}

long long c_constant(int size) {
    long long total = 0;
    for (int value = 1; value < size; ++value)
        total += 32 - __builtin_clz(static_cast<unsigned>(value));
    return (size - 1) + total - e_seq(size);
}

int n;
int k;
int R;
int vertex_count;
int word_count;
long long target_defect;
long long target_roots;
long long hamming_collisions;
long long maximum_collisions = -1;
long long maximum_defect_sets = 0;
long long nonshellable_sets = 0;
long long slice_defect_failures = 0;
long long projection_nesting_failures = 0;
long long slice_size_equality_failures = 0;
long long uncovered_removable_failures = 0;
long long uncovered_removable_checks = 0;
long long leftover_shape_failures = 0;
long long leftover_qM_failures = 0;
bool verbose = false;
bool dump_max_defect_sets = false;
int maximum_fiber_size = 1 << 30;
bool above_target_found = false;
long long above_target_defect = 0;
std::vector<int> above_target_set;

std::vector<std::vector<int>> vertices;
std::vector<std::vector<int>> root_id; // [coordinate][vertex]
std::vector<std::vector<std::uint64_t>> neighbor_masks;
std::vector<int> best_set;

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

    bool can_add(int vertex) const {
        if (maximum_fiber_size >= R)
            return true;
        return !std::any_of(root_id.begin(), root_id.end(),
                            [&](const auto &coordinate_roots) {
                                return multiplicity[coordinate_roots[vertex]] >=
                                       maximum_fiber_size;
                            });
    }
};

void print_set(const std::vector<int> &chosen);

// Orbit counting under the symmetry group S_n (symbols) x S_k (positions).
bool count_orbits = false;
std::vector<std::vector<int>> symbol_perms;
std::vector<std::vector<int>> position_perms;
std::set<std::vector<long long>> orbit_representatives;
std::set<std::vector<long long>> leftover_set_orbit_representatives;

std::vector<long long> canonical_form(const std::vector<int> &chosen) {
    std::vector<long long> best;
    std::vector<long long> codes(chosen.size());
    for (const auto &pperm : position_perms) {
        for (const auto &sperm : symbol_perms) {
            for (std::size_t index = 0; index < chosen.size(); ++index) {
                codes[index] = std::accumulate(
                    pperm.begin(), pperm.end(), 0LL,
                    [&](long long code, int position) {
                        return code * n +
                               sperm[vertices[chosen[index]][position]];
                    });
            }
            std::sort(codes.begin(), codes.end());
            if (best.empty() || codes < best)
                best = codes;
        }
    }
    return best;
}

void consider(const std::vector<int> &chosen, const State &state) {
    const long long defect = static_cast<long long>(R) * k - state.roots;
    if (defect > target_defect) {
        above_target_found = true;
        above_target_defect = defect;
        above_target_set = chosen;
        return;
    }
    if (defect != target_defect)
        return;

    ++maximum_defect_sets;
    if (dump_max_defect_sets) {
        std::printf("MAXSET");
        print_set(chosen);
    }
    if (count_orbits)
        orbit_representatives.insert(canonical_form(chosen));

    bool all_slices_max_defect = true;
    bool all_projections_nested = true;
    bool all_slice_sizes_tight = true;
    for (int position = 0; position < k; ++position) {
        std::map<int, std::vector<int>> slices;
        for (int vertex : chosen)
            slices[vertices[vertex][position]].push_back(vertex);

        int largest_slice_size = 0;
        int largest_slice_count = 0;
        long long sum_slice_defects = 0;
        bool this_coordinate_slices_max_defect = true;
        for (const auto &[symbol, slice] : slices) {
            (void)symbol;
            const int slice_size = static_cast<int>(slice.size());
            sum_slice_defects += e_seq(slice_size);
            if (slice_size > largest_slice_size) {
                largest_slice_size = slice_size;
                largest_slice_count = 1;
            } else if (slice_size == largest_slice_size) {
                ++largest_slice_count;
            }

            int slice_roots = 0;
            for (int other_position = 0; other_position < k; ++other_position) {
                if (other_position == position)
                    continue;
                std::set<int> roots;
                std::transform(slice.begin(), slice.end(),
                               std::inserter(roots, roots.end()),
                               [&](int vertex) {
                                   return root_id[other_position][vertex];
                               });
                slice_roots += static_cast<int>(roots.size());
            }
            const int slice_defect = slice_size * (k - 1) - slice_roots;
            if (slice_defect != e_seq(slice_size)) {
                this_coordinate_slices_max_defect = false;
                all_slices_max_defect = false;
            }
        }

        std::set<int> largest_projection;
        for (const auto &[symbol, slice] : slices) {
            (void)symbol;
            if (static_cast<int>(slice.size()) == largest_slice_size) {
                std::transform(
                    slice.begin(), slice.end(),
                    std::inserter(largest_projection, largest_projection.end()),
                    [&](int vertex) { return root_id[position][vertex]; });
                break;
            }
        }
        bool this_coordinate_nested = true;
        for (const auto &[symbol, slice] : slices) {
            (void)symbol;
            for (int vertex : slice)
                if (largest_projection.find(root_id[position][vertex]) ==
                    largest_projection.end()) {
                    this_coordinate_nested = false;
                    all_projections_nested = false;
                }
        }

        if (sum_slice_defects + R - largest_slice_size != e_seq(R))
            all_slice_sizes_tight = false;
        if (static_cast<int>(largest_projection.size()) != largest_slice_size ||
            largest_slice_count == 0) {
            all_projections_nested = false;
            this_coordinate_nested = false;
        }

        // Two-slice leftovers: (M,b), M>b, popcount(M-1)=popcount(R-1),
        // with no covered smaller-slice deletion. Check that the larger slice
        // supplies an uncovered vertex that is removable inside that slice.
        if (slices.size() == 2 && largest_slice_count == 1 &&
            this_coordinate_nested && this_coordinate_slices_max_defect &&
            sum_slice_defects + R - largest_slice_size == e_seq(R)) {
            const int M = largest_slice_size;
            const std::vector<int> *larger = nullptr;
            const std::vector<int> *smaller = nullptr;
            for (const auto &[symbol, slice] : slices) {
                (void)symbol;
                if (static_cast<int>(slice.size()) == M)
                    larger = &slice;
                else
                    smaller = &slice;
            }
            if (larger != nullptr && smaller != nullptr) {
                const int b = static_cast<int>(smaller->size());
                const int q = __builtin_popcount(static_cast<unsigned>(R - 1));
                const int qM = __builtin_popcount(static_cast<unsigned>(M - 1));
                const int qb = __builtin_popcount(static_cast<unsigned>(b - 1));
                if (M > b && qb + 1 != q) {
                    ++uncovered_removable_checks;
                    // EqPair_leftover_low_block (Lean) proves qM == q once the
                    // smaller slice is not a covered deletion. Treat a mismatch
                    // as a failure rather than silently skipping the case.
                    if (qM != q) {
                        ++leftover_qM_failures;
                        std::printf("LEFTOVER_QM_FAIL position=%d M=%d b=%d "
                                    "set:",
                                    position, M, b);
                        print_set(chosen);
                    } else {
                        if (count_orbits)
                            leftover_set_orbit_representatives.insert(
                                canonical_form(chosen));
                        // Lemma B same-block shape: T <= b < M < 2T.
                        const int T =
                            1 << (31 - __builtin_clz(static_cast<unsigned>(b)));
                        if (!(T <= b && M < 2 * T)) {
                            ++leftover_shape_failures;
                            std::printf("LEFTOVER_SHAPE_FAIL position=%d M=%d "
                                        "b=%d set:",
                                        position, M, b);
                            print_set(chosen);
                        }
                        std::set<int> smaller_projection;
                        std::transform(smaller->begin(), smaller->end(),
                                       std::inserter(smaller_projection,
                                                     smaller_projection.end()),
                                       [&](int vertex) {
                                           return root_id[position][vertex];
                                       });
                        bool found = false;
                        for (int vertex : *larger) {
                            if (smaller_projection.count(
                                    root_id[position][vertex]))
                                continue;
                            int shared_roots = 0;
                            for (int other_position = 0; other_position < k;
                                 ++other_position) {
                                if (other_position == position)
                                    continue;
                                const int root =
                                    root_id[other_position][vertex];
                                const auto count = std::count_if(
                                    larger->begin(), larger->end(),
                                    [&](int other) {
                                        return root_id[other_position][other] ==
                                               root;
                                    });
                                if (count >= 2)
                                    ++shared_roots;
                            }
                            if (shared_roots == qM) {
                                found = true;
                                break;
                            }
                        }
                        if (!found) {
                            ++uncovered_removable_failures;
                            if (uncovered_removable_failures <= 5) {
                                std::printf(
                                    "LEFTOVER_FAIL position=%d M=%d b=%d "
                                    "set:",
                                    position, M, b);
                                print_set(chosen);
                            }
                        }
                    }
                }
            }
        }
    }
    if (!all_slices_max_defect)
        ++slice_defect_failures;
    if (!all_projections_nested)
        ++projection_nesting_failures;
    if (!all_slice_sizes_tight)
        ++slice_size_equality_failures;

    std::vector<std::uint64_t> external(word_count, 0);
    for (int vertex : chosen)
        for (int word = 0; word < word_count; ++word)
            external[word] |= neighbor_masks[vertex][word];
    for (int vertex : chosen)
        external[vertex >> 6] &= ~(std::uint64_t{1} << (vertex & 63));

    long long boundary = 0;
    for (std::uint64_t word : external)
        boundary += __builtin_popcountll(word);

    const long long collisions =
        static_cast<long long>(state.roots) * (n - k + 1) -
        static_cast<long long>(R) * k - boundary;

    if (collisions > maximum_collisions) {
        maximum_collisions = collisions;
        best_set = chosen;
    }

    if (collisions > hamming_collisions) {
        std::printf("COUNTEREXAMPLE X=%lld > XH=%lld D=%lld set:", collisions,
                    hamming_collisions, defect);
        for (int vertex : chosen) {
            std::printf(" (");
            for (int position = 0; position < k; ++position)
                std::printf("%d%s", vertices[vertex][position],
                            position + 1 == k ? "" : ",");
            std::printf(")");
        }
        std::printf("\n");
        std::exit(1);
    }

    const int needed = __builtin_popcount(static_cast<unsigned>(R - 1));
    bool shellable = false;
    for (int vertex : chosen) {
        const int shared = static_cast<int>(std::count_if(
            root_id.begin(), root_id.end(), [&](const auto &coordinate_roots) {
                return state.multiplicity[coordinate_roots[vertex]] >= 2;
            }));
        if (shared == needed) {
            shellable = true;
            break;
        }
    }

    if (!shellable) {
        ++nonshellable_sets;
        if (verbose && nonshellable_sets <= 5) {
            std::printf("NONSHELL D=%lld X=%lld set:", defect, collisions);
            for (int vertex : chosen) {
                std::printf(" (");
                for (int position = 0; position < k; ++position)
                    std::printf("%d%s", vertices[vertex][position],
                                position + 1 == k ? "" : ",");
                std::printf(")");
            }
            std::printf("\n");
        }
    }
}

void search(int start, std::vector<int> &chosen, State &state) {
    if (above_target_found)
        return;
    if (state.roots > target_roots)
        return;
    if (static_cast<int>(chosen.size()) == R) {
        consider(chosen, state);
        return;
    }

    const int remaining = R - static_cast<int>(chosen.size());
    // Skipped under a fiber cap (--binary): the consecutive-vertex witness
    // may violate the cap, so enumerate through can_add instead.
    if (maximum_fiber_size >= R && state.roots + remaining * k < target_roots) {
        // Every completion of this prefix has defect above E(R). Build one
        // valid completion so the search reports an explicit witness.
        std::vector<int> witness = chosen;
        State witness_state = state;
        for (int vertex = start; vertex < start + remaining; ++vertex) {
            witness.push_back(vertex);
            witness_state.add(vertex, 1);
        }
        consider(witness, witness_state);
        return;
    }

    for (int vertex = start;
         vertex + remaining <= vertex_count && !above_target_found; ++vertex) {
        if (!state.can_add(vertex))
            continue;
        chosen.push_back(vertex);
        state.add(vertex, 1);
        search(vertex + 1, chosen, state);
        state.add(vertex, -1);
        chosen.pop_back();
    }
}

void print_set(const std::vector<int> &chosen) {
    for (int vertex : chosen) {
        std::printf(" (");
        for (int position = 0; position < k; ++position)
            std::printf("%d%s", vertices[vertex][position],
                        position + 1 == k ? "" : ",");
        std::printf(")");
    }
    std::printf("\n");
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 4) {
        std::fprintf(
            stderr,
            "usage: %s n k R [--all] [--binary] [--orbits] [--dump-max]\n",
            argv[0]);
        return 2;
    }

    n = std::atoi(argv[1]);
    k = std::atoi(argv[2]);
    R = std::atoi(argv[3]);
    for (int arg = 4; arg < argc; ++arg) {
        const std::string option = argv[arg];
        if (option == "--all")
            verbose = true;
        else if (option == "--binary")
            maximum_fiber_size = 2;
        else if (option == "--orbits")
            count_orbits = true;
        else if (option == "--dump-max")
            dump_max_defect_sets = true;
        else {
            std::fprintf(stderr, "unknown option: %s\n", option.c_str());
            return 2;
        }
    }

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

    target_defect = e_seq(R);
    target_roots = static_cast<long long>(R) * k - target_defect;
    hamming_collisions = c_constant(R) - e_seq(R);

    std::fprintf(stderr, "A(%d,%d) R=%d vertices=%d E=%lld XH=%lld\n", n, k, R,
                 vertex_count, target_defect, hamming_collisions);

    if (count_orbits) {
        std::vector<int> perm(n);
        for (int symbol = 0; symbol < n; ++symbol)
            perm[symbol] = symbol;
        do
            symbol_perms.push_back(perm);
        while (std::next_permutation(perm.begin(), perm.end()));
        perm.assign(k, 0);
        for (int position = 0; position < k; ++position)
            perm[position] = position;
        do
            position_perms.push_back(perm);
        while (std::next_permutation(perm.begin(), perm.end()));
    }

    State state;
    state.multiplicity.assign(root_count, 0);
    std::vector<int> chosen;
    search(0, chosen, state);

    if (above_target_found) {
        std::printf("COUNTEREXAMPLE D=%lld > E=%lld set:", above_target_defect,
                    target_defect);
        print_set(above_target_set);
        return 1;
    }

    std::printf("RESULT n=%d k=%d R=%d vertices=%d maxD_sets=%lld "
                "nonshell=%lld maxX=%lld XH=%lld sliceDfail=%lld "
                "nestfail=%lld sizeEqfail=%lld leftover_checks=%lld "
                "leftover_fail=%lld leftover_shape_fail=%lld "
                "leftover_qM_fail=%lld\n",
                n, k, R, vertex_count, maximum_defect_sets, nonshellable_sets,
                maximum_collisions, hamming_collisions, slice_defect_failures,
                projection_nesting_failures, slice_size_equality_failures,
                uncovered_removable_checks, uncovered_removable_failures,
                leftover_shape_failures, leftover_qM_failures);
    if (count_orbits)
        std::printf("ORBITS maxD_orbits=%zu leftover_set_orbits=%zu "
                    "(group S_%d x S_%d)\n",
                    orbit_representatives.size(),
                    leftover_set_orbit_representatives.size(), n, k);
    if (maximum_collisions >= 0) {
        std::printf("best:");
        print_set(best_set);
    }
    return 0;
}

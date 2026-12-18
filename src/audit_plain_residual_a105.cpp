// Unified reproducible arithmetic audits for the A(10,5) plain residue,
// A(9,4) middle range, and A(10,5) post-cascade window. Profile tables and
// closedTargetsAll are read directly from Lean definitions. These finite
// arithmetic checks do not prove graph-level hypotheses.

#include <algorithm>
#include <fstream>
#include <iostream>
#include <map>
#include <regex>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

namespace {

using Profile = std::map<int, int>;
using Target = std::pair<int, std::vector<int>>;

std::string read_file(const std::string &path) {
    std::ifstream input(path);
    if (!input)
        throw std::runtime_error("cannot read " + path);
    std::ostringstream contents;
    contents << input.rdbuf();
    return contents.str();
}

// Parses a Lean `ℕ → ℕ` match whose arms are all numeric literals, closed by
// exactly `fallback`. Any other line is rejected rather than partially read.
Profile parse_nat_function(const std::string &source, const std::string &name,
                           const std::string &fallback) {
    const std::string marker = "def " + name + " : ℕ → ℕ";
    const std::size_t start = source.find(marker);
    if (start == std::string::npos)
        throw std::runtime_error("Lean definition not found: " + name +
                                 " in source text of " +
                                 std::to_string(source.size()) + " bytes");
    const std::size_t end = source.find("\n\n", start);
    if (end == std::string::npos)
        throw std::runtime_error("cannot delimit Lean definition: " + name);
    const std::string block = source.substr(start, end - start);
    const std::regex row(R"(\s*\|\s*(\d+)\s*=>\s*(\d+)\s*(?:--.*)?)");
    std::istringstream lines(block);
    std::string line;
    std::getline(lines, line);
    if (line != marker)
        throw std::runtime_error("unsupported Lean definition header: " + line);
    bool closed_by_fallback = false;
    Profile result;
    while (std::getline(lines, line)) {
        const std::size_t first = line.find_first_not_of(" \t");
        const std::size_t last = line.find_last_not_of(" \t");
        const std::string text = first == std::string::npos
                                     ? std::string()
                                     : line.substr(first, last - first + 1);
        std::smatch match;
        if (!closed_by_fallback && text == fallback) {
            closed_by_fallback = true;
        } else if (!closed_by_fallback && std::regex_match(line, match, row)) {
            const int key = std::stoi(match[1].str());
            const int value = std::stoi(match[2].str());
            if (!result.emplace(key, value).second)
                throw std::runtime_error("duplicate profile entry in " + name);
        } else {
            throw std::runtime_error("unsupported line in " + name + ": " +
                                     line);
        }
    }
    if (!closed_by_fallback)
        throw std::runtime_error("expected final arm `" + fallback + "` in " +
                                 name);
    if (result.empty())
        throw std::runtime_error("no numeric entries parsed from " + name);
    return result;
}

Profile merge_profiles(const Profile &fallback, const Profile &overrides,
                       int max_size) {
    Profile result;
    for (int size = 0; size <= max_size; ++size) {
        const auto override_it = overrides.find(size);
        const auto fallback_it = fallback.find(size);
        if (size == 0) {
            result.emplace(size, 0);
        } else if (override_it != overrides.end()) {
            result.emplace(size, override_it->second);
        } else if (fallback_it != fallback.end()) {
            result.emplace(size, fallback_it->second);
        } else {
            throw std::runtime_error("missing Lean profile entry at size " +
                                     std::to_string(size));
        }
    }
    return result;
}

std::set<Target> parse_closed_targets(const std::string &source) {
    const std::string marker = "def closedTargetsAll : List (ℕ × List ℕ) := [";
    const std::size_t start = source.find(marker);
    if (start == std::string::npos)
        throw std::runtime_error("closedTargetsAll definition not found");
    const std::size_t end = source.find("]\n", start + marker.size());
    if (end == std::string::npos)
        throw std::runtime_error("cannot delimit closedTargetsAll");
    const std::size_t entries_start = start + marker.size();
    const std::string block = source.substr(entries_start, end - entries_start);
    const std::regex row(
        R"(\(\s*(\d+)\s*,\s*\[\s*([0-9]+(?:\s*,\s*[0-9]+)*)?\s*\]\s*\))");
    std::set<Target> result;
    std::size_t cursor = 0;
    bool first_entry = true;
    for (std::sregex_iterator it(block.begin(), block.end(), row), last;
         it != last; ++it) {
        const std::size_t match_start =
            static_cast<std::size_t>(it->position());
        const std::string gap = block.substr(cursor, match_start - cursor);
        const std::string separator =
            std::regex_replace(gap, std::regex(R"(^\s+|\s+$)"), "");
        if ((first_entry && !separator.empty()) ||
            (!first_entry && separator != ","))
            throw std::runtime_error("invalid separator in closedTargetsAll: " +
                                     gap);
        first_entry = false;
        cursor = match_start + static_cast<std::size_t>(it->length());
        const int largest = std::stoi((*it)[1].str());
        std::vector<int> sizes;
        std::istringstream values((*it)[2].str());
        std::string token;
        while (std::getline(values, token, ',')) {
            const std::string digits =
                std::regex_replace(token, std::regex(R"(\s)"), "");
            if (!digits.empty())
                sizes.push_back(std::stoi(digits));
        }
        if (!result.emplace(largest, std::move(sizes)).second)
            throw std::runtime_error("duplicate closedTargetsAll entry");
    }
    if (block.substr(cursor).find_first_not_of(" \t\r\n") != std::string::npos)
        throw std::runtime_error("unparsed trailing text in closedTargetsAll");
    if (result.empty())
        throw std::runtime_error("no closedTargetsAll entries parsed");
    return result;
}

int clipped_sub(int left, int right) { return std::max(0, left - right); }

int plain_bound(int slice_count, int child_degree, int volume,
                const std::vector<int> &parts, int pool,
                const Profile &profile) {
    int base_sum = 0;
    int useful_sum = 0;
    for (const int size : parts) {
        // `plainBoundListFull` explicitly assigns profile value zero to an
        // empty slice, even when the supplied profile function is nonzero at 0.
        int phi = 0;
        if (size != 0) {
            const auto it = profile.find(size);
            if (it == profile.end())
                throw std::runtime_error("missing profile value for slice " +
                                         std::to_string(size));
            phi = it->second;
        }
        const int base =
            std::max(clipped_sub(phi + size, pool), clipped_sub(phi, pool));
        const int useful =
            std::min(pool - size, clipped_sub(pool + base, phi + size));
        base_sum += base;
        useful_sum += useful;
    }
    return (slice_count - child_degree) * pool - volume + base_sum +
           clipped_sub(child_degree * pool, useful_sum);
}

template <typename F>
void for_each_partition(int remaining, int max_part, int slots,
                        std::vector<int> &current, F &&visit) {
    if (remaining == 0) {
        visit(current);
        return;
    }
    if (slots == 0)
        return;
    const int top = std::min(remaining, max_part);
    for (int value = top; value >= 1; --value) {
        current.push_back(value);
        for_each_partition(remaining - value, value, slots - 1, current, visit);
        current.pop_back();
    }
}

int minimum_feasible_pool(int volume, int largest, int slice_capacity) {
    return std::max(largest, (volume + slice_capacity - 1) / slice_capacity);
}

struct ResidueRow {
    int bound = 0;
    std::vector<int> partition;
    int pool = 0;
};

bool row_less(const ResidueRow &left, const ResidueRow &right) {
    return std::tie(left.bound, left.partition, left.pool) <
           std::tie(right.bound, right.partition, right.pool);
}

std::vector<int> padded(const std::vector<int> &parts, int count) {
    std::vector<int> result = parts;
    result.resize(static_cast<std::size_t>(count), 0);
    return result;
}

void audit_a105(const Profile &profile, const std::set<Target> &closed) {
    constexpr int volume = 26;
    constexpr int slice_count = 10;
    constexpr int capacity = 6;
    constexpr int threshold = 298;
    std::size_t omitted_shapes = 0;
    std::size_t easy_shapes = 0;
    std::size_t low_pairs = 0;
    std::vector<ResidueRow> weakest;
    std::vector<int> parts;

    for_each_partition(
        volume, volume, slice_count, parts, [&](const std::vector<int> &part) {
            const Target key{part.front(), padded(part, slice_count)};
            if (closed.find(key) != closed.end())
                return;
            ++omitted_shapes;
            bool has_low_state = false;
            const int first_pool =
                minimum_feasible_pool(volume, part.front(), capacity);
            for (int pool = first_pool; pool <= volume; ++pool) {
                const int bound =
                    plain_bound(slice_count, 4, volume,
                                padded(part, slice_count), pool, profile);
                if (bound < threshold) {
                    has_low_state = true;
                    ++low_pairs;
                    weakest.push_back({bound, part, pool});
                }
            }
            if (!has_low_state)
                ++easy_shapes;
        });

    std::sort(weakest.begin(), weakest.end(), row_less);
    std::cout << "A(10,5), R=26 plain-bound audit (Lean phi94ext)\n"
              << "closedTargetsAll entries: " << closed.size() << '\n'
              << "omitted shapes: " << omitted_shapes << '\n'
              << "omitted shapes with no sub-298 feasible state: "
              << easy_shapes << '\n'
              << "sub-298 feasible (shape,P) states: " << low_pairs << '\n'
              << "weakest states (bound, partition, P, deficit):\n";
    const std::size_t shown = std::min<std::size_t>(15, weakest.size());
    for (std::size_t i = 0; i < shown; ++i) {
        const ResidueRow &row = weakest[i];
        std::cout << "  " << row.bound << "  (";
        for (std::size_t j = 0; j < row.partition.size(); ++j) {
            if (j != 0)
                std::cout << ',';
            std::cout << row.partition[j];
        }
        std::cout << ")  P=" << row.pool
                  << "  deficit=" << threshold - row.bound << '\n';
    }
}

void audit_a94_middle(const Profile &profile) {
    constexpr int slice_count = 9;
    constexpr int child_degree = 3;
    constexpr int max_slice = 22;
    constexpr int max_pool_checked = 31;
    constexpr int target = 149;
    std::vector<int> parts;
    std::size_t feasible_states = 0;
    bool passed = true;
    std::cout << "\nA(9,4) middle-range plain-bound check (Lean phi83better)\n";
    for (int volume = 27; volume <= 38; ++volume) {
        int best = 1'000'000;
        std::vector<int> best_part;
        int best_pool = 0;
        for_each_partition(
            volume, max_slice, slice_count, parts,
            [&](const std::vector<int> &part) {
                const int first_pool =
                    minimum_feasible_pool(volume, part.front(), 6);
                const int last_pool = std::min(volume, max_pool_checked);
                for (int pool = first_pool; pool <= last_pool; ++pool) {
                    const int bound =
                        plain_bound(slice_count, child_degree, volume,
                                    padded(part, slice_count), pool, profile);
                    ++feasible_states;
                    if (bound < best) {
                        best = bound;
                        best_part = part;
                        best_pool = pool;
                    }
                }
            });
        if (best < target)
            passed = false;
        std::cout << "  R=" << volume << " min=" << best << " at (";
        for (std::size_t j = 0; j < best_part.size(); ++j) {
            if (j != 0)
                std::cout << ',';
            std::cout << best_part[j];
        }
        std::cout << "), P=" << best_pool << '\n';
    }
    std::cout << "states checked with P<=31: " << feasible_states << '\n'
              << "arithmetic threshold 149: " << (passed ? "PASS" : "FAIL")
              << " (finite arithmetic only; Lean proof still required)\n";
    if (!passed)
        throw std::runtime_error("A(9,4) middle-range arithmetic check failed");
}

Profile two_piece_phi83_envelope() {
    Profile result{{0, 0}, {1, 15}, {2, 24}};
    for (int size = 3; size <= 22; ++size)
        result.emplace(size, 2 * size + 26);
    return result;
}

void audit_a94_middle_envelope(const Profile &actual) {
    constexpr int slice_count = 9;
    constexpr int child_degree = 3;
    constexpr int max_slice = 22;
    constexpr int max_pool_checked = 31;
    constexpr int target = 149;
    const Profile envelope = two_piece_phi83_envelope();
    for (int size = 1; size <= max_slice; ++size) {
        const auto it = actual.find(size);
        if (it == actual.end() || envelope.at(size) > it->second)
            throw std::runtime_error(
                "two-piece envelope is not a lower bound on phi83better");
    }
    std::vector<int> parts;
    int overall_min = 1'000'000;
    std::vector<int> best_part;
    int best_pool = 0;
    int best_volume = 0;
    std::size_t states = 0;
    for (int volume = 27; volume <= 38; ++volume) {
        for_each_partition(
            volume, max_slice, slice_count, parts,
            [&](const std::vector<int> &part) {
                const int first_pool =
                    minimum_feasible_pool(volume, part.front(), 6);
                const int last_pool = std::min(volume, max_pool_checked);
                for (int pool = first_pool; pool <= last_pool; ++pool) {
                    const int bound =
                        plain_bound(slice_count, child_degree, volume,
                                    padded(part, slice_count), pool, envelope);
                    if (bound < overall_min) {
                        overall_min = bound;
                        best_part = part;
                        best_pool = pool;
                        best_volume = volume;
                    }
                    ++states;
                }
            });
    }
    const bool passed = overall_min >= target;
    std::cout << "\nA(9,4) middle-range two-piece envelope check\n"
              << "envelope <= phi83better on 1..22: PASS\n"
              << "phi(1)=15, phi(2)=24, phi(q)=2q+26 for q>=3\n"
              << "states checked: " << states
              << ", overall minimum=" << overall_min << " at R=" << best_volume
              << " (";
    for (std::size_t i = 0; i < best_part.size(); ++i) {
        if (i != 0)
            std::cout << ',';
        std::cout << best_part[i];
    }
    std::cout << "), P=" << best_pool
              << "\nthreshold 149: " << (passed ? "PASS" : "FAIL")
              << " (finite arithmetic only; Lean proof still required)\n";
    if (!passed)
        throw std::runtime_error(
            "A(9,4) two-piece-envelope arithmetic check failed");
}

void audit_a94_large_slices(const Profile &phi83better) {
    constexpr int slice_count = 9;
    constexpr int child_degree = 3;
    constexpr int target = 173;
    Profile conservative = phi83better;
    for (int size = 27; size <= 33; ++size)
        conservative.emplace(size, 0);
    std::vector<int> parts;
    std::cout << "\nA(9,4) R=27..33 check with no child-profile assumption "
                 "above 26\n";
    for (int volume = 27; volume <= 33; ++volume) {
        int best = 1'000'000;
        std::vector<int> best_part;
        int best_pool = 0;
        for_each_partition(
            volume, volume, slice_count, parts,
            [&](const std::vector<int> &part) {
                const int first_pool =
                    minimum_feasible_pool(volume, part.front(), 6);
                for (int pool = first_pool; pool <= volume; ++pool) {
                    const int bound = plain_bound(
                        slice_count, child_degree, volume,
                        padded(part, slice_count), pool, conservative);
                    if (bound < best) {
                        best = bound;
                        best_part = part;
                        best_pool = pool;
                    }
                }
            });
        std::cout << "  R=" << volume << " min=" << best << " at (";
        for (std::size_t i = 0; i < best_part.size(); ++i) {
            if (i != 0)
                std::cout << ',';
            std::cout << best_part[i];
        }
        std::cout << "), P=" << best_pool
                  << (best >= target ? " PASS" : " below 173") << '\n';
    }
}

Profile plain_recursion_profile(int slice_count, int child_degree, int max_size,
                                const Profile &child_profile) {
    Profile result{{0, 0}};
    std::vector<int> parts;
    for (int volume = 1; volume <= max_size; ++volume) {
        int best = 1'000'000;
        for_each_partition(
            volume, volume, slice_count, parts,
            [&](const std::vector<int> &part) {
                const int first_pool =
                    minimum_feasible_pool(volume, part.front(), 6);
                for (int pool = first_pool; pool <= volume; ++pool)
                    best = std::min(best, plain_bound(slice_count, child_degree,
                                                      volume,
                                                      padded(part, slice_count),
                                                      pool, child_profile));
            });
        result.emplace(volume, best);
    }
    return result;
}

void audit_a94_large_recursive(const Profile &phi83better) {
    constexpr int max_size = 33;
    Profile phi61{{0, 0}};
    for (int size = 1; size <= max_size; ++size)
        phi61.emplace(size, std::max(0, 6 - size));
    const Profile phi72 = plain_recursion_profile(7, 1, max_size, phi61);
    Profile phi83 = plain_recursion_profile(8, 2, max_size, phi72);
    for (int size = 1; size <= 26; ++size) {
        const auto it = phi83better.find(size);
        if (it != phi83better.end())
            phi83[size] = std::max(phi83[size], it->second);
    }

    std::cout << "\nRecursive plain lower profiles above the certified tables\n"
              << "A(7,2) R=27..33:";
    for (int size = 27; size <= max_size; ++size)
        std::cout << ' ' << phi72.at(size);
    std::cout << "\nA(8,3) R=27..33:";
    for (int size = 27; size <= max_size; ++size)
        std::cout << ' ' << phi83.at(size);
    std::cout << '\n';

    std::vector<int> parts;
    for (int volume = 27; volume <= max_size; ++volume) {
        int best = 1'000'000;
        std::vector<int> best_part;
        int best_pool = 0;
        for_each_partition(
            volume, volume, 9, parts, [&](const std::vector<int> &part) {
                const int first_pool =
                    minimum_feasible_pool(volume, part.front(), 6);
                for (int pool = first_pool; pool <= volume; ++pool) {
                    const int bound =
                        plain_bound(9, 3, volume, padded(part, 9), pool, phi83);
                    if (bound < best) {
                        best = bound;
                        best_part = part;
                        best_pool = pool;
                    }
                }
            });
        std::cout << "  A(9,4) R=" << volume << " min=" << best << " at (";
        for (std::size_t i = 0; i < best_part.size(); ++i) {
            if (i != 0)
                std::cout << ',';
            std::cout << best_part[i];
        }
        std::cout << "), P=" << best_pool << '\n';
    }
}

void audit_a105_window(const Profile &profile) {
    constexpr int slice_count = 10;
    constexpr int child_degree = 4;
    constexpr int max_slice = 26;
    constexpr int max_pool = 42;
    constexpr int fault_cap = 297;
    constexpr int threshold = 298;
    std::vector<int> parts;
    std::cout << "\nA(10,5) post-cascade arithmetic window (Lean phi94ext)\n";
    for (int volume = 27; volume <= 42; ++volume) {
        std::size_t fault_compatible = 0;
        std::size_t low_states = 0;
        int best_compatible = 1'000'000;
        std::vector<int> best_part;
        int best_pool = 0;
        for_each_partition(
            volume, max_slice, slice_count, parts,
            [&](const std::vector<int> &part) {
                int slice_boundary_sum = 0;
                for (const int size : part) {
                    const auto it = profile.find(size);
                    if (it == profile.end())
                        throw std::runtime_error("missing A94 profile entry");
                    slice_boundary_sum += it->second;
                }
                if (slice_boundary_sum > fault_cap)
                    return;
                const int first_pool =
                    minimum_feasible_pool(volume, part.front(), 6);
                for (int pool = first_pool; pool <= std::min(volume, max_pool);
                     ++pool) {
                    ++fault_compatible;
                    const int bound =
                        plain_bound(slice_count, child_degree, volume,
                                    padded(part, slice_count), pool, profile);
                    if (bound < threshold)
                        ++low_states;
                    if (bound < best_compatible) {
                        best_compatible = bound;
                        best_part = part;
                        best_pool = pool;
                    }
                }
            });
        std::cout << "  R=" << volume
                  << " compatible states=" << fault_compatible
                  << " sub-298=" << low_states << " min=" << best_compatible
                  << " at (";
        for (std::size_t i = 0; i < best_part.size(); ++i) {
            if (i != 0)
                std::cout << ',';
            std::cout << best_part[i];
        }
        std::cout << "), P=" << best_pool << '\n';
    }
}

void audit_envelope_sharpness(const Profile &phi83better) {
    // Part 1: test the general linear-envelope corollary on small abstract
    // slice systems.  The Lean theorems are envelope_le_plainBound and
    // envelope_pool_le_plainBound.  Here we only check the arithmetic.
    std::size_t linear_states = 0;
    std::size_t linear_equalities = 0;
    int linear_min_slack = 1'000'000;
    int linear_max_slack = 0;
    int linear_worst_volume = 0;
    int linear_worst_part = 0;
    int linear_worst_pool = 0;
    for (int slice_count = 3; slice_count <= 6; ++slice_count) {
        for (int child_degree = 1; child_degree < slice_count; ++child_degree) {
            for (int alpha = 0; alpha <= 3; ++alpha) {
                for (int beta = 0; beta <= 4; ++beta) {
                    Profile profile{{0, 0}};
                    for (int q = 1; q <= 12; ++q)
                        profile.emplace(q, alpha * q + beta);
                    std::vector<int> parts;
                    for (int volume = 1; volume <= 12; ++volume) {
                        for_each_partition(
                            volume, volume, slice_count, parts,
                            [&](const std::vector<int> &part) {
                                const int occupied =
                                    static_cast<int>(part.size());
                                const int last_pool = std::min(volume, 12);
                                for (int pool = part.front(); pool <= last_pool;
                                     ++pool) {
                                    const int bound = plain_bound(
                                        slice_count, child_degree, volume,
                                        padded(part, slice_count), pool,
                                        profile);
                                    int analytic =
                                        alpha * volume + beta * occupied;
                                    if (child_degree + occupied <=
                                        slice_count) {
                                        analytic += (slice_count -
                                                     child_degree - occupied) *
                                                    pool;
                                    }
                                    ++linear_states;
                                    const int slack = bound - analytic;
                                    if (slack < 0)
                                        throw std::runtime_error(
                                            "linear envelope bound exceeds "
                                            "plainBound");
                                    if (slack == 0) {
                                        ++linear_equalities;
                                    } else {
                                        if (slack > linear_max_slack) {
                                            linear_max_slack = slack;
                                            linear_worst_volume = volume;
                                            linear_worst_part = part.front();
                                            linear_worst_pool = pool;
                                        }
                                    }
                                    linear_min_slack =
                                        std::min(linear_min_slack, slack);
                                }
                            });
                    }
                }
            }
        }
    }
    std::cout
        << "\nGeneral linear-envelope sharpness check (small cases)\n"
        << "states checked: " << linear_states << '\n'
        << "minimum slack (exact - analytic): " << linear_min_slack << '\n'
        << "states with sharp equality: " << linear_equalities << '\n'
        << "largest positive gap: " << linear_max_slack
        << " at R=" << linear_worst_volume
        << " first-part=" << linear_worst_part << " P=" << linear_worst_pool
        << '\n'
        << "arithmetic soundness: PASS (Lean theorem gives the inequality)\n";

    // Part 2: test the piecewise A(9,4) envelope bound obtained from
    // phi(1) >= 15, phi(2) >= 24, phi(q) >= 2q+26 for q >= 3, together with
    // the absorption refinement for P <= 31.  This is the candidate short
    // analytic bound for R=27..38.
    constexpr int slice_count = 9;
    constexpr int child_degree = 3;
    constexpr int target = 149;
    Profile envelope_profile{{0, 0}};
    for (int size = 1; size <= 22; ++size) {
        const int envelope = size == 1 ? 15 : (size == 2 ? 24 : 2 * size + 26);
        envelope_profile.emplace(size, envelope);
        const auto it = phi83better.find(size);
        if (it == phi83better.end() || envelope > it->second)
            throw std::runtime_error(
                "piecewise envelope is not a lower bound on phi83better");
    }
    std::vector<int> parts;
    std::size_t piece_states = 0;
    int piece_min = 1'000'000;
    int piece_min_exact = 1'000'000;
    int piece_min_env_exact = 1'000'000;
    std::vector<int> piece_arg;
    int piece_arg_pool = 0;
    int piece_arg_volume = 0;
    bool absorption_ok = true;
    std::size_t absorption_failures = 0;
    for (int volume = 27; volume <= 38; ++volume) {
        for_each_partition(
            volume, 22, slice_count, parts, [&](const std::vector<int> &part) {
                int t = 0;
                int u = 0;
                int w = 0;
                for (const int size : part) {
                    if (size > 0)
                        ++t;
                    if (size == 1)
                        ++u;
                    if (size == 2)
                        ++w;
                }
                const int first_pool =
                    minimum_feasible_pool(volume, part.front(), 6);
                for (int pool = first_pool; pool <= 31; ++pool) {
                    const auto padded_part = padded(part, slice_count);
                    const int exact =
                        plain_bound(slice_count, child_degree, volume,
                                    padded_part, pool, phi83better);
                    const int env_exact =
                        plain_bound(slice_count, child_degree, volume,
                                    padded_part, pool, envelope_profile);
                    const int env_sum = 2 * volume + 26 * t - 13 * u - 6 * w;
                    const int u_lower =
                        u * std::max(0, pool - 16) + w * std::max(0, pool - 26);
                    int u_actual = 0;
                    for (const int size : padded_part) {
                        if (size == 0)
                            continue;
                        const int phi = phi83better.at(size);
                        u_actual += std::max(0, pool - size - phi);
                    }
                    if (u_lower > u_actual) {
                        absorption_ok = false;
                        ++absorption_failures;
                    }
                    const int pool_term_a =
                        (child_degree - slice_count + t) * pool;
                    const int analytic =
                        (slice_count - child_degree - t) * pool + env_sum +
                        std::max(u_lower, pool_term_a);
                    if (analytic > exact || analytic > env_exact)
                        throw std::runtime_error(
                            "piecewise A94 envelope bound exceeds plainBound");
                    ++piece_states;
                    if (analytic < piece_min) {
                        piece_min = analytic;
                        piece_min_exact = exact;
                        piece_min_env_exact = env_exact;
                        piece_arg = part;
                        piece_arg_pool = pool;
                        piece_arg_volume = volume;
                    }
                }
            });
    }
    std::cout << "\nA(9,4) R=27..38 piecewise-envelope analytic bound\n"
              << "envelope pointwise check on 1..22: PASS\n"
              << "absorption refinement on checked states: "
              << (absorption_ok ? "PASS" : "FAIL") << " ("
              << absorption_failures << " failures)\n"
              << "states checked (P<=31): " << piece_states << '\n'
              << "analytic minimum: " << piece_min
              << " at R=" << piece_arg_volume << " (";
    for (std::size_t i = 0; i < piece_arg.size(); ++i) {
        if (i != 0)
            std::cout << ',';
        std::cout << piece_arg[i];
    }
    std::cout << "), P=" << piece_arg_pool
              << " (exact plainBound with envelope there: "
              << piece_min_env_exact
              << "; with phi83better: " << piece_min_exact << ")\n"
              << "threshold " << target << ": "
              << (piece_min >= target ? "PASS" : "FAIL")
              << " (finite arithmetic only; Lean proof still required)\n";
    if (!absorption_ok || piece_min < target)
        throw std::runtime_error(
            "piecewise-envelope sharpness arithmetic check failed");
}

void usage(const char *program) {
    std::cerr << "usage: " << program
              << " [all|plain-residue|a94-middle|a94-envelope|a94-large|a94-"
                 "recursive|a105-window|envelope-sharpness]"
                 " [A105ProfileClosureResearch.lean]"
                 " [A105SliceClosureResearch.lean]"
                 " [A83ProfileResearch.lean]"
                 " [A94StateUniquenessResearch.lean]\n";
}

} // namespace

int main(int argc, char **argv) {
    try {
        const std::string mode = argc > 1 ? argv[1] : "all";
        if (mode == "-h" || mode == "--help") {
            usage(argv[0]);
            return 0;
        }
        if (argc > 6) {
            usage(argv[0]);
            return 2;
        }
        const std::string a105_profile =
            argc > 2 ? argv[2]
                     : "proofs/Arrangement/A105ProfileClosureResearch.lean";
        const std::string a105_slice =
            argc > 3 ? argv[3]
                     : "proofs/Arrangement/A105SliceClosureResearch.lean";
        const std::string a83_profile =
            argc > 4 ? argv[4] : "proofs/Arrangement/A83ProfileResearch.lean";
        const std::string a94_state =
            argc > 5 ? argv[5]
                     : "proofs/Arrangement/A94StateUniquenessResearch.lean";
        const std::string a105_profile_source = read_file(a105_profile);
        const std::string a105_slice_source = read_file(a105_slice);
        const std::string a83_profile_source = read_file(a83_profile);
        const std::string a94_state_source = read_file(a94_state);
        const Profile phi94small =
            parse_nat_function(a105_slice_source, "phi94small", "| _ => 0");
        const Profile phi94ext_overrides = parse_nat_function(
            a105_profile_source, "phi94ext", "| a => phi94small a");
        const Profile phi94ext =
            merge_profiles(phi94small, phi94ext_overrides, 26);
        const Profile phi83 =
            parse_nat_function(a94_state_source, "phi83", "| _ => 0");
        const Profile phi83better_overrides = parse_nat_function(
            a83_profile_source, "phi83better", "| a => phi83 a");
        const Profile phi83better =
            merge_profiles(phi83, phi83better_overrides, 26);
        const std::set<Target> closed =
            parse_closed_targets(a105_profile_source);

        std::cout << "Profiles parsed directly from Lean definitions.\n";
        if (mode == "all" || mode == "plain-residue")
            audit_a105(phi94ext, closed);
        if (mode == "all" || mode == "a94-middle")
            audit_a94_middle(phi83better);
        if (mode == "all" || mode == "a94-envelope")
            audit_a94_middle_envelope(phi83better);
        if (mode == "all" || mode == "a94-large")
            audit_a94_large_slices(phi83better);
        if (mode == "all" || mode == "a94-recursive")
            audit_a94_large_recursive(phi83better);
        if (mode == "all" || mode == "a105-window")
            audit_a105_window(phi94ext);
        if (mode == "all" || mode == "envelope-sharpness")
            audit_envelope_sharpness(phi83better);
        if (mode != "all" && mode != "plain-residue" && mode != "a94-middle" &&
            mode != "a94-envelope" && mode != "a94-large" &&
            mode != "a94-recursive" && mode != "a105-window" &&
            mode != "envelope-sharpness")
            throw std::runtime_error("unknown audit mode: " + mode);
    } catch (const std::exception &error) {
        std::cerr << "audit failed: " << error.what() << '\n';
        return 1;
    }
    return 0;
}

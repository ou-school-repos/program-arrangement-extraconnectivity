// Reproducible arithmetic audit for the A(10,5), R=26 plain residue and the
// A(9,4), R=27..38 middle-range slice check. Profile tables and
// closedTargetsAll are read directly from their Lean definitions, so there is
// no copied table. This verifies finite arithmetic only; it does not prove the
// graph lemmas.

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

Profile parse_nat_function(const std::string &source, const std::string &name) {
    const std::string marker = "def " + name + " : ℕ → ℕ";
    const std::size_t start = source.find(marker);
    if (start == std::string::npos)
        throw std::runtime_error("Lean definition not found: " + name);
    const std::size_t end = source.find("\n\n", start);
    if (end == std::string::npos)
        throw std::runtime_error("cannot delimit Lean definition: " + name);
    const std::string block = source.substr(start, end - start);
    const std::regex row(R"(\|\s*(\d+)\s*=>\s*(\d+))");
    Profile result;
    for (std::sregex_iterator it(block.begin(), block.end(), row), last;
         it != last; ++it) {
        const int key = std::stoi((*it)[1].str());
        const int value = std::stoi((*it)[2].str());
        if (!result.emplace(key, value).second)
            throw std::runtime_error("duplicate profile entry in " + name);
    }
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
    const std::string block = source.substr(start, end - start);
    const std::regex row(R"(\((\d+),\s*\[([0-9,\s]+)\]\))");
    std::set<Target> result;
    for (std::sregex_iterator it(block.begin(), block.end(), row), last;
         it != last; ++it) {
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
        const auto it = profile.find(size);
        if (it == profile.end())
            throw std::runtime_error("missing profile value for slice " +
                                     std::to_string(size));
        const int phi = it->second;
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

} // namespace

int main(int argc, char **argv) {
    try {
        if (argc != 5) {
            std::cerr
                << "usage: a105_slice_audit A105ProfileClosureResearch.lean "
                   "A105SliceClosureResearch.lean A83ProfileResearch.lean "
                   "A94StateUniquenessResearch.lean\n";
            return 2;
        }
        const std::string a105_profile = read_file(argv[1]);
        const std::string a105_slice = read_file(argv[2]);
        const std::string a83_profile = read_file(argv[3]);
        const Profile phi94small = parse_nat_function(a105_slice, "phi94small");
        const Profile phi94ext_overrides =
            parse_nat_function(a105_profile, "phi94ext");
        const Profile phi94ext =
            merge_profiles(phi94small, phi94ext_overrides, 26);
        const Profile phi83 = parse_nat_function(read_file(argv[4]), "phi83");
        const Profile phi83better_overrides =
            parse_nat_function(a83_profile, "phi83better");
        const Profile phi83better =
            merge_profiles(phi83, phi83better_overrides, 22);
        const std::set<Target> closed = parse_closed_targets(a105_profile);

        std::cout << "Profiles parsed directly from Lean definitions.\n";
        audit_a105(phi94ext, closed);
        audit_a94_middle(phi83better);
    } catch (const std::exception &error) {
        std::cerr << "audit failed: " << error.what() << '\n';
        return 1;
    }
    return 0;
}

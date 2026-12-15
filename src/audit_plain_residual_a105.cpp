// Audit the Lean plain-recursion residue for A(10,5), R=26.
//
// Reads the certified `phi94small`/`phi94ext` definitions and the explicit
// `closedTargetsAll` list directly from the Lean sources, enumerates the
// integer partitions of 26 into at most ten positive parts, and evaluates
// Lean's `plainBoundListFull 9 4 26 P target phi94ext` arithmetic.
//
// This checks arithmetic state coverage only; it does not enumerate graph
// subsets or prove the missing graph-level inequalities.
//
// Usage: ./bin/audit_plain_residual_a105
//          [--profile-file PATH] [--slice-file PATH] [--json]

#include <algorithm>
#include <array>
#include <cstddef>
#include <fstream>
#include <functional>
#include <iostream>
#include <regex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

constexpr int kDimension = 10;
constexpr int kTarget = 26;
constexpr int kThreshold = 298;
constexpr std::size_t kWeakLimit = 15;

using Slice = std::array<int, kDimension>;

std::string read_file(const std::string &path) {
    std::ifstream input(path);
    if (!input) {
        throw std::runtime_error("cannot open " + path);
    }
    std::ostringstream buffer;
    buffer << input.rdbuf();
    return buffer.str();
}

std::string between(const std::string &source, const std::string &start_marker,
                    const std::string &end_marker, const std::string &path) {
    const std::size_t start = source.find(start_marker);
    if (start == std::string::npos) {
        throw std::runtime_error("missing '" + start_marker + "' in " + path);
    }
    const std::size_t end = source.find(end_marker, start);
    if (end == std::string::npos) {
        throw std::runtime_error("missing '" + end_marker + "' in " + path);
    }
    return source.substr(start, end - start);
}

void parse_arrow_values(const std::string &source, const std::string &marker,
                        const std::string &end_marker, int max_value,
                        std::vector<int> &table, const std::string &path) {
    const std::string block = between(source, marker, end_marker, path);
    const std::regex row(R"(\|\s*(\d+)\s*=>\s*(\d+))");
    int parsed = 0;
    for (std::sregex_iterator it(block.begin(), block.end(), row), end;
         it != end; ++it) {
        const int index = std::stoi((*it)[1].str());
        const int value = std::stoi((*it)[2].str());
        if (index < 0 || index > max_value) {
            throw std::runtime_error("out-of-range index in " + marker +
                                     " in " + path);
        }
        table[static_cast<std::size_t>(index)] = value;
        ++parsed;
    }
    if (parsed == 0) {
        throw std::runtime_error("no entries parsed from " + marker + " in " +
                                 path);
    }
}

std::vector<int> load_lean_phi94ext(const std::string &profile_path,
                                    const std::string &slice_path) {
    // Parse phi94small (sizes 1..16), then apply phi94ext's explicit overrides.
    // Values above 26 are zero, matching Lean's fallback to phi94small = 0.
    std::vector<int> table(kTarget + 1, 0);
    const std::string slice_source = read_file(slice_path);
    parse_arrow_values(slice_source, "def phi94small", "def checkAll94small",
                       16, table, slice_path);

    const std::string profile_source = read_file(profile_path);
    parse_arrow_values(profile_source, "def phi94ext", "lemma phi94ext_sound",
                       kTarget, table, profile_path);
    return table;
}

std::string padded_key(int max_part, const Slice &padded) {
    std::ostringstream key;
    key << max_part;
    for (const int value : padded) {
        key << ',' << value;
    }
    return key.str();
}

std::unordered_set<std::string> load_closed_targets(const std::string &path) {
    const std::string source = read_file(path);
    const std::string block = between(source, "def closedTargetsAll",
                                      "\ndef checkClosedTargetsAll", path);
    const std::regex entry(R"(\((\d+),\s*\[([^\]]*)\]\))");
    const std::regex number(R"(\d+)");
    std::unordered_set<std::string> closed;
    for (std::sregex_iterator it(block.begin(), block.end(), entry), end;
         it != end; ++it) {
        const int max_part = std::stoi((*it)[1].str());
        const std::string payload = (*it)[2].str();
        std::vector<int> values;
        for (std::sregex_iterator n(payload.begin(), payload.end(), number),
             n_end;
             n != n_end; ++n) {
            values.push_back(std::stoi(n->str()));
        }
        if (values.size() != kDimension) {
            throw std::runtime_error("closed target does not have ten slices");
        }
        Slice padded{};
        for (int i = 0; i < kDimension; ++i) {
            padded[static_cast<std::size_t>(i)] =
                values[static_cast<std::size_t>(i)];
        }
        closed.insert(padded_key(max_part, padded));
    }
    return closed;
}

int plain_bound(const std::vector<int> &part, int pool_size,
                const std::vector<int> &phi) {
    int sum_base = 0;
    int sum_useful = 0;
    for (int i = 0; i < kDimension; ++i) {
        const int size = i < static_cast<int>(part.size())
                             ? part[static_cast<std::size_t>(i)]
                             : 0;
        const int profile = size == 0 ? 0 : phi[static_cast<std::size_t>(size)];
        const int base = std::max(0, profile + size - pool_size);
        const int capacity = pool_size - size;
        const int usable =
            std::min(capacity, pool_size + base - profile - size);
        sum_base += base;
        sum_useful += usable;
    }
    return 6 * pool_size - kTarget + sum_base +
           std::max(0, 4 * pool_size - sum_useful);
}

Slice pad_partition(const std::vector<int> &part) {
    Slice padded{};
    for (std::size_t i = 0; i < part.size(); ++i) {
        padded[i] = part[i];
    }
    return padded;
}

void print_shape(const std::vector<int> &part) {
    std::cout << '(';
    for (std::size_t i = 0; i < part.size(); ++i) {
        if (i != 0) {
            std::cout << ", ";
        }
        std::cout << part[i];
    }
    std::cout << ')';
}

} // namespace

int main(int argc, char **argv) {
    try {
        std::string profile_path =
            "proofs/Arrangement/A105ProfileClosureResearch.lean";
        std::string slice_path =
            "proofs/Arrangement/A105SliceClosureResearch.lean";
        bool json = false;

        for (int i = 1; i < argc; ++i) {
            const std::string arg = argv[i];
            if (arg == "-h" || arg == "--help") {
                std::cout
                    << "usage: " << argv[0]
                    << " [--profile-file PATH] [--slice-file PATH] [--json]\n";
                return 0;
            }
            if (arg == "--json") {
                json = true;
                continue;
            }
            if (arg == "--profile-file" && i + 1 < argc) {
                profile_path = argv[++i];
                continue;
            }
            if (arg == "--slice-file" && i + 1 < argc) {
                slice_path = argv[++i];
                continue;
            }
            throw std::runtime_error("unknown or incomplete argument: " + arg);
        }

        const std::vector<int> phi =
            load_lean_phi94ext(profile_path, slice_path);
        const std::unordered_set<std::string> closed =
            load_closed_targets(profile_path);

        std::vector<std::vector<int>> partitions;
        std::vector<int> current;
        std::function<void(int, int, std::size_t)> generate =
            [&](int remaining, int max_part, std::size_t length) {
                if (remaining == 0) {
                    partitions.push_back(current);
                    return;
                }
                if (length == static_cast<std::size_t>(kDimension)) {
                    return;
                }
                const int upper = std::min(max_part, remaining);
                for (int next = upper; next >= 1; --next) {
                    current.push_back(next);
                    generate(remaining - next, next, length + 1);
                    current.pop_back();
                }
            };
        generate(kTarget, kTarget, 0);

        int omitted_shapes = 0;
        int plain_closed_shapes = 0;
        int low_shapes = 0;
        int low_states = 0;
        std::vector<std::pair<int, std::vector<int>>> weakest;

        for (const std::vector<int> &part : partitions) {
            const Slice padded = pad_partition(part);
            if (closed.count(padded_key(part.front(), padded)) != 0) {
                continue;
            }
            ++omitted_shapes;
            bool has_low = false;
            int minimum_bound = kThreshold;
            for (int pool = part.front(); pool <= kTarget; ++pool) {
                const int bound = plain_bound(part, pool, phi);
                if (bound < kThreshold) {
                    has_low = true;
                    ++low_states;
                    minimum_bound = std::min(minimum_bound, bound);
                }
            }
            if (has_low) {
                ++low_shapes;
                weakest.emplace_back(minimum_bound, part);
            } else {
                ++plain_closed_shapes;
            }
        }

        std::sort(weakest.begin(), weakest.end(),
                  [](const auto &lhs, const auto &rhs) {
                      if (lhs.first != rhs.first) {
                          return lhs.first < rhs.first;
                      }
                      return lhs.second > rhs.second;
                  });

        if (json) {
            std::cout << "{\n"
                      << "  \"closedTargetsAllEntries\": " << closed.size()
                      << ",\n"
                      << "  \"omittedPartitionShapes\": " << omitted_shapes
                      << ",\n"
                      << "  \"omittedShapesPlainClosed\": "
                      << plain_closed_shapes << ",\n"
                      << "  \"shapesWithSub298State\": " << low_shapes << ",\n"
                      << "  \"sub298ShapePStates\": " << low_states << ",\n"
                      << "  \"weakest\": [\n";
            for (std::size_t i = 0; i < weakest.size(); ++i) {
                std::cout << "    {\"shape\": [";
                for (std::size_t j = 0; j < weakest[i].second.size(); ++j) {
                    if (j != 0) {
                        std::cout << ", ";
                    }
                    std::cout << weakest[i].second[j];
                }
                std::cout << "], \"bound\": " << weakest[i].first
                          << ", \"deficit\": "
                          << (kThreshold - weakest[i].first) << "}";
                if (i + 1 != weakest.size()) {
                    std::cout << ',';
                }
                std::cout << '\n';
            }
            std::cout << "  ]\n}\n";
        } else {
            std::cout << "closedTargetsAll entries: " << closed.size() << '\n'
                      << "omitted partition shapes: " << omitted_shapes << '\n'
                      << "omitted shapes plain-closed for every feasible P: "
                      << plain_closed_shapes << '\n'
                      << "shapes with a sub-298 state: " << low_shapes << '\n'
                      << "sub-298 (shape,P) states: " << low_states << '\n'
                      << "weakest states (shape, bound, P, deficit):\n";
            const std::size_t limit = std::min(kWeakLimit, weakest.size());
            for (std::size_t i = 0; i < limit; ++i) {
                const std::vector<int> &part = weakest[i].second;
                int pool = part.front();
                for (int candidate = part.front(); candidate <= kTarget;
                     ++candidate) {
                    if (plain_bound(part, candidate, phi) == weakest[i].first) {
                        pool = candidate;
                        break;
                    }
                }
                std::cout << "  ";
                print_shape(part);
                std::cout << ", " << weakest[i].first << ", " << pool << ", "
                          << (kThreshold - weakest[i].first) << '\n';
            }
        }
        return 0;
    } catch (const std::exception &error) {
        std::cerr << "error: " << error.what() << '\n';
        return 1;
    }
}

#include "star_sweep/checkpoint_manager.hpp"
#include "star_sweep/frontier_delta.hpp"

#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <sys/wait.h>
#include <vector>

namespace {

int run(const std::string &command) {
    const int status = std::system(command.c_str());
    if (status == -1 || !WIFEXITED(status))
        return -1;
    return WEXITSTATUS(status);
}

bool check(bool condition, const std::string &message) {
    if (!condition)
        std::cerr << "FAIL: " << message << '\n';
    return condition;
}

struct ResultFields {
    std::string validity;
    std::string kappa;
    std::string baseline;
    std::string gate;
    std::string classification;

    bool operator==(const ResultFields &other) const {
        return validity == other.validity && kappa == other.kappa &&
               baseline == other.baseline && gate == other.gate &&
               classification == other.classification;
    }
};

bool parse_result_fields(const std::filesystem::path &path,
                         ResultFields &fields) {
    std::ifstream input(path);
    if (!input)
        return false;
    std::string line;
    while (std::getline(input, line)) {
        if (line.compare(0, 6, "valid ") == 0)
            fields.validity = line;
        else if (line.compare(0, 16, "therefore kappa_") == 0)
            fields.kappa = line;
        else if (line.compare(0, 17, "Hamming baseline:") == 0)
            fields.baseline = line;
        else if (line.compare(0, 15, "Embedding gate:") == 0)
            fields.gate = line;
        else if (line == "SATISFIES HAMMING OPTIMALITY" ||
                 line == "HARD COUNTEREXAMPLE: RestrictedLowerBound" ||
                 line == "SOFT COUNTEREXAMPLE: UniversalLowerBound only" ||
                 line == "INVALID EXTRA CUT")
            fields.classification = line;
    }
    if (fields.validity.empty() || fields.baseline.empty() ||
        fields.gate.empty() || fields.classification.empty())
        return false;
    const bool valid = fields.validity.find(": yes") != std::string::npos;
    return valid == !fields.kappa.empty();
}

struct ReaderVerdicts {
    bool replay_rejected = false;
    bool read_rejected = false;
};

ReaderVerdicts
read_completed_singleton_history(const std::filesystem::path &base,
                                 const std::vector<std::uint64_t> &second_sizes,
                                 const std::uint64_t survivors,
                                 const std::uint64_t second_anchor) {
    namespace fs = std::filesystem;
    using namespace star_sweep;
    fs::remove_all(base);
    fs::create_directories(base);
    const CheckpointSignature signature{11, 7, 4096, 512};
    CheckpointManager manager(base.string());
    const auto publish_generation =
        [&](const std::uint64_t generation, const std::uint64_t anchor,
            const std::uint64_t discovered,
            const std::vector<std::uint64_t> &sizes) {
            fs::create_directories(manager.generation_directory(generation));
            AtomicBitset delta(4096);
            write_frontier_delta(delta,
                                 manager.generation_directory(generation) +
                                     "/frontier.delta");
            CheckpointState state;
            state.signature = signature;
            state.generation = generation;
            state.phase = CheckpointPhase::ComponentComplete;
            state.layer = 1;
            state.component_anchor = anchor;
            state.component_size = 1;
            state.star_boundary_size = 42;
            state.direction_history = {false};
            state.discovered_survivors = discovered;
            state.component_sizes = sizes;
            manager.publish(state, "frontier.delta");
        };
    publish_generation(1, 5, 1, {10, 1});
    publish_generation(2, second_anchor, survivors, second_sizes);

    ReaderVerdicts verdicts;
    try {
        AtomicBitset visited(4096);
        manager.replay_chain(signature, visited);
    } catch (const std::exception &) {
        verdicts.replay_rejected = true;
    }
    try {
        std::string delta_filename;
        manager.read_state(2, signature, delta_filename);
    } catch (const std::exception &) {
        verdicts.read_rejected = true;
    }
    return verdicts;
}

} // namespace

int main(int argc, char **argv) {
    if (argc != 2) {
        std::cerr << "usage: test_validate_extra_cut_checkpoint <binary>\n";
        return 2;
    }
    namespace fs = std::filesystem;
    const fs::path root = fs::temp_directory_path() / "star-sweep-e2e";
    const fs::path fresh_log = root / "fresh.log";
    const fs::path interrupted_log = root / "interrupted.log";
    const fs::path resumed_log = root / "resumed.log";
    const fs::path singleton_fresh_log = root / "singleton-fresh.log";
    const fs::path singleton_resumed_log = root / "singleton-resumed.log";
    fs::remove_all(root);
    fs::create_directories(root);

    const std::string binary = argv[1];
    const std::string prefix = (root / "checkpoint").string();
    const std::string fresh = binary + " 7 4 > " + fresh_log.string() + " 2>&1";
    const std::string interrupted = binary + " 7 4 --disk-backed " + prefix +
                                    " --interrupt-at-generation 2 > " +
                                    interrupted_log.string() + " 2>&1";
    const std::string resumed = binary + " 7 4 --disk-backed " + prefix +
                                " > " + resumed_log.string() + " 2>&1";
    const std::string singleton_prefix =
        (root / "singleton-checkpoint").string();
    const std::string singleton_fresh = binary + " 3 2 --disk-backed " +
                                        singleton_prefix + " > " +
                                        singleton_fresh_log.string() + " 2>&1";
    const std::string singleton_resumed =
        binary + " 3 2 --disk-backed " + singleton_prefix + " > " +
        singleton_resumed_log.string() + " 2>&1";

    if (!check(run(fresh) == 0, "fresh run failed") ||
        !check(run(interrupted) == 99,
               "interrupted run did not exit with status 99") ||
        !check(run(resumed) == 0, "resumed run failed"))
        return 1;

    ResultFields fresh_result;
    ResultFields resumed_result;
    if (!check(parse_result_fields(fresh_log, fresh_result),
               "cannot parse fresh result") ||
        !check(parse_result_fields(resumed_log, resumed_result),
               "cannot parse resumed result"))
        return 1;
    if (!check(fresh_result == resumed_result,
               "fresh and resumed results differ"))
        return 1;

    if (!check(run(singleton_fresh) == 0, "singleton fresh run failed") ||
        !check(run(singleton_resumed) == 0, "singleton resumed run failed"))
        return 1;

    ResultFields singleton_fresh_result;
    ResultFields singleton_resumed_result;
    if (!check(parse_result_fields(singleton_fresh_log, singleton_fresh_result),
               "cannot parse singleton fresh result") ||
        !check(parse_result_fields(singleton_resumed_log,
                                   singleton_resumed_result),
               "cannot parse singleton resumed result"))
        return 1;
    if (!check(singleton_fresh_result == singleton_resumed_result,
               "singleton fresh and resumed results differ"))
        return 1;

    // A pre-existing ancestor may allow traversal without read access. The
    // checkpoint writer must not open it for fsync while creating its own
    // descendants.
    const fs::path restricted_parent = root / "restricted-parent";
    const fs::path restricted_inner = restricted_parent / "locked";
    fs::create_directories(restricted_inner);
    fs::permissions(restricted_parent,
                    fs::perms::owner_exec | fs::perms::group_exec |
                        fs::perms::others_exec,
                    fs::perm_options::replace);
    const std::string restricted_run =
        binary + " 3 2 --disk-backed " +
        (restricted_inner / "checkpoint").string() + " > " +
        (root / "restricted.log").string() + " 2>&1";
    const int restricted_status = run(restricted_run);
    fs::permissions(restricted_parent,
                    fs::perms::owner_all | fs::perms::group_read |
                        fs::perms::group_exec | fs::perms::others_read |
                        fs::perms::others_exec,
                    fs::perm_options::replace);
    if (!check(restricted_status == 0,
               "checkpoint run under traversal-only parent failed"))
        return 1;

    const ReaderVerdicts bad_prefix = read_completed_singleton_history(
        root / "invalid-history-prefix", {9, 1, 1}, 2, 6);
    if (!check(bad_prefix.replay_rejected,
               "replay accepted invalid history prefix") ||
        !check(bad_prefix.read_rejected,
               "read_state accepted invalid history prefix"))
        return 1;
    const ReaderVerdicts duplicate_anchor = read_completed_singleton_history(
        root / "duplicate-anchor", {10, 1, 1}, 2, 5);
    if (!check(duplicate_anchor.replay_rejected,
               "replay accepted duplicate component anchor"))
        return 1;

    fs::remove_all(root);
    std::cout << "Checkpoint end-to-end recovery passed.\n";
    return 0;
}

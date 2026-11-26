#include "star_sweep/checkpoint_manager.hpp"
#include "star_sweep/frontier_delta.hpp"

#include <cassert>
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

std::string result_line(const std::filesystem::path &path) {
    std::ifstream input(path);
    std::string line;
    while (std::getline(input, line)) {
        if (line.compare(0, 6, "valid ") == 0 ||
            line.compare(0, 16, "therefore kappa_") == 0 ||
            line == "SATISFIES HAMMING OPTIMALITY" ||
            line == "HARD COUNTEREXAMPLE: RestrictedLowerBound" ||
            line == "SOFT COUNTEREXAMPLE: UniversalLowerBound only")
            return line;
    }
    return {};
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
    assert(argc == 2);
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

    assert(run(fresh) == 0);
    assert(run(interrupted) == 99);
    assert(run(resumed) == 0);
    assert(result_line(fresh_log) == result_line(resumed_log));
    assert(run(singleton_fresh) == 0);
    assert(run(singleton_resumed) == 0);
    assert(result_line(singleton_fresh_log) ==
           result_line(singleton_resumed_log));

    const ReaderVerdicts bad_prefix = read_completed_singleton_history(
        root / "invalid-history-prefix", {9, 1, 1}, 2, 6);
    assert(bad_prefix.replay_rejected && bad_prefix.read_rejected);
    const ReaderVerdicts duplicate_anchor = read_completed_singleton_history(
        root / "duplicate-anchor", {10, 1, 1}, 2, 5);
    assert(duplicate_anchor.replay_rejected);

    fs::remove_all(root);
    std::cout << "Checkpoint end-to-end recovery passed.\n";
}

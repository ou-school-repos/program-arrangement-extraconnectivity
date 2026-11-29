#include "star_sweep/checkpoint_manager.hpp"
#include "star_sweep/checksum.hpp"
#include "star_sweep/frontier_delta.hpp"

#include <cassert>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unistd.h>
#include <vector>

int main() {
    namespace fs = std::filesystem;
    std::string unique_template =
        (fs::temp_directory_path() / "star-sweep-checkpoint-XXXXXX").string();
    std::vector<char> unique_buffer(unique_template.begin(),
                                    unique_template.end());
    unique_buffer.push_back('\0');
    char *unique_directory = mkdtemp(unique_buffer.data());
    if (unique_directory == nullptr) {
        std::cerr << "cannot create unique checkpoint test directory\n";
        return 1;
    }
    star_sweep::Xxh64 checksum;
    const std::uint64_t empty_checksum = checksum.digest();
    const std::string probe = "checkpoint";
    checksum.update(probe.data(), probe.size());
    assert(checksum.digest() != empty_checksum);
    std::cout << "[checkpoint] checksum changes after input: PASS\n";

    const fs::path base = unique_directory;
    fs::create_directories(base / star_sweep::generation_name(1));

    AtomicBitset frontier(4096);
    frontier.set_atomic(3);
    frontier.set_atomic(2048);

    const fs::path delta =
        base / star_sweep::generation_name(1) / "frontier.delta";
    const std::uint64_t written_blocks =
        star_sweep::write_frontier_delta(frontier, delta.string());
    assert(written_blocks == 1);
    std::cout << "[checkpoint] wrote frontier delta: 1 dirty block: PASS\n";
    AtomicBitset restored(4096);
    star_sweep::replay_frontier_delta(delta.string(), restored);
    assert(restored.test(3));
    assert(restored.test(2048));
    std::cout << "[checkpoint] replay restored bits 3 and 2048: PASS\n";

    AtomicBitset small(64);
    AtomicBitset large(65);
    bool merge_rejected = false;
    try {
        small.merge_from(large);
    } catch (const std::invalid_argument &) {
        merge_rejected = true;
    }
    assert(merge_rejected);
    small.set_atomic(1);
    large.set_atomic(64);
    small.swap(large);
    assert(small.num_words() == 2 && small.test(64));
    assert(large.num_words() == 1 && large.test(1));
    std::cout << "[checkpoint] bitset size mismatch and sized swap: PASS\n";

    AtomicBitset malformed_source(65);
    malformed_source.set_atomic(64);
    const fs::path malformed = base / "short-block.delta";
    star_sweep::write_frontier_delta(malformed_source, malformed.string());
    {
        std::fstream file(malformed,
                          std::ios::binary | std::ios::in | std::ios::out);
        star_sweep::DeltaHeader header;
        star_sweep::DeltaBlockHeader block;
        file.read(reinterpret_cast<char *>(&header), sizeof(header));
        file.read(reinterpret_cast<char *>(&block), sizeof(block));
        block.word_count = 1;
        file.seekp(static_cast<std::streamoff>(sizeof(header)));
        file.write(reinterpret_cast<const char *>(&block), sizeof(block));
    }
    bool short_block_rejected = false;
    try {
        AtomicBitset destination(65);
        star_sweep::replay_frontier_delta(malformed.string(), destination);
    } catch (const std::runtime_error &) {
        short_block_rejected = true;
    }
    assert(short_block_rejected);
    std::cout << "[checkpoint] shortened delta block rejected: PASS\n";

    const star_sweep::CheckpointSignature signature{11, 7, 4096, 512};
    assert(star_sweep::signature_matches(signature, signature));
    std::cout << "[checkpoint] signature validation: PASS\n";

    star_sweep::CheckpointState state;
    state.signature = signature;
    state.generation = 1;
    state.layer = 1;
    state.component_anchor = 17;
    state.component_size = 1;
    state.discovered_survivors = 1;
    state.star_boundary_size = 42;
    state.active_frontier_size = 2;
    state.component_sizes = {10};
    state.direction_history = {false};

    star_sweep::CheckpointManager manager(base.string());
    manager.publish(state, "frontier.delta");
    const bool current_is_symlink = fs::is_symlink(base / "CURRENT");
    assert(current_is_symlink);
    std::cout
        << "[checkpoint] published generation 1 and CURRENT symlink: PASS\n";
    bool bad_name_rejected = false;
    try {
        manager.publish(state, "../escape");
    } catch (const std::invalid_argument &) {
        bad_name_rejected = true;
    }
    assert(bad_name_rejected);
    std::cout << "[checkpoint] unsafe delta filename rejected: PASS\n";
    AtomicBitset chain_restored(4096);
    const std::size_t replayed_generations =
        manager.replay_chain(signature, chain_restored);
    assert(replayed_generations == 1);
    assert(chain_restored.test(3));
    assert(chain_restored.test(2048));
    std::cout << "[checkpoint] replayed 1 generation and restored bits: PASS\n";

    fs::remove_all(base);
    std::cout << "Checkpoint smoke test passed.\n";
}

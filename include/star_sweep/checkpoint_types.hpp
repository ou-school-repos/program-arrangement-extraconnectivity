#ifndef STAR_SWEEP_CHECKPOINT_TYPES_HPP
#define STAR_SWEEP_CHECKPOINT_TYPES_HPP

#include <algorithm>
#include <cerrno>
#include <cstdint>
#include <cstring>
#include <fcntl.h>
#include <filesystem>
#include <iomanip>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>
#include <vector>

namespace star_sweep {

inline constexpr std::uint64_t checkpoint_metadata_version = 1;

inline void durable_fsync_path(const std::string &path) {
    const int fd = open(path.c_str(), O_RDONLY);
    if (fd < 0 || fsync(fd) != 0) {
        const std::string error = std::strerror(errno);
        if (fd >= 0)
            close(fd);
        throw std::runtime_error("cannot fsync " + path + ": " + error);
    }
    close(fd);
}

inline void durable_fsync_directory(const std::string &path) {
    const int fd = open(path.c_str(), O_RDONLY | O_DIRECTORY);
    if (fd < 0 || fsync(fd) != 0) {
        const std::string error = std::strerror(errno);
        if (fd >= 0)
            close(fd);
        throw std::runtime_error("cannot fsync directory " + path + ": " +
                                 error);
    }
    close(fd);
}

// Creates each missing path component and fsyncs its parent immediately. This
// records only directories the program actually creates, so a pre-existing
// ancestor that permits traversal but not reading is never opened for fsync.
inline void durable_create_directories(const std::string &path) {
    namespace fs = std::filesystem;
    const fs::path absolute = fs::absolute(fs::path(path)).lexically_normal();
    fs::path current = absolute.root_path();
    auto component = absolute.begin();
    if (component != absolute.end())
        ++component;
    for (; component != absolute.end(); ++component) {
        current /= *component;
        if (mkdir(current.c_str(), 0755) == 0) {
            const fs::path parent = current.parent_path();
            durable_fsync_directory(parent.empty() ? std::string(".")
                                                   : parent.string());
            continue;
        }
        if (errno != EEXIST)
            throw std::runtime_error("cannot create directory " +
                                     current.string() + ": " +
                                     std::strerror(errno));
        struct stat status{};
        if (stat(current.c_str(), &status) != 0 || !S_ISDIR(status.st_mode))
            throw std::runtime_error("path component is not a directory: " +
                                     current.string());
    }
}

struct CheckpointSignature {
    int n = 0;
    int k = 0;
    std::uint64_t valid_count = 0;
    std::uint64_t bitmap_bytes = 0;
};

enum class CheckpointPhase : int {
    LayerBoundary = 0,
    ComponentComplete = 1,
};

struct CheckpointState {
    CheckpointSignature signature;
    std::uint64_t generation = 0;
    CheckpointPhase phase = CheckpointPhase::LayerBoundary;
    std::uint64_t layer = 0;
    std::uint64_t component_anchor = 0;
    std::uint64_t component_size = 0;
    std::uint64_t discovered_survivors = 0;
    std::uint64_t star_boundary_size = 0;
    std::uint64_t active_frontier_size = 0;
    std::vector<std::uint64_t> component_sizes;
    std::vector<bool> direction_history;

    void validate() const {
        if (signature.n <= 0 || signature.k <= 0 || signature.k > signature.n ||
            signature.valid_count == 0 || signature.bitmap_bytes == 0)
            throw std::invalid_argument(
                "invalid star-sweep checkpoint signature");
        if (phase != CheckpointPhase::LayerBoundary &&
            phase != CheckpointPhase::ComponentComplete)
            throw std::invalid_argument("invalid star-sweep checkpoint phase");
        if (component_sizes.empty() || direction_history.size() != layer)
            throw std::invalid_argument(
                "invalid star-sweep checkpoint history");
        if (std::any_of(component_sizes.begin(), component_sizes.end(),
                        [this](const std::uint64_t size) {
                            return size == 0 || size > signature.valid_count;
                        }))
            throw std::invalid_argument("invalid checkpoint component size");
        if (component_anchor >= signature.valid_count)
            throw std::invalid_argument(
                "checkpoint component anchor out of range");
        if (component_size == 0 || component_size > signature.valid_count)
            throw std::invalid_argument(
                "checkpoint component size exceeds valid count");
        const std::uint64_t star_size = component_sizes.front();
        if (star_size > signature.valid_count ||
            star_boundary_size > signature.valid_count - star_size)
            throw std::invalid_argument(
                "checkpoint Star and boundary exceed valid count");
        const std::uint64_t survivor_limit =
            signature.valid_count - star_size - star_boundary_size;
        if (discovered_survivors > survivor_limit)
            throw std::invalid_argument(
                "checkpoint discovered survivors exceed survivor count");
        if (active_frontier_size > signature.valid_count)
            throw std::invalid_argument(
                "checkpoint active frontier size exceeds valid count");
        std::uint64_t completed_survivors = 0;
        for (std::size_t index = 1; index < component_sizes.size(); ++index) {
            const std::uint64_t size = component_sizes[index];
            if (size > survivor_limit - completed_survivors)
                throw std::invalid_argument(
                    "checkpoint component history exceeds survivor count");
            completed_survivors += size;
        }
        if (phase == CheckpointPhase::ComponentComplete) {
            if (active_frontier_size != 0 || component_sizes.size() < 2 ||
                component_size != component_sizes.back() ||
                completed_survivors != discovered_survivors)
                throw std::invalid_argument(
                    "inconsistent completed-component checkpoint");
        } else if (layer == 0 || active_frontier_size == 0 ||
                   component_size > survivor_limit ||
                   completed_survivors > survivor_limit - component_size ||
                   completed_survivors + component_size !=
                       discovered_survivors) {
            throw std::invalid_argument("inconsistent active checkpoint");
        }
    }
};

inline bool signature_matches(const CheckpointSignature &expected,
                              const CheckpointSignature &actual) {
    return expected.n == actual.n && expected.k == actual.k &&
           expected.valid_count == actual.valid_count &&
           expected.bitmap_bytes == actual.bitmap_bytes;
}

inline std::string generation_name(std::uint64_t generation) {
    std::ostringstream name;
    name << "gen-" << std::setw(5) << std::setfill('0') << generation;
    return name.str();
}

} // namespace star_sweep

#endif

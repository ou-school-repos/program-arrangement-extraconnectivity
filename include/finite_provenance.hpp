#ifndef ARRANGEMENT_PROVENANCE_HPP
#define ARRANGEMENT_PROVENANCE_HPP

// Small provenance layer for finite-alphabet computations.
//
// Rule of thumb: a numerical table or bound may be used for exploration and
// search regardless of provenance, but a "certified" bound must carry a
// LeanProved provenance naming the Lean declaration that justifies it.  A
// Computed value is evidence only and is rejected by require_lean_proved().

#include <stdexcept>
#include <string>
#include <utility>

namespace arrangement::provenance {

enum class Origin { LeanProved, Computed };

[[maybe_unused]] inline const char *origin_name(const Origin origin) noexcept {
    return origin == Origin::LeanProved ? "LeanProved" : "Computed";
}

template <typename T> class Certified {
  public:
    static Certified lean_proved(T value, std::string declaration) {
        if (declaration.empty())
            throw std::invalid_argument(
                "LeanProved provenance requires a declaration name");
        return Certified(Origin::LeanProved, std::move(value),
                         std::move(declaration));
    }

    static Certified computed(T value, std::string source) {
        if (source.empty())
            throw std::invalid_argument(
                "Computed provenance requires a source description");
        return Certified(Origin::Computed, std::move(value), std::move(source));
    }

    [[maybe_unused]] [[nodiscard]] Origin origin() const noexcept {
        return origin_;
    }
    [[nodiscard]] bool is_lean_proved() const noexcept {
        return origin_ == Origin::LeanProved;
    }
    [[maybe_unused]] [[nodiscard]] const T &value() const noexcept {
        return value_;
    }
    [[maybe_unused]] [[nodiscard]] T &value() noexcept { return value_; }
    [[maybe_unused]] [[nodiscard]] const std::string &
    declaration() const noexcept {
        return source_;
    }
    [[maybe_unused]] [[nodiscard]] const std::string &source() const noexcept {
        return source_;
    }

    // Only LeanProved values may flow into a certified bound.
    [[nodiscard]] const T &require_lean_proved(const char *consumer) const {
        if (!is_lean_proved()) {
            throw std::logic_error(
                std::string(consumer ? consumer : "consumer") +
                " requires a LeanProved value, got Computed from " + source_);
        }
        return value_;
    }

  private:
    Certified(Origin origin, T value, std::string source)
        : origin_(origin), value_(std::move(value)),
          source_(std::move(source)) {}

    Origin origin_;
    T value_;
    std::string source_;
};

// A named finite scan/certificate emitted by a C++ tool.  It deliberately has
// Origin::Computed until a Lean lemma proves the same statement.
struct ComputedCertificate {
    [[maybe_unused]] std::string tool;
    [[maybe_unused]] std::string description;
    bool passed = false;
};

} // namespace arrangement::provenance

#endif

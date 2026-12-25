#!/usr/bin/env python3
"""Enumerate equality partitions in the coordinate-splitting shellability plan.

The scan generates partitions whose successive two-slice combinations attain
equality in E(a+b) >= E(a) + E(b) + min(a,b). It verifies the corresponding
multi-slice equality directly, then classifies whether the slice sizes allow a
deletion with the required popcount drop under the known projection-coverage
cases:

* a non-largest slice is covered by a largest slice;
* tied largest slices have the same projection;
* a unique largest slice may need an uncovered removable vertex.

This is arithmetic evidence, not a proof that the required removable vertex
exists in a geometric slice. Lemma B's equality-pair criterion is also checked
against E numerically up to the requested pair bound.

Usage:
    python3 scripts/check_shelling_slice_arithmetic.py
    python3 scripts/check_shelling_slice_arithmetic.py --max-r 64 --pair-check 400
    python3 scripts/check_shelling_slice_arithmetic.py --brute-force 40
    python3 scripts/check_shelling_slice_arithmetic.py --zeros-table 64
    python3 scripts/check_shelling_slice_arithmetic.py --allowance-check 2000
    python3 scripts/check_shelling_slice_arithmetic.py --subcube-partitions 12

``--zeros-table T`` lists, for each parent size t <= T, the collision-step
shapes where the added vertex joins the smaller of two slices: parent slices
(M, a-1) and child slices (M, a), both equality pairs, with 1 < a < M. For each
it prints zeros(t) = bit_length(t) - popcount(t), the allowance for the new-line
hits, next to zeros(M), the singleton-style bound from the large slice alone.
The deficit zeros(M) - zeros(t) is what the smaller slice must save. When M is
a power of two the script asserts deficit = popcount(a-1), the number of roots
the added vertex shares inside the smaller slice.

``--allowance-check N`` asserts, for every admissible pair ``(M, b)`` with
``M <= N``, the two consequences used by the valid-box reduction:
``popcount(M+b) = popcount(b) + 1`` and
``bit_length(M+b) = bit_length(M-1) + 1``. Admissible means both ``(M, b)``
and ``(M, b+1)`` are equality pairs, with ``1 <= b`` and ``b+1 < M``.

``--subcube-partitions N`` asserts that for every ``1 <= j <= N`` the only
equality partitions of ``2^j`` are the single slice ``(2^j)`` and the two equal
halves ``(2^(j-1), 2^(j-1))``. This is the arithmetic step in the proof sketch
that a maximum-defect set of size ``2^j`` is a product of ``j`` pairs.

For partitions with three or more slices the script also asserts the Lean
theorem ``smallest_slice_drop``: the parts other than the smallest sum to a
power of two, and the smallest slice gives the required popcount drop.

Completeness of ``equality_partitions`` follows by peeling the smallest part:
equality in the multi-slice squeeze forces both equality on the remaining
partition and a two-slice equality between the peeled part and the tail sum.
``--brute-force N`` remains a regression check against every partition of R
for R <= N (default 40, about 40k partitions at R=40).
"""

from __future__ import annotations

import argparse
from collections import Counter
from functools import cache


@cache
def e_seq(size: int) -> int:
    """Cumulative popcount E(size) = sum(popcount(i), i < size)."""
    return sum(value.bit_count() for value in range(size))


@cache
def equality_pair(a: int, b: int) -> bool:
    """Lemma B's recursive candidate for E(a+b)=E(a)+E(b)+min(a,b)."""
    if a > b:
        a, b = b, a
    if a == 0 or a == b or b & (b - 1) == 0:
        return True
    top = 1 << (b.bit_length() - 1)
    return a >= top and equality_pair(a - top, b - top)


def equality_partitions(total: int):
    """Yield nonincreasing equality partitions of ``total`` exactly once."""

    def extend(current: int, remaining: int, cap: int, parts: tuple[int, ...]):
        if remaining == 0:
            assert e_seq(total) == sum(e_seq(part) for part in parts) + total - parts[0]
            yield parts
            return
        for part in range(min(cap, remaining), 0, -1):
            if equality_pair(part, current):
                yield from extend(
                    current + part, remaining - part, part, parts + (part,)
                )

    for largest in range(total, 0, -1):
        yield from extend(largest, total - largest, largest, (largest,))


def all_partitions(total: int, cap: int):
    """Yield every nonincreasing partition of ``total`` with parts <= cap."""
    if total == 0:
        yield ()
        return
    for part in range(min(total, cap), 0, -1):
        for rest in all_partitions(total - part, part):
            yield (part,) + rest


def brute_force_equality_partitions(total: int) -> set[tuple[int, ...]]:
    """All partitions attaining the multi-slice equality, by exhaustion."""
    target = e_seq(total)
    return {
        parts
        for parts in all_partitions(total, total)
        if sum(e_seq(part) for part in parts) + total - parts[0] == target
    }


def classify(parts: tuple[int, ...], total: int) -> str:
    """Classify an equality partition by the arithmetic drop it permits."""
    if len(parts) == 1:
        return "single_slice"

    largest = parts[0]
    target = (total - 1).bit_count()
    tied_largest = parts.count(largest) > 1

    covered_candidate = any(
        (part < largest or tied_largest) and (part - 1).bit_count() + 1 == target
        for part in parts
    )
    if covered_candidate:
        if tied_largest:
            return "tied_largest_covered"
        return "unique_largest_smaller_covered"

    if len(parts) == 2 and not tied_largest and (largest - 1).bit_count() == target:
        return "two_slice_needs_uncovered"

    return "unclassified"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-r", type=int, default=64)
    parser.add_argument("--pair-check", type=int, default=400)
    parser.add_argument("--brute-force", type=int, default=40)
    parser.add_argument("--zeros-table", type=int, default=0, metavar="T")
    parser.add_argument("--allowance-check", type=int, default=0, metavar="N")
    parser.add_argument("--subcube-partitions", type=int, default=0, metavar="N")
    args = parser.parse_args()
    if args.max_r < 2 or args.pair_check < 1:
        parser.error("require --max-r >= 2 and --pair-check >= 1")

    for b in range(1, args.pair_check):
        for a in range(1, b + 1):
            numeric_equality = e_seq(a + b) == e_seq(a) + e_seq(b) + a
            assert equality_pair(a, b) == numeric_equality, (a, b)
    print(f"Lemma B recursive criterion checked for a <= b < {args.pair_check}.")

    for size in range(2, args.brute_force + 1):
        generated = set(equality_partitions(size))
        exhaustive = brute_force_equality_partitions(size)
        assert generated == exhaustive, (size, exhaustive ^ generated)
    print(f"Chain generator matches brute force for 2 <= R <= {args.brute_force}.")

    counts: Counter[str] = Counter()
    leftovers: list[tuple[int, int, int]] = []
    total_partitions = 0
    for size in range(2, args.max_r + 1):
        for parts in equality_partitions(size):
            total_partitions += 1
            if len(parts) >= 3:
                # Lean `smallest_slice_drop`: the rest is a power of two and
                # the smallest slice gives the required drop.
                rest = size - parts[-1]
                assert rest & (rest - 1) == 0, (size, parts)
                assert (parts[-1] - 1).bit_count() + 1 == (size - 1).bit_count()
                # Peeling twice: no equality partition has four or more
                # slices, and three-slice ones are (2^(j-1), 2^(j-1), s).
                assert len(parts) == 3, (size, parts)
                assert parts[0] == parts[1] == rest // 2, (size, parts)
            category = classify(parts, size)
            counts[category] += 1
            if category == "two_slice_needs_uncovered":
                largest, smaller = parts
                top = 1 << (smaller.bit_length() - 1)
                assert smaller < largest < 2 * top, (size, parts, top)
                # Leftover characterization used by the two-slice proof:
                # M = b + c with 0 < c < 2^v2(b), hence
                # E(b+c) - E(b) = c*popcount(b) + E(c) for every c' <= c.
                low = smaller & -smaller
                spread = largest - smaller
                assert 0 < spread < low, (size, parts)
                for part in range(spread + 1):
                    assert e_seq(smaller + part) - e_seq(smaller) == (
                        part * smaller.bit_count() + e_seq(part)
                    ), (size, parts, part)
                leftovers.append((size, largest, smaller))

    print(
        f"Equality partitions checked for 2 <= R <= {args.max_r}: {total_partitions}."
    )
    for category in (
        "single_slice",
        "tied_largest_covered",
        "unique_largest_smaller_covered",
        "two_slice_needs_uncovered",
        "unclassified",
    ):
        print(f"{category}: {counts[category]}")
    print("Two-slice leftovers (R, M, b), all with b < M < 2T:")
    print(
        " ".join(
            f"({size},{largest},{smaller})" for size, largest, smaller in leftovers
        )
    )
    if args.zeros_table:
        print_zeros_table(args.zeros_table)
    if args.allowance_check:
        check_allowance(args.allowance_check)
    if args.subcube_partitions:
        check_power_partitions(args.subcube_partitions)
    return 1 if counts["unclassified"] else 0


def zeros(value: int) -> int:
    """Zero bits of ``value`` below its leading one."""
    return value.bit_length() - value.bit_count()


def check_allowance(limit: int) -> None:
    """Check the two arithmetic consequences of the equality-pair hypotheses."""
    table = [0] * (2 * limit + 3)
    for value in range(1, len(table)):
        table[value] = table[value - 1] + (value - 1).bit_count()
    checked = 0
    for large in range(2, limit + 1):
        for small in range(1, large - 1):
            total = large + small
            if table[total] != table[large] + table[small] + small:
                continue
            if table[total + 1] != (table[large] + table[small + 1] + small + 1):
                continue
            assert total.bit_count() == small.bit_count() + 1, (large, small)
            assert total.bit_length() == (large - 1).bit_length() + 1, (
                large,
                small,
            )
            checked += 1
    print(f"Allowance identity checked for {checked} admissible pairs M <= {limit}.")


def check_power_partitions(limit: int) -> None:
    """Check that powers of two have only the full and equal-half partitions."""
    for exponent in range(1, limit + 1):
        size = 1 << exponent
        parts = set(equality_partitions(size))
        expected = {(size,), (size // 2, size // 2)}
        assert parts == expected, (exponent, sorted(parts))
    print(f"Power-of-two equality partitions checked for 2^1..2^{limit}.")


def print_zeros_table(max_t: int) -> None:
    """Print smaller-slice collision-step shapes with their zero-bit deficit."""
    print("t M a zeros(t) zeros(M) deficit  (parent (M,a-1) -> child (M,a))")
    for t in range(2, max_t + 1):
        for a in range(2, (t + 1) // 2 + 1):
            large = t + 1 - a
            if large <= a:
                continue
            if equality_pair(a - 1, large) and equality_pair(a, large):
                if large & (large - 1) == 0:
                    # Power-of-two large slice: the saving is exactly the
                    # number of roots v shares inside the smaller slice.
                    assert zeros(large) - zeros(t) == (a - 1).bit_count()
                print(
                    f"{t} {large} {a} {zeros(t)} {zeros(large)} "
                    f"{zeros(large) - zeros(t)}"
                )


if __name__ == "__main__":
    raise SystemExit(main())

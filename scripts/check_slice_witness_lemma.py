#!/usr/bin/env python3
"""Search slice space for the large-slice witness lemma.

In the collision-step reduction, fix the coordinate ``p`` at which the parent
splits into a large slice ``L`` and a smaller slice ``C``. Write ``v`` for the
added vertex, which joins ``C``, and let ``x`` be the vertex of ``L`` with the
same ``p``-deleted projection as ``v``. For the power-of-two case (``|L|`` a
power of two) the counting bound follows from:

    every new-line hit has a witness in ``L``.

Equivalently, if ``w`` is an external vertex on a new direction-``q`` line
through ``v`` and is adjacent to ``S = L u C``, then the projection of ``w``
(delete coordinate ``p``) is a vertex of the large slice ``L``. Hits witnessed
only by ``C`` ("own only") are therefore the obstruction.

This script checks the lemma directly in slice space, where it is a finite
combinatorial statement independent of any host:

* ``L-bar`` is a maximum-defect set of size ``M`` in ``A(n, d)``;
* ``C-bar`` is a maximum-defect set of size ``b``, and ``C-bar u {v-bar}`` is a
  maximum-defect set of size ``b+1``;
* both are contained in ``L-bar`` (projection nesting);
* ``v-bar`` shares exactly ``popcount(b)`` roots with ``C-bar``.

The defect is ``D(X) = |X| * d - |roots(X)|`` and the maximum is
``E(R) = sum_{i < R} popcount(i)``. Roots are tagged by their deleted
coordinate, so dropping different coordinates always gives different roots.
Each configuration is realised by a full host after adjoining two fresh
``p``-symbols, so no host enumeration is needed.

This is bounded evidence, not a proof: the scan is limited to the requested
symbol count and dimensions.

Usage:
    python3 scripts/check_slice_witness_lemma.py
    python3 scripts/check_slice_witness_lemma.py --n 5 --d 3 --m 4 --b 2
    python3 scripts/check_slice_witness_lemma.py --max-configs 100000
    python3 scripts/check_slice_witness_lemma.py --n 6 --d 3 --m 8 --b 2 \
        --family product
    ./bin/max_defect_exhaustive 5 3 6 --dump-max | \
        python3 scripts/check_slice_witness_lemma.py --n 5 --d 3 --m 6 --b 4 \
        --family stdin
    python3 scripts/check_slice_witness_lemma.py --n 7 --d 3 --m 12 --b 9 \
        --family rectangle --sides 3,2,2

``--family product`` generates the maximum-defect sets of size ``m = 2^j`` that
are products of ``j`` disjoint symbol pairs on ``j`` coordinates. For ``A(6,3)``
at ``m=8`` this produces all 90 maximum-defect 8-sets, matching the exhaustive
count from ``src/max_defect_exhaustive.cpp``.

``--family stdin`` reads ``MAXSET`` lines from ``max_defect_exhaustive
--dump-max``, which reaches non-power-of-two sizes.

``--family rectangle --sides 3,2,2`` generates full products on disjoint
symbol sets. This gives a structured family of maximum-defect 12-sets, but is
not claimed to exhaust all maximum-defect 12-sets.

``--family nested-8-4`` generates a symmetry representative of size-12 sets by
splitting one coordinate into nested maximum-defect slices of sizes 8 and 4 in
three remaining coordinates. The 8-slice is a 2-by-2-by-2 product and the
4-slice is a contained 2-by-2-by-1 product.

The exit status is 1 only if a configuration exceeds the collision allowance
``zeros(m+b)`` or violates the box inequality
``box_mates - blocked <= zeros(m+b)``. Own-only hits and failures of the
intermediate unblocked-fibre-mate estimate are diagnostics; the collision
allowance can hold even when that estimate fails.  The exit status is 2 if
``--max-configs`` stops the scan before any failure is found.
"""

from __future__ import annotations

import argparse
import re
import sys
from itertools import combinations, permutations, product
from math import comb, prod

LARGE_EXHAUSTIVE_LIMIT = 50_000_000


def e_seq(size: int) -> int:
    return sum(i.bit_count() for i in range(size))


def words(n: int, d: int) -> list[tuple[int, ...]]:
    return list(permutations(range(n), d))


def roots(word: tuple[int, ...]) -> list[tuple[int, tuple[int, ...]]]:
    """Coordinate roots, tagged with the deleted position."""
    return [(q, word[:q] + word[q + 1 :]) for q in range(len(word))]


def defect(size: int, word_set: tuple[tuple[int, ...], ...], d: int) -> int:
    distinct: set[tuple[int, tuple[int, ...]]] = set()
    for word in word_set:
        distinct.update(roots(word))
    return size * d - len(distinct)


def hamming_distance_one(a: tuple[int, ...], b: tuple[int, ...]) -> bool:
    return sum(x != y for x, y in zip(a, b)) == 1


def new_directions(v: tuple[int, ...], small: tuple[tuple[int, ...], ...]) -> list[int]:
    return [
        q
        for q in range(len(v))
        if not any(v[:q] + v[q + 1 :] == c[:q] + c[q + 1 :] for c in small)
    ]


verbose_examples = [3]


def classify_hits(
    large: tuple[tuple[int, ...], ...],
    small: tuple[tuple[int, ...], ...],
    v: tuple[int, ...],
    n: int,
) -> tuple[int, int, int]:
    """Return (own_only, both, hits) for one (L, C, v) configuration."""
    large_set = set(large)
    small_set = set(small)
    own_only = 0
    both = 0
    hits = 0
    # Here w is the projection of a host vertex carrying v's p-symbol. The host
    # vertex is in S iff w is in C-bar. A parent vertex of L is adjacent to it
    # iff they differ only at p, i.e. iff w is in L-bar (projected distance 0);
    # projected distance 1 from L-bar is host distance 2, not a witness. A
    # vertex of C is adjacent iff w is at projected distance 1 from C-bar.
    for q in new_directions(v, small):
        for symbol in range(n):
            candidate = list(v)
            candidate[q] = symbol
            w = tuple(candidate)
            if w == v or len(set(w)) < len(w) or w in small_set:
                continue
            has_big_witness = w in large_set
            has_own_witness = any(hamming_distance_one(w, c) for c in small)
            if not (has_big_witness or has_own_witness):
                continue
            hits += 1
            if has_own_witness and not has_big_witness:
                own_only += 1
                if own_only <= 1 and verbose_examples[0] > 0:
                    verbose_examples[0] -= 1
                    print(f"own-only hit: L={large} C={small} v={v} q={q} w={w}")
            elif has_big_witness and has_own_witness:
                both += 1
    return own_only, both, hits


def shared_root_count(v: tuple[int, ...], small: tuple[tuple[int, ...], ...]) -> int:
    """Number of tagged roots that ``v`` shares with points of ``small``.

    This counts roots, not points: several points of ``small`` can contain the
    same root when they differ only in the root's deleted coordinate. The
    quantity is forced to equal ``popcount(b)`` when ``small`` and
    ``small + (v,)`` are both maximum-defect sets.
    """
    v_roots = set(roots(v))
    small_roots: set[tuple[int, tuple[int, ...]]] = set()
    for c in small:
        small_roots.update(roots(c))
    return len(v_roots & small_roots)


def read_max_sets(stream) -> list[tuple[tuple[int, ...], ...]]:
    """Read ``MAXSET`` lines printed by ``max_defect_exhaustive --dump-max``."""
    sets = []
    expected_count = None
    for line in stream:
        summary = re.search(r"maxD_sets=(\d+)", line)
        if summary:
            expected_count = int(summary.group(1))
        if not line.startswith("MAXSET"):
            continue
        entries = []
        for match in re.findall(r"\(([^()]*)\)", line):
            entries.append(tuple(int(part) for part in match.split(",")))
        if entries:
            sets.append(tuple(sorted(entries)))
    unique_sets = sorted(set(sets))
    if expected_count is not None and len(unique_sets) != expected_count:
        raise SystemExit(
            f"enumerator reported {expected_count} maximum-defect sets, "
            f"but supplied {len(unique_sets)} distinct MAXSET records"
        )
    if not unique_sets:
        raise SystemExit("no MAXSET records found on stdin")
    return unique_sets


def fibre_mates(x: tuple[int, ...], large: tuple[tuple[int, ...], ...]):
    """Points of ``large`` sharing a coordinate root with ``x``."""
    x_roots = set(roots(x))
    return [other for other in large if other != x and x_roots & set(roots(other))]


def coordinate_box(large: tuple[tuple[int, ...], ...]) -> set[tuple[int, ...]]:
    """Smallest coordinate product containing ``large`` (valid words only)."""
    per_coordinate = [set() for _ in range(len(large[0]))]
    for word in large:
        for q, symbol in enumerate(word):
            per_coordinate[q].add(symbol)
    return {
        tuple(choice)
        for choice in product(*per_coordinate)
        if len(set(choice)) == len(per_coordinate)
    }


def product_large_sets(n: int, m: int) -> list[tuple[tuple[int, ...], ...]]:
    """Maximum-defect m-sets built as products of j disjoint symbol pairs.

    Requires m = 2^j and one coordinate per pair. In A(6,3) at m=8 this
    produces all 90 maximum-defect 8-sets, matching ``max_defect_exhaustive``.
    """
    if m < 2 or m & (m - 1):
        raise SystemExit("product family requires m a power of two")
    j = m.bit_length() - 1
    if n < 2 * j:
        raise SystemExit("product family requires n >= 2*log2(m)")
    generated: set[tuple[tuple[int, ...], ...]] = set()

    def build(remaining: tuple[int, ...], pairs: list[tuple[int, int]]) -> None:
        if len(pairs) == j:
            entries = []
            for choice in product((0, 1), repeat=j):
                entries.append(tuple(pair[choice[k]] for k, pair in enumerate(pairs)))
            generated.add(tuple(sorted(entries)))
            return
        for pair in combinations(remaining, 2):
            build(tuple(x for x in remaining if x not in pair), pairs + [pair])

    build(tuple(range(n)), [])
    return sorted(generated)


def rectangular_large_sets(
    n: int, sides: tuple[int, ...]
) -> list[tuple[tuple[int, ...], ...]]:
    """Generate full coordinate products on disjoint symbol sets."""
    if any(side < 1 for side in sides):
        raise SystemExit("rectangle side lengths must be positive")
    if sum(sides) > n:
        raise SystemExit("rectangle family requires disjoint symbol sets")
    generated: set[tuple[tuple[int, ...], ...]] = set()

    def build(remaining: tuple[int, ...], chosen: list[tuple[int, ...]]) -> None:
        if len(chosen) == len(sides):
            entries = tuple(sorted(product(*chosen)))
            generated.add(entries)
            return
        side = sides[len(chosen)]
        for symbols in combinations(remaining, side):
            chosen.append(symbols)
            build(
                tuple(symbol for symbol in remaining if symbol not in symbols),
                chosen,
            )
            chosen.pop()

    build(tuple(range(n)), [])
    return sorted(generated)


def nested_8_4_large_sets(n: int, d: int) -> list[tuple[tuple[int, ...], ...]]:
    """Generate a symmetry representative of nested max-defect 8+4 sets."""
    if d != 4 or n < 8:
        raise SystemExit("nested-8-4 family requires d=4 and n>=8")
    large_slice = {
        (q_symbol, r_symbol, fixed_symbol, 6)
        for q_symbol, r_symbol, fixed_symbol in product((0, 1), (2, 3), (4, 5))
    }
    small_slice = {
        (q_symbol, r_symbol, 4, 7) for q_symbol, r_symbol in product((0, 1), (2, 3))
    }
    return [tuple(sorted(large_slice | small_slice))]


def is_equality_pair(a: int, b: int) -> bool:
    """Two-slice equality: E(a+b) = E(a) + E(b) + min(a,b)."""
    return e_seq(a + b) == e_seq(a) + e_seq(b) + min(a, b)


def scan(
    n: int,
    d: int,
    m: int,
    b: int,
    max_configs: int,
    family: str,
    sides: tuple[int, ...] | None,
    allow_large_exhaustive: bool,
) -> int:
    if not (0 < b and b + 1 < m):
        raise SystemExit("require 0 < b and b + 1 < m")
    if n < d:
        raise SystemExit("require n >= d")
    if not is_equality_pair(m, b):
        raise SystemExit(f"parent slices (M,b)=({m},{b}) are not an equality pair")
    if not is_equality_pair(m, b + 1):
        raise SystemExit(f"child slices (M,a)=({m},{b + 1}) are not an equality pair")
    expected_root_count = b.bit_count()

    alphabet = words(n, d)
    target_large = e_seq(m)
    target_small = e_seq(b)
    target_child = e_seq(b + 1)

    if family == "stdin":
        large_sets = read_max_sets(sys.stdin)
        print(
            f"slice space A({n},{d}), |L|={m}, |C|={b}; stdin sets ({len(large_sets)})"
        )
        assert all(defect(m, candidate, d) == target_large for candidate in large_sets)
    elif family == "product":
        j = m.bit_length() - 1
        if d != j:
            raise SystemExit("product family requires d = log2(m)")
        large_sets = product_large_sets(n, m)
        print(
            f"slice space A({n},{d}), |L|={m}, |C|={b}; "
            f"product family ({len(large_sets)} sets)"
        )
        assert all(defect(m, candidate, d) == target_large for candidate in large_sets)
    elif family == "rectangle":
        if sides is None or len(sides) != d:
            raise SystemExit("rectangle family requires --sides with d entries")
        if prod(sides) != m:
            raise SystemExit("rectangle side-length product must equal m")
        large_sets = rectangular_large_sets(n, sides)
        print(
            f"slice space A({n},{d}), |L|={m}, |C|={b}; "
            f"rectangle family sides={sides} ({len(large_sets)} sets)"
        )
        assert all(defect(m, candidate, d) == target_large for candidate in large_sets)
    elif family == "nested-8-4":
        if m != 12:
            raise SystemExit("nested-8-4 family requires m=12")
        large_sets = nested_8_4_large_sets(n, d)
        print(
            f"slice space A({n},{d}), |L|={m}, |C|={b}; "
            f"nested 8+4 family ({len(large_sets)} sets)"
        )
        assert all(defect(m, candidate, d) == target_large for candidate in large_sets)
    else:
        candidate_count = comb(len(alphabet), m)
        if candidate_count > LARGE_EXHAUSTIVE_LIMIT and not allow_large_exhaustive:
            raise SystemExit(
                f"refusing exhaustive scan of {candidate_count} candidate sets "
                f"(limit {LARGE_EXHAUSTIVE_LIMIT}). To use the maximum-defect "
                "enumerator instead:\n\n"
                f"    ./bin/max_defect_exhaustive {n} {d} {m} --dump-max | \\\n"
                f"        python3 scripts/check_slice_witness_lemma.py "
                f"--n {n} --d {d} --m {m} --b {b} --family stdin\n\n"
                "Pass --allow-large-exhaustive to override the guard."
            )
        print(
            f"slice space A({n},{d}), |L|={m}, |C|={b}; "
            f"max-defect {m}-sets <= {candidate_count}",
            flush=True,
        )
        # Stream maximum-defect sets lazily so --max-configs can stop the
        # scan before enumerating the whole candidate space.
        large_sets = (
            candidate
            for candidate in combinations(alphabet, m)
            if defect(m, candidate, d) == target_large
        )

    configs = 0
    large_count = 0
    box_set_counts: dict[tuple[int, ...], int] = {}
    own_only_total = 0
    max_hits = 0
    bound_failures = 0
    mate_failures = 0
    own_lost_failures = 0
    hole_bound_failures = 0
    max_fmate = 0
    max_blocked = 0
    max_own_only = 0
    max_lost = 0
    # own_lost and hole_bound follow from the definitions (every hit is a
    # fibre-mate of v in the box, and blocked mates lie in C), so they are
    # sanity checks only. The substantive conjecture is the box inequality
    # box_mates - blocked <= zeros(t), which does not mention hits.
    box_failures = 0
    box_excess_by_shape: dict[tuple[int, ...], int] = {}
    box_configs_by_shape: dict[tuple[int, ...], int] = {}
    t = m + b
    allowance = t.bit_length() - t.bit_count()
    both_total = 0
    hit_total = 0
    for large in large_sets:
        large_count += 1
        box = coordinate_box(large)
        box_shape = (len(box),) + tuple(
            sorted(
                (len({word[q] for word in box}) for q in range(d)),
                reverse=True,
            )
        )
        box_set_counts[box_shape] = box_set_counts.get(box_shape, 0) + 1
        large_set = set(large)
        for v in large:
            remainder = [word for word in large if word != v]
            for small in combinations(remainder, b):
                if defect(b, small, d) != target_small:
                    continue
                child = small + (v,)
                if defect(b + 1, child, d) != target_child:
                    continue
                # Both slice memberships are maximum-defect, so the defect
                # increment already forces exactly ``popcount(b)`` shared roots;
                # this assertion documents the invariant.
                assert shared_root_count(v, small) == expected_root_count
                configs += 1
                if configs > max_configs:
                    print(f"stopped after {max_configs} configurations")
                    print(
                        f"configs={configs - 1} hits={hit_total} "
                        f"both={both_total} own_only={own_only_total} "
                        f"scanned_L_sets={large_count} (scan truncated)",
                        flush=True,
                    )
                    # 2: truncated scan, so not a pass even with no failures.
                    return 1 if bound_failures or box_failures else 2
                own_only, both, hits = classify_hits(large, small, v, n)
                own_only_total += own_only
                both_total += both
                hit_total += hits
                max_hits = max(max_hits, hits)
                if hits > allowance:
                    bound_failures += 1
                mates = fibre_mates(v, large)
                box_mates = fibre_mates(v, box)
                small_set = set(small)
                blocked = sum(1 for other in mates if other in small_set)
                lost = sum(1 for other in box_mates if other not in large_set)
                max_fmate = max(max_fmate, len(mates))
                max_blocked = max(max_blocked, blocked)
                max_own_only = max(max_own_only, own_only)
                max_lost = max(max_lost, lost)
                if hits > len(mates) - blocked:
                    mate_failures += 1
                if own_only > lost:
                    own_lost_failures += 1
                if hits > len(box_mates) - blocked:
                    hole_bound_failures += 1
                excess = len(box_mates) - blocked - allowance
                box_configs_by_shape[box_shape] = (
                    box_configs_by_shape.get(box_shape, 0) + 1
                )
                box_excess_by_shape[box_shape] = max(
                    box_excess_by_shape.get(box_shape, excess), excess
                )
                if excess > 0:
                    box_failures += 1

    if large_count == 0:
        raise SystemExit(f"no maximum-defect {m}-sets were generated for A({n},{d})")
    if family in ("exhaustive", "stdin"):
        print(f"maximum-defect {m}-sets: {large_count}")

    print(
        f"configs={configs} hits={hit_total} both={both_total} "
        f"own_only={own_only_total} max_hits={max_hits} "
        f"allowance=zeros({t})={allowance} bound_failures={bound_failures} "
        f"max_fmate={max_fmate} max_blocked={max_blocked} "
        f"mate_failures={mate_failures} max_own_only={max_own_only} "
        f"max_lost={max_lost} own_lost_failures={own_lost_failures} "
        f"hole_bound_failures={hole_bound_failures}"
    )
    excess_text = " ".join(
        f"{shape}:configs={box_configs_by_shape[shape]},max_gap={gap}"
        for shape, gap in sorted(box_excess_by_shape.items(), reverse=True)
    )
    print(
        f"box_bound_failures={box_failures} "
        f"max(box_mates-blocked-zeros(t)) by side lengths: {excess_text}"
    )
    set_shape_text = " ".join(
        f"{shape}:sets={count}"
        for shape, count in sorted(box_set_counts.items(), reverse=True)
    )
    print(f"maximum-defect L sets by box size and side lengths: {set_shape_text}")
    return int(bound_failures > 0 or box_failures > 0)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=5)
    parser.add_argument("--d", type=int, default=3)
    parser.add_argument("--m", type=int, default=4)
    parser.add_argument("--b", type=int, default=2)
    parser.add_argument("--max-configs", type=int, default=2_000_000)
    parser.add_argument(
        "--family",
        choices=("exhaustive", "product", "rectangle", "nested-8-4", "stdin"),
        default="exhaustive",
        help="enumerate all max-defect m-sets or a structured family",
    )
    parser.add_argument(
        "--sides",
        type=lambda value: tuple(int(part) for part in value.split(",")),
        help="comma-separated side lengths for --family rectangle",
    )
    parser.add_argument(
        "--allow-large-exhaustive",
        action="store_true",
        help="allow exhaustive enumeration above 50 million candidate sets",
    )
    args = parser.parse_args()
    return scan(
        args.n,
        args.d,
        args.m,
        args.b,
        args.max_configs,
        args.family,
        args.sides,
        args.allow_large_exhaustive,
    )


if __name__ == "__main__":
    raise SystemExit(main())

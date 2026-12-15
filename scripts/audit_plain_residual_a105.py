#!/usr/bin/env python3
"""Reproduce the plain-recursion residue count for A(10,5), R=26.

Uses the exact ``phi94ext`` values from the Lean module and parses its explicit
``closedTargetsAll`` list. This checks arithmetic state coverage only; it does
not enumerate graph sets.
"""

from __future__ import annotations

import ast
import re
from pathlib import Path

from independent_bound_audit import partitions

ROOT = Path(__file__).resolve().parents[1]
LEAN_FILE = ROOT / "proofs/Arrangement/A105ProfileClosureResearch.lean"

# Exact values of phi94ext in A105ProfileClosureResearch.lean, including its
# fallback phi94small for sizes 1..16. Keep this separate from
# independent_bound_audit.PHI94: that is the stronger rooted/combined Python
# profile and is not the profile consumed by Lean's plainBound certificates.
LEAN_PHI94EXT = [
    None,
    20,
    34,
    47,
    56,
    67,
    76,
    84,
    88,
    95,
    102,
    109,
    116,
    123,
    126,
    129,
    128,
    135,
    141,
    143,
    145,
    144,
    152,
    157,
    162,
    163,
    168,
]


def closed_targets() -> set[tuple[int, tuple[int, ...]]]:
    source = LEAN_FILE.read_text()
    start = source.index("def closedTargetsAll")
    end = source.index("\ndef checkClosedTargetsAll", start)
    block = source[start:end]
    entries = re.findall(r"\((\d+),\s*(\[[^]]*\])\)", block)
    return {(int(a), tuple(ast.literal_eval(values))) for a, values in entries}


def plain_bound(part: tuple[int, ...], pool_size: int) -> int:
    """Evaluate Lean's plainBoundListFull for N=9, K=4, R=26."""
    sizes = part + (0,) * (10 - len(part))
    bases: list[int] = []
    useful: list[int] = []
    for size in sizes:
        phi = LEAN_PHI94EXT[size] if size else 0
        base = max(0, phi + size - pool_size)
        capacity = pool_size - size
        usable = min(capacity, pool_size + base - phi - size)
        bases.append(base)
        useful.append(usable)
    return 6 * pool_size - 26 + sum(bases) + max(0, 4 * pool_size - sum(useful))


def main() -> None:
    closed = closed_targets()
    residual: list[tuple[tuple[int, ...], list[tuple[int, int]]]] = []
    low_state_count = 0
    for part in partitions(26, 26, 10):
        padded = part + (0,) * (10 - len(part))
        if (part[0], padded) in closed:
            continue
        values = [(plain_bound(part, p), p) for p in range(part[0], 27)]
        low = [(bound, p) for bound, p in values if bound < 298]
        low_state_count += len(low)
        residual.append((part, values))

    easy = [
        (part, min(bound for bound, _ in values))
        for part, values in residual
        if min(bound for bound, _ in values) >= 298
    ]
    survivors = [
        (part, min((bound, p) for bound, p in values if bound < 298))
        for part, values in residual
        if any(bound < 298 for bound, _ in values)
    ]
    survivors.sort(key=lambda item: item[1])

    print(f"closedTargetsAll entries: {len(closed)}")
    print(f"omitted partition shapes: {len(residual)}")
    print(f"omitted shapes plain-closed for every feasible P: {len(easy)}")
    print(f"shapes with a sub-298 state: {len(survivors)}")
    print(f"sub-298 (shape,P) states: {low_state_count}")
    print("weakest states (shape, bound, P, deficit):")
    for part, (bound, p) in survivors[:15]:
        print(f"  {part}, {bound}, {p}, {298 - bound}")


if __name__ == "__main__":
    main()

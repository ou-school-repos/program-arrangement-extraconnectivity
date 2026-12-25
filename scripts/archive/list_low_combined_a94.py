#!/usr/bin/env python3
"""List A(9,4) (partition, P) states at size R whose combined bound is < target.

Same per-state bound as combined_slice_residue.build_profiles (unified
max-degree bound and degree-augmented bound over A(8,3) slices).
Usage: list_low_combined_a94.py [R=18] [target=148]
"""

import sys

from combined_slice_residue import (
    build_profiles,
    g83_inside,
    root_bound_83,
    unified_slice_bound,
)
from slice_induction_bound import (
    degree_augmented_slice_lower_bound,
    partitions,
    verts,
)


def main():
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    target = int(sys.argv[2]) if len(sys.argv) > 2 else 148
    if not 1 <= R <= 26:
        raise SystemExit(f"R must be in 1..26 (got {R})")
    _, new83, _ = build_profiles(26)
    rows = []
    for part in partitions(R, min(R, verts(8, 3)), 9):
        terms = [new83[a] for a in part]
        for P in range(part[0], R + 1):
            u = unified_slice_bound(
                5, 4, R, part, terms, P, lambda a, e, t=terms: root_bound_83(t[0], a, e)
            )
            old = 10**9
            for d in range(0, min(15, part[0] - 1) + 1):
                g = g83_inside(part[0], d)
                rb = {(part[0], d): max(terms[0], g if g is not None else 0)}
                v = degree_augmented_slice_lower_bound(5, 4, R, part, terms, P, rb, d)
                if v is not None:
                    old = min(old, v)
            val = max(u if u is not None else -1, old if old < 10**9 else -1)
            if 0 <= val < target:
                rows.append((val, part, P))
    for r in sorted(rows):
        print(*r)
    print(len(rows), "states below", target)


if __name__ == "__main__":
    main()

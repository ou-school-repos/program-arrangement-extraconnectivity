#!/usr/bin/env python3
"""Enumerate the fully tight multi-slice cases for D=54 in A(10,5), R=26.

For these eight partitions the slice-arithmetic ceiling is exactly 54. Thus
D=54 forces every slice to have maximum defect and forces the union of the
projected slices to have size equal to the largest slice. Enumeration uses
the classified binary-ball/ternary-lift slice shapes, so this check is
conditional on that classification.

The partitions with arithmetic ceiling 55 have one unit of slack and are not
covered here; they allow either one defect-one slice or one extra projected
word. Those are the next unresolved cases after this run.
"""

from __future__ import annotations

from itertools import product

import enumerate_d55_tight_slices as tight

PARTITIONS = (
    (24, 1, 1),
    (17, 8, 1),
    (16, 8, 1, 1),
    (15, 10, 1),
    (14, 11, 1),
    (12, 12, 1, 1),
    (9, 8, 8, 1),
    (8, 8, 8, 1, 1),
)


def main() -> None:
    index, adj = tight.graph_data()
    overall = 10**9
    for part in PARTITIONS:
        total, counts, best = tight.one_partition(part, index, adj, target_defect=54)
        max_x = 650 - 6 * 54 - best if total else None
        print(
            f"{part}: count={total} min_boundary={best if total else 'none'} "
            f"max_X={max_x} distribution={dict(sorted(counts.items()))}",
            flush=True,
        )
        if total:
            overall = min(overall, best)
    print("overall min boundary in fully tight D=54 cases:", overall)


if __name__ == "__main__":
    main()

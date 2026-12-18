#!/usr/bin/env python3
"""Enumerate the fully tight multi-slice cases for D=54 in A(10,5), R=26.

The eight listed partitions have arithmetic ceiling exactly 54. Every slice
must therefore be maximum-defect, and the projected slices must nest inside
the largest slice. This reuses the restricted-growth real-symbol labeller in
``a10_5_d55_region2.py``, which allows symbols to be shared across coordinates.

The seven partitions with ceiling 55 have one unit of slack and are not
covered: they allow either one defect-one slice or one extra projected word.
"""

from __future__ import annotations

import time

import a10_5_d55_region2 as region2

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
    start = time.time()

    def report(r: int, count: int, elapsed: float) -> None:
        print(
            f"  max-defect growth r={r}: {count} sets ({elapsed:.1f}s)",
            flush=True,
        )

    fam = region2.grow(max(max(part) for part in PARTITIONS), progress=report)
    print(
        "max-defect family sizes:",
        {size: len(fam[size]) for size in sorted({x for p in PARTITIONS for x in p})},
        f"({time.time() - start:.1f}s)",
        flush=True,
    )
    largest_sizes = {max(part) for part in PARTITIONS}
    reps = {
        size: region2.orbit_reps(sorted(fam[size], key=sorted))
        for size in largest_sizes
    }
    print(
        "largest-slice orbit reps:",
        {size: len(rows) for size, rows in reps.items()},
        flush=True,
    )
    overall = 10**9
    for part in PARTITIONS:
        best, dist, nabs, nreal, _ = region2.run_partition(
            part, fam, reps, target_defect=54
        )
        overall = min(overall, best)
        print(
            f"{part}: abstract={nabs} realisations={nreal} "
            f"min boundary={best} X_max={650 - 6 * 54 - best} "
            f"distribution={dict(sorted(dist.items()))} "
            f"elapsed={time.time() - start:.0f}s",
            flush=True,
        )
    print("overall minimum boundary in fully tight D=54 cases:", overall)


if __name__ == "__main__":
    main()

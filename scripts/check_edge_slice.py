#!/usr/bin/env python3
"""Test whether small sets of A(n,3) are edge-optimal inside one slice.

Fixing a coordinate gives a copy of A(n-1,2) in which each word has m = n-3
edges leaving, so Theta_{n,3}(R) <= Theta_{n-1,2}(R) + m*R. This compares the
two exhaustive profiles from `bin/arr edge-regime` and reports any R where the
inequality is strict.
"""

import subprocess
import sys

# (n, largest R the k=3 scan finishes within its leaf cap)
CASES = ((4, 8), (5, 7), (6, 6))


def theta(n: int, k: int, max_r: int) -> dict[int, int]:
    out = subprocess.run(
        ["./bin/arr", "edge-regime", str(n), str(k), str(max_r)],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    ).stdout.split("\n")
    rows = {}
    for line in out[2:]:
        if line in ("exact", "upper"):
            break
        size, boundary = line.split()
        rows[int(size)] = int(boundary)
    return rows


def main() -> int:
    strict = 0
    for n, max_r in CASES:
        m = n - 3
        full = theta(n, 3, max_r)
        # A(n-1,2) has (n-1)(n-2) words.
        small = theta(n - 1, 2, min(max_r, (n - 1) * (n - 2)))
        for size, boundary in small.items():
            bound = boundary + m * size
            strict += full[size] < bound
            print(f"A({n},3) R={size}: exact {full[size]}, slice {bound}")
    print(f"sizes beating the slice bound: {strict}")
    return int(strict > 0)


if __name__ == "__main__":
    sys.exit(main())

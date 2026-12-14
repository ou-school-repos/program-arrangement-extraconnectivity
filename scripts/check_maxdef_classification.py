#!/usr/bin/env python3
"""Exhaustive checks for the maximum-defect structure theorem.

Checks, in small product boxes, that:

  * the maximum defect at size m is E(m);
  * every maximum-defect set has a one-step shelling;
  * the side-size pattern is either all 2 (type I) or one 3 and the rest 2
    (type II), with the predicted slice pattern in the type-II case.

Optionally parses MAXSET lines from
``bin/max_defect_exhaustive --dump-max`` and applies the same checks.

Usage:
    python3 scripts/check_maxdef_classification.py
    python3 scripts/check_maxdef_classification.py --dump /tmp/a63r10.txt
"""

from __future__ import annotations

import argparse
import re
from collections import Counter, defaultdict
from itertools import combinations, product


def popcount(n: int) -> int:
    return bin(n).count("1")


def E(m: int) -> int:
    return sum(popcount(i) for i in range(m))


def defect(S, k: int) -> int:
    S = list(S)
    return sum(
        len(S) - len({tuple(v[q] for q in range(k) if q != p) for v in S})
        for p in range(k)
    )


def shell_step(S, k: int) -> bool:
    """Whether some vertex can be removed while keeping maximum defect."""
    S = set(S)
    m = len(S)
    if m <= 1:
        return True
    q = popcount(m - 1)
    for v in S:
        s = 0
        for p in range(k):
            if any(
                u != v and all(u[r] == v[r] for r in range(k) if r != p)
                for u in S
            ):
                s += 1
        if s == q and defect(S - {v}, k) == E(m - 1):
            return True
    return False


def classify(S, k: int) -> str:
    S = list(S)
    m = len(S)
    sides = [len({v[q] for v in S}) for q in range(k)]
    if sum(s - 1 for s in sides) != bit_length(m - 1):
        return "rigidity-fail"
    threes = [q for q in range(k) if sides[q] == 3]
    if not threes:
        return "type-I" if all(s in (1, 2) for s in sides) else "type-I-fail"
    if len(threes) != 1:
        return "multi-3-fail"
    q = threes[0]
    slices = defaultdict(list)
    for v in S:
        slices[v[q]].append(v)
    sizes = sorted(len(x) for x in slices.values())
    if len(sizes) != 3:
        return "slice-count-fail"
    if sizes[1] != sizes[2] or sizes[1] & (sizes[1] - 1):
        return "type-II-size-fail"
    return "type-II"


def bit_length(n: int) -> int:
    return n.bit_length()


def check_box(shape: tuple[int, ...]) -> int:
    k = len(shape)
    box = list(product(*[range(s) for s in shape]))
    failures = 0
    for m in range(1, len(box) + 1):
        best = -1
        sets = []
        for S in combinations(box, m):
            d = defect(S, k)
            if d > best:
                best = d
                sets = [S]
            elif d == best:
                sets.append(S)
        if best != E(m):
            print(f"  FAIL {shape} m={m}: max defect {best}, E(m)={E(m)}")
            failures += 1
        kinds = Counter(classify(S, k) for S in sets)
        not_shellable = sum(not shell_step(S, k) for S in sets)
        print(
            f"  {shape} m={m:2d}: max={best:2d} sets={len(sets):4d} "
            f"kinds={dict(kinds)} not-shellable={not_shellable}"
        )
        failures += not_shellable
        failures += sum(v for kind, v in kinds.items() if kind.endswith("fail"))
    return failures


def check_dump(path: str) -> int:
    sets = []
    for line in open(path, encoding="utf-8"):
        if line.startswith("MAXSET"):
            verts = re.findall(r"\(([^)]*)\)", line)
            sets.append(tuple(tuple(map(int, v.split(","))) for v in verts))
    if not sets:
        print(f"  {path}: no MAXSET lines")
        return 1
    k = len(sets[0][0])
    kinds = Counter(classify(S, k) for S in sets)
    not_shellable = sum(not shell_step(S, k) for S in sets)
    print(
        f"  {path}: sets={len(sets)} kinds={dict(kinds)} "
        f"not-shellable={not_shellable}"
    )
    return not_shellable + sum(v for kind, v in kinds.items() if kind.endswith("fail"))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dump", action="append", default=[])
    args = parser.parse_args()

    failures = 0
    for shape in [(2, 2, 2), (2, 2, 2, 2), (3, 2), (3, 2, 2)]:
        failures += check_box(shape)
    for path in args.dump:
        failures += check_dump(path)

    print("OK" if failures == 0 else f"FAIL ({failures})")
    return 0 if failures == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Check (A) on maximum-defect sets emitted by max_defect_exhaustive.

The checker reads ``MAXSET`` records from stdin, verifies that each is a
maximum-defect set in ``A(n,k)``, then counts for every x the valid words in
its coordinate box that differ from x in exactly one coordinate. It reports
any violation of

    box_mates(x) <= bit_length(m - 1).

This checks enumerated host sets only; it is not a proof for arbitrary hosts.

Usage:
    ./bin/max_defect_exhaustive 6 3 6 --dump-max | \
        python3 scripts/check_valid_box_bound.py --n 6 --k 3 --m 6
"""

from __future__ import annotations

import argparse
import re
import sys
from collections import Counter


def e_seq(size: int) -> int:
    return sum(value.bit_count() for value in range(size))


def parse_max_sets(n: int, k: int, size: int) -> list[tuple[tuple[int, ...], ...]]:
    sets: list[tuple[tuple[int, ...], ...]] = []
    for line_number, line in enumerate(sys.stdin, start=1):
        if not line.startswith("MAXSET"):
            continue
        words = [
            tuple(int(value) for value in match.split(","))
            for match in re.findall(r"\(([^()]*)\)", line)
        ]
        if len(words) != size:
            raise SystemExit(
                f"line {line_number}: expected {size} vertices, got {len(words)}"
            )
        if any(
            len(word) != k
            or len(set(word)) != k
            or any(symbol < 0 or symbol >= n for symbol in word)
            for word in words
        ):
            raise SystemExit(f"line {line_number}: invalid A({n},{k}) vertex")
        if len(set(words)) != size:
            raise SystemExit(f"line {line_number}: duplicate vertex in MAXSET")
        sets.append(tuple(words))
    if not sets:
        raise SystemExit("stdin contained no MAXSET records")
    return sets


def defect(words: tuple[tuple[int, ...], ...], k: int) -> int:
    roots = {(q, word[:q] + word[q + 1 :]) for word in words for q in range(k)}
    return len(words) * k - len(roots)


def box_mates(words: tuple[tuple[int, ...], ...], x: tuple[int, ...]) -> int:
    supports = [{word[q] for word in words} for q in range(len(x))]
    used = set(x)
    mates = {
        x[:q] + (symbol,) + x[q + 1 :]
        for q in range(len(x))
        for symbol in supports[q] - used
    }
    return len(mates)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--k", type=int, required=True)
    parser.add_argument("--m", type=int, required=True)
    args = parser.parse_args()
    if args.n < args.k or args.k < 1 or args.m < 1:
        parser.error("require n >= k >= 1 and m >= 1")

    sets = parse_max_sets(args.n, args.k, args.m)
    target = e_seq(args.m)
    bound = (args.m - 1).bit_length()
    for index, words in enumerate(sets, start=1):
        actual_defect = defect(words, args.k)
        if actual_defect != target:
            raise SystemExit(
                f"MAXSET {index}: defect={actual_defect}, expected E({args.m})={target}"
            )

    counts: Counter[int] = Counter()
    failures = 0
    max_mates = 0
    for set_index, words in enumerate(sets, start=1):
        for x in words:
            mates = box_mates(words, x)
            counts[mates] += 1
            max_mates = max(max_mates, mates)
            if mates > bound:
                failures += 1
                if failures <= 5:
                    print(
                        f"FAIL set={set_index} x={x} box_mates={mates} "
                        f"bound={bound} L={words}"
                    )

    histogram = " ".join(
        f"{mates}:{vertices}" for mates, vertices in sorted(counts.items())
    )
    print(
        f"sets={len(sets)} vertices_checked={sum(counts.values())} "
        f"bound=bit_length({args.m - 1})={bound} max_box_mates={max_mates} "
        f"failures={failures} histogram(mates:vertices)={histogram}"
    )
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())

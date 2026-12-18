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
from itertools import combinations, product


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


def box_size(words: tuple[tuple[int, ...], ...]) -> int:
    """Number of valid words in the coordinate box of ``words``."""
    supports = [{word[q] for word in words} for q in range(len(words[0]))]
    return sum(1 for choice in product(*supports) if len(set(choice)) == len(choice))


def layer_report(sets: list[tuple[tuple[int, ...], ...]], k: int, m: int) -> int:
    """Report extra coordinate directions outside a top power-of-two layer.

    For each maximum-defect ``m``-set, ``p = 2^floor(log2 m)`` is the largest
    power of two not exceeding ``m``. Every maximum-defect ``p``-subset is a
    candidate layer. For each candidate the report records how many coordinates
    gain symbols outside the layer, and whether the layer is a full subcube:
    its valid box equals the layer and every side has one or two symbols.
    ``max_symbol_gain`` is the largest total number of symbols any candidate
    layer's projections gain from the remainder, the quantity the remainder
    lemma bounds by one.
    """
    p = 1 << (m.bit_length() - 1)
    layer_sets = 0
    layers = 0
    non_subcube = 0
    missing = 0
    extra_counts: Counter[int] = Counter()
    symbol_best_counts: Counter[int] = Counter()
    worst_extra = 0
    worst_any_extra = 0
    worst_best_symbol = 0
    bad_layers = 0
    max_symbol_gain = 0
    symbol_failures = 0
    failures = 0
    for words in sets:
        full = [{word[q] for word in words} for q in range(k)]
        best: int | None = None
        best_symbol: int | None = None
        found = False
        for layer in combinations(words, p):
            if defect(layer, k) != e_seq(p):
                continue
            found = True
            layers += 1
            support = [{word[q] for word in layer} for q in range(k)]
            if box_size(layer) != p or any(len(side) > 2 for side in support):
                non_subcube += 1
            symbol_gain = sum(len(full[q] - support[q]) for q in range(k))
            max_symbol_gain = max(max_symbol_gain, symbol_gain)
            best_symbol = (
                symbol_gain if best_symbol is None else min(best_symbol, symbol_gain)
            )
            extra = sum(1 for q in range(k) if support[q] != full[q])
            worst_any_extra = max(worst_any_extra, extra)
            if extra > 1:
                bad_layers += 1
            best = extra if best is None else min(best, extra)
        if not found:
            missing += 1
            continue
        layer_sets += 1
        assert best is not None and best_symbol is not None
        extra_counts[best] += 1
        symbol_best_counts[best_symbol] += 1
        worst_extra = max(worst_extra, best)
        worst_best_symbol = max(worst_best_symbol, best_symbol)
        if best > 1:
            failures += 1
        if best_symbol > 1:
            symbol_failures += 1
    histogram = " ".join(
        f"{extra}:{count}" for extra, count in sorted(extra_counts.items())
    )
    symbol_histogram = " ".join(
        f"{gain}:{count}" for gain, count in sorted(symbol_best_counts.items())
    )
    print(
        f"layer_sets={layer_sets} p=2^{p.bit_length() - 1}={p} "
        f"candidate_layers={layers} non_subcube_layers={non_subcube} "
        f"missing_layers={missing} worst_extra_coords={worst_extra} "
        f"worst_any_layer_gain={worst_any_extra} bad_layers={bad_layers} "
        f"max_symbol_gain={max_symbol_gain} "
        f"worst_best_symbol_gain={worst_best_symbol} "
        f"symbol_gain_failures={symbol_failures} "
        f"extra_histogram(sets:count)={histogram} "
        f"best_symbol_histogram(sets:count)={symbol_histogram} "
        "layer_failures="
        f"{failures + missing + non_subcube + bad_layers + symbol_failures}"
    )
    return failures + missing + non_subcube + bad_layers + symbol_failures


def shelling_peel_report(
    sets: list[tuple[tuple[int, ...], ...]], k: int, m: int
) -> int:
    """Follow a deterministic maximum-defect deletion chain down to top power."""
    p = 1 << (m.bit_length() - 1)
    gain_histogram: Counter[int] = Counter()
    coordinate_histogram: Counter[tuple[int, ...]] = Counter()
    missing_step = 0
    non_subcube = 0
    multiple_symbol_gains = 0
    max_symbol_gain = 0
    for index, words in enumerate(sets, start=1):
        current = set(words)
        while len(current) > p:
            for word in sorted(current):
                child = tuple(sorted(current - {word}))
                if defect(child, k) == e_seq(len(current) - 1):
                    current.remove(word)
                    break
            else:
                missing_step += 1
                if missing_step <= 5:
                    print(
                        f"PEEL_FAIL set={index} no_removable_vertex size={len(current)}"
                    )
                break
        if len(current) != p:
            continue
        layer = tuple(sorted(current))
        if box_size(layer) != p:
            non_subcube += 1
        layer_symbols = [{word[q] for word in layer} for q in range(k)]
        full_symbols = [{word[q] for word in words} for q in range(k)]
        gains = tuple(len(full_symbols[q] - layer_symbols[q]) for q in range(k))
        total_gain = sum(gains)
        gain_histogram[total_gain] += 1
        coordinate_histogram[gains] += 1
        max_symbol_gain = max(max_symbol_gain, total_gain)
        if total_gain > 1:
            multiple_symbol_gains += 1
    gain_text = " ".join(
        f"{gain}:{count}" for gain, count in sorted(gain_histogram.items())
    )
    coord_text = " ".join(
        f"{gains}:{count}" for gains, count in sorted(coordinate_histogram.items())
    )
    print(
        f"shelling_prefix_size={p} sets={len(sets) - missing_step} "
        f"missing_steps={missing_step} non_subcube_layers={non_subcube} "
        f"max_new_coordinate_symbols={max_symbol_gain} "
        f"sets_with_more_than_one_new_symbol={multiple_symbol_gains} "
        f"new_symbol_histogram={gain_text} coordinate_gains={coord_text}"
    )
    return missing_step + non_subcube + multiple_symbol_gains


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--k", type=int, required=True)
    parser.add_argument("--m", type=int, required=True)
    parser.add_argument(
        "--layer-check",
        action="store_true",
        help="report top-power-of-two layer gains and subcube failures",
    )
    parser.add_argument(
        "--shelling-peel-check",
        action="store_true",
        help="follow removable vertices to the top-power layer and count new symbols",
    )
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
    layer_failures = layer_report(sets, args.k, args.m) if args.layer_check else 0
    peel_failures = (
        shelling_peel_report(sets, args.k, args.m) if args.shelling_peel_check else 0
    )
    return int(failures > 0 or layer_failures > 0 or peel_failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())

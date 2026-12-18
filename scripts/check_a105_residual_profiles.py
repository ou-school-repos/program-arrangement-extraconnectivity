#!/usr/bin/env python3
"""Enumerate sorted 10-slice partitions for the A(10,5), R=26 closure.

Compare all nonincreasing 10-tuples of nonnegative integers summing to 26
with the finite `closedTargetsAll` list in A105ProfileClosureResearch.lean.
This is a coverage audit only: uncovered profiles still need a mathematical
boundary argument, and covered profiles rely on the Lean certificates.
"""

import re
import sys
from collections import Counter
from pathlib import Path

SOURCE = (
    Path(__file__).resolve().parents[1]
    / "proofs/Arrangement/A105ProfileClosureResearch.lean"
)


def partitions(total: int, slots: int, cap: int | None = None):
    if cap is None:
        cap = total
    if slots == 0:
        if total == 0:
            yield ()
        return
    for head in range(min(cap, total), -1, -1):
        for tail in partitions(total - head, slots - 1, head):
            yield (head, *tail)


def main():
    text = SOURCE.read_text()
    start = text.index("def closedTargetsAll")
    end = text.index("def checkClosedTargetsAll", start)
    block = text[start:end]
    entries = re.findall(r"\((\d+), \[([^\]]*)\]\)", block)
    expected = len(re.findall(r"\(\s*\d+\s*,\s*\[", block))
    if len(entries) != expected:
        sys.exit(
            f"parsed {len(entries)} closedTargetsAll entries but found "
            f"{expected} '(N, [' entries; format changed"
        )
    covered = {tuple(map(int, values.split(", "))) for _, values in entries}
    all_profiles = set(partitions(26, 10))
    missing = sorted(all_profiles - covered, reverse=True)
    print(f"all sorted 10-slice partitions: {len(all_profiles)}")
    print(f"listed closedTargetsAll profiles: {len(covered)}")
    print(f"uncovered residual profiles: {len(missing)}")
    print("residual counts by largest slice:")
    for largest, count in sorted(Counter(p[0] for p in missing).items(), reverse=True):
        print(f"  {largest}: {count}")
    print("all residual profiles:")
    for profile in missing:
        print("  " + ",".join(map(str, profile)))


if __name__ == "__main__":
    main()

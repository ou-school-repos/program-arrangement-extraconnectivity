#!/usr/bin/env python3
"""Regression checks for the A(10,5), R=26 plain-recursion residue audit."""

from __future__ import annotations

import subprocess
import sys


def main() -> int:
    """Run the C++ subcommands and check the logged arithmetic findings."""
    binary = "./bin/audit_plain_residual_a105"
    completed = subprocess.run(
        [binary, "plain-residue"],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    lines = completed.stdout.splitlines()
    expected_prefixes = (
        "closedTargetsAll entries: 1673",
        "omitted shapes: 88",
        "omitted shapes with no sub-298 feasible state: 0",
        "sub-298 feasible (shape,P) states: 461",
        "  244  (21,1,1,1,1,1)  P=21  deficit=54",
    )
    for prefix in expected_prefixes:
        if not any(line == prefix or line.startswith(prefix) for line in lines):
            raise AssertionError(f"missing expected audit line: {prefix!r}")

    envelope = subprocess.run(
        [binary, "a94-envelope"],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    ).stdout
    if "overall minimum=157" not in envelope or "threshold 149: PASS" not in envelope:
        raise AssertionError("two-piece A94 envelope audit mismatch")

    recursive = subprocess.run(
        [binary, "a94-recursive"],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    ).stdout
    if "A(9,4) R=27 min=248" not in recursive:
        raise AssertionError("recursive A94 profile audit mismatch")
    if "A(9,4) R=33 min=271" not in recursive:
        raise AssertionError("recursive A94 endpoint audit mismatch")

    window = subprocess.run(
        [binary, "a105-window"],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    ).stdout
    if "R=32 compatible states=1121 sub-298=4 min=292" not in window:
        raise AssertionError("A105 transition-window audit mismatch")
    if "R=33 compatible states=888 sub-298=0 min=311" not in window:
        raise AssertionError("A105 post-transition audit mismatch")

    # The two-piece envelope check and the post-cascade window are arithmetic
    # guidance, not Lean proofs; keep their status lines under regression.
    envelope = subprocess.run(
        [binary, "a94-envelope"],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if "overall minimum=157" not in envelope.stdout:
        raise AssertionError("unexpected two-piece envelope minimum")
    if "threshold 149: PASS" not in envelope.stdout:
        raise AssertionError("two-piece envelope threshold did not pass")

    window = subprocess.run(
        [binary, "a105-window"],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if "R=33 compatible states=888 sub-298=0" not in window.stdout:
        raise AssertionError("unexpected post-cascade R=33 audit line")
    if "R=32 compatible states=1121 sub-298=4" not in window.stdout:
        raise AssertionError("unexpected post-cascade R=32 audit line")

    print("plain-residual audit regression: PASS")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (
        AssertionError,
        subprocess.CalledProcessError,
    ) as error:
        print(f"plain-residual audit regression: FAIL: {error}", file=sys.stderr)
        raise SystemExit(1)

#!/usr/bin/env python3
"""Regression checks for the A(10,5), R=26 plain-recursion residue audit."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path


def run(binary: str, *arguments: str) -> str:
    """Run an audit subcommand and return stdout."""
    return subprocess.run(
        [binary, *arguments],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    ).stdout


def check_rejects_unsupported_arm(binary: str) -> None:
    """A non-literal profile arm must fail instead of being partially read."""
    proofs = Path("proofs/Arrangement")
    profile = proofs / "A105ProfileClosureResearch.lean"
    source = (proofs / "A105SliceClosureResearch.lean").read_text()
    mutated = source.replace("| 1 => 20\n", "| 1 => 20 + 1\n", 1)
    if mutated == source:
        raise AssertionError("mutation target not found in phi94small")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "slice.lean"
        path.write_text(mutated)
        result = subprocess.run(
            [binary, "plain-residue", str(profile), str(path)],
            check=False,
            capture_output=True,
            text=True,
        )
    if result.returncode == 0 or "unsupported line in phi94small" not in result.stderr:
        raise AssertionError("auditor accepted an unsupported profile arm")


def main() -> int:
    """Run the C++ subcommands and check the logged arithmetic findings."""
    binary = "./bin/audit_plain_residual_a105"
    check_rejects_unsupported_arm(binary)
    lines = run(binary, "plain-residue").splitlines()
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

    envelope = run(binary, "a94-envelope")
    if "overall minimum=157" not in envelope or "threshold 149: PASS" not in envelope:
        raise AssertionError("two-piece A94 envelope audit mismatch")

    recursive = run(binary, "a94-recursive")
    if "A(9,4) R=27 min=173" not in recursive:
        raise AssertionError("recursive A94 profile audit R=27 mismatch")
    if "A(9,4) R=33 min=194" not in recursive:
        raise AssertionError("recursive A94 profile audit R=33 mismatch")

    window = run(binary, "a105-window")
    if "R=32 compatible states=1121 sub-298=4 min=292" not in window:
        raise AssertionError("A105 transition-window audit mismatch")
    if "R=33 compatible states=888 sub-298=0 min=311" not in window:
        raise AssertionError("A105 post-transition audit mismatch")

    sharpness = run(binary, "envelope-sharpness")
    if "states checked: 276180" not in sharpness:
        raise AssertionError("linear-envelope sharpness count mismatch")
    if "minimum slack (exact - analytic): 0" not in sharpness:
        raise AssertionError("linear-envelope sharpness soundness mismatch")
    if "analytic minimum: 157 at R=27 (12,12,1,1,1), P=12" not in sharpness:
        raise AssertionError("piecewise-envelope sharpeness minimum mismatch")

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

#!/usr/bin/env python3
"""Regression checks for the A(10,5), R=26 plain-recursion residue audit."""

from __future__ import annotations

import json
import subprocess
import sys


def main() -> int:
    """Run the C++ audit and check the documented residue counts."""
    binary = "./bin/audit_plain_residual_a105"
    completed = subprocess.run(
        [binary],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    lines = completed.stdout.splitlines()
    expected_prefixes = (
        "closedTargetsAll entries: 1673",
        "omitted partition shapes: 88",
        "omitted shapes plain-closed for every feasible P: 0",
        "shapes with a sub-298 state: 88",
        "sub-298 (shape,P) states: 461",
        "  (21, 1, 1, 1, 1, 1), 244, 21, 54",
    )
    for prefix in expected_prefixes:
        if not any(line == prefix or line.startswith(prefix) for line in lines):
            raise AssertionError(f"missing expected audit line: {prefix!r}")

    structured = subprocess.run(
        [binary, "--json"],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    payload = json.loads(structured.stdout)
    if payload["omittedPartitionShapes"] != 88:
        raise AssertionError("JSON omittedPartitionShapes mismatch")
    if payload["sub298ShapePStates"] != 461:
        raise AssertionError("JSON sub298ShapePStates mismatch")
    if payload["weakest"][0]["bound"] != 244:
        raise AssertionError("JSON weakest-state mismatch")

    print("plain-residual audit regression: PASS")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (
        AssertionError,
        subprocess.CalledProcessError,
        json.JSONDecodeError,
    ) as error:
        print(f"plain-residual audit regression: FAIL: {error}", file=sys.stderr)
        raise SystemExit(1)

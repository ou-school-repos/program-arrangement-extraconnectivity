#!/usr/bin/env python3
"""Build and run the existing exhaustive collision-increment checker.

The C++ enumerator is the single source of truth for transition generation and
defect pruning. This wrapper checks its exit status and summary for each child
size from 2 through ``--max-r``; it does not reimplement the search.
"""

from __future__ import annotations

import argparse
import re
import subprocess
from pathlib import Path

RESULT_RE = re.compile(r"^RESULT .*transitions=(\d+).*violations=(\d+)$", re.MULTILINE)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("k", type=int)
    parser.add_argument("--max-r", type=int, required=True)
    parser.add_argument(
        "--tight",
        action="store_true",
        help="print tight-transition witnesses from the C++ checker",
    )
    parser.add_argument(
        "--tight-limit",
        type=int,
        help="maximum tight witnesses per child size (default: all tight steps)",
    )
    parser.add_argument(
        "--split",
        action="store_true",
        help="print per-coordinate increment splits from the C++ checker",
    )
    parser.add_argument(
        "--split-limit",
        type=int,
        help="maximum split parents per child size (default: all)",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=120,
        help="per-child-size timeout in seconds (default: 120)",
    )
    args = parser.parse_args()

    if args.n < 1 or args.k < 1 or args.k > args.n or args.max_r < 2:
        parser.error("require n >= k >= 1 and --max-r >= 2")
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    if args.tight_limit is not None and args.tight_limit < 0:
        parser.error("--tight-limit must be nonnegative")
    if args.tight_limit is not None and not args.tight:
        parser.error("--tight-limit requires --tight")
    if args.split_limit is not None and args.split_limit < 0:
        parser.error("--split-limit must be nonnegative")
    if args.split_limit is not None and not args.split:
        parser.error("--split-limit requires --split")

    root = Path(__file__).resolve().parents[1]
    binary = root / "bin" / "collision_step_exhaustive"
    subprocess.run(["make", "bin/collision_step_exhaustive"], cwd=root, check=True)

    failures = 0
    total_transitions = 0
    for child_size in range(2, args.max_r + 1):
        command = [str(binary), str(args.n), str(args.k), str(child_size)]
        if args.tight:
            command.append(
                "--tight" if args.tight_limit is None else f"--tight={args.tight_limit}"
            )
        if args.split:
            command.append(
                "--split" if args.split_limit is None else f"--split={args.split_limit}"
            )
        try:
            result = subprocess.run(
                command,
                cwd=root,
                check=False,
                capture_output=True,
                text=True,
                timeout=args.timeout,
            )
        except subprocess.TimeoutExpired:
            parser.error(
                f"timed out after {args.timeout:g}s at child size {child_size}; "
                "increase --timeout to continue"
            )

        output = result.stdout + result.stderr
        print(output, end="" if output.endswith("\n") else "\n")
        summaries = RESULT_RE.findall(result.stdout)
        if result.returncode != 0 or len(summaries) != 1:
            failures += 1
            print(
                f"CHECKER_ERROR child_size={child_size} "
                f"exit={result.returncode} summaries={len(summaries)}"
            )
        else:
            total_transitions += int(summaries[0][0])
            if int(summaries[0][1]) != 0:
                failures += 1

    print(
        f"WRAPPER_RESULT host=A({args.n},{args.k}) "
        f"transitions={total_transitions} failures={failures}"
    )
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())

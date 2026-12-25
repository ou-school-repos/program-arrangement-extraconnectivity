#!/usr/bin/env python3
"""Compatibility wrapper for the degree-augmented slice DP.

The canonical implementation lives in ``scripts/slice_induction_bound.py``
(see ``degree_augmented_slice_lower_bound`` and its main routine).

Usage:
    python3 scripts/degree_augmented_dp.py [target=298]
"""

import argparse
import sys

from slice_induction_bound import main as slice_main


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "target",
        nargs="?",
        type=int,
        default=298,
        help="report degree-augmented survivors below this target (default 298)",
    )
    args = parser.parse_args(sys.argv[1:] if argv is None else argv)
    return slice_main(["--target", str(args.target)])


if __name__ == "__main__":
    raise SystemExit(main())

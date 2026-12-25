#!/usr/bin/env python3
"""Compatibility wrapper for the C++ A(10,5), R=26 residue audit."""

from __future__ import annotations

import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / "bin" / "audit_plain_residual_a105"


def main() -> None:
    """Build-on-demand is handled by Make; execute the compiled auditor."""
    if not BINARY.exists():
        raise SystemExit(
            "missing bin/audit_plain_residual_a105; run "
            "`make bin/audit_plain_residual_a105` first"
        )
    os.chdir(ROOT)
    arguments = sys.argv[1:] or ["plain-residue"]
    os.execv(str(BINARY), [str(BINARY), *arguments])


if __name__ == "__main__":
    main()

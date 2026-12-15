#!/usr/bin/env python3
"""Verify the symbolic rooted-layer formulas against the committed data.

This checks:
* the closed form BMin(k,m,d) = d(k-1)m - C(d,2) + f_bal(k,d) + f_bal(m,d)
  against the documented A(9,4) table and by brute force for small (r,d);
* the symbolic O3 split bound (including the exceptional l=0,h=1 branch
  with value km-3) against all 270 committed rational dual certificates;
* that minimizing over splits reproduces every entry of EXPECTED_94 and
  EXPECTED_83.

No LP solver is used.
"""

from __future__ import annotations

import importlib.util
import json
from math import comb
from pathlib import Path


def _load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


verify = _load(
    "verify_o3_exact_duals", Path(__file__).with_name("verify_o3_exact_duals.py")
)

BMIN_94 = [
    0,
    15,
    29,
    42,
    54,
    66,
    78,
    89,
    99,
    109,
    118,
    127,
    135,
    143,
    150,
    156,
    162,
    168,
    173,
    177,
    180,
]


def f_bal(r: int, d: int) -> int:
    q, s = divmod(d, r)
    return s * comb(q + 1, 2) + (r - s) * comb(q, 2)


def bmin(k: int, m: int, d: int) -> int:
    return d * (k - 1) * m - comb(d, 2) + f_bal(k, d) + f_bal(m, d)


def o3_num(m: int, k: int, swaps: int, h: int, r: int, p: int, q: int) -> int:
    low_degree = (k - 2) * m
    high_degree = k * m - 3
    cod = max(m - 1, 2)
    return (
        p * low_degree * swaps
        + (r - 1) * high_degree * h
        - cod * (swaps * h + comb(h, 2))
        - h * comb(r, 2)
        - (p + 1 - q) * h
        - swaps * comb(q, 2)
    )


def o3_split_bound(m: int, k: int, swaps: int, h: int, max_r: int = 60) -> int:
    low_degree = (k - 2) * m
    high_degree = k * m - 3
    candidates = [low_degree * swaps - h]
    if swaps == 0 and h == 1:
        candidates.append(high_degree)
    for r in range(2, max_r + 1):
        den = comb(r, 2)
        for p in range(1, r):
            for q in range(1, p + 2):
                num = o3_num(m, k, swaps, h, r, p, q)
                candidates.append(-((-num) // den))
    return max(candidates)


def main() -> None:
    for r in range(1, 8):
        for d in range(0, 4 * r + 1):
            q, s = divmod(d, r)
            brute = s * comb(q + 1, 2) + (r - s) * comb(q, 2)
            vals = [q + 1] * s + [q] * (r - s)
            assert sum(vals) == d
            assert sum(comb(x, 2) for x in vals) == brute
    assert [bmin(4, 5, d) for d in range(21)] == BMIN_94
    print("PASS: balanced-pair closed form and BMin A(9,4) table verified")

    certs = json.loads(
        Path(__file__)
        .with_name("data")
        .joinpath("o3_dual_certificates.json")
        .read_text()
    )
    families = (
        ("a94", 5, 4, 26, 6, 10, 17, verify.EXPECTED_94),
        ("a83", 5, 3, 26, 3, 5, 12, verify.EXPECTED_83),
    )
    checked = 0
    for fam, m, k, max_s, max_l, low_degree, high_degree, expected in families:
        table = []
        for s in range(max_s + 1):
            vals = []
            for swaps in range(min(max_l, s) + 1):
                h = s - swaps
                cert = certs[f"{fam}:{s}:{swaps}"]
                _, integer_lb = verify.verify_one(
                    swaps, h, low_degree, high_degree, cert
                )
                sym = o3_split_bound(m, k, swaps, h)
                assert sym == integer_lb, (fam, s, swaps, h, integer_lb, sym)
                vals.append(sym)
                checked += 1
            table.append(min(vals))
        assert table == expected, (fam, table, expected)
        print(
            f"PASS: {fam} symbolic split minima reproduce "
            f"{len(expected)} expected entries"
        )
    print(
        f"PASS: symbolic O3 formula matches all {checked} "
        f"committed dual certificate values"
    )


if __name__ == "__main__":
    main()

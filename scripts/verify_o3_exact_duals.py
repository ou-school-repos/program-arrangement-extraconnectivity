#!/usr/bin/env python3
"""Generate and exactly verify rational dual certificates for the O3 LP.

The certificate proves the integer lower bound h(s) used by the rooted-layer
argument. SciPy is needed only with ``--generate`` to discover dual vectors.
Default verification uses only Python integers/Fractions and the committed JSON
certificate; it checks dual signs, every dual constraint, and the exact
objective for every split s = number_of_swaps + number_of_non_swaps.

Usage:
  python3 scripts/verify_o3_exact_duals.py [certificate.json]
  python3 scripts/verify_o3_exact_duals.py --generate [certificate.json]
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from math import comb
from pathlib import Path

EXPECTED_94 = [
    0,
    10,
    20,
    27,
    30,
    31,
    33,
    35,
    36,
    36,
    37,
    37,
    37,
    37,
    37,
    37,
    37,
    36,
    36,
    36,
    35,
    35,
    34,
    34,
    33,
    33,
    32,
]
EXPECTED_83 = [
    0,
    5,
    10,
    12,
    13,
    14,
    13,
    14,
    14,
    14,
    14,
    14,
    13,
    13,
    12,
    12,
    11,
    11,
    10,
    10,
    9,
    8,
    8,
    7,
    6,
    6,
    5,
]


def make_model(num_swaps: int, high_count: int, low_degree: int, high_degree: int):
    """Return exact integer LP data in equality/inequality/upper-bound form."""
    swaps, h = num_swaps, high_count
    amax = min(low_degree, h)
    nx, ny, nl, nm = amax + 1, 2 * h, h + 1, h
    nvars = nx + ny + nl + nm + 1

    def x(a: int) -> int:
        return a

    def y(c: int, d: int) -> int:
        return nx + c * h + d

    def low_boundary(b: int) -> int:
        return nx + ny + b

    def high_boundary(b: int) -> int:
        return nx + ny + nl + b - 1

    hh = nvars - 1
    objective = [0] * nvars
    for j in range(nx + ny, nx + ny + nl + nm):
        objective[j] = 1

    equalities: list[tuple[list[int], int]] = []

    def row(coefficients: dict[int, int], rhs: int):
        values = [0] * nvars
        for index, value in coefficients.items():
            values[index] += value
        equalities.append((values, rhs))

    row({x(a): 1 for a in range(nx)}, swaps)
    row({y(c, d): 1 for c in range(2) for d in range(h)}, h)

    coeff = {x(a): a for a in range(1, nx)}
    for d in range(h):
        coeff[y(1, d)] = coeff.get(y(1, d), 0) - 1
    row(coeff, 0)

    coeff = {y(c, d): d for c in range(2) for d in range(h)}
    coeff[hh] = -2
    row(coeff, 0)

    coeff = {low_boundary(b): 1 for b in range(nl)}
    for a in range(1, nx):
        coeff[x(a)] = a
    row(coeff, low_degree * swaps)

    coeff = {}
    for b in range(1, nl):
        coeff[low_boundary(b)] = b
    for b in range(1, nm + 1):
        coeff[high_boundary(b)] = b
    for c in range(2):
        for d in range(h):
            coeff[y(c, d)] = coeff.get(y(c, d), 0) + c + d
    high_incidence = [coeff.get(j, 0) for j in range(nvars)]

    # Total high-side incidence is at least high_degree*h. Store it as
    # -incidence <= -high_degree*h, without assuming it can be truncated.
    inequalities = [([-v for v in high_incidence], -high_degree * h)]
    coeff = {y(1, d): 1 for d in range(h)}
    inequalities.append(([coeff.get(j, 0) for j in range(nvars)], h))

    coeff = {}
    for a in range(nx):
        coeff[x(a)] = comb(a, 2)
    for c in range(2):
        for d in range(h):
            coeff[y(c, d)] = comb(c + d, 2)
    for b in range(nl):
        coeff[low_boundary(b)] = comb(1 + b, 2)
    for b in range(1, nm + 1):
        coeff[high_boundary(b)] = comb(b, 2)
    inequalities.append(
        (
            [coeff.get(j, 0) for j in range(nvars)],
            4 * (swaps * h + comb(h, 2)),
        )
    )

    upper = {}
    for a in range(nx):
        upper[x(a)] = swaps
    for c in range(2):
        for d in range(h):
            upper[y(c, d)] = h
    # Actual induced high-high edges cannot exceed C(h,2).
    upper[hh] = comb(h, 2)
    return objective, equalities, inequalities, upper


def as_fraction(value) -> Fraction:
    if isinstance(value, str):
        return Fraction(value)
    return Fraction(value)


def verify_one(swaps: int, h: int, low_degree: int, high_degree: int, cert: dict):
    objective, equalities, inequalities, upper = make_model(
        swaps, h, low_degree, high_degree
    )
    y = [as_fraction(v) for v in cert["eq"]]
    z = [as_fraction(v) for v in cert["ineq"]]
    q = {int(j): as_fraction(v) for j, v in cert["upper"]}
    if len(y) != len(equalities):
        raise ValueError(
            f"dual equality length mismatch for {(swaps, h)}: "
            f"got {len(y)}, expected {len(equalities)}"
        )
    if len(z) != len(inequalities):
        raise ValueError(
            f"dual inequality length mismatch for {(swaps, h)}: "
            f"got {len(z)}, expected {len(inequalities)}"
        )
    for i, v in enumerate(z):
        if v > 0:
            raise ValueError(
                f"dual inequality sign violation for {(swaps, h)} row {i}: {v}"
            )
    for j, v in q.items():
        if v > 0:
            raise ValueError(
                f"dual upper-bound sign violation for {(swaps, h)} var {j}: {v}"
            )
        if j not in upper:
            raise ValueError(
                f"dual upper-bound index out of range for {(swaps, h)}: {j}"
            )

    for j, cost in enumerate(objective):
        lhs = sum(Fraction(row[j]) * y[i] for i, (row, _) in enumerate(equalities))
        lhs += sum(Fraction(row[j]) * z[i] for i, (row, _) in enumerate(inequalities))
        lhs += q.get(j, Fraction(0))
        if lhs > cost:
            raise ValueError(
                f"dual feasibility violation for {(swaps, h)} var {j}: {lhs} > {cost}"
            )

    value = sum(Fraction(rhs) * y[i] for i, (_, rhs) in enumerate(equalities))
    value += sum(Fraction(rhs) * z[i] for i, (_, rhs) in enumerate(inequalities))
    value += sum(Fraction(upper[j]) * multiplier for j, multiplier in q.items())
    # Since the primal objective is integral, ceil(dual objective) is a valid
    # integral lower bound.
    integer_lb = -((-value.numerator) // value.denominator)
    return value, integer_lb


def generate(path: Path):
    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError as exc:
        raise SystemExit("--generate requires scipy and numpy") from exc

    all_certs = {}
    for family, max_s, max_l, low_degree, high_degree in (
        ("a94", 26, 6, 10, 17),
        ("a83", 26, 3, 5, 12),
    ):
        for s in range(max_s + 1):
            for swaps in range(min(max_l, s) + 1):
                h = s - swaps
                objective, equalities, inequalities, upper = make_model(
                    swaps, h, low_degree, high_degree
                )
                c = np.asarray(objective, dtype=float)
                a_eq = np.asarray([row for row, _ in equalities], dtype=float)
                b_eq = np.asarray([rhs for _, rhs in equalities], dtype=float)
                a_ub = np.asarray([row for row, _ in inequalities], dtype=float)
                b_ub = np.asarray([rhs for _, rhs in inequalities], dtype=float)
                bounds = [(0, upper.get(j)) for j in range(len(objective))]
                result = linprog(
                    c,
                    A_ub=a_ub,
                    b_ub=b_ub,
                    A_eq=a_eq,
                    b_eq=b_eq,
                    bounds=bounds,
                    method="highs",
                )
                if result.status != 0:
                    raise RuntimeError((family, s, swaps, result.message))

                from fractions import Fraction as F

                eq_dual = [
                    F(float(v)).limit_denominator(1_000_000)
                    for v in result.eqlin.marginals
                ]
                ineq_dual = [
                    F(float(v)).limit_denominator(1_000_000)
                    for v in result.ineqlin.marginals
                ]
                upper_dual = {
                    j: F(float(v)).limit_denominator(1_000_000)
                    for j, v in enumerate(result.upper.marginals)
                    if abs(float(v)) > 1e-10
                }
                cert = {
                    "eq": [str(v) for v in eq_dual],
                    "ineq": [str(v) for v in ineq_dual],
                    "upper": [[j, str(v)] for j, v in upper_dual.items()],
                }
                value, _ = verify_one(swaps, h, low_degree, high_degree, cert)
                if float(value) > float(result.fun) + 1e-7:
                    raise RuntimeError((family, s, swaps, "dual exceeds primal"))
                all_certs[f"{family}:{s}:{swaps}"] = cert

    path.write_text(json.dumps(all_certs, separators=(",", ":")) + "\n")
    print(f"wrote {len(all_certs)} exact dual certificates to {path}")


def main():
    default_path = Path(__file__).with_name("data") / "o3_dual_certificates.json"
    args = sys.argv[1:]
    path = default_path
    if args and args[0] == "--generate":
        path = Path(args[1]) if len(args) > 1 else default_path
        path.parent.mkdir(parents=True, exist_ok=True)
        generate(path)
        if len(args) > 2:
            raise SystemExit(f"unexpected arguments after --generate: {args[2:]}")
    elif args:
        path = Path(args[0])
    print(f"verifying certificate file: {path}")
    certs = json.loads(path.read_text())
    for family, max_s, max_l, low_degree, high_degree, expected in (
        ("a94", 26, 6, 10, 17, EXPECTED_94),
        ("a83", 26, 3, 5, 12, EXPECTED_83),
    ):
        table = []
        for s in range(max_s + 1):
            lower_bounds = []
            for swaps in range(min(max_l, s) + 1):
                h = s - swaps
                cert = certs[f"{family}:{s}:{swaps}"]
                value, integer_lb = verify_one(swaps, h, low_degree, high_degree, cert)
                lower_bounds.append(integer_lb)
            table.append(min(lower_bounds))
        if table != expected:
            raise ValueError(
                f"exact dual table mismatch for {family}: "
                f"got {table}, expected {expected}"
            )
        print(f"{family}: exact dual table verified: {table}")
    print(f"PASS: exactly verified {len(certs)} rational dual certificates")


if __name__ == "__main__":
    main()

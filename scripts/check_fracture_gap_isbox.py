#!/usr/bin/env python3
"""Brute-force PaperLevel.PowerOfTwoFractureGap (Claims.lean) on small A(n,k).

Mirrors the Lean definitions exactly:
  defect S = |S|*k - sum_p |pi_p(S)|          (pi_p drops coordinate p)
  IsBox d S = exists J (|J|=d) and P with |P p|=2 on J, |P p|=1 off J,
              S = { injective v : v_p in P p for all p }
and checks, for every 2^d-subset S:
  (defect S == E(2^d)  <->  IsBox d S)  and
  (not IsBox -> defect + max(d-1,0) <= E(2^d)).
A failure means the Lean Prop (or the paper claim) is wrong as stated.
"""

import itertools
import sys


def popcount(i):
    return bin(i).count("1")


def E(r):
    return sum(popcount(i) for i in range(r))


def vertices(n, k):
    return list(itertools.permutations(range(n), k))


def boxes(n, k, d):
    """All sets matching Lean's IsBox d (as frozensets of vertices)."""
    verts = vertices(n, k)
    out = set()
    syms = range(n)
    for J in itertools.combinations(range(k), d):
        choices = []
        for p in range(k):
            size = 2 if p in J else 1
            choices.append(list(itertools.combinations(syms, size)))
        for P in itertools.product(*choices):
            S = frozenset(v for v in verts if all(v[p] in P[p] for p in range(k)))
            out.add(S)
    return out


def defect(S, k):
    roots = sum(len({v[:p] + v[p + 1 :] for v in S}) for p in range(k))
    return len(S) * k - roots


def check(n, k, d):
    verts = vertices(n, k)
    size = 2**d
    box_sets = boxes(n, k, d)
    top = E(size)
    n_sets = n_box = 0
    for S in itertools.combinations(verts, size):
        n_sets += 1
        D = defect(S, k)
        is_box = frozenset(S) in box_sets
        n_box += is_box
        if (D == top) != is_box:
            return f"FAIL iff: A({n},{k}) d={d} S={S} D={D} E={top} box={is_box}"
        if not is_box and D + max(d - 1, 0) > top:
            return f"FAIL gap: A({n},{k}) d={d} S={S} D={D} E={top}"
    return f"ok A({n},{k}) d={d}: {n_sets} sets, {n_box} boxes"


CASES = [
    (4, 2, 0), (4, 2, 1), (4, 2, 2),
    (5, 2, 1), (5, 2, 2), (6, 2, 2),
    (4, 3, 1), (4, 3, 2), (4, 3, 3),
    (5, 3, 1), (5, 3, 2),
    (5, 4, 1),
]  # fmt: skip

if __name__ == "__main__":
    bad = 0
    for n, k, d in CASES:
        msg = check(n, k, d)
        print(msg, flush=True)
        bad += msg.startswith("FAIL")
    sys.exit(1 if bad else 0)

"""Brute-force isomorphism-class counts of R-sets in A(k*R,k), to validate the
`leaves` column of src/audit_frozen_hull.cpp (classes up to symbol relabeling and
coordinate permutation).

A class is canonicalized exactly: over every vertex ordering and coordinate
permutation, relabel symbols by first appearance and take the minimum.

Usage: check_canonical_orbits.py K R [--connected]
Expected (audit_frozen_hull --raw / components): k=2,R=3 -> 12; k=2,R=4 -> 51.
"""

import itertools
import sys


def canon(S, k):
    best = None
    for perm in itertools.permutations(range(k)):
        T = [tuple(v[i] for i in perm) for v in S]
        for order in itertools.permutations(T):
            lab = {}
            out = []
            for v in order:
                w = []
                for c in v:
                    if c not in lab:
                        lab[c] = len(lab)
                    w.append(lab[c])
                out.append(tuple(w))
            key = tuple(sorted(out))
            if best is None or key < best:
                best = key
    return best


def connected(S):
    S = list(S)
    seen = {0}
    stack = [0]
    while stack:
        i = stack.pop()
        for j in range(len(S)):
            if j not in seen and set(S[i]) & set(S[j]):
                seen.add(j)
                stack.append(j)
    return len(seen) == len(S)


def main():
    k, R = int(sys.argv[1]), int(sys.argv[2])
    conn = "--connected" in sys.argv
    verts = list(itertools.permutations(range(k * R), k))
    # Restrict to sets containing the anchor vertex (0..k-1) after relabeling:
    # every class has a representative containing it, so this loses no class.
    anchor = tuple(range(k))
    rest = [v for v in verts if v != anchor]
    classes = set()
    for tail in itertools.combinations(rest, R - 1):
        S = (anchor,) + tail
        if conn and not connected(S):
            continue
        classes.add(canon(S, k))
    print(f"k={k} R={R} connected={conn}: {len(classes)} classes")


if __name__ == "__main__":
    main()

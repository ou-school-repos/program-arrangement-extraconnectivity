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
    """Canonical form under symbol relabeling and coordinate permutations.

    Anchors one vertex as (0,...,k-1), then explores only strictly increasing
    relabeled-key orders with prefix pruning (instead of all R! vertex orders).
    """
    S = [tuple(v) for v in S]
    n = len(S)
    best = None
    for perm in itertools.permutations(range(k)):
        T = [tuple(v[i] for i in perm) for v in S]
        for ai in range(n):
            anchor = T[ai]
            lab = {c: q for q, c in enumerate(anchor)}
            keys = (tuple(range(k)),)

            def dfs(depth, used, lab, nextlab, keys):
                nonlocal best
                if best is not None:
                    for i in range(depth):
                        if keys[i] != best[i]:
                            if keys[i] > best[i]:
                                return
                            break
                if depth == n:
                    if best is None or keys < best:
                        best = keys
                    return
                prev = keys[-1]
                prefix_eq = best is not None and keys == best[:depth]
                for j in range(n):
                    if used & (1 << j):
                        continue
                    nl = lab.copy()
                    nxt = nextlab
                    w = []
                    for c in T[j]:
                        if c not in nl:
                            nl[c] = nxt
                            nxt += 1
                        w.append(nl[c])
                    key = tuple(w)
                    if key <= prev:
                        continue
                    if prefix_eq and key > best[depth]:
                        continue
                    dfs(depth + 1, used | (1 << j), nl, nxt, keys + (key,))

            dfs(1, 1 << ai, lab, k, keys)
    return best


def connected(S):
    S = list(S)
    seen = {0}
    stack = [0]
    while stack:
        i = stack.pop()
        for j in range(len(S)):
            if j not in seen and sum(a != b for a, b in zip(S[i], S[j])) == 1:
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

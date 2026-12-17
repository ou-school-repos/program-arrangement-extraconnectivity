"""Second per-state gate at A(10,5), R=26 (from the other agent, moved from /tmp).

Checks the star, the Hamming ball and an annealed 298 set coordinate by
coordinate.  NOTE: it imports extra_budget_bound from combined_slice_residue
and reimplements the unified bound locally as fixed_unified; it does not
import unified_slice_bound.  It is a second gate on the same formulas, not an
independent reimplementation.
"""

from __future__ import annotations

from collections import Counter, defaultdict
from functools import lru_cache

from a94_degree_augmented import lifted_profiles
from check_rooted_profile_bound import b_min, rooted_layered_lower
from combined_slice_residue import M, extra_budget_bound
from slice_induction_bound import degree_augmented_slice_lower_bound, slice_lower_bound

N, K, R = 10, 5, 26


def neighbors(v, host):
    used = set(v)
    for p in range(len(v)):
        for y in host:
            if y not in used:
                yield v[:p] + (y,) + v[p + 1 :]


def boundary(S):
    ss = set(S)
    return len({w for v in ss for w in neighbors(v, range(N))} - ss)


def state_roots(S):
    """Return every coordinate state and every tied largest projection slice."""
    result = []
    for p in range(K):
        groups = defaultdict(set)
        for v in S:
            groups[v[p]].add(v[:p] + v[p + 1 :])
        part = tuple(sorted((len(g) for g in groups.values()), reverse=True))
        P = len(set().union(*groups.values()))
        largest = max(map(len, groups.values()))
        for sym, Q in groups.items():
            if len(Q) != largest:
                continue
            # The global e in the proof ranges over all injective projections,
            # including tuples containing the large-slice label. Such tuples
            # can have larger Q-neighbourhood degree than tuples in Q's host.
            host = range(N)
            multiplicity = Counter()
            for q in Q:
                for w in neighbors(q, host):
                    multiplicity[w] += 1
            e = max(multiplicity.values(), default=0)
            delta = max((multiplicity[q] for q in Q), default=0)
            result.append((p, sym, part, P, e, delta))
    return result


def fixed_unified(m, k, R, part, terms, P, e, root_bound):
    """Per-state form of the global-e incidence bound, with e fixed."""
    n = m + k
    a = part[0]
    x = P - a
    if x < 0 or x > R - a:
        return None
    c = max((k - 1) * (m - 1), m)
    G = root_bound(a, e)
    if G is None:
        return None
    phi = [G, *terms[1:]]
    cap = [x] + [b * min(c, e) + x for b in part[1:]]
    active = 0
    freecap = 0
    for b, value, cp in zip(part, phi, cap):
        cc = value - P + b
        floor = max(0, value - cp)
        bi = max(floor, cc)
        ui = min(P - b, max(0, bi - cc))
        active += bi
        freecap += ui
    quota = (k - 1) * P
    if quota > n * P - R:
        return None
    active_quota = max(0, quota - (n - len(part)) * P)
    return (m + 1) * P - R + active + max(0, active_quota - freecap)


def build_state_bound():
    old_L, new83, new94 = lifted_profiles(26)
    depth9 = tuple(b_min(4, 5, d)[0] for d in range(21))

    @lru_cache(maxsize=None)
    def lay9(a, e, inside):
        try:
            return rooted_layered_lower(4, 5, depth9, a, e, root_in_Q=inside)[0]
        except ValueError:
            return None

    @lru_cache(maxsize=None)
    def rb94(a, e):
        c = []
        if e <= a - 1 and (g := lay9(a, e, True)) is not None:
            c.append(max(new94[a], g))
        if e <= a:
            g = lay9(a, e, False)
            if g is not None:
                c.append(max(new94[a], g))
            elif e <= M + 1:
                c.append(new94[a])
        if e <= M + 1:
            c.append(new94[a])
        return min(c) if c else None

    def bound(part, P, e, delta):
        terms = [new94[a] for a in part]
        # Fix e at the observed maximum degree, rather than minimizing over it.
        unified = fixed_unified(5, 5, R, part, terms, P, e, lambda a, ee: rb94(a, ee))
        degree = degree_augmented_slice_lower_bound(
            5,
            5,
            R,
            part,
            terms,
            P,
            {(part[0], delta): max(new94[part[0]], lay9(part[0], delta, True) or 0)},
            delta,
        )
        old = slice_lower_bound(5, 5, R, part, [old_L[4][a] for a in part], P)
        val = max(x for x in (unified, degree, old) if x is not None)
        if val < 298:
            extra = extra_budget_bound(part, P, terms, lambda a, ee: rb94(a, ee))
            if extra is not None:
                val = max(val, extra)
        return val

    return bound


def sample_sets():
    # A simulated-annealing incumbent and its canonical Hamming-ball witness.
    annealed = [
        tuple(map(int, v))
        for v in """01234 01239 01284 01289 01734 01739 01784 06234 06239 06284
        06734 06739 06784 51234 51239 51284 51289 51734 51739 51784
        56234 56239 56284 56734 56739 56784""".split()
    ]
    ball = []
    for i in range(26):
        v = [0, 1, 2, 3, 4]
        for bit in range(5):
            if i >> bit & 1:
                v[bit] = 5 + bit
        ball.append(tuple(v))
    center = (0, 1, 2, 3, 4)
    star = [center]
    for p in range(5):
        for y in range(5, 10):
            star.append(center[:p] + (y,) + center[p + 1 :])
    return [
        ("annealed-298", annealed, 298),
        ("Hamming-298", ball, 298),
        ("full-star-300", star, 300),
    ]


def main():
    bound = build_state_bound()
    for name, S, expected_boundary in sample_sets():
        actual = boundary(S)
        if len(S) != R:
            raise AssertionError((name, len(S)))
        if actual != expected_boundary:
            raise AssertionError((name, "boundary", actual, expected_boundary))
        checked = []
        for p, sym, part, P, e, delta in state_roots(S):
            if part == (21, 1, 1, 1, 1, 1) and P == 21:
                checked.append((p, part, P, e, delta, "separate-root-proof"))
                continue
            b = bound(part, P, e, delta)
            checked.append((p, part, P, e, delta, b))
            if actual < b:
                raise AssertionError((name, actual, p, part, P, e, delta, b))
        print(f"{name}: external boundary={actual}; coordinate states={checked}")
    print(
        "PASS: every sampled external boundary dominates every applicable state bound"
    )


if __name__ == "__main__":
    main()

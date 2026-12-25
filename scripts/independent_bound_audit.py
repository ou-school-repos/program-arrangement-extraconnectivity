"""Independent, doc-derived audit of the per-state combined A(10,5) bound.

This file deliberately does not read the implementation source. It evaluates
its documented formulas and uses the current module only as a black-box oracle.
"""

import time
from functools import lru_cache
from math import comb

# Documented proved A(9,4) lower profile (combined degree lift).
PHI94 = [
    None,
    20,
    34,
    47,
    56,
    68,
    76,
    84,
    88,
    99,
    104,
    112,
    116,
    123,
    126,
    129,
    128,
    139,
    144,
    152,
    156,
    163,
    166,
    169,
    168,
    177,
    180,
]
# B_min(0..20), from rooted-profile-analysis.md.
BMIN = [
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
# Certified dual-bound table, imported as data from its separate verifier.
# Dual-certified O3 H-bound table (s=0..26), transcribed from the proof note.
O3_H_BOUND = (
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
)


def partitions(total, maxpart, maxlen):
    def rec(rem, mx, left, cur):
        if rem == 0:
            yield tuple(cur)
            return
        if left == 0:
            return
        for z in range(min(rem, mx), 0, -1):
            cur.append(z)
            yield from rec(rem - z, z, left - 1, cur)
            cur.pop()

    yield from rec(total, min(total, maxpart), maxlen, [])


def layer(a, d, inside):
    l1 = 20 - d if inside else (1 if d > 0 else 0)
    t = a - 1 - d if inside else a - d
    if t < 0 or t >= len(O3_H_BOUND):
        return None
    best = 10**9
    for t2 in range(t + 1):
        t3 = t - t2
        shadow = max(0, 10 * t2 - comb(t2, 2) - t3)
        best = min(best, l1 + max(0, BMIN[d] - t2) + max(shadow, O3_H_BOUND[t3]))
    return best


def root_g(a, e):
    base = PHI94[a]
    candidates = []
    if e <= a - 1:
        value = layer(a, e, True)
        if value is not None:
            candidates.append(max(base, value))
    if e <= a:
        value = layer(a, e, False)
        if value is not None:
            candidates.append(max(base, value))
    # A projection containing the big slice's fixed symbol is an exceptional
    # non-vertex root; its degree is at most 6, so only the plain base applies.
    if e <= 6:
        candidates.append(base)
    return min(candidates) if candidates else None


def plain_bound(part, P, terms):
    R = sum(part)
    n = 10
    s = len(part)
    if P < part[0] or R > 6 * P:
        return None
    quota = 4 * P
    qactive = max(0, quota - (n - s) * P)
    if qactive > quota:
        return None
    base = 0
    free = (n - s) * P
    for a, phi in zip(part, terms):
        c = phi - P + a
        base += max(0, c)
        free += min(P - a, max(0, -c))
    return 6 * P - R + base + max(0, quota - free)


def ordinary_bound(part, P, terms):
    """Global-e bound, minimizing the documented incidence allocation."""
    R = sum(part)
    n = 10
    s = len(part)
    a0 = part[0]
    x = P - a0
    if x < 0 or R > 6 * P:
        return None
    quota = 4 * P
    if quota > n * P - R:
        return None
    qactive = max(0, quota - (n - s) * P)
    best = 10**9
    for e in range(21):
        G = root_g(a0, e)
        if G is None:
            continue
        phi = [G, *terms[1:]]
        caps = [x] + [b * min(16, e) + x for b in part[1:]]
        base = 0
        free = 0
        for a, value, cap in zip(part, phi, caps):
            c = value - P + a
            floor = max(0, value - cap)
            base += max(floor, c)
            free += min(P - a, max(0, max(floor, c) - c))
        best = min(best, 6 * P - R + base + max(0, qactive - free))
    return None if best == 10**9 else best


def _prune_frontier(costs):
    """Keep only Pareto-undominated (useful, cost) pairs (larger useful better)."""
    best_cost = 10**9
    frontier = []
    for useful in sorted(costs, reverse=True):
        cost = costs[useful]
        if cost < best_cost:
            frontier.append((useful, cost))
            best_cost = cost
    return frontier


def extra_bound(part, P, terms):
    R = sum(part)
    n = 10
    a0 = part[0]
    x = P - a0
    s = len(part)
    r = s - 1
    if x < 0 or R > 6 * P:
        return None
    quota = 4 * P
    qactive = max(0, quota - (n - s) * P)
    m0 = max(0, min(r, 5) - 1)
    m1 = max(0, min(r, 6) - 1)
    delta = m1 - m0
    # For a fixed f0, raising the small-slice incidence sum fs above
    # max(0, qactive - f0) only raises every slice's residual and lowers its
    # useful absorption, so an optimum occurs at the minimum feasible fs.
    f0_max = min(x, quota)
    max_fs = min(qactive, sum(P - b for b in part[1:]))
    us_cap = m0 * x + delta * f0_max
    best = 10**9
    # The slice options (and hence the small-slice DP) depend on e only through
    # min(16, e), so reuse the DP for all e in the same cap group.
    dp_cache = {}
    for e in range(21):
        G = root_g(a0, e)
        if G is None:
            continue
        cap = min(16, e)
        if cap not in dp_cache:
            dp = [[] for _ in range(max_fs + 1)]
            dp[0] = [(0, 0)]
            for b, phi in zip(part[1:], terms[1:]):
                qcap = b * cap
                max_fi = min(P - b, max_fs)
                opts = []
                for fi in range(max_fi + 1):
                    slack = P - fi - b
                    residual = max(0, phi - min(slack, qcap))
                    need = max(0, min(phi, slack) - qcap)
                    useful = min(x, need)
                    opts.append((useful, residual))
                nxt_maps = [{} for _ in range(max_fs + 1)]
                for fs in range(max_fs + 1):
                    frontier = dp[fs]
                    if not frontier:
                        continue
                    for fi in range(min(max_fi, max_fs - fs) + 1):
                        useful, residual = opts[fi]
                        target = nxt_maps[fs + fi]
                        for old_us, old_cost in frontier:
                            new_us = old_us + useful
                            if new_us > us_cap:
                                new_us = us_cap
                            new_cost = old_cost + residual
                            if new_cost < target.get(new_us, 10**9):
                                target[new_us] = new_cost
                dp = [_prune_frontier(costs) if costs else [] for costs in nxt_maps]
            dp_cache[cap] = dp
        dp = dp_cache[cap]
        for f0 in range(f0_max + 1):
            target_fs = max(0, qactive - f0)
            if target_fs > max_fs:
                continue
            # Big slice has only x-f0 eligible extra projections.
            bigres = max(0, G - (x - f0))
            extra_budget = m0 * x + delta * f0
            constraint = 6 * P - R + bigres
            for us, cost in dp[target_fs]:
                total = constraint + cost - min(extra_budget, us)
                if total < best:
                    best = total
    return None if best == 10**9 else best


def degree_aug_one(part, P, terms, delta):
    """One fixed-Delta rooted bound, from the documented absorption caps."""
    R = sum(part)
    n = 10
    s = len(part)
    largest = part[0]
    extra = P - largest
    if extra < 0 or R > 6 * P or delta < 0 or delta > largest - 1:
        return None
    rooted = layer(largest, delta, True)
    if rooted is None:
        return None
    phi = [max(terms[0], rooted), *terms[1:]]
    per_vertex = 4 * min(4, delta + 1)
    inside = min(20, delta)
    caps = [extra]
    for a in part[1:]:
        caps.append(a * inside + min(a, extra) * max(0, per_vertex - inside) + extra)
    quota = 4 * P
    if quota > n * P - R:
        return None
    active_quota = max(0, quota - (n - s) * P)
    base = 0
    free = 0
    for a, value, cap in zip(part, phi, caps):
        c = value - P + a
        floor = max(0, value - cap)
        b = max(floor, c)
        u = min(P - a, max(0, b - c))
        base += b
        free += u
    return 6 * P - R + base + max(0, active_quota - free)


def degree_aug_bound(part, P, terms):
    vals = [degree_aug_one(part, P, terms, d) for d in range(min(20, part[0] - 1) + 1)]
    vals = [v for v in vals if v is not None]
    return min(vals) if vals else None


def oracle_degree_root(a, delta):
    """Rooted inside bound supplied to the oracle degree-augmented stage."""
    inside = layer(a, delta, True)
    return max(PHI94[a], inside if inside is not None else 0)


def main():
    # Black-box oracle import only after implementing the independent formulas.
    import combined_slice_residue as oracle

    @lru_cache(None)
    def oracle_root(a, e):
        return root_g(a, e)

    states = 0
    mismatches = []
    survivors = []
    start = time.time()
    for index, part in enumerate(partitions(26, 26, 10), start=1):
        terms = [PHI94[a] for a in part]
        for P in range(part[0], 27):
            pl = plain_bound(part, P, terms)
            if pl is None:
                continue
            ob = ordinary_bound(part, P, terms)
            eb = extra_bound(part, P, terms)
            dag = degree_aug_bound(part, P, terms)
            mine = max(pl, ob or -1, eb or -1, dag or -1)
            # Oracle implementation is invoked as a black box for the same state.
            u = oracle.unified_slice_bound(5, 5, 26, part, terms, P, oracle_root)

            def rb(a, e):
                return oracle_root(a, e)

            ex = oracle.extra_budget_bound(part, P, terms, rb)
            # Plain oracle formula from the documented exact incidence allocation.
            op = oracle.slice_lower_bound(5, 5, 26, part, terms, P)
            oracle_deg = None
            for delta in range(min(20, part[0] - 1) + 1):
                value = oracle.degree_augmented_slice_lower_bound(
                    5, 5, 26, part, terms, P, oracle_degree_root, delta
                )
                if value is not None and (oracle_deg is None or value < oracle_deg):
                    oracle_deg = value
            theirs = max(
                op if op is not None else -1,
                u if u is not None else -1,
                ex if ex is not None else -1,
                oracle_deg if oracle_deg is not None else -1,
            )
            states += 1
            if mine != theirs:
                mismatches.append(
                    (mine, theirs, part, P, pl, ob, eb, dag, op, u, ex, oracle_deg)
                )
            if mine < 298:
                survivors.append((mine, part, P))
        print(
            f"progress partition {index}: part={part} states={states} "
            f"mismatches={len(mismatches)} survivors={len(survivors)} "
            f"elapsed={time.time() - start:.1f}s",
            flush=True,
        )
    print("states checked", states, "mismatches", len(mismatches))
    print("first mismatches", mismatches[:20])
    print("survivors", len(survivors), survivors[:20])


if __name__ == "__main__":
    main()

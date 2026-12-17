#!/usr/bin/env python3
"""Node counts for the pruned shape walk planned for the Lean A(10,5) bootstrap.

A node is a non-increasing prefix of a slice shape.  It is pruned when
sum(phi(prefix)) + rem * min_{1<=x<=cap} phi(x)/x already reaches the target,
i.e. no completion needs the full bound.  Small counts mean Lean can check the
rung by `decide` with no lower-bound table.
"""

phi72 = [0, 10, 14, 17, 16, 19, 18, 20, 19, 18, 20, 19, 18, 19, 18, 17, 16]
phi83 = [
    0,
    15,
    24,
    32,
    36,
    43,
    46,
    49,
    48,
    55,
    58,
    61,
    60,
    66,
    68,
    70,
    69,
    72,
    72,
    73,
    74,
    75,
    76,
    78,
    77,
    77,
    76,
]
phi94 = [
    0,
    20,
    34,
    47,
    56,
    67,
    76,
    84,
    88,
    95,
    102,
    109,
    116,
    123,
    126,
    129,
    128,
    135,
    141,
    143,
    145,
    144,
    152,
    157,
    162,
    163,
    168,
]


def pad(t, c):
    return t + [c] * (61 - len(t))


def walk(parts, R, T, phi):
    # slope[c] = (num, den) of the smallest phi(x)/x over x <= c
    slope, best = [None], (10**9, 1)
    for x in range(1, 61):
        if phi[x] * best[1] < best[0] * x:
            best = (phi[x], x)
        slope.append(best)
    nodes = leaves = 0

    def go(slots, rem, cap, acc):
        nonlocal nodes, leaves
        nodes += 1
        if rem == 0:
            leaves += 1
            return
        if slots == 0:
            return
        cap = min(cap, rem)
        num, den = slope[cap]
        if acc * den + rem * num >= T * den or slots * cap < rem:
            return
        for x in range(1, cap + 1):
            go(slots - 1, rem - x, x, acc + phi[x])

    go(parts, R, R, 0)
    return nodes, leaves


rungs = [
    ("phi83", 8, 27, 45, pad(phi72, 0)),
    ("phi94", 9, 27, 170, pad(phi83, 45)),
    ("phi105", 10, 33, 298, pad(phi94, 170)),
]
for name, parts, lo, T, phi in rungs:
    res = [walk(parts, R, T, phi) for R in range(lo, 61)]
    print(
        name,
        "nodes",
        sum(n for n, _ in res),
        "max per R",
        max(n for n, _ in res),
        "leaves",
        sum(lv for _, lv in res),
    )

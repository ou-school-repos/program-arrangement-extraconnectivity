#!/usr/bin/env python3
"""Which A(10,5) slice shapes survive plain recursion at r = 31, 32, and what
lower bounds on Phi_{9,4} would close them?

PROVED is the Lean table (phi94ext, volumes 1..26; 170 above, from
A105BootstrapWalk).  UPPER are local-search values (`hb_conjecture_check anneal
9 4 1 26 300000 1`), i.e. upper bounds on Phi_{9,4}: a requirement above UPPER
is impossible, one below it is merely not ruled out.
"""

PROVED = [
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
UPPER = [
    0,
    20,
    34,
    47,
    56,
    68,
    76,
    84,
    88,
    99,
    106,
    113,
    116,
    123,
    126,
    129,
    128,
    139,
    146,
    153,
    156,
    163,
    166,
    169,
    168,
    179,
    186,
]


def shapes(left, cap, slots):
    if left == 0:
        yield []
    elif slots:
        for x in range(min(left, cap), 0, -1):
            if x * slots < left:
                break
            for t in shapes(left - x, x, slots - 1):
                yield [x] + t


def bound(shape, r, phi):
    f = [phi[x] if x <= 26 else 170 for x in shape]
    s = sum(f)
    return min(
        (
            max(
                s,
                6 * P - r + sum(max(0, a + x - P) for a, x in zip(f, shape)),
            ),
            P,
        )
        for P in range(shape[0], r + 1)
    )


def open_shapes(r, phi):
    return [
        (shape, *bound(shape, r, phi))
        for shape in shapes(r, r, 10)
        if bound(shape, r, phi)[0] < 298
    ]


if __name__ == "__main__":
    used = set()
    for r in (31, 32):
        for shape, b, P in open_shapes(r, PROVED):
            used |= {x for x in shape if x <= 26}
            print(
                f"r={r} shape={shape} bound={b} at P={P}; "
                f"with UPPER: {bound(shape, r, UPPER)[0]}"
            )
    print("volumes occurring:", sorted(used))
    # Smallest uniform gain d (capped at UPPER) on those volumes that closes both.
    for d in range(1, 30):
        phi = [min(UPPER[x], v + d) if x in used else v for x, v in enumerate(PROVED)]
        if not open_shapes(31, phi) and not open_shapes(32, phi):
            break
    print("uniform gain that closes 31 and 32:", d)
    # Then lower each volume back as far as the closure allows.
    for x in sorted(used, reverse=True):
        while phi[x] > PROVED[x]:
            phi[x] -= 1
            if open_shapes(31, phi) or open_shapes(32, phi):
                phi[x] += 1
                break
    print("one minimal requirement (volume: proved -> needed, upper):")
    for x in sorted(used):
        if phi[x] > PROVED[x]:
            print(f"  Phi94({x}): {PROVED[x]} -> {phi[x]}  (upper {UPPER[x]})")

    # Can ANY sharpening of Phi_{8,3} give the needed A(9,4) values by plain
    # recursion?  Feed it upper bounds (`hb_conjecture_check anneal 8 3 1 26`).
    up83 = [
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
        71,
        70,
        73,
        72,
        78,
        80,
        83,
        82,
        85,
        84,
        90,
        92,
    ]

    def plain94(R):
        best = 10**9
        for shape in shapes(R, R, 9):
            f = [up83[x] for x in shape]
            s = sum(f)
            for P in range(shape[0], R + 1):
                v = max(
                    s,
                    6 * P - R + sum(max(0, a + x - P) for a, x in zip(f, shape)),
                )
                best = min(best, v)
        return best

    for x in (24, 25, 26):
        print(f"plain Phi94({x}) from UPPER Phi83: {plain94(x)}  (needed {phi[x]})")

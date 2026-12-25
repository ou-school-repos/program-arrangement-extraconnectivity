#!/usr/bin/env python3
"""Rooted bound for partitions (a, 1^r) of R=26 at A(10,5).

|N| >= 6P - R + (|dQ| - x)
       + r*max(0, 20 - min(16, E) - x),  P = a + x,
E = max degree into Q over all attachment points (inside or outside Q).
|dQ| >= max(Phi_{9,4}(a), layered(a, E, inside)) if the maximum is inside Q,
and >= layered(a, E, outside) if outside (needs x >= 1).  Generalises the
hand proof of (21,1^5) in docs/rooted-profile-analysis.md.
Usage: singleton_star_bound.py [R=26] [target=298]
"""

import sys

from check_rooted_profile_bound import b_min, rooted_layered_lower
from slice_induction_bound import make_bounds


def main():
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 26
    target = int(sys.argv[2]) if len(sys.argv) > 2 else 298
    k, m = 4, 5
    depth = [b_min(k, m, d)[0] for d in range(k * m + 1)]
    L94 = make_bounds(5, 5, R)[4]
    for a in range(R, 11, -1):
        r = R - a
        worst = None
        for x in range(0, r + 1):
            P = a + x
            val = 10**9
            for E in range(0, 21):
                res = 10**9
                cands = []
                if E <= a - 1:
                    try:
                        g = rooted_layered_lower(k, m, depth, a, E, True)[0]
                        cands.append(max(L94[a], g))
                    except ValueError:
                        cands.append(L94[a])
                if x >= 1 and E <= a:
                    try:
                        cands.append(
                            max(
                                L94[a],
                                rooted_layered_lower(k, m, depth, a, E, False)[0],
                            )
                        )
                    except ValueError:
                        cands.append(L94[a])
                    # An outside projection containing the big slice's fixed
                    # symbol is not a vertex of A(9,4). Its degree into Q is
                    # at most 6 (10 symbols less the 3 others and that one), so
                    # use the unconditional recursive bound for Q and the E<=6
                    # singleton residual instead of the rooted layer estimate.
                    if E <= 6:
                        cands.append(L94[a])
                if not cands:
                    continue
                G = min(cands)
                # Each extra projection can absorb at most one boundary
                # point from the large slice and at most one from each
                # singleton slice. Account for both losses independently.
                singleton_residual = max(0, 20 - min(16, E) - x)
                res = 6 * P - R + max(0, G - x) + r * singleton_residual
                val = min(val, res)
            if worst is None or val < worst[0]:
                worst = (val, x)
        flag = "OK" if worst[0] >= target else "SHORT"
        print(f"({a},1^{r}) min over x,E = {worst[0]} at x={worst[1]}  {flag}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Two-vertex rooted bound for (a, 1^r) at A(10,5), R = a + r.

Refines singleton_star_bound.py with two facts verified in A(9,4):
  (1) at most 5 singletons share one word (symbols outside the word and s1);
      r1 singletons at a root of Q-degree E absorb at most
      r1*E - max(0, E - 4*(5-r1)) Q-points (the identity behind the exact
      (21,1^5) count |N| = 200 + |dQ| - 4d);
  (2) a second word has Q-degree E2 <= min(E, a - E + 4), since two words
      share at most 4 neighbours and a closed-neighbourhood clique of 6.
Each of the x extra projection words absorbs at most one point from each
singleton slice (+x per singleton).  Conservative where unsure.
Usage: singleton_star_v2.py [R=26] [target=298]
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
            val, argE = 10**9, None
            for E in range(0, 21):
                cands = []
                if E <= a - 1:
                    try:
                        g = rooted_layered_lower(k, m, depth, a, E, True)[0]
                        cands.append(max(L94[a], g))
                    except ValueError:
                        cands.append(L94[a])
                if x >= 1 and E <= a:
                    try:
                        g = rooted_layered_lower(k, m, depth, a, E, False)[0]
                        cands.append(max(L94[a], g))
                    except ValueError:
                        cands.append(L94[a])
                if not cands:
                    continue
                G = min(cands)
                r1 = min(5, r)
                top = r1 * (E + x) - max(0, E - 4 * (5 - r1))
                top = min(top, r1 * 20)
                E2 = min(E, max(0, a - E + 4))
                rest = (r - r1) * min(20, min(16, E2) + x)
                res = 6 * P - R + (G - x) + 20 * r - top - rest
                if res < val:
                    val, argE = res, E
            if worst is None or val < worst[0]:
                worst = (val, x, argE)
        flag = "OK" if worst[0] >= target else "SHORT"
        print(f"({a},1^{r}) min={worst[0]} at x={worst[1]} E={worst[2]}  {flag}")


if __name__ == "__main__":
    main()

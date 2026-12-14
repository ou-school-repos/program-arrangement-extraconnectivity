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
singleton slice (+x per singleton).  The bound maximises over the number c of
singleton slices sharing the maximum-degree root; it separately includes the
outside-root case whose projection contains the big slice's fixed symbol.
Usage: singleton_star_v2.py [R=26] [target=298]
"""

import sys

from a94_degree_augmented import lifted_profiles
from check_rooted_profile_bound import b_min, rooted_layered_lower
from slice_induction_bound import make_bounds


def main():
    args = [x for x in sys.argv[1:] if not x.startswith("--")]
    R = int(args[0]) if args else 26
    target = int(args[1]) if len(args) > 1 else 298
    k, m = 4, 5
    depth = [b_min(k, m, d)[0] for d in range(k * m + 1)]
    L94 = lifted_profiles(R)[2] if "--lift" in sys.argv else make_bounds(5, 5, R)[4]
    for a in range(R, 11, -1):
        r = R - a
        worst = None
        for x in range(0, r + 1):
            P = a + x
            if r == 0:
                value = 6 * P - R + max(0, L94[a] - x)
                worst = (value, x, None)
                continue
            val, argE = 10**9, None
            for E in range(0, 21):
                # Each candidate is (rooted lower bound for |dQ|,
                # max degree into Q at any other singleton projection,
                # whether the maximum root is in the valid A(9,4) host).
                cands = []
                if E <= a - 1:
                    try:
                        g = rooted_layered_lower(k, m, depth, a, E, True)[0]
                        cands.append((max(L94[a], g), min(E, max(6, a - E + 4)), True))
                    except ValueError:
                        cands.append((L94[a], min(E, max(6, a - E + 4)), True))
                if x >= 1 and E <= a:
                    try:
                        g = rooted_layered_lower(k, m, depth, a, E, False)[0]
                        cands.append((max(L94[a], g), min(E, max(6, a - E + 4)), True))
                    except ValueError:
                        cands.append((L94[a], min(E, max(6, a - E + 4)), True))
                # If an outside projection contains s1, it is not a vertex of
                # A(9,4), so only use the recursive boundary bound. Its degree
                # into Q is at most 6 as a projection, and this root type must
                # be considered separately from valid outside roots.
                if x >= 1 and E <= 6:
                    cands.append((L94[a], E, False))
                if not cands:
                    continue
                # Root location and attachment multiplicity are both
                # adversarial. For a valid host root, c<=5 because s1 and the
                # four symbols of the root are unavailable slice labels.
                for G, E2, valid_root in cands:
                    if not valid_root:
                        # Invalid outside roots have at most six host
                        # neighbours. Since the other roots may be valid and
                        # also have degree E, use the general E cap for every
                        # singleton rather than the valid-root codegree bound.
                        residual = r * max(0, 20 - min(16, E) - x)
                        res = 6 * P - R + max(0, G - x) + residual
                        if res < val:
                            val, argE = res, (E, None)
                        continue

                    # Maximise absorption over every possible size c of the
                    # shared maximum-degree root group. Fixing c=5 would miss
                    # the potentially worse case of distinct attachment roots.
                    for c in range(1, min(5, r) + 1):
                        shared_abs = c * E - max(0, E - 4 * (5 - c))
                        shared_abs += c * x
                        other_abs = (r - c) * (min(16, E2) + x)
                        absorbed = min(20 * r, shared_abs + other_abs)
                        residual = max(0, 20 * r - absorbed)

                        res = 6 * P - R + max(0, G - x) + residual
                        if res < val:
                            val, argE = res, (E, c)
            if worst is None or val < worst[0]:
                worst = (val, x, argE)
        flag = "OK" if worst[0] >= target else "SHORT"
        print(f"({a},1^{r}) min={worst[0]} at x={worst[1]} (E,c)={worst[2]}  {flag}")


if __name__ == "__main__":
    main()

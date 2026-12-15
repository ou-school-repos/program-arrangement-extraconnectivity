#!/usr/bin/env python3
"""Independent reimplementation of the combined slice lower bound at A(10,5), R=26.

Derived from:
  docs/combined-slice-residue.md
  docs/slice-induction-analysis.md
  docs/rooted-profile-analysis.md
  docs/two-slice-relative-boundary.md
and the advertised constants of the certificate scripts
  scripts/check_layer_constants.py
  scripts/check_o3_degree_codegree_lp.py
  scripts/check_rooted_profile_bound.py

No original combined/lift script was read in preparing this implementation.
"""

from __future__ import annotations

import json
import sys
from functools import lru_cache
from itertools import combinations
from math import comb

# ---------------------------------------------------------------------------
# Partitions and exact slice formula
# ---------------------------------------------------------------------------


def partitions(n: int, max_part: int | None = None, max_len: int = 99):
    """Exact integer partitions of n, nonincreasing, with length <= max_len."""
    if max_part is None or max_part > n:
        max_part = n
    if n == 0:
        yield ()
        return
    if max_len <= 0:
        return
    for x in range(min(max_part, n), 0, -1):
        for rest in partitions(n - x, x, max_len - 1):
            yield (x,) + rest


def incidence_min(
    n: int,
    k: int,
    a_tuple: tuple[int, ...],
    P: int,
    profile: list[int],
    widths: list[int] | None = None,
    a1_value: int | None = None,
) -> int:
    """Minimise the incidence-allocation residual over f_i.

    Exact slice formula:
        |N(S)| = (m+1) P - R + sum_i |dQ_i \\ P|,
    and |dQ_i \\ P| >= max(0, phi(a_i) - min(P - f_i - a_i, U_i)),
    where U_i is an optional absorption cap (infinity if widths is None).
    The incidence constraints are
        sum_i f_i = (k-1) P,
        0 <= f_i <= P - a_i (active i),
        0 <= f_i <= P (inactive i).

    Each active term equals max(B_i, d_i + f_i) with
        B_i = max(0, phi_i - U_i), d_i = phi_i + a_i - P.
    Writing T_i = B_i - d_i, the value is B_i + max(0, f_i - T_i).
    Filling all zero-marginal-cost capacity and then paying unit cost for the
    remaining quota is exact.  This handles the clamp in U_i automatically.
    """
    s = len(a_tuple)
    quota = (k - 1) * P
    base = 0
    free_capacity = (n - s) * P  # inactive symbols have zero cost and cap P
    for idx, a in enumerate(a_tuple):
        phi = a1_value if (idx == 0 and a1_value is not None) else profile[a]
        cap = P - a
        if cap < 0:
            raise ValueError("P smaller than a slice size")
        if widths is None:
            U = 10**9
        else:
            U = widths[idx]
        B = max(0, phi - U)
        d = phi + a - P
        base += max(B, d)
        T = B - d
        if T > 0:
            free_capacity += min(cap, T)
    return base + max(0, quota - free_capacity)


def state_feasible(n: int, k: int, R: int, lam: tuple[int, ...], P: int) -> bool:
    """Slice-positivity feasibility used by the canonical bounds.

    A projection word can occur in at most m+1 = n-k+1 slices, so R <= (m+1)P;
    equivalently (k-1)P <= nP-R.  Canonical functions return None otherwise.
    """
    m = n - k
    if P < lam[0]:
        return False
    if R > (m + 1) * P:
        return False
    if (k - 1) * P > n * P - R:
        return False
    return True


def plain_state_bound(
    n: int, k: int, R: int, lam: tuple[int, ...], P: int, profile: list[int]
) -> int | None:
    if not state_feasible(n, k, R, lam, P):
        return None
    m = n - k
    res = incidence_min(n, k, lam, P, profile, widths=None)
    return (m + 1) * P - R + res


def plain_profile(n: int, k: int, slice_profile: list[int], max_R: int) -> list[int]:
    """Recursive slice lower-bound profile for A(n,k), R=0..max_R."""
    out = [0]
    for R in range(1, max_R + 1):
        best = 10**9
        for lam in partitions(R, max_len=n):
            if any(a >= len(slice_profile) for a in lam):
                continue
            for P in range(lam[0], R + 1):
                v = plain_state_bound(n, k, R, lam, P, slice_profile)
                if v is not None and v < best:
                    best = v
        out.append(best)
    return out


# ---------------------------------------------------------------------------
# Rooted-layer constants and functions
# ---------------------------------------------------------------------------


@lru_cache(maxsize=None)
def b_min(k: int, m: int, d: int) -> int:
    """Minimum of |W(A)| over 0-1 k x m patterns with d ones.

    |W(A)| = d (k-1) m - C(d,2) + sum_p C(d_p,2) + sum_alpha C(d^alpha,2).
    """
    cells = [(p, a) for p in range(k) for a in range(m)]
    best = 10**9
    choose = (
        combinations(cells, d) if d <= k * m // 2 else combinations(cells, k * m - d)
    )
    for chosen in choose:
        if d <= k * m // 2:
            rows = [0] * k
            cols = [0] * m
            for p, a in chosen:
                rows[p] += 1
                cols[a] += 1
        else:
            rows = [m] * k
            cols = [k] * m
            for p, a in chosen:
                rows[p] -= 1
                cols[a] -= 1
        val = (
            d * (k - 1) * m
            - comb(d, 2)
            + sum(comb(r, 2) for r in rows)
            + sum(comb(c, 2) for c in cols)
        )
        if val < best:
            best = val
    return best


# O3 outward-H-boundary LP tables (dual, rounded up) from the certificates.
O3_H_BOUND_94 = (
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
O3_H_BOUND_83 = (
    0,
    5,
    10,
    12,
    13,
    14,
    13,
    14,
    14,
    14,
    14,
    14,
    13,
    13,
    12,
    12,
    11,
    11,
    10,
    10,
    9,
    8,
    8,
    7,
    6,
    6,
    5,
)


def rooted_layered_in(
    a: int,
    d: int,
    degree: int,
    b_table: tuple[int, ...],
    shadow_degree: int,
    h_table: tuple[int, ...],
) -> int | None:
    """Root lies in Q, with deg_Q(root) = d.  Returns min over t2+t3 = a-1-d."""
    if d < 0 or d > min(degree, a - 1):
        return None
    t = a - 1 - d
    if t < 0 or t >= len(h_table):
        return None
    best = 10**9
    for t2 in range(t + 1):
        t3 = t - t2
        l1 = degree - d
        l2 = max(0, b_table[d] - t2)
        shadow = max(0, shadow_degree * t2 - comb(t2, 2) - t3)
        e3 = max(shadow, h_table[t3])
        val = l1 + l2 + e3
        if val < best:
            best = val
    return best


def rooted_layered_out(
    a: int,
    d: int,
    degree: int,
    b_table: tuple[int, ...],
    shadow_degree: int,
    h_table: tuple[int, ...],
) -> int | None:
    """Root lies outside Q, with |N(root) cap Q| = d."""
    if d < 0 or d > min(degree, a):
        return None
    t = a - d
    if t < 0 or t >= len(h_table):
        return None
    best = 10**9
    l1 = 1 if d > 0 else 0
    for t2 in range(t + 1):
        t3 = t - t2
        l2 = max(0, b_table[d] - t2)
        shadow = max(0, shadow_degree * t2 - comb(t2, 2) - t3)
        e3 = max(shadow, h_table[t3])
        val = l1 + l2 + e3
        if val < best:
            best = val
    return best


# A(7,2) rooted bound: layers 1,10,30,1; L2->L3 minimum degree is 0, so the
# shadow term is dropped, and H is a single isolated swap with h=0.
B_TABLE_72 = tuple(b_min(2, 5, d) for d in range(11))
H_TABLE_72 = tuple([0] * 27)


def g72(a: int, d: int) -> int | None:
    return rooted_layered_in(a, d, 10, B_TABLE_72, 0, H_TABLE_72)


def g83_in(a: int, d: int) -> int | None:
    return rooted_layered_in(a, d, 15, B_TABLE_83, 5, O3_H_BOUND_83)


def g83_out(a: int, d: int) -> int | None:
    return rooted_layered_out(a, d, 15, B_TABLE_83, 5, O3_H_BOUND_83)


def g94_in(a: int, d: int) -> int | None:
    return rooted_layered_in(a, d, 20, B_TABLE_94, 10, O3_H_BOUND_94)


def g94_out(a: int, d: int) -> int | None:
    return rooted_layered_out(a, d, 20, B_TABLE_94, 10, O3_H_BOUND_94)


B_TABLE_83 = tuple(b_min(3, 5, d) for d in range(16))
B_TABLE_94 = tuple(b_min(4, 5, d) for d in range(21))


# ---------------------------------------------------------------------------
# Degree-augmented lift and global-max-e bound
# ---------------------------------------------------------------------------


def degree_augmented_state_bound(
    n: int,
    k: int,
    R: int,
    lam: tuple[int, ...],
    P: int,
    profile: list[int],
    g_in,
    slice_degree: int,
) -> int:
    """Rooted degree-augmented bound minimised over largest-slice max degree."""
    if not state_feasible(n, k, R, lam, P):
        return None
    m = n - k
    a1 = lam[0]
    x = P - a1
    pvc_factor = k - 1  # top projection has k-1 coordinates
    best = 10**9
    for Delta in range(min(slice_degree, a1 - 1) + 1):
        gv = g_in(a1, Delta)
        if gv is None:
            continue
        pvc = pvc_factor * min(m - 1, Delta + 1)
        widths = [x]
        for a in lam[1:]:
            U = a * Delta + min(a, x) * max(0, pvc - Delta) + x
            widths.append(U)
        res = incidence_min(
            n,
            k,
            lam,
            P,
            profile,
            widths=widths,
            a1_value=max(profile[a1], gv),
        )
        val = (m + 1) * P - R + res
        if val < best:
            best = val
    return None if best == 10**9 else best


def make_global_e_G(profile: list[int], g_in, g_out, exceptional_e: int = 6):
    """G(e) with the conservative exceptional-root base fallback for e<=6.

    An outside tuple containing the big slice's fixed label can have degree at
    most M+1=6 into the big slice, so for e<=M+1 the unconditional base
    profile is an admissible exceptional case even if neither rooted case
    alone gives the minimum.
    """
    cache: dict[tuple[int, int], int | None] = {}

    def G(a: int, e: int) -> int | None:
        key = (a, e)
        if key in cache:
            return cache[key]
        if e <= exceptional_e:
            val = profile[a]
            cache[key] = val
            return val
        vals = []
        x = g_in(a, e)
        if x is not None:
            vals.append(x)
        y = g_out(a, e)
        if y is not None:
            vals.append(y)
        if not vals:
            cache[key] = None
            return None
        val = max(profile[a], min(vals))
        cache[key] = val
        return val

    return G


def global_e_ordinary_state_bound(
    n: int,
    k: int,
    R: int,
    lam: tuple[int, ...],
    P: int,
    profile: list[int],
    G,
    e_max: int | None = None,
) -> int:
    """Global-maximum-degree slice bound without the extra-word symbol budget."""
    if not state_feasible(n, k, R, lam, P):
        return None
    m = n - k
    a1 = lam[0]
    x = P - a1
    c = max((k - 1) * (m - 1), m)
    if e_max is None:
        e_max = min(k * m, a1)
    best = 10**9
    for e in range(e_max + 1):
        Gv = G(a1, e)
        if Gv is None:
            continue
        ubase = min(c, e)
        widths = [x] + [a * ubase + x for a in lam[1:]]
        res = incidence_min(n, k, lam, P, profile, widths=widths, a1_value=Gv)
        val = (m + 1) * P - R + res
        if val < best:
            best = val
    return None if best == 10**9 else best


def global_e_symbol_budget_state_bound(
    n: int,
    k: int,
    R: int,
    lam: tuple[int, ...],
    P: int,
    profile: list[int],
    G,
    source_correction: bool = True,
    e_max: int | None = None,
) -> int:
    """Global-max-e bound with exact aggregate extra-word symbol budget.

    For a fixed e, the largest slice has boundary at least G(a1,e); its P-pool
    absorption is at most P - f_1 - a1 = x - f_1.  A smaller slice i absorbs at
    most D_i = a_i min(c,e) points in Q_1 plus y_i points from the x extra
    words, with sum_i y_i <= B(f_1), where

        B(f_1) = K0 (x - f_1) + K1 f_1.

    Without source correction K0=min(r,5), K1=min(r,6); with it both caps are
    reduced by one (clamped at zero).  For fixed f-vector the residual of slice
    i is max(0, phi_i - min(P-f_i-a_i, D_i+y_i)).  Optimising y_i gives

        sum_i rmin_i + max(0, sum_i (r0_i - rmin_i) - B(f_1)),

    where r0_i/rmin_i use caps D_i and D_i+x.  The remaining optimisation over
    f_i is a small resource allocation; its marginal cost is 0 then 1, so the
    exact residual is obtained by filling free capacities and then paying one
    per remaining required active incidence.  We minimise over f_1.
    """
    if not state_feasible(n, k, R, lam, P):
        return None
    m = n - k
    a1 = lam[0]
    x = P - a1
    c = max((k - 1) * (m - 1), m)
    r = len(lam) - 1
    if source_correction:
        K0 = max(0, min(r, 5) - 1)
        K1 = max(0, min(r, 6) - 1)
    else:
        K0 = min(r, 5)
        K1 = min(r, 6)

    small = lam[1:]
    caps = [P - a for a in small]
    sumcap = sum(caps)
    s = len(lam)
    Q = (k - 1) * P
    inactive_capacity = (n - s) * P
    L = max(0, Q - inactive_capacity)
    cap1 = P - a1  # = x

    if e_max is None:
        e_max = min(k * m, a1)  # degree of the slice graph A(n-1,k-1)
    best = 10**9
    for e in range(e_max + 1):
        Gv = G(a1, e)
        if Gv is None:
            continue
        Dbase = min(c, e)
        base_data = []
        for a, cap in zip(small, caps):
            phi = profile[a]
            D = a * Dbase
            B0 = max(0, phi - D)
            Bx = max(0, phi - D - x)
            d = phi - cap  # phi + a - P
            rmin0 = max(Bx, d)
            r0_0 = max(B0, d)
            red0 = r0_0 - rmin0
            T0 = B0 - d
            Tx = Bx - d
            end = max(0, min(cap, T0))
            free = max(0, min(cap, Tx))
            mid = max(0, end - free)
            base_data.append((rmin0, red0, free, mid))
        rmin_sum = sum(t[0] for t in base_data)
        red_sum = sum(t[1] for t in base_data)
        free_sum = sum(t[2] for t in base_data)
        mid_sum = sum(t[3] for t in base_data)

        for f1 in range(cap1 + 1):
            S = max(0, L - f1)
            if S > sumcap:
                continue
            if max(f1, L) > Q:
                continue
            B = K0 * (x - f1) + K1 * f1
            base = rmin_sum + max(0, red_sum - B)
            zero_cost = free_sum + min(mid_sum, max(0, red_sum - B))
            small_cost = base + max(0, S - zero_cost)
            large_cost = max(0, Gv - (x - f1))
            residual = large_cost + small_cost
            val = (m + 1) * P - R + residual
            if val < best:
                best = val
    return None if best == 10**9 else best


# ---------------------------------------------------------------------------
# Full independent computation
# ---------------------------------------------------------------------------


def compute_profiles():
    # Base A(6,1): K_6, Phi(R)=6-R.
    base61 = [0] + [6 - a for a in range(1, 6)]

    # Plain recursion A(7,2), then A(8,3), then A(9,4).
    plain72 = plain_profile(7, 2, base61, 42)
    plain83 = plain_profile(8, 3, plain72, 26)
    plain94 = plain_profile(9, 4, plain83, 26)

    # Degree-augmented lift A(8,3), then A(9,4).
    lifted83 = [0]
    for R in range(1, 27):
        best = 10**9
        for lam in partitions(R, max_len=8):
            for P in range(lam[0], R + 1):
                v = degree_augmented_state_bound(8, 3, R, lam, P, plain72, g72, 10)
                if v is not None and v < best:
                    best = v
        lifted83.append(best)

    lifted94 = [0]
    for R in range(1, 27):
        best = 10**9
        for lam in partitions(R, max_len=9):
            for P in range(lam[0], R + 1):
                v = degree_augmented_state_bound(9, 4, R, lam, P, lifted83, g83_in, 15)
                if v is not None and v < best:
                    best = v
        lifted94.append(best)

    # Combined A(9,4): max of previous degree-augmented and global-e bound.
    G83 = make_global_e_G(lifted83, g83_in, g83_out)
    final94 = [0]
    for R in range(1, 27):
        best = 10**9
        for lam in partitions(R, max_len=9):
            for P in range(lam[0], R + 1):
                old = degree_augmented_state_bound(
                    9, 4, R, lam, P, lifted83, g83_in, 15
                )
                new = global_e_ordinary_state_bound(
                    9, 4, R, lam, P, lifted83, G83, e_max=min(12, lam[0])
                )
                vals = [z for z in (old, new) if z is not None]
                if not vals:
                    continue
                v = max(vals)
                if v < best:
                    best = v
        final94.append(best)

    return {
        "plain72": plain72,
        "plain83": plain83,
        "plain94": plain94,
        "lifted83": lifted83,
        "lifted94": lifted94,
        "final94": final94,
    }


def main():
    profiles = compute_profiles()
    plain94_old = profiles["plain94"]
    lifted83 = profiles["lifted83"]
    final94 = profiles["final94"]

    print("A(8,3) plain recursion R=1..26:")
    print(profiles["plain83"][1:])
    print("A(8,3) lifted R=1..26:")
    print(lifted83[1:])
    print("A(9,4) plain recursion (old) R=1..26:")
    print(plain94_old[1:])
    print("A(9,4) lifted R=1..26:")
    print(profiles["lifted94"][1:])
    print("A(9,4) combined final R=1..26:")
    print(final94[1:])

    # Top-level A(10,5), R=26.
    G94 = make_global_e_G(final94, g94_in, g94_out)
    plain_survivors = []
    ordinary_survivors = []
    budget_no_source_survivors = []
    budget_source_survivors = []
    state_values = {}

    for lam in partitions(26, max_len=10):
        for P in range(lam[0], 27):
            key = ",".join(map(str, lam)) + f"|{P}"
            if not state_feasible(10, 5, 26, lam, P):
                # Canonical bound functions return None on infeasible P<5.
                state_values[key] = {
                    "partition": list(lam),
                    "P": P,
                    "plain_old": None,
                    "plain_final": None,
                    "degree_augmented": None,
                    "global_e": None,
                    "symbol_budget_no_source": None,
                    "symbol_budget_source": None,
                    "ordinary": None,
                    "final": None,
                    "final_with_budget_all": None,
                }
                continue
            plain_old = plain_state_bound(10, 5, 26, lam, P, plain94_old)
            plain_final = plain_state_bound(10, 5, 26, lam, P, final94)
            if plain_old < 298:
                plain_survivors.append((plain_old, lam, P))
            olddeg = degree_augmented_state_bound(
                10, 5, 26, lam, P, final94, g94_in, 20
            )
            glob = global_e_ordinary_state_bound(
                10, 5, 26, lam, P, final94, G94, e_max=min(20, lam[0])
            )
            ordinary = max(plain_final, olddeg, glob)
            if ordinary < 298:
                ordinary_survivors.append((ordinary, lam, P))

            bud_unc = global_e_symbol_budget_state_bound(
                10,
                5,
                26,
                lam,
                P,
                final94,
                G94,
                source_correction=False,
                e_max=min(20, lam[0]),
            )
            bud_src = global_e_symbol_budget_state_bound(
                10,
                5,
                26,
                lam,
                P,
                final94,
                G94,
                source_correction=True,
                e_max=min(20, lam[0]),
            )
            # Canonical definition: budget is only applied on ordinary survivors.
            if ordinary < 298 and bud_src is not None:
                final_v = max(ordinary, bud_src)
            else:
                final_v = ordinary
            final_all = max(ordinary, bud_src if bud_src is not None else -1)
            if bud_unc is not None and max(ordinary, bud_unc) < 298:
                budget_no_source_survivors.append((max(ordinary, bud_unc), lam, P))
            if final_v < 298:
                budget_source_survivors.append((final_v, lam, P))
            state_values[key] = {
                "partition": list(lam),
                "P": P,
                "plain_old": plain_old,
                "plain_final": plain_final,
                "degree_augmented": olddeg,
                "global_e": glob,
                "symbol_budget_no_source": bud_unc,
                "symbol_budget_source": bud_src,
                "ordinary": ordinary,
                "final": final_v,
                "final_with_budget_all": final_all,
            }

    ordinary_survivors.sort()
    budget_no_source_survivors.sort()
    budget_source_survivors.sort()

    print()
    print(
        f"Plain recursion survivors: {len(plain_survivors)} of {len(state_values)} "
        f"(partition,P) pairs, {len(set(x[1] for x in plain_survivors))} partitions"
    )
    print(
        f"Ordinary combined survivors: {len(ordinary_survivors)} pairs across "
        f"{len(set(x[1] for x in ordinary_survivors))} partitions"
    )
    for x in ordinary_survivors:
        print("  ", x)
    print(
        f"After extra-word symbol budget (no source correction): "
        f"{len(budget_no_source_survivors)} pairs across "
        f"{len(set(x[1] for x in budget_no_source_survivors))} partitions"
    )
    for x in budget_no_source_survivors:
        print("  ", x)
    print(
        f"After extra-word symbol budget (source-slice correction): "
        f"{len(budget_source_survivors)} pairs across "
        f"{len(set(x[1] for x in budget_source_survivors))} partitions"
    )
    for x in budget_source_survivors:
        print("  ", x)

    if len(sys.argv) > 1:
        out_path = sys.argv[1]
        with open(out_path, "w") as fh:
            json.dump(state_values, fh, indent=1, sort_keys=True)
        print(f"\nWrote {len(state_values)} per-state values to {out_path}")


if __name__ == "__main__":
    main()

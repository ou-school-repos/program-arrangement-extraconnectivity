#!/usr/bin/env python3
"""Checks of three pasted claims.  Usage: verify_pasted_claims.py {kappa|lw|conn}

kappa: exact g-extra connectivity of A(n,2) (n=4,5) vs the pasted closed form.
lw:    k=3 set Q1 x S_diag(t): projection sizes and X+R vs Loomis-Whitney.
conn:  k=3, R<=3 on alphabet 3R: is max collisions at each defect attained by
       a symbol-connected set (full == conn)?
"""

import itertools
import sys


def G(t):
    return t * t // 4


def sstar(r):
    return next(t for t in range(4 * r + 2) if 4 * r <= t * t)


def kappa_formula(n, g):
    if g >= G(n):
        return None
    s = sstar(g + 1)
    return min((n - 1) * s - 2 * G(s), n * (n - 1) - 2 * G(n))


def components(verts_alive, nb):
    seen, comps = set(), []
    for v in verts_alive:
        if v in seen:
            continue
        st, c = [v], 0
        seen.add(v)
        while st:
            u = st.pop()
            c += 1
            for w in nb[u]:
                if w in verts_alive and w not in seen:
                    seen.add(w)
                    st.append(w)
        comps.append(c)
    return comps


def kappa_exact(n, g):
    verts = [(x, y) for x in range(n) for y in range(n) if x != y]
    nb = {
        v: [w for w in verts if w != v and (w[0] == v[0]) != (w[1] == v[1])]
        for v in verts
    }
    for size in range(0, len(verts)):
        for F in itertools.combinations(verts, size):
            alive = set(verts) - set(F)
            cs = components(alive, nb)
            if len(cs) >= 2 and min(cs) >= g + 1:
                return size
    return None


def kappa():
    bad = 0
    for n in (4, 5):
        for g in range(0, G(n) + 1):
            f = kappa_formula(n, g)
            e = kappa_exact(n, g) if f is not None else None
            if f is None:
                # formula says no cut exists
                e = kappa_exact(n, g) if n == 4 else "skip"
            ok = (e == f) or e == "skip"
            bad += not ok
            print(f"n={n} g={g} exact={e} formula={f}{'' if ok else '  MISMATCH'}")
    print("mismatches:", bad)


def lw():
    k = 3
    for t in (2, 3, 4, 5):
        V = [(b, 2 + i, 2 + t + i) for i in range(t) for b in (0, 1)]
        R = len(V)
        n = k * R
        m = n - k
        Vs = set(V)
        U = [len({v[:p] + v[p + 1 :] for v in V}) for p in range(k)]
        bd = set()
        for v in V:
            for p in range(k):
                for x in range(n):
                    w = v[:p] + (x,) + v[p + 1 :]
                    if w not in Vs and len(set(w)) == k:
                        bd.add(w)
        D = R * k - sum(U)
        X = R * k * m - len(bd) - (m + 1) * D
        lw_bound = (U[0] * U[1] * U[2]) ** 0.5
        print(
            f"t={t} R={R} drop-proj={U} D={D} X={X} (2t(t-1)={2 * t * (t - 1)})"
            f" X+R={X + R} 2t^2={2 * t * t} LW sqrt(prod)={lw_bound:.2f}"
            f" violated={X + R > lw_bound}"
        )


def conn():
    k = 3
    for R in (2, 3):
        n = k * R
        verts = list(itertools.permutations(range(n), k))
        nbs = {}
        for v in verts:
            s = set()
            for p in range(k):
                for x in range(n):
                    w = v[:p] + (x,) + v[p + 1 :]
                    if w != v and len(set(w)) == k:
                        s.add(w)
            nbs[v] = s
        first = (0, 1, 2)
        rest = [v for v in verts if v != first]
        best_all, best_conn = {}, {}
        for sub in itertools.combinations(rest, R - 1):
            V = (first,) + sub
            Vs = set(V)
            ext = set()
            tot = 0
            for v in V:
                nbv = nbs[v] - Vs
                tot += len(nbv)
                ext |= nbv
            X = (sum(len(nbs[v]) for v in V) - sum(len(nbs[v] & Vs) for v in V)) - len(
                ext
            )
            U = sum(len({v[:p] + v[p + 1 :] for v in V}) for p in range(k))
            d = R * k - U
            # symbol-connected?
            par = {}

            def f(a):
                while par.setdefault(a, a) != a:
                    par[a] = par[par[a]]
                    a = par[a]
                return a

            for v in V:
                for s in v[1:]:
                    par[f(s)] = f(v[0])
            conn_ok = len({f(v[0]) for v in V}) == 1
            best_all[d] = max(best_all.get(d, -1), X)
            if conn_ok:
                best_conn[d] = max(best_conn.get(d, -1), X)
        print(
            f"k=3 R={R} full={dict(sorted(best_all.items()))}"
            f" conn={dict(sorted(best_conn.items()))}"
            f" equal={best_all == best_conn}"
        )


if __name__ == "__main__" and sys.argv[1] != "rect":
    {"kappa": kappa, "lw": lw, "conn": conn}[sys.argv[1]]()


def rect_cut_check(nmax=14):
    """Is the boundary of the balanced s*(g+1)-rectangle a valid g-extra cut
    of A(n,2) (both sides' components all >= g+1), and does |F| = h_n(s*)?"""
    bad = 0
    for n in range(4, nmax + 1):
        verts = [(x, y) for x in range(n) for y in range(n) if x != y]
        nb = {
            v: [w for w in verts if w != v and (w[0] == v[0]) != (w[1] == v[1])]
            for v in verts
        }
        for g in range(0, G(n)):
            s = sstar(g + 1)
            if s > n:
                continue
            a = s // 2
            A, B = set(range(a)), set(range(a, s))
            S = {(x, y) for x in A for y in B}
            bd = {w for v in S for w in nb[v]} - S
            alive = set(verts) - bd
            cs = components(alive, nb)
            size_ok = len(bd) == (n - 1) * s - 2 * G(s)
            ok = len(cs) >= 2 and min(cs) >= g + 1 and size_ok
            if not ok:
                bad += 1
                print(
                    f"n={n} g={g} s={s} comps={sorted(cs)} |F|={len(bd)}"
                    f" h={(n - 1) * s - 2 * G(s)}"
                )
    print("invalid rectangle cuts:", bad)


if __name__ == "__main__" and sys.argv[1] == "rect":
    rect_cut_check()

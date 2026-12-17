"""Enumerate maximum-defect sets by growth through max-defect prefixes.

This reaches all maximum-defect sets only if shellability holds. It reports the
collision maximum and checks the one-step collision bound along every generated
prefix extension; those increment checks inherit the same reachability limit.
Pass ``--check-dx`` to enable the increment checks.
"""

import itertools
import sys
import time

# pylint: disable=redefined-outer-name


def E(r):
    """Binary digit sum (popcount sum) for R."""
    return sum(bin(i).count("1") for i in range(r))


def C(r):
    """Hamming capacity for R."""
    return (r - 1) + sum(i.bit_length() for i in range(r)) - E(r)


ARGS = [arg for arg in sys.argv[1:] if arg != "--check-dx"]
RMAX = int(ARGS[0])
K = int(ARGS[1])
CHECK_DX = "--check-dx" in sys.argv


def D(s):
    """Defect of a set of K-tuples."""
    return len(s) * K - sum(len({w[:q] + w[q + 1 :] for w in s}) for q in range(K))


def X(s, alphabet_size=None):
    """Collision count for a set of K-tuples."""
    syms = set(x for w in s for x in w)
    N = max(syms) + 2 if alphabet_size is None else alphabet_size
    m = N - K
    ext = set()
    for u in s:
        for i in range(K):
            for y in range(N):
                if y not in u:
                    w = u[:i] + (y,) + u[i + 1 :]
                    if w not in s:
                        ext.add(w)
    U = sum(len({w[:q] + w[q + 1 :] for w in s}) for q in range(K))
    return U * (m + 1) - len(s) * K - len(ext)


def canon(s):
    """Canonical representative under coordinate permutation
    and symbol relabelling."""
    best = None
    for perm in itertools.permutations(range(K)):
        t = [tuple(w[p] for p in perm) for w in s]
        t.sort()
        mp = {}
        for w in t:
            for x in w:
                if x not in mp:
                    mp[x] = len(mp)
        t = tuple(sorted(tuple(mp[x] for x in w) for w in t))
        if best is None or t < best:
            best = t
    return best


start = (tuple(range(K)),)
level = {canon(start)}
dx_transitions = 0
dx_violations = 0
incomplete = False
for t in range(1, RMAX):
    t0 = time.time()
    nxt = set()
    target = E(t + 1)
    for s in level:
        sset = set(s)
        syms = sorted(set(x for w in s for x in w))
        fresh = max(syms) + 1
        for u in s:
            for i in range(K):
                for x in syms + [fresh]:
                    if x in u:
                        continue
                    v = u[:i] + (x,) + u[i + 1 :]
                    if v in sset:
                        continue
                    t_val = s + (v,)
                    if D(t_val) == target:
                        if CHECK_DX:
                            host_n = max(x for w in t_val for x in w) + 2
                            child_x = X(t_val, host_n)
                            same_host_parent_x = X(s, host_n)
                            slack = (
                                same_host_parent_x
                                + 1
                                + t.bit_length()
                                - child_x
                                - 2 * t.bit_count()
                            )
                            dx_transitions += 1
                            if slack < 0:
                                dx_violations += 1
                                print(
                                    f"DX_FAIL t={t} slack={slack} parent={s} added={v}",
                                    flush=True,
                                )
                        nxt.add(canon(t_val))
    level = nxt
    r = t + 1
    if not level:
        print(
            f"R={r}: no maximum-defect prefixes found; audit incomplete",
            flush=True,
        )
        incomplete = True
        break
    xs = [X(s) for s in level]
    print(
        f"R={r}: {len(level)} max-defect classes, "
        f"max X={max(xs)}, "
        f"Hamming X=C-E={C(r) - E(r)}, "
        f"time {time.time() - t0:.1f}s",
        flush=True,
    )
    if CHECK_DX:
        print(
            f"  prefix collision steps={dx_transitions}, violations={dx_violations}",
            flush=True,
        )

if incomplete or dx_violations:
    sys.exit(1)

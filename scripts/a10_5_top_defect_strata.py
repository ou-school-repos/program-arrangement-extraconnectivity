"""A(10,5), R=26: top defect strata D=57,56,55 (region 1) and slice arithmetic.

(1) Slice arithmetic: for a coordinate split into >=3 nonempty slices of sizes
    a_i, D(S) <= sum E(a_i) + R - max a_i  (slice identity + |proj| >= max a).
    Maximise over partitions of R into >=3 parts; list the extremal ones.
    If the max is Dm, every set with D > Dm has <=2 symbols per coordinate.
(2) Binary-slice stratum: when every coordinate has <=2 symbols and R=26, the
    set lies in a disjoint-pair Q_5 slice (two shared symbols would leave <=24
    injective words), S = Q_5 minus T, |T|=6, D(S)=57-(7-e(T)).
    Enumerate T by edge count e(T) and report boundary distribution.
Does NOT assume shellability or the classification.
"""

import itertools
from collections import Counter

N, K, R = 10, 5, 26


def E(r):
    """Maximum defect E(r) = sum of popcounts below r."""
    return sum(bin(i).count("1") for i in range(r))


def partitions(total, parts_min, maxpart=None):
    """Partitions of total into >= parts_min parts, nonincreasing."""
    maxpart = maxpart or total

    def rec(rem, mx, cur):
        if rem == 0:
            if len(cur) >= parts_min:
                yield tuple(cur)
            return
        for a in range(min(rem, mx), 0, -1):
            yield from rec(rem - a, a, cur + [a])

    yield from rec(total, maxpart, [])


def slice_arithmetic():
    best, arg = -1, []
    for p in partitions(R, 3):
        v = sum(E(a) for a in p) + R - max(p)
        if v > best:
            best, arg = v, [p]
        elif v == best:
            arg.append(p)
    return best, arg


def edges(T):
    s = set(T)
    return sum(1 for x in T for b in range(K) if x < x ^ (1 << b) and x ^ (1 << b) in s)


def embed(x):
    return tuple(2 * q + ((x >> q) & 1) for q in range(K))


def boundary(S):
    Ss = set(S)
    nb = set()
    for v in S:
        used = set(v)
        for i in range(K):
            for y in range(N):
                if y not in used:
                    w = v[:i] + (y,) + v[i + 1 :]
                    if w not in Ss:
                        nb.add(w)
    return len(nb)


def main():
    best, arg = slice_arithmetic()
    print(f"max D over >=3-slice partitions of {R}: {best}; extremal: {arg}")
    cube = range(1 << K)
    by_e = {}
    for T in itertools.combinations(cube, 6):
        by_e.setdefault(edges(T), []).append(T)
    for e in sorted(by_e, reverse=True)[:4]:
        D = E(R) - (7 - e)  # D(S) = E(26) - (E(6) - e(T)), E(6)=7
        dist = Counter()
        for T in by_e[e]:
            Ts = set(T)
            dist[boundary([embed(x) for x in cube if x not in Ts])] += 1
        print(
            f"e(T)={e} -> D={D}: {len(by_e[e])} sets, "
            f"boundary distribution {dict(sorted(dist.items()))}"
        )


if __name__ == "__main__":
    main()

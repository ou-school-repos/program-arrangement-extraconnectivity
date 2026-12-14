"""Check |N_A(S)| = |N_K(T)| + Lambda(S) for narrow sets S in A(n,k).

S is narrow if every coordinate uses at most m+1 symbols (m=n-k).  T is S with
each coordinate's symbols relabelled injectively into [m+1], a set in the
Hamming graph K_{m+1}^k.  Lambda(S) = sum (mu(w)-1) over words w of the
relabelled alphabet product that are (a) outside T, (b) adjacent to >= 2
words of T (mu >= 2, mu = number of lines through w that meet T), and
(c) NON-injective as words over the ORIGINAL symbols of S (i.e. repeat a
symbol).  Random narrow sets over many (n,k,R).
"""

import random
import sys
from itertools import product


def nbr_count_K(T, q, k):
    """Return (|N_K(T)|, dict word->mu) in K_q^k."""
    lines = set()  # (direction, root): lines that meet T
    for x in T:
        for p in range(k):
            lines.add((p, x[:p] + x[p + 1 :]))
    Ts = set(T)
    mu = {}
    for p, root in lines:
        for a in range(q):
            w = root[:p] + (a,) + root[p:]
            if w not in Ts:
                mu[w] = mu.get(w, 0) + 1  # mu = number of lines through w meeting T
    return len(mu), mu


def nbr_count_A(S, n, k):
    """External boundary size of S in A(n,k)."""
    Ss = set(S)
    nb = set()
    for v in S:
        used = set(v)
        for i in range(k):
            for y in range(n):
                if y not in used:
                    w = v[:i] + (y,) + v[i + 1 :]
                    if w not in Ss:
                        nb.add(w)
    return len(nb)


def trial(rng, n, k, R):
    m = n - k
    q = m + 1
    # choose per-coordinate alphabets of size <= q
    alpha = [rng.sample(range(n), rng.randint(1, q)) for _ in range(k)]
    cand = [w for w in product(*alpha) if len(set(w)) == k]
    if len(cand) < R:
        return None
    S = rng.sample(cand, R)
    # use only symbols appearing; relabel per coordinate
    rel = []
    for p in range(k):
        syms = sorted({v[p] for v in S})
        rel.append({s: i for i, s in enumerate(syms)})
    # pad each coordinate's alphabet to q abstract symbols; extra abstract
    # symbols stand for unused real symbols (all distinct, never colliding)
    T = [tuple(rel[p][v[p]] for p in range(k)) for v in S]
    nK, mu = nbr_count_K(T, q, k)
    inv = [{i: s for s, i in rel[p].items()} for p in range(k)]
    lam = 0
    for w, c in mu.items():
        if c < 2:
            continue
        real = []
        ok = True
        for p in range(k):
            if w[p] in inv[p]:
                real.append(inv[p][w[p]])
            else:
                ok = False
                break
        if ok and len(set(real)) < k:
            lam += c - 1
    return nbr_count_A(S, n, k), nK, lam


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    bad = tot = nonzero = 0
    for _ in range(3000):
        k = rng.randint(2, 4)
        n = k + rng.randint(2, 4)
        R = rng.randint(1, 12)
        r = trial(rng, n, k, R)
        if r is None:
            continue
        tot += 1
        a, nk, lam = r
        nonzero += lam > 0
        if a != nk + lam:
            bad += 1
            if bad <= 5:
                print("MISMATCH", n, k, R, a, nk, lam)
    print(f"trials={tot} lambda>0 in {nonzero} identity failures={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

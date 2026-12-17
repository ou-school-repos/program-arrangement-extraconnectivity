"""Check |N_A(S)| = |N_K(T)| + Lambda(S) for narrow sets S in A(n,k).

S is narrow if every coordinate uses at most m+1 symbols (m=n-k).  Pick an
injective map ell_p: Sigma_p(S) -> [q] in each coordinate (q=m+1) and let
T be the coordinatewise image of S in the Hamming graph K_q^k.  This gives a
single globally consistent realization of the coordinate-labelled symbols
(p,a): each maps to the real symbol ell_p^{-1}(a), and every word of T maps
back to its word in S.

Lambda(S) = sum (mu(w)-1) over words w of K_q^k that are (a) outside T,
(b) adjacent along >= 2 lines meeting T (mu >= 2), and (c) whose
coordinatewise inverse image under the ell_p is NOT a valid vertex of A(n,k)
(i.e. repeats a real symbol).  Every mu >= 2 corner uses only symbols in the
coordinate supports, so its inverse image is defined.  An external K-word
whose real image lies in S cannot occur: injectivity of ell_p would force it
into T, but we still explicitly exclude mapped points of S below.
Random narrow sets and random per-coordinate injections over many (n,k,R).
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


def eval_injection(S, n, k, rel):
    """Check the identity for S under a coordinatewise injective relabeling.

    rel[p] maps each real symbol used in coordinate p injectively into [q].
    Unused abstract labels are allowed and stand for fresh symbols on occupied
    lines; they never occur in mu >= 2 corners, as those use only coordinate
    supports.
    """
    q = n - k + 1
    for p in range(k):
        syms = {v[p] for v in S}
        labels = list(rel[p].values())
        assert set(rel[p]) == syms
        assert len(labels) == len(set(labels)) and all(0 <= a < q for a in labels)
    T = [tuple(rel[p][v[p]] for p in range(k)) for v in S]
    assert len(set(T)) == len(S)
    nK, mu = nbr_count_K(T, q, k)
    inv = [{i: s for s, i in rel[p].items()} for p in range(k)]
    lam = 0
    for w, c in mu.items():
        if c < 2:
            continue
        # Every mu >= 2 corner has all coordinates in the supports; a missing
        # label would be a genuine bug in nbr_count_K or the support choice.
        assert all(w[p] in inv[p] for p in range(k))
        real = tuple(inv[p][w[p]] for p in range(k))
        if real in S:
            # Mapped point of S: it is internal, not an external corner.
            continue
        if len(set(real)) < k:
            lam += c - 1
    return nbr_count_A(S, n, k), nK, lam


def trial(rng, n, k, R):
    m = n - k
    q = m + 1
    # choose per-coordinate alphabets of size <= q
    alpha = [rng.sample(range(n), rng.randint(1, q)) for _ in range(k)]
    cand = [w for w in product(*alpha) if len(set(w)) == k]
    if len(cand) < R:
        return None
    S = rng.sample(cand, R)
    # Inject each coordinate's used symbols into arbitrary labels in [q],
    # leaving possible gaps for unused abstract symbols.  Different coordinates
    # may choose different labels for the same real symbol; the inverse maps
    # below track the corresponding real labels and hence all collisions.
    rel = []
    for p in range(k):
        syms = sorted({v[p] for v in S})
        labels = rng.sample(range(q), len(syms))
        rel.append({s: a for s, a in zip(syms, labels)})
    return eval_injection(S, n, k, rel)


def check_regressions():
    # Coordinatewise relabeling can turn two injective words into abstract
    # repeats (T={(0,0),(1,1)}), but the inverse maps still detect the real
    # collision at both corners: 8 = 6 + 2, not 6 + 0.
    S = {(0, 1), (1, 0)}
    rel = [{0: 0, 1: 1}, {0: 1, 1: 0}]
    a, nk, lam = eval_injection(S, 4, 2, rel)
    assert (a, nk, lam) == (8, 6, 2), (a, nk, lam)
    # A non-symmetric support gives one valid corner and one collapsed corner.
    S = {(0, 1), (1, 2)}
    rel = [{0: 0, 1: 1}, {1: 0, 2: 1}]
    a, nk, lam = eval_injection(S, 4, 2, rel)
    assert (a, nk, lam) == (7, 6, 1), (a, nk, lam)


def main():
    check_regressions()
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

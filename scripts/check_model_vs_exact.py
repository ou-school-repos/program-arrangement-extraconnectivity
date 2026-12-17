"""Exact brute-force profile of A(n,k) next to build/fold_model output.

Usage: check_model_vs_exact.py n k RMAX   (needs build/fold_model; small cells only)
Prints R, exact minimum |N(S)|, and the folded down-set model line.
Known refutation of the folded-compression conjecture: A(4,2), R=7
(exact 4, model has no realisable down-set).
"""

import itertools
import re
import subprocess
import sys


def NA(S, n, k):
    Ss = set(S)
    nb = set()
    for v in S:
        for i in range(k):
            for y in range(n):
                if y not in v:
                    w = v[:i] + (y,) + v[i + 1 :]
                    if w not in Ss:
                        nb.add(w)
    return len(nb)


def main():
    n, k, rmax = map(int, sys.argv[1:4])
    out = subprocess.run(
        ["build/fold_model", str(n), str(k), str(rmax)],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    model = {}
    for line in out.splitlines():
        m = re.match(r"R=\s*(\d+) model=(\d+)", line)
        if m:
            model[int(m.group(1))] = int(m.group(2))
        m = re.match(r"R=\s*(\d+) no set", line)
        if m:
            model[int(m.group(1))] = None
    V = list(itertools.permutations(range(n), k))
    for R in range(1, rmax + 1):
        ex = min(NA(S, n, k) for S in itertools.combinations(V, R))
        flag = "" if model.get(R) == ex else "  <-- MISMATCH"
        print(f"R={R} exact={ex} model={model.get(R)}{flag}")


if __name__ == "__main__":
    main()

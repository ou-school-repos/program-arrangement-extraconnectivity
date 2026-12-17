"""Check the 'rules that fail' for choosing a compression coordinate.

Reuses F and compress from check_fold_compression.py.  For a given set T in
A(n,k) it prints F(T), and for every coordinate p the value F(C_p T).
Default instance: the pasted averaging counterexample in A(6,3).
Usage: check_compression_rules.py [n k "w1 w2 ..."]   words are digit strings.
"""

import sys

from check_fold_compression import F, compress


def report(T, n, k):
    q = n - k + 1
    f0 = F(T, n, k)
    print(f"A({n},{k}) |T|={len(T)} F(T)={f0}")
    total = 0
    for p in range(k):
        C = compress(T, p, q)
        if C == T:
            print(f"  p={p}: unchanged")
            continue
        f1 = F(C, n, k)
        gain = None if f0 is None or f1 is None else f1 - f0
        print(f"  p={p}: F(C_pT)={f1} gain={gain}")
        if gain is not None:
            total += gain
    print(f"  sum of gains over changing p = {total}")


if __name__ == "__main__":
    if len(sys.argv) == 4:
        n, k = int(sys.argv[1]), int(sys.argv[2])
        words = sys.argv[3].split()
    else:
        n, k = 6, 3
        words = "000 030 200 203 230 330 332".split()
    report({tuple(int(c) for c in w) for w in words}, n, k)

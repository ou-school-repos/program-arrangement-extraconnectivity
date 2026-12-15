#!/usr/bin/env python3
"""List (partition,P) states whose plain slice bound is <= threshold.
Usage: list_low_slice_states.py m k R threshold   (A(m+k,k) at size R)
"""

import sys

from slice_induction_bound import make_bounds, partitions, slice_lower_bound, verts

m, k, R, thr = map(int, sys.argv[1:5])
L = make_bounds(m, k, R)
prev = L[k - 1]
for part in partitions(R, min(R, verts(m + k - 1, k - 1)), m + k):
    terms = [prev[a] for a in part]
    for P in range(part[0], R + 1):
        b = slice_lower_bound(m, k, R, part, terms, P)
        if b is not None and b <= thr:
            print(b, part, P)

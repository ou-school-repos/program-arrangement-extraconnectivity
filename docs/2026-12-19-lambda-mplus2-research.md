# First higher post-clique edge connectivity

**Status (2026-12-20): proved** for all `k >= 2`, `m >= 2`
(`Claims.second_extra_edge_connectivity`, Paper 3). The notes below are the
record from before the proof. For `m = 1` (the star graph) Li et al. (2025) give
`lambda_3(A(k+1,k)) = 4k-6` for `k >= 3`; that case is not in Lean.

The next open case after the proved value \[
\lambda\_{m+1}(A(k+m,k))=T(k,m),\qquad T(k,m)=(m+1)(k-1)m+km-2, \] is \(h=m+2\).
The following is a conjectural lead, not a theorem.

## Candidate at \(m\ge2\)

For \(k\ge3,m\ge2\), the data suggest \[ \lambda\_{m+2}(A(k+m,k))=T(k,m)+km-4.
\] The proposed upper-bound set has \(m+1\) vertices on one coordinate line,
plus two vertices which, together with one vertex of that line, form a triangle.
It has \[ e(S)=\binom{m+1}{2}+3, \] and therefore \[ |\partial_E
S|=km(m+3)-2e(S)=T(k,m)+km-4. \] This construction requires two distinct symbols
outside the fixed tail, which is available for \(m\ge2\). It lies in one
coordinate slice. The other \(n-1\) slices are intact connected copies of
\(A(n-1,k-1)\), are pairwise joined, and every vertex left in the punctured
slice has \(m\) neighbors outside it. Thus its complement is connected. The
missing step is the matching lower bound for every admissible cut.

Exact connected-set enumeration, with disconnected sets handled by summing
component boundaries, gives the following minima over the indicated size ranges:

| Graph                   | Scanned sizes | Minimum boundary | Candidate |
| ----------------------- | ------------: | ---------------: | --------: |
| \(A(5,3)\), \(m=2,k=3\) |           5–9 |     18 at size 5 |        18 |
| \(A(6,3)\), \(m=3,k=3\) |           6–9 |     36 at size 6 |        36 |
| \(A(6,4)\), \(m=2,k=4\) |        size 5 |               28 |        28 |
| \(A(7,5)\), \(m=2,k=5\) |        size 5 |               38 |        38 |

These are finite checks only. In particular, the last two rows check the first
candidate size, not all larger component sizes or the full restricted
edge-connectivity minimum. The checker was copied to `/tmp` with its minimum
volume changed from \(m+2\) to \(m+3\); no repository test was changed for this
probe.

## Exceptional star case \(m=1\)

For \(k\ge3\), a size-four tree has three edges in the \(k\)-regular, girth-six
graph \(A(k+1,k)\), with boundary \(4k-6\). The exact size-four minima are 6,
10, and 14 for \(k=3,4,5\), respectively. This suggests the same formula for
\(\lambda_3(A(k+1,k))\), but only \(k=3\) was scanned through half-volume. The
larger-volume cases remain open.

## Immediate proof obstacle

The \(m+1\) theorem gives the lower bound \(T(k,m)\) for all component sizes,
but does not add the required \(km-4\) for sizes at least \(m+3\). In the
small-slice case of that proof, this equality disappears: if the largest slice
has size at most \(m+1\), then \(d=R-q\ge2\), and its last bound is exactly \[
T(k,m)+(d-1)(km-d-2)\ge T(k,m)+km-4, \] with equality possible at \(d=2\). The
current middle-slice induction is already strong enough for two middle slices
when \(k\ge4,m\ge2\). The remaining delicate configurations are one middle slice
with only light companions, and two or more middle slices when \(k=3\); the
present proof only gives \(T(k,m)\) there. These are the cases to sharpen,
ideally using the exact \(A(n,2)\) slice profile. Until that strengthening is
supplied, the formulas above should remain research conjectures.

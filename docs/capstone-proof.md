# Capstone route for Phi_{10,5}(26) = 298: single index of every ingredient

Status: **not a finished proof.** This file lists each inequality the
slice-DP route uses, what certifies it, and what has and has not been checked.
Superseded claims (net `+5` per extra word, the `6r` count, "(19,1^7) closed",
the folded-compression conjecture, the narrow reduction) are not used.

## Route

For `S` in `A(10,5)`, `|S|=26`, slice by any coordinate: partition `lambda` of
26 into symbol classes, `P` = number of distinct projection words.

1. **Slice identity** (exact): `|N(S)| = (m+1)P - R + sum_i |dQ_i \ P|`, `m=5`.
   Code: `slice_induction_bound.slice_lower_bound`. Lean: not yet.
2. **Plain recursion** `L_{n,k}(R)` from slices one level down (proved lower
   bounds; base `A(7,2)`). Code: `slice_induction_bound.make_bounds`.
3. **Rooted layered bound** at a maximum-degree vertex: `L1`, `B_min`, shadow
   `c3*t2 - C(t2,2) - t3`, outward `h(t3)` LP table. Constants certified by
   `check_layer_constants.py n k` (BFS) and `check_o3_degree_codegree_lp.py`
   (dual bounds); `check_rooted_profile_bound.py`.
4. **Degree-augmented lift** of the A(8,3) and A(9,4) profiles:
   `a94_degree_augmented.py`, `combined_slice_residue.build_profiles`.
5. **Combined state bound** (global max degree `e`, exact incidence allocation,
   extra-word symbol budget, source-slice correction):
   `combined_slice_residue.py` leaves 4 states, 2 partitions.
6. **Separately closed states**: `(21,1^5), P=21` (concentrated identity,
   `rooted-profile-analysis.md`); `(a,1^r)` via `singleton_star_v2.py --lift`.
7. **(16,10), P=16**: at A(9,4), R=16 the only plain state <=131 is (8,8), P=8
   (`list_low_slice_states.py 5 4 16 133`), forcing a binary 4-box; box count
   gives 70+128+100 = 298, non-box gives 70+132+96 = 298.
8. **(18,2,2,1^4), P=24..26**: closed only conditionally on the 18-slice being
   the maximum-defect ternary lift (`two-slice-relative-boundary.md`, bounds
   328-330). **Open:** non-maximum-defect 18-slices (need |dQ| >= 147 stability,
   suggested by annealing: values 146, 148 only).

## Verification status

| Check | Script | Result |
|---|---|---|
| Profile vs annealing, A(8,3), A(9,4), R=2..26 | `regress_profile_vs_anneal.py` | 0 violations |
| Per-state gate, A(10,5) R=26, star seeds | `regress_state_bound_a105.py` | 0 violations, margin >= 7 |
| Same, Hamming-ball seeds (N=298) | `... 5 ball` | 0 violations, margin 0 at (13,13), (14,12) |
| (16,10) box family | `... box` | min N = 298 |
| (18,2,2,1^4) lift family | `... lift` | min N = 390 (random small slices) |
| Slice identity (step 1) exact on 300 random sets each, A(10,5), A(9,4) | `check_slice_identity.py` | 0 failures |
| Plain recursion (step 2) reimplemented from the identity: L_{9,4} and 482 pairs / 95 partitions reproduced | `check_plain_recursion_independent.py` | matches |
| Rooted A(8,3) layered bound vs exhaustive ball subsets, d=0..15 | `check_rooted83_ball.py` | equal at every d |
| Rooted A(8,3) bound beyond the ball (annealed, a=8..26, d=5..15) | `check_rooted83_anneal.py` | 0 violations; tight at a=17,d=15 (94 vs 94) |
| Independent reimplementation of step 5 (combined bound; plain part only is done) | -- | **not done** |
| Lean | -- | **not done** (slice identity, plain recursion first) |

## Finding: the 18-slice residue is not a single state

`list_low_slice_states.py 5 4 18 147` (plain recursion, A(9,4)) lists many
states with bound <= 147, e.g. (13,1^5) P=13..16 at 139, (14,1^4) at 142,
(8,8,1,1) at 142, (12,2,1^4) at 144, (9,9) at 144, (10,8) at 146. Unlike R=16
(only (8,8), P=8 below 132), the plain recursion does **not** force the ternary
lift. The stability lemma for 18-sets therefore needs the lifted/combined
A(9,4)-level bound (the same residue-finder run one level down), which is not
yet implemented as a state lister.

Update: `list_low_combined_a94.py 18 148` (combined/lifted bound over A(8,3)
slices) leaves only five states: (8,8,2) P=8 (144) and P=9 (147), (8,8,1,1) P=9
(146), (9,9) P=9 (146), (10,8) P=10 (146). So an 18-set with |dQ| <= 147 has
every coordinate in one of these two-big-slice shapes (3, 4 or 2 symbols per
coordinate), consistent with the ternary lift (3x2x2x2 + 2). Remaining step:
classify the 18-sets whose four coordinates all lie in these states (finite,
structural), which would give the stability lemma without the maximum-defect
classification.

Structural consequence (immediate from the five states): in each coordinate p
two symbols `a_p,b_p` carry >= 16 of the 18 points (all of them for (9,9) and
(10,8)), so at most 2 points leave `{a_p,b_p}` per coordinate. Hence an 18-set
with |dQ| <= 147 has a *core* C = S ∩ prod_p {a_p,b_p}, a subset of a 2x2x2x2
box, with |C| >= 18 - 8 = 10, and at most 8 exceptional points. The exact
classification then reduces to subsets C of the 16-box (about 2^16 up to the
cube's symmetry) plus <= 8 exceptional points each lying one or two flips from
the box; this finite search is not yet implemented.

## Open items

* Stability for non-maximum-defect 18-slices (step 8), or a direct proof that
  `|dQ| >= 147` implies the ternary lift.
* Independent reimplementation of the combined bound, diffed state by state.
* Passing the gates is evidence, not proof; the code's per-state values must be
  re-derived by hand before the 298 claim is made.

# Folded down-set model (candidate upper bound; conjectural equality for the profile)

Status 2026-12-14. Computational and conditional; nothing here is a Lean
theorem.

## Folding identity (proved)

For `S ⊆ A(n,k)` with at most `m+1` symbols per coordinate (`m = n-k`), relabel
each coordinate into `[m+1]` to get `T ⊆ K_{m+1}^k` (Hamming graph). Then

    |N_A(S)| = |N_K(T)| + Λ(S),

where `Λ(S) = Σ (μ(w)-1)` over words `w ∉ T` with `μ(w) ≥ 2` that repeat a
symbol (`μ(w)` = number of lines through `w` meeting `T`; lines, not
neighbours). The direct proof compares the common external line-incidence total
`U(m+1) - Rk`; the arrangement collision excess is the Hamming collision excess
minus the excess at noninjective corners. Full definitions and proof are in
[folding-transfer.md](folding-transfer.md). The random checker
`scripts/check_folding_identity.py` is a separate sanity check, not the proof.

## Model and conjecture

For a down-set `T ⊆ [m+1]^k`, let `κ(T)` be the least folding cost over
colourings of its nonzero abstract symbols with `m` real symbols (symbols
sharing a word of `T` or a coordinate must differ; a corner with a repeated
colour costs `μ-1`). Then `Φ_A(R) ≤ min_T N_K(T) + κ(T)` is a theorem (each
coloured down-set is a real set). **Conjecture (unproved):** equality for
`m ≥ 2`. It fails for `m = 1` (A(5,4), R=5: model 12, exact 11), where wide sets
win, and also at `A(4,2), R=7` for `m = 2` (see the refutation section below),
so the general `m ≥ 2` statement is false as written.

For every down-set, every valid coloring has toll at least
`min Σ_c binom(r_c,2)`, where `r_c` counts nonzero symbol nodes of color `c`; in
particular `κ(T) ≥ max(0,e(T)-m)`. Each same-color pair forces its own external
two-coordinate corner, as proved in [folding-transfer.md](folding-transfer.md).

## Evidence (`scripts/fold_model.cpp`, exhaustive over down-sets up to coordinate permutation)

- Equal-length arms are not tie-broken, so every down-set count below is a count
  of visits and can include several members of one orbit.
- Reproduces exact profiles: A(6,3) R≤7, A(5,3) R≤7, A(6,4) R≤6 (including the
  non-Hamming values 24 and 27 at A(6,4), and 14,15,17 at A(5,3)).
- Reproduces the earlier model values for A(8,4), R≤17 (…, 96, 105).
- **A(10,5), R=26: model candidate minimum is 298 (corrected run, 2026-12-14).**
  Since `Phi_A(R) <= min_T (N_K(T) + kappa(T))`, this model minimum is an
  upper bound on `Phi_A(26)`, not a lower bound; it matches the already proved
  Hamming-ball upper bound 298 and finds no down-set candidate giving a smaller
  upper bound. An earlier version of this note reported the same value from
  "3.0M down-sets"; that enumeration was buggy (the candidate list was
  truncated by length after child calls reordered it, so it missed and
  duplicated down-sets and never visited the radius-1 ball), and that claim was
  withdrawn. After the fix (list saved and restored; per-size counts now match
  an independent Python count in `[5]^3` and `[5]^4`) the full run visits
  393,175,911 down-sets (`kappa` evaluated on 488,235 after pruning with the
  proved bound `kappa >= min sum C(r_c,2)`) and finds nothing below the
  incumbent 298, which the binary slice (kappa=0) attains. Only _conditional on
  the unproved equality conjecture_ would this model minimum 298 imply the
  matching lower bound `Phi_A(26) >= 298` and close the open 297 question.
  Runtime: about one hour single-threaded for the original enumerator
  (`10 5 22` took 173 s). The current enumerator visits one representative per
  coordinate-permutation orbit and prunes the colouring search with the
  partial pair-charge bound; `10 5 22` takes 8.1 s with identical minima.
  An unseeded `fold_model 10 5 26` (no `UB26`) also finishes with R=26 model
  minimum 298 (run not timed). It prints progress to stderr every 2^24 nodes.
  `make bin/fold_model && bin/fold_model 10 5 26 UB26=298`.
- **D=54, A(10,5), R=26:** the two-symbol `Q_5` stratum has minimum
  boundary 310. The eight fully tight multi-slice partitions have minimum 311
  (`scripts/a10_5_d54_tight_slices.py`). The seven `U=55` partitions with one
  unit of slack are the remaining D=54 cases.

## What is not established

- The narrow reduction (an optimal set exists with ≤ m+1 symbols per coordinate
  when m ≥ 2) and compression-with-folding (T may be taken to be a down-set at
  no cost increase) are the two missing lemmas. Only finite agreement supports
  them, and the down-set formula itself is refuted at `A(4,2), R=7`, so any
  proof needs a restricted scope (for example `m ≥ 3` or `n` large relative to
  `R`) or a richer normal form.
- Reproduce:
  `make bin/fold_model && bin/fold_model 10 5 26 UB26=298` (drop `UB26=298` for an
  unseeded search).

## Compression with folding: single-coordinate compression is not monotone (2026-12-14)

`scripts/check_fold_compression.py` takes `F(T)` = minimum exact boundary over
injective realisations of `T ⊆ [m+1]^k` in `A(n,k)` and tests the compression
`C_p` (push each line in direction `p` to an initial segment).

- **Naive lemma `F(C_p T) ≤ F(T)` is false**, even for optimal `T`: in A(5,3), a
  7-set with `F=17=Φ(7)` has `F(C_p T)=18` for some `p`, and some compressions
  are not realisable at all (`F=None`). Consistent with the paper's guarded
  symbol-shift failure.
- **Weaker statement holds in all samples:** for every sampled non-compressed
  optimal set there is some coordinate `p` with `F(C_p T) ≤ F(T)` (A(5,3) R≤7:
  344 sets; A(6,3) R≤7: 115 sets; 0 exceptions). A proof of the conjecture would
  need this "some good coordinate always exists" lemma, with termination from
  the usual compression potential. Random sampling only; not exhaustive.

### An unsaturated one-step counterexample, and the saturated full-compression failure

The one-step objective can increase even when **no coordinate is saturated**. In
A(6,3), take

```text
T = {(0,1,0), (0,1,2), (0,1,3), (0,3,3), (1,0,0), (1,1,0), (1,1,2)}.
```

Its coordinate support sizes are `(2,3,3)` while `m+1=4`, and `F(T)=30`.
Frequency compression in coordinate 1 uses symbol order `(1,0,3,2)` and gives

```text
C₁T = {(0,0,3), (0,1,0), (0,1,2), (0,1,3), (1,0,0), (1,1,0), (1,1,2)},
```

for which `F(C₁T)=31`. Thus saturation is not necessary for a one-step objective
increase; the weaker “some coordinate is good” formulation remains the relevant
possible repair.

### Realisation-aware carryover is too restrictive

For
`T={(0,2,2),(1,2,0),(1,2,3),(2,1,0),(2,1,2),(2,3,2),(3,1,3),(3,2,3),(3,3,0)}` in
`A(6,3)`, exact colouring search gives `F(T)=45`, `N_K(T)=40`, and two optimal
realisations up to a global symbol permutation. In both optimal realisations,
compressing any coordinate and assigning the new symbols the old coordinate's
real symbols in frequency order makes at least one word noninjective. Yet
reoptimising after compression gives `F(C₀T)=35`, `F(C₁T)=38`, and `F(C₂T)=38`.

So an optimal colouring of `T` need not extend to a useful colouring of any
`C_pT`; another colouring after compression can lower the value substantially.
This rules out the direct carryover proof strategy on this set, while leaving
the “some good coordinate exists after recolouring” lemma open.

### A naive narrow-reduction merge can raise the boundary

Already in `A(5,3)` (`m=2`), the five-point set

```text
S = {(2,4,0), (3,2,4), (4,1,0), (4,1,2), (4,3,0)}.
```

has four symbols in coordinate `q=1`, with singleton slices at symbols 2 and 3.
Merging the slice at 3 onto 2 preserves size but raises the boundary from 21
to 22. Other merges lower it, so a useful reduction must choose the merge
carefully; this check is in `scripts/check_narrow_merge.py`.

There is also a tie-free example in `A(6,3)` (`m=3`):

```text
S = {(0,3,2), (0,4,3), (1,2,5), (1,3,0), (1,4,0),
     (2,0,3), (2,3,4), (4,5,2), (5,1,0), (5,3,2)}.
```

In coordinate `q=2`, the support has five symbols, and its two uniquely smallest
slices are the singletons at symbols 4 and 5. Relabelling either singleton onto
the other symbol preserves all ten vertices, but raises the boundary from 64 to
65 in both directions. Thus the plain “merge the two smallest slices” move is
not universally boundary-nonincreasing; a narrow-reduction proof needs
additional structure or a repair step.

### Rules that fail, and a base-case failure of Lemma C\*

- **Averaging over coordinates is false.** In `A(6,3)` (`m=3`), the set
  `T={000,030,200,203,230,330,332}` has `F(T)=30`; frequency compression gives
  `F(C₀T)=30`, `F(C₁T)=30`, `F(C₂T)=31`, so `Σ_p(F(C_pT)−F(T))=+1`. The side
  sizes are `(3,2,3)`, so no coordinate is saturated.
- **Largest `N_K` drop is false at `m=2`.** In `A(5,3)`, the optimal 7-set
  `T={000,001,010,011,100,101,120}` has `F(T)=17=Φ_{A(5,3)}(7)` and `N_K(T)=14`.
  Compressing coordinates 0,1,2 drops `N_K` by 0,1,0; the largest-drop
  coordinate `p=1` gives `C₁T={000,001,010,011,100,101,110}`, which is
  unrealisable (`F=None`) because `110,101,011` force three distinct nonzero
  symbols while only `m=2` are free. Coordinates 0 and 2 are realisable and
  neutral (`F=17`). An equivalent example is `T={000,002,010,022,100,102,110}`;
  the CLI in `scripts/check_compression_rules.py` accepts arbitrary such inputs.
- **Smallest folding-cost increase is false too.** In `A(5,3)`,
  `T={000,120,200,202,210,211,220,222}` has `V(T)=19`; compressing 0,1,2 gives
  `V=20,19,None` with folding increases `1,2,∞`. The smallest increase (`p=0`)
  has no `N_K` drop and raises `V`. So the selection rule must balance the `N_K`
  drop against the folding change; choosing `p` to minimise `V(C_pT)` (the
  margin `ΔN_K−ΔΛ`) works by definition whenever a good coordinate exists.
- **The good-coordinate lemma itself fails in `A(4,2)`.** Take
  `T={(0,0),(0,1),(1,0),(1,2),(2,1),(2,2)}` (`m=2`, `q=3`). It is realisable,
  not a down-set, and optimal: `F(T)=5=Φ_{A(4,2)}(6)` by brute force over all
  6-subsets of the 12-vertex graph. Every coordinate compression in every symbol
  order yields side sizes 2 and 3, requiring 5 real symbols for an injective
  realisation in `A(4,2)` (`n=4`), so `F(C_pT)=None`. A down-set of size 6 still
  attains 5, but Lemma C\* cannot hold as stated for all `m≥2`.
- **The down-set profile formula itself fails at `A(4,2), R=7`.** Exhausting all
  20 down-sets of `[3]^2` with the exact realization checker gives no realizable
  down-set of size 7 (the largest realizable down-set has size 6). This has a
  short explanation: the only size-7 Ferrers shapes in a `3×3` box are `(3,3,1)`
  and `(3,2,2)`, up to transposition. The first has two full rows. Their
  distinct row symbols would each have to differ from all three column symbols,
  but with four real symbols there is only one symbol outside the column
  alphabet. The transposed shape gives the same contradiction. But the
  seven-point set `S={(0,1),(0,2),(0,3),(1,2),(1,3),(2,1),(2,3)}` in `A(4,2)`
  has boundary 4, and exhaustive search over all 7-subsets gives
  `Φ_{A(4,2)}(7)=4`. It is narrow, with three symbols in each coordinate, so the
  obstruction is entirely compression/normal-form rather than narrowness.
  Therefore the claimed down-set formula needs an exception or a different
  normal form even after Lemma N; it is not just C\* that fails at this cell.

In random samples with `n≥5` (about 3,900 sets across `A(5,3)`, `A(6,3)`,
`A(5,2)`, `A(6,2)`, plus 900 in `A(7,4)`) a good coordinate always existed. In a
larger `A(5,3)` sample (3,522 sets) the largest-`N_K`-drop rule failed 179 times
and the smallest-`κ` rule failed once. Fixing one optimal realisation and
compressing mechanically also fails often (see the `A(6,3)` example above and
`scripts/check_compression_counterexamples.py`).

### A nine-point `A(6,3)` counterexample

The adversarial search `advfull.py` (seed 5) gives the abstract narrow set
`T ⊆ [4]^3`

```text
(0,2,3) (1,2,1) (2,1,1) (2,2,0) (2,2,1)
(2,2,2) (3,2,0) (3,2,2) (3,2,3)
```

with `V(T)=37` and `N_K(T)=34`. One realisation in `A(6,3)` is

```text
(0,4,2) (1,4,3) (2,0,3) (2,4,1) (2,4,3)
(2,4,5) (3,4,1) (3,4,2) (3,4,5)
```

with boundary 37.

Compressing the coordinates in the order `(0,1,2)` produces the down-set

```text
(0,0,0) (0,0,1) (0,0,2) (0,0,3) (0,1,0)
(1,0,0) (1,0,1) (1,0,2) (1,0,3)
```

which has no injective realisation in `A(6,3)` (`V=None`). The order `(1,2,0)`
produces a realisable down-set with `V=35`, so a good order exists for this set,
but the canonical order does not. The second and third coordinates use `m+1 = 4`
symbols, consistent with the guess that failures require a large side. This is
the `m=3, k=3` failure; the same adversarial search found none in `A(7,4)`
(`m=3, k=4`) or `A(7,3)` (`m=4`). In 50 additional adversarial full-compression
runs on `A(6,3)` (10 restarts per seed), 35 found unrealizable compressed sets,
and every corresponding source set had a four-symbol coordinate. This supports
the saturation hypothesis for **unrealizability**, but it remains finite
evidence. The seven-point example above shows that one-step objective increases
do not require a saturated side.

## Enumerator cross-check against an independent model

After the down-set enumeration bug was fixed, `build/fold_model` was compared
with an independent Python enumerator and kappa solver on cells whose box
`[q]^k` is closest to A(10,5)'s `[6]^5`:

- `fold_model 9 4 21` (box `[6]^4`), R = 4..21: 56 68 76 84 88 99 106 113 116
  123 126 129 128 139 146 153 156 163, an exact match.
- `fold_model 9 5 16` (box `[5]^5`), R = 4..16: 60 73 83 93 100 112 121 130 136
  145 151 157 160, an exact match.

This supports the enumerator and kappa code, so the model minimum 298 at A(10,5),
R=26 is not an artifact of the earlier bug. It is an upper bound on `Φ_A`;
reading it as the exact value still rests on the unproved folded-compression
conjecture and the narrow reduction at this cell. A seed-free run
(no `UB26`) also returned `R=26 model=298 (N_K=298 + kappa=0)`.

## Proof skeleton (reduction, from collaborator notes; unverified)

Folded-compression conjecture follows from two lemmas plus a free termination
argument: (N) for m >= 2 optima are attained by narrow sets; (C\*) for a
non-down-set T with frequency-ordered labels some compression C_p changes T with
V(C_p T) <= V(T) and C_p T realisable. W(T) = sum of coordinates under frequency
labels strictly decreases, so the process ends at a down-set, where kappa_gen
equals the model's kappa.

Status: the plain `C*` statement fails at `A(4,2)` (above), and the naive "merge
the two smallest slices" move for `N` can raise the boundary (above), so both
lemmas need a repair. In `A(5,3)` and larger cells a good coordinate still
existed in every sample; the right selection rule must combine the `N_K` drop
with the change in two-coordinate corner cost `Lambda_{p,r}`, not use a counting
rule over coordinates.

## Refutation of the conjecture at A(4,2) (m=2, k=2)

`scripts/check_model_vs_exact.py 4 2 9` (exact brute force vs `fold_model`):
exact profile 4 5 5 4 5 5 4 4 3; the model agrees for R<=6 but has **no
realisable down-set** for R=7,8,9. E.g. R=7: the narrow set
`{01,02,03,12,13,21,23}` has boundary 4 = Phi(7), while both size-7 down-sets in
`[3]^2` (shapes (3,3,1), (3,2,2)) have two full rows or columns and would need
more than n=4 symbols. So the folded-compression conjecture is **false in
general at m=2**; the failure is a small-cell effect (n close to m+k). `A(5,2)`
shows no mismatch for R<=8. Any proof route must restrict scope (e.g. n large
relative to R, or m>=3) or use a richer normal form than down-sets. This does
not by itself affect the A(10,5), R=26 value, where realisable down-sets exist
(298 attained with kappa=0), but it means the lower-bound direction there has no
general theorem behind it yet.

## 2-flat decomposition (verified) and size scope

`scripts/check_flat_decomposition.py` verifies, on random clustered sets in
A(6,3), A(7,4), A(10,5): `(k-1) D = sum_F (2b - rho - c)` and
`X = sum_F (rho c - b - delta) - sum_w C(mu_w - 1, 2)` over 2-flats F (boards of
A(m+2,2)), with mu*w the number of distinct lines through w meeting S. Hence
Phi*{10,5}(26) = 298 iff `sum_F psi(B_F) <= 352 + sum_w C(mu_w-1,2)`, psi(B) =
6(2b-rho-c)/4 + rho c - b - delta.

Size scope: `check_model_vs_exact.py 5 2 10` shows the first model mismatch at
R=10 = |V|/2 (exact 8, model 9); A(4,2) fails from R=7 (half is 6). Hypothesis
"model exact for R < |V|/2" is untested beyond these cells.

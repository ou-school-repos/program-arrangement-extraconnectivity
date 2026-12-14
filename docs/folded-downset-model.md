# Folded down-set model (conjectural lower bound for the profile)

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
win.

For every down-set, every valid coloring has toll at least
`min Σ_c binom(r_c,2)`, where `r_c` counts nonzero symbol nodes of color `c`; in
particular `κ(T) ≥ max(0,e(T)-m)`. Each same-color pair forces its own external
two-coordinate corner, as proved in [folding-transfer.md](folding-transfer.md).

## Evidence (`scripts/fold_model.cpp`, exhaustive over down-sets up to coordinate permutation)

- Reproduces exact profiles: A(6,3) R≤7, A(5,3) R≤7, A(6,4) R≤6 (including the
  non-Hamming values 24 and 27 at A(6,4), and 14,15,17 at A(5,3)).
- Reproduces the earlier model values for A(8,4), R≤17 (…, 96, 105).
- **A(10,5), R=26: model minimum is 298 (corrected run, 2026-12-14).** An
  earlier version of this note reported the same value from "3.0M down-sets";
  that enumeration was buggy (the candidate list was truncated by length after
  child calls reordered it, so it missed and duplicated down-sets and never
  visited the radius-1 ball), and that claim was withdrawn. After the fix (list
  saved and restored; per-size counts now match an independent Python count in
  `[5]^3` and `[5]^4`) the full run visits 393,175,911 down-sets (`kappa`
  evaluated on 488,235 after pruning with the proved bound
  `kappa >= min sum C(r_c,2)`) and finds nothing below the incumbent 298, which
  the binary slice (kappa=0) attains. So the open 297 question is closed
  _conditional on the conjecture_. Runtime about one hour single-threaded:
  `build/fold_model 10 5 26 UB26=298`.
- **D=54, A(10,5), R=26:** the two-symbol `Q_5` stratum has minimum
  boundary 310. The eight fully tight multi-slice partitions have minimum 311
  (`scripts/a10_5_d54_tight_slices.py`). The seven `U=55` partitions with one
  unit of slack are the remaining D=54 cases.

## What is not established

- The narrow reduction (an optimal set exists with ≤ m+1 symbols per coordinate
  when m ≥ 2) and compression-with-folding (T may be taken to be a down-set at
  no cost increase) are the two missing lemmas. Only finite agreement supports
  them.
- Reproduce:
  `g++ -O2 -o build/fold_model scripts/fold_model.cpp && build/fold_model 10 5 26 UB26=298`.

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

After the down-set enumeration bug was fixed, `build/fold_model` was compared with
an independent Python enumerator and kappa solver on cells whose box `[q]^k` is
closest to A(10,5)'s `[6]^5`:

- `fold_model 9 4 21` (box `[6]^4`), R = 4..21:
  56 68 76 84 88 99 106 113 116 123 126 129 128 139 146 153 156 163, an exact match.
- `fold_model 9 5 16` (box `[5]^5`), R = 4..16:
  60 73 83 93 100 112 121 130 136 145 151 157 160, an exact match.

This supports the enumerator and kappa code, so the conditional model value 298 at
A(10,5), R=26 is not an artifact of the earlier bug. It still rests on the
unproved folded-compression conjecture and the narrow reduction.
A seed-free run (no `UB26`) also returned `R=26 model=298 (N_K=298 + kappa=0)`.

## Rules for choosing a compression coordinate that fail

Reproduced by `scripts/check_compression_rules.py` (reuses `F`, `compress`):

- **Averaging (sum over p of the F-gain is <= 0) is false.** A(6,3),
  `T = {000, 030, 200, 203, 230, 330, 332}`: `F(T) = 30`; compressing p=0 and
  p=1 gives 30 and 30, p=2 gives 31, so the gains sum to +1. A good coordinate
  (p=0 or p=1) still exists, so the "some p is good" form is not contradicted.
- **Always the same coordinate** fails (earlier counterexamples).
- **Largest drop in N_K** is reported to fail at m=2 (an A(5,3) 7-point set
  whose chosen compression is unrealisable). Not reproduced here: the
  reporting scripts were not available.

Consequence: a proof of "some coordinate is good" cannot use a counting rule
over coordinates. It must choose p from an optimal realisation, e.g. by the
change in the two-coordinate corner cost Lambda_{p,r} summed over r.

## Proof skeleton (reduction, from collaborator notes; unverified)

Folded-compression conjecture follows from two lemmas plus a free termination
argument: (N) for m >= 2 optima are attained by narrow sets; (C*) for a
non-down-set T with frequency-ordered labels some compression C_p changes T with
V(C_p T) <= V(T) and C_p T realisable. W(T) = sum of coordinates under frequency
labels strictly decreases, so the process ends at a down-set, where kappa_gen
equals the model's kappa. Lemma N is untested; start with the k=2 base case of
C* and an adversarial test of merging the two smallest slices at m >= 2.

# Folded down-set model (conjectural lower bound for the profile)

Status 2026-12-13. Computational and conditional; nothing here is a Lean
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
- **A(10,5), R=26: the model minimum is 298** (a binary slice, κ=0). It visits
  3.0M down-sets in about 1.4 s and finds nothing at 297 or below. So the open
  297 question is closed _conditional on the conjecture_.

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

# Paper 2 draft

This is a separate manuscript source for the all-volume defect, large-slack
extra-connectivity, mixed-box collision, and slope-stability results. It keeps
the existing `paper/` Paper 1 draft as a separate source and shares its
bibliography.

Build from this directory with:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error paper2.tex
```

The draft states proved results with their hypotheses and keeps the active
frontiers explicit. Computational tables are labeled as evidence, not proof.
Lean declaration names and the axiom check are listed in the manuscript. In
`sections/06a-uniform-slope.tex`, `C_max(K,R) < R` and `mu*(K,R) <= 54R` for
`R <= 3 * 2^(K-1)` are machine-checked; the bound `mu* <= 21300R` for all `R`
and the order `R / log R` for `R <= 3 * 2^(K-1)` are hand proofs.

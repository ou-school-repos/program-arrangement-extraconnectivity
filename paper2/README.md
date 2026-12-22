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
Lean declaration names and the axiom check are listed in the manuscript. The
dimension-uniform slope bounds (`sections/06a-uniform-slope.tex`) are hand
proofs.

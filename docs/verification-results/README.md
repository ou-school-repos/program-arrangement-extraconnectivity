# Verification result snapshots

This directory stores deterministic outputs from repository verification
commands. The snapshots make it possible to review what a command established
without relying on terminal history or ignored `.tmp` logs.

Each snapshot should name its command and source inputs, distinguish arithmetic
or computational checks from Lean theorems, and be regenerated with its named
Make target when those inputs change. A snapshot is evidence about that run; it
does not replace a proof or certify unrecorded hypotheses.

- `a105-slice-audit.txt`: the C++ finite-state arithmetic audit run by
  `make audit-a105-slices` (the unified `bin/audit_plain_residual_a105 all`
  binary). It reads the profile definitions and `closedTargetsAll` directly from
  the Lean source. It checks the A(10,5) plain-residue arithmetic, the A(9,4)
  middle-range arithmetic, the two-piece linear lower-envelope check, recursive
  plain profiles through A(9,4) sizes 27–33, the A(10,5) post-cascade window
  R=27–42, and the `envelope-sharpness` checks for the proved general analytic
  slice-envelope inequalities in `SliceEnvelopeResearch.lean`. It does not
  verify graph-level rooted, absorption, or component-gluing lemmas.

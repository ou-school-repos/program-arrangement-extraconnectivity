# Verification result snapshots

This directory stores deterministic outputs from repository verification
commands. The snapshots make it possible to review what a command established
without relying on terminal history or ignored `.tmp` logs.

Each snapshot should name its command and source inputs, distinguish arithmetic
or computational checks from Lean theorems, and be regenerated with its named
Make target when those inputs change. A snapshot is evidence about that run; it
does not replace a proof or certify unrecorded hypotheses.

- `a105-slice-audit.txt`: the C++ finite-state arithmetic audit run by
  `make audit-a105-slices`. It reads the profile definitions and
  `closedTargetsAll` directly from the Lean source. It checks the A(10,5)
  plain-residue arithmetic and the A(9,4) middle-range arithmetic. It does not
  verify graph-level rooted, absorption, or component-gluing lemmas.

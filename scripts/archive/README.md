# Archived one-off scripts

This directory holds historical exploratory scripts that are not referenced by
the Makefile, tests, active documentation, or other checked scripts. They are
kept for provenance and are not part of the build, lint, or regression suite.

Some archived scripts import helpers that still live in `scripts/`; when running
one manually, use:

```sh
PYTHONPATH=scripts python3 scripts/archive/<script>.py ...
```

Active or cited scripts remain in `scripts/` and should be wired into the
Makefile or tests when promoted.

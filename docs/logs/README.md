# Computational logs and persisted results

Conventions for generated evidence:

- **Committed audit summaries/logs:** `docs/logs/<name>.log`. These are
  deterministic outputs of a documented command and are kept in git when they
  record a result cited by notes or the paper.
- **Structured data:** `scripts/data/` for small JSON/CSV certificates or tables
  that are consumed by checkers.
- **Ephemeral build/lint output:** `.tmp/` is ignored by git and is only for
  local debugging.

To record a new deterministic command output, use the shared wrapper:

```sh
scripts/run_logged.sh <name> -- <command> [args...]
```

The wrapper runs the command, mirrors combined stdout/stderr, atomically
replaces `docs/logs/<name>.log`, and preserves the command's exit status. Prefer
wrapping the same command in a Make target so the exact invocation is
reproducible; for example, `make audit/plain-residual` runs the C++ auditor and
writes `docs/logs/audit_plain_residual_a105.log`.

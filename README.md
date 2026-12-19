# Arrangement-Graph Boundary Profiles

This project studies the minimum external vertex boundary of an `R`-vertex set
in the arrangement graph $A(n,k)$. It combines a Lean-verified bound, exact
small-instance computations, and explicit counterexamples. The full boundary
profile and a general extra-connectivity formula remain open.

## Main result

When a Boolean Hamming ball embeds, its boundary $H(R,n,k)$ satisfies

$$
\Phi_{n,k}(R) \leq H(R,n,k) \leq \Phi_{n,k}(R)+E(R)+R(R-1),
$$

$$
E(R)=\sum_{i=0}^{R-1}\mathrm{popcount}(i).
$$

This additive-error sandwich is proved in Lean. It does **not** assert Hamming
optimality: in $A(11,6)$ at $R=31$, a full Star has boundary $450<476=H$. See
the [proof status](docs/lean-proof-status.md) and [paper](paper/paper.pdf).

## Paper 2

`paper2/` develops the exact boundary profiles: projection minimization, large
slack extra-connectivity, large-alphabet asymptotics and the computer-assisted
three-coordinate profile. Build it with `make paper2`.

## Recent findings

- In $A(10,5)$ at $R=26$, a binary slice beats the full Star, $298$ to $300$. A
  single CP-SAT diagnostic returned UNKNOWN with internal bound $34$ (not a
  certificate); the only proved bound is $\Phi\le298$, and the target $297$ is
  not settled.
- In $A(6,3)$ at $R=10$, a checked non-Star set gives $\kappa_9\le30$, below the
  Star boundary $36$. This is an upper bound, not an exact result.
- Exact small profiles include $\Phi_{5,3}(7)=17$ and $\Phi_{5,4}(5)=11$, both
  below their Star boundaries. See the
  [results note](docs/small-exact-profile-results.md).
- Guarded symbol-shift compression fails: in $A(4,2)$ it can raise the boundary
  from $5$ to $7$. The proposed sparse-limit Star bound also fails on the
  four-vertex path in $A(6,3)$ ($22$ versus $21$).
- At powers of two, defect has a proven fracture: for $R=2^d$, $D(S)=E(2^d)$ iff
  $S$ is a $d$-box; otherwise $D(S)\le E(2^d)-(d-1)$. At $R=8$, defect $11$ is
  impossible.
- Symbol rigidity (paper proof, not yet Lean): every maximum-defect set of size
  $m$ satisfies $\sum_q(|\pi_q(S)|-1)=\operatorname{bit\_length}(m-1)$. This
  gives the valid-box bound `box_mates(x) ≤ bit_length(m-1)` and the exact
  non-power remainder lemma; checked on all exhaustive maximum-defect dumps
  through $A(7,3)$ and most $A(6,3)$ volumes, but not formalized.

## Quickstart

```sh
make bin/predict
./bin/predict 10
./bin/predict --boundary-star 11 6   # latest Star/Hamming counterexample

make lean/cache && make lean         # formal verification
make test                            # C++/Python regression suite
make audit/plain-residual            # A(10,5), R=26 residue audit + logged output
make audit-a105-slices               # unified A105/A94 arithmetic snapshot
```

The connected-pattern search is not an unrestricted-profile certificate. See the
[project summary](docs/project-summary.md) for methods and open questions.

## Logging computational results

- Deterministic audit snapshots cited by notes or papers are persisted under
  `docs/verification-results/`.
- Structured certificates/tables live in `scripts/data/`.
- Local build/lint noise stays in the gitignored `.tmp/` directory.
- Use `scripts/run_logged.sh <name> -- <command>` for a transient logged run;
  the helper mirrors output, atomically updates `.tmp/logs/<name>.log`, and
  preserves the command's exit status. `make audit-a105-slices` regenerates the
  committed snapshot.

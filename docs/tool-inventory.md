# Tool inventory and consolidation plan

Generated 2026-12-17 from `git ls-files 'src/*' 'scripts/*'` (excluding
`scripts/archive/`, 43 files). Clusters are assigned by file name and first
comment line, not by reading every file. Treat the cluster column as a first
pass to be corrected.

## Findings

- 169 tracked tool files: 81 in `src/`, 90 in `scripts/` (some are data, `.wls`,
  `.awk`, or shell wrappers).
- **Only 15 files include a shared project header.** 58 of the 81 `src/*.cpp`
  files have no project `#include` at all, so each re-implements its own word
  generation, adjacency and boundary computation.
- **Five overlapping graph models exist in `include/`:** `arrangement_core.hpp`
  (219 lines), `arrangement_utils.hpp` (219 lines; the two differ),
  `bfs_utils.hpp` (282), `utils.hpp` (109), and the new `finite_alphabet.hpp`
  (880, with its own `Graph`/`VertexSet`). In Python, `scripts/lib.py` is
  imported by 13 scripts; the rest are self-contained.
- 71 tools are referenced by nothing in `paper/`, `paper2/`, `docs/`, `proofs/`,
  the Makefile or the README. 75 are referenced exactly once. Only a handful
  (`predict.cpp`, `arrangement.cpp`) are referenced widely.
- Many Python and C++ tools duplicate each other on the same claim (for example
  `check_k2_profile.py` and `check_k2_all_n.py`; `a105_coupled_bound.py`,
  `independent_bound_audit.py` and `a105_stage_ablation.cpp` all implement stage
  bounds with different tables).

## Progress log

- 2026-12-17: `src/arr.cpp` (formerly `finite_alphabet_probe.cpp`) is now the
  single exploration tool: `shift`, `xtable`, `star`, `coset`,
  `common-neighbors`, `s11-projection`. It replaces `scripts/check_star_boundary.py`
  and `scripts/check_common_neighbors.py` (both removed).
- `tests/test_model_agreement.cpp` checks the enumerated `Instance` model
  (`arrangement_core.hpp`) against the reference `finite::Graph` on identical
  subsets. The five headers are deliberately not merged: `finite_alphabet.hpp`
  is the readable spec model, `arrangement_utils.hpp`/`bfs_utils.hpp` are the
  packed engines used by the large validators, and `arrangement_core.hpp` is the
  enumerated model used by the `profile_dp_*` tools. Tests keep them in step.
- Makefile build profiles are inferred from include names, so headers keep
  their filenames.

## Proposed layout

1. `include/arr/` : one graph model (adopt `finite_alphabet.hpp`'s `Graph` after
   confirming it subsumes `arrangement_core.hpp`), plus `lean_tables.hpp`
   (strict parser), `stage_bounds.hpp`, `families.hpp` (star, coset, cube, box
   closed forms) and `provenance.hpp`.
2. `tests/` : every identity check in cluster A becomes a test against the
   shared model, run by `make test`. Each test names the Lean theorem or paper
   claim it pins.
3. `src/arr_explore.cpp` : one multi-command tool for clusters B to D
   (`minimizers`, `shift`, `collisions`, `window`, `ablate`), with subcommands
   calling the library.
4. `scripts/` keeps only genuinely non-C++ work: `axiom_sweep.sh`, figure and
   table generators, `.wls` files, and data.
5. `scripts/archive/` or deletion for superseded tools, after step 2 covers
   their check.

## Migration order

1. Reconcile the five headers into one model (needs the other session's
   `finite_alphabet.hpp` to land first).
2. Port cluster A to tests (largest count, lowest risk, each is a closed
   identity).
3. Fold cluster B (A(10,5)) into `lean_tables.hpp` + `stage_bounds.hpp`, keeping
   `a105_stage_ablation` and `a105_bound_ablation` outputs as regression
   fixtures.
4. Fold C and D into `arr_explore` subcommands, one at a time.
5. Delete a tool only when its check is covered by a passing test and no paper
   or docs reference points at it (update references in the same change).

## Clusters (file counts)

- A. Identity and arithmetic checks: 42 files
- B. A(10,5) / slice-closure bounds: 31 files
- C. Witness search and extra-cut validators: 23 files
- D. Exact profiles, defect/collision theory, catalogues: 34 files
- E. Infrastructure and misc: 39 files

### A. Identity and arithmetic checks

| file                                           | lines | last commit | refs | first comment                                                           |
| ---------------------------------------------- | ----- | ----------- | ---- | ----------------------------------------------------------------------- |
| `scripts/check_amortized_slack.py`             | 164   | 2026-09-16  | 1    | """Test the amortized-slack lemma candidate for Proposition 5.3.        |
| `scripts/check_box_fiber_bound.py`             | 48    | 2026-12-17  | 0    | """Check box-fiber bound: Q subset of an r-box P in A(N,k), defect(Q)=  |
| `scripts/check_canonical_orbits.py`            | 99    | 2026-12-17  | 0    | """Brute-force isomorphism-class counts of R-sets in A(k\*R,k), to vali |
| `scripts/check_claims_arithmetic.py`           | 60    | 2026-12-15  | 0    | """Sanity-check the arithmetic paper claims stated as Props in Claims.  |
| `scripts/check_codim2_identities.py`           | 111   | 2026-12-15  | 1    | """Test the pasted codimension-2 slice identities for A(n,k) (k >= 3).  |
| `scripts/check_collision_claims.py`            | 109   | 2026-12-17  | 0    | """Check claims about defect D, collisions X, boundary for explicit se  |
| `scripts/check_collision_increment.py`         | 118   | 2026-12-04  | 1    | """Build and run the existing exhaustive collision-increment checker.   |
| `scripts/check_common_neighbors.py`            | 42    | 2026-12-17  | 0    | """Max common neighbours of two distinct vertices of A(n,k).            |
| `scripts/check_compression_counterexamples.py` | 155   | 2026-12-14  | 1    | """Reproduce the extra compression counterexamples in folded-downset-m  |
| `scripts/check_compression_rules.py`           | 39    | 2026-12-17  | 1    | """Check the 'rules that fail' for choosing a compression coordinate.   |
| `scripts/check_concentrated_identity.py`       | 61    | 2026-12-17  | 0    | """Check                                                                |
| `scripts/check_cube_plateau.py`                | 57    | 2026-12-17  | 0    | """Check small-slack boundary values behind the cube-closure plateau c  |
| `scripts/check_fiber_cut_bound.py`             | 54    | 2026-12-17  | 1    | """Check lead 1 for the kappa_g bridge: every fiber over a root of C l  |
| `scripts/check_flat_decomposition.py`          | 84    | 2026-12-17  | 1    | """Independent check of the 2-flat decomposition of D and X in A(n,k).  |
| `scripts/check_fold_compression.py`            | 125   | 2026-12-14  | 1    | """Test 'compression with folding': does one-coordinate compression ev  |
| `scripts/check_folding_identity.py`            | 149   | 2026-12-17  | 1    | """Check                                                                |
| `scripts/check_fracture_gap_isbox.py`          | 83    | 2026-12-15  | 0    | """Brute-force PaperLevel.PowerOfTwoFractureGap (Claims.lean) on small  |
| `scripts/check_hull_k2.py`                     | 112   | 2026-12-17  | 0    | """Brute-force the frozen defect-collision hull of A(2R, 2) and compar  |
| `scripts/check_k2_all_n.py`                    | 147   | 2026-12-17  | 0    | """Exact min boundary of an R-set in A(n,2) for ALL n, R, vs candidate  |
| `scripts/check_k2_profile.py`                  | 51    | 2026-12-15  | 0    | """Brute-force check of the closed form for the boundary profile of A(  |
| `scripts/check_last_coord_recurrence.py`       | 147   | 2026-12-17  | 1    | """Test the exact last-coordinate slice recurrence for V in A(n,K), K=  |
| `scripts/check_maxdef_classification.py`       | 149   | 2026-12-13  | 1    | """Exhaustive checks for the maximum-defect structure theorem.          |
| `scripts/check_model_vs_exact.py`              | 52    | 2026-12-17  | 1    | """Exact brute-force profile of A(n,k) next to build/fold_model output  |
| `scripts/check_punctured_box_identity.py`      | 24    | 2026-12-17  | 0    | """Check: E(2^(k+1)-1) - (E(a1)+E(a2)+a2) + E(u)+E(u+1) = k\*u,         |
| `scripts/check_punctured_mixed_box.py`         | 73    | 2026-12-17  | 1    | """Check the claim that the k=4, R=23 'protrusion' of audit_frozen_hul  |
| `scripts/check_shelling_slice_arithmetic.py`   | 284   | 2026-12-04  | 1    | """Enumerate equality partitions in the coordinate-splitting shellabil  |
| `scripts/check_slice_identity.py`              | 55    | 2026-12-15  | 1    | """Exact check of                                                       |
| `scripts/check_slice_witness_lemma.py`         | 534   | 2026-12-17  | 1    | """Search slice space for the large-slice witness lemma.                |
| `scripts/check_star_boundary.py`               | 112   | uncommitted | 0    | """Brute-force check of the partial-star boundary formula in A(n,K).    |
| `scripts/check_star_vs_hamming.py`             | 61    | 2026-12-15  | 2    | """Scan full-star (R = k\*m+1) vs embedded Hamming ball over all (n, k) |
| `scripts/check_universal_lower_bound.py`       | 112   | 2026-09-16  | 2    | """Exhaustively test the all-subsets UniversalLowerBound on small A(n,  |
| `scripts/check_valid_box_bound.py`             | 282   | 2026-12-17  | 1    | """Check (A) on maximum-defect sets emitted by max_defect_exhaustive.   |
| `scripts/test_regression.py`                   | 107   | 2026-11-26  | 1    | """Run validator outputs against the checked-in golden oracle."""       |
| `src/audit_surrogate.cpp`                      | 141   | 2026-11-26  | 0    | // Exhaustive finite audit of the arithmetic surrogate used in the      |
| `src/audit_xi_partitions.cpp`                  | 133   | 2026-12-16  | 0    | // Arithmetic audit for the two-band top-collision prediction Xi(k,R).  |
| `src/check_amortized_slack.cpp`                | 467   | 2026-09-13  | 1    | // C++ port of scripts/check_amortized_slack.py — the amortized-slack   |
| `src/check_uniqueness.cpp`                     | 203   | 2026-09-13  | 1    | // Checks whether the "tight" fibers used by check_amortized_slack.cpp  |
| `src/codim2_overlap_check.cpp`                 | 150   | 2026-12-16  | 0    | // Gate for the small-deficit slope bound. For random and clustered R-  |
| `src/cube_order_defect.cpp`                    | 71    | 2026-12-17  | 0    | // Compare the closed "cube order" recurrence (claimed Lev-Rudnev /     |
| `src/fracture_arith_check.cpp`                 | 63    | 2026-09-18  | 0    | // Finite regression for the arithmetic lemmas used by the fracture wr  |
| `src/semicube_rigidity_check.cpp`              | 112   | 2026-12-17  | 0    | // Equality cases of Lev-Rudnev Theorem 2.4 just below a semi-cube.     |
| `src/transpose_check.cpp`                      | 127   | 2026-12-17  | 0    | // Step 1.3 gate (axis swap). For a partition L of R into H positive p  |

### B. A(10,5) / slice-closure bounds

| file                                      | lines | last commit | refs | first comment                                                           |
| ----------------------------------------- | ----- | ----------- | ---- | ----------------------------------------------------------------------- |
| `scripts/a105_coupled_bound.py`           | 155   | 2026-12-17  | 1    | """A(10,5) window: plain slice recursion versus the symbol-exclusion b  |
| `scripts/a10_5_d54_tight_slices.py`       | 74    | 2026-12-17  | 2    | """Enumerate the fully tight multi-slice cases for D=54 in A(10,5), R=  |
| `scripts/a10_5_d55_region2.py`            | 249   | 2026-12-17  | 1    | """A(10,5), R=26, D=55 'region 2': sets with a coordinate of >=3 slice  |
| `scripts/a105_open_shapes.py`             | 179   | 2026-12-17  | 0    | """Which A(10,5) slice shapes survive plain recursion at r = 31, 32, a  |
| `scripts/a10_5_r26_maxdefect_case.py`     | 71    | 2026-12-17  | 1    | """A(10,5), R=26: boundary of every maximum-defect (D=57) 26-set.       |
| `scripts/a10_5_top_defect_strata.py`      | 94    | 2026-12-14  | 1    | """A(10,5), R=26: top defect strata D=57,56,55 (region 1) and slice ar  |
| `scripts/a105_walk_count.py`              | 118   | 2026-12-17  | 1    | """Node counts for the pruned shape walk planned for the Lean A(10,5)   |
| `scripts/a94_degree_augmented.py`         | 180   | 2026-12-14  | 2    | """Degree-augmented slice bound one level down: A(9,4) from A(8,3) sli  |
| `scripts/audit_plain_residual_a105.py`    | 27    | 2026-12-15  | 1    | """Compatibility wrapper for the C++ A(10,5), R=26 residue audit."""    |
| `scripts/check_a105_residual_profiles.py` | 60    | 2026-12-17  | 1    | """Enumerate sorted 10-slice partitions for the A(10,5), R=26 closure.  |
| `scripts/check_a105_spectral_tail.py`     | 77    | 2026-12-17  | 0    | """Thresholds for a spectral edge-expansion lower bound in A(10,5).     |
| `scripts/check_layer_constants.py`        | 114   | 2026-12-14  | 2    | """BFS layer constants of A(n,k) from a root, for porting the rooted b  |
| `scripts/check_o3_degree_codegree_lp.py`  | 256   | 2026-12-14  | 2    | """Degree/codegree LP lower bound for the outward H-boundary of O3.     |
| `scripts/check_rooted_layer_structure.py` | 137   | 2026-12-14  | 1    | """Verify the graph-distance local facts used in the rooted layered bo  |
| `scripts/check_rooted_profile_bound.py`   | 257   | 2026-12-14  | 1    | """Rooted layered boundary bounds for A(9,4) and the (21,1^5) bottlene  |
| `scripts/combined_slice_residue.py`       | 333   | 2026-12-14  | 3    | """Combined sound slice bounds and the surviving A(10,5), R=26 residue  |
| `scripts/independent_bound_audit.py`      | 390   | 2026-12-17  | 1    | """Independent, doc-derived audit of the per-state combined A(10,5) bo  |
| `scripts/singleton_star_bound.py`         | 73    | 2026-12-17  | 0    | """Rooted bound for partitions (a, 1^r) of R=26 at A(10,5).             |
| `scripts/singleton_star_v2.py`            | 102   | 2026-12-14  | 1    | """Two-vertex rooted bound for (a, 1^r) at A(10,5), R = a + r.          |
| `scripts/slice_induction_bound.py`        | 295   | 2026-12-17  | 2    | """Rigorous recursive lower bound on Phi\_{n,k}(R) from slice induction |
| `src/a10_5_boost.cpp`                     | 339   | 2026-09-18  | 0    | #include <algorithm>                                                    |
| `src/a105_bootstrap_plan.cpp`             | 117   | 2026-12-17  | 1    | // Planning tool for a Lean certificate of the bootstrap                |
| `src/a105_bound_ablation.cpp`             | 814   | 2026-12-17  | 1    | // Exact-integer ablation of the A(10,5) residual slice bounds.         |
| `src/a10_5_hunt.cpp`                      | 208   | 2026-09-19  | 0    | #include <algorithm>                                                    |
| `src/a10_5_recon.cpp`                     | 74    | 2026-09-18  | 0    | #include <array>                                                        |
| `src/a10_5_smt_oracle.cpp`                | 247   | 2026-09-18  | 0    | #include <algorithm>                                                    |
| `src/a105_stage_ablation.cpp`             | 356   | 2026-12-17  | 0    | // Stage ablation for the A(10,5) slice-state bounds on volumes r = 26  |
| `src/a105_window_states.cpp`              | 178   | 2026-12-16  | 2    | // How far does plain slice recursion get on Phi\_{10,5}(r) >= 298, 26< |
| `src/audit_plain_residual_a105.cpp`       | 822   | 2026-12-17  | 0    | // Unified reproducible arithmetic audits for the A(10,5) plain residu  |
| `src/check_extra_closed_form.cpp`         | 85    | 2026-12-17  | 0    | // Randomised check: closed form for the extra-stage small-slice alloc  |
| `src/slice_step_search.cpp`               | 492   | 2026-12-16  | 2    | // Adversarial test of the one-slice step for a K-uniform slope bound.  |

### C. Witness search and extra-cut validators

| file                                     | lines | last commit | refs | first comment                                                          |
| ---------------------------------------- | ----- | ----------- | ---- | ---------------------------------------------------------------------- |
| `scripts/full_star_spine.py`             | 75    | 2026-09-16  | 2    | """Compute exact coordinate-split data for full-Star spines.           |
| `scripts/occupancy_sweep.py`             | 93    | 2026-09-16  | 3    | """Check whether cumulative slack is governed by max branch occupancy. |
| `scripts/partial_star_sweep.py`          | 131   | 2026-09-16  | 2    | """Track P - Phi one vertex at a time along explicit spines.           |
| `scripts/star_cut_check.py`              | 184   | 2026-11-26  | 1    | """Brute-force check of partial-star cuts in A(n,k).                   |
| `scripts/star_hamming_phase.py`          | 189   | 2026-11-26  | 0    | """Verify star-Hamming phase transitions and rook-star                 |
| `scripts/sweep_boundary.py`              | 109   | 2026-09-16  | 2    | """Sweep full-Star spines to map where the split identity first fails. |
| `scripts/sweep_universal_lower_bound.sh` | 112   | 2026-09-17  | 1    | # Exhaustive UniversalLowerBound sweep.                                |
| `src/anneal_slope.cpp`                   | 266   | 2026-12-16  | 0    | // Annealing search for violations of the hull-slope conjecture at fix |
| `src/diagnose_star_clusters.cpp`         | 190   | 2026-09-18  | 0    | // Exact diagnostics for the radius-one full-Star spine.               |
| `src/hb_upper_check.cpp`                 | 165   | 2026-12-17  | 0    | // Is N(S_r) really an (r-1)-extra cut of A(n,k)? S_r = first r point  |
| `src/search_ghosts.cpp`                  | 307   | 2026-09-16  | 0    | // Exact CP-SAT adversary for two fibers in A(n,k).                    |
| `src/search_hybrids.cpp`                 | 558   | 2026-11-26  | 0    | // Local structural search for subsets that may improve on the full St |
| `src/search_rook_cube_hybrids.cpp`       | 193   | 2026-11-26  | 0    | // greedy.cpp — structured witness search: seed with a partial rook-st |
| `src/search_single.cpp`                  | 406   | 2026-09-16  | 1    | // Exact CP-SAT adversary for the one-fiber coupled defect/collision l |
| `src/search_triples.cpp`                 | 299   | 2026-09-16  | 1    | // CP-SAT adversary for the tripartite boundary interface              |
| `src/simulated_annealing_hunt.cpp`       | 300   | 2026-09-19  | 0    | // Connected boundary-aware simulated annealing for A(n,k).            |
| `src/star_cut_check.cpp`                 | 203   | 2026-12-17  | 0    | // Do partial stars beat the binary Hamming ball in A(n,k)? S = the v  |
| `src/sweep_deficit.cpp`                  | 253   | 2026-09-13  | 1    | // Sweeps the amortized-slack worst-margin quantity over many (n,k,c_a |
| `src/validate_extra_cut_bitmap.cpp`      | 641   | 2026-11-26  | 0    | // Serial bitmap-frontier experiment for A(n,k).                       |
| `src/validate_extra_cut_naive.cpp`       | 513   | 2026-11-26  | 0    | // Validate a candidate g-extra cut generated by the full radius-one S |
| `src/validate_extra_cut_plan.cpp`        | 149   | 2026-11-26  | 0    | // Zero-allocation planning report for the full-Star validator.        |
| `src/validate_extra_cut_ranked.cpp`      | 186   | 2026-09-19  | 0    | // Rank-indexed experimental validator for larger A(n,k) instances.    |
| `src/witness_finder.cpp`                 | 185   | 2026-11-26  | 0    | // witness_finder.cpp — search for R-sets in A(n,k) whose external bou |

### D. Exact profiles, defect/collision theory, catalogues

| file                                   | lines | last commit | refs | first comment                                                           |
| -------------------------------------- | ----- | ----------- | ---- | ----------------------------------------------------------------------- |
| `scripts/dual_compression_check.py`    | 197   | 2026-09-16  | 3    | """Dual root-compression averaging check (Strategy 4 / "Bridge 2").     |
| `scripts/dual_compression_m_stress.py` | 76    | 2026-09-16  | 1    | """Targeted stress test: does the dual-compression existence gap (Stra  |
| `scripts/hole_filling_check.py`        | 190   | 2026-09-16  | 3    | """Hole-filling induction check (Bridge 1, reversed polarity).          |
| `scripts/max_defect_audit.py`          | 138   | 2026-12-17  | 2    | """Enumerate maximum-defect sets by growth through max-defect prefixes  |
| `scripts/verify_pasted_claims.py`      | 253   | 2026-12-17  | 0    | """Checks of three pasted claims. Usage: verify_pasted_claims.py {kap   |
| `scripts/vertex_boundary_lp.py`        | 183   | 2026-11-29  | 0    | """Mixed-integer vertex-boundary lower-bound model for arrangement gra  |
| `src/arrangement.cpp`                  | 814   | 2026-09-19  | 5    | // Connected-pattern catalogue for arrangement-graph boundary candidate |
| `src/audit_anisotropic_top.cpp`        | 76    | 2026-12-17  | 0    | // Restricted-family diagnostic for the first anisotropic max-defect c  |
| `src/audit_frozen_hull.cpp`            | 1090  | 2026-12-17  | 0    | // Exact frozen defect-collision hull of A(k\*R, k) by canonical (restr |
| `src/audit_hull_families.cpp`          | 431   | 2026-12-17  | 0    | // Targeted-family sweep of the frozen defect-collision hull.           |
| `src/audit_orbits.cpp`                 | 165   | 2026-09-19  | 0    | // Burnside regression counts for subset orbits of A(n,k).              |
| `src/cmax_exact.cpp`                   | 344   | 2026-12-16  | 2    | // Exact C_max(K,R): the largest cross-collision count among maximum-d  |
| `src/collision_step_exhaustive.cpp`    | 616   | 2026-12-17  | 2    | // Exhaustive test of the one-step collision increment inequality over  |
| `src/connected_defect_orbits.cpp`      | 89    | 2026-11-26  | 0    | // Orbit-reduced diagnostic for high-defect connected subsets.          |
| `src/d2_pattern_catalogue.cpp`         | 551   | 2026-11-26  | 0    | // Exhaustive distance-two-connected pattern catalogue up to row, coor  |
| `src/defect_spectrum.cpp`              | 171   | 2026-09-19  | 0    | // Exhaustive defect spectrum of connected origin-pinned R-subsets of   |
| `src/diagnose_defect_collision.cpp`    | 394   | 2026-11-26  | 0    | // Exhaustive diagnostic for the defect and collision inequalities.     |
| `src/empirical_gamma_bound.cpp`        | 336   | 2026-11-26  | 0    | // Empirical audit of the L-J-Delta ledger.                             |
| `src/envelope_sweep.cpp`               | 183   | 2026-11-26  | 0    | // Evaluate the affine lower envelope of a d2_pattern_catalogue file.   |
| `src/exact_profile_d2.cpp`             | 158   | 2026-11-26  | 1    | // exact_profile_d2.cpp — minimum boundary among distance-two-connected |
| `src/exact_profile_naive.cpp`          | 250   | 2026-11-26  | 0    | // Exact connected vertex-boundary profile for small arrangement graph  |
| `src/max_defect_exhaustive.cpp`        | 584   | 2026-12-17  | 1    | // Exhaustive search for maximum-defect R-sets in A(n,k), with no       |
| `src/optimal_chain_extract.cpp`        | 196   | 2026-12-16  | 0    | // Extract actual nested chains of optimal down-sets (cell-by-cell) fo  |
| `src/pattern_catalogue.cpp`            | 211   | 2026-11-26  | 2    | // pattern_catalogue.cpp — catalogue of connected R-vertex patterns in  |
| `src/plane_partition_chain.cpp`        | 68    | 2026-12-17  | 0    | // Is there a CHAIN of optimal K=3 down-sets? I.e. optimal plane part   |
| `src/plane_partition_defect.cpp`       | 34    | 2026-12-17  | 1    | // Exact max defect F_3(R) = 3R - min sum_p                             |
| `src/plane_partition_enumerator.hpp`   | 70    | 2026-12-17  | 0    | // Shared enumerator for plane partitions (down-sets of N^3) of size <  |
| `src/predict.cpp`                      | 731   | 2026-12-08  | 7    | // Hamming Ball Predictor for Arrangement Graph Extraconnectivity       |
| `src/profile_dp_order.cpp`             | 112   | 2026-11-26  | 0    | // Greedy fiber ordering for arrangement-graph frontier measurement.    |
| `src/profile_dp_slice.cpp`             | 217   | 2026-09-19  | 0    | // Exact slice-transfer prototype for A(n,k).                           |
| `src/profile_dp_subset.cpp`            | 726   | 2026-09-18  | 0    | // Exact fiber-profile DP prototype for arrangement-graph isoperimetry  |
| `src/profile_dp_window.cpp`            | 459   | 2026-11-26  | 0    | // Exact unified-envelope transfer prototype.                           |
| `src/root_state_validator.cpp`         | 722   | 2026-11-25  | 0    | // Exact incremental root/fiber state validator for small arrangement   |
| `src/split_sweep.cpp`                  | 152   | 2026-11-26  | 0    | // Enumerate integer-partition lower bounds for unrestricted profiles.  |

### E. Infrastructure and misc

| file                                        | lines | last commit | refs | first comment                                                           |
| ------------------------------------------- | ----- | ----------- | ---- | ----------------------------------------------------------------------- |
| `scripts/axiom_sweep.sh`                    | 28    | 2026-12-16  | 0    | # Print every theorem in Arrangement/Claims.lean that depends on anyth  |
| `scripts/best-fit-curve.wls`                | 56    | 2026-04-24  | 0    |                                                                         |
| `scripts/carry_decomposition_check.py`      | 103   | 2026-09-16  | 1    | """Decompose the arithmetic gap dC+m\*dE against Lc, unfilled slots, an |
| `scripts/coverage_avoidance.py`             | 401   | 2026-09-16  | 1    | """Coverage-avoidance whiteboard rig (merged).                          |
| `scripts/cross_collision_bound.py`          | 347   | 2026-09-16  | 1    | """Test the split-and-recombine cross-collision bound.                  |
| `scripts/data/o3_dual_certificates.json`    | 1693  | 2026-12-14  | 0    |                                                                         |
| `scripts/degree_augmented_dp.py`            | 31    | 2026-12-17  | 1    | """Compatibility wrapper for the degree-augmented slice DP.             |
| `scripts/fold_model.cpp`                    | 573   | 2026-12-17  | 1    | // Folded down-set model for the arrangement-graph vertex profile.      |
| `scripts/gen_complexity_curves.py`          | 136   | 2026-12-17  | 1    | """Generate complexity-curves.pdf.                                      |
| `scripts/gen_delange_figure.py`             | 66    | 2026-09-16  | 1    |                                                                         |
| `scripts/generate_hamming_profile_table.py` | 112   | 2026-09-19  | 1    | """Generate the per-cell table of currently computed exact profiles.    |
| `scripts/gen_svg.wls`                       | 40    | 2026-04-24  | 0    |                                                                         |
| `scripts/lib.py`                            | 210   | 2026-09-16  | 0    | """Shared helpers for the finite arrangement-graph experiments."""      |
| `scripts/make-help.awk`                     | 63    | 2026-11-26  | 1    |                                                                         |
| `scripts/render_assets.py`                  | 95    | 2026-09-16  | 1    | """Render generated Graphviz DOT assets to bitmap files."""             |
| `scripts/run_logged.sh`                     | 35    | 2026-12-17  | 2    | # Run a command and persist its transient combined output under .tmp/l  |
| `scripts/slice_cross_collision.py`          | 73    | 2026-09-16  | 1    | """Restricted cross-collision test: A=Q_i, B=Q_j, i != j, for a fixed   |
| `scripts/star_fiber_collision.py`           | 233   | 2026-09-16  | 1    | """Test the CORRECT dimension-dependent load bound, derived from the p  |
| `scripts/verify_crosstop.py`                | 199   | 2026-09-16  | 1    | """Exhaustive verification of every lemma in the CrossTop decompositio  |
| `scripts/verify_gf_identities.py`           | 268   | 2026-09-16  | 1    | # This is a finite, top-level verification transcript. The deliberate   |
| `scripts/verify_o3_exact_duals.py`          | 334   | 2026-12-17  | 1    | """Generate and exactly verify rational dual certificates for the O3 L  |
| `scripts/verify_split_identities.py`        | 174   | 2026-09-16  | 1    | """Check exact split accounting on bounded pools; finite checks are no  |
| `src/cube_order_check.cpp`                  | 112   | 2026-12-17  | 1    | // Generate initial segments of the Lev-Rudnev cube order on N_0^K dir  |
| `src/cube_order_slices_check.cpp`           | 116   | 2026-12-17  | 1    | // For prefixes I_K(R) of the cube order, slice along coordinate p and  |
| `src/arr.cpp`             | 501   | uncommitted | 1    | // Cheap rerunnable probes for the finite-alphabet program.             |
| `src/greedy_cap_check.cpp`                  | 79    | 2026-12-17  | 1    | // Is the greedy partition (c,...,c, r mod c) optimal for min sum       |
| `src/hb_conjecture_check.cpp`               | 232   | 2026-12-17  | 1    | // Falsification test for the general (n,k) extra-connectivity candida  |
| `src/lev_rudnev_arith_check.cpp`            | 129   | 2026-12-17  | 1    | // Arithmetic checks for the Lev-Rudnev theory (Discrete Compute Geom   |
| `src/merge_frontier_chunks.cpp`             | 130   | 2026-11-26  | 1    | #include "bfs_utils.hpp"                                                |
| `src/min_unique_roots.cpp`                  | 136   | 2026-12-17  | 1    | // Enumerate connected R-sets of A(n,k) containing the fixed vertex (0  |
| `src/P2_check.cpp`                          | 159   | 2026-12-16  | 1    | // P2(N,I,H,D,x): sigma*N(H*I + D + x) <= I + H*sigma*{N-1}(I) + sigma  |
| `src/P_region_check.cpp`                    | 114   | 2026-12-17  | 1    | // Arithmetic statement P(N,I,H,D): sigma*N(H*I + D) <= I + H*sigma*{   |
| `src/profile_telescope_milp.cpp`            | 1291  | 2026-11-25  | 1    | // Bounded CP-SAT feasibility probe for a coordinate-state telescope.   |
| `src/slab_normal_form.cpp`                  | 149   | 2026-12-16  | 1    | // Explore Lev-Rudnev Section 5 on slab lists (arithmetic form).        |
| `src/slice_defect_recursion.cpp`            | 57    | 2026-12-17  | 1    | // Slice recursion for the maximum defect F_K(R) = max (R\*K - sum_uniq |
| `src/step3_check.cpp`                       | 138   | 2026-12-17  | 1    | // Section 5 / Step 3 in arithmetic form. For a slab list L (sorted, m  |
| `src/uniform_slope_search.cpp`              | 168   | 2026-12-16  | 1    | // Local search for counterexamples to a K-uniform slope inequality     |
| `src/unit_removal_check.cpp`                | 120   | 2026-12-16  | 1    | // Test of an induction-on-R route to Lev-Rudnev Thm 2.4 (defect form)  |
| `src/universal_lower_bound.cpp`             | 318   | 2026-09-12  | 1    | // Exhaustive, all-subsets checker for UniversalLowerBound.             |

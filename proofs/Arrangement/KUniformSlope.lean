import Arrangement.KUniformDeficit
import Arrangement.FractureArith

/-!
# K-uniform slope estimates: first formal steps

This file starts the formalization of Sections 1--4 of
`docs/k-uniform-slope.md` on top of `Arrangement.KUniformDeficit`.
-/

namespace Arrangement

open Finset Classical

noncomputable section

/-! ## Rotation invariance and slice comparison of the starred deficit -/

/-- The starred deficit is invariant under a permutation of coordinates. -/
theorem starDefect_perm {n k : ℕ} (e : Fin k ≃ Fin k)
    (S : Finset (ArrVertex n k)) :
    starDefect (S.map (permEmb e)) = starDefect S := by
  unfold starDefect Claims.PaperLevel.defect
  have hcard : (S.map (permEmb e)).card = S.card := by simp
  have hU : sum_unique_roots (S.map (permEmb e)) = sum_unique_roots S :=
    sum_unique_roots_perm e S
  rw [hcard, hU]

/-- The starred deficit of a coordinate rotation agrees with that of the set. -/
theorem starDefect_rotToLast {n K : ℕ} (q : Fin (K + 1))
    (S : Finset (ArrVertex n (K + 1))) :
    starDefect (rotToLast q S) = starDefect S := by
  unfold rotToLast
  exact starDefect_perm _ S

/-- The starred slice delta is at most the starred deficit of the whole set. -/
theorem starDeltaLast_le_starDefect {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) :
    starDeltaLast S ≤ starDefect S := by
  rw [starDefect_last_decomposition S]
  exact Nat.le_add_right _ _

/-- Every slice has starred deficit at most that of the whole set. -/
theorem starDefect_slice_le {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (s : Fin n) :
    starDefect (sliceAt S s) ≤ starDefect S := by
  rw [starDefect_last_decomposition S]
  have hle := Finset.single_le_sum
    (f := fun t : Fin n => starDefect (sliceAt S t))
    (fun t _ => Nat.zero_le _) (Finset.mem_univ s)
  omega

/-! ## The arithmetic core of the non-drop case in Lemma 4 -/

/-- If a positive slice lies in the same `clog` band as the whole set and is
strictly smaller, then the starred slice delta is at least one. -/
lemma starDeltaLast_ge_one_of_same_clog {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (s : Fin n)
    (hpos : 0 < (sliceAt S s).card)
    (hlt : (sliceAt S s).card < S.card)
    (hclog : Nat.clog 2 (sliceAt S s).card = Nat.clog 2 S.card) :
    1 ≤ starDeltaLast S := by
  classical
  set x := (sliceAt S s).card with hx
  set N := S.card with hN
  set d := Nat.clog 2 N with hd
  have hd_eq : Nat.clog 2 x = d := hclog
  have hN1 : 1 < N := by omega
  have hdpos : 0 < d := by
    dsimp [d]
    exact Nat.clog_pos (by norm_num) hN1
  have hx2 : 2 ≤ x := by
    by_contra hxlt2
    apply absurd (show Nat.clog 2 x = 0 by
      have : x ≤ 1 := by omega
      exact Nat.clog_of_right_le_one this 2) ?_
    dsimp [d] at hdpos
    omega
  set T := 2 ^ (d - 1) with hT
  have hdsub : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
  have hTpow : 2 * T = 2 ^ d := by
    dsimp [T]
    conv_rhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have hTltN : T < N := by
    have hpow := Nat.pow_lt_of_lt_clog (b := 2) (x := N) (y := d - 1)
    have : d - 1 < Nat.clog 2 N := by omega
    have := hpow this
    simpa [T] using this
  have hNle : N ≤ 2 ^ d := by
    dsimp [d]
    exact Nat.le_pow_clog (by norm_num) N
  have hTltx : T < x := by
    have hpow := Nat.pow_lt_of_lt_clog (b := 2) (x := x) (y := d - 1)
    have : d - 1 < Nat.clog 2 x := by omega
    have := hpow this
    simpa [T] using this
  have hxle : x ≤ 2 ^ d := by
    rw [← hd_eq]
    exact Nat.le_pow_clog (by norm_num) x
  have hNle2T : N ≤ 2 * T := by omega
  have hxle2T : x ≤ 2 * T := by omega
  set r := N - T with hr
  set x0 := x - T with hx0
  have hN_eq : N = T + r := by omega
  have hx_eq : x = T + x0 := by omega
  have hr_le : r ≤ T := by omega
  have hx0_le : x0 ≤ T := by omega
  have hr_pos : 1 ≤ r := by omega
  have hx0_pos : 1 ≤ x0 := by omega
  have hx0_lt_r : x0 < r := by omega
  set y := r - x0 with hy
  have hy_pos : 1 ≤ y := by omega
  have hN_minus_x : N - x = y := by omega
  -- exact F2 expansions
  have hEN : E_seq N = E_seq T + E_seq r + r := by
    rw [hN_eq]
    simpa [T] using E_two_pow_add' (d - 1) r hr_le
  have hEx : E_seq x = E_seq T + E_seq x0 + x0 := by
    rw [hx_eq]
    simpa [T] using E_two_pow_add' (d - 1) x0 hx0_le
  have hEr : E_seq r ≥ E_seq x0 + E_seq y + 1 := by
    have hF := E_add_min_le x0 y
    have hxy : x0 + y = r := by omega
    rw [hxy] at hF
    have hmin : 1 ≤ min x0 y := by omega
    omega
  -- bound sum of E over other slices by E(y)
  let Tset := (Finset.univ : Finset (Fin n)).erase s
  let w : Fin n → ℕ := fun t => (sliceAt S t).card
  have hwle : ∀ t ∈ Tset, w t ≤ y := by
    intro t ht
    have hts : t ≠ s := (Finset.mem_erase.mp ht).1
    have hsum_all : ∑ u : Fin n, w u = N := sum_card_sliceAt S
    have hterm_nonneg : ∀ u : Fin n, 0 ≤ w u := fun _ => Nat.zero_le _
    have hsum_erase : ∑ u ∈ Tset, w u = N - x := by
      have h := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) w
        (Finset.mem_univ s)
      dsimp [Tset]
      rw [hsum_all] at h
      have hsx : w s = x := by simp [w, hx]
      omega
    have hsingle : w t ≤ ∑ u ∈ Tset, w u :=
      Finset.single_le_sum (fun u _ => hterm_nonneg u) ht
    omega
  have hsumT : ∑ t ∈ Tset, w t = y := by
    have h := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) w
      (Finset.mem_univ s)
    rw [sum_card_sliceAt S] at h
    have hsx : w s = x := by simp [w, hx]
    dsimp [Tset]
    omega
  have hEother : ∑ t ∈ Tset, E_seq (w t) ≤ E_seq y := by
    have h := E_seq_finset_sum_le Tset w y hwle
    rw [hsumT] at h
    omega
  -- full slice E-sum
  have hEsum_all : ∑ t : Fin n, E_seq (sliceAt S t).card =
      E_seq x + ∑ t ∈ Tset, E_seq (w t) := by
    have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin n)))
      (f := fun t => E_seq (sliceAt S t).card) (Finset.mem_univ s)
    have hxw : E_seq (sliceAt S s).card = E_seq x := rfl
    rw [← hsplit, hxw]
  -- pool size at least x
  have hPx : x ≤ (projectionPool S).card := card_sliceAt_le_pool S s
  rw [starDeltaLast_eq]
  change 1 ≤ (projectionPool S).card + E_seq N -
    (N + ∑ t : Fin n, E_seq (sliceAt S t).card)
  have hsumE_le : ∑ t : Fin n, E_seq (sliceAt S t).card ≤
      E_seq x + E_seq y := by
    rw [hEsum_all]
    omega
  have hkey : N + (∑ t : Fin n, E_seq (sliceAt S t).card) + 1 ≤
      (projectionPool S).card + E_seq N := by
    omega
  omega
/-! ## Counting slice boundary in the projection pool -/

/-- Vertices of `P` adjacent to `q`. -/
def neighborsIn {n k : ℕ} (P : Finset (ArrVertex n k)) (q : ArrVertex n k) :
    Finset (ArrVertex n k) :=
  P.filter (fun w => arr_adjacent q w)

/-- Maximum degree of a finite set in its induced adjacency graph. -/
def maxDegree {n k : ℕ} (P : Finset (ArrVertex n k)) : ℕ :=
  P.sup (fun q => (neighborsIn P q).card)

lemma neighborsIn_card_le_maxDegree {n k : ℕ} (P : Finset (ArrVertex n k))
    (q : ArrVertex n k) (hq : q ∈ P) :
    (neighborsIn P q).card ≤ maxDegree P := by
  unfold maxDegree
  exact Finset.le_sup (f := fun q => (neighborsIn P q).card) hq

/-- A boundary point of a slice inside `P` is adjacent to a point of the slice,
and therefore lies in the union of the `P`-neighbourhoods of the slice. -/
lemma sliceBoundary_inter_pool_card_le {n k : ℕ} (s : Fin n)
    (Q : Finset (ArrVertex n k)) (P : Finset (ArrVertex n k)) (hQ : Q ⊆ P) :
    (sliceBoundary s Q ∩ P).card ≤ Q.card * maxDegree P := by
  classical
  let U : Finset (ArrVertex n k) := Q.biUnion (fun q => neighborsIn P q)
  have hsub : sliceBoundary s Q ∩ P ⊆ U := by
    intro w hw
    rw [Finset.mem_inter] at hw
    obtain ⟨hwB, hwP⟩ := hw
    obtain ⟨-, -, q, hqQ, hadj⟩ := mem_sliceBoundary_iff.mp hwB
    rw [Finset.mem_biUnion]
    refine ⟨q, hqQ, ?_⟩
    simp only [neighborsIn, Finset.mem_filter]
    exact ⟨hwP, hadj⟩
  calc (sliceBoundary s Q ∩ P).card ≤ U.card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Q, (neighborsIn P q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, maxDegree P :=
        Finset.sum_le_sum (fun q hq => neighborsIn_card_le_maxDegree P q (hQ hq))
    _ = Q.card * maxDegree P := by
        rw [Finset.sum_const, smul_eq_mul]

/-- The part of a slice boundary lying in the projection pool is contained in
the complement of the slice in that pool. -/
lemma sliceBoundary_inter_pool_card_le_sub {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card ≤
      (projectionPool S).card - (sliceAt S s).card := by
  have hQsub : sliceAt S s ⊆ projectionPool S := sliceAt_subset_pool S s
  have hsub : sliceBoundary s (sliceAt S s) ∩ projectionPool S ⊆
      projectionPool S \ sliceAt S s := by
    intro w hw
    rw [Finset.mem_inter] at hw
    rw [Finset.mem_sdiff]
    exact ⟨hw.2, (mem_sliceBoundary_iff.mp hw.1).2.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hQsub] at hcard
  exact hcard

/-! ## Proposition 5: the slice-boundary bound -/

/-- **Proposition 5 (weighted form).** If the maximum degree of the projection
pool is at most `2 ceillog₂ R + 6 D*(S)`, then the total slice boundary in the
last coordinate is at most `R + (1 + 2 ceillog₂ R + 6 D*(S)) δ*`. -/
theorem sliceBoundary_sum_le_of_maxDegree_le {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card)
    (hM : maxDegree (projectionPool S) ≤
      2 * Nat.clog 2 S.card + 6 * starDefect S) :
    (∑ s : Fin n,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) ≤
      S.card + (1 + 2 * Nat.clog 2 S.card + 6 * starDefect S) *
        starDeltaLast S := by
  classical
  let A := activeSlices S
  let B : Fin n → ℕ := fun s =>
    (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card
  let a : Fin n → ℕ := fun s => (sliceAt S s).card
  let P := (projectionPool S).card
  let R := S.card
  let t := starDeltaLast S
  let M := maxDegree (projectionPool S)
  obtain ⟨D, hDA, hDsum, hbP⟩ := starMergeLast S hS
  -- inactive slices have empty boundary
  have hBzero : ∀ s : Fin n, s ∉ A → B s = 0 := by
    intro s hs
    have hc : (sliceAt S s).card = 0 := by
      have hs' := hs
      simp only [A, mem_activeSlices, not_lt] at hs'
      exact Nat.le_zero.mp hs'
    have h0 : sliceAt S s = ∅ := Finset.card_eq_zero.mp hc
    simp [B, sliceBoundary, h0]
  have hBsum_active : ∑ s ∈ A, B s = ∑ s : Fin n, B s := by
    refine Finset.sum_subset (Finset.subset_univ A) ?_
    intro s _ hs
    exact hBzero s hs
  -- split active slices into D and its complement
  have hsplitB : ∑ s ∈ A, B s = ∑ s ∈ D, B s + ∑ s ∈ A \ D, B s := by
    have h := Finset.sum_sdiff (s₁ := D) (s₂ := A) (f := B) hDA
    omega
  -- bound the D part by M * sum_D a
  have hB_D : ∑ s ∈ D, B s ≤ M * ∑ s ∈ D, a s := by
    have hterm : ∀ s ∈ D, B s ≤ a s * M := by
      intro s hs
      have hQsub : sliceAt S s ⊆ projectionPool S := sliceAt_subset_pool S s
      have h := sliceBoundary_inter_pool_card_le s (sliceAt S s)
        (projectionPool S) hQsub
      simpa [B, a, M] using h
    calc ∑ s ∈ D, B s ≤ ∑ s ∈ D, a s * M := Finset.sum_le_sum hterm
      _ = (∑ s ∈ D, a s) * M := by rw [Finset.sum_mul]
      _ = M * ∑ s ∈ D, a s := Nat.mul_comm _ _
  -- bound the complement part
  have hB_notD : ∑ s ∈ A \ D, B s ≤ R + (∑ s ∈ D, a s) := by
    have hterm : ∀ s ∈ A \ D, B s ≤ P - a s := by
      intro s _
      exact sliceBoundary_inter_pool_card_le_sub S s
    have hsum_le : ∑ s ∈ A \ D, B s ≤ ∑ s ∈ A \ D, (P - a s) :=
      Finset.sum_le_sum hterm
    have haleP : ∀ s ∈ A \ D, a s ≤ P := by
      intro s _; exact slice_card_le_pool S s
    have hsum_sub : ∑ s ∈ A \ D, (P - a s) =
        (A \ D).card * P - ∑ s ∈ A \ D, a s := by
      rw [Finset.sum_tsub_distrib _ haleP]
      rw [Finset.sum_const, smul_eq_mul]
    have hcard_sdiff : (A \ D).card = A.card - D.card := Finset.card_sdiff_of_subset hDA
    have hweight_sdiff : ∑ s ∈ A \ D, a s = R - ∑ s ∈ D, a s := by
      have hsd := Finset.sum_sdiff (s₁ := D) (s₂ := A) (f := a) hDA
      have hA : ∑ s ∈ A, a s = R := by
        dsimp [A, a, R]
        exact sum_slice_active S
      omega
    have hsum_le' : ∑ s ∈ A \ D, B s ≤
        (A.card - D.card) * P - (R - ∑ s ∈ D, a s) := by
      have hsum_le'' : ∑ s ∈ A \ D, B s ≤
          (A \ D).card * P - ∑ s ∈ A \ D, a s := by
        simpa [hsum_sub] using hsum_le
      simpa [hcard_sdiff, hweight_sdiff] using hsum_le''
    have hprod_lt : (A.card - D.card) * P < 2 * R := by
      simpa [A, P, R] using hbP
    have hprod_le : (A.card - D.card) * P ≤ 2 * R - 1 := by omega
    have hsumDle : ∑ s ∈ D, a s ≤ R := by
      have hA : ∑ s ∈ A, a s = R := by
        dsimp [A, a, R]
        exact sum_slice_active S
      rw [← hA]
      exact Finset.sum_le_sum_of_subset_of_nonneg hDA (fun _ _ _ => Nat.zero_le _)
    have hRsub : (A.card - D.card) * P - (R - ∑ s ∈ D, a s) ≤
        R + ∑ s ∈ D, a s := by omega
    exact hsum_le'.trans hRsub
  -- assemble
  have hsumB : ∑ s : Fin n, B s ≤ R + (M + 1) * t := by
    have hMterm : M * (∑ s ∈ D, a s) ≤ M * t :=
      Nat.mul_le_mul_left M hDsum
    calc ∑ s : Fin n, B s = ∑ s ∈ A, B s := hBsum_active.symm
      _ = ∑ s ∈ D, B s + ∑ s ∈ A \ D, B s := hsplitB
      _ ≤ M * (∑ s ∈ D, a s) + (R + ∑ s ∈ D, a s) :=
          Nat.add_le_add hB_D hB_notD
      _ ≤ R + (M + 1) * t := by
          have hsumDle : ∑ s ∈ D, a s ≤ t := hDsum
          have h2 : (M + 1) * (∑ s ∈ D, a s) ≤ (M + 1) * t :=
            Nat.mul_le_mul_left (M + 1) hDsum
          have hlin : M * (∑ s ∈ D, a s) + (R + ∑ s ∈ D, a s) =
              R + (M + 1) * (∑ s ∈ D, a s) := by ring
          omega
  have hMt : M + 1 ≤ 1 + 2 * Nat.clog 2 S.card + 6 * starDefect S := by
    have := hM
    omega
  calc ∑ s : Fin n,
      (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card = ∑ s : Fin n, B s := rfl
    _ ≤ R + (M + 1) * t := hsumB
    _ ≤ S.card + (1 + 2 * Nat.clog 2 S.card + 6 * starDefect S) *
          starDeltaLast S := by
        have hmul := Nat.mul_le_mul_right t hMt
        dsimp [M, t, R] at hmul ⊢
        omega

/-! ## Degree splitting by the last-coordinate slices -/

lemma permEmb_arr_adjacent_iff {n k : ℕ} (e : Fin k ≃ Fin k)
    (u v : ArrVertex n k) :
    arr_adjacent (permEmb e u) (permEmb e v) ↔ arr_adjacent u v := by
  classical
  unfold arr_adjacent
  have h : (Finset.univ.filter (fun r : Fin k => u.1 r ≠ v.1 r)) =
      (Finset.univ.filter (fun r : Fin k =>
        (permEmb e u).1 r ≠ (permEmb e v).1 r)).map e.toEmbedding := by
    ext r
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · intro hne
      refine ⟨e.symm r, ?_, e.apply_symm_apply r⟩
      change u.1 (e (e.symm r)) ≠ v.1 (e (e.symm r))
      rwa [e.apply_symm_apply]
    · rintro ⟨a, ha, rfl⟩
      exact ha
  rw [h, Finset.card_map]

/-- Degree of a vertex in the induced graph on `P`. -/
def degreeIn {n k : ℕ} (P : Finset (ArrVertex n k)) (z : ArrVertex n k) : ℕ :=
  (neighborsIn P z).card

lemma degreeIn_le_maxDegree {n k : ℕ} (P : Finset (ArrVertex n k))
    (z : ArrVertex n k) (hz : z ∈ P) :
    degreeIn P z ≤ maxDegree P := by
  unfold degreeIn maxDegree
  exact Finset.le_sup (f := fun q => (neighborsIn P q).card) hz

lemma degreeIn_rotToLast {n K : ℕ} (q : Fin (K + 1))
    (P : Finset (ArrVertex n (K + 1))) (z : ArrVertex n (K + 1)) :
    degreeIn (rotToLast q P)
        (permEmb (Equiv.swap (Fin.last K) q) z) =
      degreeIn P z := by
  classical
  unfold degreeIn neighborsIn rotToLast
  let e : Fin (K + 1) ≃ Fin (K + 1) := Equiv.swap (Fin.last K) q
  have hcard : (P.map (permEmb e)).filter
      (fun w => arr_adjacent (permEmb e z) w) =
      ((P.filter (fun w => arr_adjacent z w)).map (permEmb e)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hadj⟩
      exact ⟨v, ⟨hv, (permEmb_arr_adjacent_iff e z v).mp hadj⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hadj⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, (permEmb_arr_adjacent_iff e z v).mpr hadj⟩
  rw [hcard, Finset.card_map]

/-- Slices containing the projection of a vertex. -/
def lineSlices {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (q : ArrVertex n K) : Finset (Fin n) :=
  Finset.univ.filter (fun s => q ∈ sliceAt S s)

/-- Splitting the degree of a vertex between its own last-coordinate slice and
the line in the last coordinate. -/
lemma degreeIn_last_split {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (z : ArrVertex n (K + 1)) (hz : z ∈ S) :
    degreeIn S z =
      degreeIn (sliceAt S (lastSym z)) (projLast z) +
        ((lineSlices S (projLast z)).card - 1) := by
  classical
  let N := neighborsIn S z
  let s := lastSym z
  let q := projLast z
  let L := lineSlices S q
  have hqs : q ∈ sliceAt S s := mem_sliceAt.mpr ⟨z, hz, rfl, rfl⟩
  have hsL : s ∈ L := by
    rw [show L = lineSlices S q from rfl, lineSlices, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hqs⟩
  let Nsame := N.filter (fun w => lastSym w = s)
  let Nother := N.filter (fun w => lastSym w ≠ s)
  have hNmem : ∀ w, w ∈ N ↔ w ∈ S ∧ arr_adjacent z w := by
    intro w; simp [N, neighborsIn]
  have hNsamem : ∀ w, w ∈ Nsame ↔
      (w ∈ S ∧ arr_adjacent z w) ∧ lastSym w = s := by
    intro w
    rw [show Nsame = N.filter (fun w => lastSym w = s) from rfl,
      Finset.mem_filter, hNmem w]
  have hNothm : ∀ w, w ∈ Nother ↔
      (w ∈ S ∧ arr_adjacent z w) ∧ lastSym w ≠ s := by
    intro w
    rw [show Nother = N.filter (fun w => lastSym w ≠ s) from rfl,
      Finset.mem_filter, hNmem w]
  have hNcard : N.card = Nsame.card + Nother.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := N) (p := fun w => lastSym w = s)
    simpa [Nsame, Nother] using h.symm
  have hsame : Nsame.card = degreeIn (sliceAt S s) q := by
    unfold degreeIn neighborsIn
    let Q := sliceAt S s
    have himg : Nsame.image projLast = Q.filter (fun y => arr_adjacent q y) := by
      ext y
      constructor
      · intro hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨⟨hwS, hadj⟩, hwlast⟩ := (hNsamem w).mp hw
        rw [Finset.mem_filter]
        refine ⟨mem_sliceAt.mpr ⟨w, hwS, hwlast, rfl⟩, ?_⟩
        have hzlast : lastSym z = lastSym w := by rw [hwlast]
        exact arr_adjacent_projLast_of_lastSym_eq hzlast hadj
      · intro hy
        rw [Finset.mem_filter] at hy
        obtain ⟨hyQ, hadjqy⟩ := hy
        obtain ⟨w, hwS, hwlast, hproj⟩ := mem_sliceAt.mp hyQ
        let hqavoid : Avoids s q := avoids_lastSym_projLast z
        let hwavoid : Avoids s (projLast w) := by
          rw [hproj]
          exact sliceAt_avoids S s hyQ
        have hz_eq : z = appendLast q s hqavoid := (appendLast_projLast z).symm
        have hw_eq : w = appendLast (projLast w) s hwavoid := by
          apply Subtype.ext
          funext i
          induction i using Fin.lastCases with
          | last =>
              rw [appendLast_lastVal]
              exact hwlast
          | cast j =>
              rw [appendLast_castSucc]
              rfl
        have hadjq : arr_adjacent q (projLast w) := by
          simpa [hproj] using hadjqy
        have hadj : arr_adjacent z w := by
          rw [hz_eq, hw_eq]
          exact arr_adjacent_appendLast hqavoid hwavoid hadjq
        refine Finset.mem_image.mpr ⟨w, ?_, hproj⟩
        exact (hNsamem w).mpr ⟨⟨hwS, hadj⟩, hwlast⟩
    have hinj : Set.InjOn projLast (Nsame : Set (ArrVertex n (K + 1))) := by
      intro x hx y hy hxy
      change x ∈ Nsame at hx
      change y ∈ Nsame at hy
      have hxlast : lastSym x = s := ((hNsamem x).mp hx).2
      have hylast : lastSym y = s := ((hNsamem y).mp hy).2
      exact eq_of_projLast_eq_of_lastSym_eq hxy (hxlast.trans hylast.symm)
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hother : Nother.card = L.card - 1 := by
    let L' := L.erase s
    have hcardL : L'.card = L.card - 1 := Finset.card_erase_of_mem hsL
    rw [← hcardL]
    have himg : Nother.image lastSym = L' := by
      ext t
      constructor
      · intro ht
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨⟨hwS, hadj⟩, hwt⟩ := (hNothm w).mp hw
        have hne : lastSym z ≠ lastSym w := by
          intro h
          exact hwt (by rw [← h])
        have hproj : projLast w = q :=
          (projLast_eq_of_arr_adjacent_of_lastSym_ne hadj hne).symm
        show lastSym w ∈ L.erase s
        rw [Finset.mem_erase]
        refine ⟨hwt, ?_⟩
        show lastSym w ∈ lineSlices S q
        rw [lineSlices, Finset.mem_filter]
        exact ⟨Finset.mem_univ _,
          mem_sliceAt.mpr ⟨w, hwS, rfl, hproj⟩⟩
      · intro ht
        rw [Finset.mem_erase] at ht
        obtain ⟨hts, htL⟩ := ht
        rw [show L = lineSlices S q from rfl, lineSlices, Finset.mem_filter] at htL
        obtain ⟨-, hqslice⟩ := htL
        obtain ⟨w, hwS, hwlast, hwproj⟩ := mem_sliceAt.mp hqslice
        have hprojz : projLast z = projLast w := by
          show q = projLast w
          exact hwproj.symm
        have hne : lastSym z ≠ lastSym w := by
          intro h
          exact hts (by rw [← hwlast]; exact h.symm)
        have hadj : arr_adjacent z w :=
          arr_adjacent_of_projLast_eq_of_lastSym_ne hprojz hne
        have hwNother : w ∈ Nother := (hNothm w).mpr
          ⟨⟨hwS, hadj⟩, by
            intro h
            exact hts (by rw [← hwlast]; exact h)⟩
        exact Finset.mem_image.mpr ⟨w, hwNother, hwlast⟩
    have hinj : Set.InjOn lastSym (Nother : Set (ArrVertex n (K + 1))) := by
      intro x hx y hy hxy
      change x ∈ Nother at hx
      change y ∈ Nother at hy
      obtain ⟨⟨hxS, hxadj⟩, hxlast⟩ := (hNothm x).mp hx
      obtain ⟨⟨hyS, hyadj⟩, hylast⟩ := (hNothm y).mp hy
      have hnex : lastSym z ≠ lastSym x := by
        intro h; exact hxlast h.symm
      have hney : lastSym z ≠ lastSym y := by
        intro h; exact hylast h.symm
      have hprojx : projLast x = q :=
        (projLast_eq_of_arr_adjacent_of_lastSym_ne hxadj hnex).symm
      have hprojy : projLast y = q :=
        (projLast_eq_of_arr_adjacent_of_lastSym_ne hyadj hney).symm
      exact eq_of_projLast_eq_of_lastSym_eq (hprojx.trans hprojy.symm) hxy
    rw [← himg, Finset.card_image_of_injOn hinj]
  calc degreeIn S z = N.card := rfl
    _ = Nsame.card + Nother.card := hNcard
    _ = degreeIn (sliceAt S s) (projLast z) + (L.card - 1) := by
        rw [hsame, hother]
/-! ## Lemma 4: degree against starred deficit -/

lemma lineSlices_subset_active {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (q : ArrVertex n K) :
    lineSlices S q ⊆ activeSlices S := by
  intro s hs
  rw [show lineSlices S q = Finset.univ.filter (fun s => q ∈ sliceAt S s) from rfl,
    Finset.mem_filter] at hs
  obtain ⟨_, hqs⟩ := hs
  rw [mem_activeSlices]
  exact Finset.card_pos.mpr ⟨q, hqs⟩

lemma lineSlices_card_le_active {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (q : ArrVertex n K) :
    (lineSlices S q).card ≤ (activeSlices S).card :=
  Finset.card_le_card (lineSlices_subset_active S q)

/-- **Lemma 4 (degree against starred deficit).** Every degree in the graph
induced by a finite set `P` is at most `2 clog₂ |P| + 6 D*(P)`. -/
theorem maxDegree_le_clog_starDefect {n K : ℕ} (P : Finset (ArrVertex n K)) :
    maxDegree P ≤ 2 * Nat.clog 2 P.card + 6 * starDefect P := by
  induction K with
  | zero =>
      classical
      have hdeg0 : maxDegree P = 0 := by
        unfold maxDegree neighborsIn
        rw [Finset.sup_eq_zero]
        intro q hq
        simp [arr_adjacent]
      rw [hdeg0]
      exact Nat.zero_le _
  | succ K ih =>
      classical
      -- it suffices to bound each vertex degree
      unfold maxDegree
      apply Finset.sup_le
      intro z hz
      by_cases hdeg0 : degreeIn P z = 0
      · unfold degreeIn at hdeg0
        rw [hdeg0]
        exact Nat.zero_le _
      · have hdegpos : 0 < degreeIn P z := Nat.pos_of_ne_zero hdeg0
        unfold degreeIn neighborsIn at hdegpos
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hdegpos
        rw [Finset.mem_filter] at hv
        obtain ⟨hvP, hadjzv⟩ := hv
        -- coordinate where z and v differ
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hadjzv
        let e : Fin (K + 1) ≃ Fin (K + 1) := Equiv.swap (Fin.last K) c
        let S := rotToLast c P
        let z' := permEmb e z
        let v' := permEmb e v
        have hzS : z' ∈ S := by
          dsimp [S, rotToLast, z']
          exact Finset.mem_map_of_mem _ hz
        have hvS : v' ∈ S := by
          dsimp [S, rotToLast, v']
          exact Finset.mem_map_of_mem _ hvP
        have hS_z : S.card = P.card := by simp [S, rotToLast]
        have hadjz'v' : arr_adjacent z' v' :=
          (permEmb_arr_adjacent_iff e z v).mpr hadjzv
        -- z' and v' have different last symbols
        have hlastz : lastSym z' = z.1 c := by
          dsimp [z', e]
          exact lastSym_perm_swap c z
        have hlastv : lastSym v' = v.1 c := by
          dsimp [v', e]
          exact lastSym_perm_swap c v
        have hdiffc : z.1 c ≠ v.1 c := by
          have hcmem : c ∈ Finset.univ.filter (fun p : Fin (K + 1) => z.1 p ≠ v.1 p) := by
            rw [hc]; simp
          exact (Finset.mem_filter.mp hcmem).2
        have hlastne : lastSym z' ≠ lastSym v' := by
          rw [hlastz, hlastv]
          exact hdiffc
        have hproj_eq : projLast z' = projLast v' :=
          projLast_eq_of_arr_adjacent_of_lastSym_ne hadjz'v' hlastne
        let s := lastSym z'
        let q := projLast z'
        let Q := sliceAt S s
        let L := lineSlices S q
        let δ := starDeltaLast S
        have hqQ : q ∈ Q := mem_sliceAt.mpr ⟨z', hzS, rfl, rfl⟩
        have hQpos : 0 < Q.card := Finset.card_pos.mpr ⟨q, hqQ⟩
        have hsL : s ∈ L := by
          rw [show L = lineSlices S q from rfl, lineSlices, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hqQ⟩
        have htL : lastSym v' ∈ L := by
          rw [show L = lineSlices S q from rfl, lineSlices, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          exact mem_sliceAt.mpr ⟨v', hvS, rfl, hproj_eq.symm⟩
        have hL2 : 2 ≤ L.card := by
          have hne : lastSym v' ≠ s := hlastne.symm
          have hpair : ({s, lastSym v'} : Finset (Fin n)) ⊆ L := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact hsL
            · exact htL
          have hpaircard : ({s, lastSym v'} : Finset (Fin n)).card = 2 := by
            exact Finset.card_pair hne.symm
          rw [← hpaircard]
          exact Finset.card_le_card hpair
        -- Q is a proper subset in cardinality
        have hQltS : Q.card < S.card := by
          have hnotmem : v' ∉ S.filter (fun w => lastSym w = s) := by
            rw [Finset.mem_filter]
            rintro ⟨_, hvs⟩
            exact hlastne (by rw [hvs])
          have hssub : S.filter (fun w => lastSym w = s) ⊂ S := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset _ _, ?_⟩
            intro heq
            apply hnotmem
            rw [heq]
            exact hvS
          have hlt := Finset.card_lt_card hssub
          have hQcard : Q.card = (S.filter (fun w => lastSym w = s)).card :=
            card_sliceAt S s
          omega
        have hQltP : Q.card < P.card := by rw [← hS_z]; exact hQltS
        -- line bound
        have hδline : L.card - 1 ≤ 2 + 4 * δ := by
          have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z', hzS⟩
          have hactive := activeSlices_card_le_starDeltaLast S hSpos
          have hLact := lineSlices_card_le_active S q
          have hLle : (lineSlices S q).card ≤ 3 + 4 * starDeltaLast S :=
            le_trans hLact hactive
          have hL2' : 2 ≤ (lineSlices S q).card := hL2
          change (lineSlices S q).card - 1 ≤ 2 + 4 * starDeltaLast S
          omega
        -- slice degree via induction
        have hQdeg : degreeIn Q q ≤ 2 * Nat.clog 2 Q.card + 6 * starDefect Q := by
          have := degreeIn_le_maxDegree Q q hqQ
          exact this.trans (ih Q)
        -- starred decomposition
        have hdecomp0 := starDefect_last_decomposition S
        have hDterm : starDefect Q ≤
            ∑ t : Fin n, starDefect (sliceAt S t) := by
          exact Finset.single_le_sum
            (f := fun t : Fin n => starDefect (sliceAt S t))
            (fun t _ => Nat.zero_le _) (Finset.mem_univ s)
        have hDle : starDefect Q + δ ≤ starDefect P := by
          have hSstar : starDefect S = starDefect P := by
            dsimp [S]
            exact starDefect_rotToLast c P
          dsimp [δ]
          rw [← hSstar]
          omega
        have hsplit := degreeIn_last_split S z' hzS
        have hrotdeg : degreeIn S z' = degreeIn P z := by
          dsimp [S, z']
          exact degreeIn_rotToLast c P z
        have hclog_mono : Nat.clog 2 Q.card ≤ Nat.clog 2 P.card :=
          Nat.clog_mono_right 2 (Nat.le_of_lt hQltP)
        -- two cases for the ceiling-log drop
        by_cases hsame : Nat.clog 2 Q.card = Nat.clog 2 P.card
        · have hδ1 : 1 ≤ δ := by
            apply starDeltaLast_ge_one_of_same_clog S s hQpos hQltS
            simpa [s, q, Q, S, hS_z] using hsame
          have hmain : degreeIn S z' ≤
              2 * Nat.clog 2 P.card + 6 * starDefect P := by
            have h1 : degreeIn S z' = degreeIn Q q + (L.card - 1) := hsplit
            have hDsδ : starDefect Q + δ ≤ starDefect P := hDle
            have hclogS : Nat.clog 2 S.card = Nat.clog 2 P.card := by rw [hS_z]
            omega
          rwa [hrotdeg] at hmain
        · have hclog_lt : Nat.clog 2 Q.card < Nat.clog 2 P.card :=
            lt_of_le_of_ne hclog_mono hsame
          have hmain : degreeIn S z' ≤
              2 * Nat.clog 2 P.card + 6 * starDefect P := by
            have h1 : degreeIn S z' = degreeIn Q q + (L.card - 1) := hsplit
            have hDsδ : starDefect Q + δ ≤ starDefect P := hDle
            omega
          rwa [hrotdeg] at hmain

/-- The pool degree bound in terms of the ambient starred deficit, assuming the
projection-compression inequality `D*(P) ≤ D*(S)`. -/
theorem maxDegree_projectionPool_le_clog {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1)))
    (hcomp : starDefect (projectionPool S) ≤ starDefect S) :
    maxDegree (projectionPool S) ≤
      2 * Nat.clog 2 S.card + 6 * starDefect S := by
  have hdeg := maxDegree_le_clog_starDefect (projectionPool S)
  have hcard := card_pool_le S
  have hclog := Nat.clog_mono_right 2 hcard
  omega

/-- **Proposition 5.** With the compression inequality as input, the total
last-coordinate slice boundary satisfies
`L ≤ R + (1 + 2 clog₂ R + 6 D*(S)) δ*`. -/
theorem sliceBoundary_sum_le {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card)
    (hcomp : starDefect (projectionPool S) ≤ starDefect S) :
    (∑ s : Fin n,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) ≤
      S.card + (1 + 2 * Nat.clog 2 S.card + 6 * starDefect S) *
        starDeltaLast S :=
  sliceBoundary_sum_le_of_maxDegree_le S hS
    (maxDegree_projectionPool_le_clog S hcomp)


end

end Arrangement

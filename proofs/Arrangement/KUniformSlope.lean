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


end

end Arrangement

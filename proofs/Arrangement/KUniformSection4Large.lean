import Arrangement.KUniformSection4Long
import Arrangement.KUniformSlope

/-!
# Section 4: Proposition 10 (large slice boundary)
-/

namespace Arrangement

open Finset Classical

noncomputable section

lemma exists_drop_pos_eq_of_arr_adjacent {n k : ℕ} {u v : ArrVertex n k}
    (h : arr_adjacent u v) :
    ∃ c : Fin k, drop_pos u c = drop_pos v c := by
  classical
  unfold arr_adjacent at h
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
  refine ⟨c, ?_⟩
  funext x
  have hxnot : x.1 ∉ Finset.univ.filter (fun p : Fin k => u.val p ≠ v.val p) := by
    rw [hc]
    simp only [Finset.mem_singleton]
    exact x.2
  rw [Finset.mem_filter] at hxnot
  simp only [Finset.mem_univ, true_and] at hxnot
  simpa [drop_pos] using (not_not.mp hxnot : u.val x.1 = v.val x.1)

/-- Boundary points of `Q` in `P` whose adjacency to `Q` is in direction `c`. -/
def boundaryInDir {n k : ℕ} (P Q : Finset (ArrVertex n k)) (c : Fin k) :
    Finset (ArrVertex n k) :=
  P.filter (fun w => w ∉ Q ∧ ∃ q ∈ Q, drop_pos w c = drop_pos q c ∧ w ≠ q)

lemma boundaryInDir_card_le {n k : ℕ} {P Q : Finset (ArrVertex n k)}
    (hQ : Q ⊆ P) (c : Fin k) :
    (boundaryInDir P Q c).card ≤ unique_roots c Q * (lineMax P c - 1) := by
  classical
  set B := boundaryInDir P Q c
  set roots := Q.image (fun q => drop_pos q c)
  have hmaps : ∀ w ∈ B, drop_pos w c ∈ roots := by
    intro w hw
    dsimp [B, boundaryInDir] at hw
    rw [Finset.mem_filter] at hw
    obtain ⟨q, hq, hdrop, -⟩ := hw.2.2
    exact Finset.mem_image.mpr ⟨q, hq, hdrop.symm⟩
  have hcard := Finset.card_eq_sum_card_fiberwise
    (f := fun w : ArrVertex n k => drop_pos w c) (s := B) (t := roots) hmaps
  have hterm : ∀ r ∈ roots,
      (B.filter (fun w => drop_pos w c = r)).card ≤ lineMax P c - 1 := by
    intro r hr
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hr
    let Pf : Finset (ArrVertex n k) :=
      P.filter (fun w => drop_pos w c = drop_pos q0 c)
    let Qf : Finset (ArrVertex n k) :=
      Q.filter (fun w => drop_pos w c = drop_pos q0 c)
    have hBsub : B.filter (fun w => drop_pos w c = drop_pos q0 c) ⊆ Pf \ Qf := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have hwB : w ∈ boundaryInDir P Q c := hw.1
      dsimp [B] at hw
      rw [boundaryInDir, Finset.mem_filter] at hwB
      rw [Finset.mem_sdiff]
      constructor
      · rw [Finset.mem_filter]
        exact ⟨hwB.1, hw.2⟩
      · intro hwQ
        rw [Finset.mem_filter] at hwQ
        exact hwB.2.1 hwQ.1
    have hQfsubPf : Qf ⊆ Pf := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hQ hw.1, hw.2⟩
    have hle := Finset.card_le_card hBsub
    rw [Finset.card_sdiff_of_subset hQfsubPf] at hle
    have hQfpos : 1 ≤ Qf.card := by
      apply Finset.card_pos.mpr
      exact ⟨q0, Finset.mem_filter.mpr ⟨hq0, rfl⟩⟩
    have hPfpos : 1 ≤ Pf.card := le_trans hQfpos (Finset.card_le_card hQfsubPf)
    have hPf_le : Pf.card ≤ lineMax P c := by
      have hrootP : drop_pos q0 c ∈ P.image (fun v => drop_pos v c) :=
        Finset.mem_image.mpr ⟨q0, hQ hq0, rfl⟩
      have hsup := Finset.le_sup
        (f := fun r => (P.filter (fun w => drop_pos w c = r)).card)
        (s := P.image (fun v => drop_pos v c)) hrootP
      unfold lineMax
      simpa [Pf, lineFiber] using hsup
    have hQf_le_Pf : Qf.card ≤ Pf.card := Finset.card_le_card hQfsubPf
    omega
  calc B.card = ∑ r ∈ roots, (B.filter (fun w => drop_pos w c = r)).card := hcard
    _ ≤ ∑ _r ∈ roots, (lineMax P c - 1) := Finset.sum_le_sum hterm
    _ = roots.card * (lineMax P c - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = unique_roots c Q * (lineMax P c - 1) := rfl

lemma sliceBoundary_inter_pool_card_le_sum_lines {n k : ℕ}
    (s : Fin n) {P Q : Finset (ArrVertex n k)} (hQ : Q ⊆ P) :
    (sliceBoundary s Q ∩ P).card ≤
      ∑ c : Fin k, unique_roots c Q * (lineMax P c - 1) := by
  classical
  let B0 := sliceBoundary s Q ∩ P
  have hsub : B0 ⊆ Finset.univ.biUnion (fun c : Fin k => boundaryInDir P Q c) := by
    intro w hw
    rw [Finset.mem_inter] at hw
    have hB := hw.1
    have hwP := hw.2
    obtain ⟨-, hwQ, q, hqQ, hadj⟩ := mem_sliceBoundary_iff.mp hB
    obtain ⟨c, hdrop⟩ := exists_drop_pos_eq_of_arr_adjacent hadj
    have hne : w ≠ q := fun h => hwQ (h ▸ hqQ)
    rw [Finset.mem_biUnion]
    refine ⟨c, Finset.mem_univ _, ?_⟩
    simp only [boundaryInDir, Finset.mem_filter]
    exact ⟨hwP, hwQ, ⟨q, hqQ, hdrop.symm, hne⟩⟩
  calc B0.card ≤ (Finset.univ.biUnion (fun c : Fin k => boundaryInDir P Q c)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ c : Fin k, (boundaryInDir P Q c).card := Finset.card_biUnion_le
    _ ≤ ∑ c : Fin k, unique_roots c Q * (lineMax P c - 1) :=
        Finset.sum_le_sum (fun c _ => boundaryInDir_card_le hQ c)

lemma sliceBoundary_inter_pool_card_le_M_lambda {n K : ℕ} (hK : 2 ≤ K)
    {P Q : Finset (ArrVertex n K)} (hQ : Q ⊆ P) (hQpos : 1 ≤ Q.card)
    (s : Fin n) :
    (((sliceBoundary s Q ∩ P).card : ℕ) : ℝ) ≤
      ((24 / (K : ℝ)) * (sigma K Q.card : ℝ) + 2 * (deltaDef Q : ℝ)) *
        (∑ c : Fin K, ((lineMax P c - 1 : ℕ) : ℝ)) := by
  classical
  set M : ℝ := (24 / (K : ℝ)) * (sigma K Q.card : ℝ) + 2 * (deltaDef Q : ℝ)
  have hgeo := sliceBoundary_inter_pool_card_le_sum_lines (k := K) s hQ
  have hgeoR : (((sliceBoundary s Q ∩ P).card : ℕ) : ℝ) ≤
      ∑ c : Fin K,
        (unique_roots c Q : ℝ) * ((lineMax P c - 1 : ℕ) : ℝ) := by
    exact_mod_cast hgeo
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hu_le : ∀ c : Fin K, (unique_roots c Q : ℝ) ≤ M := by
    intro c
    have h7 := max_unique_roots_le (n := n) (k := K) hK Q hQpos c
    have h7R : (K : ℝ) * (unique_roots c Q : ℝ) ≤
        24 * (sigma K Q.card : ℝ) + 2 * (K : ℝ) * (deltaDef Q : ℝ) := by
      exact_mod_cast h7
    have hdiv := div_le_div_of_nonneg_right h7R (le_of_lt hKpos)
    have hleft : ((K : ℝ) * (unique_roots c Q : ℝ)) / (K : ℝ) =
        (unique_roots c Q : ℝ) := by field_simp
    have hright : (24 * (sigma K Q.card : ℝ) + 2 * (K : ℝ) * (deltaDef Q : ℝ)) /
        (K : ℝ) = M := by
      dsimp [M]; field_simp
    linarith [hdiv, hleft, hright]
  calc (((sliceBoundary s Q ∩ P).card : ℕ) : ℝ)
      ≤ ∑ c : Fin K, (unique_roots c Q : ℝ) * ((lineMax P c - 1 : ℕ) : ℝ) := hgeoR
    _ ≤ ∑ c : Fin K, M * ((lineMax P c - 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro c _
        exact mul_le_mul_of_nonneg_right (hu_le c) (by positivity)
    _ = M * ∑ c : Fin K, ((lineMax P c - 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]

/-- True-deficit version of the slice-boundary splitting estimate. -/
lemma true_boundary_sum_le_withD {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card) :
    ∃ D : Finset (Fin n),
      D ⊆ activeSlices S ∧
      (∑ s ∈ D, sigma K (sliceAt S s).card) ≤ K * deltaLast S ∧
      (∑ s : Fin n,
          (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) ≤
        S.card + ∑ s ∈ D,
          ((sliceAt S s).card +
            (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) := by
  classical
  obtain ⟨U', D', w', hUD', hun', - , - , - , - , - , hDsub, hcharge',
    - , - , hlast⟩ := trueMergeLast hK S hS
  refine ⟨D', hDsub, hcharge', ?_⟩
  let A := activeSlices S
  let P : ℕ := (projectionPool S).card
  let R := S.card
  let B : Fin n → ℕ := fun s =>
    (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card
  let a : Fin n → ℕ := fun s => (sliceAt S s).card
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
  have hsplitB : ∑ s : Fin n, B s = ∑ s ∈ U', B s + ∑ s ∈ D', B s := by
    calc ∑ s : Fin n, B s = ∑ s ∈ A, B s := hBsum_active.symm
      _ = ∑ s ∈ U' ∪ D', B s := by rw [hun']
      _ = ∑ s ∈ U', B s + ∑ s ∈ D', B s := Finset.sum_union hUD'
  -- bound the surviving part using `P - a s`
  have hBU : ∑ s ∈ U', B s ≤ U'.card * P - ∑ s ∈ U', a s := by
    have hterm : ∀ s ∈ U', B s ≤ P - a s := by
      intro s _
      simpa [B, a, P] using sliceBoundary_inter_pool_card_le_sub S s
    have hle := Finset.sum_le_sum hterm
    have haP : ∀ s ∈ U', a s ≤ P := by
      intro s _; exact card_sliceAt_le_pool S s
    have hsub : ∑ s ∈ U', (P - a s) = ∑ _s ∈ U', P - ∑ s ∈ U', a s :=
      Finset.sum_tsub_distrib _ haP
    rw [hsub] at hle
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hle
  have hUsubA : U' ⊆ A := by
    intro x hx
    dsimp [A]
    rw [← hun']
    exact Finset.mem_union_left _ hx
  have hDsubA : D' ⊆ A := hDsub
  have hsumA : ∑ s ∈ A, a s = R := by
    dsimp [A, a, R]
    exact sum_slice_active S
  have hsum_split : ∑ s ∈ U', a s + ∑ s ∈ D', a s = R := by
    rw [← Finset.sum_union hUD', hun', hsumA]
  have hcard_split : U'.card + D'.card = A.card := by
    rw [← Finset.card_union_of_disjoint hUD', hun']
  have hUcard_eq : U'.card = A.card - D'.card := by
    have hDle : D'.card ≤ A.card := Finset.card_le_card hDsubA
    omega
  have hprod_lt : U'.card * P < 2 * R := by
    have hlast' : (A.card - D'.card) * P < 2 * R := hlast
    rw [← hUcard_eq] at hlast'
    exact hlast'
  have hsumUa_le_UP : ∑ s ∈ U', a s ≤ U'.card * P := by
    calc ∑ s ∈ U', a s ≤ ∑ _s ∈ U', P := by
          apply Finset.sum_le_sum
          intro s _
          exact card_sliceAt_le_pool S s
      _ = U'.card * P := by rw [Finset.sum_const, smul_eq_mul]
  have hBU_le : ∑ s ∈ U', B s ≤ R + ∑ s ∈ D', a s := by
    have hRsub : R - ∑ s ∈ D', a s = ∑ s ∈ U', a s := by omega
    have hUP_le : U'.card * P ≤ 2 * R - 1 := by omega
    have hnat : U'.card * P - ∑ s ∈ U', a s ≤
        (2 * R - 1) - (R - ∑ s ∈ D', a s) := by omega
    have hsquare : (2 * R - 1) - (R - ∑ s ∈ D', a s) ≤ R + ∑ s ∈ D', a s := by
      have hDleR : ∑ s ∈ D', a s ≤ R := by
        rw [← hsumA]
        exact Finset.sum_le_sum_of_subset_of_nonneg hDsubA (fun _ _ _ => Nat.zero_le _)
      omega
    exact hBU.trans (Nat.le_trans hnat hsquare)
  -- combine
  have htotal : ∑ s : Fin n, B s ≤ R + ∑ s ∈ D', (a s + B s) := by
    calc ∑ s : Fin n, B s = ∑ s ∈ U', B s + ∑ s ∈ D', B s := hsplitB
      _ ≤ (R + ∑ s ∈ D', a s) + ∑ s ∈ D', B s :=
          Nat.add_le_add_right hBU_le _
      _ = R + ∑ s ∈ D', (a s + B s) := by
          rw [Finset.sum_add_distrib]
          omega
  simpa [B, a, R] using htotal

lemma deficit_diff_lower {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (s0 : Fin n)
    (hmax : ∀ s : Fin n,
      deltaDef (sliceAt S s) ≤ deltaDef (sliceAt S s0)) :
    (deltaLast S : ℝ) * (deltaDef S : ℝ) +
      (1 / 2 : ℝ) *
        (∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
          (deltaDef (sliceAt S s) : ℝ)) * (deltaDef S : ℝ) ≤
      (deltaDef S : ℝ) ^ 2 -
        ∑ s : Fin n, (deltaDef (sliceAt S s) : ℝ) ^ 2 := by
  classical
  set E : ℕ := deltaDef S with hEdef
  set d : ℕ := deltaLast S with hddef
  set Es : Fin n → ℕ := fun s => deltaDef (sliceAt S s) with hEsdef
  have hdecomp : E = d + ∑ s : Fin n, Es s := by
    dsimp [E, d, Es]
    exact deltaDef_last_decomposition S
  have hE_R : (E : ℝ) = (d : ℝ) + ∑ s : Fin n, (Es s : ℝ) := by
    have hcast := congrArg (fun z : ℕ => (z : ℝ)) hdecomp
    push_cast at hcast
    exact hcast
  have hEs_nonneg : ∀ s : Fin n, 0 ≤ (Es s : ℝ) := fun s => Nat.cast_nonneg _
  have hEs_le_E_nat : ∀ s : Fin n, Es s ≤ E := by
    intro s
    have hsingle := Finset.single_le_sum (f := Es)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    omega
  have hEs_le_E : ∀ s : Fin n, (Es s : ℝ) ≤ (E : ℝ) := by
    intro s
    exact_mod_cast hEs_le_E_nat s
  have htwo_nat : ∀ s : Fin n, s ≠ s0 → 2 * Es s ≤ E := by
    intro s hne
    have hpair_sub : ({s, s0} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_pair_le : ∑ x ∈ ({s, s0} : Finset (Fin n)), Es x ≤
        ∑ x : Fin n, Es x :=
      Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun _ _ _ => Nat.zero_le _)
    have hpair_val : ∑ x ∈ ({s, s0} : Finset (Fin n)), Es x = Es s + Es s0 := by
      rw [Finset.sum_pair hne]
    have hs_le_s0 : Es s ≤ Es s0 := hmax s
    have hsum_le_E : ∑ x : Fin n, Es x ≤ E := by omega
    omega
  have htwoR : ∀ s : Fin n, s ≠ s0 → 2 * (Es s : ℝ) ≤ (E : ℝ) := by
    intro s hne
    exact_mod_cast htwo_nat s hne
  set Ssum : ℝ := ∑ s : Fin n, (Es s : ℝ) with hSsum
  set SumSq : ℝ := ∑ s : Fin n, (Es s : ℝ) ^ 2 with hSumSq
  have hsum_cross : ∑ s : Fin n, (Es s : ℝ) * ((E : ℝ) - (Es s : ℝ)) =
      (E : ℝ) * Ssum - SumSq := by
    calc ∑ s : Fin n, (Es s : ℝ) * ((E : ℝ) - (Es s : ℝ))
        = ∑ s : Fin n, ((E : ℝ) * (Es s : ℝ) - (Es s : ℝ) ^ 2) := by
            apply Finset.sum_congr rfl
            intro s _
            ring
      _ = (∑ s : Fin n, (E : ℝ) * (Es s : ℝ)) - SumSq := by
            rw [Finset.sum_sub_distrib]
      _ = (E : ℝ) * Ssum - SumSq := by
            rw [← Finset.mul_sum]
  have hdiff_eq : (E : ℝ) ^ 2 - SumSq =
      (d : ℝ) * (E : ℝ) +
        ∑ s : Fin n, (Es s : ℝ) * ((E : ℝ) - (Es s : ℝ)) := by
    rw [hsum_cross]
    have hlin : (E : ℝ) = (d : ℝ) + Ssum := by
      simpa [Ssum] using hE_R
    nlinarith
  have hterm_nonneg : ∀ s : Fin n,
      0 ≤ (Es s : ℝ) * ((E : ℝ) - (Es s : ℝ)) := by
    intro s
    exact mul_nonneg (hEs_nonneg s) (by linarith [hEs_le_E s])
  have hdrop : ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
        (Es s : ℝ) * ((E : ℝ) - (Es s : ℝ)) ≤
      ∑ s : Fin n, (Es s : ℝ) * ((E : ℝ) - (Es s : ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact Finset.mem_univ x
    · intro x _ _
      exact hterm_nonneg x
  set e1R : ℝ :=
    ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0, (Es s : ℝ) with he1R
  have hlower_sub : ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
          (Es s : ℝ) * ((E : ℝ) / 2) ≤
      ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
          (Es s : ℝ) * ((E : ℝ) - (Es s : ℝ)) := by
    apply Finset.sum_le_sum
    intro s hs
    have hne : s ≠ s0 := (Finset.mem_erase.mp hs).1
    have h2 := htwoR s hne
    exact mul_le_mul_of_nonneg_left (by linarith) (hEs_nonneg s)
  have hsum_low : ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
      (Es s : ℝ) * ((E : ℝ) / 2) = e1R * ((E : ℝ) / 2) := by
    dsimp [e1R]
    rw [← Finset.sum_mul]
  have hT_ge : (1 / 2 : ℝ) * e1R * (E : ℝ) ≤
      ∑ s : Fin n, (Es s : ℝ) * ((E : ℝ) - (Es s : ℝ)) := by
    have h1 : e1R * ((E : ℝ) / 2) ≤
        ∑ s : Fin n, (Es s : ℝ) * ((E : ℝ) - (Es s : ℝ)) := by
      rw [← hsum_low]
      exact le_trans hlower_sub hdrop
    calc (1 / 2 : ℝ) * e1R * (E : ℝ) = e1R * ((E : ℝ) / 2) := by ring
      _ ≤ ∑ s : Fin n, (Es s : ℝ) * ((E : ℝ) - (Es s : ℝ)) := h1
  have hT_goal : (1 / 2 : ℝ) *
        (∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
          (deltaDef (sliceAt S s) : ℝ)) * (deltaDef S : ℝ) ≤
      ∑ s : Fin n,
        (deltaDef (sliceAt S s) : ℝ) *
          ((deltaDef S : ℝ) - (deltaDef (sliceAt S s) : ℝ)) := by
    simpa [E, d, Es, e1R] using hT_ge
  have hdiff_goal : (deltaDef S : ℝ) ^ 2 -
        ∑ s : Fin n, (deltaDef (sliceAt S s) : ℝ) ^ 2 =
      (deltaLast S : ℝ) * (deltaDef S : ℝ) +
        ∑ s : Fin n,
          (deltaDef (sliceAt S s) : ℝ) *
            ((deltaDef S : ℝ) - (deltaDef (sliceAt S s) : ℝ)) := by
    simpa [E, d, Es, SumSq] using hdiff_eq
  rw [hdiff_goal]
  linarith [hT_goal]

/-- Core boundary estimate for Proposition 10: the true-deficit merging split
plus Lemma 7 and the long-lines bound give
`L ≤ 3 R + 24 (δ + e₁) Λ`. -/
lemma sliceBoundary_sum_le_large {n K : ℕ} (hK : 2 ≤ K)
    (S : Finset (ArrVertex n (K + 1))) (_hS : 1 ≤ S.card)
    (D : Finset (Fin n))
    (hDsubD : D ⊆ activeSlices S)
    (hDcharge : (∑ s ∈ D, sigma K (sliceAt S s).card) ≤ K * deltaLast S)
    (hLbound : (∑ s : Fin n,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) ≤
      S.card + ∑ s ∈ D,
        ((sliceAt S s).card +
          (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card))
    (s0 : Fin n)
    (_hmax : ∀ s : Fin n,
      deltaDef (sliceAt S s) ≤ deltaDef (sliceAt S s0)) :
    (((∑ s : Fin n,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) : ℕ) : ℝ) ≤
      3 * (S.card : ℝ) +
        24 * ((deltaLast S : ℝ) +
          (∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
            (deltaDef (sliceAt S s) : ℝ))) *
          ((∑ c : Fin K, ((lineMax (projectionPool S) c - 1 : ℕ) : ℝ))) := by
  classical
  set R : ℕ := S.card with hRdef
  set δ : ℕ := deltaLast S with hδdef
  set Es : Fin n → ℕ := fun s => deltaDef (sliceAt S s) with hEsdef
  set a : Fin n → ℕ := fun s => (sliceAt S s).card with hadef
  set B : Fin n → ℕ := fun s =>
    (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card with hBdef
  set L : ℕ := ∑ s : Fin n, B s with hLdef
  set e1 : ℝ :=
    ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0, (Es s : ℝ) with he1def
  set Lam : ℝ :=
    (∑ c : Fin K, ((lineMax (projectionPool S) c - 1 : ℕ) : ℝ)) with hLamdef
  have hEs_nonneg : ∀ s : Fin n, 0 ≤ (Es s : ℝ) := fun s => Nat.cast_nonneg _
  have he1_nonneg : 0 ≤ e1 := by
    dsimp [e1]
    exact Finset.sum_nonneg (fun s _ => hEs_nonneg s)
  have hLam_nonneg : 0 ≤ Lam := by
    dsimp [Lam]
    exact Finset.sum_nonneg (fun c _ => by positivity)
  -- split `D` at `s0`
  set Dother : Finset (Fin n) := D.erase s0 with hDotherdef
  have hDother_subD : Dother ⊆ D := Finset.erase_subset s0 D
  have hDother_subActive : Dother ⊆ activeSlices S :=
    fun s hs => hDsubD (hDother_subD hs)
  -- pointwise boundary bound on `D \ {s0}`
  set M : Fin n → ℝ := fun s =>
    (24 / (K : ℝ)) * (sigma K (sliceAt S s).card : ℝ) +
      2 * (Es s : ℝ) with hMdef
  have hB_each : ∀ s ∈ Dother, ((B s : ℕ) : ℝ) ≤ M s * Lam := by
    intro s hs
    have hactive : s ∈ activeSlices S := hDother_subActive hs
    have hQpos : 1 ≤ (sliceAt S s).card := by
      have := (mem_activeSlices.mp hactive)
      omega
    have h := sliceBoundary_inter_pool_card_le_M_lambda (n := n) (K := K) hK
      (P := projectionPool S) (Q := sliceAt S s)
      (sliceAt_subset_pool S s) hQpos s
    have hM_eq : (24 / (K : ℝ)) * (sigma K (sliceAt S s).card : ℝ) +
        2 * (deltaDef (sliceAt S s) : ℝ) = M s := by rfl
    simpa [B, M, hM_eq] using h
  have hsumB_Dother : (∑ s ∈ Dother, (B s : ℝ)) ≤
      24 * ((δ : ℝ) + e1) * Lam := by
    have h1 : (∑ s ∈ Dother, (B s : ℝ)) ≤ (∑ s ∈ Dother, M s) * Lam := by
      calc (∑ s ∈ Dother, (B s : ℝ))
          ≤ ∑ s ∈ Dother, M s * Lam := Finset.sum_le_sum hB_each
        _ = (∑ s ∈ Dother, M s) * Lam := by rw [Finset.sum_mul]
    have hsigmaR : (∑ s ∈ Dother, (sigma K (sliceAt S s).card : ℝ)) ≤
        (K : ℝ) * (deltaLast S : ℝ) := by
      have hnat : (∑ s ∈ Dother, sigma K (sliceAt S s).card) ≤
          K * deltaLast S := by
        have hle : (∑ s ∈ Dother, sigma K (sliceAt S s).card) ≤
            ∑ s ∈ D, sigma K (sliceAt S s).card :=
          Finset.sum_le_sum_of_subset_of_nonneg hDother_subD
            (fun _ _ _ => Nat.zero_le _)
        exact le_trans hle hDcharge
      exact_mod_cast hnat
    have hDother_e1 : (∑ s ∈ Dother, (Es s : ℝ)) ≤ e1 := by
      have hsub_erase : Dother ⊆ (Finset.univ : Finset (Fin n)).erase s0 := by
        intro x hx
        have hx' := hDother_subD hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
        exact (Finset.mem_erase.mp hx).1
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_erase
        (fun _ _ _ => hEs_nonneg _)
    have hsumM_eq : (∑ s ∈ Dother, M s) =
        (24 / (K : ℝ)) * (∑ s ∈ Dother, (sigma K (sliceAt S s).card : ℝ)) +
          2 * (∑ s ∈ Dother, (Es s : ℝ)) := by
      dsimp [M]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hsumM : (∑ s ∈ Dother, M s) ≤ 24 * ((δ : ℝ) + e1) := by
      rw [hsumM_eq]
      have hcoef_nonneg : (0 : ℝ) ≤ 24 / (K : ℝ) := by positivity
      have hsig_part : (24 / (K : ℝ)) *
          (∑ s ∈ Dother, (sigma K (sliceAt S s).card : ℝ)) ≤
          24 * (deltaLast S : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hsigmaR hcoef_nonneg
        have hsimp : (24 / (K : ℝ)) * ((K : ℝ) * (deltaLast S : ℝ)) =
            24 * (deltaLast S : ℝ) := by
          field_simp
        linarith [hmul, hsimp]
      have hdelta_part : 2 * (∑ s ∈ Dother, (Es s : ℝ)) ≤ 2 * e1 :=
        mul_le_mul_of_nonneg_left hDother_e1 (by norm_num)
      have h2e : 2 * e1 ≤ 24 * e1 := by nlinarith [he1_nonneg]
      linarith [hsig_part, hdelta_part, h2e]
    have hsumM24 : (∑ s ∈ Dother, M s) * Lam ≤ 24 * ((δ : ℝ) + e1) * Lam :=
      mul_le_mul_of_nonneg_right hsumM hLam_nonneg
    exact le_trans h1 hsumM24
  -- bound the `s0` term and the remaining `a`-sum
  have hT0_le : (if s0 ∈ D then ((a s0 : ℝ) + (B s0 : ℝ)) else 0) ≤ (R : ℝ) := by
    by_cases hmem : s0 ∈ D
    · have hsub := sliceBoundary_inter_pool_card_le_sub S s0
      have haP := card_sliceAt_le_pool S s0
      have hsum_leP : a s0 + B s0 ≤ (projectionPool S).card := by
        dsimp [a, B]
        omega
      have hpoolR : (projectionPool S).card ≤ R := by
        dsimp [R]
        exact card_pool_le S
      have hcast : ((a s0 + B s0 : ℕ) : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast (le_trans hsum_leP hpoolR)
      push_cast at hcast
      simpa [hmem] using hcast
    · simp [hmem]
  have hDsum_eq : (∑ s ∈ D, ((a s : ℝ) + (B s : ℝ))) =
      (if s0 ∈ D then ((a s0 : ℝ) + (B s0 : ℝ)) else 0) +
        ∑ s ∈ Dother, ((a s : ℝ) + (B s : ℝ)) := by
    by_cases hmem : s0 ∈ D
    · have hsplit := Finset.add_sum_erase (s := D)
        (f := fun s : Fin n => (a s : ℝ) + (B s : ℝ)) hmem
      rw [ite_eq_left hmem]
      have hDother_eq : Dother = D.erase s0 := rfl
      rw [hDother_eq]
      exact hsplit.symm
    · have hDeq : Dother = D := by
        dsimp [Dother]
        ext x
        simp only [Finset.mem_erase]
        constructor
        · intro hx; exact hx.2
        · intro hx
          exact ⟨fun h => hmem (h ▸ hx), hx⟩
      rw [ite_eq_right hmem, zero_add, hDeq]
  have hsum_a_Dother_nat : ∑ s ∈ Dother, a s ≤ R := by
    calc ∑ s ∈ Dother, a s ≤ ∑ s ∈ activeSlices S, a s := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hDother_subActive
          intro _ _ _
          exact Nat.zero_le _
      _ = R := by
          dsimp [a, R]
          exact sum_slice_active S
  have hsum_a_Dother : (∑ s ∈ Dother, (a s : ℝ)) ≤ (R : ℝ) := by
    exact_mod_cast hsum_a_Dother_nat
  have hsum_Dother : (∑ s ∈ Dother, ((a s : ℝ) + (B s : ℝ))) ≤
      (R : ℝ) + 24 * ((δ : ℝ) + e1) * Lam := by
    rw [Finset.sum_add_distrib]
    linarith [hsum_a_Dother, hsumB_Dother]
  have hDsum_le : (∑ s ∈ D, ((a s : ℝ) + (B s : ℝ))) ≤
      2 * (R : ℝ) + 24 * ((δ : ℝ) + e1) * Lam := by
    rw [hDsum_eq]
    linarith [hT0_le, hsum_Dother]
  -- cast the boundary-splitting inequality and combine
  have hLboundR : (L : ℝ) ≤ (R : ℝ) +
      ∑ s ∈ D, ((a s : ℝ) + (B s : ℝ)) := by
    have hLbound' : L ≤ R + ∑ s ∈ D, (a s + B s) := by
      simpa [L, R, a, B] using hLbound
    have hcast : (L : ℝ) ≤ (R : ℝ) + ((∑ s ∈ D, (a s + B s : ℕ)) : ℝ) := by
      exact_mod_cast hLbound'
    have hsum_cast : ((∑ s ∈ D, (a s + B s : ℕ)) : ℝ) =
        ∑ s ∈ D, ((a s : ℝ) + (B s : ℝ)) := by
      push_cast
      rfl
    rw [hsum_cast] at hcast
    exact hcast
  calc (L : ℝ)
      ≤ (R : ℝ) + ∑ s ∈ D, ((a s : ℝ) + (B s : ℝ)) := hLboundR
    _ ≤ (R : ℝ) + (2 * (R : ℝ) + 24 * ((δ : ℝ) + e1) * Lam) := by
        linarith [hDsum_le]
    _ = 3 * (S.card : ℝ) + 24 * ((deltaLast S : ℝ) + e1) *
          (∑ c : Fin K, ((lineMax (projectionPool S) c - 1 : ℕ) : ℝ)) := by
        dsimp [R, δ, e1, Lam]
        ring

/-- **Proposition 10 (large slice boundary).**  For `K ≥ 2`
(total dimension `K+1`), `R > 2^(K+1)` and `y_q ≥ R/8`, the last-coordinate
slice boundary is bounded by `2115 R + 4224 (Δ(S)^2 - ∑ Δ(Q_s)^2)`. -/
theorem large_slice_bound {n K : ℕ} (hK : 2 ≤ K)
    (S : Finset (ArrVertex n (K + 1)))
    (hR : 2 ^ (K + 1) < S.card)
    (_hy : S.card ≤ 8 * (S.card - maxSliceSize S)) :
    (((∑ s : Fin n,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) : ℕ) : ℝ) ≤
      2115 * (S.card : ℝ) +
        4224 * ((deltaDef S : ℝ) ^ 2 -
          ∑ s : Fin n, (deltaDef (sliceAt S s) : ℝ) ^ 2) := by
  classical
  have hK1 : 1 ≤ K := by omega
  have hS : 1 ≤ S.card := by
    have hpow : 1 ≤ 2 ^ (K + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hSne : S.Nonempty := Finset.card_pos.mp hS
  obtain ⟨v0, hv0⟩ := hSne
  have hnpos : 0 < n := by
    have := (v0.1 ⟨0, by omega⟩).isLt; omega
  set R : ℕ := S.card with hRdef
  set δ : ℕ := deltaLast S with hδdef
  set E : ℕ := deltaDef S with hEdef
  set Es : Fin n → ℕ := fun s => deltaDef (sliceAt S s) with hEsdef
  set Sroot : ℝ := (R : ℝ) ^ (1 / (2 : ℝ)) with hSrootdef
  set L : ℝ :=
    (((∑ s : Fin n,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) : ℕ) : ℝ) with hLdef
  set Lam : ℝ :=
    (∑ c : Fin K, ((lineMax (projectionPool S) c - 1 : ℕ) : ℝ)) with hLamdef
  have hun : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨lastSym v0, Finset.mem_univ _⟩
  obtain ⟨s0, -, hs0max⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n)) Es hun
  have hmax : ∀ s : Fin n, Es s ≤ Es s0 := fun s => hs0max s (Finset.mem_univ _)
  set e1 : ℝ :=
    ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0, (Es s : ℝ) with he1def
  have hEs_nonneg : ∀ s : Fin n, 0 ≤ (Es s : ℝ) := fun s => Nat.cast_nonneg _
  have he1_nonneg : 0 ≤ e1 := by
    dsimp [e1]
    exact Finset.sum_nonneg (fun s _ => hEs_nonneg s)
  have hE_nonneg : 0 ≤ (E : ℝ) := Nat.cast_nonneg _
  have hδ_nonneg : 0 ≤ (δ : ℝ) := Nat.cast_nonneg _
  -- decomposition of `E` and comparison with `e1`
  have hdecomp_nat : E = δ + ∑ s : Fin n, Es s := by
    dsimp [E, δ, Es]
    exact deltaDef_last_decomposition S
  have hdecomp_R : (E : ℝ) = (δ : ℝ) + ∑ s : Fin n, (Es s : ℝ) := by
    have hcast := congrArg (fun z : ℕ => (z : ℝ)) hdecomp_nat
    push_cast at hcast
    exact hcast
  have hsum_erase : (Es s0 : ℝ) + e1 = ∑ s : Fin n, (Es s : ℝ) := by
    simp [e1]
  have hδe1_le_E : (δ : ℝ) + e1 ≤ (E : ℝ) := by
    have hs0n := hEs_nonneg s0
    nlinarith [hdecomp_R, hsum_erase, hs0n]
  -- the true-deficit boundary splitting
  obtain ⟨D, hDsub, hDcharge, hLbound⟩ :=
    true_boundary_sum_le_withD (n := n) (K := K) hK1 S hS
  have hcore := sliceBoundary_sum_le_large (n := n) (K := K) hK S hS D hDsub
    hDcharge hLbound s0 hmax
  have hcoreR : L ≤ 3 * (S.card : ℝ) + 24 * ((δ : ℝ) + e1) * Lam := by
    simpa [L, R, δ, E, Es, e1, Lam] using hcore
  -- long-lines bound for the projection pool
  have hPpos : 1 ≤ (projectionPool S).card := by
    exact Finset.card_pos.mpr
      ⟨projLast v0, Finset.mem_image.mpr ⟨v0, hv0, rfl⟩⟩
  have hPR : (projectionPool S).card ≤ R := by
    dsimp [R]
    exact card_pool_le S
  have hR' : 2 ^ (K + 1) < R := by simpa [R] using hR
  have hLong := longLines_le (n := n) (k := K) (R := R) hK
    (projectionPool S) hPpos hPR hR'
  have hPdelta := delta_projectionPool_le S hS
  have hLam_le : Lam ≤ 44 * (Sroot + (E : ℝ)) := by
    have hLam_eq : (((∑ c : Fin K,
        (lineMax (projectionPool S) c - 1 : ℕ)) : ℕ) : ℝ) = Lam := by
      dsimp [Lam]
      norm_cast
    have h1 : Lam ≤ 44 * (Sroot + (deltaDef (projectionPool S) : ℝ)) := by
      rw [← hLam_eq]
      simpa [Sroot, hSrootdef] using hLong
    have h2 : (deltaDef (projectionPool S) : ℝ) ≤ (E : ℝ) := by
      have : deltaDef (projectionPool S) ≤ deltaDef S := hPdelta
      exact_mod_cast this
    have hfac : (0 : ℝ) ≤ 44 := by norm_num
    nlinarith [h1, h2, hSrootdef, Sroot]
  -- combine `hcoreR` with the long-lines bound
  have hfac_nonneg : 0 ≤ 24 * ((δ : ℝ) + e1) := by
    exact mul_nonneg (by norm_num) (add_nonneg hδ_nonneg he1_nonneg)
  have hmul := mul_le_mul_of_nonneg_left hLam_le hfac_nonneg
  have hprod_bound : L ≤ 3 * (S.card : ℝ) +
      1056 * (Sroot + (E : ℝ)) * ((δ : ℝ) + e1) := by
    have hrewrite : 24 * ((δ : ℝ) + e1) * (44 * (Sroot + (E : ℝ))) =
        1056 * (Sroot + (E : ℝ)) * ((δ : ℝ) + e1) := by ring
    calc L ≤ 3 * (S.card : ℝ) + 24 * ((δ : ℝ) + e1) * Lam := hcoreR
      _ ≤ 3 * (S.card : ℝ) + 24 * ((δ : ℝ) + e1) * (44 * (Sroot + (E : ℝ))) := by
          linarith [hmul]
      _ = 3 * (S.card : ℝ) +
            1056 * (Sroot + (E : ℝ)) * ((δ : ℝ) + e1) := by rw [hrewrite]
  -- quadratic lower bound
  have hDiffLower := deficit_diff_lower S s0 hmax
  have hDiffLower' : (δ : ℝ) * (E : ℝ) + (1 / 2 : ℝ) * e1 * (E : ℝ) ≤
      (E : ℝ) ^ 2 - ∑ s : Fin n, (Es s : ℝ) ^ 2 := by
    simpa [δ, E, Es, e1] using hDiffLower
  have hDiff_nonneg : 0 ≤ (E : ℝ) ^ 2 - ∑ s : Fin n, (Es s : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ (δ : ℝ) * (E : ℝ) + (1 / 2 : ℝ) * e1 * (E : ℝ) := by
      have h1 : 0 ≤ (δ : ℝ) * (E : ℝ) := mul_nonneg hδ_nonneg hE_nonneg
      have h2 : 0 ≤ e1 * (E : ℝ) := mul_nonneg he1_nonneg hE_nonneg
      nlinarith
    linarith
  -- `Sroot^2 = R`
  have hSroot_nonneg : 0 ≤ Sroot := by
    rw [hSrootdef]
    exact Real.rpow_nonneg (Nat.cast_nonneg R) _
  have hSroot_sq : Sroot ^ 2 = (R : ℝ) := by
    dsimp [Sroot]
    have hRnonneg : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    have h1 : ((R : ℝ) ^ (1 / (2 : ℝ))) ^ 2 =
        ((R : ℝ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
      (Real.rpow_natCast ((R : ℝ) ^ (1 / (2 : ℝ))) 2).symm
    rw [h1, ← Real.rpow_mul hRnonneg]
    have hexp : (1 / (2 : ℝ)) * 2 = (1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_one]
  have hL_goal : L ≤ 2115 * (S.card : ℝ) +
      4224 * ((E : ℝ) ^ 2 - ∑ s : Fin n, (Es s : ℝ) ^ 2) := by
    by_cases hsmall : (E : ℝ) < Sroot
    · have hsum_le_2S : Sroot + (E : ℝ) ≤ 2 * Sroot := by linarith
      have hde1_le : (δ : ℝ) + e1 ≤ Sroot := le_trans hδe1_le_E (le_of_lt hsmall)
      have hde1_nonneg : 0 ≤ (δ : ℝ) + e1 := add_nonneg hδ_nonneg he1_nonneg
      have hprod_le : (Sroot + (E : ℝ)) * ((δ : ℝ) + e1) ≤ 2 * (R : ℝ) := by
        calc (Sroot + (E : ℝ)) * ((δ : ℝ) + e1)
            ≤ (2 * Sroot) * ((δ : ℝ) + e1) :=
                mul_le_mul_of_nonneg_right hsum_le_2S hde1_nonneg
          _ ≤ (2 * Sroot) * Sroot :=
                mul_le_mul_of_nonneg_left hde1_le (by linarith [hSroot_nonneg])
          _ = 2 * (R : ℝ) := by rw [← hSroot_sq]; ring
      have hgeom : 1056 * ((Sroot + (E : ℝ)) * ((δ : ℝ) + e1)) ≤
          1056 * (2 * (R : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_le (by norm_num)
      have hRcast : (R : ℝ) = (S.card : ℝ) := by rw [hRdef]
      have h1 : L ≤ 2115 * (S.card : ℝ) := by
        calc L ≤ 3 * (S.card : ℝ) +
              1056 * (Sroot + (E : ℝ)) * ((δ : ℝ) + e1) := hprod_bound
          _ = 3 * (S.card : ℝ) +
              1056 * ((Sroot + (E : ℝ)) * ((δ : ℝ) + e1)) := by ring
          _ ≤ 3 * (S.card : ℝ) + 1056 * (2 * (R : ℝ)) := by linarith [hgeom]
          _ = 2115 * (S.card : ℝ) := by rw [← hRcast]; ring
      have hRnonneg : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
      have hRcast' : (R : ℝ) = (S.card : ℝ) := by rw [hRdef]
      have hdiffR : 0 ≤ 4224 * ((E : ℝ) ^ 2 - ∑ s : Fin n, (Es s : ℝ) ^ 2) :=
        mul_nonneg (by norm_num) hDiff_nonneg
      linarith [h1, hdiffR, hRcast']
    · have hlarge : Sroot ≤ (E : ℝ) := by linarith
      have hde1_nonneg : 0 ≤ (δ : ℝ) + e1 := add_nonneg hδ_nonneg he1_nonneg
      have hprod_le : (Sroot + (E : ℝ)) * ((δ : ℝ) + e1) ≤
          4 * ((E : ℝ) ^ 2 - ∑ s : Fin n, (Es s : ℝ) ^ 2) := by
        have h1 : (Sroot + (E : ℝ)) * ((δ : ℝ) + e1) ≤
            2 * (E : ℝ) * ((δ : ℝ) + e1) :=
          mul_le_mul_of_nonneg_right (by linarith) hde1_nonneg
        have h2 : 2 * (E : ℝ) * ((δ : ℝ) + e1) =
            2 * ((δ : ℝ) * (E : ℝ)) + 2 * (e1 * (E : ℝ)) := by ring
        have hδE_nonneg : 0 ≤ (δ : ℝ) * (E : ℝ) := mul_nonneg hδ_nonneg hE_nonneg
        have h3 : 2 * ((δ : ℝ) * (E : ℝ)) + 2 * (e1 * (E : ℝ)) ≤
            4 * ((δ : ℝ) * (E : ℝ) + (1 / 2 : ℝ) * e1 * (E : ℝ)) := by
          nlinarith [hδE_nonneg]
        have h4 := mul_le_mul_of_nonneg_left hDiffLower' (by norm_num : (0 : ℝ) ≤ 4)
        linarith
      have hgeom : 1056 * ((Sroot + (E : ℝ)) * ((δ : ℝ) + e1)) ≤
          1056 * (4 * ((E : ℝ) ^ 2 - ∑ s : Fin n, (Es s : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod_le (by norm_num)
      have hRnonneg : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have h1 : L ≤ 3 * (S.card : ℝ) +
          4224 * ((E : ℝ) ^ 2 - ∑ s : Fin n, (Es s : ℝ) ^ 2) := by
        calc L ≤ 3 * (S.card : ℝ) +
              1056 * (Sroot + (E : ℝ)) * ((δ : ℝ) + e1) := hprod_bound
          _ = 3 * (S.card : ℝ) +
              1056 * ((Sroot + (E : ℝ)) * ((δ : ℝ) + e1)) := by ring
          _ ≤ 3 * (S.card : ℝ) +
              1056 * (4 * ((E : ℝ) ^ 2 - ∑ s : Fin n, (Es s : ℝ) ^ 2)) := by
                linarith [hgeom]
          _ = 3 * (S.card : ℝ) +
              4224 * ((E : ℝ) ^ 2 - ∑ s : Fin n, (Es s : ℝ) ^ 2) := by ring
      nlinarith [h1, hRnonneg]
  simpa [L, E, Es, hLdef, hEdef, hEsdef] using hL_goal

end

end Arrangement

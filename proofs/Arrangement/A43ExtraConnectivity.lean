/-
  A43ExtraConnectivity.lean
  =========================
  The first unconditional exact `g`-extra-connectivity theorem in this
  development: for `A(4,3)`, `kappa_0 = 3`.

  The upper bound is the boundary of a one-vertex partial star.  The lower
  bound uses 3-vertex-connectivity of `A(4,3)`, certified by the finite checker
  in `A43Connectivity`, together with the general extra-cut-to-profile bridge.
-/

import Arrangement.A43Connectivity
import Mathlib.Tactic

set_option autoImplicit false

namespace Arrangement.A43

open Arrangement Arrangement.StarCut Arrangement.ExtraConnectivity

/-! ## The explicit enumeration is bijective -/

lemma verts43_nodup : verts43.Nodup := by decide

lemma hcard43 : Fintype.card (ArrVertex 4 3) = 24 := by decide

lemma verts43_complete : ∀ v : ArrVertex 4 3, v ∈ verts43 := by decide

lemma v43_injective : Function.Injective v43 := by
  intro i j h
  have hget : verts43.get ⟨i.val, by rw [verts43_length]; exact i.isLt⟩ =
      verts43.get ⟨j.val, by rw [verts43_length]; exact j.isLt⟩ := h
  have hidx := (List.Nodup.get_inj_iff verts43_nodup).mp hget
  apply Fin.ext
  exact congrArg Fin.val hidx

lemma v43_surjective : Function.Surjective v43 := by
  intro v
  have hv : v ∈ verts43 := verts43_complete v
  rw [List.mem_iff_get] at hv
  obtain ⟨n, hn⟩ := hv
  let m : Fin 24 := ⟨n.val, by rw [← verts43_length]; exact n.isLt⟩
  refine ⟨m, ?_⟩
  unfold v43
  simpa using hn

/-! ## Bitmask lemmas -/

/-- The subset of vertices encoded by a 24-bit mask. -/
def maskToFinset (M : Nat) : Finset (ArrVertex 4 3) :=
  ((Finset.univ : Finset (Fin 24)).filter
    (fun i => M.testBit i.val)).image v43

lemma mem_maskToFinset {M : Nat} {v : ArrVertex 4 3} :
    v ∈ maskToFinset M ↔
      ∃ i : Fin 24, v43 i = v ∧ M.testBit i.val = true := by
  rw [maskToFinset, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    exact ⟨i, rfl, hi.2⟩
  · rintro ⟨i, rfl, hbit⟩
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hbit⟩

lemma maskToFinset_bit (M : Nat) (i : Fin 24) :
    v43 i ∈ maskToFinset M ↔ M.testBit i.val = true := by
  rw [mem_maskToFinset]
  constructor
  · rintro ⟨j, hj, hbit⟩
    have hji : j = i := v43_injective hj
    subst hji
    exact hbit
  · intro hbit
    exact ⟨i, rfl, hbit⟩

lemma testBit_mask24 (i : Fin 24) : mask24.testBit i.val = true := by
  unfold mask24
  rw [Nat.testBit_two_pow_sub_one]
  simp [i.isLt]

lemma testBit_single (i j : Fin 24) :
    ((1 <<< i.val).testBit j.val) = true ↔ j = i := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp [Fin.ext_iff, eq_comm]

lemma testBit_pair (i j k : Fin 24) :
    (((1 <<< i.val) ||| (1 <<< j.val)).testBit k.val) = true ↔
      k = i ∨ k = j := by
  rw [Nat.testBit_or]
  simp only [Bool.or_eq_true, testBit_single]

lemma mem_complement_bit (del : Nat) (i : Fin 24) :
    v43 i ∈ (Finset.univ \ maskToFinset del) ↔
      del.testBit i.val = false := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, maskToFinset_bit]
  cases del.testBit i.val <;> simp

lemma testBit_complement_mask (del : Nat) (i : Fin 24) :
    ((mask24 ^^^ del).testBit i.val = true) ↔
      v43 i ∈ (Finset.univ \ maskToFinset del) := by
  rw [mem_complement_bit, Nat.testBit_xor, testBit_mask24]
  cases del.testBit i.val <;> simp

/-! ## Small deletion masks represent all sets of size at most two -/

lemma mem_smallDeletions_zero : (0 : Nat) ∈ smallDeletions := by
  simp [smallDeletions]

lemma mem_smallDeletions_single (i : Fin 24) :
    (1 <<< i.val) ∈ smallDeletions := by
  unfold smallDeletions
  apply List.mem_cons_of_mem
  rw [List.append_eq, List.mem_append]
  left
  rw [List.mem_map]
  exact ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩

lemma mem_smallDeletions_pair (i j : Fin 24) (hij : i ≠ j) :
    ((1 <<< i.val) ||| (1 <<< j.val)) ∈ smallDeletions := by
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hmem_aux : ∀ a b : Fin 24, a.val < b.val →
      ((1 <<< a.val) ||| (1 <<< b.val)) ∈ smallDeletions := by
    intro a b hab
    unfold smallDeletions
    apply List.mem_cons_of_mem
    rw [List.append_eq, List.mem_append]
    right
    rw [List.mem_flatMap]
    refine ⟨a.val, List.mem_range.mpr a.isLt, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨b.val, List.mem_range.mpr b.isLt, ?_⟩
    simp [hab]
  by_cases hlt : i.val < j.val
  · exact hmem_aux i j hlt
  · have hgt : j.val < i.val := by omega
    have hcomm : ((1 <<< i.val) ||| (1 <<< j.val)) =
        ((1 <<< j.val) ||| (1 <<< i.val)) := by
      rw [Nat.lor_comm]
    rw [hcomm]
    exact hmem_aux j i hgt

lemma exists_del_of_card_le_two (B : Finset (ArrVertex 4 3))
    (hB : B.card ≤ 2) :
    ∃ del ∈ smallDeletions, maskToFinset del = B := by
  have hcases : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hB0 : B = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨0, mem_smallDeletions_zero, ?_⟩
    rw [hB0]
    ext v
    simp [mem_maskToFinset]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨i, rfl⟩ := v43_surjective a
    refine ⟨1 <<< i.val, mem_smallDeletions_single i, ?_⟩
    ext v
    rw [mem_maskToFinset]
    constructor
    · rintro ⟨j, hj, hbit⟩
      have hji : j = i := (testBit_single i j).mp hbit
      subst hji
      rw [Finset.mem_singleton]
      exact hj.symm
    · intro hv
      rw [Finset.mem_singleton] at hv
      subst hv
      exact ⟨i, rfl, (testBit_single i i).mpr rfl⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    obtain ⟨i, rfl⟩ := v43_surjective a
    obtain ⟨j, rfl⟩ := v43_surjective b
    have hij : i ≠ j := fun h => hab (by rw [h])
    refine ⟨(1 <<< i.val) ||| (1 <<< j.val),
      mem_smallDeletions_pair i j hij, ?_⟩
    ext v
    rw [mem_maskToFinset]
    constructor
    · rintro ⟨k, hk, hbit⟩
      rcases (testBit_pair i j k).mp hbit with rfl | rfl
      · rw [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl hk.symm
      · rw [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr hk.symm
    · intro hv
      rw [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨i, rfl, (testBit_pair i j i).mpr (Or.inl rfl)⟩
      · exact ⟨j, rfl, (testBit_pair i j j).mpr (Or.inr rfl)⟩

/-! ## Soundness of the bitmask checker -/

lemma nbrUnionFrom_spec (k A j : Nat) :
    (nbrUnionFrom k A).testBit j = true ↔
      ∃ i, i < k ∧ A.testBit i = true ∧
        (nbrMask i).testBit j = true := by
  induction k with
  | zero =>
      simp [nbrUnionFrom]
  | succ k ih =>
      rw [nbrUnionFrom, Nat.testBit_or]
      simp only [Bool.or_eq_true]
      constructor
      · rintro (h | h)
        · obtain ⟨i, hik, hAi, hMi⟩ := ih.mp h
          exact ⟨i, by omega, hAi, hMi⟩
        · by_cases hA : A.testBit k = true
          · simp [hA] at h
            exact ⟨k, by omega, hA, h⟩
          · simp [hA] at h
      · rintro ⟨i, hik, hAi, hMi⟩
        by_cases hik' : i = k
        · subst hik'
          right
          simp [hAi, hMi]
        · have hlt : i < k := by omega
          exact Or.inl (ih.mpr ⟨i, hlt, hAi, hMi⟩)

lemma nbrUnion_spec (A j : Nat) :
    (nbrUnion A).testBit j = true ↔
      ∃ i, i < 24 ∧ A.testBit i = true ∧
        (nbrMask i).testBit j = true := by
  simpa [nbrUnion] using nbrUnionFrom_spec 24 A j

lemma closureStep_reaches (del A : Nat)
    (s : ArrVertex 4 3) (hsT : s ∈ Finset.univ \ maskToFinset del)
    (hA : ∀ i : Fin 24, A.testBit i.val = true →
      ReachIn (Finset.univ \ maskToFinset del) s (v43 i)) :
    ∀ j : Fin 24, (closureStep del A).testBit j.val = true →
      ReachIn (Finset.univ \ maskToFinset del) s (v43 j) := by
  intro j hj
  unfold closureStep at hj
  rw [Nat.testBit_and, Nat.testBit_or] at hj
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hj
  obtain ⟨hor, hcomp⟩ := hj
  have hjT : v43 j ∈ Finset.univ \ maskToFinset del :=
    (testBit_complement_mask del j).mp hcomp
  rcases hor with hAj | hNj
  · exact hA j hAj
  · have hspec := (nbrUnion_spec A j.val).mp hNj
    obtain ⟨i, hi24, hAi, hMij⟩ := hspec
    let ifin : Fin 24 := ⟨i, hi24⟩
    have hAiFin : A.testBit ifin.val = true := hAi
    have hreachi : ReachIn (Finset.univ \ maskToFinset del) s (v43 ifin) :=
      hA ifin hAiFin
    have hiT : v43 ifin ∈ Finset.univ \ maskToFinset del :=
      ReachIn.right_mem hsT hreachi
    have hadj : arr_adjacent (v43 ifin) (v43 j) := by
      have hbool : adjFin ifin j = true := hMij
      have hdec := congrArg (fun b : Bool => b = true) (nbrMask_spec ifin j)
      -- use the specification directly
      have hspec' := nbrMask_spec ifin j
      rw [hspec'] at hbool
      exact of_decide_eq_true hbool
    exact hreachi.trans (ReachIn.single hiT hjT hadj)

lemma closure_reaches (del : Nat) (s : ArrVertex 4 3)
    (hsT : s ∈ Finset.univ \ maskToFinset del) :
    ∀ fuel A : Nat,
      (∀ i : Fin 24, A.testBit i.val = true →
        ReachIn (Finset.univ \ maskToFinset del) s (v43 i)) →
      ∀ j : Fin 24, (closure del fuel A).testBit j.val = true →
        ReachIn (Finset.univ \ maskToFinset del) s (v43 j) := by
  intro fuel
  induction fuel with
  | zero =>
      intro A hA j hj
      exact hA j hj
  | succ fuel ih =>
      intro A hA j hj
      unfold closure at hj
      dsimp only at hj
      split_ifs at hj with hfix
      · exact hA j hj
      · apply ih (closureStep del A)
        · intro i hi
          exact closureStep_reaches del A s hsT hA i hi
        · exact hj

lemma startVertex_lt24 (del : Nat) : startVertex del < 24 := by
  unfold startVertex
  split_ifs <;> omega

lemma connectedAfterDelete_reaches {del : Nat} (hmem : del ∈ smallDeletions) :
    ∀ x ∈ Finset.univ \ maskToFinset del,
      ∀ y ∈ Finset.univ \ maskToFinset del,
        ReachIn (Finset.univ \ maskToFinset del) x y := by
  have hcheck := List.all_eq_true.mp checkDeletions_true del hmem
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨hstart, hconn⟩ := hcheck
  have hstart_false : del.testBit (startVertex del) = false := by
    simpa using hstart
  unfold connectedAfterDelete at hconn
  simp only [decide_eq_true_eq] at hconn
  let sfin : Fin 24 := ⟨startVertex del, startVertex_lt24 del⟩
  let s : ArrVertex 4 3 := v43 sfin
  have hsT : s ∈ Finset.univ \ maskToFinset del :=
    (mem_complement_bit del sfin).mpr (by simpa [sfin] using hstart_false)
  have hinitial : ∀ i : Fin 24,
      (1 <<< startVertex del).testBit i.val = true →
        ReachIn (Finset.univ \ maskToFinset del) s (v43 i) := by
    intro i hi
    have hifin : i = sfin := by
      have hsingle : (1 <<< sfin.val).testBit i.val = true := by
        simpa [sfin] using hi
      exact (testBit_single sfin i).mp hsingle
    subst hifin
    exact Relation.ReflTransGen.refl
  intro x hx y hy
  obtain ⟨i, hi⟩ := v43_surjective x
  obtain ⟨j, hj⟩ := v43_surjective y
  subst hi
  subst hj
  have hxi : ((mask24 ^^^ del).testBit i.val = true) :=
    (testBit_complement_mask del i).mpr hx
  have hyj : ((mask24 ^^^ del).testBit j.val = true) :=
    (testBit_complement_mask del j).mpr hy
  have hxreach : ReachIn (Finset.univ \ maskToFinset del) s (v43 i) := by
    apply closure_reaches del s hsT 23 (1 <<< startVertex del) hinitial i
    rw [hconn]
    exact hxi
  have hyreach : ReachIn (Finset.univ \ maskToFinset del) s (v43 j) := by
    apply closure_reaches del s hsT 23 (1 <<< startVertex del) hinitial j
    rw [hconn]
    exact hyj
  exact hxreach.symm.trans hyreach

theorem deletion_connected (B : Finset (ArrVertex 4 3))
    (hB : B.card ≤ 2)
    {x y : ArrVertex 4 3}
    (hx : x ∈ Finset.univ \ B) (hy : y ∈ Finset.univ \ B) :
    ReachIn (Finset.univ \ B) x y := by
  obtain ⟨del, hmem, hD⟩ := exists_del_of_card_le_two B hB
  rw [← hD] at hx hy ⊢
  exact connectedAfterDelete_reaches hmem x hx y hy

/-! ## The fixed-volume profile lower bound at `A(4,3)` -/

lemma boundary_profile_ge_three {r : Nat}
    (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ Fintype.card (ArrVertex 4 3)) :
    3 ≤ boundary_profile r 4 3 := by
  classical
  have hcard := hcard43
  by_contra hlt
  have hle2 : boundary_profile r 4 3 ≤ 2 := by omega
  have hUnivCard : (Finset.univ : Finset (ArrVertex 4 3)).card = 24 := by
    simpa [Finset.card_univ] using hcard43
  have hr24 : r ≤ 24 := by omega
  have hrUniv : r ≤ (Finset.univ : Finset (ArrVertex 4 3)).card := by
    omega
  have hex : ∃ V : Finset (ArrVertex 4 3), V.card = r := by
    obtain ⟨V, -, hV⟩ := Finset.exists_subset_card_eq hrUniv
    exact ⟨V, hV⟩
  obtain ⟨S, hS, hprof⟩ := boundary_profile_attained hex
  have hbd_le : (boundary S).card ≤ 2 := by
    rw [card_boundary, hprof]
    exact hle2
  let B := boundary S
  have hBcard : B.card ≤ 2 := hbd_le
  have hSnonempty : S.Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨x, hxS⟩ := hSnonempty
  have hr12 : r ≤ 12 := by omega
  have hunion_lt : (S ∪ B).card < 24 := by
    have hle := Finset.card_union_le S B
    omega
  have hy_exists : ∃ y, y ∉ S ∪ B := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (ArrVertex 4 3)) ⊆ S ∪ B :=
      fun y _ => hall y
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨y, hyNot⟩ := hy_exists
  rw [Finset.mem_union, not_or] at hyNot
  obtain ⟨hyNotS, hyNotB⟩ := hyNot
  have hx_notB : x ∉ B := by
    have hdisj : Disjoint S (boundary S) := by
      rw [Finset.disjoint_left]
      intro z hzS hzB
      exact (Finset.mem_filter.mp hzB).2.1 hzS
    exact fun h => (Finset.disjoint_left.mp hdisj hxS h)
  have hxT : x ∈ Finset.univ \ B :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_notB⟩
  have hyT : y ∈ Finset.univ \ B :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyNotB⟩
  have hreach := deletion_connected B hBcard hxT hyT
  have hstay : ∀ {a b : ArrVertex 4 3}, a ∈ S →
      ReachIn (Finset.univ \ B) a b → b ∈ S := by
    intro a b ha hr
    induction hr with
    | refl => exact ha
    | tail _ hstep ih =>
        have hbT : _ ∈ Finset.univ \ B := hstep.2.1
        have hbNotB : _ ∉ B := (Finset.mem_sdiff.mp hbT).2
        by_contra hbNotS
        apply hbNotB
        change _ ∈ boundary S
        rw [boundary, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hbNotS, _, ih, hstep.2.2⟩
  exact hyNotS (hstay hxS hreach)

/-! ## Exact extra-connectivity at `A(4,3)` -/

lemma card_boundary_singleton_v43_zero :
    (boundary ({v43 0} : Finset (ArrVertex 4 3))).card = 3 := by
  decide

theorem kappa_zero_A43 :
    ExtraConnectivity.kappa 0 4 3 = (3 : ℕ∞) := by
  let v : ArrVertex 4 3 := v43 0
  have hS : PartialStar v ({v} : Finset (ArrVertex 4 3)) := by
    constructor
    · simp
    · intro u hu
      rw [Finset.mem_singleton] at hu
      exact Or.inl hu
  have hbd : (boundary ({v} : Finset (ArrVertex 4 3))).card = 3 := by
    simpa [v] using card_boundary_singleton_v43_zero
  have h := ExtraConnectivity.kappa_eq_of_star_boundary_of_profile_lower
    (n := 4) (k := 3) (by decide) (by decide) (v := v)
    (S := ({v} : Finset (ArrVertex 4 3))) hS 0 (by simp)
    (by
      intro r hr1 hr2
      rw [hbd]
      exact boundary_profile_ge_three (by omega) hr2)
  simpa [hbd] using h

end Arrangement.A43

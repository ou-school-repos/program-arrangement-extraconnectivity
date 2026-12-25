import Arrangement.KUniformSection4Cut

/-!
# Section 4: long lines (Lemma 9)
-/

namespace Arrangement

open Finset Classical

noncomputable section

/-! ## Lines, their maximum sizes, and basic bounds -/

/-- The line through a root `r` in direction `c`: all points of `P` whose
projection dropping coordinate `c` equals `r`. -/
def lineFiber {n k : ℕ} (P : Finset (ArrVertex n k)) (c : Fin k)
    (r : {x : Fin k // x ≠ c} → Fin n) : Finset (ArrVertex n k) :=
  P.filter (fun v => drop_pos v c = r)

/-- The largest number of points of `P` on a line in direction `c`. -/
def lineMax {n k : ℕ} (P : Finset (ArrVertex n k)) (c : Fin k) : ℕ :=
  (P.image (fun v => drop_pos v c)).sup
    (fun r => (P.filter (fun v => drop_pos v c = r)).card)

lemma lineMax_le_card {n k : ℕ} (P : Finset (ArrVertex n k)) (c : Fin k) :
    lineMax P c ≤ P.card := by
  classical
  unfold lineMax
  apply Finset.sup_le
  intro r hr
  exact Finset.card_le_card (Finset.filter_subset _ _)

lemma lineMax_pos_of_nonempty {n k : ℕ} {P : Finset (ArrVertex n k)} (c : Fin k)
    (hP : P.Nonempty) : 1 ≤ lineMax P c := by
  classical
  obtain ⟨v, hv⟩ := hP
  have hmem : drop_pos v c ∈ P.image (fun v => drop_pos v c) :=
    Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hle : (P.filter (fun w => drop_pos w c = drop_pos v c)).card ≤ lineMax P c := by
    unfold lineMax
    exact Finset.le_sup (f := fun r => (P.filter (fun w => drop_pos w c = r)).card) hmem
  have hpos : 0 < (P.filter (fun w => drop_pos w c = drop_pos v c)).card := by
    apply Finset.card_pos.mpr
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  omega

lemma exists_lineFiber_card_eq_lineMax {n k : ℕ} (P : Finset (ArrVertex n k))
    (c : Fin k) (hP : P.Nonempty) :
    ∃ r : {x : Fin k // x ≠ c} → Fin n,
      r ∈ P.image (fun v => drop_pos v c) ∧
      lineMax P c = (lineFiber P c r).card := by
  classical
  have hne : (P.image (fun v => drop_pos v c)).Nonempty := hP.image _
  obtain ⟨r, hr, hmax⟩ := Finset.exists_mem_eq_sup
    (s := P.image (fun v => drop_pos v c))
    (f := fun r => (P.filter (fun v => drop_pos v c = r)).card) hne
  exact ⟨r, hr, hmax⟩

/-- A line fiber lies in the set of points whose `c`-coordinate belongs to the
active slice symbols; hence its size is at most the number of active slices. -/
lemma lineFiber_card_le_activeSlices {n K : ℕ} (P : Finset (ArrVertex n (K + 1)))
    (c : Fin (K + 1)) (r : {x : Fin (K + 1) // x ≠ c} → Fin n) :
    (lineFiber P c r).card ≤ (activeSlices (rotToLast c P)).card := by
  classical
  let e : Fin (K + 1) ≃ Fin (K + 1) := Equiv.swap (Fin.last K) c
  let L := lineFiber P c r
  let f : ArrVertex n (K + 1) → Fin n := fun v => v.1 c
  have hf_inj : Set.InjOn f (L : Set (ArrVertex n (K + 1))) := by
    intro u hu v hv huv
    have huL : u ∈ L := by simpa using hu
    have hvL : v ∈ L := by simpa using hv
    have hdrop_u : drop_pos u c = r := (Finset.mem_filter.mp huL).2
    have hdrop_v : drop_pos v c = r := (Finset.mem_filter.mp hvL).2
    apply Subtype.ext
    funext i
    by_cases hic : i = c
    · subst hic
      exact huv
    · have h1 := congrFun hdrop_u ⟨i, hic⟩
      have h2 := congrFun hdrop_v ⟨i, hic⟩
      simpa [drop_pos] using h1.trans h2.symm
  have hcard_img : (L.image f).card = L.card :=
    Finset.card_image_of_injOn hf_inj
  have hsub : L.image f ⊆ (rotToLast c P).image lastSym := by
    intro s hs
    obtain ⟨v, hvL, rfl⟩ := Finset.mem_image.mp hs
    have hvP : v ∈ P := (Finset.mem_filter.mp hvL).1
    refine Finset.mem_image.mpr ⟨permEmb e v, ?_, ?_⟩
    · rw [rotToLast]
      exact Finset.mem_map_of_mem _ hvP
    · dsimp [f, e]
      exact lastSym_perm_swap c v
  calc L.card = (L.image f).card := hcard_img.symm
    _ ≤ ((rotToLast c P).image lastSym).card := Finset.card_le_card hsub
    _ = (activeSlices (rotToLast c P)).card := (card_active_slices_eq_image _).symm

/-- Lemma 8 applied to the slices of `rotToLast c P` bounds the longest line in
direction `c`. -/
lemma lineMax_le_slices_bound {n K : ℕ} (hK : 1 ≤ K)
    (P : Finset (ArrVertex n (K + 1))) (hP : 1 ≤ P.card) (c : Fin (K + 1)) :
    ((lineMax P c - 1 : ℕ) : ℝ) ≤
      2 + 8 * (P.card : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) +
        8 * (deltaLast (rotToLast c P) : ℝ) := by
  classical
  have hne : P.Nonempty := Finset.card_pos.mp hP
  obtain ⟨r, hr, hmax⟩ := exists_lineFiber_card_eq_lineMax P c hne
  have hline : lineMax P c ≤ (activeSlices (rotToLast c P)).card := by
    rw [hmax]
    exact lineFiber_card_le_activeSlices P c r
  have hbound := slices_card_le_true (n := n) (K := K) hK (rotToLast c P) (by
    simpa [rotToLast] using hP)
  have hpos : 1 ≤ lineMax P c := lineMax_pos_of_nonempty c hne
  have hcast_sub : ((lineMax P c - 1 : ℕ) : ℝ) = (lineMax P c : ℝ) - 1 := by
    have hle : 1 ≤ lineMax P c := hpos
    have : ((lineMax P c - 1 : ℕ) : ℝ) + 1 = (lineMax P c : ℝ) := by
      have := Nat.sub_add_cancel hle
      exact_mod_cast this
    linarith
  have hlineR : (lineMax P c : ℝ) ≤ (activeSlices (rotToLast c P)).card := by
    exact_mod_cast hline
  have hcard_rot : (rotToLast c P).card = P.card := by
    dsimp [rotToLast]
    exact Finset.card_map _
  rw [hcard_rot] at hbound
  rw [hcast_sub]
  linarith

lemma deltaDef_rotToLast {n K : ℕ} (c : Fin (K + 1))
    (P : Finset (ArrVertex n (K + 1))) :
    deltaDef (rotToLast c P) = deltaDef P := by
  unfold deltaDef
  rw [sum_unique_roots_rotToLast]
  have hcard : (rotToLast c P).card = P.card := by
    dsimp [rotToLast]
    exact Finset.card_map _
  rw [hcard]

lemma deltaLast_rotToLast_decomp {n K : ℕ} (c : Fin (K + 1))
    (P : Finset (ArrVertex n (K + 1))) :
    deltaDef P = deltaLast (rotToLast c P) +
      ∑ s : Fin n, deltaDef (sliceAt (rotToLast c P) s) := by
  rw [← deltaDef_rotToLast c P]
  exact deltaDef_last_decomposition (rotToLast c P)

/-! ## Direction reindexing after rotating a coordinate to the last position -/

/-- Equivalence between the coordinates of a slice (`Fin K`) and the directions
of the parent except the dropped coordinate `c0`. -/
def dirEquiv {K : ℕ} (c0 : Fin (K + 1)) : Fin K ≃ {x : Fin (K + 1) // x ≠ c0} where
  toFun j :=
    ⟨Equiv.swap (Fin.last K) c0 (Fin.castSucc j), by
      intro h
      have h' : Fin.castSucc j = Fin.last K := by
        calc Fin.castSucc j = Equiv.swap (Fin.last K) c0
              (Equiv.swap (Fin.last K) c0 (Fin.castSucc j)) := by
              rw [Equiv.swap_apply_self]
          _ = Equiv.swap (Fin.last K) c0 c0 := by rw [h]
          _ = Fin.last K := by rw [Equiv.swap_apply_right]
      exact Fin.castSucc_ne_last j h'⟩
  invFun x :=
    (Equiv.swap (Fin.last K) c0 x.1).castPred (by
      intro hlast
      apply x.2
      have hx : x.1 = c0 := by
        calc x.1 = Equiv.swap (Fin.last K) c0
              (Equiv.swap (Fin.last K) c0 x.1) := by
              rw [Equiv.swap_apply_self]
          _ = Equiv.swap (Fin.last K) c0 (Fin.last K) := by rw [hlast]
          _ = c0 := by rw [Equiv.swap_apply_left]
      exact hx)
  left_inv j := by
    dsimp only
    simp [Equiv.swap_apply_self]
  right_inv x := by
    apply Subtype.ext
    dsimp only
    rw [Fin.castSucc_castPred]
    exact Equiv.swap_apply_self _ _ _

lemma dirEquiv_apply_val {K : ℕ} (c0 : Fin (K + 1)) (j : Fin K) :
    (dirEquiv c0 j).1 = Equiv.swap (Fin.last K) c0 (Fin.castSucc j) := rfl

lemma dirEquiv_symm_apply_val {K : ℕ} (c0 : Fin (K + 1)) (c' : Fin (K + 1))
    (hc' : c' ≠ c0) :
    Equiv.swap (Fin.last K) c0
        (Fin.castSucc ((dirEquiv c0).symm ⟨c', hc'⟩)) = c' := by
  have hval := congrArg Subtype.val ((dirEquiv c0).apply_symm_apply ⟨c', hc'⟩)
  exact hval

lemma dirEquiv_symm_castSucc {K : ℕ} (c0 : Fin (K + 1)) (c' : Fin (K + 1))
    (hc' : c' ≠ c0) :
    Fin.castSucc ((dirEquiv c0).symm ⟨c', hc'⟩) =
      Equiv.swap (Fin.last K) c0 c' := by
  have h1 := dirEquiv_symm_apply_val c0 c' hc'
  calc Fin.castSucc ((dirEquiv c0).symm ⟨c', hc'⟩)
      = Equiv.swap (Fin.last K) c0
          (Equiv.swap (Fin.last K) c0
            (Fin.castSucc ((dirEquiv c0).symm ⟨c', hc'⟩))) := by
          rw [Equiv.swap_apply_self]
    _ = Equiv.swap (Fin.last K) c0 c' := by rw [h1]

/-- A line in direction `c' ≠ c0` lies in the slice of `rotToLast c0 P` given by
its constant `c0`-symbol, and becomes a line in the reindexed direction. -/
lemma lineInSlice {n K : ℕ} (P : Finset (ArrVertex n (K + 1)))
    (c0 c' : Fin (K + 1)) (hc' : c' ≠ c0)
    (r : {x : Fin (K + 1) // x ≠ c'} → Fin n)
    (hL : (lineFiber P c' r).Nonempty) :
    let e : Fin (K + 1) ≃ Fin (K + 1) := Equiv.swap (Fin.last K) c0
    let s : Fin n := r ⟨c0, Ne.symm hc'⟩
    let j : Fin K := (dirEquiv c0).symm ⟨c', hc'⟩
    let L := lineFiber P c' r
    let R := L.image (fun v => projLast (permEmb e v))
    R ⊆ sliceAt (rotToLast c0 P) s ∧
    R.card = L.card ∧
    ∃ root : {x : Fin K // x ≠ j} → Fin n,
      R ⊆ lineFiber (sliceAt (rotToLast c0 P) s) j root := by
  classical
  intro e s j L R
  have hslice_mem : ∀ v ∈ L, projLast (permEmb e v) ∈ sliceAt (rotToLast c0 P) s := by
    intro v hvL
    have hvP : v ∈ P := (Finset.mem_filter.mp hvL).1
    have hdrop : drop_pos v c' = r := (Finset.mem_filter.mp hvL).2
    have hc0val : v.1 c0 = s := by
      have h := congrFun hdrop ⟨c0, Ne.symm hc'⟩
      simpa [drop_pos, s] using h
    rw [mem_sliceAt]
    refine ⟨permEmb e v, ?_, ?_, rfl⟩
    · rw [rotToLast]
      exact Finset.mem_map_of_mem _ hvP
    · dsimp [e]
      rw [lastSym_perm_swap]
      exact hc0val
  have hRsub : R ⊆ sliceAt (rotToLast c0 P) s := by
    intro w hw
    obtain ⟨v, hvL, rfl⟩ := Finset.mem_image.mp hw
    exact hslice_mem v hvL
  have hinj_proj : Set.InjOn (fun v => projLast (permEmb e v)) (L : Set (ArrVertex n (K + 1))) := by
    intro u hu v hv huv
    have huL : u ∈ L := by simpa using hu
    have hvL : v ∈ L := by simpa using hv
    have hdrop_u : drop_pos u c' = r := (Finset.mem_filter.mp huL).2
    have hdrop_v : drop_pos v c' = r := (Finset.mem_filter.mp hvL).2
    have hproj : ∀ t : Fin K, (projLast (permEmb e u)).1 t = (projLast (permEmb e v)).1 t := by
      intro t
      exact congrFun (congrArg Subtype.val huv) t
    apply Subtype.ext
    funext i
    by_cases hic0 : i = c0
    · subst i
      have hcu : u.1 c0 = s := by
        have h := congrFun hdrop_u ⟨c0, Ne.symm hc'⟩
        simpa [drop_pos, s] using h
      have hcv : v.1 c0 = s := by
        have h := congrFun hdrop_v ⟨c0, Ne.symm hc'⟩
        simpa [drop_pos, s] using h
      rw [hcu, hcv]
    · let x : {x : Fin (K + 1) // x ≠ c0} := ⟨i, hic0⟩
      let t : Fin K := (dirEquiv c0).symm x
      have ht_eq : Equiv.swap (Fin.last K) c0 (Fin.castSucc t) = i := by
        have h := dirEquiv_symm_apply_val c0 i hic0
        simpa [x, t] using h
      have hpt := hproj t
      change u.1 (e (Fin.castSucc t)) = v.1 (e (Fin.castSucc t)) at hpt
      dsimp [e] at hpt
      rwa [ht_eq] at hpt
  have hRcard : R.card = L.card := by
    exact Finset.card_image_of_injOn hinj_proj
  obtain ⟨v0, hv0⟩ := hL
  let w0 := projLast (permEmb e v0)
  let root : {x : Fin K // x ≠ j} → Fin n := drop_pos w0 j
  have hconstant : ∀ v ∈ L, drop_pos (projLast (permEmb e v)) j = root := by
    intro v hvL
    funext x
    let t : Fin K := x.1
    have htne : t ≠ j := x.2
    have hcoords : ∀ y : Fin K, (projLast (permEmb e v)).1 y =
        v.1 (e (Fin.castSucc y)) := by
      intro y; rfl
    have hcoord0 : (projLast (permEmb e v0)).1 t =
        v0.1 (e (Fin.castSucc t)) := by rfl
    have h_ej : e (Fin.castSucc j) = c' := by
      have h := dirEquiv_symm_apply_val c0 c' hc'
      simpa [j] using h
    have hne_coord : e (Fin.castSucc t) ≠ c' := by
      intro heq
      have hcast : Fin.castSucc t = Fin.castSucc j := by
        have h1 : Fin.castSucc t = e c' := by
          calc Fin.castSucc t = e (e (Fin.castSucc t)) := by
                rw [Equiv.swap_apply_self]
            _ = e c' := by rw [heq]
        have h2 : Fin.castSucc j = e c' := by
          calc Fin.castSucc j = e (e (Fin.castSucc j)) := by
                rw [Equiv.swap_apply_self]
            _ = e c' := by rw [h_ej]
        exact h1.trans h2.symm
      exact htne (Fin.castSucc_inj.mp hcast)
    have hdrop_v : drop_pos v c' = r := (Finset.mem_filter.mp hvL).2
    have hdrop_0 : drop_pos v0 c' = r := (Finset.mem_filter.mp hv0).2
    have hu := congrFun hdrop_v ⟨e (Fin.castSucc t), hne_coord⟩
    have hz := congrFun hdrop_0 ⟨e (Fin.castSucc t), hne_coord⟩
    change (projLast (permEmb e v)).1 t =
      (projLast (permEmb e v0)).1 t
    rw [hcoords t, hcoord0]
    exact (by simpa [drop_pos] using hu.trans hz.symm)
  refine ⟨hRsub, hRcard, ⟨root, ?_⟩⟩
  intro w hw
  obtain ⟨v, hvL, rfl⟩ := Finset.mem_image.mp hw
  exact Finset.mem_filter.mpr ⟨hslice_mem v hvL, hconstant v hvL⟩

lemma lineMax_le_lineMax_slice {n K : ℕ} (P : Finset (ArrVertex n (K + 1)))
    (c0 c' : Fin (K + 1)) (hc' : c' ≠ c0)
    (r : {x : Fin (K + 1) // x ≠ c'} → Fin n)
    (hmax : lineMax P c' = (lineFiber P c' r).card)
    (hL : (lineFiber P c' r).Nonempty) :
    lineMax P c' ≤
      lineMax (sliceAt (rotToLast c0 P) (r ⟨c0, Ne.symm hc'⟩))
        ((dirEquiv c0).symm ⟨c', hc'⟩) := by
  classical
  let e : Fin (K + 1) ≃ Fin (K + 1) := Equiv.swap (Fin.last K) c0
  let s : Fin n := r ⟨c0, Ne.symm hc'⟩
  let j : Fin K := (dirEquiv c0).symm ⟨c', hc'⟩
  have h := lineInSlice P c0 c' hc' r hL
  dsimp only at h
  obtain ⟨hRsub, hRcard, root, hRfib⟩ := h
  let L := lineFiber P c' r
  let R := L.image (fun v => projLast (permEmb e v))
  have hRne : R.Nonempty := hL.image _
  have hfiber_card_le : (lineFiber (sliceAt (rotToLast c0 P) s) j root).card ≤
      lineMax (sliceAt (rotToLast c0 P) s) j := by
    obtain ⟨w, hwR⟩ := hRne
    have hwfib := hRfib hwR
    have hdropw : drop_pos w j = root := (Finset.mem_filter.mp hwfib).2
    have hwS : w ∈ sliceAt (rotToLast c0 P) s := (Finset.mem_filter.mp hwfib).1
    have hroot_mem : root ∈ (sliceAt (rotToLast c0 P) s).image (fun v => drop_pos v j) :=
      Finset.mem_image.mpr ⟨w, hwS, hdropw⟩
    unfold lineMax
    have := Finset.le_sup
      (f := fun rr => ((sliceAt (rotToLast c0 P) s).filter
        (fun v => drop_pos v j = rr)).card)
      (s := (sliceAt (rotToLast c0 P) s).image (fun v => drop_pos v j)) hroot_mem
    simpa [lineFiber] using this
  calc lineMax P c' = L.card := hmax
    _ = R.card := hRcard.symm
    _ ≤ (lineFiber (sliceAt (rotToLast c0 P) s) j root).card := Finset.card_le_card hRfib
    _ ≤ lineMax (sliceAt (rotToLast c0 P) s) j := hfiber_card_le

lemma card_sliceAt_le_card {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (s : Fin n) : (sliceAt S s).card ≤ S.card :=
  (card_sliceAt_le_pool S s).trans (card_pool_le S)

/-- Auxiliary long-lines estimate with a general one-direction line bound
`T_c - 1 ≤ A + B a^(1/k) + C δ_c`. -/
lemma longLines_aux_gen (k0 : ℕ) (hk0 : 2 ≤ k0) (A B C : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbound : ∀ {n K : ℕ} (P : Finset (ArrVertex n (K + 1))), 1 ≤ K →
      1 ≤ P.card → ∀ c : Fin (K + 1),
      ((lineMax P c - 1 : ℕ) : ℝ) ≤
        A + B * (P.card : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) +
          C * (deltaLast (rotToLast c P) : ℝ)) :
    ∀ (h : ℕ) {n k : ℕ} (P : Finset (ArrVertex n k)) (R : ℕ)
      (H : Finset (Fin k)),
      H.card = h → 2 ≤ k → 1 ≤ P.card → P.card ≤ R →
      k0 ≤ k - h + 1 →
      ((∑ c ∈ H, (lineMax P c - 1 : ℕ)) : ℝ) ≤
        (h : ℝ) * (A + B * (R : ℝ) ^ (1 / (k0 : ℝ))) +
          C * (deltaDef P : ℝ) := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro n k P R H hHcard hk hP1 hPR hdim
    by_cases hH0 : H = ∅
    · subst hH0
      have hh0 : h = 0 := by simp at hHcard ⊢; omega
      subst hh0
      simp only [Finset.sum_empty, Nat.cast_zero, zero_mul, zero_add]
      exact mul_nonneg hC (by positivity)
    · have hHne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH0
      have hpos : 0 < h := by
        rw [← hHcard]
        exact Finset.card_pos.mpr hHne
      obtain ⟨c0, hc0⟩ := hHne
      have hrest_card : (H.erase c0).card = h - 1 := by
        rw [Finset.card_erase_of_mem hc0, hHcard]
      obtain ⟨K, hk_eq⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
      subst hk_eq
      have hK1 : 1 ≤ K := by omega
      have hPne : P.Nonempty := Finset.card_pos.mp hP1
      have hR1 : 1 ≤ R := le_trans hP1 hPR
      have hR1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      obtain ⟨vdef, hvdef⟩ := hPne
      have hPne2 : P.Nonempty := ⟨vdef, hvdef⟩
      have hnpos : 0 < n := by
        have := (vdef.1 ⟨0, by omega⟩).isLt; omega
      let defaultSym : Fin n := ⟨0, hnpos⟩
      let rfun (c : Fin (K + 1)) : {x : Fin (K + 1) // x ≠ c} → Fin n :=
        if hc : c ∈ H then
          Classical.choose (exists_lineFiber_card_eq_lineMax P c hPne2)
        else fun _ => defaultSym
      have hr_spec : ∀ c ∈ H,
          rfun c ∈ P.image (fun v => drop_pos v c) ∧
          lineMax P c = (lineFiber P c (rfun c)).card := by
        intro c hc
        simp only [rfun, hc, dite_true]
        exact Classical.choose_spec (exists_lineFiber_card_eq_lineMax P c hPne2)
      have hr_nonempty : ∀ c ∈ H, (lineFiber P c (rfun c)).Nonempty := by
        intro c hc
        obtain ⟨hrmem, -⟩ := hr_spec c hc
        obtain ⟨v, hv, hvd⟩ := Finset.mem_image.mp hrmem
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvd⟩⟩
      have hc0_bound : ((lineMax P c0 - 1 : ℕ) : ℝ) ≤
          A + B * (R : ℝ) ^ (1 / (k0 : ℝ)) +
            C * (deltaLast (rotToLast c0 P) : ℝ) := by
        have hbase := hbound (K := K) P hK1 hP1 c0
        have hexp_le : (P.card : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) ≤
            (R : ℝ) ^ (1 / (k0 : ℝ)) := by
          have hcardR : (P.card : ℝ) ≤ (R : ℝ) := by exact_mod_cast hPR
          have hP0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
          have hstep1 : (P.card : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) ≤
              (R : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow hP0 hcardR (by positivity)
          have hk0_le_k : k0 ≤ K + 1 := by omega
          have hexp2 : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ 1 / (k0 : ℝ) := by
            have hkpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
            have hk0pos : (0 : ℝ) < (k0 : ℝ) := by positivity
            have hk0leR : (k0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hk0_le_k
            exact one_div_le_one_div_of_le hk0pos hk0leR
          have hstep2 : (R : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) ≤
              (R : ℝ) ^ (1 / (k0 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hR1R hexp2
          exact hstep1.trans hstep2
        have hBmul := mul_le_mul_of_nonneg_left hexp_le hB
        linarith [hbase, hBmul]
      let e : Fin (K + 1) ≃ Fin (K + 1) := Equiv.swap (Fin.last K) c0
      let rotP := rotToLast c0 P
      let Hrest := H.erase c0
      let sym (c : Fin (K + 1)) : Fin n :=
        if hc : c = c0 then defaultSym
        else rfun c ⟨c0, Ne.symm hc⟩
      let dir (c : Fin (K + 1)) : Fin K :=
        if hc : c = c0 then ⟨0, by omega⟩
        else (dirEquiv c0).symm ⟨c, hc⟩
      have hs_dir_ne : ∀ c ∈ Hrest, c ≠ c0 := fun c hc => (Finset.mem_erase.mp hc).1
      have hsym_eq : ∀ c (hc : c ∈ Hrest),
          sym c = rfun c ⟨c0, Ne.symm (hs_dir_ne c hc)⟩ := by
        intro c hc
        dsimp [sym]
        rw [dite_eq_right (hs_dir_ne c hc)]
      have hdir_eq : ∀ c (hc : c ∈ Hrest),
          dir c = (dirEquiv c0).symm ⟨c, hs_dir_ne c hc⟩ := by
        intro c hc
        dsimp [dir]
        rw [dite_eq_right (hs_dir_ne c hc)]
      let Hs (s : Fin n) : Finset (Fin K) :=
        (Hrest.filter (fun c => sym c = s)).image dir
      have hHs_card : ∀ s : Fin n, (Hs s).card =
          (Hrest.filter (fun c => sym c = s)).card := by
        intro s
        refine Finset.card_image_of_injOn ?_
        intro a ha b hb hab
        have haR : a ∈ Hrest := (Finset.mem_filter.mp ha).1
        have hbR : b ∈ Hrest := (Finset.mem_filter.mp hb).1
        dsimp [dir] at hab
        rw [dite_eq_right (hs_dir_ne a haR), dite_eq_right (hs_dir_ne b hbR)] at hab
        have hsub := (dirEquiv c0).symm.injective hab
        exact congrArg Subtype.val hsub
      have hinj_dir_filter : ∀ s : Fin n,
          Set.InjOn dir ((Hrest.filter (fun c => sym c = s) : Finset (Fin (K + 1))) : Set _) := by
        intro s a ha b hb hab
        have haR : a ∈ Hrest := (Finset.mem_filter.mp ha).1
        have hbR : b ∈ Hrest := (Finset.mem_filter.mp hb).1
        dsimp [dir] at hab
        rw [dite_eq_right (hs_dir_ne a haR), dite_eq_right (hs_dir_ne b hbR)] at hab
        have hsub := (dirEquiv c0).symm.injective hab
        exact congrArg Subtype.val hsub
      have hsum_cards : (∑ s : Fin n, (Hs s).card) = h - 1 := by
        have hcf := Finset.card_eq_sum_card_fiberwise
          (f := sym) (s := Hrest) (t := (Finset.univ : Finset (Fin n)))
          (fun x _ => Finset.mem_univ (sym x))
        calc (∑ s : Fin n, (Hs s).card)
            = ∑ s : Fin n, (Hrest.filter (fun c => sym c = s)).card := by
                apply Finset.sum_congr rfl; intro s _; exact hHs_card s
          _ = Hrest.card := hcf.symm
          _ = h - 1 := hrest_card
      have hdir_bound : ∀ c ∈ Hrest,
          lineMax P c ≤ lineMax (sliceAt rotP (sym c)) (dir c) := by
        intro c hc
        have hcH : c ∈ H := Finset.mem_of_mem_erase hc
        have hne : c ≠ c0 := hs_dir_ne c hc
        have hsym : sym c = rfun c ⟨c0, Ne.symm hne⟩ := hsym_eq c hc
        have hdir : dir c = (dirEquiv c0).symm ⟨c, hne⟩ := hdir_eq c hc
        rw [hsym, hdir]
        obtain ⟨-, hmaxc⟩ := hr_spec c hcH
        exact lineMax_le_lineMax_slice P c0 c hne (rfun c) hmaxc (hr_nonempty c hcH)
      -- sum `Hrest` and regroup by slices
      have hnat_rest : (∑ c ∈ Hrest, (lineMax P c - 1 : ℕ)) ≤
          ∑ s : Fin n, ∑ j ∈ Hs s, (lineMax (sliceAt rotP s) j - 1 : ℕ) := by
        have h1 : (∑ c ∈ Hrest, (lineMax P c - 1 : ℕ)) ≤
            ∑ c ∈ Hrest,
              (lineMax (sliceAt rotP (sym c)) (dir c) - 1 : ℕ) := by
          apply Finset.sum_le_sum
          intro c hc
          exact Nat.sub_le_sub_right (hdir_bound c hc) 1
        refine le_trans h1 ?_
        rw [← Finset.sum_fiberwise Hrest sym
          (fun c => (lineMax (sliceAt rotP (sym c)) (dir c) - 1 : ℕ))]
        apply Finset.sum_le_sum
        intro s hs
        have himg : (Hrest.filter (fun c => sym c = s)).image dir = Hs s := rfl
        rw [← himg, Finset.sum_image (hinj_dir_filter s)]
        apply Finset.sum_le_sum
        intro c hc
        have hsymc : sym c = s := (Finset.mem_filter.mp hc).2
        rw [hsymc]
      have hslice_bounds : ∀ s : Fin n,
          ((∑ j ∈ Hs s, (lineMax (sliceAt rotP s) j - 1 : ℕ)) : ℝ) ≤
            ((Hs s).card : ℝ) * (A + B * (R : ℝ) ^ (1 / (k0 : ℝ))) +
              C * (deltaDef (sliceAt rotP s) : ℝ) := by
        intro s
        by_cases hs0 : Hs s = ∅
        · have hsum0 : (∑ j ∈ Hs s, (lineMax (sliceAt rotP s) j - 1 : ℕ)) = 0 := by
            simp [hs0]
          have hsum0R : (∑ j ∈ Hs s, ((lineMax (sliceAt rotP s) j - 1 : ℕ) : ℝ)) = 0 := by
            rw [← Nat.cast_sum, hsum0]
            norm_num
          rw [hsum0R]
          have hdelta : (0 : ℝ) ≤ (deltaDef (sliceAt rotP s) : ℝ) := by positivity
          have hcard0 : ((Hs s).card : ℝ) = 0 := by rw [hs0]; simp
          rw [hcard0]
          simp only [zero_mul, zero_add]
          exact mul_nonneg hC hdelta
        · have hsne : (Hs s).Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
          have hcard_lt : (Hs s).card < h := by
            have hle : (Hs s).card ≤ (Hrest.filter (fun c => sym c = s)).card :=
              le_of_eq (hHs_card s)
            have hle2 : (Hrest.filter (fun c => sym c = s)).card ≤ Hrest.card :=
              Finset.card_filter_le _ _
            rw [hrest_card] at hle2
            omega
          have hcard_le_hrest : (Hs s).card ≤ h - 1 := by
            have hle : (Hs s).card ≤ (Hrest.filter (fun c => sym c = s)).card :=
              le_of_eq (hHs_card s)
            exact le_trans hle (Finset.card_filter_le _ _) |>.trans_eq hrest_card
          have hslice_nonempty : 1 ≤ (sliceAt rotP s).card := by
            obtain ⟨j, hj⟩ := hsne
            have hjmem : j ∈ Hs s := hj
            dsimp [Hs] at hjmem
            obtain ⟨c, hcF, rfl⟩ := Finset.mem_image.mp hjmem
            have hcR : c ∈ Hrest := (Finset.mem_filter.mp hcF).1
            have hcH : c ∈ H := Finset.mem_of_mem_erase hcR
            have hne : c ≠ c0 := hs_dir_ne c hcR
            have hline := lineInSlice P c0 c hne (rfun c) (hr_nonempty c hcH)
            obtain ⟨hRsub, hRcard, root, -⟩ := hline
            obtain ⟨w, hw⟩ := hr_nonempty c hcH
            have hmemR : projLast (permEmb e w) ∈
                (lineFiber P c (rfun c)).image (fun v => projLast (permEmb e v)) :=
              Finset.mem_image.mpr ⟨w, hw, rfl⟩
            have hmemSlice := hRsub hmemR
            have hsymc : sym c = s := (Finset.mem_filter.mp hcF).2
            have hlineSym : rfun c ⟨c0, Ne.symm hne⟩ = s := by
              rw [← hsymc]
              exact (hsym_eq c hcR).symm
            -- unfold lineInSlice's s def
            have hmemSlice' : projLast (permEmb e w) ∈
                sliceAt (rotToLast c0 P) (rfun c ⟨c0, Ne.symm hne⟩) := by
              simpa using hmemSlice
            rw [hlineSym] at hmemSlice'
            have hcardpos : 0 < (sliceAt rotP s).card :=
              Finset.card_pos.mpr ⟨projLast (permEmb e w), by
                simpa [rotP, e] using hmemSlice'⟩
            omega
          have hK2 : 2 ≤ K := by
            have hh1 : 1 ≤ Hrest.card := Finset.card_pos.mpr (by
              obtain ⟨j, hj⟩ := hsne
              dsimp [Hs] at hj
              obtain ⟨c, hcF, -⟩ := Finset.mem_image.mp hj
              exact ⟨c, (Finset.mem_filter.mp hcF).1⟩)
            rw [hrest_card] at hh1
            have hk0leK : k0 ≤ K := by
              have := hdim
              omega
            omega
          have hslice_card_le_R : (sliceAt rotP s).card ≤ R := by
            have h1 : (sliceAt rotP s).card ≤ rotP.card := card_sliceAt_le_card rotP s
            have h2 : rotP.card = P.card := by
              dsimp [rotP, rotToLast]
              exact Finset.card_map _
            omega
          have hdim_slice : k0 ≤ K - (Hs s).card + 1 := by
            have := hdim
            omega
          have hcall := ih (Hs s).card hcard_lt
            (P := sliceAt rotP s) (R := R) (H := Hs s) rfl hK2 hslice_nonempty
            hslice_card_le_R hdim_slice
          simpa [rotP] using hcall
      -- sum slice bounds
      have hsum_slice : ((∑ s : Fin n,
            ∑ j ∈ Hs s, (lineMax (sliceAt rotP s) j - 1 : ℕ)) : ℝ) ≤
          ((h - 1 : ℕ) : ℝ) * (A + B * (R : ℝ) ^ (1 / (k0 : ℝ))) +
            C * (∑ s : Fin n, deltaDef (sliceAt rotP s) : ℕ) := by
        have hreal := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun s _ => hslice_bounds s)
        rw [Finset.sum_add_distrib] at hreal
        have hsumcard : (∑ s : Fin n, ((Hs s).card : ℝ)) = ((h - 1 : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, hsum_cards]
        have hsumdelta : (∑ s : Fin n, (deltaDef (sliceAt rotP s) : ℝ)) =
            ((∑ s : Fin n, deltaDef (sliceAt rotP s) : ℕ) : ℝ) := by
          norm_cast
        rw [← Finset.sum_mul, hsumcard] at hreal
        rw [← Finset.mul_sum, hsumdelta] at hreal
        exact hreal
      -- extract the sum of slice deficits from the decomposition
      have hdecomp := deltaLast_rotToLast_decomp c0 P
      have hslice_sum_le : (∑ s : Fin n, deltaDef (sliceAt rotP s)) ≤
          deltaDef P - deltaLast (rotToLast c0 P) := by
        dsimp [rotP]
        have h := deltaDef_last_decomposition (rotToLast c0 P)
        omega
      have hcast_delta : ((∑ s : Fin n, deltaDef (sliceAt rotP s) : ℕ) : ℝ) ≤
          (deltaDef P : ℝ) - (deltaLast (rotToLast c0 P) : ℝ) := by
        have hd := deltaDef_last_decomposition (rotToLast c0 P)
        have hle : deltaLast (rotToLast c0 P) ≤ deltaDef P := by omega
        have hsub : ((deltaDef P - deltaLast (rotToLast c0 P) : ℕ) : ℝ) =
            (deltaDef P : ℝ) - (deltaLast (rotToLast c0 P) : ℝ) :=
          Nat.cast_sub hle
        have hRle : ((∑ s : Fin n, deltaDef (sliceAt (rotToLast c0 P) s) : ℕ) : ℝ) ≤
            ((deltaDef P - deltaLast (rotToLast c0 P) : ℕ) : ℝ) := by
          exact_mod_cast hslice_sum_le
        dsimp [rotP]
        linarith
      have hrest_bound : ((∑ c ∈ Hrest, (lineMax P c - 1 : ℕ)) : ℝ) ≤
          ((h - 1 : ℕ) : ℝ) * (A + B * (R : ℝ) ^ (1 / (k0 : ℝ))) +
            C * ((deltaDef P : ℝ) - (deltaLast (rotToLast c0 P) : ℝ)) := by
        have hnat := hnat_rest
        have hnatR : ((∑ c ∈ Hrest, (lineMax P c - 1 : ℕ)) : ℝ) ≤
            ((∑ s : Fin n, ∑ j ∈ Hs s, (lineMax (sliceAt rotP s) j - 1 : ℕ)) : ℝ) := by
          exact_mod_cast hnat
        have hCmul := mul_le_mul_of_nonneg_left hcast_delta hC
        linarith [hsum_slice, hnatR, hCmul]
      -- add the `c0` term
      have hsplit : (∑ c ∈ H, (lineMax P c - 1 : ℕ)) =
          (lineMax P c0 - 1 : ℕ) + ∑ c ∈ Hrest, (lineMax P c - 1 : ℕ) := by
        dsimp [Hrest]
        rw [Finset.add_sum_erase H (fun c => (lineMax P c - 1 : ℕ)) hc0]
      have hsplitR : ((∑ c ∈ H, (lineMax P c - 1 : ℕ)) : ℝ) =
          ((lineMax P c0 - 1 : ℕ) : ℝ) +
            ((∑ c ∈ Hrest, (lineMax P c - 1 : ℕ)) : ℝ) := by
        exact_mod_cast hsplit
      have hhR : (h : ℝ) = ((h - 1 : ℕ) : ℝ) + 1 := by
        have hh1 : 1 ≤ h := by omega
        have := Nat.sub_add_cancel hh1
        exact_mod_cast (by omega : h = (h - 1) + 1)
      rw [hsplitR]
      have hsum_bounds := add_le_add hc0_bound hrest_bound
      calc ((lineMax P c0 - 1 : ℕ) : ℝ) +
            ((∑ c ∈ Hrest, (lineMax P c - 1 : ℕ)) : ℝ)
          ≤ (A + B * (R : ℝ) ^ (1 / (k0 : ℝ)) +
                C * (deltaLast (rotToLast c0 P) : ℝ)) +
              (((h - 1 : ℕ) : ℝ) * (A + B * (R : ℝ) ^ (1 / (k0 : ℝ))) +
                C * ((deltaDef P : ℝ) - (deltaLast (rotToLast c0 P) : ℝ))) := hsum_bounds
        _ = (((h - 1 : ℕ) : ℝ) + 1) *
              (A + B * (R : ℝ) ^ (1 / (k0 : ℝ))) +
                C * (deltaDef P : ℝ) := by ring
        _ = (h : ℝ) * (A + B * (R : ℝ) ^ (1 / (k0 : ℝ))) +
                C * (deltaDef P : ℝ) := by rw [hhR]

lemma lineMax_sub_one_le_slices_bound {n K : ℕ} (hK : 1 ≤ K)
    (P : Finset (ArrVertex n (K + 1))) (hP : 1 ≤ P.card) (c : Fin (K + 1)) :
    ((lineMax P c - 1 : ℕ) : ℝ) ≤
      2 + 8 * (P.card : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) +
        8 * (deltaLast (rotToLast c P) : ℝ) :=
  lineMax_le_slices_bound (n := n) (K := K) hK P hP c

/-- Auxiliary long-lines estimate with Lemma 8's fixed constants. -/
lemma longLines_aux (k0 : ℕ) (hk0 : 2 ≤ k0) :
    ∀ (h : ℕ) {n k : ℕ} (P : Finset (ArrVertex n k)) (R : ℕ)
      (H : Finset (Fin k)),
      H.card = h → 2 ≤ k → 1 ≤ P.card → P.card ≤ R →
      k0 ≤ k - h + 1 →
      ((∑ c ∈ H, (lineMax P c - 1 : ℕ)) : ℝ) ≤
        (h : ℝ) * (2 + 8 * (R : ℝ) ^ (1 / (k0 : ℝ))) +
          8 * (deltaDef P : ℝ) :=
  longLines_aux_gen k0 hk0 2 8 8 (by norm_num) (by norm_num)
    (fun P hK hP c => lineMax_sub_one_le_slices_bound hK P hP c)

lemma nat_sq_le_two_pow (k : ℕ) (hk : 5 ≤ k) : k ^ 2 ≤ 2 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hk3 : 3 ≤ k := by omega
      have hkey : k ^ 2 + 2 * k + 1 ≤ 2 * k ^ 2 := by nlinarith
      have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by
        have expand : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
        omega
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hsq
        _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 2) := by
            rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
            ring

lemma nat_le_two_rpow (k : ℕ) (hk : 5 ≤ k) :
    (k : ℝ) ≤ (2 : ℝ) ^ (((k : ℝ) + 1) / 2) := by
  have hnat := nat_sq_le_two_pow k hk
  have hnatR : ((k ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hnatR
  set A : ℝ := (2 : ℝ) ^ (((k : ℝ) + 1) / 2) with hAdef
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
  have hA2 : A ^ 2 = (2 : ℝ) ^ (k + 1 : ℕ) := by
    dsimp [A]
    have h1 : ((2 : ℝ) ^ (((k : ℝ) + 1) / 2)) ^ 2 =
        ((2 : ℝ) ^ (((k : ℝ) + 1) / 2)) ^ (2 : ℝ) :=
      (Real.rpow_natCast ((2 : ℝ) ^ (((k : ℝ) + 1) / 2)) 2).symm
    rw [h1]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (((k : ℝ) + 1) / 2) * 2 = (k : ℝ) + 1 := by ring
    rw [h2]
    rw [← Real.rpow_natCast (2 : ℝ) (k + 1)]
    congr 1
    push_cast
    ring
  have hsqR : (k : ℝ) ^ 2 ≤ A ^ 2 := by
    rw [hA2]
    exact hnatR
  exact le_of_sq_le_sq hsqR hA0

lemma num_bound_large (k R : ℕ) (hk : 5 ≤ k) (hR : 2 ^ (k + 1) ≤ R) :
    2 * (k : ℝ) + 8 * (k : ℝ) * (R : ℝ) ^ (1 / ((k / 2 + 1 : ℕ) : ℝ)) ≤
      44 * (R : ℝ) ^ (1 / (2 : ℝ)) := by
  have hR1 : 1 ≤ R := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  set S : ℝ := (R : ℝ) ^ (1 / (2 : ℝ)) with hSdef
  have hS1 : 1 ≤ S := by
    dsimp [S]
    exact Real.one_le_rpow (by exact_mod_cast hR1) (by norm_num)
  have hSpos : 0 < S := lt_of_lt_of_le (by norm_num) hS1
  set k0 : ℕ := k / 2 + 1 with hk0def
  have hk0pos : (0 : ℝ) < (k0 : ℝ) := by exact_mod_cast (show 0 < k0 by omega)
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk0_le : (k : ℝ) + 1 ≤ 2 * (k0 : ℝ) := by
    have : k + 1 ≤ 2 * k0 := by omega
    exact_mod_cast this
  have hexp_le : (1 : ℝ) / (k0 : ℝ) ≤ 2 / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ hk0pos hk1pos]
    linarith [hk0_le]
  -- lower bound `2^((k+1)/2) ≤ S`
  have h2leR : (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hR
  have hS_lower : (2 : ℝ) ^ (((k : ℝ) + 1) / 2) ≤ S := by
    dsimp [S]
    have h := Real.rpow_le_rpow (by positivity) h2leR (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ))
    have hlhs : ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ (1 / (2 : ℝ)) =
        (2 : ℝ) ^ (((k : ℝ) + 1) / 2) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rwa [hlhs] at h
  -- bound `(R)^(1/k0)` relative to `S`
  set c : ℝ := (2 : ℝ) ^ (2 - ((k : ℝ) + 1) / 2) with hcdef
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hexp_nonpos : (1 : ℝ) / (k0 : ℝ) - 1 / (2 : ℝ) ≤ 0 := by
    have : (1 : ℝ) / (k0 : ℝ) ≤ 1 / 2 := by
      have hk0ge : 2 ≤ k0 := by omega
      have hk0geR : (2 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hk0ge
      have h2pos : (0 : ℝ) < (k0 : ℝ) := hk0pos
      rw [div_le_div_iff₀ h2pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have hR_rel : (R : ℝ) ^ (1 / (k0 : ℝ)) ≤ c * S := by
    have hadd : (R : ℝ) ^ (1 / (k0 : ℝ)) =
        (R : ℝ) ^ (1 / (2 : ℝ)) *
          (R : ℝ) ^ ((1 : ℝ) / (k0 : ℝ) - 1 / (2 : ℝ)) := by
      rw [← Real.rpow_add hRpos]
      congr 1; ring
    rw [hadd, ← hSdef]
    have hL : ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ≤ (R : ℝ) := h2leR
    have hLpos : (0 : ℝ) < (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := by positivity
    have hpow := Real.rpow_le_rpow_of_nonpos hLpos hL hexp_nonpos
    have hlow : ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / (k0 : ℝ) - 1 / 2) ≤ c := by
      dsimp [c]
      have hstep : (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / (k0 : ℝ) - 1 / 2)) =
          (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (k0 : ℝ) - 1 / 2)) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hstep]
      have hbase : (1 : ℝ) ≤ 2 := by norm_num
      have hexp_bound : ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (k0 : ℝ) - 1 / 2) ≤
          2 - ((k : ℝ) + 1) / 2 := by
        have hmul : ((k + 1 : ℕ) : ℝ) * (1 / (k0 : ℝ)) ≤ 2 := by
          have hk1R : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          calc ((k + 1 : ℕ) : ℝ) * (1 / (k0 : ℝ))
              = ((k : ℝ) + 1) * (1 / (k0 : ℝ)) := by rw [hk1R]
            _ ≤ ((k : ℝ) + 1) * (2 / ((k : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hexp_le (le_of_lt hk1pos)
            _ = 2 := by field_simp
        have hk1R : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        have hmul' : ((k : ℝ) + 1) * (1 / (k0 : ℝ)) ≤ 2 := by
          simpa [hk1R] using hmul
        rw [hk1R]
        calc ((k : ℝ) + 1) * ((1 : ℝ) / (k0 : ℝ) - 1 / 2)
            = ((k : ℝ) + 1) * (1 / (k0 : ℝ)) - ((k : ℝ) + 1) / 2 := by ring
          _ ≤ 2 - ((k : ℝ) + 1) / 2 := by linarith [hmul']
      exact Real.rpow_le_rpow_of_exponent_le hbase hexp_bound
    have hlowR := le_trans hpow hlow
    calc S * (R : ℝ) ^ ((1 : ℝ) / (k0 : ℝ) - 1 / 2)
        ≤ S * c := mul_le_mul_of_nonneg_left hlowR (le_of_lt hSpos)
      _ = c * S := by ring
  -- bound `k * c ≤ 4`
  have hkc : (k : ℝ) * c ≤ 4 := by
    have hkpow := nat_le_two_rpow k hk
    calc (k : ℝ) * c
        ≤ (2 : ℝ) ^ (((k : ℝ) + 1) / 2) * c :=
          mul_le_mul_of_nonneg_right hkpow hc0
      _ = (2 : ℝ) ^ (((k : ℝ) + 1) / 2) * (2 : ℝ) ^ (2 - ((k : ℝ) + 1) / 2) := by
            rw [hcdef]
      _ = (2 : ℝ) ^ ((((k : ℝ) + 1) / 2) + (2 - ((k : ℝ) + 1) / 2)) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = (2 : ℝ) ^ (2 : ℝ) := by congr 1; ring
      _ = 4 := by
            rw [Real.rpow_two]
            norm_num
  -- assemble
  have hterm1 : 2 * (k : ℝ) ≤ 2 * (2 : ℝ) ^ (((k : ℝ) + 1) / 2) := by
    have := nat_le_two_rpow k hk
    linarith
  have hterm1S : 2 * (k : ℝ) ≤ 2 * S := by
    have h := mul_le_mul_of_nonneg_left hS_lower (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hterm2 : 8 * (k : ℝ) * (R : ℝ) ^ (1 / (k0 : ℝ)) ≤ 32 * S := by
    have h1 : (k : ℝ) * (R : ℝ) ^ (1 / (k0 : ℝ)) ≤ 4 * S := by
      calc (k : ℝ) * (R : ℝ) ^ (1 / (k0 : ℝ))
          ≤ (k : ℝ) * (c * S) := mul_le_mul_of_nonneg_left hR_rel (by positivity)
        _ = ((k : ℝ) * c) * S := by ring
        _ ≤ 4 * S := mul_le_mul_of_nonneg_right hkc (le_of_lt hSpos)
    have h8 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)
    linarith
  have hk0defeq : ((k / 2 + 1 : ℕ) : ℝ) = (k0 : ℝ) := by rw [← hk0def]
  have htotal : 2 * (k : ℝ) + 8 * (k : ℝ) * (R : ℝ) ^ (1 / (k0 : ℝ)) ≤ 34 * S := by
    linarith
  have h34 : 34 * S ≤ 44 * S := by nlinarith [hSpos]
  have hSback : S = (R : ℝ) ^ (1 / (2 : ℝ)) := rfl
  rw [hk0defeq]
  linarith [htotal, h34]

/-- **Lemma 9 (long lines).**
Let `k ≥ 2`, `R > 2^(k+1)`, and `P ⊆ A(n,k)` nonempty with `|P| ≤ R`.
Then the sum over all directions of `T_c - 1` is at most
`44 (√R + Δ(P))`. -/
theorem longLines_le {n k R : ℕ} (hk : 2 ≤ k)
    (P : Finset (ArrVertex n k)) (hP : 1 ≤ P.card) (hPR : P.card ≤ R)
    (hR : 2 ^ (k + 1) < R) :
    ((∑ c : Fin k, (lineMax P c - 1 : ℕ)) : ℝ) ≤
      44 * ((R : ℝ) ^ (1 / (2 : ℝ)) + (deltaDef P : ℝ)) := by
  classical
  have hR1 : 1 ≤ R := le_trans hP hPR
  have hR1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  set S : ℝ := (R : ℝ) ^ (1 / (2 : ℝ)) with hSdef
  have hS1 : 1 ≤ S := by
    dsimp [S]
    exact Real.one_le_rpow hR1R (by norm_num)
  have hDelta0 : (0 : ℝ) ≤ (deltaDef P : ℝ) := by positivity
  by_cases hk4 : k ≤ 4
  · -- small dimensions: apply the auxiliary bound to each singleton direction
    have hterm : ∀ c : Fin k,
        ((lineMax P c - 1 : ℕ) : ℝ) ≤ 2 + 8 * S + 8 * (deltaDef P : ℝ) := by
      intro c
      have h := longLines_aux 2 (by norm_num) 1 (P := P) (R := R)
        (H := ({c} : Finset (Fin k))) (by simp) hk hP hPR (by omega)
      have hsumc : (∑ x ∈ ({c} : Finset (Fin k)), (lineMax P x - 1 : ℕ)) =
          (lineMax P c - 1 : ℕ) := by simp
      have hsumcR : ((∑ x ∈ ({c} : Finset (Fin k)), (lineMax P x - 1 : ℕ)) : ℝ) =
          ((lineMax P c - 1 : ℕ) : ℝ) := by exact_mod_cast hsumc
      simpa [S, hSdef] using (by
        have := h; rw [hsumcR] at this; simpa using this)
    have hsum_le : ((∑ c : Fin k, (lineMax P c - 1 : ℕ)) : ℝ) ≤
        (k : ℝ) * (2 + 8 * S + 8 * (deltaDef P : ℝ)) := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
        (fun c _ => hterm c)
      have hL : ((∑ c : Fin k, (lineMax P c - 1 : ℕ)) : ℝ) =
          ∑ c : Fin k, ((lineMax P c - 1 : ℕ) : ℝ) := by
        norm_cast
      rw [hL]
      calc (∑ c : Fin k, ((lineMax P c - 1 : ℕ) : ℝ))
          ≤ ∑ _c : Fin k, (2 + 8 * S + 8 * (deltaDef P : ℝ)) := h
        _ = (k : ℝ) * (2 + 8 * S + 8 * (deltaDef P : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hkR : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
    have hk0R : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hnum : (k : ℝ) * (2 + 8 * S + 8 * (deltaDef P : ℝ)) ≤
        44 * (S + (deltaDef P : ℝ)) := by
      have hmulS : (k : ℝ) * S ≤ 4 * S := by
        exact mul_le_mul_of_nonneg_right hkR (le_of_lt (lt_of_lt_of_le (by norm_num) hS1))
      have hmulDel : (k : ℝ) * (deltaDef P : ℝ) ≤
          4 * (deltaDef P : ℝ) :=
        mul_le_mul_of_nonneg_right hkR hDelta0
      have hk2 : 2 * (k : ℝ) ≤ 8 := by linarith
      nlinarith [hmulS, hmulDel, hk2, hDelta0, hS1]
    linarith [hsum_le, hnum]
  · have hk5 : 5 ≤ k := by omega
    -- split directions into two halves
    set cut : ℕ := k / 2 + k % 2 with hcutdef
    have hk_mod_lt : k % 2 < 2 := Nat.mod_lt k (by norm_num)
    have hcut_eq : 2 * cut = k + k % 2 := by
      have h := Nat.div_add_mod k 2
      dsimp [cut]
      omega
    have hk_le_2cut : k ≤ 2 * cut := by omega
    let H1 : Finset (Fin k) := Finset.univ.filter (fun c => c.val < cut)
    let H2 : Finset (Fin k) := Finset.univ.filter (fun c => cut ≤ c.val)
    have hHunion : H1 ∪ H2 = (Finset.univ : Finset (Fin k)) := by
      ext c
      simp only [H1, H2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _; trivial
      · intro _
        by_cases hc : c.val < cut
        · exact Or.inl hc
        · exact Or.inr (by omega)
    have hHdisj : Disjoint H1 H2 := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      have h1 : c.val < cut := (Finset.mem_filter.mp hc1).2
      have h2 : cut ≤ c.val := (Finset.mem_filter.mp hc2).2
      omega
    have hH1card : H1.card ≤ cut := by
      have hinj : Set.InjOn (fun c : Fin k => c.val) (H1 : Set (Fin k)) :=
        fun a _ b _ h => Fin.ext h
      have hcard := Finset.card_image_of_injOn hinj
      have hsub : H1.image (fun c : Fin k => c.val) ⊆ Finset.range cut := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
      calc H1.card = (H1.image (fun c : Fin k => c.val)).card := hcard.symm
        _ ≤ (Finset.range cut).card := Finset.card_le_card hsub
        _ = cut := Finset.card_range cut
    have hH2card : H2.card ≤ cut := by
      have hinj : Set.InjOn (fun c : Fin k => c.val - cut) (H2 : Set (Fin k)) := by
        intro a ha b hb hab
        have haR : cut ≤ a.val := by
          have ha' : a ∈ H2 := ha
          exact (Finset.mem_filter.mp ha').2
        have hbR : cut ≤ b.val := by
          have hb' : b ∈ H2 := hb
          exact (Finset.mem_filter.mp hb').2
        apply Fin.ext
        have h1 : a.val = (a.val - cut) + cut := (Nat.sub_add_cancel haR).symm
        have h2 : b.val = (b.val - cut) + cut := (Nat.sub_add_cancel hbR).symm
        rw [h1, h2]
        change a.val - cut = b.val - cut at hab
        rw [hab]
      have hcard := Finset.card_image_of_injOn hinj
      have hsub : H2.image (fun c : Fin k => c.val - cut) ⊆ Finset.range cut := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        have hcv : cut ≤ c.val := (Finset.mem_filter.mp hc).2
        have hclt : c.val < k := c.isLt
        exact Finset.mem_range.mpr (by omega)
      calc H2.card = (H2.image (fun c : Fin k => c.val - cut)).card := hcard.symm
        _ ≤ (Finset.range cut).card := Finset.card_le_card hsub
        _ = cut := Finset.card_range cut
    have hcard_sum : H1.card + H2.card = k := by
      rw [← Finset.card_union_of_disjoint hHdisj, hHunion]
      simp
    set k0 : ℕ := k / 2 + 1 with hk0def
    have hk0ge : 2 ≤ k0 := by omega
    have hcut_le : cut ≤ k / 2 + 1 := by
      dsimp [cut]
      omega
    have hdim1 : k0 ≤ k - H1.card + 1 := by
      have := hH1card
      dsimp [k0]
      omega
    have hdim2 : k0 ≤ k - H2.card + 1 := by
      have := hH2card
      dsimp [k0]
      omega
    have hb1 := longLines_aux k0 hk0ge H1.card (P := P) (R := R) (H := H1)
      rfl hk hP hPR hdim1
    have hb2 := longLines_aux k0 hk0ge H2.card (P := P) (R := R) (H := H2)
      rfl hk hP hPR hdim2
    -- combine the two halves
    have hsplit_sum : ((∑ c : Fin k, (lineMax P c - 1 : ℕ)) : ℝ) =
        ((∑ c ∈ H1, (lineMax P c - 1 : ℕ)) : ℝ) +
          ((∑ c ∈ H2, (lineMax P c - 1 : ℕ)) : ℝ) := by
      have hnat : (∑ c : Fin k, (lineMax P c - 1 : ℕ)) =
          (∑ c ∈ H1, (lineMax P c - 1 : ℕ)) +
            (∑ c ∈ H2, (lineMax P c - 1 : ℕ)) := by
        rw [show (∑ c : Fin k, (lineMax P c - 1 : ℕ)) =
            ∑ c ∈ H1 ∪ H2, (lineMax P c - 1 : ℕ) by rw [hHunion]]
        exact Finset.sum_union hHdisj
      have hnatR := congrArg (fun z : ℕ => (z : ℝ)) hnat
      push_cast at hnatR
      exact hnatR
    have hsum_bound : ((∑ c : Fin k, (lineMax P c - 1 : ℕ)) : ℝ) ≤
        (k : ℝ) * (2 + 8 * (R : ℝ) ^ (1 / (k0 : ℝ))) +
          16 * (deltaDef P : ℝ) := by
      rw [hsplit_sum]
      have hsum12 := add_le_add hb1 hb2
      have hcardR : ((H1.card : ℝ) + (H2.card : ℝ)) = (k : ℝ) := by
        exact_mod_cast hcard_sum
      have hrewrite : ((H1.card : ℝ) * (2 + 8 * (R : ℝ) ^ (1 / (k0 : ℝ))) +
            8 * (deltaDef P : ℝ)) +
          ((H2.card : ℝ) * (2 + 8 * (R : ℝ) ^ (1 / (k0 : ℝ))) +
            8 * (deltaDef P : ℝ)) =
          (k : ℝ) * (2 + 8 * (R : ℝ) ^ (1 / (k0 : ℝ))) +
            16 * (deltaDef P : ℝ) := by
        calc ((H1.card : ℝ) * (2 + 8 * (R : ℝ) ^ (1 / (k0 : ℝ))) +
              8 * (deltaDef P : ℝ)) +
            ((H2.card : ℝ) * (2 + 8 * (R : ℝ) ^ (1 / (k0 : ℝ))) +
              8 * (deltaDef P : ℝ))
            = ((H1.card : ℝ) + (H2.card : ℝ)) *
                (2 + 8 * (R : ℝ) ^ (1 / (k0 : ℝ))) +
                16 * (deltaDef P : ℝ) := by ring
          _ = (k : ℝ) * (2 + 8 * (R : ℝ) ^ (1 / (k0 : ℝ))) +
                16 * (deltaDef P : ℝ) := by rw [hcardR]
      linarith [hsum12]
    have hnum := num_bound_large k R hk5 (le_of_lt hR)
    have hk0eq : ((k / 2 + 1 : ℕ) : ℝ) = (k0 : ℝ) := by rw [← hk0def]
    have hnum' : 2 * (k : ℝ) + 8 * (k : ℝ) * (R : ℝ) ^ (1 / (k0 : ℝ)) ≤
        44 * S := by
      simpa [hk0eq, S, hSdef] using hnum
    have hDelta16 : 16 * (deltaDef P : ℝ) ≤ 44 * (deltaDef P : ℝ) := by
      linarith [hDelta0]
    have hcombine : (k : ℝ) * (2 + 8 * (R : ℝ) ^ (1 / (k0 : ℝ))) +
          16 * (deltaDef P : ℝ) ≤
        44 * (S + (deltaDef P : ℝ)) := by
      have hexp : (k : ℝ) * (2 + 8 * (R : ℝ) ^ (1 / (k0 : ℝ))) =
          2 * (k : ℝ) + 8 * (k : ℝ) * (R : ℝ) ^ (1 / (k0 : ℝ)) := by ring
      rw [hexp]
      linarith [hnum', hDelta16]
    calc ((∑ c : Fin k, (lineMax P c - 1 : ℕ)) : ℝ)
        ≤ (k : ℝ) * (2 + 8 * (R : ℝ) ^ (1 / (k0 : ℝ))) +
            16 * (deltaDef P : ℝ) := hsum_bound
      _ ≤ 44 * (S + (deltaDef P : ℝ)) := hcombine
      _ = 44 * ((R : ℝ) ^ (1 / (2 : ℝ)) + (deltaDef P : ℝ)) := by rw [hSdef]

end

end Arrangement

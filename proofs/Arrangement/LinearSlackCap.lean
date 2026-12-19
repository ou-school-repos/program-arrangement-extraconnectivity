import Arrangement.BaseConnectivity
import Arrangement.LinearSlackArith
import Arrangement.LinearSlackBase
import Arrangement.SliceCascade
import Arrangement.KappaSizeCap

/-!
# Linear-slack vertex size cap, all `k ≥ 2`

In `A(m+k, k)`, if `2 |A| ≤ |V|`, `|N(A)| ≤ F` and `10 F < (m+1) m`, then
`3 (m+1)^k |A|^(k-1) ≤ 2^(k-2) F^k`.  Below `k = j + 2`.

Induction on `k` by slicing at the last coordinate.  Every slice satisfies the
induction hypothesis on its smaller side.  A slice whose small side is the
complement cannot coexist with one whose small side is `A`, and not all slices
can be of the first kind, so `A` is small in every slice.
-/

namespace Arrangement.LinearSlack

open Arrangement Arrangement.Cascade Arrangement.ExtraConnectivity Finset

/-- The external boundary as a set. -/
def nbr {n k : ℕ} (A : Finset (ArrVertex n k)) : Finset (ArrVertex n k) :=
  Finset.univ.filter (fun v => v ∉ A ∧ ∃ u ∈ A, arr_adjacent u v)

lemma card_nbr {n k : ℕ} (A : Finset (ArrVertex n k)) :
    (nbr A).card = external_neighbors A := rfl

/-- The part of `X` in the last-coordinate slice `s`, as words one shorter. -/
def pre {M K : ℕ} (s : Fin (M + 1)) (X : Finset (ArrVertex (M + 1) (K + 1))) :
    Finset (ArrVertex M K) :=
  Finset.univ.filter (fun v => liftSlice s v ∈ X)

lemma mem_pre {M K : ℕ} {s : Fin (M + 1)} {X : Finset (ArrVertex (M + 1) (K + 1))}
    {v : ArrVertex M K} : v ∈ pre s X ↔ liftSlice s v ∈ X := by
  simp [pre]

lemma exists_liftSlice {M K : ℕ} (s : Fin (M + 1)) (x : ArrVertex (M + 1) (K + 1))
    (hx : lastSym x = s) : ∃ v : ArrVertex M K, liftSlice s v = x := by
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp ((mem_liftSlice_image_iff s x).mpr hx)
  exact ⟨v, hv⟩

lemma card_pre {M K : ℕ} (s : Fin (M + 1)) (X : Finset (ArrVertex (M + 1) (K + 1))) :
    (pre s X).card = (X.filter (fun x => lastSym x = s)).card := by
  classical
  have himg : X.filter (fun x => lastSym x = s) = (pre s X).image (liftSlice s) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, mem_pre]
    constructor
    · rintro ⟨hx, hs⟩
      obtain ⟨v, rfl⟩ := exists_liftSlice s x hs
      exact ⟨v, hx, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, liftSlice_lastSym s v⟩
  rw [himg, Finset.card_image_of_injective _ (liftSlice_injective s)]

lemma sum_card_pre {M K : ℕ} (X : Finset (ArrVertex (M + 1) (K + 1))) :
    ∑ s : Fin (M + 1), (pre s X).card = X.card := by
  simp_rw [card_pre]
  exact (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (lastSym x))).symm

/-- Points of an injective family lying in one slice are bounded by that slice. -/
lemma card_filter_le_pre {M K : ℕ} {W : Type*} [Fintype W] (s : Fin (M + 1))
    (g : W → ArrVertex (M + 1) (K + 1)) (hg : Function.Injective g)
    (hs : ∀ w, lastSym (g w) = s) (X : Finset (ArrVertex (M + 1) (K + 1))) :
    (Finset.univ.filter (fun w => g w ∈ X)).card ≤ (pre s X).card := by
  classical
  rw [card_pre, ← Finset.card_image_of_injective _ hg]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, hs w⟩

lemma nbr_pre_subset {M K : ℕ} (s : Fin (M + 1)) (A : Finset (ArrVertex (M + 1) (K + 1))) :
    nbr (pre s A) ⊆ pre s (nbr A) := by
  intro v hv
  obtain ⟨-, hvA, u, hu, hadj⟩ := Finset.mem_filter.mp hv
  rw [mem_pre] at hvA hu ⊢
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hvA, _, hu, (arr_adjacent_liftSlice_iff s u v).mpr hadj⟩

/-- The far side of `A`: neither in `A` nor adjacent to it. -/
def far {n k : ℕ} (A : Finset (ArrVertex n k)) : Finset (ArrVertex n k) :=
  Finset.univ \ (A ∪ nbr A)

lemma nbr_far_subset {n k : ℕ} (A : Finset (ArrVertex n k)) : nbr (far A) ⊆ nbr A := by
  intro v hv
  obtain ⟨-, hvf, u, hu, hadj⟩ := Finset.mem_filter.mp hv
  have hv' : v ∈ A ∪ nbr A := by
    by_contra h
    exact hvf (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
  rcases Finset.mem_union.mp hv' with hvA | hvN
  · exfalso
    have hu' := (Finset.mem_sdiff.mp hu).2
    rw [Finset.mem_union, not_or] at hu'
    apply hu'.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.1, v, hvA, ?_⟩
    simpa [arr_adjacent, ne_comm] using hadj
  · exact hvN

lemma card_far_add {n k : ℕ} (A : Finset (ArrVertex n k)) :
    (far A).card + A.card + (nbr A).card = Fintype.card (ArrVertex n k) := by
  have hd : Disjoint A (nbr A) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_filter.mp hv').2.1 hv
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ nbr A))
  rw [Finset.card_union_of_disjoint hd, Finset.card_univ] at h
  unfold far
  omega

/-- A slice obeying the induction bound with boundary at most `F` is at most `F`,
and strictly smaller when `F > 0`. -/
lemma small_side {j m F f x : ℕ} (hF : 10 * F < (m + 1) * m) (hf : f ≤ F)
    (h : 3 * (m + 1) ^ (j + 2) * x ^ (j + 1) ≤ 2 ^ j * f ^ (j + 2)) :
    x ≤ F ∧ (0 < F → x < F) := by
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; omega
    · exact h0
  have h' : 3 * (m + 1) ^ (j + 2) * x ^ (j + 1) ≤ 2 ^ j * F ^ (j + 2) :=
    h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf _))
  have strict : 0 < F → x < F := by
    intro hF0
    by_contra hcon
    have hFx : F ≤ x := by omega
    have h1 : 3 * (m + 1) ^ (j + 2) * F ^ (j + 1) ≤ (2 ^ j * F) * F ^ (j + 1) :=
      calc 3 * (m + 1) ^ (j + 2) * F ^ (j + 1)
          ≤ 3 * (m + 1) ^ (j + 2) * x ^ (j + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hFx _)
        _ ≤ 2 ^ j * F ^ (j + 2) := h'
        _ = (2 ^ j * F) * F ^ (j + 1) := by ring
    have h2 : 3 * (m + 1) ^ (j + 2) ≤ 2 ^ j * F :=
      Nat.le_of_mul_le_mul_right h1 (pow_pos hF0 _)
    have h3 : 2 ^ j * F ≤ (m + 1) ^ (j + 2) := by
      have hF' : F ≤ (m + 1) ^ 2 := by
        have h5 : (m + 1) * m ≤ (m + 1) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      calc 2 ^ j * F ≤ (m + 1) ^ j * (m + 1) ^ 2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hF'
        _ = (m + 1) ^ (j + 2) := (pow_add _ _ _).symm
    have h4 : 0 < (m + 1) ^ (j + 2) := pow_pos (by omega) _
    omega
  refine ⟨?_, strict⟩
  rcases Nat.eq_zero_or_pos F with hF0 | hF0
  · have h0 : 3 * (m + 1) ^ (j + 2) * x ^ (j + 1) ≤ 0 := by
      simpa [hF0] using h'
    have hx0 : x ^ (j + 1) = 0 := by
      have hpos : 0 < 3 * (m + 1) ^ (j + 2) := Nat.mul_pos (by omega) (pow_pos (by omega) _)
      rcases Nat.eq_zero_or_pos (x ^ (j + 1)) with hz | hz
      · exact hz
      · have := Nat.mul_pos hpos hz
        omega
    have : x = 0 := eq_zero_of_pow_eq_zero hx0
    omega
  · exact (strict hF0).le

/-- Each projection word of a slice has `M + 1 - K` extensions, all in `A` or
next to it. -/
lemma mul_card_pre_le {M K : ℕ} (s : Fin (M + 1)) (A : Finset (ArrVertex (M + 1) (K + 1))) :
    (M + 1 - K) * (pre s A).card ≤ A.card + (nbr A).card := by
  classical
  set y : ArrVertex M K → ArrVertex (M + 1) K := fun v => projLast (liftSlice s v) with hy
  have hyinj : Function.Injective y := by
    intro u v h
    apply liftSlice_injective s
    exact eq_of_projLast_eq_of_lastSym_eq h (by rw [liftSlice_lastSym, liftSlice_lastSym])
  set T := (pre s A).sigma (fun v => Finset.univ.filter (fun t => Avoids t (y v))) with hT
  have hfib : ∀ v : ArrVertex M K,
      (Finset.univ.filter (fun t => Avoids t (y v))).card = M + 1 - K := by
    intro v
    have hcompl : Finset.univ.filter (fun t => Avoids t (y v)) =
        Finset.univ \ Finset.univ.image (y v).val := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_image]
      change (∀ i, (y v).val i ≠ t) ↔ ¬ ∃ i, (y v).val i = t
      simp
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ (y v).property, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  have hTcard : T.card = (M + 1 - K) * (pre s A).card := by
    rw [hT, Finset.card_sigma, Finset.sum_congr rfl (fun v _ => hfib v), Finset.sum_const,
      smul_eq_mul, Nat.mul_comm]
  set g : (Σ _ : ArrVertex M K, Fin (M + 1)) → ArrVertex (M + 1) (K + 1) := fun p =>
    if h : Avoids p.2 (y p.1) then appendLast (y p.1) p.2 h else liftSlice s p.1 with hg
  have hgval : ∀ p ∈ T, ∃ h : Avoids p.2 (y p.1), g p = appendLast (y p.1) p.2 h := by
    intro p hp
    have h : Avoids p.2 (y p.1) := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    exact ⟨h, by simp only [hg, dite_eq_left h]⟩
  have hmaps : ∀ p ∈ T, g p ∈ A ∪ nbr A := by
    intro p hp
    obtain ⟨h, hgp⟩ := hgval p hp
    have hbase : liftSlice s p.1 ∈ A := mem_pre.mp (Finset.mem_sigma.mp hp).1
    rw [Finset.mem_union]
    by_cases hA : g p ∈ A
    · exact Or.inl hA
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, _, hbase, ?_⟩
      apply adjacent_of_agree_off (Fin.last K)
      · intro e
        exact hA (e ▸ hbase)
      · intro q hq
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hq
        rw [hgp]
        simp [appendLast, hy, projLast]
  have hinj : Set.InjOn g T := by
    intro p hp q hq e
    obtain ⟨h1, hp'⟩ := hgval p hp
    obtain ⟨h2, hq'⟩ := hgval q hq
    rw [hp', hq'] at e
    have e1 := congrArg projLast e
    have e2 := congrArg lastSym e
    rw [projLast_appendLast, projLast_appendLast] at e1
    rw [lastSym_appendLast, lastSym_appendLast] at e2
    obtain ⟨v, t⟩ := p
    obtain ⟨w, u⟩ := q
    obtain rfl := hyinj e1
    subst e2
    rfl
  have h := Finset.card_le_card_of_injOn g hmaps hinj
  rw [hTcard] at h
  exact h.trans (Finset.card_union_le _ _)

-- The slice-matching argument has several nested finite-set cardinal rewrites.
set_option maxHeartbeats 400000 in
/-- **Linear-slack vertex size cap.** -/
theorem size_cap {m : ℕ} (j : ℕ) :
    ∀ F, 10 * F < (m + 1) * m → ∀ A : Finset (ArrVertex (m + j + 2) (j + 2)),
      2 * A.card ≤ Fintype.card (ArrVertex (m + j + 2) (j + 2)) → (nbr A).card ≤ F →
      3 * (m + 1) ^ (j + 2) * A.card ^ (j + 1) ≤ 2 ^ j * F ^ (j + 2) := by
  classical
  induction j with
  | zero =>
      intro F hF A hhalf hbd
      have hc : Fintype.card (ArrVertex (m + 0 + 2) (0 + 2)) = (m + 2) * (m + 1) := by
        rw [card_arrVertex_eq]
        simp [Nat.descFactorial_succ, Nat.mul_comm]
      rw [hc] at hhalf
      have h := size_cap_two (m := m) (F := F) A hhalf (by rwa [← card_nbr]) hF
      simpa using h
  | succ j ih =>
      intro F hF A0 hhalf hbd
      have hm : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; omega
        · exact h0
      let A : Finset (ArrVertex (m + j + 2 + 1) (j + 2 + 1)) := A0
      change 2 * A.card ≤ Fintype.card (ArrVertex (m + j + 2 + 1) (j + 2 + 1)) at hhalf
      change (nbr A).card ≤ F at hbd
      change 3 * (m + 1) ^ (j + 3) * A.card ^ (j + 2) ≤ 2 ^ (j + 1) * F ^ (j + 3)
      set c := Fintype.card (ArrVertex (m + j + 2) (j + 2)) with hc
      set a : Fin (m + j + 2 + 1) → Finset (ArrVertex (m + j + 2) (j + 2)) :=
        fun s => pre s A with ha
      set f : Fin (m + j + 2 + 1) → ℕ := fun s => (nbr (a s)).card with hf
      have hsumf : ∑ s, f s ≤ F := by
        calc ∑ s, f s ≤ ∑ s, (pre s (nbr A)).card :=
              Finset.sum_le_sum (fun s _ => Finset.card_le_card (nbr_pre_subset s A))
          _ = (nbr A).card := sum_card_pre _
          _ ≤ F := hbd
      have hfF : ∀ s, f s ≤ F := fun s =>
        (Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) (Finset.mem_univ s)).trans hsumf
      have hpart : ∀ s, (far (a s)).card + (a s).card + f s = c :=
        fun s => card_far_add (a s)
      have hsmallF : ∀ s, 10 * f s < (m + 1) * m := fun s => by
        have := hfF s
        omega
      have hlight : ∀ s, 2 * (a s).card ≤ c →
          3 * (m + 1) ^ (j + 2) * (a s).card ^ (j + 1) ≤ 2 ^ j * f s ^ (j + 2) :=
        fun s h => ih (f s) (hsmallF s) (a s) h le_rfl
      have hheavy : ∀ s, ¬ 2 * (a s).card ≤ c →
          3 * (m + 1) ^ (j + 2) * (far (a s)).card ^ (j + 1) ≤ 2 ^ j * f s ^ (j + 2) := by
        intro s h
        have := hpart s
        exact ih (f s) (hsmallF s) (far (a s)) (by omega)
          (Finset.card_le_card (nbr_far_subset _))
      have hcF : 10 * F < c := by
        have hp := Nat.pow_sub_le_descFactorial (m + j + 2) (j + 2)
        rw [← card_arrVertex_eq, ← hc, show m + j + 2 + 1 - (j + 2) = m + 1 by omega] at hp
        have h2 : (m + 1) ^ 2 ≤ (m + 1) ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : (m + 1) * m ≤ (m + 1) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      -- A slice with large `A` cannot coexist with one with small `A`.
      have hmix : ∀ h l, ¬ 2 * (a h).card ≤ c → 2 * (a l).card ≤ c → False := by
        intro h l hh hl
        have hne : l ≠ h := fun e => hh (e ▸ hl)
        obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hne
        let z : ArrVertex (m + j + 1) (j + 2) → ArrVertex (m + j + 2 + 1) (j + 2) := fun w =>
          ⟨fun i => h.succAbove (l'.succAbove (w.val i)),
            Fin.succAbove_right_injective.comp (Fin.succAbove_right_injective.comp w.property)⟩
        have hzh : ∀ w, Avoids h (z w) := fun w i => Fin.succAbove_ne _ _
        have hzl : ∀ w, Avoids l (z w) := by
          intro w i e
          rw [← hl'] at e
          exact Fin.succAbove_ne l' (w.val i) (Fin.succAbove_right_injective e)
        have hzinj : Function.Injective z := by
          intro u v e
          apply Subtype.ext
          funext i
          have := congrFun (congrArg Subtype.val e) i
          exact Fin.succAbove_right_injective (Fin.succAbove_right_injective this)
        let xh := fun w => appendLast (z w) h (hzh w)
        let xl := fun w => appendLast (z w) l (hzl w)
        have hxinj : ∀ (s) (hs : ∀ w, Avoids s (z w)),
            Function.Injective (fun w => appendLast (z w) s (hs w)) := by
          intro s hs u v e
          have := congrArg projLast e
          simp only [projLast_appendLast] at this
          exact hzinj this
        have hxhinj : Function.Injective xh := hxinj h hzh
        have hxlinj : Function.Injective xl := hxinj l hzl
        set P1 := Finset.univ.filter (fun w => xh w ∈ Finset.univ \ A) with hP1
        set P2 := Finset.univ.filter (fun w => xl w ∈ A) with hP2
        set P3 := Finset.univ.filter (fun w => xl w ∈ nbr A) with hP3
        have hcover : (Finset.univ : Finset (ArrVertex (m + j + 1) (j + 2))) ⊆ P1 ∪ P2 ∪ P3 := by
          intro w _
          simp only [Finset.mem_union, hP1, hP2, hP3, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_sdiff]
          by_cases hxhA : xh w ∈ A
          · by_cases hxlA : xl w ∈ A
            · exact Or.inl (Or.inr hxlA)
            · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxlA, _, hxhA, ?_⟩)
              apply adjacent_of_agree_off (Fin.last (j + 2))
              · intro e
                have := congrArg lastSym e
                simp only [xh, xl, lastSym_appendLast] at this
                exact hne this.symm
              · intro q hq
                obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hq
                simp [xh, xl, appendLast]
          · exact Or.inl (Or.inl hxhA)
        have hW : (Finset.univ : Finset (ArrVertex (m + j + 1) (j + 2))).card ≤
            P1.card + P2.card + P3.card :=
          (Finset.card_le_card hcover).trans
            ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have h1 : P1.card ≤ (pre h (Finset.univ \ A)).card :=
          card_filter_le_pre h xh hxhinj (fun w => lastSym_appendLast _ _ _) _
        have h2 : P2.card ≤ (a l).card :=
          card_filter_le_pre l xl hxlinj (fun w => lastSym_appendLast _ _ _) _
        have h3 : P3.card ≤ (pre l (nbr A)).card :=
          card_filter_le_pre l xl hxlinj (fun w => lastSym_appendLast _ _ _) _
        have h1' : (pre h (Finset.univ \ A)).card = c - (a h).card := by
          have hcompl : pre h (Finset.univ \ A) = Finset.univ \ a h := by
            ext v
            simp only [ha, mem_pre, Finset.mem_sdiff, Finset.mem_univ, true_and]
          rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have h3' : (pre l (nbr A)).card ≤ F :=
          (Finset.card_le_card_of_injOn (liftSlice l) (fun u hu => mem_pre.mp hu)
            (liftSlice_injective l).injOn).trans hbd
        have hpair : f h + f l ≤ F := by
          rw [← Finset.sum_pair hne.symm]
          exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hsumf
        have hbh := (small_side hF (hfF h) (hheavy h hh)).1
        have hal := (small_side hF (hfF l) (hlight l hl)).1
        have hph := hpart h
        have hWbig : m ^ 2 ≤ (Finset.univ : Finset (ArrVertex (m + j + 1) (j + 2))).card := by
          have hp := Nat.pow_sub_le_descFactorial (m + j + 1) (j + 2)
          rw [← card_arrVertex_eq, show m + j + 1 + 1 - (j + 2) = m by omega] at hp
          rw [Finset.card_univ]
          exact (Nat.pow_le_pow_right hm (by omega)).trans hp
        have hfh : (nbr (a h)).card = f h := rfl
        have hfl : (nbr (a l)).card = f l := rfl
        have h4 : m ^ 2 ≤ 4 * F := by omega
        have h5 : (m + 1) * m = m ^ 2 + m := by ring
        have h6 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) _
        omega
      -- Not every slice has large `A`.
      have hall : ∀ s, 2 * (a s).card ≤ c := by
        intro s
        by_contra hs
        have hheavyAll : ∀ t, ¬ 2 * (a t).card ≤ c := fun t ht => hmix s t hs ht
        have hb : ∀ t, c ≤ F + (a t).card + f t := by
          intro t
          have := (small_side hF (hfF t) (hheavy t (hheavyAll t))).1
          have := hpart t
          omega
        have hV : (m + j + 2 + 1) * c =
            Fintype.card (ArrVertex (m + j + 2 + 1) (j + 2 + 1)) := by
          have h := sum_card_pre (Finset.univ : Finset (ArrVertex (m + j + 2 + 1) (j + 2 + 1)))
          have hu : ∀ t : Fin (m + j + 2 + 1),
              pre t (Finset.univ : Finset (ArrVertex (m + j + 2 + 1) (j + 2 + 1))) =
                Finset.univ := fun t => by
            ext v
            simp [mem_pre]
          simpa [hu, ← hc] using h
        have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m + j + 2 + 1))))
          (fun t _ => hb t)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hsum
        have hsa : ∑ t, (a t).card = A.card := sum_card_pre A
        rw [hsa] at hsum
        have h3 : 3 ≤ m + j + 2 + 1 := by omega
        have h4 : (m + j + 2 + 1) * (10 * F + 1) ≤ (m + j + 2 + 1) * c :=
          Nat.mul_le_mul_left _ hcF
        have h5 : 3 * F ≤ (m + j + 2 + 1) * F := Nat.mul_le_mul_right _ h3
        have h6 : (m + j + 2 + 1) * (10 * F + 1) =
            10 * ((m + j + 2 + 1) * F) + (m + j + 2 + 1) := by ring
        have h7 : (m + j + 2 + 1) * F = F * (m + j + 2 + 1) := by ring
        omega
      have hsa : ∑ t, (a t).card = A.card := sum_card_pre A
      rcases Nat.eq_zero_or_pos F with hF0 | hF0
      · have hz : ∀ t, (a t).card = 0 := fun t => by
          have := (small_side hF (hfF t) (hlight t (hall t))).1
          omega
        have : A.card = 0 := by
          rw [← hsa]
          exact Finset.sum_eq_zero (fun t _ => hz t)
        simp [this]
      · obtain ⟨s0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun s => (a s).card)
          Finset.univ_nonempty
        set q := (a s0).card with hq
        have hqF : q < F := (small_side hF (hfF s0) (hlight s0 (hall s0))).2 hF0
        have hslice : (m + 1) * q ≤ F + A.card := by
          have h := mul_card_pre_le s0 A
          rw [show m + j + 2 + 1 - (j + 2) = m + 1 by omega] at h
          change (m + 1) * q ≤ A.card + (nbr A).card at h
          omega
        have hsum : 3 * (m + 1) ^ (j + 2) * A.card ^ (j + 2) ≤
            2 ^ j * q * F ^ (j + 2) := by
          have h1 : ∀ t ∈ (Finset.univ : Finset (Fin (m + j + 2 + 1))),
              3 * (m + 1) ^ (j + 2) * (a t).card ^ (j + 2) ≤ 2 ^ j * q * f t ^ (j + 2) := by
            intro t _
            calc 3 * (m + 1) ^ (j + 2) * (a t).card ^ (j + 2)
                = (3 * (m + 1) ^ (j + 2) * (a t).card ^ (j + 1)) * (a t).card := by ring
              _ ≤ (2 ^ j * f t ^ (j + 2)) * q :=
                  Nat.mul_le_mul (hlight t (hall t)) (hmax t (Finset.mem_univ _))
              _ = 2 ^ j * q * f t ^ (j + 2) := by ring
          have h2 := sum_pow_le_of_slicewise Finset.univ (fun t => (a t).card) f _ _ (j + 2)
            (Nat.mul_pos (by omega) (pow_pos (by omega) _)) (by omega) h1
          rw [hsa] at h2
          exact h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsumf _))
        exact close_all_light hm hF hqF hslice hsum

end Arrangement.LinearSlack

import Arrangement.HullSliceRecurrence
import Arrangement.FractureGap

/-!
# Structural box-fiber bound (slice form)

For `Q` inside an `r`-box `P` with `Q` of maximum defect `E(b)`, the slice contribution
`X(Q') + |∂_s Q ∩ P|` is at most `r·b − 2E(b)`.
-/

namespace Arrangement

open Finset Classical

/-- Per-coordinate fiber count: `|B_p| + |Q| ≤ |R_p| · |P_box p|`. -/
lemma coord_fiber_bound {n k : ℕ} (P Q : Finset (ArrVertex n k)) (hQP : Q ⊆ P)
    (Pbox : Fin k → Finset (Fin n))
    (hmem : ∀ v : ArrVertex n k, v ∈ P ↔ ∀ p, v.1 p ∈ Pbox p) (p : Fin k) :
    ((P \ Q).filter (fun w => drop_pos w p ∈ Q.image (fun v => drop_pos v p))).card + Q.card ≤
      (Q.image (fun v => drop_pos v p)).card * (Pbox p).card := by
  set Rp := Q.image (fun v => drop_pos v p) with hRp
  set F := P.filter (fun w => drop_pos w p ∈ Rp) with hF
  have hQF : Q ⊆ F := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨hQP hq, Finset.mem_image_of_mem _ hq⟩
  have hBeq : (P \ Q).filter (fun w => drop_pos w p ∈ Rp) = F \ Q := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_sdiff, hF]
    tauto
  rw [hBeq, Finset.card_sdiff_add_card_eq_card hQF]
  have : F.card ≤ (Rp ×ˢ Pbox p).card := by
    apply Finset.card_le_card_of_injOn (fun w => (drop_pos w p, w.1 p))
    · intro w hw
      have hw' := Finset.mem_filter.mp hw
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
      exact ⟨hw'.2, (hmem w).mp hw'.1 p⟩
    · intro w _ w' _ h
      simp only [Prod.mk.injEq] at h
      apply Subtype.ext
      funext r
      by_cases hr : r = p
      · subst hr; exact h.2
      · exact congrFun h.1 ⟨r, hr⟩
  simpa using this

/-- Summed fiber bound: `Σ_p |B_p| + 2E(b) ≤ r·b`. -/
lemma sum_fiber_bound {n k r : ℕ} (P Q : Finset (ArrVertex n k)) (hQP : Q ⊆ P)
    (J : Finset (Fin k)) (Pbox : Fin k → Finset (Fin n)) (hJ : J.card = r)
    (h2 : ∀ p ∈ J, (Pbox p).card = 2) (h1 : ∀ p ∉ J, (Pbox p).card = 1)
    (hmem : ∀ v : ArrVertex n k, v ∈ P ↔ ∀ p, v.1 p ∈ Pbox p)
    (hQdef : Claims.PaperLevel.defect Q = E_seq Q.card) :
    (∑ p : Fin k, ((P \ Q).filter
        (fun w => drop_pos w p ∈ Q.image (fun v => drop_pos v p))).card) +
      2 * E_seq Q.card ≤ r * Q.card := by
  set b := Q.card with hb
  have hU : ∀ p : Fin k, unique_roots p Q ≤ b := fun p => Finset.card_image_le
  have hpt : ∀ p : Fin k,
      ((P \ Q).filter (fun w => drop_pos w p ∈ Q.image (fun v => drop_pos v p))).card +
        2 * (b - unique_roots p Q) ≤ if p ∈ J then b else 0 := by
    intro p
    have hf := coord_fiber_bound P Q hQP Pbox hmem p
    have hu := hU p
    change _ + b ≤ unique_roots p Q * (Pbox p).card at hf
    by_cases hp : p ∈ J
    · rw [h2 p hp] at hf; simp only [hp, ite_true]; omega
    · rw [h1 p hp] at hf; simp only [hp, ite_false]; omega
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Fin k))) => hpt p)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hJsum : (∑ p : Fin k, if p ∈ J then b else 0) = r * b := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hJ, smul_eq_mul]
  rw [hJsum] at hsum
  have hsplit : (∑ p : Fin k, (b - unique_roots p Q)) + ∑ p : Fin k, unique_roots p Q = k * b := by
    rw [← Finset.sum_add_distrib]
    have : ∀ p : Fin k, b - unique_roots p Q + unique_roots p Q = b := fun p => by
      have := hU p; omega
    simp [Finset.sum_congr rfl (fun p _ => this p)]
  have hsur := sum_unique_roots_eq_sum Q
  unfold Claims.PaperLevel.defect at hQdef
  rw [← hb] at hQdef
  have hUle : ∑ p : Fin k, unique_roots p Q ≤ b * k := by
    calc ∑ p : Fin k, unique_roots p Q ≤ ∑ p : Fin k, b := Finset.sum_le_sum (fun p _ => hU p)
      _ = b * k := by simp [mul_comm]
  have : ∑ p : Fin k, (b - unique_roots p Q) = E_seq b := by
    rw [mul_comm k b] at hsplit
    omega
  rw [this] at hsum
  exact hsum

section Slice

variable {m k : ℕ}

lemma mem_restrictFinset_iff (s : Fin (m + 1)) (Q : Finset (ArrVertex (m + 1) k))
    (hQ : ∀ q ∈ Q, Avoids s q) (q : ArrVertex m k) :
    q ∈ restrictFinset s Q hQ ↔ addWord s q ∈ Q := by
  unfold restrictFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, -, rfl⟩
    have := addWord_removeWord s x.1 (hQ x.1 x.2)
    rw [this]; exact x.2
  · intro h
    exact ⟨⟨addWord s q, h⟩, Finset.mem_attach _ _, removeWord_addWord s q⟩

lemma mem_coord_boundary_restrict_iff (s : Fin (m + 1)) (Q : Finset (ArrVertex (m + 1) k))
    (hQ : ∀ q ∈ Q, Avoids s q) (q : ArrVertex m k) (p : Fin k) :
    q ∈ coord_boundary (restrictFinset s Q hQ) p ↔
      addWord s q ∉ Q ∧ ∃ v ∈ Q, drop_pos (addWord s q) p = drop_pos v p := by
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_restrictFinset_iff]
  constructor
  · rintro ⟨hn, v', hv', hd⟩
    refine ⟨hn, addWord s v', (mem_restrictFinset_iff s Q hQ v').mp hv', ?_⟩
    exact (drop_pos_addWord_eq_iff s q v' p).mpr hd
  · rintro ⟨hn, v, hv, hd⟩
    refine ⟨hn, removeWord s v (hQ v hv), ?_, ?_⟩
    · rw [mem_restrictFinset_iff, addWord_removeWord]; exact hv
    · rw [← drop_pos_addWord_eq_iff s, addWord_removeWord]; exact hd

lemma adj_agree {n : ℕ} {q0 w : ArrVertex n k} (h : arr_adjacent q0 w) :
    ∃ p, drop_pos w p = drop_pos q0 p := by
  unfold arr_adjacent at h
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  refine ⟨p, ?_⟩
  funext x
  have : x.1 ∉ Finset.univ.filter (fun r : Fin k => q0.1 r ≠ w.1 r) := by
    rw [hp]; simpa using x.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
  exact this.symm

/-- Two coordinates both seeing `w` through `Q ⊆ P` force `w ∈ P`. -/
lemma mem_P_of_two_fibers {n : ℕ} {P Q : Finset (ArrVertex n k)} (hQP : Q ⊆ P)
    {Pbox : Fin k → Finset (Fin n)}
    (hmem : ∀ v : ArrVertex n k, v ∈ P ↔ ∀ p, v.1 p ∈ Pbox p)
    {w : ArrVertex n k} {a b : Fin k} (hab : a ≠ b)
    (ha : ∃ v ∈ Q, drop_pos w a = drop_pos v a)
    (hb : ∃ v ∈ Q, drop_pos w b = drop_pos v b) : w ∈ P := by
  rw [hmem]
  intro r
  by_cases hra : r = a
  · subst hra
    obtain ⟨v, hv, hd⟩ := hb
    have := congrFun hd ⟨r, hab⟩
    simp only [drop_pos] at this
    rw [this]; exact (hmem v).mp (hQP hv) r
  · obtain ⟨v, hv, hd⟩ := ha
    have := congrFun hd ⟨r, hra⟩
    simp only [drop_pos] at this
    rw [this]; exact (hmem v).mp (hQP hv) r

/-- **Box-fiber collision bound.** -/
theorem box_fiber_collision_bound {m k r b : ℕ}
    (s : Fin (m + 1))
    {P Q : Finset (ArrVertex (m + 1) k)}
    (hQP : Q ⊆ P)
    (hQavoid : ∀ w ∈ Q, Avoids s w)
    (hBox : Claims.PaperLevel.IsBox r P)
    (hQcard : Q.card = b)
    (hQdef : Claims.PaperLevel.defect Q = E_seq b) :
    cross_collisions (restrictFinset s Q hQavoid) +
      (sliceBoundary s Q ∩ P).card ≤ r * b - 2 * E_seq b := by
  obtain ⟨J, Pbox, hJ, h2, h1, hmem⟩ := hBox
  subst hQcard
  have hfib := sum_fiber_bound P Q hQP J Pbox hJ h2 h1 hmem hQdef
  set Q' := restrictFinset s Q hQavoid with hQ'
  let T : Fin k → ArrVertex (m + 1) k → Prop :=
    fun p w => ∃ v ∈ Q, drop_pos w p = drop_pos v p
  let Bp : Fin k → Finset (ArrVertex (m + 1) k) := fun p =>
    (P \ Q).filter (fun w => drop_pos w p ∈ Q.image (fun v => drop_pos v p))
  have hBp : ∀ p w, w ∈ Bp p ↔ w ∈ P ∧ w ∉ Q ∧ T p w := by
    intro p w
    simp only [Bp, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, T]
    constructor
    · rintro ⟨⟨hP, hQ⟩, v, hv, hd⟩; exact ⟨hP, hQ, v, hv, hd.symm⟩
    · rintro ⟨hP, hQ, v, hv, hd⟩; exact ⟨⟨hP, hQ⟩, v, hv, hd.symm⟩
  have hSBavoid : ∀ w ∈ sliceBoundary s Q ∩ P, Avoids s w := fun w hw =>
    (mem_sliceBoundary_iff.mp (Finset.mem_inter.mp hw).1).1
  have hbd := sum_indicator_addWord_mem s (sliceBoundary s Q ∩ P) hSBavoid
  have hcc := cross_collisions_eq_sum Q'
  have hpt : ∀ q : ArrVertex m k,
      (mult Q' q - 1) + (if addWord s q ∈ sliceBoundary s Q ∩ P then 1 else 0) ≤
        ∑ p : Fin k, (if addWord s q ∈ Bp p then 1 else 0) := by
    intro q
    set w := addWord s q with hw
    by_cases hwQ : w ∈ Q
    · have hq : q ∈ Q' := (mem_restrictFinset_iff s Q hQavoid q).mpr hwQ
      rw [mult_eq_zero_of_mem Q' hq]
      have : w ∉ sliceBoundary s Q ∩ P := fun h =>
        (mem_sliceBoundary_iff.mp (Finset.mem_inter.mp h).1).2.1 hwQ
      simp [this]
    · have hmult : mult Q' q = (Finset.univ.filter (fun p : Fin k => T p w)).card := by
        unfold mult
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mem_coord_boundary_restrict_iff]
        exact ⟨fun h => h.2, fun h => ⟨hwQ, h⟩⟩
      have hSBpos : w ∈ sliceBoundary s Q ∩ P → 0 < mult Q' q := by
        intro h
        obtain ⟨-, -, q0, hq0, hadj⟩ := mem_sliceBoundary_iff.mp (Finset.mem_inter.mp h).1
        obtain ⟨p, hp⟩ := adj_agree hadj
        rw [hmult]
        apply Finset.card_pos.mpr
        exact ⟨p, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]; exact ⟨q0, hq0, hp⟩⟩
      by_cases hwP : w ∈ P
      · have hsum : ∑ p : Fin k, (if w ∈ Bp p then 1 else 0) = mult Q' q := by
          rw [hmult, Finset.card_filter]
          apply Finset.sum_congr rfl
          intro p _
          by_cases hT : T p w
          · simp [hBp, hwP, hwQ, hT]
          · simp [hBp, hT]
        rw [hsum]
        by_cases hin : w ∈ sliceBoundary s Q ∩ P
        · have := hSBpos hin; simp [hin]; omega
        · simp [hin]
      · have hnin : w ∉ sliceBoundary s Q ∩ P := fun h => hwP (Finset.mem_inter.mp h).2
        have hle : mult Q' q ≤ 1 := by
          rw [hmult]
          apply Finset.card_le_one.mpr
          intro a ha b hb
          by_contra hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact hwP (mem_P_of_two_fibers hQP hmem hne ha hb)
        simp [hnin]; omega
  have hsum1 : cross_collisions Q' + (sliceBoundary s Q ∩ P).card ≤
      ∑ q : ArrVertex m k, ∑ p : Fin k, (if addWord s q ∈ Bp p then 1 else 0) := by
    rw [hcc, ← hbd, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun q _ => hpt q)
  have hsum2 : (∑ q : ArrVertex m k, ∑ p : Fin k, (if addWord s q ∈ Bp p then 1 else 0)) ≤
      ∑ p : Fin k, (Bp p).card := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro p _
    rw [← Finset.card_filter]
    apply Finset.card_le_card_of_injOn (addWord s)
    · intro q hq
      simpa using (Finset.mem_filter.mp hq).2
    · intro q _ q' _ h
      exact addWord_injective_local s h
  have hBeq : (∑ p : Fin k, (Bp p).card) = ∑ p : Fin k, ((P \ Q).filter
      (fun w => drop_pos w p ∈ Q.image (fun v => drop_pos v p))).card := rfl
  omega

end Slice

end Arrangement

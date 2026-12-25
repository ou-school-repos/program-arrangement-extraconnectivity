import Arrangement.RootedLayerGraph
import Mathlib.Tactic

/-!
# Rooted layers: the `L₂ → L₃` shadow (general `n, k`)

For a root `v0`, `dd v0 w` is the Hamming distance from the root.  Every vertex
`y` with `dd y = 2` has at least `(k-2)(n-k)` neighbours at Hamming distance
three (revert nothing: change a coordinate that still agrees with the root to
a symbol unused by `y`), and two distinct such vertices have at most one common
neighbour at distance three.  Bonferroni at pairs gives the shadow bound
`t (k-2)(n-k) - C(t,2)` used for the `O₃` estimates.
-/

namespace Arrangement
open Finset Function

variable {n k : ℕ}

/-- Hamming distance from the root. -/
def dd (v0 w : ArrVertex n k) : ℕ :=
  (Finset.univ.filter fun r : Fin k => v0.val r ≠ w.val r).card

/-- Neighbours of `y` at Hamming distance three from the root. -/
def N3 (v0 y : ArrVertex n k) : Finset (ArrVertex n k) :=
  Finset.univ.filter fun z => arr_adjacent y z ∧ dd v0 z = 3

/-- Bonferroni at pairs for a family with pairwise intersections of size ≤ 1. -/
theorem bonferroni_pairs {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset ι) (A : ι → Finset α) (a : ℕ) (hA : ∀ i ∈ D, a ≤ (A i).card)
    (hI : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (A i ∩ A j).card ≤ 1) :
    D.card * a ≤ (D.biUnion A).card + D.card.choose 2 := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert c D hc ih =>
    have ih' := ih (fun i hi => hA i (mem_insert_of_mem hi))
      (fun i hi j hj hij => hI i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
    have hcu := Finset.card_union_add_card_inter (A c) (D.biUnion A)
    have hint : (A c ∩ D.biUnion A).card ≤ D.card := by
      rw [Finset.inter_biUnion]
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ y ∈ D, (A c ∩ A y).card ≤ ∑ _y ∈ D, 1 :=
            Finset.sum_le_sum fun y hy =>
              hI c (mem_insert_self _ _) y (mem_insert_of_mem hy) (fun h => hc (h ▸ hy))
        _ = D.card := by simp
    have hac := hA c (mem_insert_self _ _)
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hc]
    have hch : (D.card + 1).choose 2 = D.card.choose 2 + D.card := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch]
    nlinarith [ih', hcu, hint, hac]


/-- Changing a coordinate that agrees with the root to a different symbol raises
the Hamming distance from the root by one. -/
lemma dd_setCoord (v0 y : ArrVertex n k) (r : Fin k) (z : Fin n)
    (hz : ∀ q, q ≠ r → y.val q ≠ z) (hy : y.val r = v0.val r) (hne : v0.val r ≠ z) :
    dd v0 (setCoord y r z hz) = dd v0 y + 1 := by
  unfold dd
  have hset : (Finset.univ.filter fun q : Fin k => v0.val q ≠ (setCoord y r z hz).val q) =
      insert r (Finset.univ.filter fun q : Fin k => v0.val q ≠ y.val q) := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_insert, setCoord_val]
    by_cases hq : q = r
    · simp [hq, hne]
    · simp [hq]
  rw [hset, Finset.card_insert_of_notMem]
  simp [hy]

lemma card_agree (v0 y : ArrVertex n k) :
    (Finset.univ.filter fun r : Fin k => y.val r = v0.val r).card = k - dd v0 y := by
  unfold dd
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (fun r : Fin k => v0.val r ≠ y.val r)
  simp only [Finset.card_univ, Fintype.card_fin, not_not] at this
  have h2 : (Finset.univ.filter fun r : Fin k => y.val r = v0.val r) =
      Finset.univ.filter fun r : Fin k => v0.val r = y.val r := by
    ext r; simp [eq_comm]
  rw [h2]; omega

/-- Every vertex at Hamming distance two has `(k-2)(n-k)` neighbours at distance three. -/
lemma card_N3_ge (v0 y : ArrVertex n k) (hy : dd v0 y = 2) :
    (k - 2) * (n - k) ≤ (N3 v0 y).card := by
  have hT : ((Finset.univ.filter fun r : Fin k => y.val r = v0.val r) ×ˢ
      (Finset.univ.filter fun z : Fin n => ∀ r, y.val r ≠ z)).card = (k - 2) * (n - k) := by
    rw [Finset.card_product, card_unused, card_agree, hy]
  rw [← hT]
  let F : Fin k × Fin n → ArrVertex n k := fun rz =>
    if h : ∀ q, q ≠ rz.1 → y.val q ≠ rz.2 then setCoord y rz.1 rz.2 h else v0
  have hF : ∀ rz : Fin k × Fin n, ∀ h : (∀ q, q ≠ rz.1 → y.val q ≠ rz.2),
      F rz = setCoord y rz.1 rz.2 h := fun rz h => dite_eq_left h
  apply Finset.card_le_card_of_injOn F
  · intro rz hrz
    simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at hrz
    obtain ⟨hr, hz⟩ := hrz
    have h : ∀ q, q ≠ rz.1 → y.val q ≠ rz.2 := fun q _ => hz q
    rw [Finset.mem_coe, hF rz h]
    have hne : v0.val rz.1 ≠ rz.2 := by rw [← hr]; exact hz _
    simp only [N3, mem_filter, mem_univ, true_and]
    refine ⟨adj_setCoord y rz.1 rz.2 h (hz _), ?_⟩
    rw [dd_setCoord v0 y rz.1 rz.2 h hr hne, hy]
  · intro a ha b hb hab
    simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at ha hb
    have h1 : ∀ q, q ≠ a.1 → y.val q ≠ a.2 := fun q _ => ha.2 q
    have h2 : ∀ q, q ≠ b.1 → y.val q ≠ b.2 := fun q _ => hb.2 q
    rw [hF a h1, hF b h2] at hab
    have e1 := congrArg (fun v : ArrVertex n k => v.val a.1) hab
    simp only [setCoord_val] at e1
    by_cases hq : a.1 = b.1
    · simp only [hq, ite_true] at e1
      exact Prod.ext hq e1
    · simp only [hq, ite_true, ite_false] at e1
      exact absurd e1.symm (ha.2 a.1)


lemma N3_struct (v0 y : ArrVertex n k) (hy : dd v0 y = 2) {z : ArrVertex n k}
    (hz : z ∈ N3 v0 y) :
    ∃ r, y.val r = v0.val r ∧ z.val r ≠ v0.val r ∧ ∀ q, q ≠ r → z.val q = y.val q := by
  simp only [N3, mem_filter, mem_univ, true_and] at hz
  obtain ⟨hadj, hd⟩ := hz
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hadj
  have hrne : y.val r ≠ z.val r := by
    have : r ∈ Finset.univ.filter (fun p : Fin k => y.val p ≠ z.val p) := by rw [hr]; simp
    exact (mem_filter.mp this).2
  have hag : ∀ q, q ≠ r → z.val q = y.val q := fun q hq =>
    (agree_of_adj_of_ne hadj r hrne q hq).symm
  have hsub : (Finset.univ.filter fun q : Fin k => v0.val q ≠ z.val q) ⊆
      insert r (Finset.univ.filter fun q : Fin k => v0.val q ≠ y.val q) := by
    intro q hq
    simp only [mem_filter, mem_univ, true_and, mem_insert] at hq ⊢
    by_cases hqr : q = r
    · exact Or.inl hqr
    · right; rwa [← hag q hqr]
  have hyr : y.val r = v0.val r := by
    by_contra hne
    have hin : r ∈ Finset.univ.filter fun q : Fin k => v0.val q ≠ y.val q := by
      simp [Ne.symm hne]
    have := Finset.card_le_card hsub
    rw [Finset.insert_eq_of_mem hin] at this
    unfold dd at hy hd; omega
  refine ⟨r, hyr, ?_, hag⟩
  intro hzr
  have hsub2 : (Finset.univ.filter fun q : Fin k => v0.val q ≠ z.val q) ⊆
      Finset.univ.filter fun q : Fin k => v0.val q ≠ y.val q := by
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    by_cases hqr : q = r
    · exact absurd (by rw [hqr]; exact hzr.symm) hq
    · rwa [← hag q hqr]
  have := Finset.card_le_card hsub2
  unfold dd at hy hd; omega

/-- A common distance-three neighbour of two distance-two vertices is determined
by them. -/
lemma N3_inter_formula (v0 y y' : ArrVertex n k) (hy : dd v0 y = 2) (hy' : dd v0 y' = 2)
    (hne : y ≠ y') {z : ArrVertex n k} (hz : z ∈ N3 v0 y ∩ N3 v0 y') (q : Fin k) :
    z.val q = if y.val q = y'.val q then y.val q
      else if y.val q = v0.val q then y'.val q else y.val q := by
  rw [mem_inter] at hz
  obtain ⟨r, hyr, hzr, hzag⟩ := N3_struct v0 y hy hz.1
  obtain ⟨r', hyr', hzr', hzag'⟩ := N3_struct v0 y' hy' hz.2
  have hrr' : r ≠ r' := by
    intro h
    subst h
    apply hne
    apply Subtype.ext; funext q
    by_cases hq : q = r
    · rw [hq, hyr, hyr']
    · rw [← hzag q hq, hzag' q hq]
  by_cases hq : q = r
  · subst hq
    have h1 : z.val q = y'.val q := hzag' q hrr'
    have h2 : y.val q ≠ y'.val q := by rw [hyr, ← h1]; exact Ne.symm hzr
    simp [hyr, h1]
    exact fun h => h.symm
  · by_cases hq' : q = r'
    · subst hq'
      have h1 : z.val q = y.val q := hzag q hq
      have h2 : y.val q ≠ y'.val q := by rw [hyr', ← h1]; exact hzr'
      have h3 : y.val q ≠ v0.val q := by rw [← h1]; exact hzr'
      simp [h2, h3, h1]
    · have h1 : z.val q = y.val q := hzag q hq
      have h2 : y.val q = y'.val q := by rw [← h1, hzag' q hq']
      simp [h2, h1]

lemma N3_inter_le (v0 y y' : ArrVertex n k) (hy : dd v0 y = 2) (hy' : dd v0 y' = 2)
    (hne : y ≠ y') : (N3 v0 y ∩ N3 v0 y').card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro z hz w hw
  apply Subtype.ext; funext q
  rw [N3_inter_formula v0 y y' hy hy' hne hz q, N3_inter_formula v0 y y' hy hy' hne hw q]

/-- **Layer-three shadow.**  For a set `Y` of vertices at Hamming distance two from
the root, the Hamming-distance-three vertices adjacent to `Y` number at least
`|Y| (k-2)(n-k) - C(|Y|,2)`. -/
theorem shadow3 (v0 : ArrVertex n k) (Y : Finset (ArrVertex n k))
    (hY : ∀ y ∈ Y, dd v0 y = 2) :
    Y.card * ((k - 2) * (n - k)) ≤ (Y.biUnion (N3 v0)).card + Y.card.choose 2 :=
  bonferroni_pairs Y (N3 v0) ((k - 2) * (n - k)) (fun y hy => card_N3_ge v0 y (hY y hy))
    (fun y hy y' hy' h => N3_inter_le v0 y y' (hY y hy) (hY y' hy') h)

end Arrangement

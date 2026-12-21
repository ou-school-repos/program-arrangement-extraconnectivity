import Arrangement.A2ExtraCuts
import Arrangement.EdgeSecondWindowCuts
import Arrangement.ThirdRowWindow

/-!
# Third-row witness: embedding `A(m+2,2)` as a 2D fiber of `A(k+m,k)`
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowWitness

open Finset Relation Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
open scoped Classical

/-- Symbol map `Fin (m+2) → Fin (k+m)` avoiding the tail symbols `2, …, k-1`. -/
def phi (m k : ℕ) (hk : 2 ≤ k) (a : Fin (m + 2)) : Fin (k + m) :=
  ⟨if a.val < 2 then a.val else a.val + (k - 2), by have := a.isLt; split_ifs <;> omega⟩

lemma phi_inj (m k : ℕ) (hk : 2 ≤ k) : Function.Injective (phi m k hk) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [phi] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

/-- The embedding of words. -/
def iota (m k : ℕ) (hk : 2 ≤ k) (w : ArrVertex (m + 2) 2) : ArrVertex (k + m) k :=
  ⟨fun r => if h : r.val < 2 then phi m k hk (w.val ⟨r.val, h⟩) else ⟨r.val, by have := r.isLt; omega⟩,
   by
    intro a b hab
    apply Fin.ext
    have h' := congrArg Fin.val hab
    simp only [phi] at h'
    by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2
    · simp only [ha, hb, dite_true] at h'
      have : w.val ⟨a.val, ha⟩ = w.val ⟨b.val, hb⟩ := by
        apply Fin.ext
        have := w.val ⟨a.val, ha⟩ |>.isLt
        have := w.val ⟨b.val, hb⟩ |>.isLt
        split_ifs at h' <;> omega
      have h2 := congrArg Fin.val (w.property this)
      exact h2
    · simp only [ha, hb, dite_true, dite_false] at h'
      have := w.val ⟨a.val, ha⟩ |>.isLt
      split_ifs at h' <;> omega
    · simp only [ha, hb, dite_true, dite_false] at h'
      have := w.val ⟨b.val, hb⟩ |>.isLt
      split_ifs at h' <;> omega
    · simp only [ha, hb, dite_false] at h'
      exact h'⟩

lemma iota_val_lt (m k : ℕ) (hk : 2 ≤ k) (w : ArrVertex (m + 2) 2) (r : Fin k) (h : r.val < 2) :
    (iota m k hk w).val r = phi m k hk (w.val ⟨r.val, h⟩) := by
  dsimp only [iota]; rw [dite_eq_left h]

lemma iota_val_ge (m k : ℕ) (hk : 2 ≤ k) (w : ArrVertex (m + 2) 2) (r : Fin k) (h : ¬ r.val < 2) :
    ((iota m k hk w).val r).val = r.val := by
  dsimp only [iota]; rw [dite_eq_right h]

lemma iota_inj (m k : ℕ) (hk : 2 ≤ k) : Function.Injective (iota m k hk) := by
  intro a b h
  apply Subtype.ext
  funext r
  have := congrArg (fun v : ArrVertex (k + m) k => v.val ⟨r.val, by omega⟩) h
  simp only [iota_val_lt m k hk _ ⟨r.val, by omega⟩ r.isLt] at this
  have h2 := phi_inj m k hk this
  have : r = ⟨r.val, r.isLt⟩ := rfl
  convert congrArg (fun x => x) h2 using 1

lemma adj_iota (m k : ℕ) (hk : 2 ≤ k) (a b : ArrVertex (m + 2) 2) :
    arr_adjacent (iota m k hk a) (iota m k hk b) ↔ arr_adjacent a b := by
  unfold arr_adjacent
  have key : (univ.filter fun p : Fin k => (iota m k hk a).val p ≠ (iota m k hk b).val p).card =
      (univ.filter fun p : Fin 2 => a.val p ≠ b.val p).card := by
    symm
    refine Finset.card_bij (fun (p : Fin 2) _ => (⟨p.val, by omega⟩ : Fin k)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      rw [iota_val_lt m k hk a _ p.isLt, iota_val_lt m k hk b _ p.isLt]
      exact fun h => hp (phi_inj m k hk h)
    · intro p _ q _ h
      exact Fin.ext (Fin.mk.inj_iff.mp h)
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr
      have hr2 : r.val < 2 := by
        by_contra hc
        apply hr
        exact Fin.ext (by rw [iota_val_ge m k hk a r hc, iota_val_ge m k hk b r hc])
      refine ⟨⟨r.val, hr2⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [iota_val_lt m k hk a r hr2, iota_val_lt m k hk b r hr2] at hr
      exact fun h => hr (by rw [h])
  rw [key]

lemma card_nbrs_iota (m k : ℕ) (hk : 2 ≤ k) (S : Finset (ArrVertex (m + 2) 2))
    (a : ArrVertex (m + 2) 2) :
    (nbrs (iota m k hk a) ∩ S.map ⟨iota m k hk, iota_inj m k hk⟩).card = (nbrs a ∩ S).card := by
  rw [← card_map (s := nbrs a ∩ S) ⟨iota m k hk, iota_inj m k hk⟩]
  congr 1
  ext v
  simp only [mem_inter, mem_map, Function.Embedding.coeFn_mk, mem_nbrs]
  constructor
  · rintro ⟨hv, b, hb, rfl⟩
    exact ⟨b, ⟨(adj_iota m k hk a b).mp hv, hb⟩, rfl⟩
  · rintro ⟨b, ⟨hv, hb⟩, rfl⟩
    exact ⟨(adj_iota m k hk a b).mpr hv, b, hb, rfl⟩

lemma inner2_iota (m k : ℕ) (hk : 2 ≤ k) (S : Finset (ArrVertex (m + 2) 2)) :
    inner2 (S.map ⟨iota m k hk, iota_inj m k hk⟩) = inner2 S := by
  unfold inner2
  rw [sum_map]
  exact sum_congr rfl fun a _ => card_nbrs_iota m k hk S a

open Arrangement.ThirdRowWindow in
/-- The `k = 2` extremal set: two full rows and `s` cells. -/
lemma base_set (m s n : ℕ) (hm : 4 ≤ m) (_hs : 0 ≤ s) (hsm : s + 3 ≤ m) (hnm : n = m + 2) :
    ∃ S : Finset (ArrVertex n 2), S.card = 2 * m + 2 + s ∧
      ((edgeBdry S).card : ℤ) = W m s 2 ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x y) ∧
      (∀ x ∈ univ \ S, ∀ y ∈ univ \ S,
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ univ \ S ∧ b ∈ univ \ S) x y) := by
  subst hnm
  have hn : 3 ≤ m + 2 := by omega
  have hlt : 2 * m + 2 + s < (m + 2) * (m + 2 - 1) := by
    rw [show m + 2 - 1 = m + 1 by omega]; nlinarith
  obtain ⟨S, hS, hW, hin, hout⟩ := Arrangement.A2Profile.exists_rowFilled hn (2 * m + 2 + s) hlt
  refine ⟨S, hS, ?_, hin, hout⟩
  have h := Arrangement.A2Profile.card_edgeBdry_eq S
  rw [hS, hW] at h
  have hp : Arrangement.A2Profile.profile (m + 2) (2 * m + 2 + s) =
      Arrangement.A2Profile.gq ((m : ℤ) + 2) 2 s := by
    rw [Arrangement.A2Profile.profile_eq (m + 2) (2 * m + 2 + s) (by omega) 2 s
      (by norm_num) (by positivity) (by push_cast; omega) (by push_cast; ring)]
    push_cast; rfl
  rw [hp] at h
  unfold Arrangement.A2Profile.gq at h
  rw [min_eq_left (by omega)] at h
  unfold W
  push_cast at h ⊢
  rw [h]; ring

/-- The fiber of words with the standard tail. -/
def InF (m k : ℕ) (z : ArrVertex (k + m) k) : Prop := ∀ r : Fin k, 2 ≤ r.val → (z.val r).val = r.val

lemma iota_InF (m k : ℕ) (hk : 2 ≤ k) (w : ArrVertex (m + 2) 2) : InF m k (iota m k hk w) :=
  fun r hr => iota_val_ge m k hk w r (by omega)

/-- A word off the fiber has at most one neighbor in it. -/
lemma few_in_fiber (m k : ℕ) (T : Finset (ArrVertex (k + m) k)) (hT : ∀ v ∈ T, InF m k v)
    (z : ArrVertex (k + m) k) (hz : ¬ InF m k z) : (nbrs z ∩ T).card ≤ 1 := by
  unfold InF at hz
  push Not at hz
  obtain ⟨r, hr2, hzr⟩ := hz
  refine card_le_one.mpr fun v hv v' hv' => ?_
  rw [mem_inter, mem_nbrs] at hv hv'
  have hvr : (v.val r).val = r.val := hT v hv.2 r hr2
  have hv'r : (v'.val r).val = r.val := hT v' hv'.2 r hr2
  have hne : z.val r ≠ v.val r := fun h => hzr (by rw [h]; exact hvr)
  have hne' : z.val r ≠ v'.val r := fun h => hzr (by rw [h]; exact hv'r)
  have a1 := agree_of_adj_of_ne hv.1 hne
  have a2 := agree_of_adj_of_ne hv'.1 hne'
  refine Subtype.ext (funext fun q => ?_)
  by_cases hq : q = r
  · subst hq; exact Fin.ext (hvr.trans hv'r.symm)
  · exact (a1 q hq).symm.trans (a2 q hq)

/-- From any word of the fiber, one step reaches a word off the fiber. -/
lemma exit_fiber (m k : ℕ) (hm : 1 ≤ m) (hk : 3 ≤ k) (x : ArrVertex (k + m) k) (hx : InF m k x) :
    ∃ z : ArrVertex (k + m) k, arr_adjacent x z ∧ ¬ InF m k z := by
  set p : Fin k := ⟨2, by omega⟩ with hp
  obtain ⟨s, hs⟩ : ∃ s : Fin (k + m), ∀ r, x.val r ≠ s := by
    have h : (univ.image x.val).card < (univ : Finset (Fin (k + m))).card := by
      rw [card_image_of_injective _ x.2, card_univ, card_univ, Fintype.card_fin,
        Fintype.card_fin]
      omega
    obtain ⟨s, _, hs⟩ := exists_mem_notMem_of_card_lt_card h
    exact ⟨s, fun r hr => hs (mem_image.mpr ⟨r, mem_univ _, hr⟩)⟩
  have hinj : Function.Injective (Function.update x.val p s) := by
    intro a b hab
    by_cases ha : a = p <;> by_cases hb : b = p
    · rw [ha, hb]
    · subst ha
      rw [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (hs b)
    · subst hb
      rw [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (hs a)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact x.property hab
  set z : ArrVertex (k + m) k := ⟨_, hinj⟩ with hz
  have zp : z.val p = s := Function.update_self p s x.val
  have zr : ∀ r, r ≠ p → z.val r = x.val r := fun r hr => Function.update_of_ne hr _ _
  refine ⟨z, adj_of_single_diff p (zp ▸ hs p) fun r hr => (zr r hr).symm, fun hF => ?_⟩
  have h1 := hF p (by simp [hp])
  have h2 := hx p (by simp [hp])
  rw [zp] at h1
  exact hs p (Fin.ext (h2.trans h1.symm))

open Arrangement.ThirdRowWindow in
theorem witness_ge3 (m s k : ℕ) (hm : 4 ≤ m) (hs : 0 ≤ s) (hsm : s + 3 ≤ m) (hk : 3 ≤ k) :
    ∃ S : Finset (ArrVertex (k + m) k), S.card = 2 * m + 2 + s ∧
      ((edgeBdry S).card : ℤ) = W m s k ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x y) ∧
      (∀ x ∉ S, ∃ T : Finset (ArrVertex (k + m) k), 2 * m + 2 + s ≤ T.card ∧ Disjoint T S ∧
        ∀ y ∈ T, ReflTransGen (fun a b => arr_adjacent a b ∧ a ∉ S ∧ b ∉ S) x y) := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨S2, hc2, hb2, hin2, -⟩ := base_set m s (m + 2) hm hs hsm rfl
  set ι : ArrVertex (m + 2) 2 ↪ ArrVertex (k + m) k := ⟨iota m k hk2, iota_inj m k hk2⟩ with hι
  set S := S2.map ι with hS
  have hSF : ∀ v ∈ S, InF m k v := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := mem_map.mp hv
    exact iota_InF m k hk2 a
  have hScard : S.card = 2 * m + 2 + s := by rw [hS, card_map, hc2]
  refine ⟨S, hScard, ?_, ?_, ?_⟩
  · have e1 := card_edgeBdry_add_inner S
    have e2 := card_edgeBdry_add_inner S2
    rw [Nat.add_sub_cancel_left] at e1
    rw [show m + 2 - 2 = m by omega] at e2
    have e3 : ∑ u ∈ S, (nbrs u ∩ S).card = ∑ u ∈ S2, (nbrs u ∩ S2).card := inner2_iota m k hk2 S2
    rw [e3, hScard] at e1
    rw [hc2] at e2
    have e1z : ((edgeBdry S).card : ℤ) + ∑ u ∈ S2, (nbrs u ∩ S2).card =
        (2 * m + 2 + s) * (k * m) := by exact_mod_cast e1
    have e2z : ((edgeBdry S2).card : ℤ) + ∑ u ∈ S2, (nbrs u ∩ S2).card =
        (2 * m + 2 + s) * (2 * m) := by exact_mod_cast e2
    unfold W
    unfold W at hb2
    push_cast at hb2
    have hdiff : ((edgeBdry S).card : ℤ) = (edgeBdry S2).card +
        (2 * m + 2 + s) * (k - 2) * m := by
      nlinarith [e1z, e2z]
    rw [hdiff, hb2]
    ring
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    have hmap : (fun c d => arr_adjacent c d ∧ c ∈ S2 ∧ d ∈ S2) ≤
        Function.onFun (fun u v => arr_adjacent u v ∧ u ∈ S ∧ v ∈ S) (iota m k hk2) := by
      intro c d hcd
      exact ⟨(adj_iota m k hk2 c d).mpr hcd.1, mem_map_of_mem ι hcd.2.1,
        mem_map_of_mem ι hcd.2.2⟩
    exact @ReflTransGen.lift (ArrVertex (m + 2) 2) (ArrVertex (k + m) k)
      (fun c d => arr_adjacent c d ∧ c ∈ S2 ∧ d ∈ S2)
      (fun c d => arr_adjacent c d ∧ c ∈ S ∧ d ∈ S) (iota m k hk2) hmap a b
      (hin2 a ha b hb)
  · intro x hx
    obtain ⟨z, hxz, hzF⟩ : ∃ z : ArrVertex (k + m) k, ¬ InF m k z ∧
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∉ S ∧ b ∉ S) x z := by
      by_cases hxF : InF m k x
      · obtain ⟨z, hadj, hzF⟩ := exit_fiber m k (by omega) hk x hxF
        exact ⟨z, hzF, .single ⟨hadj, hx, fun h => hzF (hSF z h)⟩⟩
      · exact ⟨x, hxF, .refl⟩
    have hzS : z ∉ S := fun h => hxz (hSF z h)
    have hfew := few_in_fiber m k S hSF z hxz
    refine ⟨nbrs z \ S, ?_, sdiff_disjoint, fun y hy => ?_⟩
    · have h1 := card_sdiff_add_card_inter (nbrs z) S
      rw [card_nbrs, Nat.add_sub_cancel_left] at h1
      have h3 : 3 * m ≤ k * m := Nat.mul_le_mul_right _ hk
      omega
    · obtain ⟨hn, hyS⟩ := mem_sdiff.mp hy
      exact hzF.tail ⟨(mem_nbrs).mp hn, hzS, hyS⟩

end Arrangement.ThirdRowWitness

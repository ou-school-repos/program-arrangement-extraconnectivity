import Arrangement.ThirdRowWitness
import Arrangement.ThirdRowMainExt

/-!
# Third-row witness at `s ∈ {m - 2, m - 1}`

For `k ≥ 3` an off-fiber word `z` has `km - 1` neighbors outside the fiber, which is below
`2m + 2 + s` when `k = 3`.  Changing one coordinate of `z` to a fresh symbol gives an adjacent
off-fiber word `w`; changing a further coordinate of `w` to each of the `m` fresh symbols gives
`m` words at distance two from `z`, all off the fiber.  This yields `km + m - 1` words.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowWitnessExt

open Finset Relation Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
  Arrangement.ThirdRowWitness
open scoped Classical

variable {n k : ℕ}

lemma update_inj (z : ArrVertex n k) (p : Fin k) (a : Fin n) (ha : ∀ r, z.val r ≠ a) :
    Function.Injective (Function.update z.val p a) := by
  intro x y hxy
  by_cases hx : x = p <;> by_cases hy : y = p
  · rw [hx, hy]
  · subst hx
    rw [Function.update_self, Function.update_of_ne hy] at hxy
    exact absurd hxy.symm (ha y)
  · subst hy
    rw [Function.update_self, Function.update_of_ne hx] at hxy
    exact absurd hxy (ha x)
  · rw [Function.update_of_ne hx, Function.update_of_ne hy] at hxy
    exact z.property hxy

/-- Change coordinate `p` to the symbol `a` (when `a` is fresh). -/
noncomputable def upd (z : ArrVertex n k) (p : Fin k) (a : Fin n) : ArrVertex n k :=
  if h : ∀ r, z.val r ≠ a then ⟨Function.update z.val p a, update_inj z p a h⟩ else z

lemma upd_eq (z : ArrVertex n k) (p : Fin k) (a : Fin n) (h : ∀ r, z.val r ≠ a) :
    upd z p a = ⟨Function.update z.val p a, update_inj z p a h⟩ := dite_eq_left h

lemma upd_self (z : ArrVertex n k) (p : Fin k) (a : Fin n) (h : ∀ r, z.val r ≠ a) :
    (upd z p a).val p = a := by
  rw [upd_eq z p a h]; exact Function.update_self p a z.val

lemma upd_ne (z : ArrVertex n k) (p : Fin k) (a : Fin n) (h : ∀ r, z.val r ≠ a) (r : Fin k)
    (hr : r ≠ p) : (upd z p a).val r = z.val r := by
  rw [upd_eq z p a h]; exact Function.update_of_ne hr _ _

lemma adj_upd (z : ArrVertex n k) (p : Fin k) (a : Fin n) (h : ∀ r, z.val r ≠ a) :
    arr_adjacent z (upd z p a) :=
  adj_of_single_diff p (by rw [upd_self z p a h]; exact h p)
    fun r hr => (upd_ne z p a h r hr).symm

/-- Fresh symbols of a word. -/
lemma card_fresh {m : ℕ} (z : ArrVertex (k + m) k) :
    (univ.filter fun t : Fin (k + m) => ∀ r, z.val r ≠ t).card = m := by
  have h : (univ.image z.val).card = k := by
    rw [card_image_of_injective _ z.2, card_univ, Fintype.card_fin]
  have : (univ.filter fun t : Fin (k + m) => ∀ r, z.val r ≠ t) = univ \ univ.image z.val := by
    ext t; simp
  rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h]
  omega

/-- Two fresh distinct positions off a given one exist when `k ≥ 3`. -/
lemma three_pos (k : ℕ) (hk : 3 ≤ k) (r : Fin k) :
    ∃ p q : Fin k, p ≠ r ∧ q ≠ p ∧ q ≠ r := by
  obtain ⟨p, _, hp⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r} : Finset (Fin k)).card < (univ : Finset (Fin k)).card by
      rw [card_singleton, card_univ, Fintype.card_fin]; omega)
  obtain ⟨q, _, hq⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r, p} : Finset (Fin k)).card < (univ : Finset (Fin k)).card by
      have := card_le_two (a := r) (b := p)
      rw [card_univ, Fintype.card_fin]; omega)
  simp only [mem_singleton, mem_insert, not_or] at hp hq
  exact ⟨p, q, hp, hq.2, hq.1⟩

/-- Words reachable from an off-fiber `z` avoiding the fiber set `S`: at least `km + m - 1`. -/
lemma extra_set (m k : ℕ) (hm : 1 ≤ m) (hk : 3 ≤ k) (S : Finset (ArrVertex (k + m) k))
    (hSF : ∀ v ∈ S, InF m k v) (z : ArrVertex (k + m) k) (hz : ¬ InF m k z) :
    ∃ T : Finset (ArrVertex (k + m) k), k * m + m - 1 ≤ T.card ∧ Disjoint T S ∧
      ∀ y ∈ T, ReflTransGen (fun a b => arr_adjacent a b ∧ a ∉ S ∧ b ∉ S) z y := by
  have hzS : z ∉ S := fun h => hz (hSF z h)
  have hz' := hz
  unfold InF at hz
  push Not at hz
  obtain ⟨r, hr2, hzr⟩ := hz
  obtain ⟨p, q, hpr, hqp, hqr⟩ := three_pos k hk r
  obtain ⟨a, ha⟩ : ∃ a : Fin (k + m), ∀ x, z.val x ≠ a := by
    have h : 0 < (univ.filter fun t : Fin (k + m) => ∀ x, z.val x ≠ t).card := by
      rw [card_fresh]; omega
    obtain ⟨a, ha⟩ := card_pos.mp h
    exact ⟨a, (mem_filter.mp ha).2⟩
  set w := upd z p a with hw
  have hwr : ∀ x, x ≠ p → w.val x = z.val x := fun x hx => upd_ne z p a ha x hx
  have hwp : w.val p = a := upd_self z p a ha
  have hadjzw : arr_adjacent z w := adj_upd z p a ha
  have hwF : ¬ InF m k w := by
    intro hF
    have := hF r (by simpa using hr2)
    rw [hwr r hpr.symm] at this
    exact hzr this
  have hwS : w ∉ S := fun h => hwF (hSF w h)
  set F := univ.filter fun t : Fin (k + m) => ∀ x, w.val x ≠ t with hFdef
  have hFcard : F.card = m := card_fresh w
  set U := F.image (fun t => upd w q t) with hU
  have hUval : ∀ t ∈ F, (upd w q t).val q = t ∧ ∀ x, x ≠ q → (upd w q t).val x = w.val x := by
    intro t ht
    have h := (mem_filter.mp ht).2
    exact ⟨upd_self w q t h, fun x hx => upd_ne w q t h x hx⟩
  have hUinj : Set.InjOn (fun t => upd w q t) (F : Set (Fin (k + m))) := by
    intro t ht t' ht' h
    have h1 := (hUval t ht).1
    have h2 := (hUval t' ht').1
    simp only at h
    rw [h] at h1
    exact h1.symm.trans h2 |>.symm ▸ rfl
  have hUcard : U.card = m := by rw [hU, card_image_of_injOn hUinj, hFcard]
  have hUnotF : ∀ u ∈ U, ¬ InF m k u := by
    intro u hu hF
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    have := hF r (by simpa using hr2)
    rw [(hUval t ht).2 r hqr.symm, hwr r hpr.symm] at this
    exact hzr this
  have hUnbr : ∀ u ∈ U, u ∉ nbrs z := by
    intro u hu hn
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    have hadj := mem_nbrs.mp hn
    have hdiff : z.val p ≠ (upd w q t).val p := by
      rw [(hUval t ht).2 p hqp.symm, hwp]; exact (ha p)
    have hag := agree_of_adj_of_ne hadj hdiff q hqp
    have h1 := (hUval t ht).1
    have h2 := (mem_filter.mp ht).2 q
    rw [hwr q hqp] at h2
    rw [h1] at hag
    exact h2 hag
  have hfew := few_in_fiber m k S hSF z hz'
  refine ⟨(nbrs z \ S) ∪ U, ?_, ?_, ?_⟩
  · have hdisj : Disjoint (nbrs z \ S) U :=
      disjoint_left.mpr fun u hu hu' => hUnbr u hu' (mem_sdiff.mp hu).1
    rw [card_union_of_disjoint hdisj, hUcard]
    have h1 := card_sdiff_add_card_inter (nbrs z) S
    rw [card_nbrs, Nat.add_sub_cancel_left] at h1
    omega
  · refine disjoint_left.mpr fun u hu hu' => ?_
    rcases mem_union.mp hu with h | h
    · exact (mem_sdiff.mp h).2 hu'
    · exact hUnotF u h (hSF u hu')
  · intro y hy
    rcases mem_union.mp hy with h | h
    · obtain ⟨hn, hyS⟩ := mem_sdiff.mp h
      exact .single ⟨mem_nbrs.mp hn, hzS, hyS⟩
    · have hyS : y ∉ S := fun h' => hUnotF y h (hSF y h')
      obtain ⟨t, ht, rfl⟩ := mem_image.mp h
      have hf := (mem_filter.mp ht).2
      have hadjwy : arr_adjacent w (upd w q t) := adj_upd w q t hf
      exact (ReflTransGen.single ⟨hadjzw, hzS, hwS⟩).tail ⟨hadjwy, hwS, hyS⟩

open Arrangement.ThirdRowWindow in
lemma base_set_ext (m s n : ℕ) (hm : 4 ≤ m) (hsm : s + 1 ≤ m) (hnm : n = m + 2) :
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


open Arrangement.ThirdRowWindow in
theorem witness_ext (m s k : ℕ) (hm : 4 ≤ m) (hsm : s + 1 ≤ m) (hk : 3 ≤ k) :
    ∃ S : Finset (ArrVertex (k + m) k), S.card = 2 * m + 2 + s ∧
      ((edgeBdry S).card : ℤ) = W m s k ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x y) ∧
      (∀ x ∉ S, ∃ T : Finset (ArrVertex (k + m) k), 2 * m + 2 + s ≤ T.card ∧ Disjoint T S ∧
        ∀ y ∈ T, ReflTransGen (fun a b => arr_adjacent a b ∧ a ∉ S ∧ b ∉ S) x y) := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨S2, hc2, hb2, hin2, -⟩ := base_set_ext m s (m + 2) hm hsm rfl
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
    obtain ⟨T, hTc, hTd, hTr⟩ := extra_set m k (by omega) hk S hSF z hxz
    refine ⟨T, ?_, hTd, fun y hy => hzF.trans (hTr y hy)⟩
    have h3 : 3 * m ≤ k * m := Nat.mul_le_mul_right _ hk
    omega


end Arrangement.ThirdRowWitnessExt

import Arrangement.ThirdRowEq

/-!
# The equality case is impossible at `R = 3m`

If every slice of `S` in two coordinates has at most `m` words, `|S| = 3m` and `2e(S)` meets the
degree-square bound `3m² + 3m`, then `S` is a full product `I × J` of cliques; a clique of at
least three words lies on a line, which forces `|I| + |J| = m + 3` distinct symbols outside the
`K - 2` fixed ones, more than the `m + 2` available.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowEq2

open Finset Arrangement Arrangement.ThirdRowSpread Arrangement.EdgeSmall Arrangement.EdgeConnectivity
open scoped Classical

variable {n K : ℕ}

/-- Pairwise adjacent words differing in a common coordinate `q`: all agree off `q`. -/
lemma clique_agree (P : Finset (ArrVertex n K))
    (hc : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → arr_adjacent x y) (a b : ArrVertex n K) (ha : a ∈ P)
    (hb : b ∈ P) (hab : a ≠ b) :
    ∃ q, a.1 q ≠ b.1 q ∧ ∀ x ∈ P, ∀ r, r ≠ q → x.1 r = a.1 r := by
  obtain ⟨q, hq⟩ : ∃ q, a.1 q ≠ b.1 q := by
    by_contra h
    push Not at h
    exact hab (Subtype.ext (funext h))
  refine ⟨q, hq, fun x hx r hr => ?_⟩
  by_cases hxa : x = a
  · rw [hxa]
  by_cases hxb : x = b
  · rw [hxb]
    exact (agree_of_adj_of_ne (hc a ha b hb hab) hq r hr).symm
  by_contra hne
  have h1 := agree_of_adj_of_ne (hc a ha x hx (Ne.symm hxa)) (p := r) (Ne.symm hne)
  have hxq : x.1 q = a.1 q := (h1 q (Ne.symm hr)).symm
  have h2 := agree_of_adj_of_ne (hc b hb x hx (Ne.symm hxb)) (p := q) (hxq ▸ Ne.symm hq)
  have hbr := agree_of_adj_of_ne (hc a ha b hb hab) hq r hr
  exact hne ((h2 r hr).symm.trans hbr.symm)

open Arrangement.ThirdRowEq in
/-- **No equality at `R = 3m`.** -/
theorem no_equality (m K n : ℕ) (hm : 4 ≤ m) (hn : n = K + m)
    (S : Finset (ArrVertex n K)) (hS : S.card = 3 * m) (p q : Fin K) (hpq : p ≠ q)
    (hp : ∀ s : Fin n, (S.filter fun w => w.val p = s).card ≤ m)
    (hq : ∀ s : Fin n, (S.filter fun w => w.val q = s).card ≤ m)
    (hE : inner2 S = 3 * m ^ 2 + 3 * m) : False := by
  have heq : m * (inner2 S + 2 * S.card) = m ^ 2 * S.card + S.card * S.card := by
    rw [hE, hS]; ring
  obtain ⟨hcl, I, J, hcov, hsurj, hcell⟩ := slice_line_eq S m (by omega) p q hpq hp hq heq
  have hrow : ∀ s ∈ I, (S.filter fun w => rowKey p w = s).card = J.card := by
    intro s hs
    have himg : (S.filter fun w => rowKey p w = s).image (colKey p) = J := by
      ext y
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨w, ⟨hw, _⟩, rfl⟩; exact (hcov w hw).2
      · intro hy
        obtain ⟨v, hv, h1, h2⟩ := hsurj s hs y hy
        exact ⟨v, ⟨hv, h1⟩, h2⟩
    rw [← himg]
    symm
    apply card_image_of_injOn
    intro v hv w hw h
    simp only [coe_filter, Set.mem_ofPred_eq] at hv hw
    exact key_injective p v w (hv.2.trans hw.2.symm) h
  have hcol : ∀ y ∈ J, (S.filter fun w => colKey p w = y).card = I.card := by
    intro y hy
    have himg : (S.filter fun w => colKey p w = y).image (rowKey p) = I := by
      ext s
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨w, ⟨hw, _⟩, rfl⟩; exact (hcov w hw).1
      · intro hs
        obtain ⟨v, hv, h1, h2⟩ := hsurj s hs y hy
        exact ⟨v, ⟨hv, h2⟩, h1⟩
    rw [← himg]
    symm
    apply card_image_of_injOn
    intro v hv w hw h
    simp only [coe_filter, Set.mem_ofPred_eq] at hv hw
    exact key_injective p v w h (hv.2.trans hw.2.symm)
  have hSIJ : S.card = I.card * J.card := by
    rw [card_eq_sum_card_fiberwise (f := rowKey p) (t := I) fun v hv => (hcov v hv).1]
    rw [sum_congr rfl hrow, sum_const, smul_eq_mul]
  obtain ⟨v0, hv0⟩ : S.Nonempty := card_pos.mp (by omega)
  have hI0 := (hcov v0 hv0).1
  have hJ0 := (hcov v0 hv0).2
  have hnj : J.card ≤ m := by
    have := hp (v0.val p)
    rw [← hrow _ hI0]
    exact this
  have hni : I.card ≤ m := by
    rw [← hcol _ hJ0]
    refine le_trans (card_le_card ?_) (hq (v0.val q))
    intro w hw
    obtain ⟨hwS, hwc⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hwS, by simpa [colKey] using congrFun hwc ⟨q, Ne.symm hpq⟩⟩
  have hc0 := hcell v0 hv0
  rw [hrow _ hI0, hcol _ hJ0] at hc0
  have hsz : I.card + J.card = m + 3 ∧ 3 ≤ J.card := by
    rcases Nat.mul_eq_zero.mp hc0 with h | h
    · have hj : J.card = m := by omega
      have : I.card * m = 3 * m := by
        have h1 := hSIJ
        rw [hS, hj] at h1
        exact h1.symm
      have hi : I.card = 3 := Nat.eq_of_mul_eq_mul_right (by omega) this
      omega
    · have hi : I.card = m := by omega
      have : m * J.card = m * 3 := by
        have h1 := hSIJ
        rw [hS, hi] at h1
        linarith
      have hj : J.card = 3 := Nat.eq_of_mul_eq_mul_left (by omega) this
      omega
  set s0 := rowKey p v0 with hs0def
  set R0 := S.filter fun w => rowKey p w = s0 with hR0
  have hR0card : R0.card = J.card := hrow s0 hI0
  have hR0rk : ∀ x ∈ R0, rowKey p x = s0 := fun x hx => (mem_filter.mp hx).2
  have hR0S : ∀ x ∈ R0, x ∈ S := fun x hx => (mem_filter.mp hx).1
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < R0.card by omega)
  obtain ⟨q0, hq0ne, hagree⟩ := clique_agree R0
    (fun x hx y hy hxy => hcl x (hR0S x hx) y (hR0S y hy) hxy
      ((hR0rk x hx).trans (hR0rk y hy).symm)) a b ha hb hab
  have hq0p : q0 ≠ p := by
    intro h
    apply hq0ne
    rw [h]
    exact (hR0rk a ha).trans (hR0rk b hb).symm
  have haS := hR0S a ha
  -- a word of `S` with row `s0` and prescribed column
  have hword : ∀ y ∈ J, ∃ v ∈ R0, colKey p v = y := by
    intro y hy
    obtain ⟨v, hv, h1, h2⟩ := hsurj s0 hI0 y hy
    exact ⟨v, mem_filter.mpr ⟨hv, h1⟩, h2⟩
  let Z : Finset (Fin n) := J.image fun y => y ⟨q0, hq0p⟩
  have hZinj : Set.InjOn (fun y : {r : Fin K // r ≠ p} → Fin n => y ⟨q0, hq0p⟩) J := by
    intro y hy y' hy' h
    obtain ⟨v, hv, hvy⟩ := hword y hy
    obtain ⟨v', hv', hvy'⟩ := hword y' hy'
    funext r
    by_cases hr : r.1 = q0
    · have : r = ⟨q0, hq0p⟩ := Subtype.ext hr
      rw [this]; exact h
    · have e1 : v.val r.1 = y r := congrFun hvy r
      have e2 : v'.val r.1 = y' r := congrFun hvy' r
      rw [← e1, ← e2, hagree v hv r.1 hr, hagree v' hv' r.1 hr]
  have hZcard : Z.card = J.card := card_image_of_injOn hZinj
  let W : Finset (Fin n) := ((univ.erase p).erase q0).image fun r => a.val r
  have hWcard : W.card = K - 2 := by
    rw [card_image_of_injective _ a.2, card_erase_of_mem (mem_erase.mpr ⟨hq0p, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have hIW : Disjoint I W := by
    rw [disjoint_left]
    intro s hs hsW
    obtain ⟨r, hr, hrs⟩ := mem_image.mp hsW
    obtain ⟨hrq, hrp⟩ := mem_erase.mp hr
    obtain ⟨hrp', -⟩ := mem_erase.mp hrp
    obtain ⟨u, hu, hu1, hu2⟩ := hsurj s hs (colKey p a) (hcov a haS).2
    have h1 : u.val r = a.val r := congrFun hu2 ⟨r, hrp'⟩
    have h2 : u.val p = s := hu1
    have : u.val p = u.val r := by rw [h2, h1, hrs]
    exact hrp' (u.2 this).symm
  have hIZ : Disjoint I Z := by
    rw [disjoint_left]
    intro s hs hsZ
    obtain ⟨y, hy, hys⟩ := mem_image.mp hsZ
    obtain ⟨u, hu, hu1, hu2⟩ := hsurj s hs y hy
    have h1 : u.val q0 = y ⟨q0, hq0p⟩ := congrFun hu2 ⟨q0, hq0p⟩
    have h2 : u.val p = s := hu1
    have : u.val p = u.val q0 := by rw [h2, h1, hys]
    exact hq0p (u.2 this).symm
  have hWZ : Disjoint W Z := by
    rw [disjoint_left]
    intro z hzW hzZ
    obtain ⟨r, hr, hrz⟩ := mem_image.mp hzW
    obtain ⟨y, hy, hyz⟩ := mem_image.mp hzZ
    obtain ⟨hrq, hrp⟩ := mem_erase.mp hr
    obtain ⟨v, hv, hvy⟩ := hword y hy
    have e1 : v.val q0 = y ⟨q0, hq0p⟩ := congrFun hvy ⟨q0, hq0p⟩
    have e2 : v.val r = a.val r := hagree v hv r hrq
    have : v.val q0 = v.val r := by rw [e1, hyz, e2, hrz]
    exact hrq (v.2 this).symm
  have hdisj : Disjoint (I ∪ W) Z := disjoint_union_left.mpr ⟨hIZ, hWZ⟩
  have hcardle : (I ∪ W ∪ Z).card ≤ n := by
    have := card_le_univ (I ∪ W ∪ Z)
    simpa using this
  rw [card_union_of_disjoint hdisj, card_union_of_disjoint hIW, hWcard, hZcard] at hcardle
  have hKp : 2 ≤ K := by
    have := p.2
    have := q.2
    by_contra hc
    have : p = q := Fin.ext (by omega)
    exact hpq this
  omega

end Arrangement.ThirdRowEq2

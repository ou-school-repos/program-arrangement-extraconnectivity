import Arrangement.EdgeSecondWindow
import Arrangement.EdgeNextWindowCuts

/-!
# The second window: the assembled bound and `λ_(m+2)(A(n,k))`

`λ_(m+2)(A(k+m, k)) = (m+1)(k-1)m + 2km - 6` for all `k ≥ 2` and `m ≥ 2`.
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset Relation

/-! ## All slices small -/

private lemma second_small_arith (K M : ℤ) (hK : 2 ≤ K) (hM : 2 ≤ M) :
    K * ((M + 1) * (K * M) + 2 * ((K + 1) * M) - 6) ≤
      (K + 1) * ((2 * M + 2) * ((K - 1) * M)) := by
  have e : (K + 1) * ((2 * M + 2) * ((K - 1) * M)) -
      K * ((M + 1) * (K * M) + 2 * ((K + 1) * M) - 6) =
      (M - 2) * (M * (K ^ 2 - 2) + K ^ 2 - 2 * K - 6) + 2 * ((K - 2) * (K + 3)) := by ring
  have h1 : 0 ≤ (M - 2) * (M * (K ^ 2 - 2) + K ^ 2 - 2 * K - 6) := by
    rcases eq_or_lt_of_le hM with h | h
    · rw [← h]; simp
    rcases eq_or_lt_of_le hK with h' | h'
    · rw [← h']
      exact mul_nonneg (by omega) (by omega)
    refine mul_nonneg (by omega) ?_
    have h9 : 9 ≤ K ^ 2 := by nlinarith
    have h2 : 2 * (K ^ 2 - 2) ≤ M * (K ^ 2 - 2) := mul_le_mul_of_nonneg_right hM (by omega)
    nlinarith
  have h2 : 0 ≤ (K - 2) * (K + 3) := mul_nonneg (by omega) (by omega)
  omega

private lemma second_window_small (m k' : ℕ) (hm : 2 ≤ m) (hk' : 2 ≤ k')
    (S : Finset (ArrVertex (k' + m + 1) (k' + 1))) (hlo : 2 * m + 2 ≤ S.card)
    (hsmall : ∀ (p : Fin (k' + 1)) (s), (sliceAt0 (front p S) s).card ≤ m + 2) :
    (m + 1) * (k' * m) + 2 * ((k' + 1) * m) - 6 ≤ (edgeBdry S).card := by
  classical
  set T := (m + 1) * (k' * m) + 2 * ((k' + 1) * m) - 6 with hT
  set R := S.card with hR
  have h6 : 6 ≤ 2 * ((k' + 1) * m) := by
    have : 2 * 2 ≤ (k' + 1) * m := Nat.mul_le_mul (by omega) hm
    omega
  have hTz : (T : ℤ) = (m + 1) * (k' * m) + 2 * ((k' + 1) * m) - 6 := by
    rw [hT, Nat.cast_sub (le_trans h6 (Nat.le_add_left _ _))]
    push_cast
    ring
  have hid := sum_inSlice_front (n := k' + m) (k := k') S
  have hsumR : ∀ p : Fin (k' + 1), ∑ s, (sliceAt0 (front p S) s).card = R := fun p => by
    rw [card_sliceAt0_sum, card_front]
  have total : (k' + 1) * (R * ((k' - 1) * m)) ≤ k' * (edgeBdry S).card := by
    rw [← hid]
    have : ∀ p : Fin (k' + 1), R * ((k' - 1) * m) ≤
        ∑ s, (edgeBdry (sliceAt0 (front p S) s)).card := by
      intro p
      rw [← hsumR p, sum_mul]
      exact sum_le_sum fun s _ =>
        second_light (k := k') hm (by omega) (by omega) _ (hsmall p s)
    refine le_trans (le_of_eq ?_) (sum_le_sum fun p _ => this p)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have key : k' * T ≤ (k' + 1) * (R * ((k' - 1) * m)) := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlo))
    have h := second_small_arith k' m (by exact_mod_cast hk') (by exact_mod_cast hm)
    rw [← hTz] at h
    have e : ((k' - 1 : ℕ) : ℤ) = k' - 1 := by omega
    rw [← e] at h
    exact_mod_cast h
  exact Nat.le_of_mul_le_mul_left (key.trans total) (by omega)

/-! ## The assembled lower bound -/

private lemma second_post_clique {m k n : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k) (hn : n = m + k)
    (S : Finset (ArrVertex n k)) (h1 : m + 3 ≤ S.card) (h2 : S.card ≤ 2 * m + 1) :
    k * m * (m + 3) ≤ (edgeBdry S).card + (m + 1) * m + 6 := by
  subst hn
  exact Arrangement.EdgeSmall.edgeBdry_ge_post_clique hk hm S h1 h2

/-- **The second edge window.** For `m + 3 ≤ |S| ≤ |V| / 2` in `A(k + m, k)` with
`m ≥ 2`, the edge boundary is at least `(m+1)(k-1)m + 2km - 6`. -/
theorem second_window_bound (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    ∀ n, n = k + m → ∀ S : Finset (ArrVertex n k), m + 3 ≤ S.card →
      2 * S.card ≤ n.descFactorial k →
      (m + 1) * ((k - 1) * m) + 2 * (k * m) - 6 ≤ (edgeBdry S).card := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn S hlo hhalf
    obtain rfl : n = 2 + m := hn
    have e : (2 + m).descFactorial 2 = (2 + m) * (m + 1) := by
      rw [show 2 + m = m + 2 by omega]
      simp [Nat.descFactorial_succ, Nat.mul_comm]
    have h := second_window_two m hm S hlo (e ▸ hhalf)
    rw [show (2 - 1) * m = m by omega, show 2 * (2 * m) = 4 * m by omega]
    exact h
  | succ k' hk' ih =>
    intro n hn S hlo hhalf
    obtain rfl : n = k' + m + 1 := by omega
    change (m + 1) * (k' * m) + 2 * ((k' + 1) * m) - 6 ≤ (edgeBdry S).card
    by_cases hfew : S.card ≤ 2 * m + 1
    · have h := second_post_clique (k := k' + 1) (n := k' + m + 1) hm (by omega) (by omega)
        S hlo hfew
      have e : (k' + 1) * m * (m + 3) =
          (m + 1) * (k' * m) + 2 * ((k' + 1) * m) + (m + 1) * m := by ring
      omega
    by_cases hbig : ∃ (p : Fin (k' + 1)) (s : Fin (k' + m + 1)),
        m + 3 ≤ (sliceAt0 (front p S) s).card
    · obtain ⟨p, s, hs⟩ := hbig
      have hhalf' : 2 * S.card ≤ (k' + m + 1) * (k' + m).descFactorial k' := by
        rwa [Nat.succ_descFactorial_succ] at hhalf
      have h := second_window_step m k' hm hk' (fun U h1 h2 => ih (k' + m) rfl U h1 h2)
        (front p S) (by rwa [card_front]) ⟨s, hs⟩
      rwa [card_edgeBdry_front] at h
    · push Not at hbig
      exact second_window_small m k' hm hk' S (by omega) fun p s => by
        have := hbig p s
        omega

/-! ## The witness: a full line with two pendants on a second line -/

section Witness

variable {m j : ℕ}

private def base (hm : 1 ≤ m) : ArrVertex (j + 2 + m) (j + 2) :=
  ⟨fun r => ⟨r.val, by omega⟩, fun a b h => by
    apply Fin.ext
    exact congrArg (fun x : Fin (j + 2 + m) => x.val) h⟩

private def pendant (hm : 1 ≤ m) : ArrVertex (j + 2 + m) (j + 2) :=
  ⟨fun r => if r = 1 then ⟨j + 2, by omega⟩ else ⟨r.val, by omega⟩, fun a b h => by
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · rw [ha, hb]
    · simp only [ha, hb, ite_true, ite_false, Fin.mk.injEq] at h
      have := b.isLt
      omega
    · simp only [ha, hb, ite_true, ite_false, Fin.mk.injEq] at h
      have := a.isLt
      omega
    · simp only [ha, hb, ite_false, Fin.mk.injEq] at h
      exact Fin.ext h⟩

private noncomputable def line (hm : 1 ≤ m) : Finset (ArrVertex (j + 2 + m) (j + 2)) :=
  univ.filter fun w => ∀ r, r ≠ 0 → w.val r = (base hm).val r

/-- **A witness of size `m + 3`**: a full line `L` through `u` together with two
more words of a second line through `u`. -/
private lemma exists_line_two_pendants (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    ∃ S : Finset (ArrVertex (k + m) k), S.card = m + 3 ∧
      (edgeBdry S).card = (m + 1) * ((k - 1) * m) + 2 * (k * m) - 6 ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x y) ∧
      (∀ y ∉ S, (nbrs y ∩ S).card ≤ 3 ∧ (m = 2 → (nbrs y ∩ S).card ≤ 2)) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hm1 : 1 ≤ m := by omega
  set u := base (j := j) hm1 with hu
  set v := pendant (j := j) hm1 with hv
  set L := line (j := j) hm1 with hL
  have memL : ∀ w, w ∈ L ↔ ∀ r, r ≠ 0 → w.val r = u.val r := fun w => by
    simp [hL, line, hu]
  have h10 : (1 : Fin (j + 2)) ≠ 0 := fun h => by simpa using congrArg Fin.val h
  have h01 : (0 : Fin (j + 2)) ≠ 1 := h10.symm
  have v1 : (v.val 1).val = j + 2 := by simp [hv, pendant]
  have vne : ∀ r, r ≠ 1 → v.val r = u.val r := fun r hr => by
    simp [hv, hu, pendant, base, hr]
  have u1 : (u.val 1).val = 1 := by simp [hu, base]
  have u0 : (u.val 0).val = 0 := by simp [hu, base]
  have v1u : v.val 1 ≠ u.val 1 := fun h => by
    have := congrArg Fin.val h
    omega
  have huL : u ∈ L := (memL u).mpr fun _ _ => rfl
  have hvL : v ∉ L := fun h => v1u ((memL v).mp h 1 h10)
  have huv : arr_adjacent u v :=
    adj_of_single_diff 1 v1u.symm fun r hr => (vne r hr).symm
  have lineAdj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → arr_adjacent a b := by
    intro a ha b hb hab
    have hrest : ∀ r, r ≠ 0 → a.val r = b.val r := fun r hr =>
      ((memL a).mp ha r hr).trans ((memL b).mp hb r hr).symm
    refine adj_of_single_diff 0 (fun h => hab (Subtype.ext (funext fun r => ?_))) hrest
    by_cases hr : r = 0
    · rw [hr]; exact h
    · exact hrest r hr
  have hLcard : L.card = m + 1 := by
    have himg : L.image (fun w => w.val 0) =
        insert (u.val 0) (univ.filter fun s => ∀ r, u.val r ≠ s) := by
      ext s
      simp only [mem_image, mem_insert, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, rfl⟩
        by_cases h : w.val 0 = u.val 0
        · exact Or.inl h
        refine Or.inr fun r hr => ?_
        by_cases hr0 : r = 0
        · rw [hr0] at hr; exact h hr.symm
        · have := w.property (((memL w).mp hw r hr0).trans hr)
          exact hr0 this
      · rintro (rfl | hs)
        · exact ⟨u, huL, rfl⟩
        have hinj : Function.Injective (Function.update u.val 0 s) := by
          intro a b hab
          by_cases ha : a = 0 <;> by_cases hb : b = 0
          · rw [ha, hb]
          · subst ha
            rw [Function.update_self, Function.update_of_ne hb] at hab
            exact absurd hab.symm (hs b)
          · subst hb
            rw [Function.update_self, Function.update_of_ne ha] at hab
            exact absurd hab (hs a)
          · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
            exact u.property hab
        refine ⟨⟨_, hinj⟩, (memL _).mpr fun r hr => Function.update_of_ne hr _ _, ?_⟩
        exact Function.update_self (0 : Fin (j + 2)) s u.val
    have hinj : Set.InjOn (fun w : ArrVertex (j + 2 + m) (j + 2) => w.val 0) L := by
      intro a ha b hb h
      refine Subtype.ext (funext fun r => ?_)
      by_cases hr : r = 0
      · rw [hr]; exact h
      · exact ((memL a).mp ha r hr).trans ((memL b).mp hb r hr).symm
    rw [← card_image_of_injOn hinj, himg, card_insert_of_notMem, card_unused]
    · omega
    · simp
  -- The third word of the second line.
  set w : ArrVertex (j + 2 + m) (j + 2) :=
    ⟨fun r => if r = 1 then ⟨j + 3, by omega⟩ else ⟨r.val, by omega⟩, fun a b h => by
      by_cases ha : a = 1 <;> by_cases hb : b = 1
      · rw [ha, hb]
      · simp only [ha, hb, ite_true, ite_false, Fin.mk.injEq] at h
        have := b.isLt
        omega
      · simp only [ha, hb, ite_true, ite_false, Fin.mk.injEq] at h
        have := a.isLt
        omega
      · simp only [ha, hb, ite_false, Fin.mk.injEq] at h
        exact Fin.ext h⟩ with hw
  have w1 : (w.val 1).val = j + 3 := by simp [hw]
  have wne : ∀ r, r ≠ 1 → w.val r = u.val r := fun r hr => by
    simp [hw, hu, base, hr]
  have w1u : w.val 1 ≠ u.val 1 := fun h => by
    have := congrArg Fin.val h
    omega
  have w1v : w.val 1 ≠ v.val 1 := fun h => by
    have := congrArg Fin.val h
    omega
  have hwL : w ∉ L := fun h => w1u ((memL w).mp h 1 h10)
  have huw : arr_adjacent u w :=
    adj_of_single_diff 1 w1u.symm fun r hr => (wne r hr).symm
  have hvw : arr_adjacent v w :=
    adj_of_single_diff 1 w1v.symm fun r hr => (vne r hr).trans (wne r hr).symm
  have hvw' : v ≠ w := fun h => w1v (by rw [h])
  have memN : ∀ x y : ArrVertex (j + 2 + m) (j + 2), y ∈ nbrs x ↔ arr_adjacent x y :=
    fun x y => by simp [nbrs]
  -- A word off the line has at most one neighbor on it.
  have offLine : ∀ y ∉ L, ∀ a ∈ L, ∀ b ∈ L, arr_adjacent y a → arr_adjacent y b → a = b := by
    intro y hy a ha b hb hya hyb
    by_contra hab
    have hab0 : a.val 0 ≠ b.val 0 := fun h => hab (Subtype.ext (funext fun r => by
      by_cases hr : r = 0
      · rw [hr]; exact h
      · exact ((memL a).mp ha r hr).trans ((memL b).mp hb r hr).symm))
    obtain ⟨p, hp⟩ : ∃ p, y.val p ≠ a.val p := by
      by_contra h
      push Not at h
      exact hy (Subtype.ext (funext h) ▸ ha)
    have hrest := agree_of_adj_of_ne hya hp
    by_cases hp0 : p = 0
    · exact hy ((memL y).mpr fun r hr => (hrest r (hp0 ▸ hr)).trans ((memL a).mp ha r hr))
    have y0 : y.val 0 ≠ b.val 0 := by
      rw [hrest 0 (Ne.symm hp0)]; exact hab0
    have hp' := agree_of_adj_of_ne hyb y0 p hp0
    exact hp (hp'.trans (((memL b).mp hb p hp0).trans ((memL a).mp ha p hp0).symm))
  -- A pendant of the second line sees only `u` on the first.
  have nbrL : ∀ z : ArrVertex (j + 2 + m) (j + 2), (∀ r, r ≠ 1 → z.val r = u.val r) →
      z.val 1 ≠ u.val 1 → ∀ a ∈ L, arr_adjacent a z → a = u := by
    intro z hz hz1 a ha haz
    by_contra hau
    have a0 : a.val 0 ≠ z.val 0 := by
      rw [hz 0 h01]
      exact fun h => hau (Subtype.ext (funext fun r => by
        by_cases hr : r = 0
        · rw [hr]; exact h
        · exact (memL a).mp ha r hr))
    have := agree_of_adj_of_ne haz a0 1 h10
    exact hz1 (this.symm.trans ((memL a).mp ha 1 h10))
  set S := insert v (insert w L) with hS
  have hvS : v ∉ insert w L := by
    rw [mem_insert]
    exact fun h => h.elim hvw' hvL
  have hScard : S.card = m + 3 := by
    rw [hS, card_insert_of_notMem hvS, card_insert_of_notMem hwL, hLcard]
  have memS : ∀ z, z ∈ S ↔ z = v ∨ z = w ∨ z ∈ L := fun z => by
    simp only [hS, mem_insert]
  have huS : u ∈ S := (memS u).mpr (Or.inr (Or.inr huL))
  have pend : ∀ z z' : ArrVertex (j + 2 + m) (j + 2), (z = v ∧ z' = w) ∨ (z = w ∧ z' = v) →
      nbrs z ∩ S = {u, z'} := by
    intro z z' hzz
    have hz : ∀ r, r ≠ 1 → z.val r = u.val r := by
      rcases hzz with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [vne, wne]
    have hz1 : z.val 1 ≠ u.val 1 := by
      rcases hzz with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [v1u, w1u]
    have huz : arr_adjacent u z := by
      rcases hzz with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [huv, huw]
    have hzz' : arr_adjacent z z' := by
      rcases hzz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hvw, arr_adjacent_symm hvw]
    have hz'S : z' ∈ S := by
      rcases hzz with ⟨_, rfl⟩ | ⟨_, rfl⟩
      exacts [(memS _).mpr (Or.inr (Or.inl rfl)), (memS _).mpr (Or.inl rfl)]
    ext t
    rw [mem_inter, memN, memS, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, ht | ht | ht⟩
      · rcases hzz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (ht ▸ h) (arr_adjacent_irrefl _)
        · exact Or.inr ht
      · rcases hzz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ht
        · exact absurd (ht ▸ h) (arr_adjacent_irrefl _)
      · exact Or.inl (nbrL z hz hz1 t ht (arr_adjacent_symm h))
    · rintro (rfl | rfl)
      · exact ⟨arr_adjacent_symm huz, (memS _).mp huS⟩
      · exact ⟨hzz', (memS _).mp hz'S⟩
  refine ⟨S, hScard, ?_, ?_, ?_⟩
  · have hsum := card_edgeBdry_add_inner S
    rw [hScard, show j + 2 + m - (j + 2) = m by omega] at hsum
    have hline : ∀ a ∈ L, a ≠ u → nbrs a ∩ S = L.erase a := by
      intro a ha hau
      ext z
      rw [mem_inter, memN, mem_erase, memS]
      constructor
      · rintro ⟨h, rfl | rfl | hz⟩
        · exact absurd (nbrL _ vne v1u a ha h) hau
        · exact absurd (nbrL _ wne w1u a ha h) hau
        · exact ⟨fun e => arr_adjacent_irrefl a (e ▸ h), hz⟩
      · rintro ⟨hne, hz⟩
        exact ⟨lineAdj a ha z hz hne.symm, Or.inr (Or.inr hz)⟩
    have hu' : nbrs u ∩ S = insert v (insert w (L.erase u)) := by
      ext z
      rw [mem_inter, memN, memS, mem_insert, mem_insert, mem_erase]
      constructor
      · rintro ⟨h, rfl | rfl | hz⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨fun e => arr_adjacent_irrefl u (e ▸ h), hz⟩)
      · rintro (rfl | rfl | ⟨hne, hz⟩)
        · exact ⟨huv, Or.inl rfl⟩
        · exact ⟨huw, Or.inr (Or.inl rfl)⟩
        · exact ⟨lineAdj u huL z hz hne.symm, Or.inr (Or.inr hz)⟩
    have hinner : ∑ x ∈ S, (nbrs x ∩ S).card = m * m + m + 6 := by
      have huv' : u ≠ v := fun h => hvL (h ▸ huL)
      have huw' : u ≠ w := fun h => hwL (h ▸ huL)
      have eu : (nbrs u ∩ S).card = m + 2 := by
        rw [hu', card_insert_of_notMem, card_insert_of_notMem, card_erase_of_mem huL, hLcard]
        · omega
        · exact fun h => hwL (mem_of_mem_erase h)
        · rw [mem_insert]
          exact fun h => h.elim hvw' fun h => hvL (mem_of_mem_erase h)
      have eL : ∑ x ∈ L.erase u, (nbrs x ∩ S).card = m * m := by
        rw [sum_congr rfl (g := fun _ => m) (fun a ha => by
          rw [hline a (mem_of_mem_erase ha) (ne_of_mem_erase ha),
            card_erase_of_mem (mem_of_mem_erase ha), hLcard]
          rfl), sum_const, card_erase_of_mem huL, hLcard, smul_eq_mul, Nat.add_sub_cancel]
      conv_lhs => arg 1; rw [hS]
      rw [sum_insert hvS, sum_insert hwL, ← add_sum_erase L _ huL, eL, eu,
        pend v w (Or.inl ⟨rfl, rfl⟩), pend w v (Or.inr ⟨rfl, rfl⟩), card_pair huw',
        card_pair huv']
      ring
    rw [hinner] at hsum
    have e : (m + 3) * ((j + 2) * m) =
        (m + 1) * ((j + 2 - 1) * m) + 2 * ((j + 2) * m) + (m * m + m) := by
      rw [show j + 2 - 1 = j + 1 by omega]
      ring
    have h6 : 6 ≤ 2 * ((j + 2) * m) := by
      have : 2 * 2 ≤ (j + 2) * m := Nat.mul_le_mul (by omega) hm
      omega
    omega
  · have toU : ∀ x ∈ S, ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x u ∧
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) u x := by
      intro x hx
      by_cases hxu : x = u
      · rw [hxu]; exact ⟨.refl, .refl⟩
      have hadj : arr_adjacent x u := by
        rcases (memS x).mp hx with h | h | h
        · rw [h]; exact arr_adjacent_symm huv
        · rw [h]; exact arr_adjacent_symm huw
        · exact lineAdj x h u huL hxu
      exact ⟨.single ⟨hadj, hx, huS⟩, .single ⟨arr_adjacent_symm hadj, huS, hx⟩⟩
    exact fun x hx y hy => (toU x hx).1.trans (toU y hy).2
  · intro y hy
    have hyv : y ≠ v := fun h => hy ((memS y).mpr (Or.inl h))
    have hyw : y ≠ w := fun h => hy ((memS y).mpr (Or.inr (Or.inl h)))
    have hyL : y ∉ L := fun h => hy ((memS y).mpr (Or.inr (Or.inr h)))
    have one : (nbrs y ∩ L).card ≤ 1 := card_le_one.mpr fun a ha b hb => by
      rw [mem_inter, memN] at ha hb
      exact offLine y hyL a ha.2 b hb.2 ha.1 hb.1
    have hsub : nbrs y ∩ S ⊆ insert v (insert w (nbrs y ∩ L)) := by
      intro z hz
      rw [mem_inter, memS] at hz
      rcases hz.2 with h | h | h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_insert.mpr (Or.inl h))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hz.1, h⟩))
    refine ⟨(card_le_card hsub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by omega)) 1)), fun hm2 => ?_⟩
    -- With two spare letters, no outside word sees both pendants.
    have notboth : ¬ (arr_adjacent y v ∧ arr_adjacent y w) := by
      rintro ⟨hav, haw⟩
      have off : ∀ r, r ≠ 1 → y.val r = u.val r := by
        obtain ⟨p, hp⟩ : ∃ p, y.val p ≠ v.val p := by
          by_contra h
          push Not at h
          exact hyv (Subtype.ext (funext h))
        have hrest := agree_of_adj_of_ne hav hp
        by_cases hp1 : p = 1
        · exact fun r hr => (hrest r (hp1 ▸ hr)).trans (vne r hr)
        exfalso
        have y1 : y.val 1 = v.val 1 := hrest 1 (Ne.symm hp1)
        have y1w : y.val 1 ≠ w.val 1 := by rw [y1]; exact w1v.symm
        exact hp ((agree_of_adj_of_ne haw y1w p hp1).trans ((wne p hp1).trans (vne p hp1).symm))
      -- Coordinate `1` of `y` must then be a letter used by `u`, `v` or `w`.
      have h1 := (y.val 1).isLt
      by_cases hlt : (y.val 1).val < j + 2
      · have hr : (⟨(y.val 1).val, hlt⟩ : Fin (j + 2)) = 1 := by
          by_contra hr
          have h3 : y.val ⟨(y.val 1).val, hlt⟩ = y.val 1 := (off _ hr).trans (by
            apply Fin.ext
            simp [hu, base])
          exact hr (y.property h3)
        have e1 : y.val 1 = u.val 1 := Fin.ext (by
          rw [u1]; simpa using congrArg Fin.val hr)
        refine hyL ((memL y).mpr fun r _ => ?_)
        by_cases hr1 : r = 1
        · rw [hr1]; exact e1
        · exact off r hr1
      · have : (y.val 1).val = j + 2 ∨ (y.val 1).val = j + 3 := by omega
        rcases this with h | h
        · refine hyv (Subtype.ext (funext fun r => ?_))
          by_cases hr : r = 1
          · rw [hr]; exact Fin.ext (by rw [v1]; exact h)
          · exact (off r hr).trans (vne r hr).symm
        · refine hyw (Subtype.ext (funext fun r => ?_))
          by_cases hr : r = 1
          · rw [hr]; exact Fin.ext (by rw [w1]; exact h)
          · exact (off r hr).trans (wne r hr).symm
    by_cases hav : arr_adjacent y v
    · have haw : ¬ arr_adjacent y w := fun h => notboth ⟨hav, h⟩
      have hsub' : nbrs y ∩ S ⊆ insert v (nbrs y ∩ L) := by
        intro z hz
        rcases mem_insert.mp (hsub hz) with h | h
        · exact mem_insert.mpr (Or.inl h)
        rcases mem_insert.mp h with h | h
        · exact absurd ((memN _ _).mp (mem_inter.mp hz).1) (h ▸ haw)
        · exact mem_insert_of_mem h
      exact (card_le_card hsub').trans ((card_insert_le _ _).trans (by omega))
    · have hsub' : nbrs y ∩ S ⊆ insert w (nbrs y ∩ L) := by
        intro z hz
        rcases mem_insert.mp (hsub hz) with h | h
        · exact absurd ((memN _ _).mp (mem_inter.mp hz).1) (h ▸ hav)
        · exact h
      exact (card_le_card hsub').trans ((card_insert_le _ _).trans (by omega))

end Witness

/-! ## The cut theorem -/

/-- A set of size `h + 1` with minimum boundary among sets of at least that size,
connected inside and with every outside word in a large connected outside part,
determines `λ_h`. -/
private lemma isLeast_extraEdgeCut_of_witness {n k : ℕ} (h c : ℕ)
    (hN : 2 * (h + 1) ≤ n.descFactorial k)
    (lower : ∀ S : Finset (ArrVertex n k), h + 1 ≤ S.card →
      2 * S.card ≤ n.descFactorial k → c ≤ (edgeBdry S).card)
    (wit : ∃ S : Finset (ArrVertex n k), S.card = h + 1 ∧ (edgeBdry S).card = c ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x y) ∧
      (∀ x ∉ S, ∃ T : Finset (ArrVertex n k), h + 1 ≤ T.card ∧ Disjoint T S ∧
        ∀ y ∈ T, ReflTransGen (fun a b => arr_adjacent a b ∧ a ∉ S ∧ b ∉ S) x y)) :
    IsLeast {c' : ℕ | ∃ F : Finset (Sym2 (ArrVertex n k)),
        IsExtraEdgeCut h F ∧ F.card = c'} c := by
  classical
  set N := n.descFactorial k with hNdef
  have hV : Fintype.card (ArrVertex n k) = N := card_arrVertex _ _
  refine ⟨?_, fun c' hc => ?_⟩
  swap
  · obtain ⟨F, ⟨⟨x, y, hxy⟩, hcomp⟩, rfl⟩ := hc
    set C := survivingComp F x with hC
    have hCy : survivingComp F y ⊆ univ \ C := by
      intro z hz
      refine mem_sdiff.mpr ⟨mem_univ _, fun hx => hxy ?_⟩
      exact (mem_filter.mp hx).2.trans (surviving_symm F (mem_filter.mp hz).2)
    have hC_ge : h + 1 ≤ C.card := hcomp x
    have hCc_ge : h + 1 ≤ (univ \ C).card := (hcomp y).trans (card_le_card hCy)
    set S := if 2 * C.card ≤ N then C else univ \ C with hSdef
    have hS_lo : h + 1 ≤ S.card := by
      rw [hSdef]; split_ifs <;> assumption
    have hS_half : 2 * S.card ≤ N := by
      rw [hSdef]
      split_ifs with hle
      · exact hle
      · rw [card_sdiff_of_subset (subset_univ _), card_univ, hV]; omega
    have hbdry : (edgeBdry S).card ≤ F.card := by
      refine card_le_card_of_injOn (fun uv => s(uv.1, uv.2)) ?_ ?_
      · rintro ⟨u, v⟩ huv
        simp only [edgeBdry, mem_coe, mem_filter, mem_product, mem_sdiff, mem_univ,
          true_and] at huv ⊢
        by_contra hnotF
        have hsurv : survivingAdj F u v := ⟨huv.2, hnotF⟩
        rw [hSdef] at huv
        split_ifs at huv with hle
        · exact huv.1.2 (mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp huv.1.1).2.trans (.single hsurv)⟩)
        · have hvC : v ∈ C := by simpa using huv.1.2
          have huC : u ∉ C := (mem_sdiff.mp huv.1.1).2
          exact huC (mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp hvC).2.trans (.single (survivingAdj_symm F hsurv))⟩)
      · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
        rw [mem_coe] at h₁ h₂
        have hu₁ : u₁ ∈ S := (mem_product.mp (mem_filter.mp h₁).1).1
        have hv₂ : v₂ ∉ S := (mem_sdiff.mp (mem_product.mp (mem_filter.mp h₂).1).2).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd hu₁ hv₂
    exact (lower S hS_lo hS_half).trans hbdry
  obtain ⟨S, hS, hbd, hin, hout⟩ := wit
  set F := (edgeBdry S).image (fun uv => s(uv.1, uv.2)) with hFdef
  have memB : ∀ u v, (u, v) ∈ edgeBdry S ↔ (u ∈ S ∧ v ∉ S) ∧ arr_adjacent u v := by
    intro u v
    simp only [edgeBdry, mem_filter, mem_product, mem_sdiff, mem_univ, true_and]
  have hFcard : F.card = (edgeBdry S).card := by
    refine card_image_of_injOn ?_
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    rw [mem_coe, memB] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₁.1.1 h₂.1.2
  have hcross : ∀ a b, arr_adjacent a b → (s(a, b) ∈ F ↔ ¬(a ∈ S ↔ b ∈ S)) := by
    intro a b hab
    constructor
    · intro hm'
      obtain ⟨⟨u, v⟩, huv, he⟩ := mem_image.mp hm'
      rw [memB] at huv
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun h => huv.1.2 (h.mp huv.1.1)
      · exact fun h => huv.1.2 (h.mpr huv.1.1)
    · intro hne
      by_cases ha : a ∈ S
      · exact mem_image.mpr ⟨(a, b), (memB _ _).mpr
          ⟨⟨ha, fun hb => hne (iff_of_true ha hb)⟩, hab⟩, rfl⟩
      · have hb : b ∈ S := by
          by_contra hb
          exact hne (iff_of_false ha hb)
        exact mem_image.mpr ⟨(b, a), (memB _ _).mpr ⟨⟨hb, ha⟩, arr_adjacent_symm hab⟩,
          Sym2.eq_swap⟩
  have hinv : ∀ a b, ReflTransGen (survivingAdj F) a b → (a ∈ S ↔ b ∈ S) := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ h ih =>
      refine ih.trans ?_
      by_contra hne
      exact h.2 ((hcross _ _ h.1).mpr hne)
  refine ⟨F, ⟨?_, fun x => ?_⟩, hFcard.trans hbd⟩
  · obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨y, hy⟩ : (univ \ S).Nonempty := card_pos.mp (by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hV]; omega)
    exact ⟨x, y, fun hxy => (mem_sdiff.mp hy).2 ((hinv x y hxy).mp hx)⟩
  · by_cases hx : x ∈ S
    · have : S ⊆ survivingComp F x := fun y hy =>
        mem_filter.mpr ⟨mem_univ _, ReflTransGen.mono (fun a b hab =>
          ⟨hab.1, fun h => (hcross a b hab.1).mp h (iff_of_true hab.2.1 hab.2.2)⟩) x y
          (hin x hx y hy)⟩
      have := card_le_card this
      omega
    · obtain ⟨T, hT, hTS, hconn⟩ := hout x hx
      have : T ⊆ survivingComp F x := fun y hy =>
        mem_filter.mpr ⟨mem_univ _, ReflTransGen.mono (fun a b hab =>
          ⟨hab.1, fun h => (hcross a b hab.1).mp h (iff_of_false hab.2.1 hab.2.2)⟩) x y
          (hconn y hy)⟩
      have := card_le_card this
      omega

/-- **`λ_(m+2)(A(k+m, k)) = (m+1)(k-1)m + 2km - 6`** for all `k ≥ 2` and `m ≥ 2`. -/
theorem second_extra_edge_connectivity (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        IsExtraEdgeCut (m + 2) F ∧ F.card = c}
      ((m + 1) * ((k - 1) * m) + 2 * (k * m) - 6) := by
  classical
  have hNbig : 2 * (m + 3) ≤ (k + m).descFactorial k := by
    have h1 := descFactorial_ge_top_two (k + m) k (by omega) (by omega)
    have h2 : (m + 2) * (m + 1) ≤ (k + m) * (k + m - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : 2 * (m + 3) ≤ (m + 2) * (m + 1) := by nlinarith
    exact h3.trans (h2.trans h1)
  refine isLeast_extraEdgeCut_of_witness (m + 2) _ hNbig
    (fun S h1 h2 => second_window_bound m hm k hk _ rfl S h1 h2) ?_
  rcases eq_or_lt_of_le hk with h2 | h3
  · subst h2
    -- For `k = 2` the row filling of `m + 3` words has both sides connected.
    have hn : 3 ≤ 2 + m := by omega
    have hlt : m + 3 < (2 + m) * (2 + m - 1) := by
      rw [show 2 + m - 1 = m + 1 by omega]
      nlinarith
    obtain ⟨S, hS, hW, hin, hout⟩ := Arrangement.A2Profile.exists_rowFilled hn (m + 3) hlt
    refine ⟨S, hS, ?_, hin, fun x hx => ?_⟩
    · have h := Arrangement.A2Profile.card_edgeBdry_eq S
      rw [hS, hW] at h
      have hp : Arrangement.A2Profile.profile (2 + m) (m + 3) =
          Arrangement.A2Profile.gq ((m : ℤ) + 2) 1 2 := by
        rw [Arrangement.A2Profile.profile_eq (2 + m) (m + 3) (by omega) 1 2 (by norm_num)
          (by norm_num) (by push_cast; omega) (by push_cast; ring)]
        congr 1
        push_cast
        ring
      rw [hp] at h
      unfold Arrangement.A2Profile.gq at h
      rw [min_eq_left (by omega)] at h
      have h' : ((edgeBdry S).card : ℤ) = (m + 1) * m + 4 * m - 6 := by
        rw [h]; push_cast; ring
      have h6 : 6 ≤ (m + 1) * m + 2 * (2 * m) := by omega
      rw [show (2 - 1) * m = m by omega]
      have : (((m + 1) * m + 2 * (2 * m) - 6 : ℕ) : ℤ) = (edgeBdry S).card := by
        rw [Nat.cast_sub h6, h']
        push_cast
        ring
      exact_mod_cast this.symm
    · have hx' : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hx⟩
      refine ⟨univ \ S, ?_, sdiff_disjoint, fun y hy => ?_⟩
      · have hV : Fintype.card (ArrVertex (2 + m) 2) = (2 + m).descFactorial 2 :=
          card_arrVertex _ _
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hV, hS]; omega
      · exact ReflTransGen.mono (fun a b hab =>
          ⟨hab.1, (mem_sdiff.mp hab.2.1).2, (mem_sdiff.mp hab.2.2).2⟩) x y (hout x hx' y hy)
  · obtain ⟨S, hS, hbd, hin, hfew⟩ := exists_line_two_pendants m k hm hk
    refine ⟨S, hS, hbd, hin, fun x hx => ?_⟩
    refine ⟨insert x (nbrs x \ S), ?_, ?_, fun y hy => ?_⟩
    · have hx0 : x ∉ nbrs x \ S := fun h =>
        arr_adjacent_irrefl x (mem_filter.mp (mem_sdiff.mp h).1).2
      have h1 := card_sdiff_add_card_inter (nbrs x) S
      rw [card_nbrs, show k + m - k = m by omega] at h1
      rw [card_insert_of_notMem hx0]
      obtain ⟨h3', h2'⟩ := hfew x hx
      have h3m : 3 * m ≤ k * m := Nat.mul_le_mul_right _ h3
      by_cases hm2 : m = 2
      · have := h2' hm2
        omega
      · omega
    · refine disjoint_left.mpr fun y hy => ?_
      rcases mem_insert.mp hy with h | h
      · exact h ▸ hx
      · exact (mem_sdiff.mp h).2
    · rcases mem_insert.mp hy with h | h
      · rw [h]
      · obtain ⟨hn, hyS⟩ := mem_sdiff.mp h
        exact .single ⟨(mem_filter.mp hn).2, hx, hyS⟩

end Arrangement.EdgeConnectivity

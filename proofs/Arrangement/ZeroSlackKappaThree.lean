import Arrangement.FullLineBoundary
import Arrangement.HullK2All
import Arrangement.LinearSlackCap
import Arrangement.RestrictedCliqueCut
import Arrangement.RestrictedKappa
import Arrangement.SliceLift

/-!
# Zero slack for restricted connectivity at `k = 3`, `h = m`

For `m ≥ 10`, a set `S` of `A(m+3,3)` with `2|S| + |∂S| ≤ |V|` and minimum
degree at least `m` has at least `2m(m+1)` outside neighbors. The set is sliced
along the last coordinate and compared with the exact profile of `A(m+2,2)`.
The neighbors of a full line attain the bound, so `κ^(m)(A(m+3,3)) = 2m(m+1)`.
-/

set_option autoImplicit false

namespace Arrangement.ZeroSlack

open Arrangement Arrangement.ExtraConnectivity Arrangement.StarCut Arrangement.FullLine
  Arrangement.Cascade Arrangement.LinearSlack Finset
open scoped Classical

noncomputable section

/-! ## The slice profile -/

lemma profile_two_three {m : ℕ} (hm : 10 ≤ m) :
    3 * m - 1 ≤ boundary_profile 2 (m + 2) 2 := by
  have hs : sStar 2 = 3 := by
    refine le_antisymm (sStar_min (by norm_num)) ?_
    by_contra h
    have h1 := sStar_spec 2
    have h2 : sStar 2 ≤ 2 := by omega
    have := Nat.mul_le_mul h2 h2
    omega
  have hG : 2 ≤ G (m + 2) := by
    have : 12 * 12 ≤ (m + 2) * (m + 2) := Nat.mul_le_mul (by omega) (by omega)
    unfold G; omega
  have h := boundary_profile_two_small (n := m + 2) (R := 2) (by omega) hG
  rw [hs, show m + 2 - 1 = m + 1 by omega] at h
  have : G 3 = 2 := by decide
  omega

lemma profile_two_large_volume {m q : ℕ} (hm : 10 ≤ m) (h3 : 3 ≤ q)
    (hn : q ≤ (m + 2) * (m + 1)) (hQ : 2 * q + 1 ≤ (m + 3) * (m + 2) + 2 * m) :
    4 * m - 4 ≤ boundary_profile q (m + 2) 2 := by
  -- the concave comparison function
  have key : ∀ s r G' Φ : ℕ, 4 ≤ s → s ≤ 2 * m - 2 → 4 * G' ≤ s * s → r ≤ G' →
      Φ + r + G' = (m + 1) * s → 4 * m - 4 ≤ Φ := by
    intro s r G' Φ h4 h2 hG hr h
    have hs2 : s + 2 ≤ 2 * m := by omega
    zify [show 4 ≤ 4 * m by omega] at *
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ s - 4 by linarith)
      (show (0 : ℤ) ≤ 2 * m - 2 - s by linarith)]
  have hGs : ∀ s : ℕ, 4 * G s ≤ s * s := fun s => by unfold G; omega
  have hfour : ∀ v : ℕ, 3 ≤ v → 4 ≤ sStar v := by
    intro v hv
    by_contra h
    have h1 := sStar_spec v
    have h2 : sStar v ≤ 3 := by omega
    have := Nat.mul_le_mul h2 h2
    omega
  rcases le_or_gt q (G (m + 2)) with hsm | hlg
  · have h := boundary_profile_two_small (n := m + 2) (R := q) (by omega) hsm
    rw [show m + 2 - 1 = m + 1 by omega] at h
    have hsle : sStar q ≤ m + 2 := by
      apply sStar_min
      unfold G at hsm
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).1 hsm
      omega
    exact key (sStar q) q (G (sStar q)) _ (hfour q h3) (by omega) (hGs _)
      (R_le_G_sStar q) h
  · have h := boundary_profile_two_large (n := m + 2) (R := q) (by omega) hlg
      (by rwa [show m + 2 - 1 = m + 1 by omega])
    rw [show m + 2 - 1 = m + 1 by omega, show q + 1 - (m + 2) = q - (m + 1) by omega] at h
    set r := q - (m + 1) with hr
    have hGq : (m + 2) * (m + 2) < 4 * q + 4 := by unfold G at hlg; omega
    have hsq : 4 * m + 20 ≤ (m + 2) * (m + 2) := by nlinarith
    have hrq : r + (m + 1) = q := by omega
    have hsle : sStar r ≤ 2 * m - 2 := by
      apply sStar_min
      obtain ⟨d, rfl⟩ : ∃ d, m = d + 10 := ⟨m - 10, by omega⟩
      rw [show 2 * (d + 10) - 2 = 2 * d + 18 by omega]
      nlinarith
    have hsge : 4 ≤ sStar r := by
      apply hfour
      omega
    refine key (sStar r) r (G (sStar r)) _ hsge hsle (hGs _) (R_le_G_sStar r) ?_
    rw [Nat.mul_add, Nat.mul_one] at h
    omega

/-! ## Cliques of `A(n,2)` -/

lemma clique_coord {n : ℕ} (Q : Finset (ArrVertex n 2))
    (hQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → arr_adjacent u v) :
    ∃ i : Fin 2, ∀ u ∈ Q, ∀ v ∈ Q, u.1 i = v.1 i := by
  have adj : ∀ u ∈ Q, ∀ v ∈ Q, u.1 0 = v.1 0 ∨ u.1 1 = v.1 1 := by
    intro u hu v hv
    by_cases h : u = v
    · exact Or.inl (h ▸ rfl)
    by_contra hc
    rw [not_or] at hc
    have h1 := hQ u hu v hv h
    unfold arr_adjacent at h1
    have : univ.filter (fun p : Fin 2 => u.1 p ≠ v.1 p) = univ := by
      refine filter_true_of_mem fun p _ => ?_
      fin_cases p
      · exact hc.1
      · exact hc.2
    rw [this] at h1
    simp at h1
  have ext2 : ∀ u v : ArrVertex n 2, u.1 0 = v.1 0 → u.1 1 = v.1 1 → u = v := by
    intro u v h0 h1
    apply Subtype.ext
    funext p
    fin_cases p
    · exact h0
    · exact h1
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, hab⟩ := h 0
  obtain ⟨c, hc, d, hd, hcd⟩ := h 1
  have hab1 : a.1 1 = b.1 1 := (adj a ha b hb).resolve_left hab
  have hcd0 : c.1 0 = d.1 0 := (adj c hc d hd).resolve_right hcd
  -- a word off the common second letter of `a`, `b` cannot meet both
  have off : ∀ w ∈ Q, w.1 1 = a.1 1 := by
    intro w hw
    by_contra hw1
    have h1 := (adj w hw a ha).resolve_right hw1
    have h2 := (adj w hw b hb).resolve_right (hab1 ▸ hw1)
    exact hab (h1.symm.trans h2)
  exact hcd ((off c hc).trans (off d hd).symm)

lemma fin_two_other (i j x : Fin 2) (hij : i ≠ j) : x = i ∨ x = j := by
  have := Fin.val_ne_of_ne hij
  have := i.isLt
  have := j.isLt
  have := x.isLt
  simp only [Fin.ext_iff]
  omega

/-- A letter in one coordinate of `A(m+2,2)` is carried by `m+1` words. -/
lemma card_fix {m : ℕ} (p r : Fin 2) (hpr : p ≠ r) (s : Fin (m + 2)) :
    (univ.filter (fun w : ArrVertex (m + 2) 2 => w.1 p = s)).card = m + 1 := by
  have himg : (univ.filter (fun w : ArrVertex (m + 2) 2 => w.1 p = s)).image
      (fun w => w.1 r) = univ.erase s := by
    ext t
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro ⟨w, hw, rfl⟩ h
      exact hpr (w.2 (hw.trans h.symm))
    · intro hts
      have hinj : Function.Injective (fun x : Fin 2 => if x = p then s else t) := by
        intro x y h
        have hxy : ∀ z : Fin 2, z ≠ p → z = r :=
          fun z hz => (fin_two_other p r z hpr).resolve_left hz
        by_cases hx : x = p <;> by_cases hy : y = p
        · rw [hx, hy]
        · simp only [hx, hy, ite_true, ite_false] at h
          exact absurd h.symm hts
        · simp only [hx, hy, ite_true, ite_false] at h
          exact absurd h hts
        · rw [hxy x hx, hxy y hy]
      let w : ArrVertex (m + 2) 2 := ⟨fun x : Fin 2 => if x = p then s else t, hinj⟩
      have hwp : w.1 p = s := ite_eq_left rfl
      have hwr : w.1 r = t := ite_eq_right hpr.symm
      exact ⟨w, hwp, hwr⟩
  have hinj : Set.InjOn (fun w : ArrVertex (m + 2) 2 => w.1 r)
      (univ.filter (fun w : ArrVertex (m + 2) 2 => w.1 p = s)) := by
    intro u hu v hv h
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    apply Subtype.ext
    funext x
    rcases fin_two_other p r x hpr with rfl | rfl
    · exact hu'.trans hv'.symm
    · exact h
  rw [← card_image_of_injOn hinj, himg, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]
  omega

/-- A nonempty clique of `A(m+2,2)` has at least `q(m-1)+m+1` outside neighbors. -/
lemma clique_boundary {m : ℕ} (Q : Finset (ArrVertex (m + 2) 2)) (hne : Q.Nonempty)
    (i j : Fin 2) (hij : i ≠ j) (hi : ∀ u ∈ Q, ∀ v ∈ Q, u.1 i = v.1 i) :
    Q.card ≤ m + 1 ∧ Q.card * m + (m + 1) ≤ external_neighbors Q + Q.card := by
  obtain ⟨a, ha⟩ := hne
  have two : ∀ p : Fin 2, p = i ∨ p = j := fun p => fin_two_other i j p hij
  have ext2 : ∀ u v : ArrVertex (m + 2) 2, u.1 i = v.1 i → u.1 j = v.1 j → u = v := by
    intro u v h0 h1
    apply Subtype.ext
    funext p
    rcases two p with rfl | rfl
    · exact h0
    · exact h1
  have adj_of : ∀ u v : ArrVertex (m + 2) 2, ∀ p r : Fin 2, p ≠ r →
      u.1 p = v.1 p → u.1 r ≠ v.1 r → arr_adjacent u v := by
    intro u v p r hpr hp hr
    refine adjacent_of_agree_off r (fun h => hr (h ▸ rfl)) fun x hx => ?_
    have : x = p := (fin_two_other p r x hpr).resolve_right hx
    rw [this]; exact hp
  set L := univ.filter (fun w : ArrVertex (m + 2) 2 => w.1 i = a.1 i) with hL
  have hQL : Q ⊆ L := fun u hu => mem_filter.mpr ⟨mem_univ _, hi u hu a ha⟩
  have hLc : L.card = m + 1 := card_fix i j hij _
  set F : ArrVertex (m + 2) 2 → Finset (ArrVertex (m + 2) 2) := fun u =>
    (univ.filter (fun w : ArrVertex (m + 2) 2 => w.1 j = u.1 j)).erase u with hF
  have hFc : ∀ u, (F u).card = m := by
    intro u
    have := card_fix j i hij.symm (u.1 j)
    simp only [hF]
    rw [card_erase_of_mem (show u ∈ univ.filter (fun w : ArrVertex (m + 2) 2 => w.1 j = u.1 j)
      from mem_filter.mpr ⟨mem_univ _, rfl⟩), this]
    omega
  have hFmem : ∀ u ∈ Q, ∀ w ∈ F u, w.1 j = u.1 j ∧ w.1 i ≠ a.1 i := by
    intro u hu w hw
    obtain ⟨hwu, hw⟩ := mem_erase.mp hw
    have hwj := (mem_filter.mp hw).2
    exact ⟨hwj, fun h => hwu (ext2 w u (h.trans (hi a ha u hu)) hwj)⟩
  have hdisj : (Q : Set (ArrVertex (m + 2) 2)).PairwiseDisjoint F := by
    intro u hu v hv huv
    rw [Function.onFun, disjoint_left]
    intro w hwu hwv
    have h1 := (hFmem u hu w hwu).1
    have h2 := (hFmem v hv w hwv).1
    exact huv (ext2 u v (hi u hu v hv) (h1.symm.trans h2))
  have hsub : (L \ Q) ∪ Q.biUnion F ⊆ univ.filter (fun w => w ∉ Q ∧ ∃ u ∈ Q, arr_adjacent u w) := by
    intro w hw
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨hwL, hwQ⟩ := mem_sdiff.mp hw
      have hwi := (mem_filter.mp hwL).2
      refine ⟨hwQ, a, ha, adj_of a w i j hij hwi.symm fun h => ?_⟩
      exact hwQ (ext2 a w hwi.symm h ▸ ha)
    · obtain ⟨u, hu, hwu⟩ := mem_biUnion.mp hw
      obtain ⟨hwj, hwi⟩ := hFmem u hu w hwu
      have hui : u.1 i = a.1 i := hi u hu a ha
      exact ⟨fun h => hwi (hi w h a ha), u, hu,
        adj_of u w j i hij.symm hwj.symm fun h => hwi (h.symm.trans hui)⟩
  have hd2 : Disjoint (L \ Q) (Q.biUnion F) := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨u, hu, hwu⟩ := mem_biUnion.mp hw'
    exact (hFmem u hu w hwu).2 (mem_filter.mp (mem_sdiff.mp hw).1).2
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd2, card_biUnion hdisj, sum_congr rfl (fun u _ => hFc u),
    sum_const, smul_eq_mul, card_sdiff_of_subset hQL, hLc] at h
  have hq : Q.card ≤ m + 1 := hLc ▸ card_le_card hQL
  refine ⟨hq, ?_⟩
  unfold external_neighbors
  omega

/-- Two non-adjacent words of internal degree `d` force `2d` words. -/
lemma two_mul_le_of_nonadjacent {n d : ℕ} (Q : Finset (ArrVertex n 2))
    (x y : ArrVertex n 2) (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y) (hna : ¬ arr_adjacent x y)
    (hdx : d ≤ (Q.filter (arr_adjacent x)).card)
    (hdy : d ≤ (Q.filter (arr_adjacent y)).card) : 2 * d ≤ Q.card := by
  set X := Q.filter (arr_adjacent x) with hX
  set Y := Q.filter (arr_adjacent y) with hY
  have hself : ∀ z : ArrVertex n 2, ¬ arr_adjacent z z := by
    intro z h; unfold arr_adjacent at h; simp at h
  have hcom : (X ∩ Y).card ≤ 2 := by
    refine (card_le_card fun z hz => ?_).trans (card_common_nbrs_le x y hne hna)
    obtain ⟨h1, h2⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
  have hsym : ∀ u v : ArrVertex n 2, arr_adjacent u v → arr_adjacent v u := by
    intro u v h
    unfold arr_adjacent at h ⊢
    simpa only [ne_comm] using h
  have hxX : x ∉ X ∪ Y := by
    rw [mem_union, hX, hY, mem_filter, mem_filter]
    rintro (h | h)
    · exact hself x h.2
    · exact hna (hsym _ _ h.2)
  have hyX : y ∉ X ∪ Y := by
    rw [mem_union, hX, hY, mem_filter, mem_filter]
    rintro (h | h)
    · exact hna h.2
    · exact hself y h.2
  have hsub : insert x (insert y (X ∪ Y)) ⊆ Q := by
    refine insert_subset hx (insert_subset hy (union_subset ?_ ?_)) <;> exact filter_subset _ _
  have h := card_le_card hsub
  rw [card_insert_of_notMem, card_insert_of_notMem hyX] at h
  · have := card_union_add_card_inter X Y
    omega
  · rw [mem_insert, not_or]
    exact ⟨hne, hxX⟩

/-! ## The counting argument -/

/-- The arithmetic of the slice bound. `q s` is the size and `Φ s` the outside
boundary of the `s`-th slice, `T'` the set of nonempty slices. -/
lemma arith {ι : Type*} {m P R B : ℕ} (hm : 10 ≤ m) (T' : Finset ι) (q Φ : ι → ℕ)
    (hR : ∑ s ∈ T', q s = R) (hne : T'.Nonempty) (ht : T'.card ≤ m + 3)
    (hqP : ∀ s ∈ T', q s ≤ P)
    (hq : ∀ s ∈ T', m + 2 ≤ q s + min T'.card m)
    (hq2 : ∀ s ∈ T', 2 ≤ q s)
    (h2 : ∀ s ∈ T', q s = 2 → 3 * m - 1 ≤ Φ s)
    (h3 : ∀ s ∈ T', 3 ≤ q s → 2 * q s + 1 ≤ (m + 3) * (m + 2) + 2 * m → 4 * m - 4 ≤ Φ s)
    (hclass : ∀ s ∈ T', q s * m + (m + 1) ≤ Φ s + q s ∨
      2 * (m + 1) ≤ q s + 2 * min T'.card m)
    (hone : T'.card = 1 → 2 * (m + 1) ≤ R + 2)
    (hP : 2 * (m + 1) * P ≤ B + (m + 3) * (m + 2) * (m + 1))
    (hmain : (m + 1) * P + ∑ s ∈ T', (Φ s + q s - P) ≤ B + R) :
    2 * m * (m + 1) ≤ B := by
  by_contra hB
  push Not at hB
  have hPQ : 2 * P + 1 ≤ (m + 3) * (m + 2) + 2 * m := by
    have h : (m + 1) * (2 * P) < (m + 1) * ((m + 3) * (m + 2) + 2 * m) := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  have hΦlo : ∀ s ∈ T', 3 * m - 1 ≤ Φ s := by
    intro s hs
    rcases (hq2 s hs).eq_or_lt with h | h
    · exact h2 s hs h.symm
    · have := h3 s hs h (by have := hqP s hs; omega)
      omega
  have hΦhi : ∀ s ∈ T', 3 ≤ q s → 4 * m - 4 ≤ Φ s := fun s hs h =>
    h3 s hs h (by have := hqP s hs; omega)
  set t := T'.card with htdef
  have ht1 : 1 ≤ t := card_pos.mpr hne
  -- integer form of the two slicing inequalities
  have hZ : ((m : ℤ) + 1) * P - ∑ s ∈ T', min (q s : ℤ) (P - Φ s) ≤ B := by
    have h : ∀ s ∈ T', (q s : ℤ) - min (q s : ℤ) (P - Φ s) ≤ ((Φ s + q s - P : ℕ) : ℤ) := by
      intro s _; omega
    have h' := sum_le_sum h
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hR] at h'
    have hm' : (((m + 1) * P + ∑ s ∈ T', (Φ s + q s - P) : ℕ) : ℤ) ≤ ((B + R : ℕ) : ℤ) := by
      exact_mod_cast hmain
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hm' h'
    linarith
  have hsumform : ((m : ℤ) + 1 - t) * P + ∑ s ∈ T', (Φ s : ℤ) ≤ B := by
    have h : ∑ s ∈ T', min (q s : ℤ) (P - Φ s) ≤ ∑ s ∈ T', ((P : ℤ) - Φ s) :=
      sum_le_sum fun s _ => min_le_right _ _
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← htdef] at h
    linarith
  have hconst : ∀ c : ℕ, (∀ s ∈ T', c ≤ Φ s) → (t : ℤ) * c ≤ ∑ s ∈ T', (Φ s : ℤ) := by
    intro c hc
    have := sum_le_sum (s := T') (f := fun _ => (c : ℤ)) (g := fun s => (Φ s : ℤ))
      (fun s hs => by exact_mod_cast hc s hs)
    rwa [sum_const, nsmul_eq_mul, ← htdef] at this
  have hBZ : (B : ℤ) < 2 * m * (m + 1) := by exact_mod_cast hB
  have hmZ : (10 : ℤ) ≤ m := by exact_mod_cast hm
  rcases Nat.lt_or_ge t m with htm | htm
  · have hmin : min t m = t := by omega
    have hqt : ∀ s ∈ T', 3 ≤ q s := by
      intro s hs; have := hq s hs; omega
    have h4 := hconst (4 * m - 4) fun s hs => hΦhi s hs (hqt s hs)
    rw [Nat.cast_sub (show 4 ≤ 4 * m by omega)] at h4
    push_cast at h4
    have htZ : (t : ℤ) + 1 ≤ m := by exact_mod_cast htm
    have ht1Z : (1 : ℤ) ≤ t := by exact_mod_cast ht1
    rcases Nat.eq_or_lt_of_le ht1 with h1 | h1
    · obtain ⟨s, hs⟩ := card_eq_one.mp (show T'.card = 1 by omega)
      have hqR : q s = R := by rw [← hR, hs, sum_singleton]
      have h2m : 2 * m ≤ P := by
        have := hone h1.symm
        have := hqP s (hs ▸ mem_singleton_self s)
        omega
      have h2mZ : 2 * (m : ℤ) ≤ P := by exact_mod_cast h2m
      have : (t : ℤ) = 1 := by exact_mod_cast h1.symm
      rw [this] at hsumform h4
      nlinarith
    have ht2 : (2 : ℤ) ≤ t := by exact_mod_cast h1
    by_cases hcl : ∀ s ∈ T', q s * m + (m + 1) ≤ Φ s + q s
    · have hqlo : ∀ s ∈ T', m + 2 - t ≤ q s := by
        intro s hs; have := hq s hs; omega
      obtain ⟨s₀, hs₀⟩ := hne
      have hPlo : m + 2 - t ≤ P := (hqlo s₀ hs₀).trans (hqP s₀ hs₀)
      have hPloZ : (m : ℤ) + 2 - t ≤ P := by
        have : m + 2 ≤ P + t := by omega
        have : (m : ℤ) + 2 ≤ P + t := by exact_mod_cast this
        linarith
      have hsum : (t : ℤ) * ((m + 2 - t) * (m - 1) + m + 1) ≤ ∑ s ∈ T', (Φ s : ℤ) := by
        have h : ∀ s ∈ T', ((m : ℤ) + 2 - t) * (m - 1) + m + 1 ≤ Φ s := by
          intro s hs
          have h1 : (q s : ℤ) * m + (m + 1) ≤ Φ s + q s := by exact_mod_cast hcl s hs
          have h2 : (m : ℤ) + 2 - t ≤ q s := by
            have : m + 2 ≤ q s + t := by have := hq s hs; omega
            have : (m : ℤ) + 2 ≤ q s + t := by exact_mod_cast this
            linarith
          nlinarith [mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ m - 1 by linarith)]
        have := sum_le_sum h
        rwa [sum_const, nsmul_eq_mul, ← htdef] at this
      have h1 := mul_le_mul_of_nonneg_left hPloZ (show (0 : ℤ) ≤ m + 1 - t by linarith)
      have h2 : (0 : ℤ) ≤ (t - 2) * (m - 1 - t) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg h2 (show (0 : ℤ) ≤ m by linarith)]
    · push Not at hcl
      obtain ⟨s₀, hs₀, hs₀c⟩ := hcl
      have hbig := (hclass s₀ hs₀).resolve_left (by omega)
      have hPlo : 2 * (m + 1) ≤ P + 2 * t := by
        have := hqP s₀ hs₀; omega
      have hPloZ : 2 * ((m : ℤ) + 1) ≤ P + 2 * t := by exact_mod_cast hPlo
      have h1 := mul_le_mul_of_nonneg_left (show 2 * ((m : ℤ) + 1 - t) ≤ P by linarith)
        (show (0 : ℤ) ≤ m + 1 - t by linarith)
      nlinarith [sq_nonneg ((t : ℤ) - 2)]
  · have htZ : (m : ℤ) ≤ t := by exact_mod_cast htm
    have ht3 : (t : ℤ) ≤ m + 3 := by exact_mod_cast ht
    rcases le_or_gt P (3 * m - 1) with hPs | hPl
    · have h3m := hconst (3 * m - 1) hΦlo
      rw [Nat.cast_sub (show 1 ≤ 3 * m by omega)] at h3m
      push_cast at h3m
      have hPZ : (P : ℤ) + 1 ≤ 3 * m := by
        have : P + 1 ≤ 3 * m := by omega
        exact_mod_cast this
      have h1 := mul_le_mul_of_nonneg_right htZ (show (0 : ℤ) ≤ 3 * m - 1 - P by linarith)
      have hsq := mul_le_mul_of_nonneg_right hmZ (Int.natCast_nonneg m)
      have hP0 := Int.natCast_nonneg P
      linarith
    · have hPZ : 3 * (m : ℤ) ≤ P := by
        have : 3 * m ≤ P := by omega
        exact_mod_cast this
      obtain ⟨s₀, hs₀, hmax⟩ := exists_max_image T' (fun s => min (q s : ℤ) (P - Φ s)) hne
      set b := min (q s₀ : ℤ) (P - Φ s₀) with hb
      have hsum : ∑ s ∈ T', min (q s : ℤ) (P - Φ s) ≤ t * b := by
        have := sum_le_card_nsmul T' _ b hmax
        rwa [nsmul_eq_mul, ← htdef] at this
      rcases le_or_gt b 0 with hb0 | hb0
      · have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg t) hb0
        have h5 := mul_le_mul_of_nonneg_left hPZ (show (0 : ℤ) ≤ m + 1 by linarith)
        have hsq := mul_le_mul_of_nonneg_right hmZ (Int.natCast_nonneg m)
        linarith
      have h1 : (t : ℤ) * b ≤ (m + 3) * b := mul_le_mul_of_nonneg_right ht3 hb0.le
      have hbq : b ≤ q s₀ := min_le_left _ _
      have hbP : b ≤ P - Φ s₀ := min_le_right _ _
      have h2' : (Φ s₀ : ℤ) + b ≤ P := by linarith
      have h3' := mul_le_mul_of_nonneg_left h2' (show (0 : ℤ) ≤ m + 1 by linarith)
      have h4' : ((m : ℤ) + 1) * Φ s₀ - 2 * q s₀ ≤ B := by linarith
      rcases (hq2 s₀ hs₀).eq_or_lt with h | h
      · have hΦ : 3 * (m : ℤ) ≤ Φ s₀ + 1 := by
          have := h2 s₀ hs₀ h.symm
          have : 3 * m ≤ Φ s₀ + 1 := by omega
          exact_mod_cast this
        have : (q s₀ : ℤ) = 2 := by exact_mod_cast h.symm
        have h5 := mul_le_mul_of_nonneg_left hΦ (show (0 : ℤ) ≤ m + 1 by linarith)
        have hsq := mul_le_mul_of_nonneg_right hmZ (Int.natCast_nonneg m)
        linarith
      · have hΦ : 4 * (m : ℤ) ≤ Φ s₀ + 4 := by
          have := hΦhi s₀ hs₀ h
          have : 4 * m ≤ Φ s₀ + 4 := by omega
          exact_mod_cast this
        have hqQ : 2 * (q s₀ : ℤ) + 1 ≤ (m + 3) * (m + 2) + 2 * m := by
          have := hqP s₀ hs₀
          have : 2 * q s₀ + 1 ≤ (m + 3) * (m + 2) + 2 * m := by omega
          exact_mod_cast this
        have h5 := mul_le_mul_of_nonneg_left hΦ (show (0 : ℤ) ≤ m + 1 by linarith)
        have hsq := mul_le_mul_of_nonneg_right hmZ (Int.natCast_nonneg m)
        linarith

/-! ## Slicing -/

/-- The counts that every proof of the bound uses, for a set with no full line. -/
theorem slice_data {m : ℕ} (hm : 2 ≤ m) (S : Finset (ArrVertex (m + 3) 3))
    (hne : S.Nonempty)
    (hsmall : 2 * S.card + (boundary S).card ≤ Fintype.card (ArrVertex (m + 3) 3))
    (hdeg : ∀ x ∈ S, m ≤ (S.filter (arr_adjacent x)).card)
    (hfull : ¬ ∃ (p : Fin 3) (w : ArrVertex (m + 3) 3),
      ∀ v : ArrVertex (m + 3) 3, (∀ r, r ≠ p → v.1 r = w.1 r) → v ∈ S) :
    ∃ (T' : Finset (Fin (m + 3))) (q Φ : Fin (m + 3) → ℕ) (P : ℕ),
      ∑ s ∈ T', q s = S.card ∧ T'.Nonempty ∧ T'.card ≤ m + 3 ∧ (∀ s ∈ T', q s ≤ P) ∧
      (∀ s ∈ T', q s ≤ (m + 2) * (m + 1)) ∧
      (∀ s ∈ T', m + 2 ≤ q s + min T'.card m) ∧
      (∀ s ∈ T', boundary_profile (q s) (m + 2) 2 ≤ Φ s) ∧
      (∀ s ∈ T', q s * m + (m + 1) ≤ Φ s + q s ∨ 2 * (m + 1) ≤ q s + 2 * min T'.card m) ∧
      (T'.card = 1 → 2 * (m + 1) ≤ S.card + 2) ∧
      2 * (m + 1) * P ≤ (boundary S).card + (m + 3) * (m + 2) * (m + 1) ∧
      (m + 1) * P + ∑ s ∈ T', (Φ s + q s - P) ≤ (boundary S).card + S.card ∧
      ∃ l : ℕ → ℕ, (∀ r, l r ≤ P) ∧ Antitone l ∧ P + ∑ r ∈ Icc 2 m, l r = S.card ∧
        P + ∑ r ∈ Icc 2 m, boundary_profile (l r) (m + 3) 2 ≤ (boundary S).card := by
  have hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (m + 3) 3) := by omega
  have hn : m + 3 - 2 = m + 1 := by omega
  set q : Fin (m + 3) → ℕ := fun s => (pre (M := m + 2) (K := 2) s S).card with hq
  set Φ : Fin (m + 3) → ℕ := fun s => external_neighbors (pre (M := m + 2) (K := 2) s S) with hΦ
  set T' := univ.filter (fun s => 0 < q s) with hT
  set Pi := univ.filter (fun y : ArrVertex (m + 3) 2 => 0 < FullLine.mult S y) with hPi
  have hR : ∑ s ∈ T', q s = S.card := by
    rw [← sum_card_pre (M := m + 2) (K := 2) S, hT]
    exact sum_filter_of_ne fun s _ h => Nat.pos_of_ne_zero h
  have hT'ne : T'.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, sum_empty] at hR
    exact hne.card_pos.ne hR
  have hTcard : T'.card ≤ m + 3 := (card_le_univ _).trans (Fintype.card_fin _).le
  have hPimem : ∀ x ∈ S, projLast x ∈ Pi := fun x hx =>
    mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_line.mpr rfl, hx⟩⟩⟩
  -- the projection of a lifted slice word
  have haddinj : ∀ s : Fin (m + 3),
      Function.Injective (fun v : ArrVertex (m + 2) 2 => projLast (liftSlice s v)) := by
    intro s u v h
    refine liftSlice_injective s ?_
    rw [← appendLast_projLast (liftSlice s u), ← appendLast_projLast (liftSlice s v)]
    simp only [show projLast (liftSlice s u) = projLast (liftSlice s v) from h,
      liftSlice_lastSym]
  have himg : ∀ s, (pre s S).image (fun v => projLast (liftSlice s v)) ⊆ Pi := by
    intro s y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact hPimem _ (mem_pre.mp hv)
  have hqP : ∀ s, q s ≤ Pi.card := fun s =>
    (card_image_of_injective _ (haddinj s)).symm.le.trans (card_le_card (himg s))
  have hqn : ∀ s, q s ≤ (m + 2) * (m + 1) := by
    intro s
    refine (card_le_univ _).trans (le_of_eq ?_)
    rw [card_arrVertex_eq]
    simp [Nat.descFactorial_succ]
    ring
  -- no line is full
  have hmult : ∀ y, FullLine.mult S y ≤ m := by
    intro y
    by_contra h
    have hsub : line y ∩ S = line y :=
      eq_of_subset_of_card_le inter_subset_left (by
        rw [card_line, hn]; unfold FullLine.mult at h; omega)
    have hpos : 0 < (line y).card := by rw [card_line]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    refine hfull ⟨Fin.last 2, w, fun v hv => ?_⟩
    have hvy : v ∈ line y := by
      refine mem_line.mpr (Eq.trans ?_ (mem_line.mp hw))
      apply Subtype.ext
      funext i
      exact hv i.castSucc (Fin.castSucc_lt_last i).ne
    rw [← hsub] at hvy
    exact (mem_inter.mp hvy).2
  have hmultT : ∀ y, FullLine.mult S y ≤ T'.card := by
    intro y
    refine card_le_card_of_injOn lastSym (fun v hv => ?_) (fun u hu v hv h => ?_)
    · obtain ⟨-, hvS⟩ := mem_inter.mp hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      obtain ⟨u, hu⟩ := exists_liftSlice (M := m + 2) (K := 2) (lastSym v) v rfl
      exact card_pos.mpr ⟨u, mem_pre.mpr (by rwa [hu])⟩
    · have hp : projLast u = projLast v :=
        (mem_line.mp (mem_inter.mp hu).1).trans (mem_line.mp (mem_inter.mp hv).1).symm
      rw [← appendLast_projLast u, ← appendLast_projLast v]
      simp only [hp, h]
  -- minimum degree inside a slice
  have hself : ∀ z : ArrVertex (m + 2) 2, ¬ arr_adjacent z z := by
    intro z h; unfold arr_adjacent at h; simp at h
  have hint : ∀ s, ∀ v ∈ pre s S,
      m + 1 ≤ ((pre s S).filter (arr_adjacent v)).card + min T'.card m := by
    intro s v hv
    set x := liftSlice s v with hx
    have hxS : x ∈ S := mem_pre.mp hv
    set N := S.filter (arr_adjacent x) with hN
    have hsplit := card_filter_add_card_filter_not (s := N) (fun z => lastSym z = s)
    have hin : (N.filter (fun z => lastSym z = s)).card ≤
        ((pre s S).filter (arr_adjacent v)).card := by
      refine (card_le_card (fun z hz => ?_)).trans
        (card_image_le (f := liftSlice s) (s := (pre s S).filter (arr_adjacent v)))
      obtain ⟨hzN, hzs⟩ := mem_filter.mp hz
      obtain ⟨hzS, hadj⟩ := mem_filter.mp hzN
      obtain ⟨u, rfl⟩ := exists_liftSlice (M := m + 2) (K := 2) s z hzs
      exact mem_image.mpr ⟨u, mem_filter.mpr
        ⟨mem_pre.mpr hzS, (arr_adjacent_liftSlice_iff s v u).mp hadj⟩, rfl⟩
    have hout : (N.filter (fun z => ¬ lastSym z = s)).card + 1 ≤ FullLine.mult S (projLast x) := by
      have hsub : N.filter (fun z => ¬ lastSym z = s) ⊆ (line (projLast x) ∩ S).erase x := by
        intro z hz
        obtain ⟨hzN, hzs⟩ := mem_filter.mp hz
        obtain ⟨hzS, hadj⟩ := mem_filter.mp hzN
        have hlast : x.1 (Fin.last 2) ≠ z.1 (Fin.last 2) := fun h =>
          hzs (h.symm.trans (liftSlice_lastSym s v))
        refine mem_erase.mpr ⟨fun h => hlast (by rw [h]), mem_inter.mpr
          ⟨mem_line.mpr ?_, hzS⟩⟩
        apply Subtype.ext
        funext i
        by_contra hne'
        unfold arr_adjacent at hadj
        obtain ⟨p, hp⟩ := card_eq_one.mp hadj
        have h1 : i.castSucc ∈ ({p} : Finset (Fin 3)) :=
          hp ▸ mem_filter.mpr ⟨mem_univ _, fun h => hne' h.symm⟩
        have h2 : Fin.last 2 ∈ ({p} : Finset (Fin 3)) :=
          hp ▸ mem_filter.mpr ⟨mem_univ _, hlast⟩
        rw [mem_singleton] at h1 h2
        exact (Fin.castSucc_lt_last i).ne (h1.trans h2.symm)
      have hxm : x ∈ line (projLast x) ∩ S := mem_inter.mpr ⟨mem_line.mpr rfl, hxS⟩
      have := card_le_card hsub
      rw [card_erase_of_mem hxm] at this
      have hpos := card_pos.mpr ⟨x, hxm⟩
      unfold FullLine.mult
      omega
    have h1 := hdeg x hxS
    rw [← hN] at h1
    have h2 := hmult (projLast x)
    have h3 := hmultT (projLast x)
    omega
  have hqlo : ∀ s ∈ T', m + 2 ≤ q s + min T'.card m := by
    intro s hs
    obtain ⟨v, hv⟩ := card_pos.mp (mem_filter.mp hs).2
    have h := hint s v hv
    have : ((pre s S).filter (arr_adjacent v)).card < q s :=
      card_lt_card ⟨filter_subset _ _, fun h' => hself v (mem_filter.mp (h' hv)).2⟩
    omega
  -- cliques and non-cliques
  have hclass : ∀ s ∈ T', (∀ u ∈ pre s S, ∀ v ∈ pre s S, u ≠ v → arr_adjacent u v) ∨
      2 * (m + 1) ≤ q s + 2 * min T'.card m := by
    intro s _
    by_cases hc : ∀ u ∈ pre s S, ∀ v ∈ pre s S, u ≠ v → arr_adjacent u v
    · exact Or.inl hc
    right
    push Not at hc
    obtain ⟨u, hu, v, hv, huv, hna⟩ := hc
    have := two_mul_le_of_nonadjacent (d := m + 1 - min T'.card m) (pre s S) u v hu hv huv hna
      (by have := hint s u hu; omega) (by have := hint s v hv; omega)
    change 2 * (m + 1) ≤ (pre s S).card + 2 * min T'.card m
    omega
  have hcb : ∀ s ∈ T', (∀ u ∈ pre s S, ∀ v ∈ pre s S, u ≠ v → arr_adjacent u v) →
      q s ≤ m + 1 ∧ q s * m + (m + 1) ≤ Φ s + q s := by
    intro s hs hc
    obtain ⟨i, hi⟩ := clique_coord _ hc
    obtain ⟨j, hij⟩ := exists_ne i
    exact clique_boundary _ (card_pos.mp (mem_filter.mp hs).2) i j hij.symm hi
  have hone : T'.card = 1 → 2 * (m + 1) ≤ S.card + 2 := by
    intro h1
    obtain ⟨s, hs⟩ := card_eq_one.mp h1
    have hsT : s ∈ T' := hs ▸ mem_singleton_self s
    have hqR : q s = S.card := by rw [← hR, hs, sum_singleton]
    rcases hclass s hsT with hc | h
    swap
    · omega
    exfalso
    obtain ⟨i, hi⟩ := clique_coord _ hc
    obtain ⟨j, hij⟩ := exists_ne i
    obtain ⟨v, hv⟩ := card_pos.mp (mem_filter.mp hsT).2
    have hle := (hcb s hsT hc).1
    have hge : m + 1 ≤ q s := by
      have := hqlo s hsT
      omega
    have hfib : pre s S = univ.filter (fun w : ArrVertex (m + 2) 2 => w.1 i = v.1 i) :=
      eq_of_subset_of_card_le (fun u hu => mem_filter.mpr ⟨mem_univ _, hi u hu v hv⟩)
        (by rw [card_fix i j hij.symm]; exact hge)
    refine hfull ⟨j.castSucc, liftSlice s v, fun x hx => ?_⟩
    have hxs : lastSym x = s :=
      (hx (Fin.last 2) (Fin.castSucc_lt_last j).ne').trans (liftSlice_lastSym s v)
    obtain ⟨u, rfl⟩ := exists_liftSlice (M := m + 2) (K := 2) s x hxs
    refine mem_pre.mp (hfib ▸ mem_filter.mpr ⟨mem_univ _, ?_⟩)
    have h := hx i.castSucc (fun h => hij (Fin.castSucc_injective _ h).symm)
    have e : ∀ z : ArrVertex (m + 2) 2,
        (liftSlice s z).1 i.castSucc = (addWord s z).1 i := by
      intro z
      exact congrFun (congrArg Subtype.val (liftSlice_projLast s z)) i
    rw [e, e] at h
    exact addSym_injective s h
  -- the two counts
  have hvert : ∀ y ∈ Pi, m + 1 ≤ (line y ∩ boundary S).card + FullLine.mult S y := by
    intro y hy
    have := vertical_le S y (mem_filter.mp hy).2
    omega
  have hPiR : ∑ y ∈ Pi, FullLine.mult S y = S.card := by
    rw [← FullLine.sum_mult S, hPi]
    exact sum_filter_of_ne fun y _ h => Nat.pos_of_ne_zero h
  have hPisum : (m + 1) * Pi.card ≤ ∑ y ∈ Pi, (line y ∩ boundary S).card + S.card := by
    have h := sum_le_sum hvert
    rwa [sum_const, smul_eq_mul, sum_add_distrib, hPiR, mul_comm] at h
  set E := (boundary S).filter (fun z => projLast z ∉ Pi) with hE
  have hEsum : ∑ y ∈ Pi, (line y ∩ boundary S).card + E.card ≤ (boundary S).card := by
    have h1 : ∑ y ∈ Pi, (line y ∩ boundary S).card =
        ((boundary S).filter (fun z => projLast z ∈ Pi)).card := by
      rw [card_eq_sum_card_fiberwise (f := projLast) (t := Pi)
        (s := (boundary S).filter (fun z => projLast z ∈ Pi))
        (fun z hz => (mem_filter.mp hz).2)]
      refine sum_congr rfl fun y hy => congrArg card ?_
      ext z
      simp only [mem_inter, mem_line, mem_filter]
      constructor
      · rintro ⟨h, hz⟩
        exact ⟨⟨hz, h ▸ hy⟩, h⟩
      · rintro ⟨⟨hz, -⟩, h⟩
        exact ⟨h, hz⟩
    rw [h1, hE, card_filter_add_card_filter_not]
  have hslice : ∀ s, Φ s + q s - Pi.card ≤ (pre (M := m + 2) (K := 2) s E).card := by
    intro s
    set Q := pre (M := m + 2) (K := 2) s S with hQ
    set f := fun v : ArrVertex (m + 2) 2 => projLast (liftSlice s v) with hf
    have hsub : nbr Q ⊆ pre s E ∪ (nbr Q).filter (fun u => f u ∈ Pi) := by
      intro u hu
      by_cases h : f u ∈ Pi
      · exact mem_union_right _ (mem_filter.mpr ⟨hu, h⟩)
      refine mem_union_left _ (mem_pre.mpr (mem_filter.mpr ⟨?_, h⟩))
      exact mem_pre.mp (nbr_pre_subset s S hu)
    have hdisj : Disjoint (((nbr Q).filter (fun u => f u ∈ Pi)).image f) (Q.image f) := by
      rw [disjoint_left]
      intro y hy hy'
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
      obtain ⟨v, hv, h⟩ := mem_image.mp hy'
      have : v = u := haddinj s h
      exact (mem_filter.mp (mem_filter.mp hu).1).2.1 (this ▸ hv)
    have hle : ((nbr Q).filter (fun u => f u ∈ Pi)).card + Q.card ≤ Pi.card := by
      rw [← card_image_of_injective ((nbr Q).filter _) (haddinj s),
        ← card_image_of_injective Q (haddinj s), ← card_union_of_disjoint hdisj]
      refine card_le_card (union_subset (fun y hy => ?_) (himg s))
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hu).2
    have h := (card_le_card hsub).trans (card_union_le _ _)
    change external_neighbors Q + Q.card - Pi.card ≤ _
    rw [← card_nbr]
    omega
  have hmain : (m + 1) * Pi.card + ∑ s ∈ T', (Φ s + q s - Pi.card) ≤
      (boundary S).card + S.card := by
    have h1 : ∑ s ∈ T', (Φ s + q s - Pi.card) ≤ E.card := by
      rw [← sum_card_pre (M := m + 2) (K := 2) E]
      exact (sum_le_sum fun s _ => hslice s).trans
        (sum_le_sum_of_subset (subset_univ T'))
    omega
  have hP : 2 * (m + 1) * Pi.card ≤
      (boundary S).card + (m + 3) * (m + 2) * (m + 1) := by
    have hV : Fintype.card (ArrVertex (m + 3) 3) = (m + 3) * (m + 2) * (m + 1) := by
      rw [card_arrVertex_eq]
      simp [Nat.descFactorial_succ]
      ring
    have h0 : (m + 1) * Pi.card ≤ (boundary S).card + S.card := by omega
    rw [hV] at hsmall
    nlinarith
  refine ⟨T', q, Φ, Pi.card, hR, hT'ne, hTcard, fun s _ => hqP s, fun s _ => hqn s, hqlo,
    fun s _ => boundary_profile_le _ rfl,
    fun s hs => (hclass s hs).imp (fun hc => (hcb s hs hc).2) id, hone, hP, hmain, ?_⟩
  set L := fun r => FullLine.level S r with hL
  have hmem : ∀ r y, y ∈ L r ↔ r ≤ FullLine.mult S y := by
    intro r y; simp [hL, FullLine.level]
  have hL1 : L 1 = Pi := by
    ext y
    rw [hmem, hPi, mem_filter]
    simp only [mem_univ, true_and]
    omega
  have hsubPi : ∀ r, 1 ≤ r → L r ⊆ Pi := by
    intro r hr y hy
    rw [hmem] at hy
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  refine ⟨fun r => (L (max r 1)).card, fun r => card_le_card (hsubPi _ (le_max_right _ _)),
    fun a b hab => card_le_card fun y hy => ?_, ?_, ?_⟩
  · rw [hmem] at hy ⊢
    omega
  -- the level sets partition `S`
  · have hsum : ∑ r ∈ Icc 1 m, (L r).card = S.card := by
      have h1 : ∀ y, ((Icc 1 m).filter (fun r => y ∈ L r)).card = FullLine.mult S y := by
        intro y
        have h : (Icc 1 m).filter (fun r => y ∈ L r) = Icc 1 (FullLine.mult S y) := by
          ext r
          have := hmult y
          simp only [mem_filter, mem_Icc, hmem]
          omega
        rw [h, Nat.card_Icc]
        omega
      rw [← FullLine.sum_mult S]
      simp only [← h1, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← card_filter, filter_univ_mem]
    rcases Nat.lt_or_ge m 1 with h | h
    · omega
    rw [← insert_Icc_add_one_left_eq_Icc h, sum_insert (by simp), hL1] at hsum
    refine Eq.trans ?_ hsum
    congr 1
    refine sum_congr rfl fun r hr => ?_
    change (L (max r 1)).card = (L r).card
    rw [max_eq_left (by have := (mem_Icc.mp hr).1; omega)]
  -- each level set is charged to distinct boundary words
  · set c : ArrVertex (m + 3) 2 → ℕ := fun y =>
      ((Icc 2 (m + 1)).filter (fun r => y ∈ StarCut.boundary (L r))).card with hc
    have hchg : ∀ y, c y + (if y ∈ Pi then 1 else 0) ≤ (line y ∩ boundary S).card := by
      intro y
      have h0 := FullLine.levels_le_fiber S y
      rw [hn] at h0
      split
      swap
      · exact h0
      rename_i hy
      have hy' := (mem_filter.mp hy).2
      have h1 := vertical_le S y hy'
      have h2 : (Icc 2 (m + 1)).filter (fun r => y ∈ StarCut.boundary (L r)) ⊆
          Icc (FullLine.mult S y + 1) m := by
        intro r hr
        obtain ⟨-, hb⟩ := mem_filter.mp hr
        obtain ⟨-, hyL, x, hx, -⟩ := mem_filter.mp hb
        rw [hmem] at hyL hx
        have := hmult x
        rw [mem_Icc]; omega
      have h3 := card_le_card h2
      rw [Nat.card_Icc] at h3
      have := hmult y
      simp only [hc]
      omega
    have h1 := sum_le_sum (s := univ) fun y _ => hchg y
    rw [sum_add_distrib, sum_boole, filter_univ_mem, FullLine.sum_fiber_boundary] at h1
    have h2 : ∑ r ∈ Icc 2 (m + 1), (StarCut.boundary (L r)).card = ∑ y, c y := by
      simp only [hc, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← card_filter, filter_univ_mem]
    have h3 : ∑ r ∈ Icc 2 m, boundary_profile (L (max r 1)).card (m + 3) 2 ≤
        ∑ r ∈ Icc 2 (m + 1), (StarCut.boundary (L r)).card := by
      refine (sum_le_sum fun r hr => ?_).trans
        (sum_le_sum_of_subset (Icc_subset_Icc_right (by omega)))
      rw [max_eq_left (by have := (mem_Icc.mp hr).1; omega)]
      exact boundary_profile_le _ rfl
    simp only [Nat.cast_id] at h1
    change Pi.card + ∑ r ∈ Icc 2 m, boundary_profile (L (max r 1)).card (m + 3) 2 ≤
      (boundary S).card
    omega

/-- **Zero slack at `k = 3`, `h = m`** for `m ≥ 10`, as a set statement. -/
theorem zero_slack_boundary {m : ℕ} (hm : 10 ≤ m) (S : Finset (ArrVertex (m + 3) 3))
    (hne : S.Nonempty)
    (hsmall : 2 * S.card + (boundary S).card ≤ Fintype.card (ArrVertex (m + 3) 3))
    (hdeg : ∀ x ∈ S, m ≤ (S.filter (arr_adjacent x)).card) :
    2 * m * (m + 1) ≤ (boundary S).card := by
  have hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (m + 3) 3) := by omega
  by_cases hfull : ∃ (p : Fin 3) (w : ArrVertex (m + 3) 3),
      ∀ v : ArrVertex (m + 3) 3, (∀ r, r ≠ p → v.1 r = w.1 r) → v ∈ S
  · obtain ⟨p, w, hw⟩ := hfull
    exact full_line_boundary_coord S hhalf p w hw
  obtain ⟨T', q, Φ, P, hR, hT'ne, hTcard, hqP, hqn, hqlo, hprof, hclass, hone, hP, hmain, -⟩ :=
    slice_data (by omega) S hne hsmall hdeg hfull
  refine arith hm T' q Φ hR hT'ne hTcard hqP hqlo
    (fun s hs => by have := hqlo s hs; omega) (fun s hs h => ?_) (fun s hs h h' => ?_)
    hclass hone hP hmain
  · have hb := hprof s hs
    rw [h] at hb
    exact (profile_two_three hm).trans hb
  · exact (profile_two_large_volume hm h (hqn s hs) h').trans (hprof s hs)

/-! ## The exact value -/

/-- Two words differing in two coordinates are not adjacent. -/
lemma not_adj_of_two {n k : ℕ} (u v : ArrVertex n k) {r s : Fin k} (hrs : r ≠ s)
    (hr : u.1 r ≠ v.1 r) (hs : u.1 s ≠ v.1 s) : ¬ arr_adjacent u v := by
  intro h
  unfold arr_adjacent at h
  obtain ⟨p, hp⟩ := card_eq_one.mp h
  have h1 : r ∈ ({p} : Finset (Fin k)) := hp ▸ mem_filter.mpr ⟨mem_univ _, hr⟩
  have h2 : s ∈ ({p} : Finset (Fin k)) := hp ▸ mem_filter.mpr ⟨mem_univ _, hs⟩
  rw [mem_singleton] at h1 h2
  exact hrs (h1.trans h2.symm)

/-- Moving one coordinate to an unused letter. -/
lemma exists_move {n : ℕ} (v : ArrVertex n 3) (p : Fin 3) (Z : Finset (ArrVertex n 3))
    (hZ : ∀ z : ArrVertex n 3, (∀ r, r ≠ p → z.1 r = v.1 r) → Avoids (z.1 p) v →
      arr_adjacent v z → z ∈ Z) : n - 3 ≤ Z.card := by
  set T := univ.filter (fun t : Fin n => Avoids t v) with hT
  have hTc : T.card = n - 3 := by
    have h : T = univ \ univ.image v.1 := by
      ext t
      rw [mem_sdiff, hT, mem_filter]
      simp [Avoids]
    rw [h, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ v.2]
    simp
  have hinj : ∀ t ∈ T, Function.Injective (Function.update v.1 p t) := by
    intro t ht a b h
    have hav := (mem_filter.mp ht).2
    by_cases ha : a = p <;> by_cases hb : b = p
    · exact ha.trans hb.symm
    · rw [ha, Function.update_self, Function.update_of_ne hb] at h
      exact absurd h.symm (hav b)
    · rw [hb, Function.update_self, Function.update_of_ne ha] at h
      exact absurd h (hav a)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at h
      exact v.2 h
  set g : {t // t ∈ T} → ArrVertex n 3 := fun t => ⟨_, hinj t.1 t.2⟩ with hg
  have hgp : ∀ t, (g t).1 p = t.1 := fun t => Function.update_self ..
  have hsub : T.attach.image g ⊆ Z := by
    intro z hz
    obtain ⟨t, -, rfl⟩ := mem_image.mp hz
    have hav := (mem_filter.mp t.2).2
    have hoff : ∀ r, r ≠ p → (g t).1 r = v.1 r := fun r hr => Function.update_of_ne hr ..
    have hne : v ≠ g t := fun h => hav p (by rw [← hgp t, ← h])
    exact hZ (g t) hoff ((hgp t).symm ▸ hav)
      (adjacent_of_agree_off p hne fun r hr => (hoff r hr).symm)
  have hginj : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    rw [← hgp a, ← hgp b, h]
  rw [← hTc, ← card_attach, ← card_image_of_injective _ hginj]
  exact card_le_card hsub

/-- The neighbors of a full line form an `m`-restricted cut of size at most `2m(m+1)`. -/
lemma line_cut {m : ℕ} (hm : 2 ≤ m) (y : ArrVertex (m + 3) 2) :
    IsRestrictedVertexCut m (nbr (line y)) ∧ (nbr (line y)).card ≤ 2 * m * (m + 1) := by
  have hn : m + 3 - 2 = m + 1 := by omega
  have hAc : (line y).card = m + 1 := by rw [card_line, hn]
  have hyv : ∀ a ∈ line y, ∀ i : Fin 2, a.1 i.castSucc = y.1 i := fun a ha i =>
    congrFun (congrArg Subtype.val (mem_line.mp ha)) i
  -- size
  have hcard : (nbr (line y)).card ≤ 2 * m * (m + 1) := by
    set D : ArrVertex (m + 3) 3 → Fin 2 → Finset (ArrVertex (m + 3) 3) := fun a i =>
      (univ.filter (fun z : ArrVertex (m + 3) 3 =>
        ∀ r, r ≠ i.castSucc → z.1 r = a.1 r)).erase a with hD
    have hsub : nbr (line y) ⊆ (line y).biUnion (fun a => univ.biUnion (D a)) := by
      intro z hz
      obtain ⟨-, hzA, a, ha, hadj⟩ := mem_filter.mp hz
      obtain ⟨p, hp⟩ := card_eq_one.mp (show (univ.filter fun r => a.1 r ≠ z.1 r).card = 1
        from hadj)
      have hoff : ∀ r, r ≠ p → z.1 r = a.1 r := by
        intro r hr
        by_contra h
        have : r ∈ ({p} : Finset (Fin 3)) := hp ▸ mem_filter.mpr ⟨mem_univ _, Ne.symm h⟩
        exact hr (mem_singleton.mp this)
      have hpl : p ≠ Fin.last 2 := by
        intro h
        refine hzA (mem_line.mpr (Eq.trans ?_ (mem_line.mp ha)))
        apply Subtype.ext
        funext i
        exact hoff i.castSucc (h ▸ (Fin.castSucc_lt_last i).ne)
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hpl
      refine mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr ⟨i, mem_univ _, mem_erase.mpr
        ⟨fun h => hzA (h ▸ ha), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩⟩
      rwa [hi]
    have hDc : ∀ a i, (D a i).card ≤ m := by
      intro a i
      have hmem : a ∈ univ.filter (fun z : ArrVertex (m + 3) 3 =>
          ∀ r, r ≠ i.castSucc → z.1 r = a.1 r) := mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩
      have hle : (univ.filter (fun z : ArrVertex (m + 3) 3 =>
          ∀ r, r ≠ i.castSucc → z.1 r = a.1 r)).card ≤ m + 1 := by
        set O := (univ.erase i.castSucc : Finset (Fin 3)).image a.1 with hO
        have hOc : O.card = 2 := by
          rw [hO, card_image_of_injective _ a.2, card_erase_of_mem (mem_univ _)]
          rfl
        refine (card_le_card_of_injOn (fun z => z.1 i.castSucc) (t := univ \ O)
          (fun z hz => ?_) (fun u hu v hv h => ?_)).trans (by
          rw [card_sdiff_of_subset (subset_univ _), hOc, card_univ, Fintype.card_fin]; omega)
        · refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
          obtain ⟨r, hr, he⟩ := mem_image.mp h
          have hr' := (mem_erase.mp hr).1
          exact hr' (z.2 (((mem_filter.mp hz).2 r hr').trans he))
        · apply Subtype.ext
          funext r
          by_cases hr : r = i.castSucc
          · rw [hr]; exact h
          · exact ((mem_filter.mp hu).2 r hr).trans ((mem_filter.mp hv).2 r hr).symm
      simp only [hD]
      rw [card_erase_of_mem hmem]
      omega
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ (2 * m) fun a _ => ?_).trans (by
      rw [hAc, smul_eq_mul, Nat.mul_comm])
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ m fun i _ => hDc a i).trans (by simp)
  refine ⟨⟨⟨line y, card_pos.mp (by omega), ?_, subset_rfl, ?_⟩, fun v hv => ?_⟩, hcard⟩
  · rw [disjoint_left]
    exact fun a ha h => (mem_filter.mp h).2.1 ha
  · have hV : Fintype.card (ArrVertex (m + 3) 3) = (m + 3) * (m + 2) * (m + 1) := by
      rw [card_arrVertex_eq]
      simp [Nat.descFactorial_succ]
      ring
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, hV]
    have h1 := card_union_le (line y) (nbr (line y))
    have h2 : (2 * m + 1) * (m + 1) < (m + 3) * (m + 2) * (m + 1) :=
      Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega)
    have h3 : (2 * m + 1) * (m + 1) = m + 1 + 2 * m * (m + 1) := by ring
    omega
  -- degrees outside the cut
  by_cases hvA : v ∈ line y
  · have hsub : (line y).erase v ⊆ univ.filter (fun z => arr_adjacent v z ∧ z ∉ nbr (line y)) := by
      intro z hz
      obtain ⟨hzv, hzA⟩ := mem_erase.mp hz
      exact mem_filter.mpr ⟨mem_univ _, adjacent_of_mem_line hvA hzA hzv.symm,
        fun h => (mem_filter.mp h).2.1 hzA⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hvA, hAc] at this
    omega
  have hm3 : m + 3 - 3 = m := by omega
  -- it is enough to find a coordinate whose moves stay two coordinates from the line
  suffices h : ∃ p : Fin 3, ∀ z : ArrVertex (m + 3) 3, (∀ r, r ≠ p → z.1 r = v.1 r) →
      Avoids (z.1 p) v → ∀ a ∈ line y, ∃ r s : Fin 3, r ≠ s ∧ a.1 r ≠ z.1 r ∧ a.1 s ≠ z.1 s by
    obtain ⟨p, hp⟩ := h
    refine hm3.symm.le.trans (exists_move v p _ fun z hoff hav hadj => ?_)
    refine mem_filter.mpr ⟨mem_univ _, hadj, fun hz => ?_⟩
    obtain ⟨-, -, a, ha, haz⟩ := mem_filter.mp hz
    obtain ⟨r, s, hrs, hr, hs⟩ := hp z hoff hav a ha
    exact not_adj_of_two a z hrs hr hs haz
  by_cases hboth : ∀ i : Fin 2, v.1 i.castSucc ≠ y.1 i
  · refine ⟨Fin.last 2, fun z hoff _ a ha =>
      ⟨(0 : Fin 2).castSucc, (1 : Fin 2).castSucc, by decide, ?_, ?_⟩⟩
    · rw [hyv a ha, hoff _ (Fin.castSucc_lt_last _).ne]
      exact (hboth 0).symm
    · rw [hyv a ha, hoff _ (Fin.castSucc_lt_last _).ne]
      exact (hboth 1).symm
  push Not at hboth
  obtain ⟨i, hi⟩ := hboth
  obtain ⟨j, hji⟩ := exists_ne i
  have honly : ∀ x : Fin 2, x = i ∨ x = j := fun x => fin_two_other i j x hji.symm
  have hj : v.1 j.castSucc ≠ y.1 j := by
    intro h
    refine hvA (mem_line.mpr ?_)
    apply Subtype.ext
    funext x
    rcases honly x with rfl | rfl
    · exact hi
    · exact h
  have hij : i.castSucc ≠ j.castSucc := fun h => hji (Fin.castSucc_injective _ h).symm
  have hil : i.castSucc ≠ Fin.last 2 := (Fin.castSucc_lt_last i).ne
  have hjl : j.castSucc ≠ Fin.last 2 := (Fin.castSucc_lt_last j).ne
  have hlast : v.1 (Fin.last 2) = y.1 j := by
    by_contra h
    have hav : Avoids (lastSym v) y := by
      intro x hx
      rcases honly x with rfl | rfl
      · exact hil (v.2 (hi.trans hx))
      · exact h hx.symm
    set u := appendLast y (lastSym v) hav with hu
    have huA : u ∈ line y := mem_line.mpr (projLast_appendLast _ _ _)
    have hul : u.1 (Fin.last 2) = v.1 (Fin.last 2) := lastSym_appendLast _ _ _
    have huv : u ≠ v := fun h' => hvA (h' ▸ huA)
    have hadj : arr_adjacent u v := by
      refine adjacent_of_agree_off j.castSucc huv fun r hr => ?_
      induction r using Fin.lastCases with
      | last => exact hul
      | cast x =>
        rcases honly x with rfl | rfl
        · rw [hyv u huA, hi]
        · exact absurd rfl hr
    exact hv (mem_filter.mpr ⟨mem_univ _, hvA, u, huA, hadj⟩)
  refine ⟨j.castSucc, fun z hoff hav a ha => ⟨j.castSucc, Fin.last 2, hjl, ?_, ?_⟩⟩
  · rw [hyv a ha]
    exact fun h => hav (Fin.last 2) (hlast.trans h)
  · rw [hoff _ hjl.symm, hlast]
    intro h
    exact hjl (a.2 ((hyv a ha j).trans h.symm))

/-- The set bound gives the exact restricted connectivity. -/
theorem restricted_vertex_connectivity_of_bound {m : ℕ} (hm : 2 ≤ m)
    (bound : ∀ X : Finset (ArrVertex (m + 3) 3), X.Nonempty →
      2 * X.card + (boundary X).card ≤ Fintype.card (ArrVertex (m + 3) 3) →
      (∀ x ∈ X, m ≤ (X.filter (arr_adjacent x)).card) →
      2 * m * (m + 1) ≤ (boundary X).card) :
    IsLeast {c | ∃ F : Finset (ArrVertex (m + 3) 3), IsRestrictedVertexCut m F ∧ F.card = c}
      (2 * m * (m + 1)) := by
  have lower : ∀ F : Finset (ArrVertex (m + 3) 3), IsRestrictedVertexCut m F →
      2 * m * (m + 1) ≤ F.card := by
    rintro F ⟨⟨A, hne, hdisj, hnbr, hfar⟩, hdeg⟩
    set B := univ \ (A ∪ F) with hB
    have side : ∀ X : Finset (ArrVertex (m + 3) 3), X.Nonempty →
        2 * X.card + F.card ≤ Fintype.card (ArrVertex (m + 3) 3) → boundary X ⊆ F →
        (∀ x ∈ X, m ≤ (X.filter (arr_adjacent x)).card) → 2 * m * (m + 1) ≤ F.card :=
      fun X h1 h2 h3 h4 =>
        (bound X h1 (by have := card_le_card h3; omega) h4).trans
          (card_le_card h3)
    have hdegA : ∀ x ∈ A, m ≤ (A.filter (arr_adjacent x)).card := by
      intro x hx
      refine (hdeg x (disjoint_left.mp hdisj hx)).trans (card_le_card fun z hz => ?_)
      obtain ⟨hadj, hzF⟩ := (mem_filter.mp hz).2
      refine mem_filter.mpr ⟨?_, hadj⟩
      by_contra hzA
      exact hzF (hnbr (mem_filter.mpr ⟨mem_univ _, hzA, x, hx, hadj⟩))
    have hBbd : boundary B ⊆ F := by
      intro z hz
      obtain ⟨-, hzB, u, hu, hadj⟩ := mem_filter.mp hz
      have huAF := (mem_sdiff.mp hu).2
      rw [mem_union, not_or] at huAF
      by_contra hzF
      have hzA : z ∈ A := by
        by_contra h
        exact hzB (mem_sdiff.mpr ⟨mem_univ _, by rw [mem_union, not_or]; exact ⟨h, hzF⟩⟩)
      refine huAF.2 (hnbr (mem_filter.mpr ⟨mem_univ _, huAF.1, z, hzA, ?_⟩))
      unfold arr_adjacent at hadj ⊢
      simpa only [ne_comm] using hadj
    have hdegB : ∀ x ∈ B, m ≤ (B.filter (arr_adjacent x)).card := by
      intro x hx
      have hxAF := (mem_sdiff.mp hx).2
      rw [mem_union, not_or] at hxAF
      refine (hdeg x hxAF.2).trans (card_le_card fun z hz => ?_)
      obtain ⟨hadj, hzF⟩ := (mem_filter.mp hz).2
      refine mem_filter.mpr ⟨?_, hadj⟩
      by_contra hzB
      exact hzF (hBbd (mem_filter.mpr ⟨mem_univ _, hzB, x, hx, hadj⟩))
    have hsum : A.card + B.card + F.card ≤ Fintype.card (ArrVertex (m + 3) 3) := by
      have hAB : Disjoint A B := by
        rw [disjoint_left]
        intro a ha h
        exact (mem_sdiff.mp h).2 (mem_union_left _ ha)
      have hF : Disjoint (A ∪ B) F := by
        rw [disjoint_union_left]
        refine ⟨hdisj, disjoint_left.mpr fun b hb h => ?_⟩
        exact (mem_sdiff.mp hb).2 (mem_union_right _ h)
      rw [← card_union_of_disjoint hAB, ← card_union_of_disjoint hF]
      exact card_le_univ _
    rcases le_total A.card B.card with h | h
    · exact side A hne (by omega) hnbr hdegA
    · exact side B hfar (by omega) hBbd hdegB
  have hne : Nonempty (ArrVertex (m + 3) 2) :=
    ⟨⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩⟩
  obtain ⟨y⟩ := hne
  obtain ⟨hcut, hle⟩ := line_cut hm y
  exact ⟨⟨_, hcut, le_antisymm hle (lower _ hcut)⟩, fun c ⟨F, hF, hc⟩ => hc ▸ lower F hF⟩

/-- **`κ^(m)(A(m+3,3)) = 2m(m+1)` for `m ≥ 10`.** -/
theorem restricted_vertex_connectivity_three {m : ℕ} (hm : 10 ≤ m) :
    IsLeast {c | ∃ F : Finset (ArrVertex (m + 3) 3), IsRestrictedVertexCut m F ∧ F.card = c}
      (2 * m * (m + 1)) :=
  restricted_vertex_connectivity_of_bound (by omega) fun X h1 h2 h3 =>
    zero_slack_boundary hm X h1 h2 h3

end

end Arrangement.ZeroSlack

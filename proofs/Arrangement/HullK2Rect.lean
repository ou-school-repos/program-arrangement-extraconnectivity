import Arrangement.HullK2Kappa

/-!
# Rectangle cuts of `A(n,2)`

Adjacency in `A(n,2)` and connectivity of off-diagonal rectangles
`{(x,y) : x ∈ X, y ∈ Y, x ≠ y}`.
-/

namespace Arrangement.ExtraConnectivity

open Arrangement Arrangement.StarCut Finset

section adj

variable {n : ℕ}

/-- Vertex of `A(n,2)` with the given two coordinates. -/
def mkv (x y : Fin n) (hxy : x ≠ y) : ArrVertex n 2 :=
  ⟨fun r => if r.1 = 0 then x else y, by
    intro a b hab
    apply Fin.ext
    have ha : a.1 < 2 := a.2
    have hb : b.1 < 2 := b.2
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · omega
    · simp [ha0, hb0] at hab
      exact False.elim (hxy hab)
    · simp [ha0, hb0] at hab
      exact False.elim (hxy hab.symm)
    · omega⟩

lemma mkv_0 (x y : Fin n) (h : x ≠ y) : (mkv x y h).1 (0 : Fin 2) = x := by simp [mkv]
lemma mkv_1 (x y : Fin n) (h : x ≠ y) : (mkv x y h).1 (1 : Fin 2) = y := by simp [mkv]

lemma vertex_ext (u v : ArrVertex n 2) (h0 : u.1 (0 : Fin 2) = v.1 (0 : Fin 2))
    (h1 : u.1 (1 : Fin 2) = v.1 (1 : Fin 2)) : u = v := by
  apply Subtype.ext
  funext r
  fin_cases r
  · exact h0
  · exact h1

lemma adj_of_snd_ne (u v : ArrVertex n 2) (h0 : u.1 (0 : Fin 2) = v.1 (0 : Fin 2))
    (h1 : u.1 (1 : Fin 2) ≠ v.1 (1 : Fin 2)) : arr_adjacent u v := by
  unfold arr_adjacent
  have : (Finset.univ.filter (fun r : Fin 2 => u.val r ≠ v.val r)) = {1} := by
    ext r
    fin_cases r <;> simp [h0, h1]
  rw [this]; simp

lemma adj_of_fst_ne (u v : ArrVertex n 2) (h0 : u.1 (0 : Fin 2) ≠ v.1 (0 : Fin 2))
    (h1 : u.1 (1 : Fin 2) = v.1 (1 : Fin 2)) : arr_adjacent u v := by
  unfold arr_adjacent
  have : (Finset.univ.filter (fun r : Fin 2 => u.val r ≠ v.val r)) = {0} := by
    ext r
    fin_cases r <;> simp [h0, h1]
  rw [this]; simp

lemma not_adj_of_both_ne (u v : ArrVertex n 2) (h0 : u.1 (0 : Fin 2) ≠ v.1 (0 : Fin 2))
    (h1 : u.1 (1 : Fin 2) ≠ v.1 (1 : Fin 2)) : ¬ arr_adjacent u v := by
  unfold arr_adjacent
  have : (Finset.univ.filter (fun r : Fin 2 => u.val r ≠ v.val r)) = Finset.univ := by
    ext r
    fin_cases r <;> simp [h0, h1]
  rw [this]; simp

end adj

section reach

variable {n : ℕ}

/-- The off-diagonal rectangle `X × Y`. -/
def rectSet (X Y : Finset (Fin n)) : Finset (ArrVertex n 2) :=
  Finset.univ.filter (fun w => w.1 (0 : Fin 2) ∈ X ∧ w.1 (1 : Fin 2) ∈ Y)

lemma mem_rectSet {X Y : Finset (Fin n)} {w : ArrVertex n 2} :
    w ∈ rectSet X Y ↔ w.1 (0 : Fin 2) ∈ X ∧ w.1 (1 : Fin 2) ∈ Y := by
  simp [rectSet]

lemma fst_ne_snd (w : ArrVertex n 2) : w.1 (0 : Fin 2) ≠ w.1 (1 : Fin 2) := by
  intro h
  exact absurd (w.2 h) (by decide)

/-- Connectivity of an off-diagonal rectangle, provided any two distinct
symbols common to both sides have a third symbol available on one side. -/
theorem reach_rect (X Y : Finset (Fin n))
    (H : ∀ x ∈ X, x ∈ Y → ∀ y ∈ X, y ∈ Y → x ≠ y →
      (∃ z ∈ Y, z ≠ x ∧ z ≠ y) ∨ (∃ w ∈ X, w ≠ x ∧ w ≠ y))
    {u v : ArrVertex n 2} (hu : u ∈ rectSet X Y) (hv : v ∈ rectSet X Y) :
    ReachIn (rectSet X Y) u v := by
  rw [mem_rectSet] at hu hv
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hv0, hv1⟩ := hv
  have hmem : ∀ (x y : Fin n) (h : x ≠ y), x ∈ X → y ∈ Y → mkv x y h ∈ rectSet X Y := by
    intro x y h hx hy
    rw [mem_rectSet, mkv_0, mkv_1]; exact ⟨hx, hy⟩
  have hu' : u ∈ rectSet X Y := mem_rectSet.2 ⟨hu0, hu1⟩
  have hv' : v ∈ rectSet X Y := mem_rectSet.2 ⟨hv0, hv1⟩
  by_cases e0 : u.1 (0 : Fin 2) = v.1 (0 : Fin 2)
  · by_cases e1 : u.1 (1 : Fin 2) = v.1 (1 : Fin 2)
    · rw [vertex_ext u v e0 e1]; exact Relation.ReflTransGen.refl
    · exact ReachIn.single hu' hv' (adj_of_snd_ne u v e0 e1)
  · by_cases e1 : u.1 (1 : Fin 2) = v.1 (1 : Fin 2)
    · exact ReachIn.single hu' hv' (adj_of_fst_ne u v e0 e1)
    · -- both coordinates differ
      by_cases c1 : v.1 (0 : Fin 2) ≠ u.1 (1 : Fin 2)
      · have hm := hmem _ _ c1 hv0 hu1
        refine (ReachIn.single hu' hm ?_).trans (ReachIn.single hm hv' ?_)
        · apply adj_of_fst_ne <;> simp [mkv_0, mkv_1, e0, e1, Ne.symm e0]
        · apply adj_of_snd_ne
          · simp [mkv_0]
          · simp [mkv_1]; exact e1
      · by_cases c2 : u.1 (0 : Fin 2) ≠ v.1 (1 : Fin 2)
        · have hm := hmem _ _ c2 hu0 hv1
          refine (ReachIn.single hu' hm ?_).trans (ReachIn.single hm hv' ?_)
          · apply adj_of_snd_ne
            · simp [mkv_0]
            · simp [mkv_1]; exact e1
          · apply adj_of_fst_ne
            · simp [mkv_0]; exact e0
            · simp [mkv_1]
        · -- v0 = u1 and u0 = v1: swapped pair
          push Not at c1 c2
          have hxy : u.1 (0 : Fin 2) ≠ u.1 (1 : Fin 2) := fst_ne_snd u
          have hx1 : u.1 (0 : Fin 2) ∈ Y := by rw [c2]; exact hv1
          have hy0 : u.1 (1 : Fin 2) ∈ X := by rw [← c1]; exact hv0
          rcases H _ hu0 hx1 _ hy0 hu1 hxy with ⟨z, hzY, hzx, hzy⟩ | ⟨w, hwX, hwx, hwy⟩
          · have hm1 := hmem _ _ (Ne.symm hzx) hu0 hzY
            have hm2 := hmem _ _ (Ne.symm hzy) hy0 hzY
            refine (ReachIn.single hu' hm1 ?_).trans
              ((ReachIn.single hm1 hm2 ?_).trans (ReachIn.single hm2 hv' ?_))
            · apply adj_of_snd_ne
              · simp [mkv_0]
              · simp [mkv_1]; exact Ne.symm hzy
            · apply adj_of_fst_ne
              · simp [mkv_0]; exact hxy
              · simp [mkv_1]
            · apply adj_of_snd_ne
              · simp [mkv_0, c1]
              · simp [mkv_1, ← c2]; exact hzx
          · have hm1 := hmem _ _ hwy hwX hu1
            have hm2 := hmem _ _ hwx hwX hx1
            refine (ReachIn.single hu' hm1 ?_).trans
              ((ReachIn.single hm1 hm2 ?_).trans (ReachIn.single hm2 hv' ?_))
            · apply adj_of_fst_ne
              · simp [mkv_0]; exact Ne.symm hwx
              · simp [mkv_1]
            · apply adj_of_snd_ne
              · simp [mkv_0]
              · simp [mkv_1]; exact Ne.symm hxy
            · apply adj_of_fst_ne
              · simp only [mkv_0]; rw [c1]; exact hwy
              · simp [mkv_1, c2]

end reach


section cut

variable {n : ℕ}

lemma rectSet_card {n : ℕ} (X Y : Finset (Fin n)) :
    (rectSet X Y).card + (X ∩ Y).card = X.card * Y.card :=
  k2_grid_card X Y

/-- Everything outside the rectangle and its boundary is the complementary rectangle. -/
lemma rect_complement_eq {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    Finset.univ \ boundary (rectSet A B) = rectSet A B ∪ rectSet Aᶜ Bᶜ := by
  classical
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, boundary, Finset.mem_filter,
    not_and, not_exists, Finset.mem_union, mem_rectSet, Finset.mem_compl]
  constructor
  · intro hv
    by_cases hS : v.1 (0 : Fin 2) ∈ A ∧ v.1 (1 : Fin 2) ∈ B
    · exact Or.inl hS
    · right
      by_contra hF
      have hv' := hv (fun h0 h1 => hS ⟨h0, h1⟩)
      by_cases h0 : v.1 (0 : Fin 2) ∈ A
      · have h1 : v.1 (1 : Fin 2) ∉ B := fun h => hS ⟨h0, h⟩
        obtain ⟨y', hy'⟩ := hB
        have hne : v.1 (0 : Fin 2) ≠ y' := by
          intro h; rw [h] at h0; exact Finset.disjoint_left.mp hAB h0 hy'
        apply hv' (mkv _ y' hne)
        · rw [mkv_0, mkv_1]; exact ⟨h0, hy'⟩
        · apply adj_of_snd_ne
          · simp [mkv_0]
          · simp [mkv_1]; intro h; exact h1 (h ▸ hy')
      · have h1 : v.1 (1 : Fin 2) ∈ B := by
          by_contra h1; exact hF ⟨h0, h1⟩
        obtain ⟨x', hx'⟩ := hA
        have hne : x' ≠ v.1 (1 : Fin 2) := by
          intro h; rw [h] at hx'; exact Finset.disjoint_left.mp hAB hx' h1
        apply hv' (mkv x' _ hne)
        · rw [mkv_0, mkv_1]; exact ⟨hx', h1⟩
        · apply adj_of_fst_ne
          · simp [mkv_0]; intro h; exact h0 (h ▸ hx')
          · simp [mkv_1]
  · intro hv
    rcases hv with hS | hF
    · intro hn; exact absurd hS.2 (hn hS.1)
    · intro _ u hu
      exact not_adj_of_both_ne u v (fun h => hF.1 (h ▸ hu.1)) (fun h => hF.2 (h ▸ hu.2))

/-- **The boundary of a rectangle `A × B` (disjoint pools) is a `g`-extra cut** when
the rectangle and its complementary rectangle both have at least `g+1` vertices and
the complementary rectangle is connected. -/
theorem rect_isGExtraCut {g : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hS : g + 1 ≤ (rectSet A B).card) (hF : g + 1 ≤ (rectSet Aᶜ Bᶜ).card)
    (HF : ∀ x ∈ Aᶜ, x ∈ Bᶜ → ∀ y ∈ Aᶜ, y ∈ Bᶜ → x ≠ y →
      (∃ z ∈ Bᶜ, z ≠ x ∧ z ≠ y) ∨ (∃ w ∈ Aᶜ, w ≠ x ∧ w ≠ y)) :
    IsGExtraCut (boundary (rectSet A B)) g := by
  classical
  have hT := rect_complement_eq hAB hA hB
  have HS : ∀ x ∈ A, x ∈ B → ∀ y ∈ A, y ∈ B → x ≠ y →
      (∃ z ∈ B, z ≠ x ∧ z ≠ y) ∨ (∃ w ∈ A, w ≠ x ∧ w ≠ y) := by
    intro x hx hxB; exact absurd hxB (Finset.disjoint_left.mp hAB hx)
  have hno : ∀ x ∈ rectSet A B, ∀ y ∈ rectSet Aᶜ Bᶜ, ¬ arr_adjacent x y := by
    intro x hx y hy
    rw [mem_rectSet] at hx hy
    exact not_adj_of_both_ne x y (fun h => (Finset.mem_compl.1 hy.1) (h ▸ hx.1))
      (fun h => (Finset.mem_compl.1 hy.2) (h ▸ hx.2))
  have hSne : (rectSet A B).Nonempty := Finset.card_pos.1 (by omega)
  have hFne : (rectSet Aᶜ Bᶜ).Nonempty := Finset.card_pos.1 (by omega)
  constructor
  · obtain ⟨x, hx⟩ := hSne
    obtain ⟨y, hy⟩ := hFne
    refine ⟨x, ?_, y, ?_, ?_⟩
    · rw [hT]; exact Finset.mem_union_left _ hx
    · rw [hT]; exact Finset.mem_union_right _ hy
    · intro hreach
      have := ReachIn.stays_left hT hno hx hreach
      rw [mem_rectSet] at this hy
      exact (Finset.mem_compl.1 hy.1) this.1
  · intro x hx
    rw [hT] at hx
    change g + 1 ≤ (componentIn (Finset.univ \ boundary (rectSet A B)) x).card
    rw [hT]
    rcases Finset.mem_union.1 hx with hxS | hxF
    · refine le_trans hS (Finset.card_le_card ?_)
      intro y hy
      refine Finset.mem_filter.2 ⟨Finset.mem_union_left _ hy, ?_⟩
      exact ReachIn.mono Finset.subset_union_left (reach_rect A B HS hxS hy)
    · refine le_trans hF (Finset.card_le_card ?_)
      intro y hy
      refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ hy, ?_⟩
      exact ReachIn.mono Finset.subset_union_right (reach_rect Aᶜ Bᶜ HF hxF hy)

end cut


section pools

variable {n : ℕ}

lemma pool_disjoint {n a b : ℕ} (h : a + b ≤ n) : Disjoint (poolLo n a) (poolHi n b) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [poolLo, poolHi, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
  omega

/-- The projection of the pool rectangle on coordinate 0 is the first pool. -/
lemma rect_proj0 {A B : Finset (Fin n)} (hAB : Disjoint A B) (hB : B.Nonempty) :
    (rectSet A B).image (fun v => v.1 (0 : Fin 2)) = A := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (mem_rectSet.1 hv).1
  · intro hx
    obtain ⟨y, hy⟩ := hB
    have hne : x ≠ y := by
      intro h; rw [h] at hx; exact Finset.disjoint_left.mp hAB hx hy
    exact ⟨mkv x y hne, by rw [mem_rectSet, mkv_0, mkv_1]; exact ⟨hx, hy⟩, mkv_0 _ _ _⟩

lemma rect_proj1 {A B : Finset (Fin n)} (hAB : Disjoint A B) (hA : A.Nonempty) :
    (rectSet A B).image (fun v => v.1 (1 : Fin 2)) = B := by
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (mem_rectSet.1 hv).2
  · intro hy
    obtain ⟨x, hx⟩ := hA
    have hne : x ≠ y := by
      intro h; rw [h] at hx; exact Finset.disjoint_left.mp hAB hx hy
    exact ⟨mkv x y hne, by rw [mem_rectSet, mkv_0, mkv_1]; exact ⟨hx, hy⟩, mkv_1 _ _ _⟩

/-- `|∂(A×B)| + 2|A||B| = (n−1)(|A|+|B|)`. -/
lemma rect_boundary_card {A B : Finset (Fin n)} (hn : 2 ≤ n) (hAB : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (boundary (rectSet A B)).card + 2 * (A.card * B.card) = (n - 1) * (A.card + B.card) := by
  have hc := rectSet_card A B
  have hI : A ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.1 hAB
  rw [hI, Finset.card_empty] at hc
  have hid := k2_boundary_identity hn (rectSet A B) rfl
  rw [rect_proj0 hAB hB, rect_proj1 hAB hA] at hid
  have hg : (Finset.univ.filter (fun w : ArrVertex n 2 =>
      w.1 (0 : Fin 2) ∈ A ∧ w.1 (1 : Fin 2) ∈ B)) = rectSet A B := rfl
  rw [hg] at hid
  rw [card_boundary]
  omega

/-- The upper bound: the balanced `s`-pool rectangle gives a valid cut. -/
theorem kappa_two_le_rect {n g s : ℕ} (hn : 2 ≤ n) (hsn : s ≤ n) (hg : g + 1 ≤ G s) :
    kappa g n 2 ≤ ((rectBoundary n s : ℕ) : ℕ∞) := by
  classical
  have hs2 : 2 ≤ s := by
    by_contra h
    have : G s = 0 := by interval_cases s <;> simp [G]
    omega
  set a := s / 2 with ha
  set b := s - a with hb
  have hab : a + b = s := by omega
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have han : a ≤ n := by omega
  have hbn : b ≤ n := by omega
  have hAB := pool_disjoint (n := n) (a := a) (b := b) (by omega)
  have hcA := poolLo_card han
  have hcB := poolHi_card hbn
  have hA : (poolLo n a).Nonempty := Finset.card_pos.1 (by omega)
  have hB : (poolHi n b).Nonempty := Finset.card_pos.1 (by omega)
  set A := poolLo n a
  set B := poolHi n b
  have hGs : G s = a * b := G_eq_half_mul s
  have hcS : (rectSet A B).card = a * b := by
    have := rectSet_card A B
    rw [Finset.disjoint_iff_inter_eq_empty.1 hAB, Finset.card_empty, hcA, hcB] at this
    omega
  -- complementary rectangle
  have hcAc : Aᶜ.card = n - a := by rw [Finset.card_compl, Fintype.card_fin, hcA]
  have hcBc : Bᶜ.card = n - b := by rw [Finset.card_compl, Fintype.card_fin, hcB]
  have hinter : (Aᶜ ∩ Bᶜ).card = n - s := by
    have : Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ := by ext; simp
    rw [this, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hAB, hcA, hcB]
    omega
  have hcF : (rectSet Aᶜ Bᶜ).card + (n - s) = (n - a) * (n - b) := by
    have := rectSet_card Aᶜ Bᶜ
    rw [hinter, hcAc, hcBc] at this
    exact this
  have hFge : a * b ≤ (rectSet Aᶜ Bᶜ).card := by
    obtain ⟨e, he⟩ : ∃ e, n = s + e := ⟨n - s, by omega⟩
    have h1 : n - a = b + e := by omega
    have h2 : n - b = a + e := by omega
    have h3 : n - s = e := by omega
    rw [h1, h2, h3] at hcF
    nlinarith
  have HF : ∀ x ∈ Aᶜ, x ∈ Bᶜ → ∀ y ∈ Aᶜ, y ∈ Bᶜ → x ≠ y →
      (∃ z ∈ Bᶜ, z ≠ x ∧ z ≠ y) ∨ (∃ w ∈ Aᶜ, w ≠ x ∧ w ≠ y) := by
    intro x hxA hxB y hyA hyB hxy
    right
    have hsub : A ∪ B ⊆ ((Finset.univ : Finset (Fin n)).erase x).erase y := by
      intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨?_, ?_⟩
      · rintro rfl
        rcases Finset.mem_union.1 hv with h | h
        · exact (Finset.mem_compl.1 hyA) h
        · exact (Finset.mem_compl.1 hyB) h
      · rintro rfl
        rcases Finset.mem_union.1 hv with h | h
        · exact (Finset.mem_compl.1 hxA) h
        · exact (Finset.mem_compl.1 hxB) h
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hAB, hcA, hcB,
      Finset.card_erase_of_mem (by simp [Ne.symm hxy]), Finset.card_erase_of_mem (by simp),
      Finset.card_univ, Fintype.card_fin] at hc
    have hlt : ({x, y} : Finset (Fin n)).card < Aᶜ.card := by
      have h2 : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨w, hw, hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
    exact ⟨w, hw, hwn.1, hwn.2⟩
  have hcut := rect_isGExtraCut (g := g) hAB hA hB (by omega) (by omega) HF
  have hbd := rect_boundary_card hn hAB hA hB
  rw [hcA, hcB, hab] at hbd
  have : (boundary (rectSet A B)).card = rectBoundary n s := by
    unfold rectBoundary
    rw [← hGs] at hbd
    omega
  rw [← this]
  exact kappa_le_of_isGExtraCut hcut

/-- **Exact `g`-extra connectivity of `A(n,2)`.** For `g+1 ≤ ⌊n²/4⌋`, `κ_g(A(n,2))` is the
minimum of `h_n(s) = (n−1)s − 2⌊s²/4⌋` over `s*(g+1) ≤ s ≤ n`. -/
theorem kappa_two_exact {n g : ℕ} (hn : 2 ≤ n) (hgn : g + 1 ≤ G n) :
    ∃ s0 ∈ Finset.Icc (sStar (g + 1)) n,
      (∀ s ∈ Finset.Icc (sStar (g + 1)) n, rectBoundary n s0 ≤ rectBoundary n s) ∧
      kappa g n 2 = ((rectBoundary n s0 : ℕ) : ℕ∞) := by
  obtain ⟨s0, hs0, hmin, hge⟩ := kappa_two_ge_rect hn hgn
  refine ⟨s0, hs0, hmin, le_antisymm ?_ hge⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hs0
  have := R_le_G_sStar (g + 1)
  have := G_mono _ _ h1
  exact kappa_two_le_rect hn h2 (by omega)

end pools


section formula

lemma two_G_le {n s : ℕ} (hn : 2 ≤ n) (hs : s ≤ n) : 2 * G s ≤ (n - 1) * s := by
  have h4 : 4 * G s ≤ s * s := by
    unfold G
    exact Nat.mul_div_le (s * s) 4
  have e : (n - 1) * s * 2 = (2 * n - 2) * s := by
    have : 2 * n - 2 = (n - 1) * 2 := by omega
    rw [this]; ring
  have h5 : s * s ≤ s * n := Nat.mul_le_mul_left s hs
  have h6 : s * n ≤ (2 * n - 2) * s := by
    rw [mul_comm s n]
    exact Nat.mul_le_mul_right s (by omega)
  omega

/-- `h_n` is nondecreasing on `[0, n−1]`. -/
lemma rectBoundary_mono {n : ℕ} (hn : 2 ≤ n) {s s' : ℕ} (h : s ≤ s') (h2 : s' ≤ n - 1) :
    rectBoundary n s ≤ rectBoundary n s' := by
  induction s', h using Nat.le_induction with
  | base => exact le_refl _
  | succ s' hle ih =>
    have ih' := ih (by omega)
    have hA := two_G_le hn (show s' ≤ n by omega)
    have hB := two_G_le hn (show s' + 1 ≤ n by omega)
    have e : (n - 1) * (s' + 1) = (n - 1) * s' + (n - 1) := by ring
    have hG := G_succ s'
    unfold rectBoundary at ih' ⊢
    omega

/-- **No extra cut for large `g`.** -/
theorem kappa_two_top {n g : ℕ} (hg : G n ≤ g) : kappa g n 2 = ⊤ := by
  unfold kappa
  rw [iInf_eq_top]
  intro F
  rw [iInf_eq_top]
  intro hcut
  obtain ⟨C, h1, h2, _⟩ := gExtraCut_k2_small_component hcut
  omega

/-- **Closed form of `κ_g(A(n,2))`** for `g+1 ≤ ⌊n²/4⌋`: the better of the smallest
admissible rectangle and the full-alphabet rectangle. -/
theorem kappa_two_formula {n g : ℕ} (hn : 2 ≤ n) (hgn : g + 1 ≤ G n) :
    kappa g n 2 =
      ((min (rectBoundary n (sStar (g + 1))) (rectBoundary n n) : ℕ) : ℕ∞) := by
  obtain ⟨s0, hs0, hmin, hk⟩ := kappa_two_exact hn hgn
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hs0
  have hGs := R_le_G_sStar (g + 1)
  have hsn : sStar (g + 1) ≤ n := by
    apply sStar_min
    unfold G at hgn
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).1 hgn
    omega
  have hA : kappa g n 2 ≤ ((rectBoundary n (sStar (g + 1)) : ℕ) : ℕ∞) :=
    kappa_two_le_rect hn hsn (by omega)
  have hB : kappa g n 2 ≤ ((rectBoundary n n : ℕ) : ℕ∞) :=
    kappa_two_le_rect hn le_rfl hgn
  apply le_antisymm
  · rcases min_choice (rectBoundary n (sStar (g + 1))) (rectBoundary n n) with h | h
    · rw [h]; exact hA
    · rw [h]; exact hB
  · rw [hk]
    exact_mod_cast (by
      by_cases hsn0 : s0 = n
      · subst hsn0; exact min_le_right _ _
      · exact (min_le_left _ _).trans (rectBoundary_mono hn h1 (by omega)))

end formula

end Arrangement.ExtraConnectivity

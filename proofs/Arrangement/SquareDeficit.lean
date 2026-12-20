import Arrangement.SquareCollisions
import Arrangement.LevRudnevSlopeLinear
import Arrangement.KappaAllG

/-!
# Minimum root excess forces every square to be bridged

If `U(S) = σ_k(|S|)` then, at every exterior word, any two active directions
are joined by a filled square. Hence there are no open-square collisions.
-/

set_option autoImplicit false

namespace Arrangement

open Finset Classical

variable {n : ℕ}

/-- Arithmetic core of the two-dimensional open-square estimate.  If the
projection sizes sum to `sigma₂(r) + δ`, the missing cells in their rectangle
are controlled by the root excess `δ`. -/
private lemma missing_cells_of_root_excess (a b r s δ : ℕ)
    (hs : a + b = s + δ) (hδ : 1 ≤ δ)
    (hr : (s - 1) ^ 2 + 1 ≤ 4 * r) (hrab : r ≤ a * b) :
    4 * (a * b - r) ≤ 4 * (s - 1) * δ + δ ^ 2 + 2 * δ := by
  have hab : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b : ℤ)]
  have hsub : (a * b - r) + r = a * b := Nat.sub_add_cancel hrab
  rw [hs] at hab
  have hmain : (s + δ) ^ 2 ≤ (s - 1) ^ 2 + 1 +
      (4 * (s - 1) * δ + δ ^ 2 + 2 * δ) := by
    by_cases hs0 : s = 0
    · simp [hs0]
      nlinarith
    · have hs1 : 1 ≤ s := by omega
      set t := s - 1 with ht
      have hst : s = t + 1 := by omega
      have htδ : t ≤ t * δ := by nlinarith
      have hsq : t ^ 2 + 3 ≤ (t + 1 + δ) ^ 2 := by nlinarith
      rw [hst]
      nlinarith
  nlinarith [hsub, hab, hr, hmain]

/-- The two-dimensional cube-order square bound is strict by at least three
above the previous level. -/
private lemma sigma2_prev_square_lt (r : ℕ) (hr : 0 < r) :
    (sigma 2 r - 1) ^ 2 < 4 * r := by
  by_contra h
  have hs : 4 * r ≤ (sigma 2 r - 1) ^ 2 := by omega
  have hsig := sigma2_le r (sigma 2 r - 1) (by nlinarith [hs])
  have hpos : 1 ≤ sigma 2 r := Nat.one_le_iff_ne_zero.mpr (by
    intro hzero
    simp [hzero] at hs
    omega)
  omega

/-- Exterior words in the first two coordinate boundaries whose opposite
corner is not filled. -/
private noncomputable def openFirstTwo {d : ℕ}
    (W : Finset (ArrVertex n (d + 2))) : Finset (ArrVertex n (d + 2)) :=
  (coord_boundary W 0 ∩ coord_boundary W 1).filter
    (fun w => ¬ IsSquarePair W (w, (0 : Fin (d + 2)), 1))

/-- Open squares in a specified ordered pair of coordinates. -/
private noncomputable def openPairAt {k : ℕ} (W : Finset (ArrVertex n k))
    (p q : Fin k) : Finset (ArrVertex n k) :=
  (coord_boundary W p ∩ coord_boundary W q).filter
    (fun w => ¬ IsSquarePair W (w, (p, q)))

/-- Missing cells in a two-dimensional projection rectangle that are not
closed by a fourth corner. -/
private noncomputable def openTwoSquares (W : Finset (ArrVertex n 2)) :
    Finset (ArrVertex n 2) := openFirstTwo W

/-- The 2D fiber estimate behind the deficit-sensitive open-square theorem. -/
private lemma openTwoSquares_bound (W : Finset (ArrVertex n 2))
    (hdelta : 1 ≤ sum_unique_roots W - sigma 2 W.card) :
    4 * (openTwoSquares W).card ≤
      4 * (sigma 2 W.card - 1) * (sum_unique_roots W - sigma 2 W.card) +
        (sum_unique_roots W - sigma 2 W.card) ^ 2 +
          2 * (sum_unique_roots W - sigma 2 W.card) := by
  set a := unique_roots 0 W
  set b := unique_roots 1 W
  set s := sigma 2 W.card
  set δ := sum_unique_roots W - sigma 2 W.card
  have hroots : sum_unique_roots W = a + b := by
    simp [a, b, sum_unique_roots]
  have hsum : a + b = s + δ := by
    have hle := sigma_le_sum_unique_roots W
    simp [s, δ] at hle ⊢
    omega
  have hsub := overlap_add_card_le W (p := (0 : Fin 2)) (q := 1) (by decide)
  have hopen : (openTwoSquares W).card ≤ (coord_boundary W 0 ∩ coord_boundary W 1).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hrab : W.card ≤ a * b := by
    have : (coord_boundary W 0 ∩ coord_boundary W 1).card + W.card ≤ a * b := by
      simpa [a, b] using hsub
    omega
  by_cases hR : W.card = 0
  · have hW : W = ∅ := Finset.card_eq_zero.mp hR
    have hδzero : δ = 0 := by simp [δ, hW, sum_unique_roots, unique_roots, sigma]
    omega
  · have hr' : (s - 1) ^ 2 < 4 * W.card := by
      exact sigma2_prev_square_lt W.card (Nat.pos_of_ne_zero hR)
    have hr : (s - 1) ^ 2 + 1 ≤ 4 * W.card := by omega
    have hmiss := missing_cells_of_root_excess a b W.card s δ hsum hdelta hr hrab
    have hbound : 4 * (openTwoSquares W).card ≤ 4 * (a * b - W.card) := by
      have h1 : (openTwoSquares W).card + W.card ≤ a * b := le_trans
        (Nat.add_le_add_right hopen _) hsub
      omega
    simpa [s, δ] using le_trans hbound hmiss

/-- Summing the two-dimensional estimate over fibers costs only the total
volume and total root excess. -/
private lemma sum_twoD_fiber_bounds {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (R D : ℕ) (r d y : ι → ℕ)
    (hr : ∑ i ∈ F, r i ≤ R) (hd : ∑ i ∈ F, d i ≤ D)
    (hbound : ∀ i ∈ F,
      4 * y i ≤ 4 * (sigma 2 (r i) - 1) * d i + d i ^ 2 + 2 * d i) :
    4 * (∑ i ∈ F, y i) ≤
      4 * (sigma 2 R - 1) * D + D ^ 2 + 2 * D := by
  have hcoef : ∀ i ∈ F, sigma 2 (r i) - 1 ≤ sigma 2 R - 1 := by
    intro i hi
    have hriSum : r i ≤ ∑ j ∈ F, r j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (r j)) hi
    have hriR : r i ≤ R := hriSum.trans hr
    have hm := Arrangement.sigma_mono 2 hriR
    by_cases hz : sigma 2 (r i) = 0
    · simp [hz]
    · omega
  have hlinear :
      (∑ i ∈ F, 4 * (sigma 2 (r i) - 1) * d i) ≤
        4 * (sigma 2 R - 1) * (∑ i ∈ F, d i) := by
    calc
      (∑ i ∈ F, 4 * (sigma 2 (r i) - 1) * d i) ≤
          ∑ i ∈ F, 4 * (sigma 2 R - 1) * d i := by
            apply Finset.sum_le_sum
            intro i hi
            calc
              4 * (sigma 2 (r i) - 1) * d i =
                  4 * ((sigma 2 (r i) - 1) * d i) := by ring
              _ ≤ 4 * ((sigma 2 R - 1) * d i) :=
                Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (d i) (hcoef i hi))
              _ = 4 * (sigma 2 R - 1) * d i := by ring
      _ = 4 * (sigma 2 R - 1) * (∑ i ∈ F, d i) := by
        rw [← Finset.mul_sum]
  have hsq : (∑ i ∈ F, d i ^ 2) ≤ (∑ i ∈ F, d i) ^ 2 :=
    sum_sq_le_sq_sum F d
  calc
    4 * (∑ i ∈ F, y i) = ∑ i ∈ F, 4 * y i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ F, (4 * (sigma 2 (r i) - 1) * d i + d i ^ 2 + 2 * d i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hbound i hi
    _ ≤ 4 * (sigma 2 R - 1) * D + D ^ 2 + 2 * D := by
      have hd' : ∑ i ∈ F, d i ≤ D := hd
      have hparts :
          (∑ i ∈ F, (4 * (sigma 2 (r i) - 1) * d i + d i ^ 2 + 2 * d i)) =
            (∑ i ∈ F, 4 * (sigma 2 (r i) - 1) * d i) +
              (∑ i ∈ F, d i ^ 2) + 2 * (∑ i ∈ F, d i) := by
        simp only [Finset.sum_add_distrib]
        rw [← Finset.mul_sum]
      rw [hparts]
      have hlinD : 4 * (sigma 2 R - 1) * (∑ i ∈ F, d i) ≤
          4 * (sigma 2 R - 1) * D := Nat.mul_le_mul_left _ hd'
      have hsqD : (∑ i ∈ F, d i) ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hd' 2
      nlinarith [hlinear, hsqD, hlinD, hd']

/-- The two-coordinate case: an unbridged square costs at least one root. -/
private lemma unbridged_two (W : Finset (ArrVertex n 2)) (w u v : ArrVertex n 2)
    (hw : w ∉ W) (hu : u ∈ W) (hv : v ∈ W)
    (hu1 : u.val 1 = w.val 1) (hv0 : v.val 0 = w.val 0)
    (hz : ∀ a ∈ W, ∀ b ∈ W, ∀ z ∈ W, a.val 1 = w.val 1 → b.val 0 = w.val 0 →
      z.val 0 = a.val 0 → z.val 1 = b.val 1 → False) :
    sigma 2 W.card < sum_unique_roots W := by
  set cell : ArrVertex n 2 → Fin n × Fin n := fun x => (x.val 0, x.val 1) with hcell
  have hinj : Function.Injective cell := by
    intro x y h
    apply Subtype.ext
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  set M := W.image cell with hM
  set A := W.image (fun x => x.val 0) with hA
  set B := W.image (fun x => x.val 1) with hB
  set i := w.val 0 with hi
  set j := w.val 1 with hj
  set Aj := A.filter (fun x => (x, j) ∈ M) with hAj
  set Bi := B.filter (fun y => (i, y) ∈ M) with hBi
  have hij : (i, j) ∉ M := by
    intro h
    obtain ⟨x, hx, he⟩ := mem_image.mp h
    exact hw (hinj he ▸ hx)
  have hmemM : ∀ x ∈ W, (x.val 0, x.val 1) ∈ M := fun x hx => mem_image_of_mem cell hx
  have huAj : u.val 0 ∈ Aj := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ hu, ?_⟩
    rw [← hu1]; exact hmemM u hu
  have hvBi : v.val 1 ∈ Bi := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ hv, ?_⟩
    rw [← hv0]; exact hmemM v hv
  have hiA : i ∈ A := by rw [← hv0]; exact mem_image_of_mem _ hv
  have hjB : j ∈ B := by rw [← hu1]; exact mem_image_of_mem _ hu
  have hiAj : i ∉ Aj := fun h => hij (mem_filter.mp h).2
  have hjBi : j ∉ Bi := fun h => hij (mem_filter.mp h).2
  have hmiss : ∀ c ∈ Aj ×ˢ Bi, c ∉ M := by
    rintro ⟨x, y⟩ hc hcM
    obtain ⟨hx, hy⟩ := mem_product.mp hc
    obtain ⟨z, hzW, he⟩ := mem_image.mp hcM
    obtain ⟨a, ha, hae⟩ := mem_image.mp (mem_filter.mp hx).2
    obtain ⟨b, hb, hbe⟩ := mem_image.mp (mem_filter.mp hy).2
    exact hz a ha b hb z hzW (congrArg Prod.snd hae) (congrArg Prod.fst hbe)
      ((congrArg Prod.fst he).trans (congrArg Prod.fst hae).symm)
      ((congrArg Prod.snd he).trans (congrArg Prod.snd hbe).symm)
  set P1 := (A \ Aj).image (fun x => (x, j)) with hP1
  set P2 := (B \ insert j Bi).image (fun y => (i, y)) with hP2
  set P3 := Aj ×ˢ Bi with hP3
  have hsub : ((P1 ∪ P2) ∪ P3) ∪ M ⊆ A ×ˢ B := by
    intro c hc
    simp only [mem_union] at hc
    rcases hc with ((h | h) | h) | h
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨(mem_sdiff.mp hx).1, hjB⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨hiA, (mem_sdiff.mp hy).1⟩
    · obtain ⟨h1, h2⟩ := mem_product.mp h
      exact mem_product.mpr ⟨(mem_filter.mp h1).1, (mem_filter.mp h2).1⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  have h12 : Disjoint P1 P2 := by
    refine disjoint_left.mpr (fun c h1 h2 => ?_)
    obtain ⟨x, _, rfl⟩ := mem_image.mp h1
    obtain ⟨y, hy, he⟩ := mem_image.mp h2
    exact (mem_sdiff.mp hy).2 (mem_insert.mpr (Or.inl (congrArg Prod.snd he)))
  have h123 : Disjoint (P1 ∪ P2) P3 := by
    refine disjoint_left.mpr (fun c h h3 => ?_)
    obtain ⟨h31, h32⟩ := mem_product.mp h3
    rcases mem_union.mp h with h | h
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact (mem_sdiff.mp hx).2 h31
    · obtain ⟨y, _, rfl⟩ := mem_image.mp h
      exact hiAj h31
  have hdisjM : Disjoint ((P1 ∪ P2) ∪ P3) M := by
    refine disjoint_left.mpr (fun c h hcM => ?_)
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
        exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hcM⟩)
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
        exact (mem_sdiff.mp hy).2 (mem_insert_of_mem
          (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hcM⟩))
    · exact hmiss c h hcM
  have hcount := card_le_card hsub
  rw [card_union_of_disjoint hdisjM, card_union_of_disjoint h123,
    card_union_of_disjoint h12, card_product] at hcount
  have cAB := card_product A B
  have c1 : P1.card + Aj.card = A.card := by
    rw [hP1, card_image_of_injective _ (Prod.mk_left_injective j)]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have c2 : P2.card + (Bi.card + 1) = B.card := by
    rw [hP2, card_image_of_injective _ (Prod.mk_right_injective i),
      ← card_insert_of_notMem hjBi]
    exact card_sdiff_add_card_eq_card (insert_subset hjB (filter_subset _ _))
  have c3 : P3.card = Aj.card * Bi.card := card_product _ _
  have cM : M.card = W.card := card_image_of_injective _ hinj
  have hp : 1 ≤ Aj.card := card_pos.mpr ⟨_, huAj⟩
  have hq : 1 ≤ Bi.card := card_pos.mpr ⟨_, hvBi⟩
  have hkey : W.card + A.card + B.card ≤ A.card * B.card + 2 := by
    have : Aj.card + Bi.card ≤ Aj.card * Bi.card + 1 := by
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hp
      obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hq
      rw [hx, hy]
      nlinarith
    omega
  have ha1 : 1 ≤ A.card := card_pos.mpr ⟨_, hiA⟩
  have hb1 : 1 ≤ B.card := card_pos.mpr ⟨_, hjB⟩
  have ha2 : Aj.card < A.card :=
    card_lt_card ⟨filter_subset _ _, fun h => hiAj (h hiA)⟩
  have hb2 : Bi.card < B.card :=
    card_lt_card ⟨filter_subset _ _, fun h => hjBi (h hjB)⟩
  have hsig : sigma 2 W.card ≤ A.card + B.card - 1 := by
    refine sigma2_le _ _ ?_
    obtain ⟨t, ht⟩ : ∃ t, A.card + B.card = t + 1 := ⟨A.card + B.card - 1, by omega⟩
    rw [show A.card + B.card - 1 = t by omega]
    have h4 : 4 * (A.card * B.card) ≤ (t + 1) * (t + 1) := by
      rw [← ht]
      have h := four_mul_le_sq_add (A.card : ℤ) B.card
      have : (4 : ℤ) * (A.card * B.card) ≤ (A.card + B.card) * (A.card + B.card) := by
        nlinarith
      exact_mod_cast this
    have hW : W.card + t ≤ A.card * B.card + 1 := by omega
    have ht3 : 3 ≤ t := by omega
    nlinarith
  have hU : sum_unique_roots W = B.card + A.card := by
    have h0 : unique_roots 0 W = B.card := by
      have h : B = (W.image (fun x => drop_pos x 0)).image
          (fun f => f ⟨1, by decide⟩) := by
        rw [image_image]; rfl
      unfold unique_roots
      rw [h]
      refine (card_image_of_injective _ (fun f g hfg => ?_)).symm
      refine funext (fun x => ?_)
      have : x = ⟨1, by decide⟩ := Subtype.ext
        ((by decide : ∀ y : Fin 2, y ≠ 0 → y = 1) x.1 x.2)
      rw [this]
      exact hfg
    have h1 : unique_roots 1 W = A.card := by
      have h : A = (W.image (fun x => drop_pos x 1)).image
          (fun f => f ⟨0, by decide⟩) := by
        rw [image_image]; rfl
      unfold unique_roots
      rw [h]
      refine (card_image_of_injective _ (fun f g hfg => ?_)).symm
      refine funext (fun x => ?_)
      have : x = ⟨0, by decide⟩ := Subtype.ext
        ((by decide : ∀ y : Fin 2, y ≠ 1 → y = 0) x.1 x.2)
      rw [this]
      exact hfg
    show (∑ p : Fin 2, unique_roots p W) = _
    rw [Fin.sum_univ_two, h0, h1]
  omega

/-- The first two coordinates, in every dimension. -/
private lemma unbridged_first_two : ∀ (k : ℕ) (W : Finset (ArrVertex n (k + 2)))
    (w u v : ArrVertex n (k + 2)), w ∉ W → u ∈ W → v ∈ W →
    (∀ r, r ≠ 0 → u.val r = w.val r) → (∀ r, r ≠ 1 → v.val r = w.val r) →
    (∀ a ∈ W, ∀ b ∈ W, ∀ z ∈ W, (∀ r, r ≠ 0 → a.val r = w.val r) →
      (∀ r, r ≠ 1 → b.val r = w.val r) → z.val 0 = a.val 0 → z.val 1 = b.val 1 →
      (∀ r, r ≠ 0 → r ≠ 1 → z.val r = w.val r) → False) →
    sigma (k + 2) W.card < sum_unique_roots W := by
  intro k
  induction k with
  | zero =>
    intro W w u v hw hu hv hur hvr hz
    have h2 : ∀ r : Fin 2, r ≠ 0 ↔ r = 1 := by decide
    have h2' : ∀ r : Fin 2, r ≠ 1 ↔ r = 0 := by decide
    refine unbridged_two W w u v hw hu hv (hur 1 (by decide)) (hvr 0 (by decide))
      (fun a ha b hb z hzW h1 h0 e0 e1 => ?_)
    exact hz a ha b hb z hzW (fun r hr => (h2 r).mp hr ▸ h1)
      (fun r hr => (h2' r).mp hr ▸ h0) e0 e1
      (fun r h h' => absurd ((h2 r).mp h) h')
  | succ k ih =>
    intro W w u v hw hu hv hur hvr hz
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨lastSym w, mem_univ _⟩
    obtain ⟨s0, _, hs0⟩ := exists_max_image univ (fun s => (sliceAt W s).card) hne
    have hdec := sigma_deficit_decomposition W s0 (fun s => hs0 s (mem_univ _))
    set s := lastSym w with hs
    have h0l : Fin.last (k + 2) ≠ 0 := fun h => by
      simpa using congrArg Fin.val h
    have h1l : Fin.last (k + 2) ≠ 1 := fun h => by
      simpa using congrArg Fin.val h
    have hslice : sigma (k + 2) (sliceAt W s).card < sum_unique_roots (sliceAt W s) := by
      have mem : ∀ x ∈ W, x.val (Fin.last (k + 2)) = w.val (Fin.last (k + 2)) →
          projLast x ∈ sliceAt W s := fun x hx h => mem_sliceAt.mpr ⟨x, hx, h, rfl⟩
      -- Lift a slice word back to `W`.
      have lift : ∀ a ∈ sliceAt W s, ∃ a' ∈ W,
          a'.val (Fin.last (k + 2)) = w.val (Fin.last (k + 2)) ∧
          ∀ r : Fin (k + 2), a'.val r.castSucc = a.val r := by
        intro a ha
        obtain ⟨a', ha', hl, hpa⟩ := mem_sliceAt.mp ha
        exact ⟨a', ha', hl, fun r => congrFun (congrArg Subtype.val hpa) r⟩
      have off : ∀ (c : Fin (k + 2)) (a a' : ArrVertex n (k + 3)) ,
          a'.val (Fin.last (k + 2)) = w.val (Fin.last (k + 2)) →
          (∀ r : Fin (k + 2), r ≠ c → a'.val r.castSucc = w.val r.castSucc) →
          ∀ r, r ≠ c.castSucc → a'.val r = w.val r := by
        intro c _ a' hl h r hr
        induction r using Fin.lastCases with
        | last => exact hl
        | cast r => exact h r (fun e => hr (congrArg _ e))
      refine ih (sliceAt W s) (projLast w) (projLast u) (projLast v) ?_
        (mem u hu (hur _ h0l)) (mem v hv (hvr _ h1l))
        (fun r hr => hur r.castSucc (fun e => hr (Fin.castSucc_injective _ e)))
        (fun r hr => hvr r.castSucc (fun e => hr (Fin.castSucc_injective _ e)))
        (fun a ha b hb z hzs har hbr e0 e1 hzr => ?_)
      · intro h
        obtain ⟨x, hx, hl, hpx⟩ := lift _ h
        have : x = w := by
          apply Subtype.ext
          funext r
          induction r using Fin.lastCases with
          | last => exact hl
          | cast r => exact hpx r
        exact hw (this ▸ hx)
      obtain ⟨a', ha', hal, hap⟩ := lift a ha
      obtain ⟨b', hb', hbl, hbp⟩ := lift b hb
      obtain ⟨z', hz', hzl, hzp⟩ := lift z hzs
      have c0 : (0 : Fin (k + 2)).castSucc = (0 : Fin (k + 3)) := rfl
      have c1 : (1 : Fin (k + 2)).castSucc = (1 : Fin (k + 3)) := rfl
      refine hz a' ha' b' hb' z' hz'
        (fun r hr => off 0 a' a' hal (fun x hx => (hap x).trans (har x hx)) r (c0 ▸ hr))
        (fun r hr => off 1 b' b' hbl (fun x hx => (hbp x).trans (hbr x hx)) r (c1 ▸ hr))
        ?_ ?_ (fun r h0 h1 => ?_)
      · rw [← c0, hzp, hap]; exact e0
      · rw [← c1, hzp, hbp]; exact e1
      · induction r using Fin.lastCases with
        | last => exact hzl
        | cast r =>
          exact (hzp r).trans (hzr r (fun e => h0 (e ▸ c0)) (fun e => h1 (e ▸ c1)))
    have hsum : sum_unique_roots (sliceAt W s) - sigma (k + 2) (sliceAt W s).card ≤
        ∑ s : Fin n, (sum_unique_roots (sliceAt W s) - sigma (k + 2) (sliceAt W s).card) :=
      single_le_sum (f := fun s => sum_unique_roots (sliceAt W s) -
        sigma (k + 2) (sliceAt W s).card) (fun _ _ => Nat.zero_le _) (mem_univ s)
    change sigma (k + 3) W.card < sum_unique_roots W
    have hdec' : sum_unique_roots W - sigma (k + 3) W.card =
        ((projectionPool W).card - (sliceAt W s0).card) +
        ((sliceAt W s0).card + ∑ s : Fin n, sigma (k + 2) (sliceAt W s).card -
          sigma (k + 3) W.card) +
        ∑ s : Fin n, (sum_unique_roots (sliceAt W s) - sigma (k + 2) (sliceAt W s).card) :=
      hdec
    omega

/-- An unbridged pair in the first two directions forces positive root excess. -/
private lemma openFirstTwo_pos_deficit {d : ℕ}
    (W : Finset (ArrVertex n (d + 2))) (w : ArrVertex n (d + 2))
    (hw : w ∈ openFirstTwo W) :
    1 ≤ sum_unique_roots W - sigma (d + 2) W.card := by
  simp only [openFirstTwo, Finset.mem_filter] at hw
  rcases hw with ⟨hinter, hnot⟩
  rcases Finset.mem_inter.mp hinter with ⟨h0, h1⟩
  have h0' : w ∉ W ∧ ∃ u, u ∈ W ∧ drop_pos w 0 = drop_pos u 0 := by
    simpa [coord_boundary] using h0
  have h1' : w ∉ W ∧ ∃ v, v ∈ W ∧ drop_pos w 1 = drop_pos v 1 := by
    simpa [coord_boundary] using h1
  obtain ⟨hwW, u, hu, huDrop⟩ := h0'
  obtain ⟨_, v, hv, hvDrop⟩ := h1'
  have hne0 : u.val 0 ≠ w.val 0 := by
    intro heq
    have heqUW : u = w := by
      apply Subtype.ext
      funext r
      by_cases hr : r = 0
      · simpa [hr] using heq
      · have h := congrFun huDrop ⟨r, hr⟩
        simpa [drop_pos] using h.symm
    exact hwW (heqUW ▸ hu)
  have hne1 : v.val 1 ≠ w.val 1 := by
    intro heq
    have heqVW : v = w := by
      apply Subtype.ext
      funext r
      by_cases hr : r = 1
      · simpa [hr] using heq
      · have h := congrFun hvDrop ⟨r, hr⟩
        simpa [drop_pos] using h.symm
    exact hwW (heqVW ▸ hv)
  have hno : ∀ a ∈ W, ∀ b ∈ W, ∀ z ∈ W,
      (∀ r, r ≠ 0 → a.val r = w.val r) →
      (∀ r, r ≠ 1 → b.val r = w.val r) →
      z.val 0 = a.val 0 → z.val 1 = b.val 1 →
      (∀ r, r ≠ 0 → r ≠ 1 → z.val r = w.val r) → False := by
    intro a ha b hb z hz har hbr e0 e1 hzr
    have ha0 : a.val 0 ≠ w.val 0 := by
      intro heq
      have heqaw : a = w := by
        apply Subtype.ext
        funext r
        by_cases hr : r = 0
        · simpa [hr] using heq
        · exact har r hr
      exact hwW (heqaw ▸ ha)
    have hb1 : b.val 1 ≠ w.val 1 := by
      intro heq
      have heqbw : b = w := by
        apply Subtype.ext
        funext r
        by_cases hr : r = 1
        · simpa [hr] using heq
        · exact hbr r hr
      exact hwW (heqbw ▸ hb)
    exact hnot ⟨Fin.zero_lt_one, hwW, a, ha, b, hb, z, hz,
      ha0, har, hb1, hbr, e0, e1, hzr⟩
  have hstrict := unbridged_first_two d W w u v hwW hu hv
    (fun r hr => by
      have h := congrFun huDrop ⟨r, hr⟩
      simpa [drop_pos] using h.symm)
    (fun r hr => by
      have h := congrFun hvDrop ⟨r, hr⟩
      simpa [drop_pos] using h.symm)
    hno
  omega

/- The slice projection below is the key geometric step: an open pair remains
open in the slice through the missing corner. -/
private lemma openFirstTwo_le_sum_sliceAt {d : ℕ}
    (W : Finset (ArrVertex n (d + 3))) :
    (openFirstTwo W).card ≤ ∑ s : Fin n, (openFirstTwo (sliceAt W s)).card := by
  classical
  have hfiber : ∀ s : Fin n,
      ((openFirstTwo W).filter (fun w => lastSym w = s)).card ≤
        (openFirstTwo (sliceAt W s)).card := by
    intro s
    apply Finset.card_le_card_of_injOn projLast
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwopen, hws⟩
      simp only [openFirstTwo, Finset.mem_filter] at hwopen
      rcases hwopen with ⟨hinter, hnot⟩
      rcases Finset.mem_inter.mp hinter with ⟨h0, h1⟩
      simp [coord_boundary] at h0 h1
      obtain ⟨hwW, u, hu, huw⟩ := h0
      obtain ⟨_, v, hv, hvw⟩ := h1
      have hsuW : lastSym u = lastSym w := by
        have hl := congrFun huw ⟨Fin.last (d + 2), by
          intro h; have := congrArg Fin.val h; simp at this⟩
        exact hl.symm
      have hsvW : lastSym v = lastSym w := by
        have hl := congrFun hvw ⟨Fin.last (d + 2), by
          intro h; have := congrArg Fin.val h; simp at this⟩
        exact hl.symm
      have hsu : lastSym u = s := hsuW.trans hws
      have hsv : lastSym v = s := hsvW.trans hws
      have hu' : projLast u ∈ sliceAt W s := mem_sliceAt.mpr ⟨u, hu, hsu, rfl⟩
      have hv' : projLast v ∈ sliceAt W s := mem_sliceAt.mpr ⟨v, hv, hsv, rfl⟩
      have hproj0 : drop_pos (projLast w) 0 = drop_pos (projLast u) 0 := by
        funext r
        have hr : (r.1.castSucc : Fin (d + 3)) ≠ 0 := by
          intro he
          apply r.2
          apply Fin.ext
          have := congrArg Fin.val he
          simpa using this
        have hh := congrFun huw ⟨r.1.castSucc, hr⟩
        simpa [drop_pos, projLast] using hh
      have hproj1 : drop_pos (projLast w) 1 = drop_pos (projLast v) 1 := by
        funext r
        have hr : (r.1.castSucc : Fin (d + 3)) ≠ 1 := by
          intro he
          apply r.2
          apply Fin.ext
          have := congrArg Fin.val he
          simpa using this
        have hh := congrFun hvw ⟨r.1.castSucc, hr⟩
        simpa [drop_pos, projLast] using hh
      have hnot' : projLast w ∉ sliceAt W s := by
        intro hmem
        obtain ⟨x, hx, hxs, hxp⟩ := mem_sliceAt.mp hmem
        have : x = w := by
          apply eq_of_projLast_eq_of_lastSym_eq hxp
          simpa [lastSym] using hxs.trans hws.symm
        exact hwW (this ▸ hx)
      have h0' : projLast w ∈ coord_boundary (sliceAt W s) 0 := by
        unfold coord_boundary
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hnot', projLast u, hu', hproj0⟩
      have h1' : projLast w ∈ coord_boundary (sliceAt W s) 1 := by
        unfold coord_boundary
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hnot', projLast v, hv', hproj1⟩
      have hopen' : ¬ IsSquarePair (sliceAt W s) (projLast w, (0 : Fin (d + 2)), 1) := by
        intro hsquare
        obtain ⟨_, _, a, ha, b, hb, z, hz, ha0, haoff, hb1, hboff,
          hz0, hz1, hzoff⟩ := hsquare
        obtain ⟨a', ha', has, hap⟩ := mem_sliceAt.mp ha
        obtain ⟨b', hb', hbs, hbp⟩ := mem_sliceAt.mp hb
        obtain ⟨z', hz', hzs, hzp⟩ := mem_sliceAt.mp hz
        have hparent : IsSquarePair W (w, (0 : Fin (d + 3)), 1) := by
          change (0 : Fin (d + 3)) < 1 ∧ w ∉ W ∧ ∃ aa ∈ W, ∃ bb ∈ W, ∃ zz ∈ W,
            aa.val 0 ≠ w.val 0 ∧ (∀ r, r ≠ 0 → aa.val r = w.val r) ∧
            bb.val 1 ≠ w.val 1 ∧ (∀ r, r ≠ 1 → bb.val r = w.val r) ∧
            zz.val 0 = aa.val 0 ∧ zz.val 1 = bb.val 1 ∧
            (∀ r, r ≠ 0 → r ≠ 1 → zz.val r = w.val r)
          refine ⟨Fin.zero_lt_one, hwW, a', ha', b', hb', z', hz', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hh := ha0
            rw [← hap] at hh
            simpa [projLast] using hh
          · intro r hr
            induction r using Fin.lastCases with
            | last => simpa [lastSym] using has.trans hws.symm
            | cast r =>
              have hr' : r ≠ 0 := by
                intro he
                apply hr
                apply Fin.ext
                simpa using congrArg Fin.val he
              have hp := congrFun (congrArg Subtype.val hap) r
              change a'.val r.castSucc = w.val r.castSucc
              rw [show a'.val r.castSucc = a.val r from hp]
              exact haoff r hr'
          · have hh := hb1
            rw [← hbp] at hh
            simpa [projLast] using hh
          · intro r hr
            induction r using Fin.lastCases with
            | last => simpa [lastSym] using hbs.trans hws.symm
            | cast r =>
              have hr' : r ≠ 1 := by
                intro he
                apply hr
                apply Fin.ext
                simpa using congrArg Fin.val he
              have hp := congrFun (congrArg Subtype.val hbp) r
              change b'.val r.castSucc = w.val r.castSucc
              rw [show b'.val r.castSucc = b.val r from hp]
              exact hboff r hr'
          · have hh := hz0
            rw [← hzp, ← hap] at hh
            simpa [projLast] using hh
          · have hh := hz1
            rw [← hzp, ← hbp] at hh
            simpa [projLast] using hh
          · intro r hr0 hr1
            induction r using Fin.lastCases with
            | last => simpa [lastSym] using hzs.trans hws.symm
            | cast r =>
              have hr0' : r ≠ 0 := by
                intro he; apply hr0; apply Fin.ext; simpa using congrArg Fin.val he
              have hr1' : r ≠ 1 := by
                intro he; apply hr1; apply Fin.ext; simpa using congrArg Fin.val he
              have hh := hzoff r hr0' hr1'
              rw [← hzp] at hh
              simpa [projLast] using hh
        exact hnot hparent
      change projLast w ∈ (coord_boundary (sliceAt W s) 0 ∩
        coord_boundary (sliceAt W s) 1).filter _
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨h0', h1'⟩, hopen'⟩
    · intro w hw v hv heq
      rcases Finset.mem_filter.mp hw with ⟨_, hws⟩
      rcases Finset.mem_filter.mp hv with ⟨_, hvs⟩
      exact eq_of_projLast_eq_of_lastSym_eq heq (hws.trans hvs.symm)
  rw [Finset.card_eq_sum_card_fiberwise (f := lastSym) (s := openFirstTwo W)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.sum_le_sum fun s _ => hfiber s

/-- The 2D open-square estimate lifts through every coordinate slice. -/
private lemma openFirstTwo_bound {d : ℕ} (W : Finset (ArrVertex n (d + 2))) :
    4 * (openFirstTwo W).card ≤
      4 * (sigma 2 W.card - 1) * (sum_unique_roots W - sigma (d + 2) W.card) +
        (sum_unique_roots W - sigma (d + 2) W.card) ^ 2 +
          2 * (sum_unique_roots W - sigma (d + 2) W.card) := by
  induction d with
  | zero =>
      by_cases hδ : 0 < sum_unique_roots W - sigma 2 W.card
      · exact openTwoSquares_bound W (by omega)
      · have hδ0 : sum_unique_roots W - sigma 2 W.card = 0 := Nat.eq_zero_of_not_pos hδ
        have hempty : openFirstTwo W = ∅ := by
          apply Finset.card_eq_zero.mp
          by_contra hpos
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
          have hposδ : 1 ≤ sum_unique_roots W - sigma 2 W.card := by
            simpa using openFirstTwo_pos_deficit W w hw
          omega
        simp [hempty, hδ0]
  | succ d ih =>
      by_cases hW : W.Nonempty
      · let δ : Fin n → ℕ := fun s =>
          sum_unique_roots (sliceAt W s) - sigma (d + 2) (sliceAt W s).card
        obtain ⟨x, hx⟩ := hW
        have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨lastSym x, Finset.mem_univ _⟩
        obtain ⟨s0, _, hs0⟩ := Finset.exists_max_image Finset.univ
          (fun s => (sliceAt W s).card) hne
        have hmax : ∀ s, (sliceAt W s).card ≤ (sliceAt W s0).card :=
          fun s => hs0 s (Finset.mem_univ _)
        have hdec := sigma_deficit_decomposition W s0 hmax
        have hsumδ : ∑ s : Fin n, δ s ≤ sum_unique_roots W - sigma (d + 3) W.card := by
          rw [hdec]
          exact Nat.le_add_left _ _
        have hsumR : ∑ s : Fin n, (sliceAt W s).card = W.card := by
          simpa using sum_card_sliceAt W
        have hlocal : ∀ s ∈ (Finset.univ : Finset (Fin n)),
            4 * (openFirstTwo (sliceAt W s)).card ≤
              4 * (sigma 2 ((sliceAt W s).card) - 1) * δ s + δ s ^ 2 + 2 * δ s := by
          intro s hs
          simpa [δ] using ih (sliceAt W s)
        have hsum := sum_twoD_fiber_bounds (Finset.univ : Finset (Fin n)) W.card
          (sum_unique_roots W - sigma (d + 3) W.card)
          (fun s => (sliceAt W s).card) δ
          (fun s => (openFirstTwo (sliceAt W s)).card)
          (by rw [hsumR]) hsumδ hlocal
        have hproj := openFirstTwo_le_sum_sliceAt W
        change 4 * (openFirstTwo W).card ≤ _
        calc
          4 * (openFirstTwo W).card ≤
              4 * (∑ s : Fin n, (openFirstTwo (sliceAt W s)).card) := Nat.mul_le_mul_left 4 hproj
          _ ≤ 4 * (sigma 2 W.card - 1) * (sum_unique_roots W - sigma (d + 3) W.card) +
                (sum_unique_roots W - sigma (d + 3) W.card) ^ 2 +
                  2 * (sum_unique_roots W - sigma (d + 3) W.card) := by
              simpa using hsum
      · have hE : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
        simp [hE, openFirstTwo, coord_boundary, sum_unique_roots, unique_roots, sigma]

/-- A filled square is invariant under a permutation of the coordinate names. -/
private lemma isSquarePair_perm {k : ℕ} (e : Fin k ≃ Fin k)
    (W : Finset (ArrVertex n k)) (w : ArrVertex n k) (p q : Fin k)
    (hpq : p < q) (hepq : e p < e q) :
    IsSquarePair (W.map (permEmb e)) (permEmb e w, (p, q)) ↔
      IsSquarePair W (w, (e p, e q)) := by
  have val : ∀ (x : ArrVertex n k) (r : Fin k),
      (permEmb e x).val r = x.val (e r) := fun _ _ => rfl
  constructor
  · rintro ⟨_, hw, u, hu, v, hv, z, hz, hup, huoff, hvq, hvoff, hzp, hzq, hzoff⟩
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hz
    have hw' : w ∉ W := by
      intro h
      apply hw
      exact Finset.mem_map_of_mem _ h
    have huoff' : ∀ r, r ≠ e p → u'.val r = w.val r := by
      intro r hr
      have hne : e.symm r ≠ p := by
        intro h
        apply hr
        rw [← h, e.apply_symm_apply]
      have h := huoff (e.symm r) hne
      simpa [val] using h
    have hvoff' : ∀ r, r ≠ e q → v'.val r = w.val r := by
      intro r hr
      have hne : e.symm r ≠ q := by
        intro h
        apply hr
        rw [← h, e.apply_symm_apply]
      have h := hvoff (e.symm r) hne
      simpa [val] using h
    have hzoff' : ∀ r, r ≠ e p → r ≠ e q → z'.val r = w.val r := by
      intro r hrp hrq
      have hnep : e.symm r ≠ p := by
        intro h
        apply hrp
        rw [← h, e.apply_symm_apply]
      have hneq : e.symm r ≠ q := by
        intro h
        apply hrq
        rw [← h, e.apply_symm_apply]
      have h := hzoff (e.symm r) hnep hneq
      simpa [val] using h
    refine ⟨hepq, hw', u', hu', v', hv', z', hz', ?_, huoff', ?_, hvoff', ?_, ?_, hzoff'⟩
    · simpa [val] using hup
    · simpa [val] using hvq
    · simpa [val] using hzp
    · simpa [val] using hzq
  · rintro ⟨_, hw, u, hu, v, hv, z, hz, hup, huoff, hvq, hvoff, hzp, hzq, hzoff⟩
    have hw' : permEmb e w ∉ W.map (permEmb e) := by
      intro h
      obtain ⟨w', hw', heq⟩ := Finset.mem_map.mp h
      have hsame : w' = w := (permEmb e).injective heq
      subst w'
      exact hw hw'
    have hu' : permEmb e u ∈ W.map (permEmb e) := Finset.mem_map_of_mem _ hu
    have hv' : permEmb e v ∈ W.map (permEmb e) := Finset.mem_map_of_mem _ hv
    have hz' : permEmb e z ∈ W.map (permEmb e) := Finset.mem_map_of_mem _ hz
    have huoff' : ∀ r, r ≠ p → (permEmb e u).val r = (permEmb e w).val r := by
      intro r hr
      have hr' : e r ≠ e p := fun h => hr (e.injective h)
      simpa [val] using huoff (e r) hr'
    have hvoff' : ∀ r, r ≠ q → (permEmb e v).val r = (permEmb e w).val r := by
      intro r hr
      have hr' : e r ≠ e q := fun h => hr (e.injective h)
      simpa [val] using hvoff (e r) hr'
    have hzoff' : ∀ r, r ≠ p → r ≠ q →
        (permEmb e z).val r = (permEmb e w).val r := by
      intro r hrp hrq
      have hrp' : e r ≠ e p := fun h => hrp (e.injective h)
      have hrq' : e r ≠ e q := fun h => hrq (e.injective h)
      simpa [val] using hzoff (e r) hrp' hrq'
    refine ⟨hpq, hw', permEmb e u, hu', permEmb e v, hv', permEmb e z, hz', ?_, huoff', ?_, hvoff', ?_, ?_, hzoff'⟩
    · simpa [val] using hup
    · simpa [val] using hvq
    · simpa [val] using hzp
    · simpa [val] using hzq

private lemma openFirstTwo_perm {d : ℕ} (e : Fin (d + 2) ≃ Fin (d + 2))
    (W : Finset (ArrVertex n (d + 2)))
    (he : e (0 : Fin (d + 2)) < e 1) :
    openFirstTwo (W.map (permEmb e)) =
      (openPairAt W (e 0) (e 1)).map (permEmb e) := by
  have hbase : coord_boundary (W.map (permEmb e)) (0 : Fin (d + 2)) ∩
      coord_boundary (W.map (permEmb e)) 1 =
      (coord_boundary W (e 0) ∩ coord_boundary W (e 1)).map (permEmb e) := by
    rw [coord_boundary_perm, coord_boundary_perm, ← Finset.map_inter]
  unfold openFirstTwo openPairAt
  rw [hbase]
  ext x
  constructor
  · intro hx
    rcases Finset.mem_filter.mp hx with ⟨hxbase, hno⟩
    obtain ⟨w, hwbase, rfl⟩ := Finset.mem_map.mp hxbase
    have hno' : ¬ IsSquarePair W (w, (e 0, e 1)) := by
      intro hsq
      apply hno
      exact (isSquarePair_perm e W w (0 : Fin (d + 2)) 1 Fin.zero_lt_one he).2 hsq
    exact Finset.mem_map.mpr ⟨w, Finset.mem_filter.mpr ⟨hwbase, hno'⟩, rfl⟩
  · intro hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
    rcases Finset.mem_filter.mp hw with ⟨hwbase, hno⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨w, hwbase, rfl⟩, ?_⟩
    intro hsq
    exact hno ((isSquarePair_perm e W w (0 : Fin (d + 2)) 1 Fin.zero_lt_one he).1 hsq)

/-- The fixed-coordinate estimate holds for every ordered pair of coordinates. -/
private lemma openPairAt_bound {k : ℕ} (W : Finset (ArrVertex n k))
    {p q : Fin k} (hpq : p < q) :
    4 * (openPairAt W p q).card ≤
      4 * (sigma 2 W.card - 1) * (sum_unique_roots W - sigma k W.card) +
        (sum_unique_roots W - sigma k W.card) ^ 2 +
          2 * (sum_unique_roots W - sigma k W.card) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := by
    refine ⟨k - 2, ?_⟩
    have hp := p.isLt
    have hq := q.isLt
    have hne : p.val ≠ q.val := fun h => hpq.ne (Fin.ext h)
    omega
  let f : Fin (d + 2) ≃ Fin (d + 2) := Equiv.swap 0 p
  let e : Fin (d + 2) ≃ Fin (d + 2) := f.trans (Equiv.swap (f 1) q)
  have h01 : (0 : Fin (d + 2)) ≠ 1 := Fin.zero_ne_one
  have he1 : e 1 = q := by simp [e]
  have he0 : e 0 = p := by
    have hf0 : f 0 = p := Equiv.swap_apply_left _ _
    have hne : p ≠ f 1 := by
      rw [← hf0]
      exact fun h => h01 (f.injective h)
    simp only [e, Equiv.trans_apply, hf0]
    exact Equiv.swap_apply_of_ne_of_ne hne (ne_of_lt hpq)
  have he : e (0 : Fin (d + 2)) < e 1 := by rw [he0, he1]; exact hpq
  have hlocal := openFirstTwo_bound (W.map (permEmb e))
  rw [openFirstTwo_perm e W he, Finset.card_map, Finset.card_map,
    sum_unique_roots_perm] at hlocal
  simpa [he0, he1] using hlocal

private lemma mem_lineDirs_iff_coord_boundary {k : ℕ}
    (S : Finset (ArrVertex n k)) (w : ArrVertex n k) (hw : w ∉ S)
    (p : Fin k) : p ∈ lineDirs S w ↔ w ∈ coord_boundary S p := by
  constructor
  · intro hp
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hp).2
    rcases Finset.mem_filter.mp hv with ⟨hvS, hpv, hoff⟩
    simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hw, v, hvS, funext fun ⟨r, hr⟩ => ?_⟩
    exact (hoff r hr).symm
  · intro hw
    simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨v, hvS, hdrop⟩ := hw.2
    have hoff : ∀ r, r ≠ p → v.val r = w.val r := by
      intro r hr
      have := congrFun hdrop ⟨r, hr⟩
      exact this.symm
    have hneq : v.val p ≠ w.val p := by
      intro heq
      have hwv : w = v := by
        apply Subtype.ext
        funext r
        by_cases hr : r = p
        · simpa [hr] using heq.symm
        · exact (hoff r hr).symm
      exact hw.1 (hwv ▸ hvS)
    unfold lineDirs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨v, ?_⟩
    simp only [lineNbrs, Finset.mem_filter]
    exact ⟨hvS, hneq, hoff⟩

/-- The total open-square collision count is bounded by the sum of the
fixed-coordinate estimates. -/
theorem openSquare_deficit_bound {n k : ℕ} (S : Finset (ArrVertex n k)) :
    4 * (∑ w ∈ Finset.univ \ S,
      ((compMinima (lineDirs S w)
        (Finset.univ.filter fun pq => IsSquarePair S (w, pq))).card - 1)) ≤
      Nat.choose k 2 *
        (4 * (sigma 2 S.card - 1) * (sum_unique_roots S - sigma k S.card) +
          (sum_unique_roots S - sigma k S.card) ^ 2 +
          2 * (sum_unique_roots S - sigma k S.card)) := by
  classical
  let Pairs : Finset (Fin k × Fin k) :=
    Finset.univ.filter fun pq => pq.1 < pq.2
  let B := 4 * (sigma 2 S.card - 1) * (sum_unique_roots S - sigma k S.card) +
    (sum_unique_roots S - sigma k S.card) ^ 2 +
      2 * (sum_unique_roots S - sigma k S.card)
  have hpoint : ∀ w ∈ Finset.univ \ S,
      (compMinima (lineDirs S w)
        (Finset.univ.filter fun pq => IsSquarePair S (w, pq))).card - 1 ≤
        ∑ pq ∈ Pairs, if w ∈ openPairAt S pq.1 pq.2 then 1 else 0 := by
    intro w hw
    have hc := compMinima_sub_one_le_unbridged_pairs
      (lineDirs S w) (Finset.univ.filter fun pq => IsSquarePair S (w, pq))
    have heq :
        (Finset.univ.filter fun pq : Fin k × Fin k =>
          pq.1 < pq.2 ∧ pq.1 ∈ lineDirs S w ∧ pq.2 ∈ lineDirs S w ∧
            ¬ bridgeAdj (Finset.univ.filter fun pq => IsSquarePair S (w, pq))
              pq.1 pq.2).card =
        ∑ pq ∈ Pairs, if w ∈ openPairAt S pq.1 pq.2 then 1 else 0 := by
      classical
      rw [Finset.card_filter]
      rw [← Finset.sum_filter]
      have hff : (Finset.univ.filter fun pq : Fin k × Fin k =>
            pq.1 < pq.2 ∧ pq.1 ∈ lineDirs S w ∧ pq.2 ∈ lineDirs S w ∧
              ¬ bridgeAdj (Finset.univ.filter fun pq => IsSquarePair S (w, pq))
                pq.1 pq.2) =
          Pairs.filter fun pq =>
            pq.1 ∈ lineDirs S w ∧ pq.2 ∈ lineDirs S w ∧
              ¬ bridgeAdj (Finset.univ.filter fun pq => IsSquarePair S (w, pq))
                pq.1 pq.2 := by
        simp only [Pairs]
        rw [Finset.filter_filter]
      rw [hff, Finset.sum_filter]
      refine Finset.sum_congr rfl fun pq hpq => ?_
      have hdirp := (mem_lineDirs_iff_coord_boundary S w
        (Finset.mem_sdiff.mp hw).2 pq.1)
      have hdirq := (mem_lineDirs_iff_coord_boundary S w
        (Finset.mem_sdiff.mp hw).2 pq.2)
      have hnotrev : ¬ IsSquarePair S (w, (pq.2, pq.1)) := by
        intro h
        exact (not_lt_of_ge h.1.le) (Finset.mem_filter.mp hpq).2
      simp [openPairAt, bridgeAdj, hdirp, hdirq, hnotrev, and_assoc]
    exact hc.trans_eq heq
  have hsum :
      (∑ w ∈ Finset.univ \ S,
        ((compMinima (lineDirs S w)
          (Finset.univ.filter fun pq => IsSquarePair S (w, pq))).card - 1)) ≤
        ∑ pq ∈ Pairs, (openPairAt S pq.1 pq.2).card := by
    calc
      _ ≤ ∑ w ∈ Finset.univ \ S,
          ∑ pq ∈ Pairs, if w ∈ openPairAt S pq.1 pq.2 then 1 else 0 :=
            Finset.sum_le_sum fun w hw => hpoint w hw
      _ = ∑ pq ∈ Pairs, ∑ w ∈ Finset.univ \ S,
          if w ∈ openPairAt S pq.1 pq.2 then 1 else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ pq ∈ Pairs, (openPairAt S pq.1 pq.2).card := by
            refine Finset.sum_congr rfl fun pq hpq => ?_
            have hsub : openPairAt S pq.1 pq.2 ⊆ Finset.univ \ S := by
              intro w hw
              simp only [openPairAt, Finset.mem_filter, Finset.mem_inter] at hw
              rcases Finset.mem_filter.mp hw.1.1 with ⟨_, hnotS, _⟩
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩
            have hindicator :
                (∑ w ∈ Finset.univ \ S, if w ∈ openPairAt S pq.1 pq.2 then 1 else 0) =
                  ((Finset.univ \ S).filter (fun w => w ∈ openPairAt S pq.1 pq.2)).card := by
              rw [← Finset.sum_filter]
              simp
            have hfilter :
                (Finset.univ \ S).filter (fun w => w ∈ openPairAt S pq.1 pq.2) =
                  openPairAt S pq.1 pq.2 := by
              ext w
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨_, hwo⟩; exact hwo
              · intro hwo; exact ⟨hsub hwo, hwo⟩
            rw [hindicator, hfilter]
  have hpc : Pairs.card = Nat.choose k 2 := by
    have hprod :
        (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)) = Finset.univ := by
      ext x
      simp
    have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin k)))
    rw [hprod, Finset.card_univ, Fintype.card_fin] at h
    rw [← h]
  have hpair :
      4 * (∑ pq ∈ Pairs, (openPairAt S pq.1 pq.2).card) ≤
          Nat.choose k 2 * B := by
    calc
      4 * ∑ pq ∈ Pairs, (openPairAt S pq.1 pq.2).card
          = ∑ pq ∈ Pairs, 4 * (openPairAt S pq.1 pq.2).card := by
              simp [Finset.mul_sum]
      _ ≤ ∑ _pq ∈ Pairs, B := by
            refine Finset.sum_le_sum fun pq hpq => ?_
            exact openPairAt_bound S (Finset.mem_filter.mp hpq).2
      _ = Pairs.card * B := by simp
      _ = Nat.choose k 2 * B := by rw [hpc]
  calc
    4 * (∑ w ∈ Finset.univ \ S,
        ((compMinima (lineDirs S w)
          (Finset.univ.filter fun pq => IsSquarePair S (w, pq))).card - 1))
        ≤ 4 * ∑ pq ∈ Pairs, (openPairAt S pq.1 pq.2).card := Nat.mul_le_mul_left 4 hsum
    _ ≤ Nat.choose k 2 * B := hpair

/-- **The squared open-square deficit bound.** With `C = choose k 2` and
`Δ = U(S) - σ_k(|S|)`,
`(4 X_open(S) - C(Δ²+2Δ))² ≤ 64 C² |S| Δ²`, which is the equivalent form of
Theorem~\ref{thm:open-square-deficit} in Paper 3. -/
theorem openSquare_deficit_sq {n k : ℕ} (S : Finset (ArrVertex n k)) :
    (4 * (∑ w ∈ Finset.univ \ S,
      ((compMinima (lineDirs S w)
        (Finset.univ.filter fun pq => IsSquarePair S (w, pq))).card - 1)) -
      Nat.choose k 2 *
        ((sum_unique_roots S - sigma k S.card) ^ 2 +
          2 * (sum_unique_roots S - sigma k S.card))) ^ 2 ≤
      64 * (Nat.choose k 2) ^ 2 * S.card * (sum_unique_roots S - sigma k S.card) ^ 2 := by
  have h := openSquare_deficit_bound S
  set C := Nat.choose k 2
  set D := sum_unique_roots S - sigma k S.card
  set X := ∑ w ∈ Finset.univ \ S,
      ((compMinima (lineDirs S w)
        (Finset.univ.filter fun pq => IsSquarePair S (w, pq))).card - 1)
  have hd : C * (4 * (sigma 2 S.card - 1) * D + D ^ 2 + 2 * D) =
      4 * C * (sigma 2 S.card - 1) * D + C * (D ^ 2 + 2 * D) := by ring
  rw [hd] at h
  have h1 : 4 * X - C * (D ^ 2 + 2 * D) ≤ 4 * C * (sigma 2 S.card - 1) * D := by
    omega
  have hsq : (4 * X - C * (D ^ 2 + 2 * D)) ^ 2 ≤
      (4 * C * (sigma 2 S.card - 1) * D) ^ 2 := Nat.pow_le_pow_left h1 2
  refine hsq.trans ?_
  have hmain : (4 * C * (sigma 2 S.card - 1) * D) ^ 2 ≤
      64 * C ^ 2 * S.card * D ^ 2 := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0]
      simp [sigma]
    · have hs := sigma2_prev_square_lt S.card hpos
      have hs' : (sigma 2 S.card - 1) ^ 2 ≤ 4 * S.card := le_of_lt hs
      have hmul : (4 * C * (sigma 2 S.card - 1) * D) ^ 2 =
          16 * C ^ 2 * (sigma 2 S.card - 1) ^ 2 * D ^ 2 := by ring
      rw [hmul]
      have hstep : 16 * C ^ 2 * (sigma 2 S.card - 1) ^ 2 ≤ 16 * C ^ 2 * (4 * S.card) :=
        Nat.mul_le_mul_left _ hs'
      calc 16 * C ^ 2 * (sigma 2 S.card - 1) ^ 2 * D ^ 2
          ≤ 16 * C ^ 2 * (4 * S.card) * D ^ 2 := Nat.mul_le_mul_right _ hstep
        _ = 64 * C ^ 2 * S.card * D ^ 2 := by ring
  exact hmain

/-- **Minimum root excess bridges every square.** If `U(S) = σ_k(|S|)`, any two
active directions at an exterior word are joined by a filled square. -/
theorem isSquarePair_of_deficit_zero {n k : ℕ} (S : Finset (ArrVertex n k))
    (hS : sum_unique_roots S = sigma k S.card) (w : ArrVertex n k) (hw : w ∉ S)
    (p q : Fin k) (hpq : p ≠ q) (hp : p ∈ lineDirs S w) (hq : q ∈ lineDirs S w) :
    IsSquarePair S (w, p, q) ∨ IsSquarePair S (w, q, p) := by
  by_contra hnone
  rw [not_or] at hnone
  obtain ⟨u, hu⟩ := (mem_filter.mp hp).2
  obtain ⟨v, hv⟩ := (mem_filter.mp hq).2
  obtain ⟨huS, hup, huo⟩ := mem_filter.mp hu
  obtain ⟨hvS, hvq, hvo⟩ := mem_filter.mp hv
  -- No corner closes any pair of arms.
  have hopen : ∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S, (∀ r, r ≠ p → a.val r = w.val r) →
      (∀ r, r ≠ q → b.val r = w.val r) → z.val p = a.val p → z.val q = b.val q →
      (∀ r, r ≠ p → r ≠ q → z.val r = w.val r) → False := by
    intro a ha b hb z hz har hbr ep eq' hzr
    have hap : a.val p ≠ w.val p := fun h => hw (by
      have : a = w := Subtype.ext (funext fun r => by
        by_cases hr : r = p
        · rw [hr]; exact h
        · exact har r hr)
      exact this ▸ ha)
    have hbq : b.val q ≠ w.val q := fun h => hw (by
      have : b = w := Subtype.ext (funext fun r => by
        by_cases hr : r = q
        · rw [hr]; exact h
        · exact hbr r hr)
      exact this ▸ hb)
    rcases lt_or_gt_of_ne hpq with h | h
    · exact hnone.1 ⟨h, hw, a, ha, b, hb, z, hz, hap, har, hbq, hbr, ep, eq', hzr⟩
    · exact hnone.2 ⟨h, hw, b, hb, a, ha, z, hz, hbq, hbr, hap, har, eq', ep,
        fun r h1 h2 => hzr r h2 h1⟩
  -- Move `p, q` to the first two coordinates.
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := by
    refine ⟨k - 2, ?_⟩
    have h1 := p.isLt
    have h2 := q.isLt
    have h3 : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    omega
  have h01 : (0 : Fin (j + 2)) ≠ 1 := by
    intro h; exact absurd (congrArg Fin.val h) (by simp)
  set f : Fin (j + 2) ≃ Fin (j + 2) := Equiv.swap 0 p with hf
  set e : Fin (j + 2) ≃ Fin (j + 2) := f.trans (Equiv.swap (f 1) q) with he
  have hf0 : f 0 = p := Equiv.swap_apply_left _ _
  have he1 : e 1 = q := by simp [he]
  have he0 : e 0 = p := by
    have : p ≠ f 1 := by
      rw [← hf0]; exact fun h => h01 (f.injective h)
    simp only [he, Equiv.trans_apply, hf0]
    exact Equiv.swap_apply_of_ne_of_ne this hpq
  have val : ∀ (x : ArrVertex n (j + 2)) i, (permEmb e x).val i = x.val (e i) :=
    fun _ _ => rfl
  have back : ∀ (x y : ArrVertex n (j + 2)) (c : Fin (j + 2)),
      (∀ r, r ≠ c → (permEmb e x).val r = (permEmb e y).val r) →
      ∀ r, r ≠ e c → x.val r = y.val r := by
    intro x y c h r hr
    have := h (e.symm r) (fun h' => hr (by rw [← h', e.apply_symm_apply]))
    rwa [val, val, e.apply_symm_apply] at this
  have fwd : ∀ (x y : ArrVertex n (j + 2)) (c : Fin (j + 2)),
      (∀ r, r ≠ e c → x.val r = y.val r) →
      ∀ r, r ≠ c → (permEmb e x).val r = (permEmb e y).val r :=
    fun x y c h r hr => h (e r) (fun h' => hr (e.injective h'))
  have h := unbridged_first_two j (S.map (permEmb e)) (permEmb e w) (permEmb e u)
    (permEmb e v) (fun h => hw ((mem_map' _).mp h)) (mem_map_of_mem _ huS)
    (mem_map_of_mem _ hvS) (fwd u w 0 (he0 ▸ huo)) (fwd v w 1 (he1 ▸ hvo))
    (fun a ha b hb z hz har hbr e0 e1 hzr => by
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
      obtain ⟨z', hz', rfl⟩ := mem_map.mp hz
      refine hopen a' ha' b' hb' z' hz' (he0 ▸ back a' w 0 har)
        (he1 ▸ back b' w 1 hbr) (by rwa [val, val, he0] at e0)
        (by rwa [val, val, he1] at e1) (fun r h0 h1 => ?_)
      have := hzr (e.symm r) (fun h' => h0 (by rw [← he0, ← h', e.apply_symm_apply]))
        (fun h' => h1 (by rw [← he1, ← h', e.apply_symm_apply]))
      rwa [val, val, e.apply_symm_apply] at this)
  rw [card_map, sum_unique_roots_perm, hS] at h
  exact lt_irrefl _ h

/-- **No open-square collisions at minimum root excess.** -/
theorem openSquare_eq_zero_of_deficit_zero {n k : ℕ} (S : Finset (ArrVertex n k))
    (hS : sum_unique_roots S = sigma k S.card) :
    (∑ w ∈ univ \ S, ((compMinima (lineDirs S w)
      (univ.filter fun pq => IsSquarePair S (w, pq))).card - 1)) = 0 := by
  refine sum_eq_zero (fun w hw => ?_)
  have hwS := (mem_sdiff.mp hw).2
  refine Nat.sub_eq_zero_of_le (card_le_one.mpr (fun p hp q hq => ?_))
  obtain ⟨hpD, hpmin⟩ := mem_filter.mp hp
  obtain ⟨hqD, hqmin⟩ := mem_filter.mp hq
  by_contra hpq
  have hb := isSquarePair_of_deficit_zero S hS w hwS p q hpq hpD hqD
  have adj : bridgeAdj (univ.filter fun pq => IsSquarePair S (w, pq)) p q := by
    rcases hb with h | h
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)
  exact hpq (le_antisymm (hpmin q hqD (.single adj))
    (hqmin p hpD (.single (Or.symm adj))))

end Arrangement

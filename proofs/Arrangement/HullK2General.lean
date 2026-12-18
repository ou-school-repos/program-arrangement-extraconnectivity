import Arrangement.HullK2Exact
import Arrangement.HullK2Arith

/-!
# The general `k = 2` frozen hull

For every volume `R` (not only squares) the `k = 2` hull is determined by the
rectangle count: a set with projection sizes `a`, `b` has `X + R ≤ a·b`, and
`a·b ≤ ⌊(a+b)²/4⌋`.  This module builds the extremal rectangle set.
-/

namespace Arrangement

open Finset

/-- Vertex of `A(n,2)` with the given two coordinates. -/
def mk2Vert {n : ℕ} (x y : Fin n) (hxy : x ≠ y) : ArrVertex n 2 :=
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

lemma mk2Vert_0 {n : ℕ} (x y : Fin n) (h : x ≠ y) :
    (mk2Vert x y h).1 (0 : Fin 2) = x := by simp [mk2Vert]

lemma mk2Vert_1 {n : ℕ} (x y : Fin n) (h : x ≠ y) :
    (mk2Vert x y h).1 (1 : Fin 2) = y := by simp [mk2Vert]

/-- Vertex of the `a × b` rectangle: first symbol `i < a`, second `a + j`. -/
private def boxV (R a b : ℕ) (hab : a + b ≤ 2 * R) (q : Fin a × Fin b) :
    ArrVertex (2 * R) 2 :=
  mk2Vert ⟨q.1.1, by have := q.1.2; omega⟩ ⟨a + q.2.1, by have := q.2.2; omega⟩
    (by
      intro h
      have := congrArg Fin.val h
      have h1 := q.1.2
      dsimp at this
      omega)

private lemma boxV_p0 (R a b : ℕ) (hab : a + b ≤ 2 * R) (q : Fin a × Fin b) :
    (boxV R a b hab q).1 (0 : Fin 2) = ⟨q.1.1, by have := q.1.2; omega⟩ := by
  simp [boxV, mk2Vert]

private lemma boxV_p1 (R a b : ℕ) (hab : a + b ≤ 2 * R) (q : Fin a × Fin b) :
    (boxV R a b hab q).1 (1 : Fin 2) = ⟨a + q.2.1, by have := q.2.2; omega⟩ := by
  simp [boxV, mk2Vert]

private lemma boxV_inj (R a b : ℕ) (hab : a + b ≤ 2 * R) :
    Function.Injective (boxV R a b hab) := by
  intro q r h
  have h0 := congrArg Fin.val (congrArg (fun v => v.1 (0 : Fin 2)) h)
  have h1 := congrArg Fin.val (congrArg (fun v => v.1 (1 : Fin 2)) h)
  rw [boxV_p0, boxV_p0] at h0
  rw [boxV_p1, boxV_p1] at h1
  dsimp at h0 h1
  apply Prod.ext <;> apply Fin.ext <;> omega

/-- Least `s` with `4R ≤ s²`: the least total projection size at volume `R`. -/
noncomputable def sStar (R : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨4 * R, by nlinarith [Nat.zero_le R]⟩ : ∃ s, 4 * R ≤ s * s)

lemma sStar_spec (R : ℕ) : 4 * R ≤ sStar R * sStar R := by
  classical
  unfold sStar
  exact Nat.find_spec (⟨4 * R, by nlinarith [Nat.zero_le R]⟩ : ∃ s, 4 * R ≤ s * s)

lemma sStar_min {R s : ℕ} (h : 4 * R ≤ s * s) : sStar R ≤ s := by
  classical
  unfold sStar
  exact Nat.find_min' _ h

lemma sStar_le_two_mul {R : ℕ} (hR : 1 ≤ R) : sStar R ≤ 2 * R :=
  sStar_min (by nlinarith)

lemma two_le_sStar {R : ℕ} (hR : 1 ≤ R) : 2 ≤ sStar R := by
  by_contra h
  have h1 : sStar R ≤ 1 := by omega
  have := sStar_spec R
  have h2 : sStar R * sStar R ≤ 1 := by nlinarith
  omega

lemma R_le_G_sStar (R : ℕ) : R ≤ G (sStar R) := by
  have := sStar_spec R
  unfold G
  exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)

lemma G_eq_half_mul (s : ℕ) : G s = (s / 2) * (s - s / 2) := by
  unfold G
  obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' s
  · have h1 : 2 * x * (2 * x) = 4 * (x * x) := by ring
    have h2 : 2 * x / 2 = x := by omega
    rw [h1, h2]
    have : 2 * x - x = x := by omega
    rw [this]
    omega
  · have h1 : (2 * x + 1) * (2 * x + 1) = 4 * (x * x + x) + 1 := by ring
    have h2 : (2 * x + 1) / 2 = x := by omega
    rw [h1, h2]
    have : 2 * x + 1 - x = x + 1 := by omega
    rw [this]
    have h3 : x * (x + 1) = x * x + x := by ring
    rw [h3]
    generalize x * x + x = q
    omega

/-- **Lower bound on total projection size** at `k = 2`. -/
theorem sStar_le_roots {n R : ℕ} (W : Finset (ArrVertex n 2)) (hW : W.card = R) :
    sStar R ≤ sum_unique_roots W := by
  have h4 := four_mul_collisions_add_card_le_sq_roots_k2 W
  rw [hW] at h4
  exact sStar_min (by omega)

/-- **Rectangle upper bound.** `X + R ≤ ⌊U²/4⌋`. -/
theorem collisions_add_card_le_G {n R : ℕ} (W : Finset (ArrVertex n 2))
    (hW : W.card = R) :
    cross_collisions W + R ≤ G (sum_unique_roots W) := by
  have h4 := four_mul_collisions_add_card_le_sq_roots_k2 W
  rw [hW] at h4
  unfold G
  exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)

/-- **Extremal rectangle set.** At every volume `R ≥ 1` there is an `R`-set in
`A(2R,2)` with total projection size exactly `sStar R` and
`X + R = ⌊sStar R ²/4⌋`. -/
theorem exists_top_set_k2 {R : ℕ} (hR : 1 ≤ R) :
    ∃ W : Finset (ArrVertex (2 * R) 2), W.card = R ∧
      sum_unique_roots W = sStar R ∧
      G (sStar R) ≤ cross_collisions W + R := by
  classical
  set s := sStar R with hs
  set a := s / 2 with ha
  set b := s - a with hb
  have hs2 : s ≤ 2 * R := sStar_le_two_mul hR
  have hab : a + b ≤ 2 * R := by omega
  have hGab : G s = a * b := G_eq_half_mul s
  have hRab : R ≤ a * b := by rw [← hGab]; exact R_le_G_sStar R
  have hcard : R ≤ (Finset.univ : Finset (Fin a × Fin b)).card := by
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hRab
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq hcard
  let W : Finset (ArrVertex (2 * R) 2) := T.image (boxV R a b hab)
  have hWcard : W.card = R := by
    dsimp [W]
    rw [Finset.card_image_of_injective _ (boxV_inj R a b hab), hT]
  obtain ⟨hroots, hgrid⟩ := k2_roots_and_grid W
  let S0 : Finset (Fin (2 * R)) :=
    (Finset.univ : Finset (Fin a)).image (fun i => ⟨i.1, by have := i.2; omega⟩)
  let S1 : Finset (Fin (2 * R)) :=
    (Finset.univ : Finset (Fin b)).image (fun j => ⟨a + j.1, by have := j.2; omega⟩)
  have hS0 : S0.card = a := by
    dsimp [S0]
    rw [Finset.card_image_of_injective _ (by
      intro i j h
      apply Fin.ext
      have := congrArg Fin.val h
      simpa using this)]
    simp
  have hS1 : S1.card = b := by
    dsimp [S1]
    rw [Finset.card_image_of_injective _ (by
      intro i j h
      apply Fin.ext
      have := congrArg Fin.val h
      simp at this
      omega)]
    simp
  have hP0 : W.image (fun v => v.1 (0 : Fin 2)) ⊆ S0 := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hv
    rw [boxV_p0]
    exact Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, rfl⟩
  have hP1 : W.image (fun v => v.1 (1 : Fin 2)) ⊆ S1 := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hv
    rw [boxV_p1]
    exact Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, rfl⟩
  have hc0 : (W.image (fun v => v.1 (0 : Fin 2))).card ≤ a := hS0 ▸ Finset.card_le_card hP0
  have hc1 : (W.image (fun v => v.1 (1 : Fin 2))).card ≤ b := hS1 ▸ Finset.card_le_card hP1
  have hlow := sStar_le_roots W hWcard
  have hU : sum_unique_roots W = s := by
    have := hroots
    omega
  have he0 : W.image (fun v => v.1 (0 : Fin 2)) = S0 :=
    Finset.eq_of_subset_of_card_le hP0 (by omega)
  have he1 : W.image (fun v => v.1 (1 : Fin 2)) = S1 :=
    Finset.eq_of_subset_of_card_le hP1 (by omega)
  refine ⟨W, hWcard, hU, ?_⟩
  have hsub : (Finset.univ : Finset (Fin a × Fin b)).image (boxV R a b hab) ⊆
      Finset.univ.filter (fun w : ArrVertex (2 * R) 2 =>
        w.1 (0 : Fin 2) ∈ W.image (fun v => v.1 (0 : Fin 2)) ∧
        w.1 (1 : Fin 2) ∈ W.image (fun v => v.1 (1 : Fin 2))) := by
    intro w hw
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [he0, he1, boxV_p0, boxV_p1]
    exact ⟨Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, rfl⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (boxV_inj R a b hab)] at hle
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hle
  rw [hWcard] at hgrid
  rw [hGab]
  omega

lemma sum_roots_le_two_mul {n R : ℕ} (W : Finset (ArrVertex n 2)) (hW : W.card = R) :
    sum_unique_roots W ≤ 2 * R := by
  have := sum_unique_roots_le_rk R W hW
  omega

/-- **Exact maximum defect at `k = 2`, every `R ≥ 1`:** `2R − s*` where `s*` is
the least integer with `4R ≤ s*²` (i.e. `s* = ⌈2√R⌉`). -/
theorem maxRealizedDefect_two {R : ℕ} (hR : 1 ≤ R) :
    maxRealizedDefect 2 R = 2 * R - sStar R := by
  classical
  apply le_antisymm
  · unfold maxRealizedDefect
    rw [Finset.sup_le_iff]
    intro W hW
    have hWc : W.card = R := (Finset.mem_filter.mp hW).2
    have := sStar_le_roots W hWc
    unfold DefectVal
    omega
  · obtain ⟨W, hWc, hU, -⟩ := exists_top_set_k2 hR
    have hle := maxRealizedDefect_upper (k := 2) (R := R) W hWc
    have hd : DefectVal R W = 2 * R - sStar R := by
      unfold DefectVal
      rw [hU]
      omega
    omega

/-- **Exact collision count at the top defect, `k = 2`, every `R ≥ 1`:**
`⌊s*²/4⌋ − R`. -/
theorem collisionMax_two_top {R : ℕ} (hR : 1 ≤ R) :
    collisionMax 2 R (2 * R - sStar R) = G (sStar R) - R := by
  classical
  have hRG := R_le_G_sStar R
  apply le_antisymm
  · unfold collisionMax
    rw [Finset.sup_le_iff]
    intro W hW
    obtain ⟨hWc, hWd⟩ := (Finset.mem_filter.mp hW).2
    have hU1 := sStar_le_roots W hWc
    have hU2 := sum_roots_le_two_mul W hWc
    have hs2 := sStar_le_two_mul hR
    have hU : sum_unique_roots W = sStar R := by
      unfold DefectVal at hWd
      omega
    have := collisions_add_card_le_G W hWc
    rw [hU] at this
    omega
  · obtain ⟨W, hWc, hU, hX⟩ := exists_top_set_k2 hR
    have hd : DefectVal R W = 2 * R - sStar R := by
      unfold DefectVal
      rw [hU]
      omega
    have hle : cross_collisions W ≤ collisionMax 2 R (2 * R - sStar R) := by
      unfold collisionMax
      exact Finset.le_sup (f := cross_collisions)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWc, hd⟩)
    omega

/-- Every feasible defect at `k = 2` has the form `2R − U` and collision
count at most `⌊U²/4⌋ − R`. -/
lemma feasible_two {R d : ℕ} (hd : FeasibleDefect 2 R d) :
    ∃ U, sStar R ≤ U ∧ U ≤ 2 * R ∧ d = 2 * R - U ∧
      collisionMax 2 R d + R ≤ G U := by
  obtain ⟨W, hWc, hWd, hWX⟩ := feasibleDefect_of_mem_collisionMax hd
  refine ⟨sum_unique_roots W, sStar_le_roots W hWc, sum_roots_le_two_mul W hWc,
    ?_, ?_⟩
  · unfold DefectVal at hWd
    omega
  · rw [← hWX]
    exact collisions_add_card_le_G W hWc

lemma ceil_mul_ge {x D : ℕ} (hD : 0 < D) : x ≤ ((x + D - 1) / D) * D := by
  have h := Nat.div_add_mod (x + D - 1) D
  have hr := Nat.mod_lt (x + D - 1) hD
  generalize (x + D - 1) / D = q at *
  generalize (x + D - 1) % D = r at *
  have : D * q = q * D := Nat.mul_comm _ _
  omega

lemma ceil_le_of_le_mul {x D t : ℕ} (hD : 0 < D) (h : x ≤ t * D) :
    (x + D - 1) / D ≤ t := by
  have : (x + D - 1) / D < t + 1 := by
    rw [Nat.div_lt_iff_lt_mul hD]
    have : (t + 1) * D = t * D + D := by ring
    omega
  omega

/-- **Exact slope threshold at `k = 2`, every `R ≥ 2`.**
`μ*(2,R) = ⌈(R² − R − C_max)/D_max⌉`, with `D_max = 2R − s*` and
`C_max = ⌊s*²/4⌋ − R`.  This is the diagonal value `μ_diag`. -/
theorem slopeThreshold_two {R : ℕ} (hR : 2 ≤ R) :
    slopeThreshold 2 R =
      (R * R - R - (G (sStar R) - R) + (2 * R - sStar R) - 1) /
        (2 * R - sStar R) := by
  classical
  have hR1 : 1 ≤ R := by omega
  have hs2 : sStar R ≤ 2 * R - 1 := sStar_min (by
    have h : 2 * R - 1 + 1 = 2 * R := by omega
    obtain ⟨t, ht⟩ : ∃ t, 2 * R - 1 = t := ⟨_, rfl⟩
    have : 2 * R = t + 1 := by omega
    have hR' : R = (t + 1) / 2 := by omega
    nlinarith)
  have hDpos : 0 < 2 * R - sStar R := by omega
  have hDmax := maxRealizedDefect_two hR1
  have hCmax := collisionMax_two_top hR1
  have hRG := R_le_G_sStar R
  set D := 2 * R - sStar R with hD
  set C := G (sStar R) - R with hC
  set x := R * R - R - C with hx
  have hG2R : G (2 * R) = R * R := by
    unfold G
    have : 2 * R * (2 * R) = 4 * (R * R) := by ring
    rw [this]; omega
  apply le_antisymm
  · -- upper bound: the diagonal slope qualifies
    apply slopeThreshold_min
    intro d hd hlt
    obtain ⟨U, hU1, hU2, hdU, hXd⟩ := feasible_two hd
    rw [hDmax] at hlt ⊢
    rw [hCmax]
    have hDd : D - d = U - sStar R := by omega
    rw [hDd]
    have hμ : G (2 * R) - G (sStar R) ≤
        ((x + D - 1) / D) * (2 * R - sStar R) := by
      have := ceil_mul_ge (x := x) hDpos
      rw [hG2R]
      have hxe : x = R * R - G (sStar R) := by
        rw [hx, hC]; omega
      rw [← hD]
      omega
    have hsec := G_sub_le_mul_of_endpoint hU1 hU2 hμ
    omega
  · have hch := charging_le_top_add_slopeThreshold_mul (k := 2) (R := R) (by norm_num)
    rw [hDmax, hCmax] at hch
    apply ceil_le_of_le_mul hDpos
    omega

end Arrangement

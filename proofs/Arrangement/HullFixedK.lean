import Arrangement.DefectCollisionHull

/-!
# Fixed-`k` linear growth of the slope threshold

Along `R = a^k` (`k ≥ 2`, `a ≥ 2k`) the balanced box `K_a^{□k}` has small root
sum, so every top-defect set does; root–collision suppression then bounds
`X_max ≤ R²/8`, and the diagonal lower bound gives
`3·a^k ≤ 4·k·slopeThreshold k (a^k)`.  Hence no `k`-independent `o(R)` bound
on the slope threshold exists.
-/

namespace Arrangement

private lemma mul_add_inj' {k m n a b : ℕ} (ha : a < k) (hb : b < k)
    (h : k * m + a = k * n + b) : m = n ∧ a = b := by
  by_cases hmn : m < n
  · have h1 : k * m + k ≤ k * n := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left k (Nat.succ_le_of_lt hmn)
    omega
  · by_cases hnm : n < m
    · have h2 : k * n + k ≤ k * m := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left k (Nat.succ_le_of_lt hnm)
      omega
    · have h3 : m = n := by omega
      subst h3
      exact ⟨rfl, by omega⟩

private lemma a_le_pow {k a : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) : a ≤ a ^ k := by
  have hk1 : k = 1 + (k - 1) := by omega
  have h1 : 1 ≤ a ^ (k - 1) := Nat.one_le_pow (k - 1) a ha
  calc a = a * 1 := (Nat.mul_one a).symm
    _ ≤ a * a ^ (k - 1) := Nat.mul_le_mul_left a h1
    _ = a ^ k := by conv_rhs => rw [hk1, Nat.pow_add, Nat.pow_one]

private def kaBoxVertex {k a : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a)
    (g : Fin k → Fin a) : ArrVertex (k * a ^ k) k :=
  ⟨fun r => ⟨k * (g r).1 + r.1, by
      have ha_pow : a ≤ a ^ k := a_le_pow hk ha
      have hg : k * ((g r).1 + 1) ≤ k * a := Nat.mul_le_mul_left k (g r).2
      have hka : k * a ≤ k * a ^ k := Nat.mul_le_mul_left k ha_pow
      have hr : r.1 < k := r.2
      nlinarith⟩,
   fun p q hpq => by
      apply Fin.ext
      exact (mul_add_inj' p.2 q.2 (congrArg Fin.val hpq)).2⟩

private lemma kaBoxVertex_inj {k a : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) :
    Function.Injective (kaBoxVertex hk ha) := by
  intro g₁ g₂ heq
  funext r
  apply Fin.ext
  have hr := congrArg Fin.val (congrFun (congrArg Subtype.val heq) r)
  exact (mul_add_inj' r.2 r.2 hr).1


/-- **Fixed-`k` linear growth of `slopeThreshold` along `R = a^k`.** -/
theorem three_mul_pow_le_four_mul_slopeThreshold {k a : ℕ}
    (hk : 2 ≤ k) (ha : 2 * k ≤ a) :
    3 * a ^ k ≤ 4 * k * slopeThreshold k (a ^ k) := by
  classical
  have ha1 : 1 ≤ a := by omega
  set R := a ^ k with hRdef
  let B : Finset (ArrVertex (k * R) k) :=
    Finset.univ.image (kaBoxVertex hk ha1)
  have hBcard : B.card = R := by
    dsimp [B, R]
    rw [Finset.card_image_of_injective _ (kaBoxVertex_inj hk ha1),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hBroots : ∀ p : Fin k, unique_roots p B ≤ a ^ (k - 1) := by
    intro p
    let liftRoot : ({x : Fin k // x ≠ p} → Fin a) →
        ({x : Fin k // x ≠ p} → Fin (k * R)) :=
      fun f q => ⟨k * (f q).1 + q.1.1, by
        have ha_pow : a ≤ R := a_le_pow hk ha1
        have hf : k * ((f q).1 + 1) ≤ k * a := Nat.mul_le_mul_left k (f q).2
        have hka : k * a ≤ k * R := Nat.mul_le_mul_left k ha_pow
        have hq : q.1.1 < k := q.1.2
        nlinarith⟩
    have hsub : B.image (fun v => drop_pos v p) ⊆ Finset.univ.image liftRoot := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_image.mpr ⟨fun q => g q.1, Finset.mem_univ _, ?_⟩
      funext q
      apply Fin.ext
      rfl
    calc unique_roots p B
        = (B.image (fun v => drop_pos v p)).card := rfl
      _ ≤ (Finset.univ.image liftRoot).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset ({x : Fin k // x ≠ p} → Fin a)).card :=
            Finset.card_image_le
      _ = a ^ (k - 1) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
            congr 1
            rw [Fintype.card_subtype]
            have hfeq : (Finset.univ.filter (fun x : Fin k => x ≠ p)) =
                Finset.univ.erase p := by
              ext x; simp [Finset.mem_erase]
            rw [hfeq, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]
  have hBsum : sum_unique_roots B ≤ k * a ^ (k - 1) := by
    have hsum : sum_unique_roots B = ∑ p : Fin k, unique_roots p B := by
      simp [sum_unique_roots, Finset.sum]
    rw [hsum]
    calc ∑ p : Fin k, unique_roots p B
        ≤ ∑ _p : Fin k, a ^ (k - 1) := Finset.sum_le_sum (fun p _ => hBroots p)
      _ = k * a ^ (k - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hR_split : R = a * a ^ (k - 1) := by
    have hk1 : k = 1 + (k - 1) := by omega
    conv_lhs => rw [hRdef, hk1, Nat.pow_add, Nat.pow_one]
  have h2ka : 2 * (k * a ^ (k - 1)) ≤ R := by
    rw [hR_split, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right (a ^ (k - 1)) (by omega)
  have h16 : 16 ≤ R := by
    have hk2 : k = (1 + 1) + (k - 2) := by omega
    have ha2 : 1 ≤ a ^ (k - 2) := Nat.one_le_pow (k - 2) a ha1
    have ha4' : 4 * 4 ≤ a * a :=
      Nat.mul_le_mul (show 4 ≤ a by omega) (show 4 ≤ a by omega)
    have ha4 : 16 ≤ a * a := by omega
    calc 16 = 16 * 1 := (Nat.mul_one 16).symm
      _ ≤ (a * a) * a ^ (k - 2) := Nat.mul_le_mul ha4 ha2
      _ = R := by conv_rhs => rw [hRdef, hk2, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  obtain ⟨H, hHcard, hHdef, hHX⟩ :=
    exists_maxDefect_collisionMax (k := k) (R := R) ⟨B, hBcard⟩
  have hDlow : R * k - k * a ^ (k - 1) ≤ maxRealizedDefect k R := by
    have hBr := sum_unique_roots_le_rk R B hBcard
    have h1 : R * k - k * a ^ (k - 1) ≤ DefectVal R B := by
      unfold DefectVal; omega
    exact le_trans h1 (maxRealizedDefect_upper B hBcard)
  have hUH_rk : sum_unique_roots H ≤ R * k := sum_unique_roots_le_rk R H hHcard
  have hRk_ge : R ≤ R * k := Nat.le_mul_of_pos_right R (by omega)
  have h2UH : 2 * sum_unique_roots H ≤ R := by
    unfold DefectVal at hHdef
    omega
  set Xmax := collisionMax k R (maxRealizedDefect k R)
  set μ := slopeThreshold k R
  have h8X : 8 * Xmax ≤ R * R := by
    rw [← hHX]
    have hsupp := two_mul_cross_collisions_le_sq_roots H
    calc 8 * cross_collisions H
        = 4 * (2 * cross_collisions H) := by ring
      _ ≤ 4 * (sum_unique_roots H * sum_unique_roots H) :=
            Nat.mul_le_mul_left 4 hsupp
      _ = (2 * sum_unique_roots H) * (2 * sum_unique_roots H) := by ring
      _ ≤ R * R := Nat.mul_le_mul h2UH h2UH
  have hD_le : maxRealizedDefect k R ≤ k * R := by
    rw [← hHdef]
    unfold DefectVal
    rw [Nat.mul_comm R k]
    exact Nat.sub_le _ _
  have hdiag : R * R - R ≤ Xmax + μ * maxRealizedDefect k R :=
    charging_le_top_add_slopeThreshold_mul (R := R) hk
  have hDmul : μ * maxRealizedDefect k R ≤ μ * (k * R) :=
    Nat.mul_le_mul_left μ hD_le
  have h8R : 8 * R ≤ R * R := Nat.mul_le_mul_right R (by omega : 8 ≤ R)
  have h6 : 6 * (R * R) ≤ 8 * (μ * (k * R)) := by omega
  have h6' : (3 * R) * (2 * R) ≤ (4 * k * μ) * (2 * R) := by
    calc (3 * R) * (2 * R)
        = 6 * (R * R) := by ring
      _ ≤ 8 * (μ * (k * R)) := h6
      _ = (4 * k * μ) * (2 * R) := by ring
  exact Nat.le_of_mul_le_mul_right h6' (by omega : 0 < 2 * R)

end Arrangement

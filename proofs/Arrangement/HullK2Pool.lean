import Arrangement.HullK2Profile
import Mathlib.Tactic

/-!
# The exact boundary profile of `A(n,2)` for every `n` and `R` (pool form)

For `W ⊆ A(n,2)` with coordinate projections `P₀, P₁ ⊆ Fin n` and `U = |P₀|+|P₁|`,
the score identity and the rectangle identity give the *exact* formula
`|∂W| + R + |Grid(P₀,P₁)| = (n−1)·U`, and `|Grid(P₀,P₁)| = |P₀||P₁| − |P₀∩P₁|`.
Two facts then close the problem: `|P₀||P₁| ≤ G(U)` and `|P₀∩P₁| ≥ U−n`, so
`|Grid| ≤ H_n(U) := G(U) − (U−n)`; and `U ↦ (n−1)U − H_n(U)` is monotone on
`[0, 2n]`.  No alphabet-freezing is used, so there is no `n ≥ 2R` barrier.
-/

namespace Arrangement

open Finset

/-- Largest possible grid at total projection size `U` inside an `n`-letter
alphabet: `G(U)` minus the forced overlap `U − n`. -/
def Hn (n U : ℕ) : ℕ := G U - (U - n)

lemma G_ge (n U : ℕ) (hn : 1 ≤ n) : U ≤ G U + n := by
  unfold G
  by_cases hU : U ≤ 3
  · interval_cases U <;> omega
  · have : U ≤ U * U / 4 := by
      apply (Nat.le_div_iff_mul_le (by norm_num)).2
      nlinarith
    omega

lemma Hn_step (n U : ℕ) (hn : 2 ≤ n) (hU : U < 2 * n) :
    Hn n (U + 1) ≤ Hn n U + (n - 1) := by
  unfold Hn
  rw [G_succ]
  have h1 := G_ge n U (by omega)
  have h2 := G_ge n (U + 1) (by omega)
  rw [G_succ] at h2
  omega

lemma Hn_mono (n : ℕ) (hn : 2 ≤ n) {U U' : ℕ} (h : U ≤ U') (h2 : U' ≤ 2 * n) :
    Hn n U' + (n - 1) * U ≤ Hn n U + (n - 1) * U' := by
  induction U', h using Nat.le_induction with
  | base => exact le_refl _
  | succ U' hle ih =>
    have ih' := ih (by omega)
    have hs := Hn_step n U' hn (by omega)
    have : (n - 1) * (U' + 1) = (n - 1) * U' + (n - 1) := by ring
    omega

/-- Rectangle count with overlap: grid cells `(x,y)`, `x∈P₀`, `y∈P₁`, `x≠y`. -/
private def mk2' {n : ℕ} (x y : Fin n) (hxy : x ≠ y) : ArrVertex n 2 :=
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

private lemma mk2'_0 {n : ℕ} (x y : Fin n) (h : x ≠ y) :
    (mk2' x y h).1 (0 : Fin 2) = x := by simp [mk2']

private lemma mk2'_1 {n : ℕ} (x y : Fin n) (h : x ≠ y) :
    (mk2' x y h).1 (1 : Fin 2) = y := by simp [mk2']

/-- Exact grid cardinality in `A(n,2)`. -/
theorem k2_grid_card {n : ℕ} (P0 P1 : Finset (Fin n)) :
    (Finset.univ.filter (fun w : ArrVertex n 2 =>
        w.1 (0 : Fin 2) ∈ P0 ∧ w.1 (1 : Fin 2) ∈ P1)).card + (P0 ∩ P1).card =
      P0.card * P1.card := by
  classical
  have hDg : (Finset.univ.filter (fun w : ArrVertex n 2 =>
        w.1 (0 : Fin 2) ∈ P0 ∧ w.1 (1 : Fin 2) ∈ P1)).card =
      ((P0 ×ˢ P1).filter (fun p => ¬ p.1 = p.2)).card := by
    apply Finset.card_bij (fun w _ => (w.1 (0 : Fin 2), w.1 (1 : Fin 2)))
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hw.1, hw.2⟩, ?_⟩
      intro h
      exact absurd (w.2 h) (by decide)
    · intro v _ w _ h
      have h0 := congrArg Prod.fst h
      have h1 := congrArg Prod.snd h
      simp only at h0 h1
      apply Subtype.ext
      funext i
      fin_cases i
      · exact h0
      · exact h1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨mk2' p.1 p.2 hp.2, ?_, ?_⟩
      · simp [mk2'_0, mk2'_1, hp.1.1, hp.1.2]
      · simp [mk2'_0, mk2'_1]
  have hdiag : ((P0 ×ˢ P1).filter (fun p => p.1 = p.2)).card = (P0 ∩ P1).card := by
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      simp only [Finset.mem_inter]
      exact ⟨hp.1.1, hp.2 ▸ hp.1.2⟩
    · intro p hp q hq h
      simp only [Finset.mem_filter, Finset.mem_product] at hp hq
      apply Prod.ext h
      rw [← hp.2, ← hq.2]
      exact h
    · intro x hx
      simp only [Finset.mem_inter] at hx
      exact ⟨(x, x), by simp [hx.1, hx.2], rfl⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := P0 ×ˢ P1) (fun p : Fin n × Fin n => p.1 = p.2)
  rw [Finset.card_product] at hsplit
  rw [hDg]
  omega

/-- The exact `k = 2` boundary identity for an arbitrary set. -/
theorem k2_boundary_identity {n R : ℕ} (hn : 2 ≤ n) (W : Finset (ArrVertex n 2))
    (hW : W.card = R) :
    external_neighbors W + R +
        (Finset.univ.filter (fun w : ArrVertex n 2 =>
          w.1 (0 : Fin 2) ∈ W.image (fun v => v.1 (0 : Fin 2)) ∧
          w.1 (1 : Fin 2) ∈ W.image (fun v => v.1 (1 : Fin 2)))).card =
      (n - 1) * ((W.image (fun v => v.1 (0 : Fin 2))).card +
        (W.image (fun v => v.1 (1 : Fin 2))).card) := by
  classical
  obtain ⟨hU, hX⟩ := k2_roots_and_grid W
  have hid := score_identity W hW hn
  have hle := sum_unique_roots_le_rk R W hW
  rw [← hX, hW]
  rw [hU] at hid hle
  generalize (W.image (fun v => v.1 (0 : Fin 2))).card +
      (W.image (fun v => v.1 (1 : Fin 2))).card = U at hid hle ⊢
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e0 : m + 2 - 2 + 1 = m + 1 := by omega
  have e1 : m + 2 - 2 = m := by omega
  have e2 : m + 2 - 1 = m + 1 := by omega
  have e3 : R * 2 - U = D := by omega
  rw [e0, e1, e3] at hid
  rw [e2]
  have a1 : R * 2 * m = (U + D) * m := by rw [hD]
  have a2 : (U + D) * m = U * m + D * m := by ring
  have a3 : (m + 1) * D = m * D + D := by ring
  have a4 : (m + 1) * U = m * U + U := by ring
  have a5 : D * m = m * D := by ring
  have a6 : U * m = m * U := by ring
  omega

/-- For any `R`-set, the projection total is at most `2n`, the grid fits in
`H_n(U)`, and it contains `W`. -/
theorem k2_set_bounds {n R : ℕ} (W : Finset (ArrVertex n 2))
    (hW : W.card = R) :
    (W.image (fun v => v.1 (0 : Fin 2))).card +
        (W.image (fun v => v.1 (1 : Fin 2))).card ≤ 2 * n ∧
    R ≤ (Finset.univ.filter (fun w : ArrVertex n 2 =>
          w.1 (0 : Fin 2) ∈ W.image (fun v => v.1 (0 : Fin 2)) ∧
          w.1 (1 : Fin 2) ∈ W.image (fun v => v.1 (1 : Fin 2)))).card ∧
    (Finset.univ.filter (fun w : ArrVertex n 2 =>
          w.1 (0 : Fin 2) ∈ W.image (fun v => v.1 (0 : Fin 2)) ∧
          w.1 (1 : Fin 2) ∈ W.image (fun v => v.1 (1 : Fin 2)))).card ≤
      Hn n ((W.image (fun v => v.1 (0 : Fin 2))).card +
        (W.image (fun v => v.1 (1 : Fin 2))).card) := by
  classical
  set P0 := W.image (fun v => v.1 (0 : Fin 2)) with hP0
  set P1 := W.image (fun v => v.1 (1 : Fin 2)) with hP1
  have ha : P0.card ≤ n := by
    have := Finset.card_le_univ P0
    simpa using this
  have hb : P1.card ≤ n := by
    have := Finset.card_le_univ P1
    simpa using this
  refine ⟨by omega, ?_, ?_⟩
  · rw [← hW]
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.mem_image_of_mem _ hw, Finset.mem_image_of_mem _ hw⟩
  · have hg := k2_grid_card P0 P1
    have hunion : (P0 ∪ P1).card ≤ n := by
      have := Finset.card_le_univ (P0 ∪ P1)
      simpa using this
    have hui := Finset.card_union_add_card_inter P0 P1
    have hab : P0.card * P1.card ≤ G (P0.card + P1.card) := by
      unfold G
      apply (Nat.le_div_iff_mul_le (by norm_num)).2
      have h4 : (P0.card : ℤ) * P1.card * 4 ≤ (P0.card + P1.card) * (P0.card + P1.card) := by
        nlinarith [sq_nonneg ((P0.card : ℤ) - P1.card)]
      zify
      exact h4
    unfold Hn
    omega

/-- **Lower bound.** If `U` is the least total with `R ≤ H_n(U)`, every `R`-set
has `|∂W| + R + H_n(U) ≥ (n−1)U`. -/
theorem k2_boundary_lower {n R U : ℕ} (hn : 2 ≤ n)
    (hmin : ∀ V, V < U → Hn n V < R)
    (W : Finset (ArrVertex n 2)) (hW : W.card = R) :
    (n - 1) * U ≤ external_neighbors W + R + Hn n U := by
  classical
  obtain ⟨h1, h2, h3⟩ := k2_set_bounds W hW
  have hid := k2_boundary_identity hn W hW
  have hUW : U ≤ (W.image (fun v => v.1 (0 : Fin 2))).card +
      (W.image (fun v => v.1 (1 : Fin 2))).card := by
    by_contra hc
    have := hmin ((W.image (fun v => v.1 (0 : Fin 2))).card +
      (W.image (fun v => v.1 (1 : Fin 2))).card) (by omega)
    omega
  have hm := Hn_mono n hn hUW h1
  generalize (W.image (fun v => v.1 (0 : Fin 2))).card +
      (W.image (fun v => v.1 (1 : Fin 2))).card = UW at *
  omega

/-- The low pool `{0, …, a−1}`. -/
def poolLo (n a : ℕ) : Finset (Fin n) := Finset.univ.filter (fun x => x.1 < a)

/-- The high pool `{n−b, …, n−1}`. -/
def poolHi (n b : ℕ) : Finset (Fin n) := Finset.univ.filter (fun x => n - b ≤ x.1)

lemma poolLo_card {n a : ℕ} (h : a ≤ n) : (poolLo n a).card = a := by
  classical
  unfold poolLo
  rw [← Finset.card_range a]
  apply Finset.card_bij (fun x _ => x.1)
  · intro x hx
    simpa using hx
  · intro x _ y _ h
    exact Fin.ext h
  · intro y hy
    have hy' : y < a := by simpa using hy
    exact ⟨⟨y, by omega⟩, by simpa using hy', rfl⟩

lemma poolHi_card {n b : ℕ} (h : b ≤ n) : (poolHi n b).card = b := by
  classical
  unfold poolHi
  have : (Finset.Ico (n - b) n).card = b := by simp; omega
  refine Eq.trans ?_ this
  apply Finset.card_bij (fun x _ => x.1)
  · intro x hx
    have := x.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_Ico]
    omega
  · intro x _ y _ h
    exact Fin.ext h
  · intro y hy
    have hy' : n - b ≤ y ∧ y < n := by simpa only [Finset.mem_Ico] using hy
    exact ⟨⟨y, hy'.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hy'.1, rfl⟩

lemma pool_inter_card {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (poolLo n a ∩ poolHi n b).card = a + b - n := by
  classical
  have hui := Finset.card_union_add_card_inter (poolLo n a) (poolHi n b)
  rw [poolLo_card ha, poolHi_card hb] at hui
  by_cases hab : n ≤ a + b
  · have hu : poolLo n a ∪ poolHi n b = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      simp only [poolLo, poolHi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      omega
    rw [hu] at hui
    simp at hui
    omega
  · have he : poolLo n a ∩ poolHi n b = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      simp only [poolLo, poolHi, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx
      omega
    rw [he]
    simp
    omega

/-- **Witness.** For `U ≤ 2n` with `R ≤ H_n(U)`, minimal in `U`, some `R`-set
attains `|∂W| + R + H_n(U) = (n−1)U`. -/
theorem k2_witness {n R U : ℕ} (hn : 2 ≤ n) (hU : U ≤ 2 * n)
    (hRU : R ≤ Hn n U) (hmin : ∀ V, V < U → Hn n V < R) :
    ∃ W : Finset (ArrVertex n 2), W.card = R ∧
      external_neighbors W + R + Hn n U = (n - 1) * U := by
  classical
  set a := U / 2 with ha_def
  set b := U - a with hb_def
  have hab : a + b = U := by omega
  have ha : a ≤ n := by omega
  have hb : b ≤ n := by omega
  set S0 := poolLo n a with hS0
  set S1 := poolHi n b with hS1
  have hc0 : S0.card = a := poolLo_card ha
  have hc1 : S1.card = b := poolHi_card hb
  have hI : (S0 ∩ S1).card = U - n := by
    rw [pool_inter_card ha hb]; omega
  have hgrid := k2_grid_card S0 S1
  have hGU : G U = a * b := G_eq_half_mul U
  have hcardG : (Finset.univ.filter (fun w : ArrVertex n 2 =>
      w.1 (0 : Fin 2) ∈ S0 ∧ w.1 (1 : Fin 2) ∈ S1)).card = Hn n U := by
    unfold Hn
    rw [hc0, hc1, hI] at hgrid
    omega
  obtain ⟨W, hWsub, hWc⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter (fun w : ArrVertex n 2 =>
      w.1 (0 : Fin 2) ∈ S0 ∧ w.1 (1 : Fin 2) ∈ S1)) (n := R) (by omega)
  refine ⟨W, hWc, ?_⟩
  have hP0 : (W.image (fun v => v.1 (0 : Fin 2))) ⊆ S0 := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    have := hWsub hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1
  have hP1 : (W.image (fun v => v.1 (1 : Fin 2))) ⊆ S1 := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    have := hWsub hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2
  have hle0 := Finset.card_le_card hP0
  have hle1 := Finset.card_le_card hP1
  obtain ⟨_, _, h3⟩ := k2_set_bounds W hWc
  obtain ⟨_, h2, _⟩ := k2_set_bounds W hWc
  have hUW : U ≤ (W.image (fun v => v.1 (0 : Fin 2))).card +
      (W.image (fun v => v.1 (1 : Fin 2))).card := by
    by_contra hc
    have := hmin ((W.image (fun v => v.1 (0 : Fin 2))).card +
      (W.image (fun v => v.1 (1 : Fin 2))).card) (by omega)
    omega
  have e0 : W.image (fun v => v.1 (0 : Fin 2)) = S0 :=
    Finset.eq_of_subset_of_card_le hP0 (by omega)
  have e1 : W.image (fun v => v.1 (1 : Fin 2)) = S1 :=
    Finset.eq_of_subset_of_card_le hP1 (by omega)
  have hid := k2_boundary_identity hn W hWc
  rw [e0, e1, hcardG, hc0, hc1, hab] at hid
  exact hid

/-- **Exact profile of `A(n,2)`, pool form.** -/
theorem boundary_profile_two_pool {n R U : ℕ} (hn : 2 ≤ n) (hU : U ≤ 2 * n)
    (hRU : R ≤ Hn n U) (hmin : ∀ V, V < U → Hn n V < R) :
    boundary_profile R n 2 + R + Hn n U = (n - 1) * U := by
  obtain ⟨W, hWc, hWeq⟩ := k2_witness hn hU hRU hmin
  obtain ⟨V', hV'c, hV'eq⟩ := boundary_profile_attained ⟨W, hWc⟩
  have hlow := k2_boundary_lower hn hmin V' hV'c
  have hle := boundary_profile_le W hWc
  rw [hV'eq] at hlow
  omega

end Arrangement

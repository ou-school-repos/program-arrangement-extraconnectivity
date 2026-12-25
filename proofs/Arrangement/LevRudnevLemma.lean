import Arrangement.LevRudnevFace

/-!
# Lev–Rudnev Lemma 2.3, arithmetic form

`LR1 d` : Lemma 2.3(i), `LR2 d` : Lemma 2.3(ii), `LR3`: Lemma 2.3(iii), for the function `sigma d`.
Proved by induction on the dimension through the shell recursion `sigma_shell`.
-/

namespace Arrangement

/-- Lemma 2.3(i) in dimension `d`. -/
def LR1 (d : ℕ) : Prop :=
  ∀ l1 l2 m1 m2 : ℕ, l1 ≤ m1 → m1 ≤ m2 → m2 ≤ l2 → m1 + m2 = l1 + l2 →
    (∃ t, d ≤ t ∧ chainSize d t = l2) → sigma d l1 + sigma d l2 ≤ sigma d m1 + sigma d m2

/-- Lemma 2.3(ii) in dimension `d` (strict subadditivity). -/
def LR2 (d : ℕ) : Prop := ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → sigma d (a + b) < sigma d a + sigma d b

lemma sigma_one_dim : ∀ x, sigma 1 x = if x = 0 then 0 else 1 := by
  intro x; simp [sigma]

lemma LR1_one : LR1 1 := by
  intro l1 l2 m1 m2 h1 h2 h3 h4 ⟨t, ht, hc⟩
  have hc' : chainSize 1 t = t := by simp [chainSize, Nat.mod_one, Nat.div_one]
  rw [hc'] at hc
  simp only [sigma_one_dim]
  split_ifs <;> omega

lemma LR2_one : LR2 1 := by
  intro a b ha hb
  simp only [sigma_one_dim]
  split_ifs <;> omega

/-- Two-step monotonicity version of `fsz_mono`: `t ≤ u` implies `fsz N t ≤ fsz N u` by induction. -/
lemma fsz_mono' {N t u : ℕ} (hN : 0 < N) (h : t ≤ u) : fsz N t ≤ fsz N u := by
  induction u, h using Nat.le_induction with
  | base => exact le_refl _
  | succ u _ ih => exact le_trans ih (fsz_mono hN)

/-- Shell index is monotone. -/
lemma shell_idx_le {N t u x y : ℕ} (hN : 0 < N) (hu : N ≤ u)
    (h1 : chainSize N t < x) (h2 : x ≤ y) (h3 : y < chainSize N (u + 1)) : t ≤ u := by
  by_contra hcon
  have : chainSize N (u + 1) ≤ chainSize N t :=
    chainSize_le_of_le hN (by omega) (by omega)
  omega

/-- Lemma 2.3(iii), arithmetic form, given dimension `n+1` facts. -/
theorem LR3_step {n : ℕ} (H2 : LR2 (n + 1)) :
    ∀ m, 1 ≤ m → sigma (n + 1) m < sigma (n + 2) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have : m = 1 := by omega
      subst this
      rw [sigma_one (by omega), sigma_one (by omega)]; omega
    · obtain ⟨ht, hc1, hc2⟩ := chainIdx_spec (by omega : 0 < n + 2) (by omega : 1 ≤ m - 1)
      set t := chainIdx (n + 2) (m - 1)
      have hcpos := chainSize_pos (by omega : 0 < n + 2) ht
      rw [sigma_shell ht (by omega) (by omega)]
      have hr : 1 ≤ m - chainSize (n + 2) t := by omega
      have h3 := H2 (chainSize (n + 2) t) (m - chainSize (n + 2) t) hcpos hr
      rw [show chainSize (n + 2) t + (m - chainSize (n + 2) t) = m by omega] at h3
      have h4 := ih (chainSize (n + 2) t) (by omega) hcpos
      omega

/-- One transfer step of the Lev–Rudnev rearrangement, in arithmetic form (paper's (13)). -/
theorem transfer_step {n : ℕ} (H1 : LR1 (n + 1)) (H2 : LR2 (n + 1))
    {m1 m2 L w : ℕ} (hm1 : 1 ≤ m1) (h12 : m1 ≤ m2) (hw : n + 2 ≤ w)
    (hL : chainSize (n + 2) w = L) (hlt : m2 < L) :
    ∃ δ, 1 ≤ δ ∧ δ ≤ m1 ∧ m2 + δ ≤ L ∧
      sigma (n + 2) (m1 - δ) + sigma (n + 2) (m2 + δ) ≤ sigma (n + 2) m1 + sigma (n + 2) m2 := by
  have hN : 0 < n + 2 := by omega
  have hm2 : 1 ≤ m2 := by omega
  obtain ⟨hu, hB1, hB2⟩ := chainIdx_spec hN hm2
  set u := chainIdx (n + 2) m2 with hu_def
  have hsucc := chainSize_succ_eq (N := n + 2) (t := u) hN
  set Bu := chainSize (n + 2) u with hBu
  set F := fsz (n + 2) u with hF
  -- the next closed box is below the closed box `L`
  have hK : chainSize (n + 2) (u + 1) ≤ L := by
    rcases le_or_gt (u + 1) w with h | h
    · rw [← hL]; exact chainSize_le_of_le hN (by omega) h
    · have : chainSize (n + 2) w ≤ Bu := chainSize_le_of_le hN hw (by omega)
      omega
  rw [hsucc] at hB2 hK
  -- shell formula inside shell `u`
  have shu : ∀ x, Bu ≤ x → x ≤ Bu + F → sigma (n + 2) x = sigma (n + 2) Bu + sigma (n + 1) (x - Bu) := by
    intro x hx1 hx2
    exact sigma_shell hu hx1 (by rw [hsucc]; exact hx2)
  have hr : m2 - Bu < F := by omega
  -- subadditivity of σ' at shell residues (allowing a zero residue)
  have sub' : ∀ a b, 1 ≤ b → sigma (n + 1) (a + b) ≤ sigma (n + 1) a + sigma (n + 1) b := by
    intro a b hb
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; simp [sigma_zero]
    · exact (H2 a b ha hb).le
  by_cases hm1one : m1 = 1
  · subst hm1one
    refine ⟨1, le_refl _, by omega, by omega, ?_⟩
    have e0 : sigma (n + 2) (1 - 1) = 0 := by simp [sigma_zero]
    rw [e0, sigma_one hN]
    have e1 := shu (m2 + 1) (by omega) (by omega)
    have e2 := shu m2 (by omega) (by omega)
    have e3 := sub' (m2 - Bu) 1 (le_refl _)
    rw [show m2 + 1 - Bu = (m2 - Bu) + 1 by omega] at e1
    have e4 := sigma_one (show 0 < n + 1 by omega)
    omega
  · have hm1' : 2 ≤ m1 := by omega
    obtain ⟨ht1, hc1, hc2⟩ := chainIdx_spec hN (by omega : 1 ≤ m1 - 1)
    set t1 := chainIdx (n + 2) (m1 - 1) with ht1_def
    have hsucc1 := chainSize_succ_eq (N := n + 2) (t := t1) hN
    set B1 := chainSize (n + 2) t1 with hB1def
    set F1 := fsz (n + 2) t1 with hF1
    rw [hsucc1] at hc2
    have sh1 : ∀ x, B1 ≤ x → x ≤ B1 + F1 →
        sigma (n + 2) x = sigma (n + 2) B1 + sigma (n + 1) (x - B1) := by
      intro x hx1 hx2
      exact sigma_shell ht1 hx1 (by rw [hsucc1]; exact hx2)
    have ht1u : t1 ≤ u := by
      apply shell_idx_le hN hu (x := m1) (y := m2) (by omega) h12 (by rw [hsucc]; omega)
    have hF1F : F1 ≤ F := fsz_mono' hN ht1u
    by_cases hcase : m1 - B1 ≤ F - (m2 - Bu)
    · refine ⟨m1 - B1, by omega, by omega, by omega, ?_⟩
      have e1 := sh1 m1 (by omega) (by omega)
      have e2 := shu (m2 + (m1 - B1)) (by omega) (by omega)
      have e3 := shu m2 (by omega) (by omega)
      have e4 := sub' (m2 - Bu) (m1 - B1) (by omega)
      rw [show m2 + (m1 - B1) - Bu = (m2 - Bu) + (m1 - B1) by omega] at e2
      rw [show m1 - (m1 - B1) = B1 by omega]
      omega
    · refine ⟨F - (m2 - Bu), by omega, by omega, by omega, ?_⟩
      have e1 := sh1 m1 (by omega) (by omega)
      have e1' := sh1 (m1 - (F - (m2 - Bu))) (by omega) (by omega)
      have e2 := shu (m2 + (F - (m2 - Bu))) (by omega) (by omega)
      have e3 := shu m2 (by omega) (by omega)
      rw [show m2 + (F - (m2 - Bu)) - Bu = F by omega] at e2
      obtain ⟨t', ht', hct⟩ := fsz_closed (n := n) hu
      have hcl : ∃ t, n + 1 ≤ t ∧ chainSize (n + 1) t = F := ⟨t', ht', hct⟩
      have key : sigma (n + 1) (m1 - B1 + (m2 - Bu) - F) + sigma (n + 1) F ≤
          sigma (n + 1) (m1 - B1) + sigma (n + 1) (m2 - Bu) := by
        rcases le_total (m1 - B1) (m2 - Bu) with hle | hle
        · exact H1 _ F (m1 - B1) (m2 - Bu) (by omega) hle (by omega) (by omega) hcl
        · have := H1 (m1 - B1 + (m2 - Bu) - F) F (m2 - Bu) (m1 - B1) (by omega) hle (by omega) (by omega) hcl
          omega
      rw [show m1 - (F - (m2 - Bu)) - B1 = m1 - B1 + (m2 - Bu) - F by omega] at e1'
      omega

/-- Lemma 2.3(i) in dimension `n+2` from dimension `n+1`. -/
theorem LR1_step {n : ℕ} (H1 : LR1 (n + 1)) (H2 : LR2 (n + 1)) : LR1 (n + 2) := by
  intro l1 l2 m1 m2 h1 h2 h3 h4 ⟨w, hw, hcw⟩
  have main : ∀ d, ∀ l1 m1 m2 : ℕ, l2 - m2 = d → l1 ≤ m1 → m1 ≤ m2 → m2 ≤ l2 →
      m1 + m2 = l1 + l2 →
      sigma (n + 2) l1 + sigma (n + 2) l2 ≤ sigma (n + 2) m1 + sigma (n + 2) m2 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro l1 m1 m2 hd h1 h2 h3 h4
      rcases h3.eq_or_lt with h | h
      · have : m1 = l1 := by omega
        subst this; subst h; exact le_refl _
      · obtain ⟨δ, hδ1, hδ2, hδ3, hδ4⟩ :=
          transfer_step H1 H2 (m1 := m1) (m2 := m2) (L := l2) (w := w) (by omega) h2 hw hcw h
        have := ih (l2 - (m2 + δ)) (by omega) l1 (m1 - δ) (m2 + δ) rfl (by omega) (by omega)
          hδ3 (by omega)
        omega
  exact main (l2 - m2) l1 m1 m2 rfl h1 h2 h3 h4

/-- Lemma 2.3(ii) in dimension `n+2` from dimension `n+1`. -/
theorem LR2_step {n : ℕ} (H1 : LR1 (n + 1)) (H2 : LR2 (n + 1)) : LR2 (n + 2) := by
  have hL1 := LR1_step H1 H2
  have hN : 0 < n + 2 := by omega
  have ord : ∀ a, ∀ b, 1 ≤ a → a ≤ b →
      sigma (n + 2) (a + b) < sigma (n + 2) a + sigma (n + 2) b := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro b ha hab
      obtain ⟨hu, hB1, hB2⟩ := chainIdx_spec hN (by omega : 1 ≤ b)
      set u := chainIdx (n + 2) b with hu_def
      have hsucc := chainSize_succ_eq (N := n + 2) (t := u) hN
      set Bu := chainSize (n + 2) u with hBu
      set F := fsz (n + 2) u with hF
      rw [hsucc] at hB2
      have shu : ∀ x, Bu ≤ x → x ≤ Bu + F →
          sigma (n + 2) x = sigma (n + 2) Bu + sigma (n + 1) (x - Bu) := by
        intro x hx1 hx2
        exact sigma_shell hu hx1 (by rw [hsucc]; exact hx2)
      by_cases hcase : a + b ≤ Bu + F
      · have sub' : sigma (n + 1) ((b - Bu) + a) ≤ sigma (n + 1) (b - Bu) + sigma (n + 1) a := by
          rcases Nat.eq_zero_or_pos (b - Bu) with h0 | h0
          · rw [h0]; simp [sigma_zero]
          · exact (H2 _ a h0 ha).le
        have e1 := shu (a + b) (by omega) hcase
        have e2 := shu b (by omega) (by omega)
        rw [show a + b - Bu = (b - Bu) + a by omega] at e1
        have e3 := LR3_step H2 a ha
        omega
      · have hg : 1 ≤ Bu + F - b := by omega
        have hclosed : ∃ t, n + 2 ≤ t ∧ chainSize (n + 2) t = Bu + F :=
          ⟨u + 1, by omega, by rw [hsucc]⟩
        have h1 := hL1 (a - (Bu + F - b)) (Bu + F) a b (by omega) hab (by omega) (by omega) hclosed
        have h2 := ih (a - (Bu + F - b)) (by omega) (Bu + F) (by omega) (by omega)
        rw [show a - (Bu + F - b) + (Bu + F) = a + b by omega] at h2
        omega
  intro a b ha hb
  rcases le_total a b with h | h
  · exact ord a b ha h
  · have := ord b a hb h
    rw [Nat.add_comm b a] at this
    omega

/-- Lev–Rudnev Lemma 2.3 (i) and (ii), for every dimension `d ≥ 1`. -/
theorem LR_all : ∀ d, 1 ≤ d → LR1 d ∧ LR2 d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => exact ⟨LR1_one, LR2_one⟩
  | succ d hd ih =>
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    exact ⟨LR1_step ih.1 ih.2, LR2_step ih.1 ih.2⟩

/-- Lev–Rudnev Lemma 2.3 (iii): `σ_n(m) < σ_{n+1}(m)` for `m ≥ 1`, `n ≥ 1`. -/
theorem LR3_all {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : sigma n m < sigma (n + 1) m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact LR3_step (LR_all (k + 1) (by omega)).2 m hm

end Arrangement

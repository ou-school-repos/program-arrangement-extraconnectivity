import Mathlib

/-!
# K = 2 telescoping base case, all R, C' = 2

Pure arithmetic core of the step `2 L_q ≤ 2 (CL(R) - Σ CL(a_s)) + 2 Δ²`:
choose the coordinate with more slices (`P ≤ b`), then every slice is at most
`2^(d-1)` (`d = ⌈log₂ R⌉`), so the CL-drop is at least `R`; AM-GM and
`σ₂(R)² ≤ 6R` finish.
-/

namespace Arrangement.K2TelescopeBase

/-- `σ₂(R)² ≤ 6R` from `σ ≤ R+1` and `(σ-1)² < 4R`. -/
theorem sigma_sq_le (R s : ℕ) (hs : s ≤ R + 1) (h : (s - 1) * (s - 1) < 4 * R)
    (hs1 : 1 ≤ s) : s * s ≤ 6 * R := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  nlinarith

/-- The final AM-GM inequality. `L + R ≤ P b` models `L_q ≤ P b - R`,
`P + b = s + Δ`, `R ≤ drop`. -/
theorem step_arith (R P b s Δ L drop : ℕ) (hs : s * s ≤ 6 * R)
    (hsum : P + b = s + Δ) (hL : L + R ≤ P * b) (hd : R ≤ drop) :
    2 * L ≤ 2 * drop + 2 * Δ ^ 2 := by
  have h4 : 4 * (P * b) ≤ (s + Δ) * (s + Δ) := by
    rw [← hsum]; nlinarith [sq_nonneg ((P : ℤ) - b)]
  have h4' : (4 : ℤ) * (P * b) ≤ (s + Δ) * (s + Δ) := by exact_mod_cast h4
  have hs' : (s : ℤ) * s ≤ 6 * R := by exact_mod_cast hs
  have hL' : (L : ℤ) + R ≤ P * b := by exact_mod_cast hL
  have hd' : (R : ℤ) ≤ drop := by exact_mod_cast hd
  have : (2 * L : ℤ) ≤ 2 * drop + 2 * Δ ^ 2 := by
    nlinarith [sq_nonneg ((s : ℤ) - 3 * Δ)]
  exact_mod_cast this

/-- Every slice is at most `2^(d-1)` when `P ≤ b`, slices lie in `[1,P]`, and
the total is at most `2^d`. -/
theorem slice_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (P d : ℕ)
    (hd : 1 ≤ d) (hPb : P ≤ S.card) (h1 : ∀ i ∈ S, 1 ≤ f i) (hP : ∀ i ∈ S, f i ≤ P)
    (hR : ∑ i ∈ S, f i ≤ 2 ^ d) : ∀ i ∈ S, f i ≤ 2 ^ (d - 1) := by
  intro i hi
  by_cases hc : P ≤ 2 ^ (d - 1)
  · exact (hP i hi).trans hc
  · replace hc := not_le.mp hc
    have hsplit : f i + ∑ j ∈ S.erase i, f j = ∑ j ∈ S, f j := Finset.add_sum_erase S f hi
    have hge : (S.erase i).card ≤ ∑ j ∈ S.erase i, f j := by
      calc (S.erase i).card = ∑ _j ∈ S.erase i, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun j hj => h1 j (Finset.mem_of_mem_erase hj)
    have hcard : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

/-- CL-drop is at least `R` when all slices are in `[1, 2^(d-1)]`. -/
theorem drop_ge {ι : Type*} (S : Finset ι) (f : ι → ℕ) (d : ℕ) (hd : 1 ≤ d)
    (h2 : ∀ i ∈ S, f i ≤ 2 ^ (d - 1)) :
    ∑ i ∈ S, f i * Nat.clog 2 (f i) + ∑ i ∈ S, f i ≤ (∑ i ∈ S, f i) * d := by
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have : Nat.clog 2 (f i) ≤ d - 1 := Nat.clog_le_of_le_pow (by simpa using h2 i hi)
  have : Nat.clog 2 (f i) + 1 ≤ d := by omega
  nlinarith

/-- All-R base step: with `d = ⌈log₂ R⌉ ≥ 1`, `P ≤ b = #slices`, and
`L_q ≤ P b - R`, `2 L ≤ 2 (R d - Σ a clog a) + 2 Δ²` (here `R d = CL(R)`). -/
theorem base_step {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ)
    (P s Δ L d : ℕ) (hd : 1 ≤ d) (hRd : ∑ i ∈ S, f i ≤ 2 ^ d)
    (hPb : P ≤ S.card) (h1 : ∀ i ∈ S, 1 ≤ f i) (hP : ∀ i ∈ S, f i ≤ P)
    (hs : s * s ≤ 6 * ∑ i ∈ S, f i) (hsum : P + S.card = s + Δ)
    (hL : L + ∑ i ∈ S, f i ≤ P * S.card) :
    2 * L ≤ 2 * ((∑ i ∈ S, f i) * d - ∑ i ∈ S, f i * Nat.clog 2 (f i)) + 2 * Δ ^ 2 := by
  have h2 := slice_le S f P d hd hPb h1 hP hRd
  have h3 := drop_ge S f d hd h2
  exact step_arith _ P S.card s Δ L _ hs hsum hL (by omega)

/-- Grid model of `L_q` for `K = 2`: vertices outside `S` that have an `S`-neighbor
sharing the first coordinate and an `S`-neighbor sharing the second. -/
def doubleBoundary {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (W : Finset (α × β)) : Finset (α × β) :=
  W.filter fun w => w ∉ S ∧ (∃ u ∈ S, u.1 = w.1) ∧ ∃ v ∈ S, v.2 = w.2

/-- `L_q ≤ P b - R`: the double boundary lies in `(π₁ S × π₂ S) \ S`. -/
theorem lq_le_Pb_sub_R {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S W : Finset (α × β)) :
    (doubleBoundary S W).card + S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card := by
  have hsub : doubleBoundary S W ⊆ (S.image Prod.fst ×ˢ S.image Prod.snd) \ S := by
    intro w hw
    simp only [doubleBoundary, Finset.mem_filter] at hw
    obtain ⟨-, hn, ⟨u, hu, hu1⟩, ⟨v, hv, hv2⟩⟩ := hw
    simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_image]
    exact ⟨⟨⟨u, hu, hu1⟩, ⟨v, hv, hv2⟩⟩, hn⟩
  have hSsub : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd := by
    intro w hw
    simp only [Finset.mem_product, Finset.mem_image]
    exact ⟨⟨w, hw, rfl⟩, ⟨w, hw, rfl⟩⟩
  calc (doubleBoundary S W).card + S.card
      ≤ ((S.image Prod.fst ×ˢ S.image Prod.snd) \ S).card + S.card :=
        Nat.add_le_add_right (Finset.card_le_card hsub) _
    _ = (S.image Prod.fst ×ˢ S.image Prod.snd).card := by
        rw [Finset.card_sdiff_add_card_eq_card hSsub]
    _ = _ := by rw [Finset.card_product]

end Arrangement.K2TelescopeBase

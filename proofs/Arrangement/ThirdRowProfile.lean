import Arrangement.ThirdRowArith
import Arrangement.ThirdRowSpread
import Arrangement.ThirdRowGrid

/-!
# The third-row profile lemma

For `m ≥ 4`, every `S ⊆ V(A(m + k, k))` (`k ≥ 2`) with `|S| = 2m + 2 + t`, `1 ≤ t ≤ m - 3`
satisfies `2e(S) ≤ 2m² + 4m + t² + 3t`.  Strong induction on `|S|`, splitting off a largest proper
slice (docs/2026-12-20-third-row.md).
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowProfile

open Finset Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
  Arrangement.ThirdRowArith Arrangement.ThirdRowSpread Arrangement.ThirdRowGrid
open scoped Classical

variable {n K : ℕ}

/-- Split at a slice: `2e(S) = 2e(A) + 2e(B) + 2 Z` with `Z` the number of `B`-to-`A` edges,
each word of `B` having at most one neighbor in `A`. -/
lemma split_slice (S A : Finset (ArrVertex n K)) (p : Fin K) (s : Fin n)
    (hA : A = S.filter fun w => w.1 p = s) :
    inner2 S = inner2 A + inner2 (S \ A) + 2 * ∑ v ∈ S \ A, (nbrs v ∩ A).card ∧
      ∀ v ∈ S \ A, (nbrs v ∩ A).card ≤ 1 := by
  have hsub : A ⊆ S := by rw [hA]; exact Finset.filter_subset _ _
  refine ⟨?_, ?_⟩
  · rw [inner2_split_eq S A hsub, sum_nbrs_swap A (S \ A)]
  · intro v hv
    obtain ⟨hvS, hvA⟩ := Finset.mem_sdiff.mp hv
    have hne : v.1 p ≠ s := fun h => hvA (by rw [hA]; exact Finset.mem_filter.mpr ⟨hvS, h⟩)
    rw [hA]
    exact card_nbrs_slice_le_one S p s v hne

/-- The integer target profile agrees with the small-set profile up to `2m + 1`. -/
lemma cast_profile (m x : ℕ) (hx : x ≤ 2 * m + 1) :
    (EdgeSmall.profile m x : ℤ) = GZ m x := by
  unfold EdgeSmall.profile GZ
  split_ifs with h1 h2 h2 <;> try omega
  · rcases Nat.eq_zero_or_pos x with rfl | hpos
    · simp
    · push_cast [Nat.cast_sub hpos]; ring
  · have e1 : ((x - m : ℕ) : ℤ) = (x : ℤ) - m := by omega
    have e2 : ((x - m - 1 : ℕ) : ℤ) = (x : ℤ) - m - 1 := by omega
    push_cast [e1, e2]
    ring

/-- A set of more than `m + 1` words has two distinct nonconstant coordinates. -/
lemma two_nonconst {m k : ℕ} (S : Finset (ArrVertex (m + (k + 2)) (k + 2)))
    (hS : m + 2 ≤ S.card) :
    ∃ p q : Fin (k + 2), p ≠ q ∧ (∃ x ∈ S, ∃ y ∈ S, x.1 p ≠ y.1 p) ∧
      (∃ x ∈ S, ∃ y ∈ S, x.1 q ≠ y.1 q) := by
  by_contra h
  push Not at h
  obtain ⟨w, hw⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hnc : ∃ p0 : Fin (k + 2), ∃ x ∈ S, ∃ y ∈ S, x.1 p0 ≠ y.1 p0
  · obtain ⟨p0, x0, hx0, y0, hy0, hne⟩ := hnc
    have hconst : ∀ q, q ≠ p0 → ∀ x ∈ S, ∀ y ∈ S, x.1 q = y.1 q := by
      intro q hq x hx y hy
      exact h p0 q (Ne.symm hq) ⟨x0, hx0, y0, hy0, hne⟩ x hx y hy
    have hsub : S ⊆ S.filter (fun v => ∀ r, r ≠ p0 → v.1 r = w.1 r) := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨hv, fun r hr => hconst r hr v hv w hw⟩
    have := (Finset.card_le_card hsub).trans (card_line_le S p0 w (by omega))
    omega
  · push Not at hnc
    have hsub : S ⊆ {w} := by
      intro v hv
      rw [Finset.mem_singleton]
      exact val_eq_of_agree fun r => hnc r v hv w hw
    have := Finset.card_le_card hsub
    simp at this
    omega

/-- **Third-row profile lemma.**  For `m ≥ 4` and every `R ≤ 3m - 1`, a set of `R` words of
`A(m + (k+2), k+2)` has `2e ≤ GZ m R`. -/
theorem inner2_le_GZ (m k : ℕ) (hm : 4 ≤ m) :
    ∀ R : ℕ, R ≤ 3 * m - 1 → ∀ S : Finset (ArrVertex (m + (k + 2)) (k + 2)), S.card = R →
      (inner2 S : ℤ) ≤ GZ m R := by
  intro R
  induction R using Nat.strong_induction_on with
  | _ R ih =>
  intro hR S hSR
  by_cases hsmall : R ≤ 2 * m + 1
  · have := inner2_le_profile (m := m) S (by omega)
    rw [hSR] at this
    rw [← cast_profile m R hsmall]
    exact_mod_cast this
  by_cases hbase : R = 2 * m + 2
  · have := inner2_two_lines (m := m) (by omega) S (by omega)
    subst hbase
    have hG : GZ m ((2 * m + 2 : ℕ) : ℤ) = 2 * m ^ 2 + 4 * m := by
      unfold GZ
      split_ifs <;> first | (exfalso; push_cast at *; omega) | (push_cast; ring)
    have : (inner2 S : ℤ) ≤ 2 * m * (m + 2) := by exact_mod_cast this
    rw [hG]
    nlinarith
  obtain ⟨t, rfl⟩ : ∃ t, R = 2 * m + 2 + t := ⟨R - (2 * m + 2), by omega⟩
  have ht : 1 ≤ t := by omega
  have htm : t + 3 ≤ m := by omega
  have hGR : GZ m ((2 * m + 2 + t : ℕ) : ℤ) = 2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t := by
    unfold GZ
    split_ifs <;> first | (exfalso; push_cast at *; omega) | (push_cast; ring)
  obtain ⟨p, q, hpq, hpnc, hqnc⟩ := two_nonconst S (by omega)
  obtain ⟨w, hw⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  -- the largest proper slice
  let NC : Fin (k + 2) → Prop := fun r => ∃ x ∈ S, ∃ y ∈ S, x.1 r ≠ y.1 r
  let f : Fin (k + 2) × Fin (m + (k + 2)) → ℕ := fun x => (S.filter fun v => v.1 x.1 = x.2).card
  let Fs : Finset (Fin (k + 2) × Fin (m + (k + 2))) :=
    (Finset.univ.filter NC) ×ˢ (Finset.univ : Finset (Fin (m + (k + 2))))
  have hFne : Fs.Nonempty := ⟨(p, w.1 p), by simp [Fs, NC, hpnc]⟩
  obtain ⟨⟨p0, s0⟩, hmem, hmax⟩ := Finset.exists_max_image Fs f hFne
  have hp0nc : NC p0 := by simpa [Fs] using (Finset.mem_product.mp hmem).1
  have hcap : ∀ r, NC r → ∀ s, (S.filter fun v => v.1 r = s).card ≤ f (p0, s0) := by
    intro r hr s
    exact hmax (r, s) (by simp [Fs, hr])
  set A : Finset (ArrVertex (m + (k + 2)) (k + 2)) := S.filter fun v => v.1 p0 = s0 with hAdef
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hAcard : f (p0, s0) = A.card := rfl
  -- some word of `S` lies outside `A`
  have hout : ∃ v ∈ S, v ∉ A := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hp0nc
    by_cases hxA : x ∈ A
    · refine ⟨y, hy, fun hyA => hxy ?_⟩
      have h1 := (Finset.mem_filter.mp hxA).2
      have h2 := (Finset.mem_filter.mp hyA).2
      rw [h1, h2]
    · exact ⟨x, hx, hxA⟩
  have hBcard : (S \ A).card = 2 * m + 2 + t - A.card := by
    rw [Finset.card_sdiff_of_subset hAS, hSR]
  have hAlt : A.card < 2 * m + 2 + t := by
    obtain ⟨v, hv, hvA⟩ := hout
    have : v ∈ S \ A := Finset.mem_sdiff.mpr ⟨hv, hvA⟩
    have := Finset.card_pos.mpr ⟨v, this⟩
    omega
  by_cases hsp : A.card ≤ t + 2
  · -- spread regime
    obtain ⟨q', hq'ne, hq'nc⟩ : ∃ q', p0 ≠ q' ∧ NC q' := by
      by_cases h : p0 = p
      · exact ⟨q, by rw [h]; exact hpq, hqnc⟩
      · exact ⟨p, h, hpnc⟩
    have hres := inner2_le_profile_of_small_slices m t hm ht htm S hSR p0 q' hq'ne
      (fun s => (hcap p0 hp0nc s).trans (by rw [hAcard] at *; omega))
      (fun s => (hcap q' hq'nc s).trans (by rw [hAcard] at *; omega))
    rw [hGR]
    exact_mod_cast hres
  · have hat : t + 3 ≤ A.card := by omega
    obtain ⟨hsplit, hc1⟩ := split_slice S A p0 s0 hAdef
    have hZle : ∑ v ∈ S \ A, (nbrs v ∩ A).card ≤ (S \ A).card := by
      have := Finset.sum_le_card_nsmul (S \ A) (fun v => (nbrs v ∩ A).card) 1 hc1
      simpa using this
    have ihA := ih A.card hAlt (by omega) A rfl
    have ihB := ih (S \ A).card (by omega) (by omega) (S \ A) rfl
    have hbc : (((S \ A).card : ℕ) : ℤ) = 2 * (m : ℤ) + 2 + t - A.card := by omega
    have hRc : (((2 * m + 2 + t : ℕ)) : ℤ) = 2 * (m : ℤ) + 2 + (t : ℤ) := by push_cast; ring
    have hsplitZ : (inner2 S : ℤ) = inner2 A + inner2 (S \ A) +
        2 * ((∑ v ∈ S \ A, (nbrs v ∩ A).card : ℕ) : ℤ) := by exact_mod_cast hsplit
    have hZleZ : ((∑ v ∈ S \ A, (nbrs v ∩ A).card : ℕ) : ℤ) ≤ ((S \ A).card : ℤ) := by
      exact_mod_cast hZle
    by_cases ha1 : A.card = m + 1
    · by_contra hlt
      push Not at hlt
      rw [hRc] at hlt
      obtain ⟨c, hc⟩ := inner2_even S
      have hev : ∃ d : ℤ, (t : ℤ) ^ 2 + 3 * t = 2 * d := by
        obtain ⟨d, hd | hd⟩ := Nat.even_or_odd' t
        · exact ⟨2 * d ^ 2 + 3 * d, by rw [hd]; push_cast; ring⟩
        · exact ⟨2 * d ^ 2 + 5 * d + 2, by rw [hd]; push_cast; ring⟩
      obtain ⟨d, hd⟩ := hev
      have hGRz : GZ m (2 * (m : ℤ) + 2 + t) = 2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t := by
        rw [← hRc, hGR]
      rw [hGRz] at hlt
      have hcZ : (inner2 S : ℤ) = c + c := by exact_mod_cast hc
      have hge : GZ m (2 * (m : ℤ) + 2 + t) + 2 ≤ inner2 S := by
        rw [hGRz]; omega
      have hmid := deficit_mid m t (by exact_mod_cast hm) (by exact_mod_cast ht)
        (by exact_mod_cast htm)
      have hbA : (((S \ A).card : ℕ) : ℤ) = 2 * (m : ℤ) + 2 + t - (m + 1) := by
        rw [hbc, ha1]; push_cast; ring
      have hAz : ((A.card : ℕ) : ℤ) = (m : ℤ) + 1 := by rw [ha1]; push_cast; ring
      rw [hAz] at ihA
      rw [hbA] at ihB hZleZ
      -- all three bounds are tight
      have hX : (inner2 A : ℤ) = GZ m (m + 1) := by linarith
      have hY : (inner2 (S \ A) : ℤ) = GZ m (2 * (m : ℤ) + 2 + t - (m + 1)) := by linarith
      have hZeq : ((∑ v ∈ S \ A, (nbrs v ∩ A).card : ℕ) : ℤ) =
          2 * (m : ℤ) + 2 + t - (m + 1) := by linarith
      have hZeq' : ∑ v ∈ S \ A, (nbrs v ∩ A).card = (S \ A).card := by
        have : (((S \ A).card : ℕ) : ℤ) = 2 * (m : ℤ) + 2 + t - (m + 1) := hbA
        exact_mod_cast hZeq.trans this.symm
      have hall : ∀ v ∈ S \ A, (nbrs v ∩ A).card = 1 := by
        have h1 : ∑ v ∈ S \ A, (nbrs v ∩ A).card = ∑ v ∈ S \ A, 1 := by
          rw [hZeq']; simp
        exact (Finset.sum_eq_sum_iff_of_le hc1).mp h1
      have hnb : ∀ v ∈ S \ A, (nbrs v ∩ A).Nonempty := fun v hv =>
        Finset.card_pos.mp (by rw [hall v hv]; omega)
      have hGm1 : GZ m ((m : ℤ) + 1) = ((m + 1) * m : ℕ) := by
        unfold GZ
        split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
      have hAe : inner2 A = (m + 1) * m := by
        have : (inner2 A : ℤ) = ((m + 1) * m : ℕ) := hX.trans hGm1
        exact_mod_cast this
      have hbcard : (S \ A).card = m + 1 + t := by omega
      have hgrid := full_slice_grid_bound hm S A p0 s0 hAdef ha1 hAe hnb t ht (by omega) hbcard
      have hGb : GZ m (2 * (m : ℤ) + 2 + t - (m + 1)) = (m : ℤ) * (m + 1) + (t + 1) * t := by
        unfold GZ
        split_ifs <;> first | (exfalso; omega) | ring
      rw [hY, hGb] at *
      nlinarith
    · have hdef := deficit_nonneg m t A.card (by exact_mod_cast hm) (by exact_mod_cast ht)
        (by exact_mod_cast htm) (by exact_mod_cast hat) (by exact_mod_cast (by omega))
        (by exact_mod_cast ha1)
      rw [hbc] at ihB hZleZ
      rw [hRc]
      linarith

end Arrangement.ThirdRowProfile

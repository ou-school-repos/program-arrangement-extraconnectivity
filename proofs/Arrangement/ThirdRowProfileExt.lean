import Arrangement.ThirdRowProfile
import Arrangement.ThirdRowEq2

/-!
# The third-row profile at `R = 3m`

`2e(S) ≤ 3m² + 3m - 2` for `|S| = 3m`, all `k ≥ 2`, `m ≥ 4`.  The splits `a ≥ m + 1` follow the
profile lemma with the extended arithmetic; the regime `a ≤ m` is Lemma Z at cap `m` together
with parity and the impossibility of equality (`no_equality`).
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowProfileExt

open Finset Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
  Arrangement.ThirdRowArith Arrangement.ThirdRowSpread Arrangement.ThirdRowGrid
  Arrangement.ThirdRowProfile Arrangement.ThirdRowEq2
open scoped Classical

variable {n K : ℕ}

/-- Spread regime at `R = 3m`: slices of two coordinates have at most `m` words. -/
theorem spread_3m (m t : ℕ) (ht2 : t + 2 = m) (hm : 4 ≤ m)
    (S : Finset (ArrVertex n K)) (hcard : S.card = 2 * m + 2 + t) (p q : Fin K) (hpq : p ≠ q)
    (hp : ∀ s : Fin n, (S.filter fun w => w.val p = s).card ≤ t + 2)
    (hq : ∀ s : Fin n, (S.filter fun w => w.val q = s).card ≤ t + 2) (hn : n = K + m) :
    inner2 S ≤ 2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t := by
  have hR3 : S.card = 3 * m := by omega
  have hp' : ∀ s : Fin n, (S.filter fun w => w.val p = s).card ≤ m := fun s => (hp s).trans (by omega)
  have hq' : ∀ s : Fin n, (S.filter fun w => w.val q = s).card ≤ m := fun s => (hq s).trans (by omega)
  have h1 := inner2_le_slice_line S m p q hpq hp' hq'
  rw [hR3] at h1
  have hle : inner2 S ≤ 3 * m ^ 2 + 3 * m := by
    by_contra hc
    push Not at hc
    have hm0 : 0 < m := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_left hc hm0]
  have key : 2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t + 2 = 3 * m ^ 2 + 3 * m := by
    obtain rfl : m = t + 2 := ht2.symm
    ring
  obtain ⟨c, hc⟩ := inner2_even S
  obtain ⟨d, hd⟩ := Nat.even_mul_succ_self m
  have e : 3 * m ^ 2 + 3 * m = 3 * (m * (m + 1)) := by ring
  by_contra hgt
  have hE : inner2 S = 3 * m ^ 2 + 3 * m := by omega
  exact no_equality m K n hm hn S hR3 p q hpq hp' hq' hE

/-- **The profile at `R = 3m`.** -/
theorem inner2_le_GZ_3m (m k : ℕ) (hm : 4 ≤ m) : ∀ R : ℕ, R = 3 * m →
    ∀ S : Finset (ArrVertex (m + (k + 2)) (k + 2)), S.card = R → (inner2 S : ℤ) ≤ GZ m R := by
  classical
  intro R hR S hSR
  obtain ⟨t, ht2⟩ : ∃ t, t + 2 = m := ⟨m - 2, by omega⟩
  obtain rfl : R = 2 * m + 2 + t := by omega
  have ht : 1 ≤ t := by omega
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
    have hres := spread_3m m t ht2 hm S hSR p0 q' hq'ne
      (fun s => (hcap p0 hp0nc s).trans (by rw [hAcard] at *; omega))
      (fun s => (hcap q' hq'nc s).trans (by rw [hAcard] at *; omega)) (by omega)
    rw [hGR]
    exact_mod_cast hres
  · have hat : t + 3 ≤ A.card := by omega
    obtain ⟨hsplit, hc1⟩ := split_slice S A p0 s0 hAdef
    have hZle : ∑ v ∈ S \ A, (nbrs v ∩ A).card ≤ (S \ A).card := by
      have := Finset.sum_le_card_nsmul (S \ A) (fun v => (nbrs v ∩ A).card) 1 hc1
      simpa using this
    have ihA := inner2_le_GZ m k hm A.card (by omega) A rfl
    have ihB := inner2_le_GZ m k hm (S \ A).card (by omega) (S \ A) rfl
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
      have hmid := deficit_mid_ext m t (by exact_mod_cast hm) (by exact_mod_cast ht)
        (by exact_mod_cast (by omega : t + 1 ≤ m))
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
    · have hdef := deficit_nonneg_ext m t A.card (by exact_mod_cast hm) (by exact_mod_cast ht)
        (by exact_mod_cast (by omega : t + 1 ≤ m)) (by exact_mod_cast hat) (by exact_mod_cast (by omega))
        (by exact_mod_cast ha1)
      rw [hbc] at ihB hZleZ
      rw [hRc]
      linarith


end Arrangement.ThirdRowProfileExt

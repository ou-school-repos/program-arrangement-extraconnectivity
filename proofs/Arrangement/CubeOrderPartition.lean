import Arrangement.DefectRecursionBound

/-!
# The partition inequality for the recursively defined defect bound

This proves the exact algebraic partition inequality satisfied by `Fk`. It is
an important translation lemma for formalizing Lev–Rudnev Theorem 2.4, but is
not itself that theorem until `K * R - Fk K R` is identified with the actual
cube-order projection sum.
-/

namespace Arrangement

open Finset

/-- The projection-sum candidate dual to the slice-recursion defect bound. -/
def FkProjection (K R : ℕ) : ℤ := (K : ℤ) * R - Fk K R

theorem Fk_partition_score_lower {K R : ℕ} {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (hT : T.Nonempty) (a : ι → ℕ)
    (hsum : ∑ i ∈ T, a i = R) (hR : 1 ≤ R) :
    (∑ i ∈ T, Fk K (a i)) + (R - T.sup' hT a) ≤ Fk (K + 1) R := by
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image T a hT
  have hsup : T.sup' hT a = a t := by
    apply le_antisymm
    · exact Finset.sup'_le hT a hmax
    · exact Finset.le_sup' a ht
  have hMle : a t ≤ R := by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
  have hMpos : 1 ≤ a t := by
    by_contra h
    have hzero : ∀ i ∈ T, a i = 0 := by
      intro i hi
      have := hmax i hi
      omega
    have : (∑ i ∈ T, a i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact hzero i hi
    omega
  have hrestsum : (∑ i ∈ T.erase t, a i) = R - a t := by
    have h := Finset.add_sum_erase T a ht
    omega
  have hrest : (∑ i ∈ T.erase t, Fk K (a i)) ≤ Gp (Fk K) (R - a t) (a t) := by
    rw [← hrestsum]
    exact sum_le_Gp (Fk K) (Fk_zero_arg K) _ _ a (a t)
      (Finset.card_erase_of_mem ht) (fun i hi => hmax i (Finset.mem_of_mem_erase hi))
  have hsumFk : (∑ i ∈ T, Fk K (a i)) =
      Fk K (a t) + ∑ i ∈ T.erase t, Fk K (a i) := by
    simpa using (Finset.add_sum_erase T (fun i => Fk K (a i)) ht).symm
  have hmem : a t ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨hMpos, hMle⟩
  have hrec := Finset.le_sup
    (f := fun x => Fk K x + Gp (Fk K) (R - x) x + (R - x)) hmem
  rw [hsumFk, hsup]
  change _ ≤ Fb (Fk K) R
  rw [Fb]
  have hrec' : Fk K (a t) + Gp (Fk K) (R - a t) (a t) + (R - a t) ≤ Fb (Fk K) R := by
    exact hrec
  omega

theorem Fk_projection_partition_inequality {K R : ℕ} {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (hT : T.Nonempty) (a : ι → ℕ)
    (hsum : ∑ i ∈ T, a i = R) (hR : 1 ≤ R) :
    FkProjection (K + 1) R ≤
      ∑ i ∈ T, FkProjection K (a i) + ((T.sup' hT a : ℕ) : ℤ) := by
  have hscore := Fk_partition_score_lower (K := K) T hT a hsum hR
  have hsumZ : (∑ i ∈ T, (a i : ℤ)) = (R : ℤ) := by
    exact_mod_cast hsum
  have haR : ∀ i ∈ T, a i ≤ R := by
    intro i hi
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  have hmaxR : T.sup' hT a ≤ R := Finset.sup'_le hT a haR
  have hlinear : (∑ i ∈ T, (K : ℤ) * (a i : ℤ)) = (K : ℤ) * R := by
    rw [← Finset.mul_sum]
    rw [hsumZ]
  have hscoreZ :
      (∑ i ∈ T, (Fk K (a i) : ℤ)) +
          ((R - T.sup' hT a : ℕ) : ℤ) ≤ (Fk (K + 1) R : ℤ) := by
    exact_mod_cast hscore
  rw [Nat.cast_sub hmaxR] at hscoreZ
  have hkR : ((K + 1 : ℕ) : ℤ) * R = (K : ℤ) * R + R := by
    push_cast
    ring
  unfold FkProjection
  rw [Finset.sum_sub_distrib, hlinear, hkR]
  omega

end Arrangement

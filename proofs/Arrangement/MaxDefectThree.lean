import Arrangement.SliceStacking

/-!
# `K = 3` attainment

`Fk 3 R` is the true maximum defect in `A(n,3)`: stacking the nested square-shell sets
(`shellSet n a`) along an optimal partition realizes the slice recursion.
-/

namespace Arrangement

open Finset Classical

theorem attain_three {n R : ℕ} (hR : 1 ≤ R) (hn : 3 * R + 1 ≤ n) :
    ∃ S : Finset (ArrVertex n 3), S.card = R ∧ Claims.PaperLevel.defect S = Fk 3 R := by
  let Qfam : ℕ → Finset (ArrVertex n 2) :=
    fun a => if h : 2 * a + 2 ≤ n then shellSet n a h else ∅
  refine attain_succ (k := 2) (A := R) Qfam ?_ ?_ ?_ (2 * R + 1) ?_ hR le_rfl (by omega)
  · intro a ha
    simp only [Qfam, dite_eq_left (show 2 * a + 2 ≤ n by omega)]
    exact card_shellSet n a _
  · intro a ha
    simp only [Qfam, dite_eq_left (show 2 * a + 2 ≤ n by omega)]
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0
      have := card_shellSet n 0 (by omega)
      have hemp : shellSet n 0 (by omega) = ∅ := Finset.card_eq_zero.mp this
      rw [hemp]
      unfold Claims.PaperLevel.defect
      simp [Fk_zero_arg]
    · exact defect_shellSet hpos _
  · intro a a' has' ha'
    simp only [Qfam, dite_eq_left (show 2 * a + 2 ≤ n by omega),
      dite_eq_left (show 2 * a' + 2 ≤ n by omega)]
    intro v hv
    obtain ⟨j, hj, h0, h1⟩ := mem_shellSet.mp hv
    exact mem_shellSet.mpr ⟨j, by omega, h0, h1⟩
  · intro a ha w hw i
    simp only [Qfam, dite_eq_left (show 2 * a + 2 ≤ n by omega)] at hw
    obtain ⟨j, hj, h0, h1⟩ := mem_shellSet.mp hw
    have := psi_lt hj
    fin_cases i
    · simp; omega
    · simp; omega

end Arrangement

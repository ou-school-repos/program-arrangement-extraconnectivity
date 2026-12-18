import Arrangement.LevRudnevLemma

/-!
# Box identities: `σ_{d+1}` of `s·I` and `(s+1)·I` for a closed size `I` of dimension `d`
-/

namespace Arrangement

/-- `σ_d` of the closed size `(s+1)^j s^(d-j)` is the box sum. -/
lemma sigma_closed_box {d s j : ℕ} (hd : 1 ≤ d) (hj : j < d) (hs : 1 ≤ s) :
    sigma d (chainSize d (d * s + j)) = boxSigma d s j := by
  rw [sigma_closed (by omega) (by nlinarith), bsig_eq (by omega) hj]

lemma box_cap_s {d s j : ℕ} (hd : 1 ≤ d) (hj : j < d) (hs : 1 ≤ s) :
    sigma (d + 1) (s * chainSize d (d * s + j)) =
      chainSize d (d * s + j) + s * sigma d (chainSize d (d * s + j)) := by
  have hI : chainSize d (d * s + j) = (s + 1) ^ j * s ^ (d - j) := chainSize_eq (by omega) hj
  have hS : s * chainSize d (d * s + j) = chainSize (d + 1) ((d + 1) * s + j) := by
    rw [hI, chainSize_eq (by omega) (by omega)]
    obtain ⟨e, he⟩ : ∃ e, d - j = e + 1 := ⟨d - j - 1, by omega⟩
    rw [show d + 1 - j = e + 2 by omega, he]; ring
  rw [hS, sigma_closed_box (by omega) (by omega) hs, sigma_closed_box hd hj hs, hI]
  obtain ⟨e, he⟩ : ∃ e, d = j + e + 1 := ⟨d - j - 1, by omega⟩
  subst he
  have h1 := boxSigma_clean j e s
  have h2 := boxSigma_clean j (e + 1) s
  rw [show j + (e + 1) + 1 = j + e + 1 + 1 by ring] at h2
  rw [h2, h1, show j + e + 1 - j = e + 1 by omega]
  ring

lemma box_cap_s1 {d s j : ℕ} (hd : 1 ≤ d) (hj : j < d) (hs : 1 ≤ s) :
    sigma (d + 1) ((s + 1) * chainSize d (d * s + j)) =
      chainSize d (d * s + j) + (s + 1) * sigma d (chainSize d (d * s + j)) := by
  have hI : chainSize d (d * s + j) = (s + 1) ^ j * s ^ (d - j) := chainSize_eq (by omega) hj
  have hS : (s + 1) * chainSize d (d * s + j) = chainSize (d + 1) ((d + 1) * s + (j + 1)) := by
    rw [hI, chainSize_eq (by omega) (by omega)]
    rw [show d + 1 - (j + 1) = d - j by omega]; ring
  rw [hS, sigma_closed_box (d := d + 1) (j := j + 1) (by omega) (by omega) hs,
    sigma_closed_box hd hj hs]
  obtain ⟨e, he⟩ : ∃ e, d = j + e + 1 := ⟨d - j - 1, by omega⟩
  subst he
  have h1 := boxSigma_clean j e s
  have h2 := boxSigma_clean (j + 1) e s
  rw [show j + 1 + e + 1 = j + e + 1 + 1 by ring] at h2
  rw [h2, h1, hI, show j + e + 1 - j = e + 1 by omega]
  rcases j with _ | j'
  · simp; ring
  · simp only [Nat.add_sub_cancel]; ring

end Arrangement

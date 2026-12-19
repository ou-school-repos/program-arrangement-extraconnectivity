import Arrangement.EdgeVertexBridge
import Arrangement.RestrictedCliqueCut

/-!
# `λ^(h)(A(m+k,k))` at large slack

An `h`-restricted edge cut is described by one of its sides `C`: both `C` and
its complement keep minimum degree `h`, and the cut is `∂_E C`.
-/

set_option autoImplicit false

namespace Arrangement.LinearSlack

open Arrangement Arrangement.Incidence Finset

variable {n k : ℕ}

/-- `C` and its complement are nonempty with minimum degree at least `h`. -/
def IsRestrictedEdgeSide (h : ℕ) (C : Finset (ArrVertex n k)) : Prop :=
  C.Nonempty ∧ (Finset.univ \ C).Nonempty ∧
  (∀ x ∈ C, h ≤ (C.filter (fun z => arr_adjacent x z)).card) ∧
  (∀ x ∈ Finset.univ \ C, h ≤ ((Finset.univ \ C).filter (fun z => arr_adjacent x z)).card)

private lemma adj_symm {u v : ArrVertex n k} (h : arr_adjacent u v) : arr_adjacent v u := by
  have hsym : Finset.univ.filter (fun r => v.val r ≠ u.val r) =
      Finset.univ.filter (fun r => u.val r ≠ v.val r) :=
    Finset.filter_congr (fun _ _ => ne_comm)
  unfold arr_adjacent at h ⊢
  rw [hsym]
  exact h

private lemma card_edgeBoundary_sum (C : Finset (ArrVertex n k)) :
    (edgeBoundary C).card =
      ∑ x ∈ C, ((Finset.univ \ C).filter (fun z => arr_adjacent x z)).card := by
  unfold edgeBoundary
  simp only [Finset.card_filter, Finset.sum_product]

private lemma card_edgeBoundary_compl (C : Finset (ArrVertex n k)) :
    (edgeBoundary (Finset.univ \ C)).card = (edgeBoundary C).card := by
  unfold edgeBoundary
  rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ C)]
  refine Finset.card_bij (fun e _ => e.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
  · intro e he
    obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, adj_symm hadj⟩
  · intro e he
    obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
    exact ⟨e.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, adj_symm hadj⟩,
      Prod.swap_swap e⟩

/-- The inner and outer neighbours of `x` with respect to `C` number `k(n-k)`. -/
private lemma card_inner_add_outer (C : Finset (ArrVertex n k)) (x : ArrVertex n k)
    (hnk : k ≤ n) :
    (C.filter (fun z => arr_adjacent x z)).card +
      ((Finset.univ \ C).filter (fun z => arr_adjacent x z)).card = k * (n - k) := by
  classical
  have hall : Finset.univ.filter (fun z => arr_adjacent x z) = nbr {x} := by
    ext z
    unfold nbr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      exists_eq_left]
    constructor
    · intro hz
      refine ⟨fun h => ?_, hz⟩
      rw [h] at hz
      simp [arr_adjacent] at hz
    · exact fun hz => hz.2
  have hdisj : Disjoint (C.filter (fun z => arr_adjacent x z))
      ((Finset.univ \ C).filter (fun z => arr_adjacent x z)) :=
    Finset.disjoint_filter_filter Finset.disjoint_sdiff
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union,
    Finset.union_sdiff_of_subset (Finset.subset_univ C), hall, card_nbr_singleton x hnk]

/-- The minimum `h`-restricted edge cut of `A(m+k,k)`, `k = j+3`, has
`(h+1)(km-h)` edges. -/
theorem restricted_edge_connectivity {m : ℕ} (j h Q : ℕ)
    (hm : 10 * ((j + 3) * (h + 1)) ≤ m)
    (hQ : ∀ q : ℕ, 3 * q ^ (j + 2) ≤ 2 ^ (j + 1) * ((j + 3) * (h + 1)) ^ (j + 3) → q ≤ Q)
    (hQm : 2 * Q ≤ m) :
    IsLeast {c | ∃ C : Finset (ArrVertex (m + j + 3) (j + 3)),
        IsRestrictedEdgeSide h C ∧ (edgeBoundary C).card = c}
      ((h + 1) * ((j + 3) * m - h)) := by
  classical
  have hsub : m + j + 3 - (j + 3) = m := by omega
  have hnk : j + 3 ≤ m + j + 3 := by omega
  have hhm : h ≤ m := by
    have : h + 1 ≤ (j + 3) * (h + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hkm : 3 * m ≤ (j + 3) * m := Nat.mul_le_mul_right _ (by omega)
  have hbig : 3 * h + 2 ≤ (j + 3) * m := by
    have : h + 1 ≤ (j + 3) * (h + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  constructor
  · obtain ⟨A, hcard, hindeg, -, ⟨w, hwA, -⟩, -⟩ := restricted_clique_cut (m := m) j h hhm hbig
    have hin : ∀ x ∈ A, (A.filter (fun z => arr_adjacent x z)).card = h := by
      intro x hx
      have hsubs : A.filter (fun z => arr_adjacent x z) ⊆ A.erase x := by
        intro z hz
        obtain ⟨hzA, hadj⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_erase.mpr ⟨fun hzx => ?_, hzA⟩
        rw [hzx] at hadj
        simp [arr_adjacent] at hadj
      have hle := Finset.card_le_card hsubs
      rw [Finset.card_erase_of_mem hx] at hle
      have := hindeg x hx
      omega
    have hwc : w ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwA⟩
    refine ⟨A, ⟨Finset.card_pos.mp (by omega), ⟨w, hwc⟩, hindeg, fun x _ => ?_⟩, ?_⟩
    · have hsplit := card_inner_add_outer A x hnk
      rw [hsub] at hsplit
      have hle : (A.filter (fun z => arr_adjacent x z)).card ≤ h + 1 :=
        hcard ▸ Finset.card_filter_le _ _
      omega
    · have hout : ∀ x ∈ A,
          ((Finset.univ \ A).filter (fun z => arr_adjacent x z)).card = (j + 3) * m - h := by
        intro x hx
        have hsplit := card_inner_add_outer A x hnk
        rw [hsub, hin x hx] at hsplit
        omega
      rw [card_edgeBoundary_sum, Finset.sum_congr rfl hout, Finset.sum_const, hcard, smul_eq_mul]
  · rintro c ⟨C, ⟨hC, hD, hCdeg, hDdeg⟩, rfl⟩
    have key : ∀ S : Finset (ArrVertex (m + j + 3) (j + 3)), S.Nonempty →
        (∀ x ∈ S, h ≤ (S.filter (fun z => arr_adjacent x z)).card) →
        2 * S.card ≤ Fintype.card (ArrVertex (m + j + 3) (j + 3)) →
        (h + 1) * ((j + 3) * m - h) ≤ (edgeBoundary S).card := by
      intro S hS hSdeg hhalf
      by_contra hcon
      -- The vertex boundary is at most the edge boundary.
      have hnbr : (nbr S).card ≤ (edgeBoundary S).card := by
        refine le_trans (Finset.card_le_card (t := (edgeBoundary S).image Prod.snd) ?_)
          Finset.card_image_le
        intro z hz
        obtain ⟨hzS, u, hu, hadj⟩ := (Finset.mem_filter.mp hz).2
        refine Finset.mem_image.mpr ⟨(u, z), ?_, rfl⟩
        unfold edgeBoundary
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzS⟩⟩, hadj⟩
      set B := (j + 3) * (h + 1) with hB
      have hlt : (nbr S).card < (m + 1) * B := by
        have h1 : (h + 1) * ((j + 3) * m - h) ≤ m * B := by
          calc (h + 1) * ((j + 3) * m - h) ≤ (h + 1) * ((j + 3) * m) :=
                Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            _ = m * B := by rw [hB]; ring
        have h2 : m * B ≤ (m + 1) * B := Nat.mul_le_mul_right _ (by omega)
        omega
      have hF : 10 * (nbr S).card < (m + 1) * m := by
        calc 10 * (nbr S).card < 10 * ((m + 1) * B) := by omega
          _ = (m + 1) * (10 * B) := by ring
          _ ≤ (m + 1) * m := Nat.mul_le_mul_left _ hm
      have hcap := size_cap (m := m) (j + 1) (nbr S).card hF S hhalf le_rfl
      have hRQ : S.card ≤ Q := by
        apply hQ
        have hpow : (nbr S).card ^ (j + 3) ≤ (m + 1) ^ (j + 3) * B ^ (j + 3) := by
          rw [← mul_pow]
          exact Nat.pow_le_pow_left (Nat.le_of_lt hlt) _
        have h' : (m + 1) ^ (j + 3) * (3 * S.card ^ (j + 2)) ≤
            (m + 1) ^ (j + 3) * (2 ^ (j + 1) * B ^ (j + 3)) := by
          calc (m + 1) ^ (j + 3) * (3 * S.card ^ (j + 2))
              = 3 * (m + 1) ^ (j + 3) * S.card ^ (j + 2) := by ring
            _ ≤ 2 ^ (j + 1) * (nbr S).card ^ (j + 3) := hcap
            _ ≤ 2 ^ (j + 1) * ((m + 1) ^ (j + 3) * B ^ (j + 3)) := Nat.mul_le_mul_left _ hpow
            _ = (m + 1) ^ (j + 3) * (2 ^ (j + 1) * B ^ (j + 3)) := by ring
        exact Nat.le_of_mul_le_mul_left h' (by positivity)
      obtain ⟨x0, hx0⟩ := hS
      have hlow : h + 1 ≤ S.card := by
        have hsubs : S.filter (fun z => arr_adjacent x0 z) ⊆ S.erase x0 := by
          intro z hz
          obtain ⟨hzS, hadj⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_erase.mpr ⟨fun hzx => ?_, hzS⟩
          rw [hzx] at hadj
          simp [arr_adjacent] at hadj
        have hle := (hSdeg x0 hx0).trans (Finset.card_le_card hsubs)
        rw [Finset.card_erase_of_mem hx0] at hle
        have : 0 < S.card := Finset.card_pos.mpr ⟨x0, hx0⟩
        omega
      have hcount : S.card * ((j + 3) * m + 1 - S.card) ≤ (edgeBoundary S).card := by
        rw [card_edgeBoundary_sum, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum (fun x hx => ?_)
        have hsplit := card_inner_add_outer S x hnk
        rw [hsub] at hsplit
        have hsubs : S.filter (fun z => arr_adjacent x z) ⊆ S.erase x := by
          intro z hz
          obtain ⟨hzS, hadj⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_erase.mpr ⟨fun hzx => ?_, hzS⟩
          rw [hzx] at hadj
          simp [arr_adjacent] at hadj
        have hle := Finset.card_le_card hsubs
        rw [Finset.card_erase_of_mem hx] at hle
        have : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      apply hcon
      refine le_trans ?_ hcount
      have h1 : h ≤ (j + 3) * m := by omega
      have h2 : S.card ≤ (j + 3) * m + 1 := by omega
      have h3 : (0 : ℤ) ≤ ((S.card : ℤ) - (h + 1)) *
          ((j + 3 : ℤ) * m - S.card - h) := by
        apply mul_nonneg
        · omega
        · have : S.card + h ≤ (j + 3) * m := by omega
          zify at this
          omega
      zify [h1, h2]
      nlinarith
    have hsum : C.card + (Finset.univ \ C).card =
        Fintype.card (ArrVertex (m + j + 3) (j + 3)) := by
      rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C),
        Finset.card_univ]
    by_cases hle : C.card ≤ (Finset.univ \ C).card
    · exact key C hC hCdeg (by omega)
    · have := key (Finset.univ \ C) hD hDdeg (by omega)
      rwa [card_edgeBoundary_compl] at this

end Arrangement.LinearSlack

import Arrangement.RestrictedCliqueCut
import Arrangement.RestrictedSharpGap

/-!
# `κ^(h)(A(m+k,k))` at large slack

The lower bound of `RestrictedConnectivity` and the clique cut of
`RestrictedCliqueCut` combine into the exact minimum size of an `h`-restricted
vertex cut.
-/

set_option autoImplicit false

namespace Arrangement.LinearSlack

open Arrangement Finset

variable {n k : ℕ}

/-- `F` separates the nonempty set `A` from some other vertex, and every vertex
outside `F` keeps at least `h` neighbors outside `F`. -/
def IsRestrictedVertexCut (h : ℕ) (F : Finset (ArrVertex n k)) : Prop :=
  (∃ A : Finset (ArrVertex n k), A.Nonempty ∧ Disjoint A F ∧ nbr A ⊆ F ∧
    (Finset.univ \ (A ∪ F)).Nonempty) ∧
  ∀ v, v ∉ F → h ≤ (Finset.univ.filter (fun z => arr_adjacent v z ∧ z ∉ F)).card

private lemma adjacent_comm' {u v : ArrVertex n k} (h : arr_adjacent u v) :
    arr_adjacent v u := by
  have hsym : Finset.univ.filter (fun r => v.val r ≠ u.val r) =
      Finset.univ.filter (fun r => u.val r ≠ v.val r) :=
    Finset.filter_congr (fun _ _ => ne_comm)
  unfold arr_adjacent at h ⊢
  rw [hsym]
  exact h

/-- The minimum size of an `h`-restricted vertex cut of `A(m+k,k)`, `k = j+3`,
is `(m+1)B - k(h+1)` with `B = k + (k-1)h`. -/
theorem restricted_vertex_connectivity {m : ℕ} (j h Q : ℕ) (h2 : 2 ≤ h)
    (hm : 10 * ((j + 3) + (j + 2) * h) ≤ m)
    (hQ : ∀ q : ℕ, 3 * q ^ (j + 2) ≤ 2 ^ (j + 1) * ((j + 3) + (j + 2) * h) ^ (j + 3) → q ≤ Q)
    (hQm : Q * (4 * j + 9) ≤ m * (j + 1)) :
    IsLeast {c | ∃ F : Finset (ArrVertex (m + j + 3) (j + 3)),
        IsRestrictedVertexCut h F ∧ F.card = c}
      ((m + 1) * ((j + 3) + (j + 2) * h) - (j + 3) * (h + 1)) := by
  classical
  have hhB : 2 * h ≤ (j + 2) * h := Nat.mul_le_mul_right _ (by omega)
  constructor
  · obtain ⟨A, hcard, hindeg, hsize, ⟨w, hwA, hwN⟩, hfar⟩ :=
      restricted_clique_cut (m := m) j h (by omega)
        (by
          have : 3 * m ≤ (j + 3) * m := Nat.mul_le_mul_right _ (by omega)
          omega)
    refine ⟨nbr A, ⟨⟨A, Finset.card_pos.mp (by omega), ?_, subset_rfl, ⟨w, ?_⟩⟩, ?_⟩, by omega⟩
    · rw [Finset.disjoint_left]
      intro a ha haN
      exact (Finset.mem_filter.mp haN).2.1 ha
    · rw [Finset.mem_sdiff, Finset.mem_union, not_or]
      exact ⟨Finset.mem_univ _, hwA, hwN⟩
    · intro v hvN
      by_cases hvA : v ∈ A
      · refine (hindeg v hvA).trans (Finset.card_le_card (fun z hz => ?_))
        obtain ⟨hzA, hadj⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj,
          fun hzN => (Finset.mem_filter.mp hzN).2.1 hzA⟩
      · exact hfar v hvA hvN
  · rintro c ⟨F, ⟨⟨A, hAne, hAF, hAN, hrest⟩, hdeg⟩, rfl⟩
    -- Both `A` and the rest `D` are closed off by `F`; use the smaller one.
    have key : ∀ C : Finset (ArrVertex (m + j + 3) (j + 3)), C.Nonempty →
        Disjoint C F → nbr C ⊆ F →
        2 * C.card ≤ Fintype.card (ArrVertex (m + j + 3) (j + 3)) →
        (m + 1) * ((j + 3) + (j + 2) * h) - (j + 3) * (h + 1) ≤ F.card := by
      intro C hC hCF hCN hhalf
      have hCdeg : ∀ x ∈ C, h ≤ (C.filter (fun z => arr_adjacent x z)).card := by
        intro x hx
        refine (hdeg x (Finset.disjoint_left.mp hCF hx)).trans
          (Finset.card_le_card (fun z hz => ?_))
        obtain ⟨hadj, hzF⟩ := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨?_, hadj⟩
        by_contra hzC
        exact hzF (hCN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC, x, hx, hadj⟩))
      by_cases hnc : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ¬ arr_adjacent x y
      · have hlow := restricted_nbr_card_ge_sharp (m := m) j h Q (by omega)
          hm hQ hQm C hC hhalf hCdeg hnc
        have := Finset.card_le_card hCN
        omega
      · have hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → arr_adjacent x y := by
          intro x hx y hy hxy
          by_contra hxy'
          exact hnc ⟨x, hx, y, hy, hxy, hxy'⟩
        obtain ⟨x, hx⟩ := hC
        have hfull : C.filter (fun z => arr_adjacent x z) = C.erase x := by
          ext z
          rw [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hz, hadj⟩
            refine ⟨fun hzx => ?_, hz⟩
            rw [hzx] at hadj
            simp [arr_adjacent] at hadj
          · rintro ⟨hzx, hz⟩
            exact ⟨hz, hcl x hx z hz (Ne.symm hzx)⟩
        have hR : h + 1 ≤ C.card := by
          have := hCdeg x hx
          rw [hfull, Finset.card_erase_of_mem hx] at this
          omega
        have hU : (j + 3) + (j + 2) * (C.card - 1) ≤ sum_unique_roots C := by
          have hd := degree_root_bound C x hx
          rw [hfull, Finset.card_erase_of_mem hx] at hd
          exact hd
        have hRsub : h + (C.card - (h + 1)) = C.card - 1 := by omega
        have hUsharp : ((j + 3) + (j + 2) * h) + (j + 2) *
            (C.card - (h + 1)) ≤ sum_unique_roots C := by
          calc
            _ = (j + 3) + (j + 2) * (C.card - 1) := by rw [← hRsub]; ring
            _ ≤ sum_unique_roots C := hU
        have hid := score_identity C rfl (show j + 3 ≤ m + j + 3 by omega)
        rw [show m + j + 3 - (j + 3) = m by omega, ← card_nbr,
          cross_collisions_eq_zero_of_clique C hcl] at hid
        have hsum : (nbr C).card + (j + 3) * C.card =
            (m + 1) * sum_unique_roots C := by
          zify [sum_unique_roots_le_rk C.card C rfl] at hid ⊢
          linear_combination hid
        have hboundAdd : (m + 1) * ((j + 3) + (j + 2) * h) ≤
            (nbr C).card + (j + 3) * (h + 1) := by
          zify [sum_unique_roots_le_rk C.card C rfl] at hsum hUsharp hR ⊢
          have hmpos : (0 : ℤ) ≤ (m : ℤ) := by positivity
          have hjpos : (0 : ℤ) ≤ (j : ℤ) := by positivity
          have hkpos : (0 : ℤ) ≤ (j : ℤ) + 2 := by positivity
          have hcoef : 0 ≤ ((m : ℤ) + 1) * ((j : ℤ) + 2) - ((j : ℤ) + 3) := by
            nlinarith [hm, hjpos]
          have hgap : 0 ≤ (C.card : ℤ) - (h : ℤ) - 1 := by omega
          have hgap_eq : ((C.card - (h + 1) : ℕ) : ℤ) =
              (C.card : ℤ) - (h : ℤ) - 1 := by omega
          have hmul := mul_nonneg hcoef hgap
          have hmulU := mul_le_mul_of_nonneg_left hUsharp
            (show (0 : ℤ) ≤ (m : ℤ) + 1 by positivity)
          nlinarith
        have hbound := Nat.sub_le_iff_le_add.mpr hboundAdd
        have := Finset.card_le_card hCN
        omega
    set D := Finset.univ \ (A ∪ F) with hD
    have hmemD : ∀ d, d ∈ D ↔ d ∉ A ∧ d ∉ F := by
      intro d
      rw [hD, Finset.mem_sdiff, Finset.mem_union, not_or]
      exact and_iff_right (Finset.mem_univ _)
    have hAD : Disjoint A D :=
      Finset.disjoint_left.mpr (fun a ha haD => ((hmemD a).mp haD).1 ha)
    have hDF : Disjoint D F :=
      Finset.disjoint_left.mpr (fun d hd => ((hmemD d).mp hd).2)
    have hDN : nbr D ⊆ F := by
      intro z hz
      obtain ⟨hzD, d, hd, hadj⟩ := (Finset.mem_filter.mp hz).2
      by_contra hzF
      have hzA : z ∈ A := by
        by_contra hzA
        exact hzD ((hmemD z).mpr ⟨hzA, hzF⟩)
      obtain ⟨hdA, hdF⟩ := (hmemD d).mp hd
      exact hdF (hAN (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hdA, z, hzA, adjacent_comm' hadj⟩))
    have hsum : A.card + D.card ≤ Fintype.card (ArrVertex (m + j + 3) (j + 3)) := by
      rw [← Finset.card_union_of_disjoint hAD]
      exact Finset.card_le_univ _
    by_cases hle : A.card ≤ D.card
    · exact key A hAne hAF hAN (by omega)
    · exact key D hrest hDF hDN (by omega)

set_option maxHeartbeats 800000 in
theorem restricted_vertex_connectivity_split {m : ℕ} (j h : ℕ) (h2 : 2 ≤ h)
    (hm1' : (3 * (j + 3) - 2) * ((j + 3) * (89 * j + 210)) *
      ((j + 3) + (j + 2) * h) ≤ 32 * (j + 1) * m)
    (hm2 : (j + 3) * (5 * j * j + 46 * j + 80) *
      ((j + 3) + (j + 2) * h) ≤ 2 * m) :
    IsLeast {c | ∃ F : Finset (ArrVertex (m + j + 3) (j + 3)),
        IsRestrictedVertexCut h F ∧ F.card = c}
      ((m + 1) * ((j + 3) + (j + 2) * h) - (j + 3) * (h + 1)) := by
  classical
  have hhB : 2 * h ≤ (j + 2) * h := Nat.mul_le_mul_right _ (by omega)
  have hm10 : 10 * ((j + 3) + (j + 2) * h) ≤ m := by
    have hcoef : 20 ≤ (j + 3) * (5 * j * j + 46 * j + 80) := by
      nlinarith [sq_nonneg (j : ℤ)]
    have h20 : 20 * ((j + 3) + (j + 2) * h) ≤ 2 * m :=
      le_trans (Nat.mul_le_mul_right _ hcoef) hm2
    omega
  have hm1 : 1 ≤ m := by omega
  constructor
  · obtain ⟨A, hcard, hindeg, hsize, ⟨w, hwA, hwN⟩, hfar⟩ :=
      restricted_clique_cut (m := m) j h (by omega)
        (by
          have : 3 * m ≤ (j + 3) * m := Nat.mul_le_mul_right _ (by omega)
          omega)
    refine ⟨nbr A, ⟨⟨A, Finset.card_pos.mp (by omega), ?_, subset_rfl, ⟨w, ?_⟩⟩, ?_⟩, by omega⟩
    · rw [Finset.disjoint_left]
      intro a ha haN
      exact (Finset.mem_filter.mp haN).2.1 ha
    · rw [Finset.mem_sdiff, Finset.mem_union, not_or]
      exact ⟨Finset.mem_univ _, hwA, hwN⟩
    · intro v hvN
      by_cases hvA : v ∈ A
      · refine (hindeg v hvA).trans (Finset.card_le_card (fun z hz => ?_))
        obtain ⟨hzA, hadj⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj,
          fun hzN => (Finset.mem_filter.mp hzN).2.1 hzA⟩
      · exact hfar v hvA hvN
  · rintro c ⟨F, ⟨⟨A, hAne, hAF, hAN, hrest⟩, hdeg⟩, rfl⟩
    -- Both `A` and the rest `D` are closed off by `F`; use the smaller one.
    have key : ∀ C : Finset (ArrVertex (m + j + 3) (j + 3)), C.Nonempty →
        Disjoint C F → nbr C ⊆ F →
        2 * C.card ≤ Fintype.card (ArrVertex (m + j + 3) (j + 3)) →
        (m + 1) * ((j + 3) + (j + 2) * h) - (j + 3) * (h + 1) ≤ F.card := by
      intro C hC hCF hCN hhalf
      have hCdeg : ∀ x ∈ C, h ≤ (C.filter (fun z => arr_adjacent x z)).card := by
        intro x hx
        refine (hdeg x (Finset.disjoint_left.mp hCF hx)).trans
          (Finset.card_le_card (fun z hz => ?_))
        obtain ⟨hadj, hzF⟩ := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨?_, hadj⟩
        by_contra hzC
        exact hzF (hCN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC, x, hx, hadj⟩))
      by_cases hnc : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ¬ arr_adjacent x y
      · have hlow := restricted_nbr_card_ge_split (m := m) j h h2
          hm1' hm2 C hC hhalf hCdeg hnc
        have := Finset.card_le_card hCN
        omega
      · have hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → arr_adjacent x y := by
          intro x hx y hy hxy
          by_contra hxy'
          exact hnc ⟨x, hx, y, hy, hxy, hxy'⟩
        obtain ⟨x, hx⟩ := hC
        have hfull : C.filter (fun z => arr_adjacent x z) = C.erase x := by
          ext z
          rw [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hz, hadj⟩
            refine ⟨fun hzx => ?_, hz⟩
            rw [hzx] at hadj
            simp [arr_adjacent] at hadj
          · rintro ⟨hzx, hz⟩
            exact ⟨hz, hcl x hx z hz (Ne.symm hzx)⟩
        have hR : h + 1 ≤ C.card := by
          have := hCdeg x hx
          rw [hfull, Finset.card_erase_of_mem hx] at this
          omega
        have hU : (j + 3) + (j + 2) * (C.card - 1) ≤ sum_unique_roots C := by
          have hd := degree_root_bound C x hx
          rw [hfull, Finset.card_erase_of_mem hx] at hd
          exact hd
        have hRsub : h + (C.card - (h + 1)) = C.card - 1 := by omega
        have hUsharp : ((j + 3) + (j + 2) * h) + (j + 2) *
            (C.card - (h + 1)) ≤ sum_unique_roots C := by
          calc
            _ = (j + 3) + (j + 2) * (C.card - 1) := by rw [← hRsub]; ring
            _ ≤ sum_unique_roots C := hU
        have hid := score_identity C rfl (show j + 3 ≤ m + j + 3 by omega)
        rw [show m + j + 3 - (j + 3) = m by omega, ← card_nbr,
          cross_collisions_eq_zero_of_clique C hcl] at hid
        have hsum : (nbr C).card + (j + 3) * C.card =
            (m + 1) * sum_unique_roots C := by
          zify [sum_unique_roots_le_rk C.card C rfl] at hid ⊢
          linear_combination hid
        have hboundAdd : (m + 1) * ((j + 3) + (j + 2) * h) ≤
            (nbr C).card + (j + 3) * (h + 1) := by
          zify [sum_unique_roots_le_rk C.card C rfl] at hsum hUsharp hR ⊢
          have hmpos : (0 : ℤ) ≤ (m : ℤ) := by positivity
          have hjpos : (0 : ℤ) ≤ (j : ℤ) := by positivity
          have hkpos : (0 : ℤ) ≤ (j : ℤ) + 2 := by positivity
          have hcoef : 0 ≤ ((m : ℤ) + 1) * ((j : ℤ) + 2) - ((j : ℤ) + 3) := by
            nlinarith [hm1, hjpos]
          have hgap : 0 ≤ (C.card : ℤ) - (h : ℤ) - 1 := by omega
          have hgap_eq : ((C.card - (h + 1) : ℕ) : ℤ) =
              (C.card : ℤ) - (h : ℤ) - 1 := by omega
          have hmul := mul_nonneg hcoef hgap
          have hmulU := mul_le_mul_of_nonneg_left hUsharp
            (show (0 : ℤ) ≤ (m : ℤ) + 1 by positivity)
          nlinarith
        have hbound := Nat.sub_le_iff_le_add.mpr hboundAdd
        have := Finset.card_le_card hCN
        omega
    set D := Finset.univ \ (A ∪ F) with hD
    have hmemD : ∀ d, d ∈ D ↔ d ∉ A ∧ d ∉ F := by
      intro d
      rw [hD, Finset.mem_sdiff, Finset.mem_union, not_or]
      exact and_iff_right (Finset.mem_univ _)
    have hAD : Disjoint A D :=
      Finset.disjoint_left.mpr (fun a ha haD => ((hmemD a).mp haD).1 ha)
    have hDF : Disjoint D F :=
      Finset.disjoint_left.mpr (fun d hd => ((hmemD d).mp hd).2)
    have hDN : nbr D ⊆ F := by
      intro z hz
      obtain ⟨hzD, d, hd, hadj⟩ := (Finset.mem_filter.mp hz).2
      by_contra hzF
      have hzA : z ∈ A := by
        by_contra hzA
        exact hzD ((hmemD z).mpr ⟨hzA, hzF⟩)
      obtain ⟨hdA, hdF⟩ := (hmemD d).mp hd
      exact hdF (hAN (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hdA, z, hzA, adjacent_comm' hadj⟩))
    have hsum : A.card + D.card ≤ Fintype.card (ArrVertex (m + j + 3) (j + 3)) := by
      rw [← Finset.card_union_of_disjoint hAD]
      exact Finset.card_le_univ _
    by_cases hle : A.card ≤ D.card
    · exact key A hAne hAF hAN (by omega)
    · exact key D hrest hDF hDN (by omega)

theorem restricted_vertex_connectivity_linear {m : ℕ} (j h : ℕ) (h2 : 2 ≤ h)
    (hm : (3 * (j + 3) - 2) * Ak (j + 3) * ((j + 3) + (j + 2) * h) ≤
      2 * (j + 1) * m) :
    IsLeast {c | ∃ F : Finset (ArrVertex (m + j + 3) (j + 3)),
        IsRestrictedVertexCut h F ∧ F.card = c}
      ((m + 1) * ((j + 3) + (j + 2) * h) - (j + 3) * (h + 1)) :=
  restricted_vertex_connectivity_split j h h2 (split_of_linear hm).1 (split_of_linear hm).2

/-- The paper's statement with `m ≥ min {M_Q, M_lin}`. -/
theorem restricted_vertex_connectivity_min {m : ℕ} (j h Q : ℕ) (h2 : 2 ≤ h)
    (hQ : ∀ q : ℕ, 3 * q ^ (j + 2) ≤
      2 ^ (j + 1) * ((j + 3) + (j + 2) * h) ^ (j + 3) → q ≤ Q)
    (hm : (10 * ((j + 3) + (j + 2) * h) ≤ m ∧
        Q * (4 * j + 9) ≤ m * (j + 1)) ∨
      ((3 * (j + 3) - 2) * ((j + 3) * (89 * j + 210)) *
          ((j + 3) + (j + 2) * h) ≤ 32 * (j + 1) * m ∧
        (j + 3) * (5 * j * j + 46 * j + 80) *
          ((j + 3) + (j + 2) * h) ≤ 2 * m)) :
    IsLeast {c | ∃ F : Finset (ArrVertex (m + j + 3) (j + 3)),
        IsRestrictedVertexCut h F ∧ F.card = c}
      ((m + 1) * ((j + 3) + (j + 2) * h) - (j + 3) * (h + 1)) := by
  rcases hm with ⟨hm10, hQm⟩ | hmLin
  · exact restricted_vertex_connectivity j h Q h2 hm10 hQ hQm
  · exact restricted_vertex_connectivity_split j h h2 hmLin.1 hmLin.2

end Arrangement.LinearSlack

import Arrangement.EdgeSmallProfile

set_option maxHeartbeats 1000000

/-!
# Pair boundary facts for the `A(9,4)` projection coupling

An adjacent pair in `A(9,4)` has at least 34 external neighbors. This is the
sharp baseline used by the pair-slice projection argument.
-/

namespace Arrangement.A105

open Finset Arrangement.EdgeConnectivity Arrangement.EdgeSmall

def externalBoundaryPair (u v : ArrVertex 9 4) : Finset (ArrVertex 9 4) :=
  univ.filter fun w => w ∉ ({u, v} : Finset (ArrVertex 9 4)) ∧
    (arr_adjacent u w ∨ arr_adjacent v w)

private lemma common_nbrs_adjacent_le_four
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v) :
    (nbrs u ∩ nbrs v).card ≤ 4 := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp huv
  have hpMem : p ∈ (univ.filter fun r : Fin 4 => u.val r ≠ v.val r) := by
    rw [hp]
    simp
  have hpNe : u.val p ≠ v.val p := (mem_filter.mp hpMem).2
  have agreeUV : ∀ r : Fin 4, r ≠ p → u.val r = v.val r := by
    intro r hr
    by_contra hne
    have hmem : r ∈ (univ.filter fun t : Fin 4 => u.val t ≠ v.val t) := by
      simp [hne]
    rw [hp] at hmem
    exact hr (Finset.mem_singleton.mp hmem)
  let line : Finset (ArrVertex 9 4) :=
    univ.filter fun w => ∀ r : Fin 4, r ≠ p → w.val r = u.val r
  have huLine : u ∈ line := by simp [line]
  have hvLine : v ∈ line := by
    simp only [line, mem_filter, mem_univ, true_and]
    intro r hr
    exact (agreeUV r hr).symm
  have huNeV : u ≠ v := by
    intro h
    subst v
    exact (arr_adjacent_irrefl u) huv
  have hlineCard : line.card ≤ 6 := by
    have h := EdgeSmall.card_line_le (T := univ) p u (by omega)
    simpa [line] using h
  have hcommonSub : nbrs u ∩ nbrs v ⊆ (line.erase u).erase v := by
    intro w hw
    have hwu : arr_adjacent u w := EdgeSmall.mem_nbrs.mp (mem_inter.mp hw).1
    have hwv : arr_adjacent v w := EdgeSmall.mem_nbrs.mp (mem_inter.mp hw).2
    have hwLine : w ∈ line := by
      simp only [line, mem_filter, mem_univ, true_and]
      intro r hr
      by_contra hne
      have hne' : u.val r ≠ w.val r := by
        intro h
        apply hne
        exact h.symm
      have hdif : r ∈ (univ.filter fun t : Fin 4 => u.val t ≠ w.val t) := by
        simp [hne']
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hwu
      have hqMem : q ∈ (univ.filter fun t : Fin 4 => u.val t ≠ w.val t) := by
        rw [hq]
        simp
      have hqeq : q = r := by
        rw [hq] at hdif
        exact (mem_singleton.mp hdif).symm
      have hpq : p ≠ q := by
        intro hpq
        apply hr
        exact hpq.symm ▸ hqeq.symm
      have wAtP : w.val p = u.val p := by
        have hqne : u.val q ≠ w.val q := (mem_filter.mp hqMem).2
        have hag := agree_of_adj_of_ne hwu (p := q) hqne p hpq
        exact hag.symm
      have vAtR : v.val r = u.val r := (agreeUV r hr).symm
      have diffP : w.val p ≠ v.val p := by
        rw [wAtP]
        exact hpNe
      have diffR : w.val r ≠ v.val r := by
        rw [vAtR]
        exact hne
      have twoDiff : ({p, r} : Finset (Fin 4)) ⊆
          univ.filter fun t : Fin 4 => w.val t ≠ v.val t := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with h | h
        · subst t
          simp [diffP]
        · subst t
          simp [diffR]
      have hcardTwo := card_le_card twoDiff
      have hAdjCard : (univ.filter fun t : Fin 4 => w.val t ≠ v.val t).card = 1 :=
        arr_adjacent_symm hwv
      rw [hAdjCard] at hcardTwo
      have hpr : p ≠ r := by
        intro h
        exact hr h.symm
      simp [hpr] at hcardTwo
    have hwNeU : w ≠ u := by
      intro h
      subst w
      exact (arr_adjacent_irrefl u) hwu
    have hwNeV : w ≠ v := by
      intro h
      subst w
      exact (arr_adjacent_irrefl v) hwv
    rw [mem_erase, mem_erase]
    exact ⟨hwNeV, hwNeU, hwLine⟩
  have hsubCard := card_le_card hcommonSub
  have hvErase : v ∈ line.erase u := by
    rw [mem_erase]
    exact ⟨huNeV.symm, hvLine⟩
  have hlineAfter : ((line.erase u).erase v).card = line.card - 2 := by
    calc
      ((line.erase u).erase v).card = (line.erase u).card - 1 :=
        card_erase_of_mem hvErase
      _ = (line.card - 1) - 1 := by rw [card_erase_of_mem huLine]
      _ = line.card - 2 := by omega
  rw [hlineAfter] at hsubCard
  omega

theorem external_neighbors_adjacent_pair_ge_34
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v) :
    34 ≤ external_neighbors ({u, v} : Finset (ArrVertex 9 4)) := by
  let A := nbrs u
  let B := nbrs v
  let S : Finset (ArrVertex 9 4) := {u, v}
  have huB : u ∈ B := by
    simp [B, mem_nbrs, arr_adjacent_symm huv]
  have hvA : v ∈ A := by simp [A, mem_nbrs, huv]
  have hSsub : S ⊆ A ∪ B := by
    intro w hw
    simp only [S, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_union_right _ huB
    · exact mem_union_left _ hvA
  have hboundary : external_neighbors S = ((A ∪ B) \ S).card := by
    ext w
    simp [external_neighbors, S, A, B, EdgeSmall.mem_nbrs, and_or_left, and_or_right,
      or_and_left, or_and_right, or_assoc, or_left_comm, or_comm]
  rw [hboundary, card_sdiff_of_subset hSsub]
  have hunion := Finset.card_union_add_card_inter A B
  have hA : A.card = 20 := by simp [A, card_nbrs]
  have hB : B.card = 20 := by simp [B, card_nbrs]
  have hinter : (A ∩ B).card ≤ 4 := common_nbrs_adjacent_le_four u v huv
  have hSCard : S.card = 2 := by simp [S, arr_adjacent_irrefl]
  omega

/-- The portion of an adjacent pair's boundary absorbed by a pool `Q` is at
most the sum of the two endpoint degrees into `Q`, minus the pair endpoints
that lie in `Q`. This is the graph-level form of the `c_i` bookkeeping. -/
theorem pair_boundary_absorption_le
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v)
    (Q : Finset (ArrVertex 9 4)) (du dv k : ℕ)
    (hdu : (nbrs u ∩ Q).card ≤ du)
    (hdv : (nbrs v ∩ Q).card ≤ dv)
    (hpair : (({u, v} : Finset (ArrVertex 9 4)) ∩ Q).card = k) :
    ((externalBoundaryPair u v) ∩ Q).card ≤ du + dv - k := by
  classical
  let U := (nbrs u ∩ Q) ∪ (nbrs v ∩ Q)
  let E := externalBoundaryPair u v ∩ Q
  let H := ({u, v} : Finset (ArrVertex 9 4)) ∩ Q
  have hEsub : E ⊆ U := by
    intro w hw
    have hwE := (mem_inter.mp hw).1
    have hwQ := (mem_inter.mp hw).2
    have hwB := (mem_filter.mp hwE).2
    rcases hwB.2 with hadj | hadj
    · exact mem_union_left _ (mem_inter.mpr ⟨by simpa [mem_nbrs] using hadj,
        hwQ⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨by simpa [mem_nbrs] using hadj,
        hwQ⟩)
  have hHsub : H ⊆ U := by
    intro w hw
    have hwH := mem_inter.mp hw
    have hwQ := hwH.2
    simp only [mem_insert, mem_singleton] at hwH
    rcases hwH.1 with rfl | rfl
    · exact mem_union_right _ (mem_inter.mpr ⟨by
        simpa [EdgeSmall.mem_nbrs] using arr_adjacent_symm huv, hwQ⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨by
        simpa [EdgeSmall.mem_nbrs] using huv, hwQ⟩)
  have hdisj : Disjoint E H := by
    rw [disjoint_left]
    intro w hwE hwH
    have h := (mem_filter.mp (mem_inter.mp hwE).1).2
    exact h.1 (mem_inter.mp hwH).1
  have hcard : E.card + H.card ≤ U.card := by
    have hUnion := card_union_of_disjoint hdisj
    have hsub := card_le_card (union_subset_union hEsub hHsub)
    rw [hUnion] at hsub
    simpa [union_comm] using hsub
  have hU : U.card ≤ du + dv := by
    have hsum := card_union_add_card_inter (nbrs u ∩ Q) (nbrs v ∩ Q)
    have hsum' : U.card + ((nbrs u ∩ Q) ∩ (nbrs v ∩ Q)).card =
        (nbrs u ∩ Q).card + (nbrs v ∩ Q).card := by
      simpa [U] using hsum
    rw [hsum']
    omega
  dsimp [H] at hpair
  rw [hpair] at hcard
  omega


end Arrangement.A105

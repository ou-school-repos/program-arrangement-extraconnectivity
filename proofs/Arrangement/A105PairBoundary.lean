import Arrangement.EdgeSmallProfile
import Arrangement.RootedLayerShadow3
import Arrangement.RestrictedCliqueCut

/-!
# Pair boundary facts for the `A(9,4)` projection coupling

An adjacent pair in `A(9,4)` has at least 34 external neighbors. This is the
sharp baseline used by the pair-slice projection argument.
-/

namespace Arrangement.A105

open Finset Arrangement.EdgeConnectivity Arrangement.EdgeSmall

def externalBoundaryPair (u v : ArrVertex 9 4) : Finset (ArrVertex 9 4) :=
  univ.filter fun w => w ∉ ({u, v} : Finset (ArrVertex 9 4)) ∧
    ∃ x ∈ ({u, v} : Finset (ArrVertex 9 4)), arr_adjacent x w

/-- `EdgeSmall.mem_nbrs` with `n = 9`, `k = 4` fixed. Measured at `A(9,4)`:
the generic lemma used as a term costs about 38,000 heartbeats per use, and so
does `have h : v ∈ nbrs u := mem_nbrs94.mpr _` inside a tactic block; nested in
a larger term this wrapper costs about 100, and `rw [mem_nbrs94]` about 50. -/
private lemma mem_nbrs94 {u v : ArrVertex 9 4} : v ∈ nbrs u ↔ arr_adjacent u v :=
  EdgeSmall.mem_nbrs

private lemma externalBoundaryPair_mem_iff
    (u v w : ArrVertex 9 4) :
    w ∈ externalBoundaryPair u v ↔
      w ≠ u ∧ w ≠ v ∧ (arr_adjacent u w ∨ arr_adjacent v w) := by
  change w ∈ (Finset.univ.filter fun z : ArrVertex 9 4 =>
    z ∉ ({u, v} : Finset (ArrVertex 9 4)) ∧
      ∃ x ∈ ({u, v} : Finset (ArrVertex 9 4)), arr_adjacent x z) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hnot, x, hx, hxw⟩
    have hx' : x = u ∨ x = v := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
    have hwu : w ≠ u := by
      intro h
      apply hnot
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl h
    have hwv : w ≠ v := by
      intro h
      apply hnot
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr h
    rcases hx' with hxu | hxv
    · rw [hxu] at hxw
      exact ⟨hwu, hwv, Or.inl hxw⟩
    · rw [hxv] at hxw
      exact ⟨hwu, hwv, Or.inr hxw⟩
  · rintro ⟨hwu, hwv, hadj | hadj⟩
    · refine ⟨?_, ⟨u, ⟨by simp, hadj⟩⟩⟩
      intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact hwu h
      · exact hwv h
    · refine ⟨?_, ⟨v, ⟨by simp, hadj⟩⟩⟩
      intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact hwu h
      · exact hwv h

private lemma rooted_distance_triangle (u v w : ArrVertex 9 4) :
    dd u w ≤ dd u v + dd v w := by
  unfold dd
  have hsub :
      (univ.filter fun p : Fin 4 => u.val p ≠ w.val p) ⊆
        (univ.filter fun p : Fin 4 => u.val p ≠ v.val p) ∪
          (univ.filter fun p : Fin 4 => v.val p ≠ w.val p) := by
    intro p hp
    have hp' := (mem_filter.mp hp).2
    by_cases huv : u.val p ≠ v.val p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, huv⟩)
    · by_cases hvw : v.val p ≠ w.val p
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hvw⟩)
      · have huv' : u.val p = v.val p := by
          by_contra h
          exact huv h
        have hvw' : v.val p = w.val p := by
          by_contra h
          exact hvw h
        exact False.elim (hp' (huv'.trans hvw'))
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- With an adjacent pair and one endpoint as root, no external neighbor of
the pair lies in rooted distance layer three. -/
theorem external_pair_not_layer3_from_endpoint
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v)
    {w : ArrVertex 9 4} (hw : w ∈ externalBoundaryPair u v) : ¬ 3 ≤ dd u w := by
  have hw' := (mem_filter.mp hw).2
  rcases hw'.2 with ⟨x, hx, hxw⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with hxU | hxV
  · have hxw' : arr_adjacent u w := by rw [← hxU]; exact hxw
    change dd u w = 1 at hxw'
    omega
  · have hxw' : arr_adjacent v w := by rw [← hxV]; exact hxw
    have huvD : dd u v = 1 := huv
    have hvwD : dd v w = 1 := hxw'
    have htri := rooted_distance_triangle u v w
    omega

set_option maxHeartbeats 10000 in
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
    change (univ.filter (fun w : ArrVertex 9 4 =>
      ∀ r : Fin 4, r ≠ p → w.val r = u.val r)).card ≤ 6
    calc
      (univ.filter (fun w : ArrVertex 9 4 =>
        ∀ r : Fin 4, r ≠ p → w.val r = u.val r)).card
          ≤ 9 - 4 + 1 := EdgeSmall.card_line_le (T := univ) p u (by omega)
      _ = 6 := by norm_num
  have hcommonSub : nbrs u ∩ nbrs v ⊆ (line.erase u).erase v := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwuMem, hwvMem⟩
    have hwu : arr_adjacent u w := by
      change w ∈ Finset.univ.filter (fun z : ArrVertex 9 4 => arr_adjacent u z) at hwuMem
      exact (Finset.mem_filter.mp hwuMem).2
    have hwv : arr_adjacent v w := by
      change w ∈ Finset.univ.filter (fun z : ArrVertex 9 4 => arr_adjacent v z) at hwvMem
      exact (Finset.mem_filter.mp hwvMem).2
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
        have hag := agree_of_adj_of_ne hwu q hqne p hpq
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

private lemma common_nbrs_distance_two_le_two
    (u v : ArrVertex 9 4)
    (huv : dd u v = 2) :
    (nbrs u ∩ nbrs v).card ≤ 2 := by
  have hne : u ≠ v := by
    intro h
    subst v
    have hz : dd u u = 0 := by simp [dd]
    omega
  have hna : ¬ arr_adjacent u v := by
    intro hadj
    change dd u v = 1 at hadj
    omega
  have hset : nbrs u ∩ nbrs v =
      univ.filter (fun w : ArrVertex 9 4 =>
        arr_adjacent u w ∧ arr_adjacent v w) := by
    ext w
    simp [mem_nbrs]
  rw [hset]
  exact Arrangement.LinearSlack.card_common_nbrs_le u v hne hna

theorem external_neighbors_adjacent_pair_ge_34
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v) :
    34 ≤ external_neighbors ({u, v} : Finset (ArrVertex 9 4)) := by
  let A := nbrs u
  let B := nbrs v
  let S : Finset (ArrVertex 9 4) := {u, v}
  have huB : u ∈ B := by
    simp [B, mem_nbrs, arr_adjacent_symm huv]
  have hvA : v ∈ A := by simp [A, mem_nbrs, huv]
  have hboundary : external_neighbors S = (externalBoundaryPair u v).card := rfl
  have hset : externalBoundaryPair u v = (A ∪ B) \ S := by
    ext w
    simp only [externalBoundaryPair_mem_iff, A, B, S, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      EdgeSmall.mem_nbrs]
    constructor
    · rintro ⟨hwu, hwv, hadj | hadj⟩
      · exact ⟨Or.inl hadj, fun h => by
          rcases h with h | h
          · exact hwu h
          · exact hwv h⟩
      · exact ⟨Or.inr hadj, fun h => by
          rcases h with h | h
          · exact hwu h
          · exact hwv h⟩
    · rintro ⟨hadj | hadj, hnot⟩
      · exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h), Or.inl hadj⟩
      · exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h), Or.inr hadj⟩
  have hunion := Finset.card_union_add_card_inter A B
  have hA : A.card = 20 := by simp [A, card_nbrs]
  have hB : B.card = 20 := by simp [B, card_nbrs]
  have hinter : (A ∩ B).card ≤ 4 := common_nbrs_adjacent_le_four u v huv
  have huNeV : u ≠ v := by
    intro h
    have huv' : arr_adjacent u u := by
      rw [← h] at huv
      exact huv
    exact arr_adjacent_irrefl u huv'
  have hSCard : S.card = 2 := by simp [S, huNeV]
  have hdiff := Finset.card_sdiff_add_card_inter (A ∪ B) S
  have hinterS : ((A ∪ B) ∩ S).card ≤ 2 := by
    calc
      ((A ∪ B) ∩ S).card ≤ S.card := card_le_card inter_subset_right
      _ = 2 := hSCard
  rw [hboundary, hset]
  omega

/-- A distinct nonadjacent pair in `A(9,4)` has at least 38 external
neighbors. At distance two, the pair has at most two common neighbors; at
larger distance it has none. -/
theorem external_neighbors_nonadjacent_pair_ge_38
    (u v : ArrVertex 9 4) (hDistance : 2 ≤ dd u v) :
    38 ≤ external_neighbors ({u, v} : Finset (ArrVertex 9 4)) := by
  classical
  let A := nbrs u
  let B := nbrs v
  let S : Finset (ArrVertex 9 4) := {u, v}
  have hnotadj : ¬ arr_adjacent u v := by
    intro h
    change dd u v = 1 at h
    omega
  have hinter : (A ∩ B).card ≤ 2 := by
    by_cases hd : dd u v = 2
    · exact common_nbrs_distance_two_le_two u v hd
    · have hempty : nbrs u ∩ nbrs v = ∅ := by
        ext w
        constructor
        · intro hw
          rcases Finset.mem_inter.mp hw with ⟨hwuMem, hwvMem⟩
          have hwu : arr_adjacent u w := by
            change w ∈ Finset.univ.filter
              (fun z : ArrVertex 9 4 => arr_adjacent u z) at hwuMem
            exact (Finset.mem_filter.mp hwuMem).2
          have hwv : arr_adjacent w v := by
            change w ∈ Finset.univ.filter
              (fun z : ArrVertex 9 4 => arr_adjacent v z) at hwvMem
            exact arr_adjacent_symm (Finset.mem_filter.mp hwvMem).2
          have htri := rooted_distance_triangle u w v
          change dd u w = 1 at hwu
          change dd w v = 1 at hwv
          omega
        · intro hw
          simp at hw
      have hcard : (nbrs u ∩ nbrs v).card ≤ 2 := by
        rw [hempty]
        simp
      simpa [A, B] using hcard
  have hunionSub : A ∪ B ⊆ externalBoundaryPair u v := by
    refine Finset.union_subset ?_ ?_
    · intro w hwA
      have hwu : arr_adjacent u w := by
        change w ∈ Finset.univ.filter
          (fun z : ArrVertex 9 4 => arr_adjacent u z) at hwA
        exact (Finset.mem_filter.mp hwA).2
      have hnotS : w ∉ S := by
        intro hS
        simp only [S, mem_insert, mem_singleton] at hS
        rcases hS with h | h
        · subst w
          exact arr_adjacent_irrefl u hwu
        · subst w
          exact hnotadj hwu
      exact mem_filter.mpr ⟨mem_univ _, hnotS, u, by simp, hwu⟩
    · intro w hwB
      have hwv : arr_adjacent v w := by
        change w ∈ Finset.univ.filter
          (fun z : ArrVertex 9 4 => arr_adjacent v z) at hwB
        exact (Finset.mem_filter.mp hwB).2
      have hnotS : w ∉ S := by
        intro hS
        simp only [S, mem_insert, mem_singleton] at hS
        rcases hS with h | h
        · subst w
          exact hnotadj (arr_adjacent_symm hwv)
        · subst w
          exact arr_adjacent_irrefl v hwv
      exact mem_filter.mpr ⟨mem_univ _, hnotS, v, by simp, hwv⟩
  have hA : A.card = 20 := by simp [A, card_nbrs]
  have hB : B.card = 20 := by simp [B, card_nbrs]
  have hunion := Finset.card_union_add_card_inter A B
  have hCard : 38 ≤ (A ∪ B).card := by omega
  have hboundary : external_neighbors S = (externalBoundaryPair u v).card := rfl
  rw [hboundary]
  exact hCard.trans (card_le_card hunionSub)

/-- At least `36 - |P|` of an adjacent pair's external neighbors remain
outside a pool containing both endpoints. The pair endpoints themselves are
not boundary vertices, so at most `|P|-2` boundary points lie in the pool. -/
theorem external_pair_outside_pool_ge
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v)
    (P : Finset (ArrVertex 9 4))
    (hPairInPool : ({u, v} : Finset (ArrVertex 9 4)) ⊆ P) :
    36 - P.card ≤ (externalBoundaryPair u v \ P).card := by
  classical
  let S : Finset (ArrVertex 9 4) := {u, v}
  let B := externalBoundaryPair u v
  have huNeV : u ≠ v := by
    intro h
    subst v
    exact arr_adjacent_irrefl u huv
  have hPairCard : S.card = 2 := by simp [S, huNeV]
  have hBase : 34 ≤ B.card := by
    change 34 ≤ external_neighbors S
    exact external_neighbors_adjacent_pair_ge_34 u v huv
  have hDisj : Disjoint B S := by
    rw [disjoint_left]
    intro w hwB hwS
    have hnot := (externalBoundaryPair_mem_iff u v w).mp hwB
    rcases Finset.mem_insert.mp hwS with hwu | hwv
    · exact hnot.1 hwu
    · rcases Finset.mem_singleton.mp hwv with rfl
      exact hnot.2.1 rfl
  have hInsideSub : B ∩ P ⊆ P \ S := by
    intro w hw
    have hwB := (mem_inter.mp hw).1
    have hwP := (mem_inter.mp hw).2
    have hwNotS : w ∉ S := by
      intro hwS
      exact (Finset.disjoint_left.mp hDisj) hwB hwS
    exact mem_sdiff.mpr ⟨hwP, hwNotS⟩
  have hPminus : (P \ S).card = P.card - 2 := by
    rw [card_sdiff_of_subset hPairInPool, hPairCard]
  have hInside : (B ∩ P).card ≤ P.card - 2 := by
    rw [← hPminus]
    exact card_le_card hInsideSub
  have hsplit := card_sdiff_add_card_inter B P
  have hBcard : B.card = (B \ P).card + (B ∩ P).card := by omega
  have hPge : 2 ≤ P.card := by
    calc
      2 = S.card := hPairCard.symm
      _ ≤ P.card := card_le_card hPairInPool
  have hsumLower : 34 ≤ (B \ P).card + (B ∩ P).card := by
    rw [← hBcard]
    exact hBase
  change 36 - P.card ≤ (B \ P).card
  omega

/- The portion of an adjacent pair's boundary absorbed by a pool `Q` is at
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
    simp only [E, U, Finset.mem_inter, Finset.mem_union, externalBoundaryPair_mem_iff,
      EdgeSmall.mem_nbrs] at hw ⊢
    rcases hw with ⟨⟨_, _, hadj | hadj⟩, hwQ⟩
    · exact Or.inl ⟨hadj, hwQ⟩
    · exact Or.inr ⟨hadj, hwQ⟩
  have hHsub : H ⊆ U := by
    intro w hw
    simp only [H, U, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, EdgeSmall.mem_nbrs] at hw ⊢
    rcases hw with ⟨hw | hw, hwQ⟩
    · rw [hw] at hwQ ⊢
      exact Or.inr ⟨arr_adjacent_symm huv, hwQ⟩
    · rw [hw] at hwQ ⊢
      exact Or.inl ⟨huv, hwQ⟩
  have hdisj : Disjoint E H := by
    rw [disjoint_left]
    intro w hwE hwH
    have hnotPair := (externalBoundaryPair_mem_iff u v w).mp
      (mem_inter.mp hwE).1
    rcases Finset.mem_insert.mp (mem_inter.mp hwH).1 with hwu | hwv
    · exact hnotPair.1 hwu
    · exact hnotPair.2.1 (Finset.mem_singleton.mp hwv)
  have hcard : E.card + H.card ≤ U.card := by
    have hUnion := card_union_of_disjoint hdisj
    have hsub := card_le_card (union_subset_union hEsub hHsub)
    rw [hUnion] at hsub
    simpa [union_comm] using hsub
  have hU : U.card ≤ du + dv := by
    change ((nbrs u ∩ Q) ∪ (nbrs v ∩ Q)).card ≤ du + dv
    calc
      _ ≤ (nbrs u ∩ Q).card + (nbrs v ∩ Q).card := Finset.card_union_le _ _
      _ ≤ du + dv := Nat.add_le_add hdu hdv
  have hHcard : H.card = k := by simpa [H] using hpair
  rw [hHcard] at hcard
  have htotal : E.card + k ≤ du + dv := by
    calc
      E.card + k ≤ U.card := hcard
      _ ≤ du + dv := hU
  exact Nat.le_sub_of_add_le htotal

/-- Split-pool version of the absorption bound. If the projection pool lies in
`Q ∪ X`, both pair endpoints lie in the pool, and the combined endpoint
degree into `Q` is at most `2D`, then at most `2D + |X| - 2` pair-boundary
vertices can be absorbed by the pool. This is the finite-set form of the
`36 - 2 max(d,e) - x` residual estimate. -/
theorem pair_boundary_absorption_split_pool_le
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v)
    (Q X P : Finset (ArrVertex 9 4)) (D : ℕ)
    (hPool : P ⊆ Q ∪ X)
    (hPair : ({u, v} : Finset (ArrVertex 9 4)) ⊆ P)
    (hDegree : (nbrs u ∩ Q).card + (nbrs v ∩ Q).card ≤ 2 * D) :
    ((externalBoundaryPair u v) ∩ P).card ≤ 2 * D + X.card - 2 := by
  classical
  let S : Finset (ArrVertex 9 4) := {u, v}
  let B := externalBoundaryPair u v
  let E := B ∩ P
  let H := S ∩ P
  let U := (nbrs u ∩ Q) ∪ (nbrs v ∩ Q) ∪ X
  have hEsub : E ⊆ U := by
    intro w hw
    simp only [E, B, U, Finset.mem_inter, Finset.mem_union, externalBoundaryPair_mem_iff,
      EdgeSmall.mem_nbrs] at hw ⊢
    rcases hw with ⟨⟨_, _, hadj⟩, hwP⟩
    rcases Finset.mem_union.mp (hPool hwP) with hwQ | hwX
    · rcases hadj with hadj | hadj
      · exact Or.inl (Or.inl ⟨hadj, hwQ⟩)
      · exact Or.inl (Or.inr ⟨hadj, hwQ⟩)
    · exact Or.inr hwX
  have hHsub : H ⊆ U := by
    intro w hw
    simp only [H, S, U, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, EdgeSmall.mem_nbrs] at hw ⊢
    rcases hw with ⟨hwPair, hwP⟩
    rcases Finset.mem_union.mp (hPool hwP) with hwQ | hwX
    · rcases hwPair with hw | hw
      · rw [hw] at hwQ ⊢
        exact Or.inl (Or.inr ⟨arr_adjacent_symm huv, hwQ⟩)
      · rw [hw] at hwQ ⊢
        exact Or.inl (Or.inl ⟨huv, hwQ⟩)
    · exact Or.inr hwX
  have hDisj : Disjoint E H := by
    rw [disjoint_left]
    intro w hwE hwH
    have hnotPair := (externalBoundaryPair_mem_iff u v w).mp
      (mem_inter.mp hwE).1
    rcases Finset.mem_insert.mp (mem_inter.mp hwH).1 with hwu | hwv
    · exact hnotPair.1 hwu
    · exact hnotPair.2.1 (Finset.mem_singleton.mp hwv)
  have hUnionSub : E ∪ H ⊆ U := Finset.union_subset hEsub hHsub
  have hCardLower : E.card + H.card ≤ U.card := by
    have hEq := card_union_of_disjoint hDisj
    rw [← hEq]
    exact card_le_card hUnionSub
  have hU : U.card ≤ 2 * D + X.card := by
    calc
      U.card ≤ ((nbrs u ∩ Q) ∪ (nbrs v ∩ Q)).card + X.card :=
        Finset.card_union_le _ _
      _ ≤ (nbrs u ∩ Q).card + (nbrs v ∩ Q).card + X.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 2 * D + X.card := Nat.add_le_add_right hDegree _
  have huNeV : u ≠ v := by
    intro h
    subst v
    exact arr_adjacent_irrefl u huv
  have hHCard : H.card = 2 := by
    have hEq : S ∩ P = S := Finset.inter_eq_left.mpr hPair
    change (S ∩ P).card = 2
    rw [hEq]
    simp [S, huNeV]
  have hTotal : E.card + 2 ≤ 2 * D + X.card := by
    rw [hHCard] at hCardLower
    exact hCardLower.trans hU
  exact Nat.le_sub_of_add_le hTotal

/-- Degree-sum form of the root-free pair coupling. If both pair endpoints
lie in `P` and their combined degree into `P` is at most `2D+x`, then the
pair leaves at least `36-(2D+x)` boundary vertices outside `P`. -/
theorem external_pair_outside_pool_ge_of_degree_sum
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v)
    (P : Finset (ArrVertex 9 4)) (D x : ℕ)
    (hPairInPool : ({u, v} : Finset (ArrVertex 9 4)) ⊆ P)
    (hDegreeSum : (nbrs u ∩ P).card + (nbrs v ∩ P).card ≤ 2 * D + x) :
    36 - (2 * D + x) ≤ (externalBoundaryPair u v \ P).card := by
  classical
  let S : Finset (ArrVertex 9 4) := {u, v}
  let B := externalBoundaryPair u v
  have huNeV : u ≠ v := by
    intro h
    subst v
    exact arr_adjacent_irrefl u huv
  have hPairCard : S.card = 2 := by simp [S, huNeV]
  have hTotal : 34 ≤ B.card := by
    change 34 ≤ external_neighbors S
    exact external_neighbors_adjacent_pair_ge_34 u v huv
  have hPairInter : (S ∩ P).card = 2 := by
    have hEq : S ∩ P = S := Finset.inter_eq_left.mpr hPairInPool
    rw [hEq, hPairCard]
  have hAbsorb : (B ∩ P).card ≤
      (nbrs u ∩ P).card + (nbrs v ∩ P).card - 2 := by
    exact pair_boundary_absorption_le u v huv P
      (nbrs u ∩ P).card (nbrs v ∩ P).card 2 le_rfl le_rfl hPairInter
  have hSplit := card_sdiff_add_card_inter B P
  have hSplitEq : B.card = (B \ P).card + (B ∩ P).card := by omega
  let T := 2 * D + x
  have hTge : 2 ≤ T := by
    have huP : u ∈ P := hPairInPool (mem_insert_self u {v})
    have hvP : v ∈ P := hPairInPool (mem_insert_of_mem (mem_singleton_self v))
    have huNbr : u ∈ nbrs v := by rw [mem_nbrs94]; exact arr_adjacent_symm huv
    have hvNbr : v ∈ nbrs u := by rw [mem_nbrs94]; exact huv
    have huDeg : 1 ≤ (nbrs u ∩ P).card := by
      exact card_pos.mpr ⟨v, mem_inter.mpr ⟨hvNbr, hvP⟩⟩
    have hvDeg : 1 ≤ (nbrs v ∩ P).card := by
      exact card_pos.mpr ⟨u, mem_inter.mpr ⟨huNbr, huP⟩⟩
    have hMin : 2 ≤ (nbrs u ∩ P).card + (nbrs v ∩ P).card := by omega
    have hT : (nbrs u ∩ P).card + (nbrs v ∩ P).card ≤ T := by
      simpa [T] using hDegreeSum
    omega
  have hInsideT : (B ∩ P).card ≤ T - 2 := by
    have hsubT : (nbrs u ∩ P).card + (nbrs v ∩ P).card - 2 ≤ T - 2 :=
      Nat.sub_le_sub_right hDegreeSum 2
    exact hAbsorb.trans hsubT
  have hsumLower : 34 ≤ (B \ P).card + (B ∩ P).card := by
    rw [← hSplitEq]
    exact hTotal
  change 36 - T ≤ (B \ P).card
  omega

/-- The degree-capped split-pool statement used by the scalar coupling. Every
pool vertex has degree at most `d` into the main slice `Q`, or at most `e`
when it is one of the `X` exceptional pool vertices. -/
theorem external_pair_outside_pool_ge_of_split_degree_caps
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v)
    (Q X P : Finset (ArrVertex 9 4)) (d e : ℕ)
    (hPool : P ⊆ Q ∪ X)
    (hPair : ({u, v} : Finset (ArrVertex 9 4)) ⊆ P)
    (hd : ∀ z ∈ P, z ∈ Q → (nbrs z ∩ Q).card ≤ d)
    (he : ∀ z ∈ P, z ∈ X → (nbrs z ∩ Q).card ≤ e) :
    36 - (2 * max d e + X.card) ≤ (externalBoundaryPair u v \ P).card := by
  have huP : u ∈ P := hPair (by simp)
  have hvP : v ∈ P := hPair (by simp)
  have hdu : (nbrs u ∩ Q).card ≤ max d e := by
    rcases Finset.mem_union.mp (hPool huP) with huQ | huX
    · exact (hd u huP huQ).trans (Nat.le_max_left _ _)
    · exact (he u huP huX).trans (Nat.le_max_right _ _)
  have hdv : (nbrs v ∩ Q).card ≤ max d e := by
    rcases Finset.mem_union.mp (hPool hvP) with hvQ | hvX
    · exact (hd v hvP hvQ).trans (Nat.le_max_left _ _)
    · exact (he v hvP hvX).trans (Nat.le_max_right _ _)
  have hsum : (nbrs u ∩ Q).card + (nbrs v ∩ Q).card ≤ 2 * max d e := by
    omega
  let B := externalBoundaryPair u v
  have hTotal : 34 ≤ B.card := by
    change 34 ≤ external_neighbors ({u, v} : Finset (ArrVertex 9 4))
    exact external_neighbors_adjacent_pair_ge_34 u v huv
  have hAbsorb : (B ∩ P).card ≤ 2 * max d e + X.card - 2 :=
    pair_boundary_absorption_split_pool_le u v huv Q X P (max d e)
      hPool hPair hsum
  have hSplit := card_sdiff_add_card_inter B P
  have hSplitEq : B.card = (B \ P).card + (B ∩ P).card := by omega
  let T := 2 * max d e + X.card
  have hsumLower : 34 ≤ (B \ P).card + (B ∩ P).card := by
    rw [← hSplitEq]
    exact hTotal
  have huQX : u ∈ Q ∨ u ∈ X := Finset.mem_union.mp (hPool huP)
  have hvQX : v ∈ Q ∨ v ∈ X := Finset.mem_union.mp (hPool hvP)
  have huNeV : u ≠ v := by
    intro h
    subst v
    exact arr_adjacent_irrefl u huv
  have hTge : 2 ≤ T := by
    rcases huQX with huQ | huX <;> rcases hvQX with hvQ | hvX
    · have hdegU : 1 ≤ (nbrs u ∩ Q).card := by
        exact card_pos.mpr ⟨v, mem_inter.mpr
          ⟨mem_nbrs94.mpr huv, hvQ⟩⟩
      have hdPos : 1 ≤ d := hdegU.trans (hd u huP huQ)
      simp only [T]
      omega
    · have hdegV : 1 ≤ (nbrs v ∩ Q).card := by
        exact card_pos.mpr ⟨u, mem_inter.mpr
          ⟨mem_nbrs94.mpr (arr_adjacent_symm huv), huQ⟩⟩
      have hePos : 1 ≤ e := hdegV.trans (he v hvP hvX)
      simp only [T]
      omega
    · have hdegU : 1 ≤ (nbrs u ∩ Q).card := by
        exact card_pos.mpr ⟨v, mem_inter.mpr
          ⟨mem_nbrs94.mpr huv, hvQ⟩⟩
      have hePos : 1 ≤ e := hdegU.trans (he u huP huX)
      simp only [T]
      omega
    · have hUVX : ({u, v} : Finset (ArrVertex 9 4)) ⊆ X := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact huX
        · exact hvX
      have hXcard : 2 ≤ X.card := by
        have hpaircard : ({u, v} : Finset (ArrVertex 9 4)).card = 2 := by
          simp [huNeV]
        rw [← hpaircard]
        exact card_le_card hUVX
      simp only [T]
      omega
  have hAbsorbT : (B ∩ P).card ≤ T - 2 := by simpa [T] using hAbsorb
  have hLowerT : 34 ≤ (B \ P).card + (T - 2) := by omega
  change 36 - T ≤ (B \ P).card
  omega

/-- Vertices of `Q` at distance at least three from `u` avoid both pair
endpoints and every pair-boundary vertex absorbed by `Q`. This counts both
distance-three and distance-four vertices in `A(9,4)` and does not require
`u ∈ Q`. -/
theorem pair_root_layer3_cap
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v)
    (Q : Finset (ArrVertex 9 4)) (k c : ℕ)
    (hPairCard : (({u, v} : Finset (ArrVertex 9 4)) ∩ Q).card = k)
    (hBoundaryCard : ((externalBoundaryPair u v) ∩ Q).card = c) :
    (Q.filter fun w => 3 ≤ dd u w).card ≤ Q.card - (k + c) := by
  classical
  let H := ({u, v} : Finset (ArrVertex 9 4)) ∩ Q
  let C := externalBoundaryPair u v ∩ Q
  let L := Q.filter fun w => 3 ≤ dd u w
  have hHC : Disjoint H C := by
    rw [disjoint_left]
    intro w hwH hwC
    have hwPair := (mem_inter.mp hwH).1
    have hwBoundary := (mem_inter.mp hwC).1
    exact (mem_filter.mp hwBoundary).2.1 hwPair
  have hHL : Disjoint H L := by
    rw [disjoint_left]
    intro w hwH hwL
    have hwPair := (mem_inter.mp hwH).1
    simp only [mem_insert, mem_singleton] at hwPair
    have hwDist := (mem_filter.mp hwL).2
    rcases hwPair with hwU | hwV
    · have hzero : dd u w = 0 := by rw [hwU]; simp [dd]
      omega
    · have hone : dd u w = 1 := by rw [hwV]; exact huv
      omega
  have hCL : Disjoint C L := by
    rw [disjoint_left]
    intro w hwC hwL
    have hwBoundary := (mem_inter.mp hwC).1
    have hnot3 := external_pair_not_layer3_from_endpoint u v huv hwBoundary
    exact hnot3 (mem_filter.mp hwL).2
  have hUnionL : Disjoint (H ∪ C) L := by
    rw [disjoint_left]
    intro w hwUnion hwL
    rcases mem_union.mp hwUnion with hwH | hwC
    · exact (Finset.disjoint_left.mp hHL) hwH hwL
    · exact (Finset.disjoint_left.mp hCL) hwC hwL
  have hSub : H ∪ C ∪ L ⊆ Q := by
    intro w hw
    rcases mem_union.mp hw with hwHC | hwL
    · rcases mem_union.mp hwHC with hwH | hwC
      · exact (mem_inter.mp hwH).2
      · exact (mem_inter.mp hwC).2
    · exact (mem_filter.mp hwL).1
  have hCard : H.card + C.card + L.card ≤ Q.card := by
    have hHCcard : (H ∪ C).card = H.card + C.card :=
      card_union_of_disjoint hHC
    have hAllCard : (H ∪ C ∪ L).card = (H ∪ C).card + L.card :=
      card_union_of_disjoint hUnionL
    rw [hHCcard] at hAllCard
    rw [← hAllCard]
    exact card_le_card hSub
  rw [hPairCard, hBoundaryCard] at hCard
  change L.card ≤ Q.card - (k + c)
  exact Nat.le_sub_of_add_le (by omega)

end Arrangement.A105

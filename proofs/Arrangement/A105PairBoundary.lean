import Arrangement.EdgeSmallProfile
import Arrangement.RootedLayerShadow3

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

set_option maxHeartbeats 10000000 in
private lemma common_nbrs_distance_two_le_two
    (u v : ArrVertex 9 4)
    (huv : dd u v = 2) :
    (nbrs u ∩ nbrs v).card ≤ 2 := by
  classical
  let D : Finset (Fin 4) := univ.filter fun p => u.val p ≠ v.val p
  have hDcard : D.card = 2 := by simpa [D, dd] using huv
  let C : Finset (ArrVertex 9 4) := nbrs u ∩ nbrs v
  let coord : ArrVertex 9 4 → Fin 4 := fun w =>
    if hw : w ∈ nbrs u then
      Classical.choose (Finset.card_eq_one.mp (EdgeSmall.mem_nbrs.mp hw))
    else 0
  have hCoordEq (w : ArrVertex 9 4) (hw : w ∈ nbrs u) :
      univ.filter (fun r : Fin 4 => u.val r ≠ w.val r) = {coord w} := by
    have hs := Classical.choose_spec
      (Finset.card_eq_one.mp (EdgeSmall.mem_nbrs.mp hw))
    simpa [coord, hw] using hs
  have hCoordD (w : ArrVertex 9 4) (hw : w ∈ C) : coord w ∈ D := by
    have hwU : w ∈ nbrs u := (mem_inter.mp hw).1
    have hwV : w ∈ nbrs v := (mem_inter.mp hw).2
    have hwArrU : arr_adjacent u w := EdgeSmall.mem_nbrs.mp hwU
    have hwArrV : arr_adjacent w v :=
      arr_adjacent_symm (EdgeSmall.mem_nbrs.mp hwV)
    have hsetU := hCoordEq w hwU
    have hcDiffU : u.val (coord w) ≠ w.val (coord w) := by
      have : coord w ∈ univ.filter (fun r : Fin 4 => u.val r ≠ w.val r) := by
        rw [hsetU]; simp
      exact (mem_filter.mp this).2
    have hsetV : univ.filter (fun r : Fin 4 => w.val r ≠ v.val r) =
        {Classical.choose (Finset.card_eq_one.mp hwArrV)} :=
      Classical.choose_spec (Finset.card_eq_one.mp hwArrV)
    have hVcard : (univ.filter (fun r : Fin 4 => w.val r ≠ v.val r)).card = 1 := hwArrV
    by_contra hnotD
    have hEq : u.val (coord w) = v.val (coord w) := by
      by_contra hne; exact hnotD (mem_filter.mpr ⟨mem_univ _, hne⟩)
    have hcDiffV : w.val (coord w) ≠ v.val (coord w) := by
      intro heq
      exact hcDiffU (hEq.trans heq.symm)
    have hnotsub : ¬ D ⊆ ({coord w} : Finset (Fin 4)) := by
      intro hsub
      have hle := card_le_card hsub
      rw [hDcard, card_singleton] at hle
      omega
    obtain ⟨p, hpD, hpNot⟩ := Finset.not_subset.mp hnotsub
    have hpc : p ≠ coord w := by
      intro hpc; subst p; exact hpNot (by simp)
    have hwpU : w.val p = u.val p := by
      by_contra hne
      have hmem : p ∈ univ.filter (fun r : Fin 4 => u.val r ≠ w.val r) :=
        mem_filter.mpr ⟨mem_univ _, fun heq => hne heq.symm⟩
      rw [hsetU] at hmem
      exact hpc (mem_singleton.mp hmem)
    have hpDiff : u.val p ≠ v.val p := (mem_filter.mp hpD).2
    have hpDiffV : w.val p ≠ v.val p := by rw [hwpU]; exact hpDiff
    have hsub : ({coord w, p} : Finset (Fin 4)) ⊆
        univ.filter (fun r : Fin 4 => w.val r ≠ v.val r) := by
      intro r hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hcDiffV⟩
      · exact mem_filter.mpr ⟨mem_univ _, hpDiffV⟩
    have hge := card_le_card hsub
    rw [Finset.card_pair (Ne.symm hpc)] at hge
    rw [hVcard] at hge
    omega
  have hinj : Set.InjOn coord (↑C) := by
    intro x hx y hy hxy
    have hxC : x ∈ nbrs u ∩ nbrs v := hx
    have hyC : y ∈ nbrs u ∩ nbrs v := hy
    have hxU : x ∈ nbrs u := (mem_inter.mp hxC).1
    have hxV : x ∈ nbrs v := (mem_inter.mp hxC).2
    have hyU : y ∈ nbrs u := (mem_inter.mp hyC).1
    have hyV : y ∈ nbrs v := (mem_inter.mp hyC).2
    let c : Fin 4 := coord x
    have hcdef : c = coord x := rfl
    have hcd : coord y = c := hxy.symm
    have hcD : c ∈ D := hCoordD x hxC
    have hcDiff : u.val c ≠ v.val c := (mem_filter.mp hcD).2
    have hxSet := hCoordEq x hxU
    have hySet := hCoordEq y hyU
    have hxcU : u.val c ≠ x.val c := by
      have : c ∈ univ.filter (fun r : Fin 4 => u.val r ≠ x.val r) := by
        rw [hxSet]; simp [hcdef]
      exact (mem_filter.mp this).2
    have hycU : u.val c ≠ y.val c := by
      have : c ∈ univ.filter (fun r : Fin 4 => u.val r ≠ y.val r) := by
        rw [hySet, hcd]; simp
      exact (mem_filter.mp this).2
    have hxAgree (r : Fin 4) (hr : r ≠ c) : x.val r = u.val r := by
      by_contra hne
      have hmem : r ∈ univ.filter (fun t : Fin 4 => u.val t ≠ x.val t) :=
        mem_filter.mpr ⟨mem_univ _, fun heq => hne heq.symm⟩
      rw [hxSet] at hmem
      exact hr (mem_singleton.mp hmem)
    have hyAgree (r : Fin 4) (hr : r ≠ c) : y.val r = u.val r := by
      by_contra hne
      have hmem : r ∈ univ.filter (fun t : Fin 4 => u.val t ≠ y.val t) :=
        mem_filter.mpr ⟨mem_univ _, fun heq => hne heq.symm⟩
      rw [hySet, hcd] at hmem
      exact hr (mem_singleton.mp hmem)
    have hxcV : x.val c = v.val c := by
      by_contra hneV
      have hxArrV : arr_adjacent x v :=
        arr_adjacent_symm (EdgeSmall.mem_nbrs.mp hxV)
      have hVcard : (univ.filter (fun r : Fin 4 => x.val r ≠ v.val r)).card = 1 := hxArrV
      have hpos : 0 < (D.erase c).card := by
        rw [card_erase_of_mem hcD, hDcard]; omega
      obtain ⟨p, hpE⟩ := card_pos.mp hpos
      have hpD : p ∈ D := (mem_erase.mp hpE).2
      have hpc : p ≠ c := (mem_erase.mp hpE).1
      have hpDiff : u.val p ≠ v.val p := (mem_filter.mp hpD).2
      have hpX : x.val p ≠ v.val p := by
        rw [hxAgree p hpc]; exact hpDiff
      have hsub : ({c, p} : Finset (Fin 4)) ⊆
          univ.filter (fun r : Fin 4 => x.val r ≠ v.val r) := by
        intro r hr
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hneV⟩
        · exact mem_filter.mpr ⟨mem_univ _, hpX⟩
      have hge := card_le_card hsub
      rw [Finset.card_pair (Ne.symm hpc)] at hge
      rw [hVcard] at hge
      omega
    have hycV : y.val c = v.val c := by
      by_contra hneV
      have hyArrV : arr_adjacent y v :=
        arr_adjacent_symm (EdgeSmall.mem_nbrs.mp hyV)
      have hVcard : (univ.filter (fun r : Fin 4 => y.val r ≠ v.val r)).card = 1 := hyArrV
      have hpos : 0 < (D.erase c).card := by
        rw [card_erase_of_mem hcD, hDcard]; omega
      obtain ⟨p, hpE⟩ := card_pos.mp hpos
      have hpD : p ∈ D := (mem_erase.mp hpE).2
      have hpc : p ≠ c := (mem_erase.mp hpE).1
      have hpDiff : u.val p ≠ v.val p := (mem_filter.mp hpD).2
      have hpY : y.val p ≠ v.val p := by
        rw [hyAgree p hpc]; exact hpDiff
      have hsub : ({c, p} : Finset (Fin 4)) ⊆
          univ.filter (fun r : Fin 4 => y.val r ≠ v.val r) := by
        intro r hr
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hneV⟩
        · exact mem_filter.mpr ⟨mem_univ _, hpY⟩
      have hge := card_le_card hsub
      rw [Finset.card_pair (Ne.symm hpc)] at hge
      rw [hVcard] at hge
      omega
    apply Subtype.ext
    funext r
    by_cases hrc : r = c
    · subst r; exact hxcV.trans hycV.symm
    · exact (hxAgree r hrc).trans (hyAgree r hrc).symm
  calc
    C.card ≤ D.card := card_le_card_of_injOn coord (fun w hw => hCoordD w hw) hinj
    _ = 2 := hDcard

set_option maxHeartbeats 10000000 in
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
  have hboundary : external_neighbors S = (externalBoundaryPair u v).card := rfl
  have hset : externalBoundaryPair u v = (A ∪ B) \ S := by
    ext w
    constructor
    · intro hw
      have hw' := (mem_filter.mp hw).2
      rcases hw'.2 with ⟨x, hx, hxw⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_sdiff.mpr ⟨mem_union_left _ (EdgeSmall.mem_nbrs.mpr hxw), hw'.1⟩
      · exact mem_sdiff.mpr ⟨mem_union_right _ (EdgeSmall.mem_nbrs.mpr hxw), hw'.1⟩
    · intro hw
      have hw' := mem_sdiff.mp hw
      rcases Finset.mem_union.mp hw'.1 with hu | hv
      · exact mem_filter.mpr ⟨mem_univ _, ⟨hw'.2, u,
          by simp only [mem_insert, mem_singleton, true_or],
          EdgeSmall.mem_nbrs.mp hu⟩⟩
      · exact mem_filter.mpr ⟨mem_univ _, ⟨hw'.2, v,
          by simp only [mem_insert, mem_singleton, or_true],
          EdgeSmall.mem_nbrs.mp hv⟩⟩
  have hunion := Finset.card_union_add_card_inter A B
  have hA : A.card = 20 := by simp [A, card_nbrs]
  have hB : B.card = 20 := by simp [B, card_nbrs]
  have hinter : (A ∩ B).card ≤ 4 := common_nbrs_adjacent_le_four u v huv
  have huNeV : u ≠ v := by
    intro h
    subst v
    exact arr_adjacent_irrefl u huv
  have hSCard : S.card = 2 := by simp [S, huNeV]
  rw [hboundary, hset, card_sdiff_of_subset hSsub]
  omega

/-- A distinct nonadjacent pair in `A(9,4)` has at least 38 external
neighbors. At distance two, the pair has at most two common neighbors; at
larger distance it has none. -/
set_option maxHeartbeats 10000000 in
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
    · have hempty : A ∩ B = ∅ := by
        ext w
        constructor
        · intro hw
          have hwu : arr_adjacent u w := EdgeSmall.mem_nbrs.mp (mem_inter.mp hw).1
          have hwv : arr_adjacent w v :=
            arr_adjacent_symm (EdgeSmall.mem_nbrs.mp (mem_inter.mp hw).2)
          have htri := rooted_distance_triangle u w v
          change dd u w = 1 at hwu
          change dd w v = 1 at hwv
          omega
        · intro hw
          simp at hw
      simp [hempty]
  have hset : externalBoundaryPair u v = A ∪ B := by
    ext w
    constructor
    · intro hw
      have hw' := (mem_filter.mp hw).2
      rcases hw'.2 with ⟨x, hx, hxw⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hxu | hxv
      · subst x
        exact mem_union_left _ (EdgeSmall.mem_nbrs.mpr hxw)
      · subst x
        exact mem_union_right _ (EdgeSmall.mem_nbrs.mpr hxw)
    · intro hw
      rcases mem_union.mp hw with hwA | hwB
      · have hnotS : w ∉ S := by
          intro hS
          simp only [S, mem_insert, mem_singleton] at hS
          rcases hS with hwu | hwv
          · subst w
            exact arr_adjacent_irrefl u (EdgeSmall.mem_nbrs.mp hwA)
          · subst w
            exact hnotadj (EdgeSmall.mem_nbrs.mp hwA)
        exact mem_filter.mpr ⟨mem_univ _, hnotS, u, by simp,
          EdgeSmall.mem_nbrs.mp hwA⟩
      · have hnotS : w ∉ S := by
          intro hS
          simp only [S, mem_insert, mem_singleton] at hS
          rcases hS with hwu | hwv
          · subst w
            exact hnotadj (arr_adjacent_symm (EdgeSmall.mem_nbrs.mp hwB))
          · subst w
            exact arr_adjacent_irrefl v (EdgeSmall.mem_nbrs.mp hwB)
        exact mem_filter.mpr ⟨mem_univ _, hnotS, v, by simp,
          EdgeSmall.mem_nbrs.mp hwB⟩
  have hA : A.card = 20 := by simp [A, card_nbrs]
  have hB : B.card = 20 := by simp [B, card_nbrs]
  have hunion := Finset.card_union_add_card_inter A B
  have hCard : 38 ≤ (A ∪ B).card := by omega
  have hboundary : external_neighbors S = (externalBoundaryPair u v).card := rfl
  rw [hboundary, hset]
  exact hCard

/-- At least `36 - |P|` of an adjacent pair's external neighbors remain
outside a pool containing both endpoints. The pair endpoints themselves are
not boundary vertices, so at most `|P|-2` boundary points lie in the pool. -/
set_option maxHeartbeats 10000000 in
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
    have hnot := (mem_filter.mp hwB).2.1
    exact hnot hwS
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
set_option maxHeartbeats 10000000 in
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
    rcases hwB.2 with ⟨x, hx, hxw⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_union_left _ (mem_inter.mpr ⟨by simpa [mem_nbrs] using hxw,
        hwQ⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨by simpa [mem_nbrs] using hxw,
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
    have h := (mem_filter.mp (mem_inter.mp hwE).1).2.1
    exact h (mem_inter.mp hwH).1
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
    have hint : 0 ≤ ((nbrs u ∩ Q) ∩ (nbrs v ∩ Q)).card := Nat.zero_le _
    omega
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
set_option maxHeartbeats 10000000 in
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
    have hwB := (mem_inter.mp hw).1
    have hwP := (mem_inter.mp hw).2
    have ⟨z, hzPair, hzw⟩ := (mem_filter.mp hwB).2.2
    have hN : w ∈ nbrs u ∪ nbrs v := by
      simp only [mem_insert, mem_singleton] at hzPair
      rcases hzPair with rfl | rfl
      · exact mem_union_left _ (EdgeSmall.mem_nbrs.mpr hzw)
      · exact mem_union_right _ (EdgeSmall.mem_nbrs.mpr hzw)
    rcases Finset.mem_union.mp (hPool hwP) with hwQ | hwX
    · rcases Finset.mem_union.mp hN with hwu | hwv
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hwu, hwQ⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hwv, hwQ⟩))
    · exact Finset.mem_union_right _ hwX
  have hHsub : H ⊆ U := by
    intro w hw
    have hwP := (mem_inter.mp hw).2
    have hwPair := (mem_inter.mp hw).1
    rcases Finset.mem_union.mp (hPool hwP) with hwQ | hwX
    · simp only [S, mem_insert, mem_singleton] at hwPair
      rcases hwPair with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨EdgeSmall.mem_nbrs.mpr (arr_adjacent_symm huv), hwQ⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨EdgeSmall.mem_nbrs.mpr huv, hwQ⟩))
    · exact Finset.mem_union_right _ hwX
  have hDisj : Disjoint E H := by
    rw [disjoint_left]
    intro w hwE hwH
    have hnotPair := (mem_filter.mp (mem_inter.mp hwE).1).2.1
    exact hnotPair (mem_inter.mp hwH).1
  have hUnionSub : E ∪ H ⊆ U := by
    intro w hw
    rcases mem_union.mp hw with hwE | hwH
    · exact hEsub hwE
    · exact hHsub hwH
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
set_option maxHeartbeats 10000000 in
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
    have huP : u ∈ P := hPairInPool (by simp)
    have hvP : v ∈ P := hPairInPool (by simp)
    have huNbr : u ∈ nbrs v := EdgeSmall.mem_nbrs.mpr (arr_adjacent_symm huv)
    have hvNbr : v ∈ nbrs u := EdgeSmall.mem_nbrs.mpr huv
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
set_option maxHeartbeats 10000000 in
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
          ⟨EdgeSmall.mem_nbrs.mpr huv, hvQ⟩⟩
      have hdPos : 1 ≤ d := hdegU.trans (hd u huP huQ)
      simp only [T]
      omega
    · have hdegV : 1 ≤ (nbrs v ∩ Q).card := by
        exact card_pos.mpr ⟨u, mem_inter.mpr
          ⟨EdgeSmall.mem_nbrs.mpr (arr_adjacent_symm huv), huQ⟩⟩
      have hePos : 1 ≤ e := hdegV.trans (he v hvP hvX)
      simp only [T]
      omega
    · have hdegU : 1 ≤ (nbrs u ∩ Q).card := by
        exact card_pos.mpr ⟨v, mem_inter.mpr
          ⟨EdgeSmall.mem_nbrs.mpr huv, hvQ⟩⟩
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

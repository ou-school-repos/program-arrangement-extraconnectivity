import Arrangement.A83ProfileResearch
import Mathlib.Tactic

namespace Arrangement
open Finset
noncomputable section
open Classical

def phi94ext : ℕ → ℕ
  | 13 => 123
  | 17 => 135
  | 18 => 141
  | 19 => 143
  | 20 => 145
  | 21 => 144
  | 22 => 152
  | 23 => 157
  | 24 => 162
  | 25 => 163
  | 26 => 168
  | a => phi94small a

lemma phi94ext_sound : ∀ a, 0 < a → phi94ext a ≤ boundary_profile a 9 4 := by
  intro a ha
  unfold phi94ext
  split
  · exact profile_94_thirteen_ge_123
  · exact profile_94_seventeen_ge_135
  · exact profile_94_eighteen_ge_141
  · exact profile_94_nineteen_ge_143
  · exact profile_94_twenty_ge_145
  · exact profile_94_twentyone_ge_144
  · exact profile_94_twentytwo_ge_152
  · exact profile_94_twentythree_ge_157
  · exact profile_94_twentyfour_ge_162
  · exact profile_94_twentyfive_ge_163
  · exact profile_94_twentysix_ge_168
  · exact phi94small_sound a ha

theorem plainBound_improved_A10_5_le_external_neighbors
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26) :
    plainBound 9 4 26 (projectionPool S).card
      (fun s : Fin 10 => (sliceAt S s).card) phi94ext ≤ external_neighbors S :=
  plainBound_le_external_neighbors (N := 9) (K := 4) (R := 26)
    S hS rfl phi94ext (by intro a ha; exact phi94ext_sound a ha)

/-- Generic plain-recursion closure for a single sorted slice target whose
plain bound certificate is checked for all feasible projection-pool sizes. -/
lemma plain_state_target_ge_298
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26)
    (target : List ℕ) (a : ℕ)
    (hAmem : a ∈ target)
    (hpart : sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card) = target)
    (hcert : (List.range (27 - a)).all (fun i =>
      decide (298 ≤ plainBoundListFull 9 4 26 (a + i) target phi94ext)) = true) :
    298 ≤ external_neighbors S := by
  let sl : Fin 10 → ℕ := fun s => (sliceAt S s).card
  let P := (projectionPool S).card
  have hPle : P ≤ 26 := by
    dsimp only [P, projectionPool]
    exact (Finset.card_image_le (s := S) (f := projLast)).trans_eq hS
  have hPge : a ≤ P := by
    have hmemA : a ∈ sortedSliceList 9 sl := by rw [hpart]; exact hAmem
    rw [mem_sortedSliceList_iff] at hmemA
    obtain ⟨s, hs⟩ := hmemA
    dsimp only [sl, P] at hs ⊢
    have hle := Finset.card_le_card (sliceAt_subset_pool S s)
    omega
  have hmem : P - a ∈ List.range (27 - a) := by
    rw [List.mem_range]
    omega
  have hcheck := List.all_eq_true.mp hcert (P - a) hmem
  have hPsub : a + (P - a) = P := by omega
  rw [hPsub] at hcheck
  have hge : 298 ≤ plainBoundListFull 9 4 26 P target phi94ext := by
    simpa using hcheck
  have hplainEq : plainBound 9 4 26 P sl phi94ext =
      plainBoundListFull 9 4 26 P target phi94ext := by
    dsimp only [sl]
    rw [plainBound_eq_listFull, ← hpart]
    exact (plainBoundListFull_perm 9 4 26 P phi94ext
      (sortedSliceList_perm 9 (fun s : Fin 10 => (sliceAt S s).card))).symm
  have hplain := plainBound_improved_A10_5_le_external_neighbors S hS
  dsimp only [P] at hplainEq
  rw [hplainEq] at hplain
  exact hge.trans hplain

def target1313 : List ℕ := [13, 13, 0, 0, 0, 0, 0, 0, 0, 0]
def target179 : List ℕ := [17, 9, 0, 0, 0, 0, 0, 0, 0, 0]
def target188 : List ℕ := [18, 8, 0, 0, 0, 0, 0, 0, 0, 0]
def target197 : List ℕ := [19, 7, 0, 0, 0, 0, 0, 0, 0, 0]
def target206 : List ℕ := [20, 6, 0, 0, 0, 0, 0, 0, 0, 0]

lemma cert1313 : (List.range (27 - 13)).all (fun i =>
    decide (298 ≤ plainBoundListFull 9 4 26 (13 + i) target1313 phi94ext)) = true := by
  decide
lemma cert179 : (List.range (27 - 17)).all (fun i =>
    decide (298 ≤ plainBoundListFull 9 4 26 (17 + i) target179 phi94ext)) = true := by
  decide
lemma cert188 : (List.range (27 - 18)).all (fun i =>
    decide (298 ≤ plainBoundListFull 9 4 26 (18 + i) target188 phi94ext)) = true := by
  decide
lemma cert197 : (List.range (27 - 19)).all (fun i =>
    decide (298 ≤ plainBoundListFull 9 4 26 (19 + i) target197 phi94ext)) = true := by
  decide
lemma cert206 : (List.range (27 - 20)).all (fun i =>
    decide (298 ≤ plainBoundListFull 9 4 26 (20 + i) target206 phi94ext)) = true := by
  decide

theorem plain_state_13_13_ge_298
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26)
    (hpart : sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card) = target1313) :
    298 ≤ external_neighbors S := by
  apply plain_state_target_ge_298 S hS target1313 13 (by simp [target1313]) hpart
  simpa only [target1313] using cert1313

theorem plain_state_17_9_ge_298
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26)
    (hpart : sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card) = target179) :
    298 ≤ external_neighbors S := by
  apply plain_state_target_ge_298 S hS target179 17 (by simp [target179]) hpart
  simpa only [target179] using cert179

theorem plain_state_18_8_ge_298
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26)
    (hpart : sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card) = target188) :
    298 ≤ external_neighbors S := by
  apply plain_state_target_ge_298 S hS target188 18 (by simp [target188]) hpart
  simpa only [target188] using cert188

theorem plain_state_19_7_ge_298
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26)
    (hpart : sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card) = target197) :
    298 ≤ external_neighbors S := by
  apply plain_state_target_ge_298 S hS target197 19 (by simp [target197]) hpart
  simpa only [target197] using cert197

theorem plain_state_20_6_ge_298
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26)
    (hpart : sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card) = target206) :
    298 ≤ external_neighbors S := by
  apply plain_state_target_ge_298 S hS target206 20 (by simp [target206]) hpart
  simpa only [target206] using cert206


def target26 : List ℕ := [26, 0, 0, 0, 0, 0, 0, 0, 0, 0]

lemma cert26 : (List.range (27 - 26)).all (fun i =>
    decide (298 ≤ plainBoundListFull 9 4 26 (26 + i) target26 phi94ext)) = true := by
  decide

theorem plain_state_26_ge_298
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26)
    (hpart : sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card) = target26) :
    298 ≤ external_neighbors S := by
  apply plain_state_target_ge_298 S hS target26 26 (by simp [target26]) hpart
  simpa only [target26] using cert26


/-- Sorted slice targets of support size at most three whose plain bound
clears 298 for every feasible projection-pool size. -/
def closedTargets3 : List (ℕ × List ℕ) := [
  (26, [26, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (20, [20, 6, 0, 0, 0, 0, 0, 0, 0, 0]),
  (20, [20, 3, 3, 0, 0, 0, 0, 0, 0, 0]),
  (19, [19, 7, 0, 0, 0, 0, 0, 0, 0, 0]),
  (19, [19, 5, 2, 0, 0, 0, 0, 0, 0, 0]),
  (19, [19, 4, 3, 0, 0, 0, 0, 0, 0, 0]),
  (18, [18, 8, 0, 0, 0, 0, 0, 0, 0, 0]),
  (18, [18, 7, 1, 0, 0, 0, 0, 0, 0, 0]),
  (18, [18, 6, 2, 0, 0, 0, 0, 0, 0, 0]),
  (18, [18, 5, 3, 0, 0, 0, 0, 0, 0, 0]),
  (18, [18, 4, 4, 0, 0, 0, 0, 0, 0, 0]),
  (17, [17, 9, 0, 0, 0, 0, 0, 0, 0, 0]),
  (17, [17, 7, 2, 0, 0, 0, 0, 0, 0, 0]),
  (17, [17, 6, 3, 0, 0, 0, 0, 0, 0, 0]),
  (17, [17, 5, 4, 0, 0, 0, 0, 0, 0, 0]),
  (16, [16, 8, 2, 0, 0, 0, 0, 0, 0, 0]),
  (16, [16, 7, 3, 0, 0, 0, 0, 0, 0, 0]),
  (16, [16, 6, 4, 0, 0, 0, 0, 0, 0, 0]),
  (16, [16, 5, 5, 0, 0, 0, 0, 0, 0, 0]),
  (15, [15, 11, 0, 0, 0, 0, 0, 0, 0, 0]),
  (15, [15, 9, 2, 0, 0, 0, 0, 0, 0, 0]),
  (15, [15, 8, 3, 0, 0, 0, 0, 0, 0, 0]),
  (15, [15, 7, 4, 0, 0, 0, 0, 0, 0, 0]),
  (15, [15, 6, 5, 0, 0, 0, 0, 0, 0, 0]),
  (14, [14, 12, 0, 0, 0, 0, 0, 0, 0, 0]),
  (14, [14, 10, 2, 0, 0, 0, 0, 0, 0, 0]),
  (14, [14, 9, 3, 0, 0, 0, 0, 0, 0, 0]),
  (14, [14, 8, 4, 0, 0, 0, 0, 0, 0, 0]),
  (14, [14, 7, 5, 0, 0, 0, 0, 0, 0, 0]),
  (14, [14, 6, 6, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 13, 0, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 12, 1, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 11, 2, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 10, 3, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 9, 4, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 8, 5, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 7, 6, 0, 0, 0, 0, 0, 0, 0]),
  (12, [12, 12, 2, 0, 0, 0, 0, 0, 0, 0]),
  (12, [12, 11, 3, 0, 0, 0, 0, 0, 0, 0]),
  (12, [12, 10, 4, 0, 0, 0, 0, 0, 0, 0]),
  (12, [12, 9, 5, 0, 0, 0, 0, 0, 0, 0]),
  (12, [12, 8, 6, 0, 0, 0, 0, 0, 0, 0]),
  (12, [12, 7, 7, 0, 0, 0, 0, 0, 0, 0]),
  (11, [11, 11, 4, 0, 0, 0, 0, 0, 0, 0]),
  (11, [11, 10, 5, 0, 0, 0, 0, 0, 0, 0]),
  (11, [11, 9, 6, 0, 0, 0, 0, 0, 0, 0]),
  (11, [11, 8, 7, 0, 0, 0, 0, 0, 0, 0]),
  (10, [10, 10, 6, 0, 0, 0, 0, 0, 0, 0]),
  (10, [10, 9, 7, 0, 0, 0, 0, 0, 0, 0]),
  (10, [10, 8, 8, 0, 0, 0, 0, 0, 0, 0]),
  (9, [9, 9, 8, 0, 0, 0, 0, 0, 0, 0])
]

def checkClosedTargets3 : Bool :=
  closedTargets3.all fun p =>
    decide (p.1 ∈ p.2) &&
    (List.range (27 - p.1)).all fun i =>
      decide (298 ≤ plainBoundListFull 9 4 26 (p.1 + i) p.2 phi94ext)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma checkClosedTargets3_true : checkClosedTargets3 = true := by
  decide

/-- Any `A(10,5), R=26` set whose sorted slice list is one of the checked
support-at-most-three targets has at least 298 external neighbours. -/
theorem plain_state_closed3_ge_298
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26)
    (a : ℕ) (target : List ℕ) (hmt : (a, target) ∈ closedTargets3)
    (hpart : sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card) = target) :
    298 ≤ external_neighbors S := by
  have hall := List.all_eq_true.mp checkClosedTargets3_true (a, target) hmt
  have hboth : decide (a ∈ target) = true ∧
      (List.range (27 - a)).all (fun i =>
        decide (298 ≤ plainBoundListFull 9 4 26 (a + i) target phi94ext)) = true := by
    simpa using hall
  have hAmem : a ∈ target := of_decide_eq_true hboth.1
  exact plain_state_target_ge_298 S hS target a hAmem hpart hboth.2


/-- Sorted slice targets of support size at most four whose plain bound
clears 298 for every feasible projection-pool size. -/
def closedTargets4 : List (ℕ × List ℕ) := [
  (26, [26, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (20, [20, 6, 0, 0, 0, 0, 0, 0, 0, 0]),
  (20, [20, 3, 3, 0, 0, 0, 0, 0, 0, 0]),
  (19, [19, 7, 0, 0, 0, 0, 0, 0, 0, 0]),
  (19, [19, 5, 2, 0, 0, 0, 0, 0, 0, 0]),
  (19, [19, 4, 3, 0, 0, 0, 0, 0, 0, 0]),
  (18, [18, 8, 0, 0, 0, 0, 0, 0, 0, 0]),
  (18, [18, 7, 1, 0, 0, 0, 0, 0, 0, 0]),
  (18, [18, 6, 2, 0, 0, 0, 0, 0, 0, 0]),
  (18, [18, 5, 3, 0, 0, 0, 0, 0, 0, 0]),
  (18, [18, 5, 2, 1, 0, 0, 0, 0, 0, 0]),
  (18, [18, 4, 4, 0, 0, 0, 0, 0, 0, 0]),
  (18, [18, 4, 3, 1, 0, 0, 0, 0, 0, 0]),
  (18, [18, 4, 2, 2, 0, 0, 0, 0, 0, 0]),
  (18, [18, 3, 3, 2, 0, 0, 0, 0, 0, 0]),
  (17, [17, 9, 0, 0, 0, 0, 0, 0, 0, 0]),
  (17, [17, 7, 2, 0, 0, 0, 0, 0, 0, 0]),
  (17, [17, 6, 3, 0, 0, 0, 0, 0, 0, 0]),
  (17, [17, 6, 2, 1, 0, 0, 0, 0, 0, 0]),
  (17, [17, 5, 4, 0, 0, 0, 0, 0, 0, 0]),
  (17, [17, 5, 3, 1, 0, 0, 0, 0, 0, 0]),
  (17, [17, 5, 2, 2, 0, 0, 0, 0, 0, 0]),
  (17, [17, 4, 4, 1, 0, 0, 0, 0, 0, 0]),
  (17, [17, 4, 3, 2, 0, 0, 0, 0, 0, 0]),
  (17, [17, 3, 3, 3, 0, 0, 0, 0, 0, 0]),
  (16, [16, 8, 2, 0, 0, 0, 0, 0, 0, 0]),
  (16, [16, 7, 3, 0, 0, 0, 0, 0, 0, 0]),
  (16, [16, 7, 2, 1, 0, 0, 0, 0, 0, 0]),
  (16, [16, 6, 4, 0, 0, 0, 0, 0, 0, 0]),
  (16, [16, 6, 3, 1, 0, 0, 0, 0, 0, 0]),
  (16, [16, 6, 2, 2, 0, 0, 0, 0, 0, 0]),
  (16, [16, 5, 5, 0, 0, 0, 0, 0, 0, 0]),
  (16, [16, 5, 4, 1, 0, 0, 0, 0, 0, 0]),
  (16, [16, 5, 3, 2, 0, 0, 0, 0, 0, 0]),
  (16, [16, 4, 4, 2, 0, 0, 0, 0, 0, 0]),
  (16, [16, 4, 3, 3, 0, 0, 0, 0, 0, 0]),
  (15, [15, 11, 0, 0, 0, 0, 0, 0, 0, 0]),
  (15, [15, 9, 2, 0, 0, 0, 0, 0, 0, 0]),
  (15, [15, 8, 3, 0, 0, 0, 0, 0, 0, 0]),
  (15, [15, 8, 2, 1, 0, 0, 0, 0, 0, 0]),
  (15, [15, 7, 4, 0, 0, 0, 0, 0, 0, 0]),
  (15, [15, 7, 3, 1, 0, 0, 0, 0, 0, 0]),
  (15, [15, 7, 2, 2, 0, 0, 0, 0, 0, 0]),
  (15, [15, 6, 5, 0, 0, 0, 0, 0, 0, 0]),
  (15, [15, 6, 4, 1, 0, 0, 0, 0, 0, 0]),
  (15, [15, 6, 3, 2, 0, 0, 0, 0, 0, 0]),
  (15, [15, 5, 5, 1, 0, 0, 0, 0, 0, 0]),
  (15, [15, 5, 4, 2, 0, 0, 0, 0, 0, 0]),
  (15, [15, 5, 3, 3, 0, 0, 0, 0, 0, 0]),
  (15, [15, 4, 4, 3, 0, 0, 0, 0, 0, 0]),
  (14, [14, 12, 0, 0, 0, 0, 0, 0, 0, 0]),
  (14, [14, 10, 2, 0, 0, 0, 0, 0, 0, 0]),
  (14, [14, 9, 3, 0, 0, 0, 0, 0, 0, 0]),
  (14, [14, 9, 2, 1, 0, 0, 0, 0, 0, 0]),
  (14, [14, 8, 4, 0, 0, 0, 0, 0, 0, 0]),
  (14, [14, 8, 3, 1, 0, 0, 0, 0, 0, 0]),
  (14, [14, 8, 2, 2, 0, 0, 0, 0, 0, 0]),
  (14, [14, 7, 5, 0, 0, 0, 0, 0, 0, 0]),
  (14, [14, 7, 4, 1, 0, 0, 0, 0, 0, 0]),
  (14, [14, 7, 3, 2, 0, 0, 0, 0, 0, 0]),
  (14, [14, 6, 6, 0, 0, 0, 0, 0, 0, 0]),
  (14, [14, 6, 5, 1, 0, 0, 0, 0, 0, 0]),
  (14, [14, 6, 4, 2, 0, 0, 0, 0, 0, 0]),
  (14, [14, 6, 3, 3, 0, 0, 0, 0, 0, 0]),
  (14, [14, 5, 5, 2, 0, 0, 0, 0, 0, 0]),
  (14, [14, 5, 4, 3, 0, 0, 0, 0, 0, 0]),
  (14, [14, 4, 4, 4, 0, 0, 0, 0, 0, 0]),
  (13, [13, 13, 0, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 12, 1, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 11, 2, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 11, 1, 1, 0, 0, 0, 0, 0, 0]),
  (13, [13, 10, 3, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 10, 2, 1, 0, 0, 0, 0, 0, 0]),
  (13, [13, 9, 4, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 9, 3, 1, 0, 0, 0, 0, 0, 0]),
  (13, [13, 9, 2, 2, 0, 0, 0, 0, 0, 0]),
  (13, [13, 8, 5, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 8, 4, 1, 0, 0, 0, 0, 0, 0]),
  (13, [13, 8, 3, 2, 0, 0, 0, 0, 0, 0]),
  (13, [13, 7, 6, 0, 0, 0, 0, 0, 0, 0]),
  (13, [13, 7, 5, 1, 0, 0, 0, 0, 0, 0]),
  (13, [13, 7, 4, 2, 0, 0, 0, 0, 0, 0]),
  (13, [13, 7, 3, 3, 0, 0, 0, 0, 0, 0]),
  (13, [13, 6, 6, 1, 0, 0, 0, 0, 0, 0]),
  (13, [13, 6, 5, 2, 0, 0, 0, 0, 0, 0]),
  (13, [13, 6, 4, 3, 0, 0, 0, 0, 0, 0]),
  (13, [13, 5, 5, 3, 0, 0, 0, 0, 0, 0]),
  (13, [13, 5, 4, 4, 0, 0, 0, 0, 0, 0]),
  (12, [12, 12, 2, 0, 0, 0, 0, 0, 0, 0]),
  (12, [12, 11, 3, 0, 0, 0, 0, 0, 0, 0]),
  (12, [12, 11, 2, 1, 0, 0, 0, 0, 0, 0]),
  (12, [12, 10, 4, 0, 0, 0, 0, 0, 0, 0]),
  (12, [12, 10, 3, 1, 0, 0, 0, 0, 0, 0]),
  (12, [12, 10, 2, 2, 0, 0, 0, 0, 0, 0]),
  (12, [12, 9, 5, 0, 0, 0, 0, 0, 0, 0]),
  (12, [12, 9, 4, 1, 0, 0, 0, 0, 0, 0]),
  (12, [12, 9, 3, 2, 0, 0, 0, 0, 0, 0]),
  (12, [12, 8, 6, 0, 0, 0, 0, 0, 0, 0]),
  (12, [12, 8, 5, 1, 0, 0, 0, 0, 0, 0]),
  (12, [12, 8, 4, 2, 0, 0, 0, 0, 0, 0]),
  (12, [12, 8, 3, 3, 0, 0, 0, 0, 0, 0]),
  (12, [12, 7, 7, 0, 0, 0, 0, 0, 0, 0]),
  (12, [12, 7, 6, 1, 0, 0, 0, 0, 0, 0]),
  (12, [12, 7, 5, 2, 0, 0, 0, 0, 0, 0]),
  (12, [12, 7, 4, 3, 0, 0, 0, 0, 0, 0]),
  (12, [12, 6, 6, 2, 0, 0, 0, 0, 0, 0]),
  (12, [12, 6, 5, 3, 0, 0, 0, 0, 0, 0]),
  (12, [12, 6, 4, 4, 0, 0, 0, 0, 0, 0]),
  (12, [12, 5, 5, 4, 0, 0, 0, 0, 0, 0]),
  (11, [11, 11, 4, 0, 0, 0, 0, 0, 0, 0]),
  (11, [11, 11, 3, 1, 0, 0, 0, 0, 0, 0]),
  (11, [11, 11, 2, 2, 0, 0, 0, 0, 0, 0]),
  (11, [11, 10, 5, 0, 0, 0, 0, 0, 0, 0]),
  (11, [11, 10, 4, 1, 0, 0, 0, 0, 0, 0]),
  (11, [11, 10, 3, 2, 0, 0, 0, 0, 0, 0]),
  (11, [11, 9, 6, 0, 0, 0, 0, 0, 0, 0]),
  (11, [11, 9, 5, 1, 0, 0, 0, 0, 0, 0]),
  (11, [11, 9, 4, 2, 0, 0, 0, 0, 0, 0]),
  (11, [11, 9, 3, 3, 0, 0, 0, 0, 0, 0]),
  (11, [11, 8, 7, 0, 0, 0, 0, 0, 0, 0]),
  (11, [11, 8, 6, 1, 0, 0, 0, 0, 0, 0]),
  (11, [11, 8, 5, 2, 0, 0, 0, 0, 0, 0]),
  (11, [11, 8, 4, 3, 0, 0, 0, 0, 0, 0]),
  (11, [11, 7, 7, 1, 0, 0, 0, 0, 0, 0]),
  (11, [11, 7, 6, 2, 0, 0, 0, 0, 0, 0]),
  (11, [11, 7, 5, 3, 0, 0, 0, 0, 0, 0]),
  (11, [11, 7, 4, 4, 0, 0, 0, 0, 0, 0]),
  (11, [11, 6, 6, 3, 0, 0, 0, 0, 0, 0]),
  (11, [11, 6, 5, 4, 0, 0, 0, 0, 0, 0]),
  (11, [11, 5, 5, 5, 0, 0, 0, 0, 0, 0]),
  (10, [10, 10, 6, 0, 0, 0, 0, 0, 0, 0]),
  (10, [10, 10, 5, 1, 0, 0, 0, 0, 0, 0]),
  (10, [10, 10, 4, 2, 0, 0, 0, 0, 0, 0]),
  (10, [10, 10, 3, 3, 0, 0, 0, 0, 0, 0]),
  (10, [10, 9, 7, 0, 0, 0, 0, 0, 0, 0]),
  (10, [10, 9, 6, 1, 0, 0, 0, 0, 0, 0]),
  (10, [10, 9, 5, 2, 0, 0, 0, 0, 0, 0]),
  (10, [10, 9, 4, 3, 0, 0, 0, 0, 0, 0]),
  (10, [10, 8, 8, 0, 0, 0, 0, 0, 0, 0]),
  (10, [10, 8, 7, 1, 0, 0, 0, 0, 0, 0]),
  (10, [10, 8, 6, 2, 0, 0, 0, 0, 0, 0]),
  (10, [10, 8, 5, 3, 0, 0, 0, 0, 0, 0]),
  (10, [10, 8, 4, 4, 0, 0, 0, 0, 0, 0]),
  (10, [10, 7, 7, 2, 0, 0, 0, 0, 0, 0]),
  (10, [10, 7, 6, 3, 0, 0, 0, 0, 0, 0]),
  (10, [10, 7, 5, 4, 0, 0, 0, 0, 0, 0]),
  (10, [10, 6, 6, 4, 0, 0, 0, 0, 0, 0]),
  (10, [10, 6, 5, 5, 0, 0, 0, 0, 0, 0]),
  (9, [9, 9, 8, 0, 0, 0, 0, 0, 0, 0]),
  (9, [9, 9, 7, 1, 0, 0, 0, 0, 0, 0]),
  (9, [9, 9, 6, 2, 0, 0, 0, 0, 0, 0]),
  (9, [9, 9, 5, 3, 0, 0, 0, 0, 0, 0]),
  (9, [9, 9, 4, 4, 0, 0, 0, 0, 0, 0]),
  (9, [9, 8, 8, 1, 0, 0, 0, 0, 0, 0]),
  (9, [9, 8, 7, 2, 0, 0, 0, 0, 0, 0]),
  (9, [9, 8, 6, 3, 0, 0, 0, 0, 0, 0]),
  (9, [9, 8, 5, 4, 0, 0, 0, 0, 0, 0]),
  (9, [9, 7, 7, 3, 0, 0, 0, 0, 0, 0]),
  (9, [9, 7, 6, 4, 0, 0, 0, 0, 0, 0]),
  (9, [9, 7, 5, 5, 0, 0, 0, 0, 0, 0]),
  (9, [9, 6, 6, 5, 0, 0, 0, 0, 0, 0]),
  (8, [8, 8, 8, 2, 0, 0, 0, 0, 0, 0]),
  (8, [8, 8, 7, 3, 0, 0, 0, 0, 0, 0]),
  (8, [8, 8, 6, 4, 0, 0, 0, 0, 0, 0]),
  (8, [8, 8, 5, 5, 0, 0, 0, 0, 0, 0]),
  (8, [8, 7, 7, 4, 0, 0, 0, 0, 0, 0]),
  (8, [8, 7, 6, 5, 0, 0, 0, 0, 0, 0]),
  (8, [8, 6, 6, 6, 0, 0, 0, 0, 0, 0]),
  (7, [7, 7, 7, 5, 0, 0, 0, 0, 0, 0]),
  (7, [7, 7, 6, 6, 0, 0, 0, 0, 0, 0])
]

def checkClosedTargets4 : Bool :=
  closedTargets4.all fun p =>
    decide (p.1 ∈ p.2) &&
    (List.range (27 - p.1)).all fun i =>
      decide (298 ≤ plainBoundListFull 9 4 26 (p.1 + i) p.2 phi94ext)

set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma checkClosedTargets4_true : checkClosedTargets4 = true := by
  decide

theorem plain_state_closed4_ge_298
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26)
    (a : ℕ) (target : List ℕ) (hmt : (a, target) ∈ closedTargets4)
    (hpart : sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card) = target) :
    298 ≤ external_neighbors S := by
  have hall := List.all_eq_true.mp checkClosedTargets4_true (a, target) hmt
  have hboth : decide (a ∈ target) = true ∧
      (List.range (27 - a)).all (fun i =>
        decide (298 ≤ plainBoundListFull 9 4 26 (a + i) target phi94ext)) = true := by
    simpa using hall
  have hAmem : a ∈ target := of_decide_eq_true hboth.1
  exact plain_state_target_ge_298 S hS target a hAmem hpart hboth.2

end

end Arrangement

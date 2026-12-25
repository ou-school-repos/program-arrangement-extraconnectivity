import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Arrangement
open Finset

abbrev Cube (d : ℕ) := Fin d → Bool

def cubeDiff {d : ℕ} (u v : Cube d) : ℕ :=
  (Finset.univ.filter (fun p : Fin d => u p ≠ v p)).card

def cubeAdj {d : ℕ} (u v : Cube d) : Prop := cubeDiff u v = 1

instance {d : ℕ} (u v : Cube d) : Decidable (cubeAdj u v) := by
  unfold cubeAdj; infer_instance

def orderedCubeEdges {d : ℕ} (C : Finset (Cube d)) : ℕ :=
  ((C.product C).filter (fun p : Cube d × Cube d => cubeAdj p.1 p.2)).card

def cubeEdges {d : ℕ} (C : Finset (Cube d)) : ℕ := orderedCubeEdges C / 2

abbrev Cube4 := Cube 4
def hammingDiff4 (u v : Cube4) : ℕ := cubeDiff u v
def cubeAdj4 (u v : Cube4) : Prop := cubeAdj u v

lemma cubeDiff_projFin_of_lastBit_eq {d : ℕ} {u v : Cube (d + 1)}
    (hl : u (Fin.last d) = v (Fin.last d)) :
    cubeDiff (fun i : Fin d => u i.castSucc) (fun i : Fin d => v i.castSucc) =
      cubeDiff u v := by
  unfold cubeDiff
  let g : Finset (Fin d) :=
    Finset.univ.filter (fun i : Fin d => u i.castSucc ≠ v i.castSucc)
  have hf : Finset.univ.filter (fun i : Fin (d + 1) => u i ≠ v i) =
      g.image Fin.castSucc := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    induction i using Fin.lastCases with
    | last =>
        simp [hl]
    | cast j =>
        simp [g]
  rw [hf, Finset.card_image_of_injective _ (fun a b h => Fin.castSucc_inj.mp h)]

lemma cubeAdj_projFin_of_lastBit_eq {d : ℕ} {u v : Cube (d + 1)}
    (hl : u (Fin.last d) = v (Fin.last d)) :
    cubeAdj (fun i : Fin d => u i.castSucc) (fun i : Fin d => v i.castSucc) ↔
      cubeAdj u v := by
  unfold cubeAdj
  rw [cubeDiff_projFin_of_lastBit_eq hl]

def projBit {d : ℕ} (v : Cube (d + 1)) : Cube d := fun i => v i.castSucc
def lastBit {d : ℕ} (v : Cube (d + 1)) : Bool := v (Fin.last d)

def sliceBit {d : ℕ} (C : Finset (Cube (d + 1))) (b : Bool) : Finset (Cube d) :=
  (C.filter (fun v => lastBit v = b)).image projBit

lemma mem_sliceBit_of_mem {d : ℕ} {C : Finset (Cube (d + 1))} {v : Cube (d + 1)}
    {b : Bool} (hv : v ∈ C) (hl : lastBit v = b) : projBit v ∈ sliceBit C b := by
  unfold sliceBit
  rw [Finset.mem_image]
  exact ⟨v, Finset.mem_filter.mpr ⟨hv, hl⟩, rfl⟩

lemma card_sliceBit {d : ℕ} (C : Finset (Cube (d + 1))) (b : Bool) :
    (sliceBit C b).card = (C.filter (fun v => lastBit v = b)).card := by
  unfold sliceBit
  rw [Finset.card_image_of_injOn]
  intro u hu v hv h
  have hu' : lastBit u = b := (Finset.mem_filter.mp hu).2
  have hv' : lastBit v = b := (Finset.mem_filter.mp hv).2
  funext i
  induction i using Fin.lastCases with
  | last => simpa [lastBit] using hu'.trans hv'.symm
  | cast j => exact congrFun h j

lemma card_sliceBit_add {d : ℕ} (C : Finset (Cube (d + 1))) :
    (sliceBit C false).card + (sliceBit C true).card = C.card := by
  rw [card_sliceBit, card_sliceBit]
  have hdisj : Disjoint (C.filter (fun v => lastBit v = false))
      (C.filter (fun v => lastBit v = true)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : C.filter (fun v => lastBit v = false) ∪
      C.filter (fun v => lastBit v = true) = C := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_union] at hx
      rcases hx with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro hx
      rw [Finset.mem_union]
      cases h : lastBit x
      · left; exact Finset.mem_filter.mpr ⟨hx, h⟩
      · right; exact Finset.mem_filter.mpr ⟨hx, h⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

def edgeBound : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, _ + 1 => 0
  | d + 1, t =>
      (Finset.range (t + 1)).sup
        (fun a => edgeBound d a + edgeBound d (t - a) + 2 * min a (t - a))


def edgePairs {d : ℕ} (C : Finset (Cube d)) : Finset (Cube d × Cube d) :=
  (C.product C).filter (fun p => cubeAdj p.1 p.2)

lemma mem_edgePairs_iff {d : ℕ} {C : Finset (Cube d)} {p : Cube d × Cube d} :
    p ∈ edgePairs C ↔ p.1 ∈ C ∧ p.2 ∈ C ∧ cubeAdj p.1 p.2 := by
  unfold edgePairs
  constructor
  · intro hp
    rw [Finset.mem_filter] at hp
    have hm := Finset.mem_product.mp hp.1
    exact ⟨hm.1, hm.2, hp.2⟩
  · rintro ⟨h1, h2, hadj⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hadj⟩

lemma orderedCubeEdges_eq_card_edgePairs {d : ℕ} (C : Finset (Cube d)) :
    orderedCubeEdges C = (edgePairs C).card := rfl

lemma edge_filter_same_le {d : ℕ} (C : Finset (Cube (d + 1))) (b : Bool) :
    ((edgePairs C).filter
      (fun p => lastBit p.1 = b ∧ lastBit p.2 = b)).card ≤
      orderedCubeEdges (sliceBit C b) := by
  rw [orderedCubeEdges_eq_card_edgePairs]
  apply Finset.card_le_card_of_injOn
    (fun p : Cube (d + 1) × Cube (d + 1) => (projBit p.1, projBit p.2))
  · intro p hp
    have hpF : p ∈ (edgePairs C).filter
        (fun p => lastBit p.1 = b ∧ lastBit p.2 = b) := by simpa using hp
    rw [Finset.mem_filter] at hpF
    obtain ⟨hpE, hp1, hp2⟩ := hpF
    rw [mem_edgePairs_iff] at hpE
    obtain ⟨h1C, h2C, hadj⟩ := hpE
    change (projBit p.1, projBit p.2) ∈ edgePairs (sliceBit C b)
    rw [mem_edgePairs_iff]
    refine ⟨mem_sliceBit_of_mem h1C hp1, mem_sliceBit_of_mem h2C hp2, ?_⟩
    exact (cubeAdj_projFin_of_lastBit_eq (hp1.trans hp2.symm)).2 hadj
  · intro p hp q hq heq
    have hpF : p ∈ (edgePairs C).filter
        (fun p => lastBit p.1 = b ∧ lastBit p.2 = b) := by simpa using hp
    have hqF : q ∈ (edgePairs C).filter
        (fun p => lastBit p.1 = b ∧ lastBit p.2 = b) := by simpa using hq
    rw [Finset.mem_filter] at hpF hqF
    obtain ⟨_, hp1, hp2⟩ := hpF
    obtain ⟨_, hq1, hq2⟩ := hqF
    have hval1 : projBit p.1 = projBit q.1 := congrArg Prod.fst heq
    have hval2 : projBit p.2 = projBit q.2 := congrArg Prod.snd heq
    have hfst : p.1 = q.1 := by
      funext i
      induction i using Fin.lastCases with
      | last => simpa [lastBit] using hp1.trans hq1.symm
      | cast j => exact congrFun hval1 j
    have hsnd : p.2 = q.2 := by
      funext i
      induction i using Fin.lastCases with
      | last => simpa [lastBit] using hp2.trans hq2.symm
      | cast j => exact congrFun hval2 j
    exact Prod.ext hfst hsnd

lemma cross_edge_le_intersection {d : ℕ} (C : Finset (Cube (d + 1)))
    (b1 b2 : Bool) (hne : b1 ≠ b2) :
    ((edgePairs C).filter
      (fun p => lastBit p.1 = b1 ∧ lastBit p.2 = b2)).card ≤
      (sliceBit C b1 ∩ sliceBit C b2).card := by
  apply Finset.card_le_card_of_injOn
    (fun p : Cube (d + 1) × Cube (d + 1) => projBit p.1)
  · intro p hp
    have hpF : p ∈ (edgePairs C).filter
        (fun p => lastBit p.1 = b1 ∧ lastBit p.2 = b2) := by simpa using hp
    rw [Finset.mem_filter] at hpF
    obtain ⟨hpE, hp1, hp2⟩ := hpF
    rw [mem_edgePairs_iff] at hpE
    obtain ⟨h1C, h2C, hadj⟩ := hpE
    have hlast_ne : p.1 (Fin.last d) ≠ p.2 (Fin.last d) := by
      intro heq
      apply hne
      exact hp1.symm.trans (heq.trans hp2)
    have hproj_eq : projBit p.1 = projBit p.2 := by
      funext j
      by_contra hdiff
      let F := Finset.univ.filter (fun i : Fin (d + 1) => p.1 i ≠ p.2 i)
      have hsub : ({Fin.last d, Fin.castSucc j} : Finset (Fin (d + 1))) ⊆ F := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hx with rfl | rfl
        · exact hlast_ne
        · exact hdiff
      have hcard := Finset.card_le_card hsub
      have hpair : ({Fin.last d, Fin.castSucc j} : Finset (Fin (d + 1))).card = 2 := by
        rw [Finset.card_pair (ne_of_lt (Fin.castSucc_lt_last j)).symm]
      unfold cubeAdj cubeDiff at hadj
      change F.card = 1 at hadj
      omega
    change projBit p.1 ∈ sliceBit C b1 ∩ sliceBit C b2
    rw [Finset.mem_inter]
    constructor
    · exact mem_sliceBit_of_mem h1C hp1
    · rw [hproj_eq]
      exact mem_sliceBit_of_mem h2C hp2
  · intro p hp q hq heq
    have hpF : p ∈ (edgePairs C).filter
        (fun p => lastBit p.1 = b1 ∧ lastBit p.2 = b2) := by simpa using hp
    have hqF : q ∈ (edgePairs C).filter
        (fun p => lastBit p.1 = b1 ∧ lastBit p.2 = b2) := by simpa using hq
    rw [Finset.mem_filter] at hpF hqF
    obtain ⟨hpE, hp1, hp2⟩ := hpF
    obtain ⟨hqE, hq1, hq2⟩ := hqF
    rw [mem_edgePairs_iff] at hpE hqE
    obtain ⟨hp1C, hp2C, hadj_p⟩ := hpE
    obtain ⟨hq1C, hq2C, hadj_q⟩ := hqE
    have hlast_p_ne : p.1 (Fin.last d) ≠ p.2 (Fin.last d) := by
      intro heq
      apply hne
      exact hp1.symm.trans (heq.trans hp2)
    have hlast_q_ne : q.1 (Fin.last d) ≠ q.2 (Fin.last d) := by
      intro heq
      apply hne
      exact hq1.symm.trans (heq.trans hq2)
    have hproj_p : projBit p.1 = projBit p.2 := by
      funext j
      by_contra hdiff
      let F := Finset.univ.filter (fun i : Fin (d + 1) => p.1 i ≠ p.2 i)
      have hsub : ({Fin.last d, Fin.castSucc j} : Finset (Fin (d + 1))) ⊆ F := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hx with rfl | rfl
        · exact hlast_p_ne
        · exact hdiff
      have hcard := Finset.card_le_card hsub
      have hpair : ({Fin.last d, Fin.castSucc j} : Finset (Fin (d + 1))).card = 2 := by
        rw [Finset.card_pair (ne_of_lt (Fin.castSucc_lt_last j)).symm]
      unfold cubeAdj cubeDiff at hadj_p
      change F.card = 1 at hadj_p
      omega
    have hproj_q : projBit q.1 = projBit q.2 := by
      funext j
      by_contra hdiff
      let F := Finset.univ.filter (fun i : Fin (d + 1) => q.1 i ≠ q.2 i)
      have hsub : ({Fin.last d, Fin.castSucc j} : Finset (Fin (d + 1))) ⊆ F := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hx with rfl | rfl
        · exact hlast_q_ne
        · exact hdiff
      have hcard := Finset.card_le_card hsub
      have hpair : ({Fin.last d, Fin.castSucc j} : Finset (Fin (d + 1))).card = 2 := by
        rw [Finset.card_pair (ne_of_lt (Fin.castSucc_lt_last j)).symm]
      unfold cubeAdj cubeDiff at hadj_q
      change F.card = 1 at hadj_q
      omega
    have hfst : p.1 = q.1 := by
      funext i
      induction i using Fin.lastCases with
      | last => simpa [lastBit] using hp1.trans hq1.symm
      | cast j => exact congrFun heq j
    have hsnd : p.2 = q.2 := by
      funext i
      induction i using Fin.lastCases with
      | last => simpa [lastBit] using hp2.trans hq2.symm
      | cast j =>
          calc
            p.2 j.castSucc = projBit p.2 j := rfl
            _ = projBit p.1 j := (congrFun hproj_p j).symm
            _ = projBit q.1 j := congrFun heq j
            _ = projBit q.2 j := congrFun hproj_q j
            _ = q.2 j.castSucc := rfl
    exact Prod.ext hfst hsnd

lemma orderedCubeEdges_slice_bound {d : ℕ} (C : Finset (Cube (d + 1))) :
    orderedCubeEdges C ≤
      orderedCubeEdges (sliceBit C false) + orderedCubeEdges (sliceBit C true) +
        2 * (sliceBit C false ∩ sliceBit C true).card := by
  let E := edgePairs C
  let E00 := E.filter (fun p => lastBit p.1 = false ∧ lastBit p.2 = false)
  let E01 := E.filter (fun p => lastBit p.1 = false ∧ lastBit p.2 = true)
  let E10 := E.filter (fun p => lastBit p.1 = true ∧ lastBit p.2 = false)
  let E11 := E.filter (fun p => lastBit p.1 = true ∧ lastBit p.2 = true)
  have hsub : E ⊆ E00 ∪ E01 ∪ E10 ∪ E11 := by
    intro p hp
    have h1 : lastBit p.1 = false ∨ lastBit p.1 = true := by cases lastBit p.1 <;> simp
    have h2 : lastBit p.2 = false ∨ lastBit p.2 = true := by cases lastBit p.2 <;> simp
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · simp [E00, h1, h2, hp]
    · simp [E01, h1, h2, hp]
    · simp [E10, h1, h2, hp]
    · simp [E11, h1, h2, hp]
  have hcard : E.card ≤ E00.card + E01.card + E10.card + E11.card := by
    calc
      E.card ≤ (E00 ∪ E01 ∪ E10 ∪ E11).card := Finset.card_le_card hsub
      _ ≤ (E00 ∪ E01 ∪ E10).card + E11.card := Finset.card_union_le _ _
      _ ≤ ((E00 ∪ E01).card + E10.card) + E11.card := by
        have := Finset.card_union_le (E00 ∪ E01) E10
        omega
      _ ≤ ((E00.card + E01.card) + E10.card) + E11.card := by
        have := Finset.card_union_le E00 E01
        omega
  have h00 : E00.card ≤ orderedCubeEdges (sliceBit C false) :=
    edge_filter_same_le C false
  have h11 : E11.card ≤ orderedCubeEdges (sliceBit C true) :=
    edge_filter_same_le C true
  have h01 : E01.card ≤ (sliceBit C false ∩ sliceBit C true).card := by
    simpa [E01] using cross_edge_le_intersection C false true (by decide)
  have h10 : E10.card ≤ (sliceBit C false ∩ sliceBit C true).card := by
    have h := cross_edge_le_intersection C true false (by decide)
    have hcomm : sliceBit C true ∩ sliceBit C false =
        sliceBit C false ∩ sliceBit C true := Finset.inter_comm _ _
    rw [hcomm] at h
    simpa [E10] using h
  change E.card ≤ _
  omega

lemma orderedCubeEdges_le_edgeBound {d : ℕ} (C : Finset (Cube d)) :
    orderedCubeEdges C ≤ edgeBound d C.card := by
  induction d with
  | zero =>
      -- cube 0 has one vertex, so C has ≤1; no edges
      have hcard : C.card ≤ 1 := by
        simpa [Cube] using Finset.card_le_univ C
      have hzero : orderedCubeEdges C = 0 := by
        rw [orderedCubeEdges_eq_card_edgePairs]
        rw [Finset.card_eq_zero]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        rw [mem_edgePairs_iff] at hp
        unfold cubeAdj cubeDiff at hp
        have hf0 : (Finset.univ.filter (fun i : Fin 0 => p.1 i ≠ p.2 i)).card = 0 := by
          simp
        omega
      rw [hzero]
      have hcase : C.card = 0 ∨ C.card = 1 := by omega
      rcases hcase with h0 | h1
      · simp [h0, edgeBound]
      · simp [h1, edgeBound]
  | succ d ih =>
      have hs := orderedCubeEdges_slice_bound C
      have hf := ih (sliceBit C false)
      have ht := ih (sliceBit C true)
      have hadd := card_sliceBit_add C
      set a := (sliceBit C false).card with ha
      set b := (sliceBit C true).card with hb
      have hsum : a + b = C.card := by rw [ha, hb]; exact hadd
      have hbound : edgeBound d a + edgeBound d b +
          2 * (sliceBit C false ∩ sliceBit C true).card ≤
          edgeBound (d + 1) C.card := by
        have hle_min : (sliceBit C false ∩ sliceBit C true).card ≤ min a b := by
          have h1 : (sliceBit C false ∩ sliceBit C true).card ≤ a := by
            apply Finset.card_le_card
            intro x hx
            exact (Finset.mem_inter.mp hx).1
          have h2 : (sliceBit C false ∩ sliceBit C true).card ≤ b := by
            apply Finset.card_le_card
            intro x hx
            exact (Finset.mem_inter.mp hx).2
          exact le_min h1 h2
        have hle1 : edgeBound d a + edgeBound d b + 2 * min a b ≤
            edgeBound (d + 1) C.card := by
          change edgeBound d a + edgeBound d b + 2 * min a b ≤
            (Finset.range (C.card + 1)).sup (fun x =>
              edgeBound d x + edgeBound d (C.card - x) + 2 * min x (C.card - x))
          have hmem : a ∈ Finset.range (C.card + 1) := by
            rw [Finset.mem_range]
            omega
          have hsup := Finset.le_sup (f := fun x =>
            edgeBound d x + edgeBound d (C.card - x) + 2 * min x (C.card - x)) hmem
          have hsubst : C.card - a = b := by omega
          simpa [hsubst] using hsup
        omega
      omega

lemma cube4_six_edges_le_seven (C : Finset Cube4) (hC : C.card = 6) :
    cubeEdges C ≤ 7 := by
  have hord := orderedCubeEdges_le_edgeBound C
  have hb : edgeBound 4 6 = 14 := by decide
  rw [hC, hb] at hord
  unfold cubeEdges
  omega

end Arrangement

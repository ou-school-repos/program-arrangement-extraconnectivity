import Arrangement.KUniformTheorem6
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Arrangement
open Finset Classical

noncomputable section

/-- A numerical slice tree: leaves are either zero starred deficit or positive
starred deficit, and internal nodes record size, starred deficit, and starred
slice delta. -/
inductive NumTree
| leafZero (size : ℕ) : NumTree
| leafPos (size E : ℕ) : NumTree
| node (size E delta : ℕ) (children : List NumTree) : NumTree

namespace NumTree

def treeSize : NumTree → ℕ
| leafZero _ => 1
| leafPos _ _ => 1
| node _ _ _ ch => 1 + (ch.map treeSize).sum
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hlt := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

def size : NumTree → ℕ
| leafZero s => s
| leafPos s _ => s
| node s _ _ _ => s

def E : NumTree → ℕ
| leafZero _ => 0
| leafPos _ e => e
| node _ e _ _ => e

def Good : NumTree → Prop
| leafZero _ => True
| leafPos _ _ => True
| node s e delta ch =>
    (1 ≤ e) ∧
    ((ch.map size).sum ≤ s) ∧
    (delta + (ch.map E).sum = e) ∧
    (∀ t ∈ ch, Good t) ∧
    (∀ t ∈ ch, 8 * t.size ≤ 7 * s)

def height : NumTree → ℕ
| leafZero _ => 0
| leafPos _ _ => 0
| node _ _ _ ch => 1 + (ch.map height).sum
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hlt := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

def innerSize : NumTree → ℕ
| leafZero _ => 0
| leafPos _ _ => 0
| node s _ _ ch => s + (ch.map innerSize).sum
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hlt := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

def leafZeroSize : NumTree → ℕ
| leafZero s => s
| leafPos _ _ => 0
| node _ _ _ ch => (ch.map leafZeroSize).sum
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hlt := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

def innerSizeAt : NumTree → ℕ → ℕ
| leafZero _, _ => 0
| leafPos _ _, _ => 0
| node s _ _ _, 0 => s
| node _ _ _ ch, j + 1 => (ch.map (fun t => innerSizeAt t j)).sum
termination_by t _ => sizeOf t
decreasing_by
  simp_wf
  have hlt := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

def eAtDepth : NumTree → ℕ → ℕ
| leafZero _, _ => 0
| leafPos _ _, _ => 0
| node _ e _ _, 0 => e
| node _ _ _ ch, j + 1 => (ch.map (fun t => eAtDepth t j)).sum
termination_by t _ => sizeOf t
decreasing_by
  simp_wf
  have hlt := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

def linCost : NumTree → ℝ
| leafZero s => (s : ℝ)
| leafPos _ _ => 0
| node s _ _ ch => (23 / 5 : ℝ) * (s : ℝ) + (ch.map linCost).sum
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hlt := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

def quadCost : NumTree → ℝ
| leafZero _ => 0
| leafPos _ e => (12 : ℝ) * (e : ℝ) ^ 2
| node _ e delta ch =>
    (9 : ℝ) * (delta : ℝ) * (e : ℝ) + (ch.map quadCost).sum
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hlt := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega
lemma list_sum_le_sum_map {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : f a ≤ g a := h a (by simp)
      have ht : ∀ x ∈ t, f x ≤ g x := fun x hx => h x (by simp [hx])
      have iht := ih ht
      simp only [List.map_cons, List.sum_cons]
      linarith

lemma list_sum_le_sum_map_nat {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : f a ≤ g a := h a (by simp)
      have ht : ∀ x ∈ t, f x ≤ g x := fun x hx => h x (by simp [hx])
      have iht := ih ht
      simp only [List.map_cons, List.sum_cons]
      omega

lemma list_le_sum_of_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ht
      · simp
      · have := ih ht
        simp only [List.sum_cons]
        omega

lemma list_sum_map_mul_nat (l : List ℕ) (c : ℕ) (f : ℕ → ℕ) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

lemma list_sum_sq_le_sq_sum (l : List ℕ) :
    (l.map (fun x : ℕ => (x : ℝ) ^ 2)).sum ≤
      (((l.sum : ℕ) : ℝ)) ^ 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have ha : (0 : ℝ) ≤ (a : ℝ) := by positivity
      have ht : (0 : ℝ) ≤ ((t.sum : ℕ) : ℝ) := by positivity
      nlinarith

lemma list_sum_map_const_mul (l : List NumTree) (c : ℝ) (f : NumTree → ℝ) :
    (l.map (fun t => c * f t)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

lemma quadCost_le : (t : NumTree) → t.Good →
    quadCost t ≤ (12 : ℝ) * (t.E : ℝ) ^ 2
| leafZero sz, _ => by simp [quadCost, E]
| leafPos sz e, _ => by simp [quadCost, E]
| node sz e delta ch, hgood => by
    simp only [Good] at hgood
    obtain ⟨he, hsz, hdelta, hgoodch, hratio⟩ := hgood
    have hchildren : (ch.map quadCost).sum ≤
        (12 : ℝ) * ((ch.map E).sum : ℝ) ^ 2 := by
      have h1 : (ch.map quadCost).sum ≤
          (ch.map (fun t : NumTree => (12 : ℝ) * (t.E : ℝ) ^ 2)).sum := by
        apply list_sum_le_sum_map
        intro t ht
        exact quadCost_le t (hgoodch t ht)
      have h2 : (ch.map (fun t : NumTree => (12 : ℝ) * (t.E : ℝ) ^ 2)).sum =
          (12 : ℝ) * ((ch.map (fun t : NumTree => (t.E : ℝ) ^ 2)).sum) :=
        list_sum_map_const_mul ch 12 (fun t : NumTree => (t.E : ℝ) ^ 2)
      have h3 : (ch.map (fun t : NumTree => (t.E : ℝ) ^ 2)).sum ≤
          ((((ch.map E).sum : ℕ) : ℝ)) ^ 2 := by
        have hmap : (ch.map (fun t : NumTree => (t.E : ℝ) ^ 2)).sum =
            ((ch.map E).map (fun x : ℕ => (x : ℝ) ^ 2)).sum := by
          rw [List.map_map]
          rfl
        rw [hmap]
        exact list_sum_sq_le_sq_sum (ch.map E)
      have h12 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 12)
      calc (ch.map quadCost).sum
          ≤ (ch.map (fun t : NumTree => (12 : ℝ) * (t.E : ℝ) ^ 2)).sum := h1
        _ = (12 : ℝ) * ((ch.map (fun t : NumTree => (t.E : ℝ) ^ 2)).sum) := h2
        _ ≤ (12 : ℝ) * ((((ch.map E).sum : ℕ) : ℝ)) ^ 2 := h12
    have hscalar : (9 : ℝ) * (delta : ℝ) * (e : ℝ) +
        (12 : ℝ) * ((ch.map E).sum : ℝ) ^ 2 ≤
        (12 : ℝ) * (e : ℝ) ^ 2 := by
      have hde : (e : ℝ) = (delta : ℝ) + ((ch.map E).sum : ℝ) := by
        have h := congrArg (fun n : ℕ => (n : ℝ)) hdelta
        simpa using h.symm
      have hd0 : (0 : ℝ) ≤ (delta : ℝ) := by positivity
      have hs0 : (0 : ℝ) ≤ ((ch.map E).sum : ℝ) := by positivity
      rw [hde]
      nlinarith
    have hquad_node : quadCost (node sz e delta ch) =
        (9 : ℝ) * (delta : ℝ) * (e : ℝ) + (ch.map quadCost).sum := by
      simp [quadCost]
    change quadCost (node sz e delta ch) ≤ (12 : ℝ) * (e : ℝ) ^ 2
    rw [hquad_node]
    linarith
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hmem := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

lemma leafZeroSize_le_size : (t : NumTree) → t.Good → leafZeroSize t ≤ t.size
| leafZero sz, _ => by simp [leafZeroSize, size]
| leafPos sz e, _ => by simp [leafZeroSize, size]
| node sz e delta ch, hgood => by
    simp only [Good] at hgood
    obtain ⟨he, hsz, hdelta, hgoodch, hratio⟩ := hgood
    have hchildren : (ch.map leafZeroSize).sum ≤ (ch.map size).sum := by
      apply list_sum_le_sum_map_nat
      intro t ht
      exact leafZeroSize_le_size t (hgoodch t ht)
    simp only [leafZeroSize, size]
    omega
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hmem := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

lemma linCost_eq : (t : NumTree) →
    linCost t = (23 / 5 : ℝ) * (innerSize t : ℝ) + (leafZeroSize t : ℝ)
| leafZero sz => by simp [linCost, innerSize, leafZeroSize]
| leafPos sz e => by simp [linCost, innerSize, leafZeroSize]
| node sz e delta ch => by
    have hpoint : ∀ t ∈ ch,
        linCost t = (23 / 5 : ℝ) * (innerSize t : ℝ) + (leafZeroSize t : ℝ) := by
      intro t ht
      exact linCost_eq t
    have hlist : ∀ l : List NumTree,
        (∀ t ∈ l, linCost t = (23 / 5 : ℝ) * (innerSize t : ℝ) +
          (leafZeroSize t : ℝ)) →
        (l.map linCost).sum =
          (23 / 5 : ℝ) * ((l.map innerSize).sum : ℝ) +
            ((l.map leafZeroSize).sum : ℝ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ihl =>
          have ha := hl a (by simp)
          have ht : ∀ x ∈ t, linCost x = (23 / 5 : ℝ) * (innerSize x : ℝ) +
              (leafZeroSize x : ℝ) := fun x hx => hl x (by simp [hx])
          have ihlist := ihl ht
          simp only [List.map_cons, List.sum_cons, ha, ihlist]
          push_cast
          ring
    have hchildren := hlist ch hpoint
    simp only [linCost, innerSize, leafZeroSize] at *
    rw [hchildren]
    push_cast
    ring
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hmem := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega
lemma list_sum_map_eq_zero {α : Type*} (l : List α) (f : α → ℕ)
    (hf : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : f a = 0 := hf a (by simp)
      have ht : ∀ x ∈ t, f x = 0 := fun x hx => hf x (by simp [hx])
      simp [ha, ih ht]

lemma list_map_sum_congr {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : f a = g a := h a (by simp)
      have ht : ∀ x ∈ t, f x = g x := fun x hx => h x (by simp [hx])
      simp [ha, ih ht]

lemma innerSizeAt_eq_zero_of_height_le : ∀ (j : ℕ) (t : NumTree),
    height t ≤ j → innerSizeAt t j = 0
  | 0, leafZero _, _ => by simp [innerSizeAt]
  | 0, leafPos _ _, _ => by simp [innerSizeAt]
  | 0, node sz e delta ch, h => by
      have hh : height (node sz e delta ch) = 1 + (ch.map height).sum := by
        simp [height]
      rw [hh] at h
      omega
  | j + 1, leafZero _, _ => by simp [innerSizeAt]
  | j + 1, leafPos _ _, _ => by simp [innerSizeAt]
  | j + 1, node sz e delta ch, h => by
      have hh : height (node sz e delta ch) = 1 + (ch.map height).sum := by
        simp [height]
      rw [hh] at h
      have hdis : (ch.map height).sum ≤ j := by omega
      have hstep : innerSizeAt (node sz e delta ch) (j + 1) =
          (ch.map (fun t => innerSizeAt t j)).sum := by simp [innerSizeAt]
      rw [hstep]
      apply list_sum_map_eq_zero
      intro t ht
      have hle : height t ≤ (ch.map height).sum :=
        list_le_sum_of_mem (List.mem_map.mpr ⟨t, ht, rfl⟩)
      exact innerSizeAt_eq_zero_of_height_le j t (by omega)

lemma eAtDepth_le_E : ∀ (j : ℕ) (t : NumTree), t.Good → eAtDepth t j ≤ t.E
  | 0, leafZero _, _ => by simp [eAtDepth, E]
  | 0, leafPos _ _, _ => by simp [eAtDepth, E]
  | 0, node sz e delta ch, hgood => by
      have hstep : eAtDepth (node sz e delta ch) 0 = e := by simp [eAtDepth]
      rw [hstep]
      simp [E]
  | j + 1, leafZero _, _ => by simp [eAtDepth, E]
  | j + 1, leafPos _ _, _ => by simp [eAtDepth, E]
  | j + 1, node sz e delta ch, hgood => by
      simp only [Good] at hgood
      obtain ⟨he, hsz, hdelta, hgoodch, hratio⟩ := hgood
      have hstep : eAtDepth (node sz e delta ch) (j + 1) =
          (ch.map (fun t => eAtDepth t j)).sum := by simp [eAtDepth]
      rw [hstep]
      have hle1 : (ch.map (fun t => eAtDepth t j)).sum ≤ (ch.map E).sum := by
        apply list_sum_le_sum_map_nat
        intro t ht
        exact eAtDepth_le_E j t (hgoodch t ht)
      have hE : E (node sz e delta ch) = e := by simp [E]
      rw [hE]
      omega

lemma innerSizeAt_le_size : ∀ (j : ℕ) (t : NumTree), t.Good →
    innerSizeAt t j ≤ t.size
  | 0, leafZero _, _ => by simp [innerSizeAt, size]
  | 0, leafPos _ _, _ => by simp [innerSizeAt, size]
  | 0, node sz e delta ch, _ => by
      have hstep : innerSizeAt (node sz e delta ch) 0 = sz := by simp [innerSizeAt]
      rw [hstep]
      simp [size]
  | j + 1, leafZero _, _ => by simp [innerSizeAt, size]
  | j + 1, leafPos _ _, _ => by simp [innerSizeAt, size]
  | j + 1, node sz e delta ch, hgood => by
      simp only [Good] at hgood
      obtain ⟨he, hsz, hdelta, hgoodch, hratio⟩ := hgood
      have hstep : innerSizeAt (node sz e delta ch) (j + 1) =
          (ch.map (fun t => innerSizeAt t j)).sum := by simp [innerSizeAt]
      rw [hstep]
      have hle1 : (ch.map (fun t => innerSizeAt t j)).sum ≤ (ch.map size).sum := by
        apply list_sum_le_sum_map_nat
        intro t ht
        exact innerSizeAt_le_size j t (hgoodch t ht)
      have hszE : size (node sz e delta ch) = sz := by simp [size]
      rw [hszE]
      omega

lemma list_sum_range_swap_nat (ch : List NumTree) (n : ℕ)
    (f : NumTree → ℕ → ℕ) :
    (∑ j ∈ Finset.range (n + 1), (ch.map (fun t => f t j)).sum) =
      (ch.map (fun t => ∑ j ∈ Finset.range (n + 1), f t j)).sum := by
  induction ch with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ih]

lemma sum_range_innerSizeAt_eq (t : NumTree) (N : ℕ)
    (hN : height t + 1 ≤ N) :
    ∑ k ∈ Finset.range N, innerSizeAt t k =
      ∑ k ∈ Finset.range (height t + 1), innerSizeAt t k := by
  classical
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
  intro k hk hknot
  rw [Finset.mem_range] at hk hknot
  apply innerSizeAt_eq_zero_of_height_le k t
  omega

lemma innerSize_eq_sum_range_height : (t : NumTree) → t.Good →
    innerSize t = ∑ j ∈ Finset.range (height t + 1), innerSizeAt t j
| leafZero sz, _ => by simp [innerSize, height, innerSizeAt]
| leafPos sz e, _ => by simp [innerSize, height, innerSizeAt]
| node sz e delta ch, hgood => by
    simp only [Good] at hgood
    obtain ⟨he, hsz, hdelta, hgoodch, hratio⟩ := hgood
    have hpoint : ∀ t ∈ ch, innerSize t =
        ∑ j ∈ Finset.range (height t + 1), innerSizeAt t j := by
      intro t ht
      exact innerSize_eq_sum_range_height t (hgoodch t ht)
    have hsum_child : (ch.map innerSize).sum =
        (ch.map (fun t => ∑ j ∈ Finset.range (height t + 1),
          innerSizeAt t j)).sum := by
      apply list_map_sum_congr
      intro t ht
      exact hpoint t ht
    have hheight : height (node sz e delta ch) =
        1 + (ch.map height).sum := by simp [height]
    have hinnerstep : innerSize (node sz e delta ch) =
        sz + (ch.map innerSize).sum := by simp [innerSize]
    rw [hinnerstep, hsum_child]
    rw [hheight]
    -- split the depth sum
    have hsum0 : ∑ j ∈ Finset.range ((1 + (ch.map height).sum) + 1),
        innerSizeAt (node sz e delta ch) j =
        innerSizeAt (node sz e delta ch) 0 +
          ∑ j ∈ Finset.range (1 + (ch.map height).sum),
            innerSizeAt (node sz e delta ch) (j + 1) := by
      simpa [add_comm] using Finset.sum_range_succ'
        (f := fun j => innerSizeAt (node sz e delta ch) j)
        (n := 1 + (ch.map height).sum)
    rw [hsum0]
    have h0 : innerSizeAt (node sz e delta ch) 0 = sz := by simp [innerSizeAt]
    rw [h0]
    have hshift : ∑ j ∈ Finset.range (1 + (ch.map height).sum),
        innerSizeAt (node sz e delta ch) (j + 1) =
        ∑ j ∈ Finset.range ((ch.map height).sum + 1),
          (ch.map (fun t => innerSizeAt t j)).sum := by
      rw [Nat.add_comm 1 (ch.map height).sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp [innerSizeAt]
    rw [hshift]
    rw [list_sum_range_swap_nat ch ((ch.map height).sum) (fun t j => innerSizeAt t j)]
    apply congrArg (fun x => sz + x)
    apply list_map_sum_congr
    intro t ht
    have hle : height t ≤ (ch.map height).sum :=
      list_le_sum_of_mem (List.mem_map.mpr ⟨t, ht, rfl⟩)
    exact (sum_range_innerSizeAt_eq t ((ch.map height).sum + 1)
      (by omega)).symm
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hmem := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

lemma list_sum_map_cast_real {α : Type*} (l : List α) (f : α → ℕ) :
    (((l.map f).sum : ℕ) : ℝ) = (l.map (fun x => (f x : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

lemma list_sum_map_real_factor {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

lemma innerSizeAt_le_e_level : ∀ (j : ℕ) (t : NumTree), t.Good →
    (innerSizeAt t j : ℝ) ≤
      (eAtDepth t j : ℝ) * (t.size : ℝ) * ((7 : ℝ) / 8) ^ j
  | 0, leafZero _, _ => by simp [innerSizeAt, eAtDepth]
  | 0, leafPos _ _, _ => by simp [innerSizeAt, eAtDepth]
  | 0, node sz e delta ch, hgood => by
      simp only [Good] at hgood
      obtain ⟨he, hsz, hdelta, hgoodch, hratio⟩ := hgood
      have hstepI : innerSizeAt (node sz e delta ch) 0 = sz := by simp [innerSizeAt]
      have hstepE : eAtDepth (node sz e delta ch) 0 = e := by simp [eAtDepth]
      rw [hstepI, hstepE]
      have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      have hsz0 : (0 : ℝ) ≤ (sz : ℝ) := by positivity
      have hszE : size (node sz e delta ch) = sz := by simp [size]
      rw [hszE]
      norm_num
      nlinarith
  | j + 1, leafZero _, _ => by simp [innerSizeAt, eAtDepth]
  | j + 1, leafPos _ _, _ => by simp [innerSizeAt, eAtDepth]
  | j + 1, node sz e delta ch, hgood => by
      simp only [Good] at hgood
      obtain ⟨he, hsz, hdelta, hgoodch, hratio⟩ := hgood
      let r : ℝ := (7 : ℝ) / 8
      have hr0 : 0 ≤ r := by dsimp [r]; norm_num
      have hstepI : innerSizeAt (node sz e delta ch) (j + 1) =
          (ch.map (fun t => innerSizeAt t j)).sum := by simp [innerSizeAt]
      have hstepE : eAtDepth (node sz e delta ch) (j + 1) =
          (ch.map (fun t => eAtDepth t j)).sum := by simp [eAtDepth]
      have hszE : size (node sz e delta ch) = sz := by simp [size]
      rw [hstepI, hstepE, hszE]
      rw [list_sum_map_cast_real ch (fun t => innerSizeAt t j)]
      -- pointwise bounds
      have hpoint1 : ∀ t ∈ ch,
          (innerSizeAt t j : ℝ) ≤
            (eAtDepth t j : ℝ) * (t.size : ℝ) * r ^ j := by
        intro t ht
        have h := innerSizeAt_le_e_level j t (hgoodch t ht)
        simpa [r] using h
      have hsum1 := list_sum_le_sum_map ch
        (fun t => (innerSizeAt t j : ℝ))
        (fun t => (eAtDepth t j : ℝ) * (t.size : ℝ) * r ^ j) hpoint1
      have hpoint2 : ∀ t ∈ ch,
          (eAtDepth t j : ℝ) * (t.size : ℝ) * r ^ j ≤
            (eAtDepth t j : ℝ) * (r * (sz : ℝ)) * r ^ j := by
        intro t ht
        have hratN := hratio t ht
        have hrat : (8 : ℝ) * (t.size : ℝ) ≤ 7 * (sz : ℝ) := by
          exact_mod_cast hratN
        have hsize : (t.size : ℝ) ≤ r * (sz : ℝ) := by
          dsimp [r]
          linarith
        have he0 : 0 ≤ (eAtDepth t j : ℝ) := by positivity
        have hrj0 : 0 ≤ r ^ j := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsize (mul_nonneg he0 hrj0)
        nlinarith [hmul]
      have hsum2 := list_sum_le_sum_map ch
        (fun t => (eAtDepth t j : ℝ) * (t.size : ℝ) * r ^ j)
        (fun t => (eAtDepth t j : ℝ) * (r * (sz : ℝ)) * r ^ j) hpoint2
      have hfactor : (ch.map (fun t : NumTree =>
            (eAtDepth t j : ℝ) * (r * (sz : ℝ)) * r ^ j)).sum =
          (((ch.map (fun t => eAtDepth t j)).sum : ℕ) : ℝ) *
            (r * (sz : ℝ)) * r ^ j := by
        have hgen : ∀ l : List NumTree,
            (l.map (fun t : NumTree =>
              (eAtDepth t j : ℝ) * (r * (sz : ℝ)) * r ^ j)).sum =
            (((l.map (fun t => eAtDepth t j)).sum : ℕ) : ℝ) *
              (r * (sz : ℝ)) * r ^ j := by
          intro l
          induction l with
          | nil => simp
          | cons a t ihl =>
              simp only [List.map_cons, List.sum_cons, Nat.cast_add, ihl]
              push_cast
              ring
        exact hgen ch
      have hcastE : ((ch.map (fun t => eAtDepth t j)).sum : ℕ) =
          eAtDepth (node sz e delta ch) (j + 1) := hstepE.symm
      have hcastER : (((ch.map (fun t => eAtDepth t j)).sum : ℕ) : ℝ) =
          (eAtDepth (node sz e delta ch) (j + 1) : ℝ) := by
        exact_mod_cast hcastE
      have hfinal : (((ch.map (fun t => eAtDepth t j)).sum : ℕ) : ℝ) *
            (r * (sz : ℝ)) * r ^ j =
          (((ch.map (fun t => eAtDepth t j)).sum : ℕ) : ℝ) * (sz : ℝ) *
            ((7 : ℝ) / 8) ^ (j + 1) := by
        dsimp [r]
        rw [pow_succ]
        ring
      exact hsum1.trans (hsum2.trans (hfactor.trans_le (le_of_eq hfinal)))
lemma rpow_seven_eighths_le_chord {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((7 : ℝ) / 8) ^ x ≤ 1 - x / 8 := by
  have hbpos : (0 : ℝ) < 7 / 8 := by norm_num
  have hconv := convexOn_rpow_left (b := (7 : ℝ) / 8) hbpos
  have h : ((7 : ℝ) / 8) ^ ((1 - x) * 0 + x * 1) ≤
      (1 - x) * (((7 : ℝ) / 8) ^ (0 : ℝ)) +
        x * (((7 : ℝ) / 8) ^ (1 : ℝ)) := by
    simpa [smul_eq_mul] using hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by linarith : (0 : ℝ) ≤ 1 - x) (by linarith : (0 : ℝ) ≤ x)
      (by ring : (1 - x) + x = 1)
  have hleft : (1 - x) * 0 + x * 1 = x := by ring
  have hright : (1 - x) * (((7 : ℝ) / 8) ^ (0 : ℝ)) +
      x * (((7 : ℝ) / 8) ^ (1 : ℝ)) = 1 - x / 8 := by
    rw [Real.rpow_zero, Real.rpow_one]
    ring
  rwa [hleft, hright] at h

lemma logb_two_eight_sevenths_ge : (5 : ℝ) / 26 ≤ Real.logb 2 (8 / 7) := by
  have hpow : (32 : ℝ) ≤ (8 / 7 : ℝ) ^ (26 : ℕ) := by
    norm_num [div_pow]
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 32) hpow
  have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    have h32 : (32 : ℝ) = 2 ^ (5 : ℕ) := by norm_num
    rw [h32, Real.log_pow]
    norm_num
  have hlog87 : Real.log ((8 / 7 : ℝ) ^ (26 : ℕ)) = 26 * Real.log (8 / 7) := by
    rw [Real.log_pow]
    norm_num
  rw [hlog32, hlog87] at hlog
  unfold Real.logb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  nlinarith [hlog]

lemma geometric_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  have hrne : r ≠ 1 := ne_of_lt hr1
  rw [geom_sum_eq hrne]
  have hden : 0 < 1 - r := by linarith
  have hrewrite : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    field_simp
    ring
  rw [hrewrite, div_le_iff₀ hden]
  have hmul : (1 / (1 - r)) * (1 - r) = 1 := by field_simp
  rw [hmul]
  have hpow : 0 ≤ r ^ n := pow_nonneg hr0 n
  linarith

lemma rpow_logb_eight_sevenths_mul (E : ℝ) (hE : 1 ≤ E) (j : ℕ) :
    E * ((7 : ℝ) / 8) ^ j =
      ((7 : ℝ) / 8) ^ ((j : ℝ) - Real.logb (8 / 7) E) := by
  set r : ℝ := (7 : ℝ) / 8
  set b : ℝ := (8 : ℝ) / 7
  have hr0 : 0 < r := by dsimp [r]; norm_num
  have hb0 : 0 < b := by dsimp [b]; norm_num
  have hrb : r = b⁻¹ := by dsimp [r, b]; norm_num
  have hlogb : b ^ Real.logb b E = E :=
    Real.rpow_logb hb0 (by dsimp [b]; norm_num) (by linarith : 0 < E)
  have hbr : b = r⁻¹ := by
    rw [hrb]
    exact (inv_inv b).symm
  have hEeq : E = r ^ (-(Real.logb b E)) := by
    calc E = b ^ Real.logb b E := hlogb.symm
      _ = (r⁻¹) ^ Real.logb b E := by rw [hbr]
      _ = (r ^ Real.logb b E)⁻¹ := Real.inv_rpow hr0.le _
      _ = r ^ (-(Real.logb b E)) := by rw [Real.rpow_neg hr0.le]
  calc E * r ^ j = r ^ (-(Real.logb b E)) * r ^ j := by
        conv_lhs => rw [hEeq]
    _ = r ^ (-(Real.logb b E) + (j : ℝ)) := by
        rw [← Real.rpow_natCast r j, ← Real.rpow_add hr0]
    _ = r ^ ((j : ℝ) - Real.logb b E) := by
        congr 1
        ring

lemma geometric_min_sum_le {E : ℝ} (hE : 1 ≤ E) (N : ℕ) :
    ∑ j ∈ Finset.range N, min (1 : ℝ) (E * ((7 : ℝ) / 8) ^ j) ≤
      Real.logb (8 / 7 : ℝ) E + 8 := by
  set r : ℝ := (7 : ℝ) / 8
  set b : ℝ := (8 : ℝ) / 7
  have hb1 : 1 < b := by dsimp [b]; norm_num
  have hb0 : 0 < b := by linarith
  have hr0 : 0 < r := by dsimp [r]; norm_num
  have hr1 : r < 1 := by dsimp [r]; norm_num
  set lam : ℝ := Real.logb b E with hlam
  have hEpos : 0 < E := by linarith
  have hlam0 : 0 ≤ lam := by
    dsimp [lam]
    exact Real.logb_nonneg hb1 hE
  let m := Nat.ceil lam
  have hmge : lam ≤ (m : ℝ) := Nat.le_ceil lam
  have hmlt : (m : ℝ) < lam + 1 := Nat.ceil_lt_add_one hlam0
  set delta : ℝ := (m : ℝ) - lam
  have hdelta0 : 0 ≤ delta := by dsimp [delta]; linarith
  have hdelta1 : delta ≤ 1 := by dsimp [delta]; linarith
  have htail_bound : ∀ (M : ℕ),
      ∑ j ∈ Finset.Ico m (m + M), E * r ^ j ≤ 8 * r ^ delta := by
    intro M
    have hterm : ∀ j ∈ Finset.Ico m (m + M),
        E * r ^ j = r ^ delta * r ^ (j - m) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj' : (j : ℝ) = (m : ℝ) + (j - m : ℕ) := by
        have : j = m + (j - m) := by omega
        exact_mod_cast this
      rw [rpow_logb_eight_sevenths_mul E hE j]
      dsimp [delta]
      have hpow : r ^ ((j : ℝ) - lam) =
          r ^ ((m : ℝ) - lam) * r ^ ((j - m : ℕ) : ℝ) := by
        rw [← Real.rpow_add hr0]
        congr 1
        have : (j : ℝ) = (m : ℝ) + (j - m : ℕ) := hj'
        linarith
      rw [hpow, Real.rpow_natCast]
    calc ∑ j ∈ Finset.Ico m (m + M), E * r ^ j
        = ∑ j ∈ Finset.Ico m (m + M), r ^ delta * r ^ (j - m) :=
            Finset.sum_congr rfl hterm
      _ = ∑ k ∈ Finset.range M, r ^ delta * r ^ k := by
          have hmap : (Finset.Ico m (m + M)) =
              (Finset.range M).image (fun k => m + k) := by
            ext j
            simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨j - m, by omega, ?_⟩
              omega
            · rintro ⟨k, hk, rfl⟩
              omega
          rw [hmap, Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            have : m + k - m = k := by omega
            rw [this]
          · intro k _ l _ hkl
            dsimp at hkl
            omega
      _ = r ^ delta * ∑ k ∈ Finset.range M, r ^ k := by
          rw [Finset.mul_sum]
      _ ≤ r ^ delta * (1 / (1 - r)) := by
          apply mul_le_mul_of_nonneg_left
          · exact geometric_sum_le_inv_one_sub hr0.le hr1 M
          · positivity
      _ = 8 * r ^ delta := by
          dsimp [r]
          norm_num
          ring
  have hrange_big : ∀ (M : ℕ),
      ∑ j ∈ Finset.range (m + M), min (1 : ℝ) (E * r ^ j) ≤
        (m : ℝ) + 8 * r ^ delta := by
    intro M
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ m + M)]
    have h1 : ∑ j ∈ Finset.range m, min (1 : ℝ) (E * r ^ j) ≤ (m : ℝ) := by
      calc ∑ j ∈ Finset.range m, min (1 : ℝ) (E * r ^ j)
          ≤ ∑ j ∈ Finset.range m, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            exact min_le_left _ _
        _ = (m : ℝ) := by simp
    have h2 : ∑ j ∈ Finset.Ico m (m + M), min (1 : ℝ) (E * r ^ j) ≤
        ∑ j ∈ Finset.Ico m (m + M), E * r ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      exact min_le_right _ _
    exact (add_le_add h1 h2).trans (by
      have := htail_bound M
      linarith)
  by_cases hN : N ≤ m
  · have hsumN : ∑ j ∈ Finset.range N, min (1 : ℝ) (E * r ^ j) ≤ (N : ℝ) := by
      calc ∑ j ∈ Finset.range N, min (1 : ℝ) (E * r ^ j)
          ≤ ∑ j ∈ Finset.range N, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            exact min_le_left _ _
        _ = (N : ℝ) := by simp
    have hNr : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hN
    have hchord := rpow_seven_eighths_le_chord hdelta0 hdelta1
    have hnon : 8 * r ^ delta ≤ 8 := by
      have := div_nonneg hdelta0 (by norm_num : (0 : ℝ) ≤ 8)
      -- chord gives r^delta ≤1 -delta/8 ≤1
      nlinarith
    have hfinal : (m : ℝ) + 8 * r ^ delta ≤ lam + 8 := by
      dsimp [delta] at hchord ⊢
      nlinarith
    calc ∑ j ∈ Finset.range N, min (1 : ℝ) (E * r ^ j)
        ≤ (N : ℝ) := hsumN
      _ ≤ (m : ℝ) := hNr
      _ ≤ (m : ℝ) + 8 * r ^ delta := by
          have hpos : 0 ≤ 8 * r ^ delta := by positivity
          linarith
      _ ≤ lam + 8 := hfinal
  · have hmN : m ≤ N := by omega
    obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hmN
    have hNsum : N = m + M := hM
    rw [hNsum]
    have hbig := hrange_big M
    have hchord := rpow_seven_eighths_le_chord hdelta0 hdelta1
    have hfinal : (m : ℝ) + 8 * r ^ delta ≤ lam + 8 := by
      dsimp [delta] at hchord ⊢
      nlinarith
    exact hbig.trans hfinal

lemma geometric_min_sum_le_log2 {E : ℝ} (hE : 1 ≤ E) (N : ℕ) :
    ∑ j ∈ Finset.range N, min (1 : ℝ) (E * ((7 : ℝ) / 8) ^ j) ≤
      (26 / 5 : ℝ) * Real.logb 2 E + 8 := by
  have h := geometric_min_sum_le hE N
  have hb1 : (1 : ℝ) < 8 / 7 := by norm_num
  have hlog87pos : 0 < Real.logb 2 (8 / 7) := by
    exact Real.logb_pos (by norm_num) hb1
  have hlogE0 : 0 ≤ Real.logb 2 E :=
    Real.logb_nonneg (by norm_num) hE
  have hlog87ge := logb_two_eight_sevenths_ge
  have hlam : Real.logb (8 / 7 : ℝ) E =
      Real.logb 2 E / Real.logb 2 (8 / 7) := by
    unfold Real.logb
    field_simp
  -- bound lam ≤ (26/5)*logb2 E
  have hlam_le : Real.logb (8 / 7 : ℝ) E ≤
      (26 / 5 : ℝ) * Real.logb 2 E := by
    rw [hlam]
    rw [div_le_iff₀ hlog87pos]
    have hcoef : (26 / 5 : ℝ) * (5 / 26 : ℝ) = 1 := by norm_num
    -- logE / denom ≤ (26/5) logE iff logE ≤ (26/5 logE)*denom
    calc Real.logb 2 E
        = (Real.logb 2 E) * 1 := by ring
      _ = (Real.logb 2 E) * ((26 / 5) * (5 / 26)) := by rw [hcoef]
      _ = ((26 / 5) * Real.logb 2 E) * (5 / 26) := by ring
      _ ≤ ((26 / 5) * Real.logb 2 E) * Real.logb 2 (8 / 7) := by
          apply mul_le_mul_of_nonneg_left hlog87ge
          exact mul_nonneg (by norm_num) hlogE0
  linarith

lemma mul_min_one_eq_min {s a : ℝ} (hs : 0 ≤ s) :
    s * min (1 : ℝ) a = min s (s * a) := by
  simpa [mul_one] using (mul_min_of_nonneg (a := s) 1 a hs)

lemma innerSize_le_size_mul_log {t : NumTree} (hgood : t.Good) (hE : 1 ≤ t.E) :
    (innerSize t : ℝ) ≤
      (t.size : ℝ) * ((26 / 5 : ℝ) * Real.logb 2 ((t.E : ℝ)) + 8) := by
  cases t with
  | leafZero sz =>
      simp [E] at hE
  | leafPos sz e =>
      simp [E] at hE
      have hER : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast hE
      have hlog0 : 0 ≤ Real.logb 2 (e : ℝ) :=
        Real.logb_nonneg (by norm_num) hER
      have hsz : (0 : ℝ) ≤ (sz : ℝ) := by positivity
      simp only [innerSize, size, E]
      exact mul_nonneg hsz (by nlinarith)
  | node sz e delta ch =>
    have hgoodNode : (node sz e delta ch).Good := hgood
    simp only [Good] at hgood
    obtain ⟨he, hsz, hdelta, hgoodch, hratio⟩ := hgood
    have hEq := innerSize_eq_sum_range_height (node sz e delta ch) hgoodNode
    -- cast equality
    have hsum_cast : (innerSize (node sz e delta ch) : ℝ) =
        ∑ j ∈ Finset.range (height (node sz e delta ch) + 1),
          (innerSizeAt (node sz e delta ch) j : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) hEq
      simpa using h
    rw [hsum_cast]
    let Ereal : ℝ := (e : ℝ)
    have hER : (1 : ℝ) ≤ Ereal := by
      dsimp [Ereal]
      exact_mod_cast hE
    have hsize0 : (0 : ℝ) ≤ (sz : ℝ) := by positivity
    have hlevel : ∀ j ∈ Finset.range (height (node sz e delta ch) + 1),
        ((innerSizeAt (node sz e delta ch) j : ℕ) : ℝ) ≤
          min (sz : ℝ) (Ereal * (sz : ℝ) * ((7 : ℝ) / 8) ^ j) := by
      intro j hj
      have h1 : (innerSizeAt (node sz e delta ch) j : ℝ) ≤
          size (node sz e delta ch) := by
        exact_mod_cast innerSizeAt_le_size j (node sz e delta ch) hgoodNode
      have hszE : size (node sz e delta ch) = sz := by simp [size]
      rw [hszE] at h1
      have h2 := innerSizeAt_le_e_level j (node sz e delta ch) hgoodNode
      have he_le := eAtDepth_le_E j (node sz e delta ch) hgoodNode
      have heR : (eAtDepth (node sz e delta ch) j : ℝ) ≤ Ereal := by
        dsimp [Ereal]
        exact_mod_cast he_le
      have hsz0 : (0 : ℝ) ≤ (sz : ℝ) := by positivity
      have hrj0 : 0 ≤ ((7 : ℝ) / 8) ^ j := by positivity
      have h2' : (eAtDepth (node sz e delta ch) j : ℝ) *
            (size (node sz e delta ch) : ℝ) * ((7 : ℝ) / 8) ^ j ≤
          Ereal * (sz : ℝ) * ((7 : ℝ) / 8) ^ j := by
        have hszE2 : (size (node sz e delta ch) : ℝ) = (sz : ℝ) := by
          rw [show size (node sz e delta ch) = sz by simp [size]]
        rw [hszE2]
        gcongr
      have h2'' : (innerSizeAt (node sz e delta ch) j : ℝ) ≤
          Ereal * (sz : ℝ) * ((7 : ℝ) / 8) ^ j := h2.trans h2'
      exact le_min h1 h2''
    have hsum_le : ∑ j ∈ Finset.range (height (node sz e delta ch) + 1),
        (innerSizeAt (node sz e delta ch) j : ℝ) ≤
        ∑ j ∈ Finset.range (height (node sz e delta ch) + 1),
          min (sz : ℝ) (Ereal * (sz : ℝ) * ((7 : ℝ) / 8) ^ j) :=
      Finset.sum_le_sum hlevel
    have hmin_eq : ∀ j : ℕ,
        min (sz : ℝ) (Ereal * (sz : ℝ) * ((7 : ℝ) / 8) ^ j) =
          (sz : ℝ) * min (1 : ℝ) (Ereal * ((7 : ℝ) / 8) ^ j) := by
      intro j
      have h := mul_min_one_eq_min (s := (sz : ℝ))
        (a := Ereal * ((7 : ℝ) / 8) ^ j) hsize0
      have h2 : (sz : ℝ) * (Ereal * ((7 : ℝ) / 8) ^ j) =
          Ereal * (sz : ℝ) * ((7 : ℝ) / 8) ^ j := by ring
      rw [← h2]
      exact h.symm
    calc ∑ j ∈ Finset.range (height (node sz e delta ch) + 1),
          (innerSizeAt (node sz e delta ch) j : ℝ)
        ≤ ∑ j ∈ Finset.range (height (node sz e delta ch) + 1),
            min (sz : ℝ) (Ereal * (sz : ℝ) * ((7 : ℝ) / 8) ^ j) := hsum_le
      _ = ∑ j ∈ Finset.range (height (node sz e delta ch) + 1),
            (sz : ℝ) * min (1 : ℝ) (Ereal * ((7 : ℝ) / 8) ^ j) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hmin_eq j
      _ = (sz : ℝ) * ∑ j ∈ Finset.range (height (node sz e delta ch) + 1),
            min (1 : ℝ) (Ereal * ((7 : ℝ) / 8) ^ j) := by
            rw [Finset.mul_sum]
      _ ≤ (sz : ℝ) * ((26 / 5 : ℝ) * Real.logb 2 Ereal + 8) := by
            apply mul_le_mul_of_nonneg_left
            · exact geometric_min_sum_le_log2 hER _
            · exact hsize0
      _ = (size (node sz e delta ch) : ℝ) *
            ((26 / 5 : ℝ) * Real.logb 2 ((node sz e delta ch).E : ℝ) + 8) := by
            simp [size, E, Ereal]

lemma linCost_le {t : NumTree} (hgood : t.Good) (hE : 1 ≤ t.E) :
    linCost t ≤ (t.size : ℝ) * (24 * Real.logb 2 ((t.E : ℝ)) + 42) := by
  have hlin := linCost_eq t
  have hinner := innerSize_le_size_mul_log hgood hE
  have hleaf := leafZeroSize_le_size t hgood
  have hsize0 : (0 : ℝ) ≤ (t.size : ℝ) := by positivity
  have hE1R : (1 : ℝ) ≤ (t.E : ℝ) := by exact_mod_cast hE
  have hlog0 : 0 ≤ Real.logb 2 ((t.E : ℝ)) :=
    Real.logb_nonneg (by norm_num) hE1R
  have hleafR : (leafZeroSize t : ℝ) ≤ (t.size : ℝ) := by exact_mod_cast hleaf
  have hmulInner : (23 / 5 : ℝ) * (innerSize t : ℝ) ≤
      (23 / 5 : ℝ) * ((t.size : ℝ) *
        ((26 / 5 : ℝ) * Real.logb 2 ((t.E : ℝ)) + 8)) := by
    apply mul_le_mul_of_nonneg_left hinner
    norm_num
  have hcomb : linCost t ≤
      (23 / 5 : ℝ) * ((t.size : ℝ) *
        ((26 / 5 : ℝ) * Real.logb 2 ((t.E : ℝ)) + 8)) + (t.size : ℝ) := by
    rw [hlin]
    linarith
  have hcoef : (23 / 5 : ℝ) * ((26 / 5 : ℝ) * Real.logb 2 ((t.E : ℝ)) + 8) + 1 ≤
      24 * Real.logb 2 ((t.E : ℝ)) + 42 := by
    nlinarith [hlog0]
  calc linCost t
      ≤ (23 / 5 : ℝ) * ((t.size : ℝ) *
          ((26 / 5 : ℝ) * Real.logb 2 ((t.E : ℝ)) + 8)) + (t.size : ℝ) := hcomb
    _ = (t.size : ℝ) * ((23 / 5 : ℝ) *
          ((26 / 5 : ℝ) * Real.logb 2 ((t.E : ℝ)) + 8) + 1) := by ring
    _ ≤ (t.size : ℝ) * (24 * Real.logb 2 ((t.E : ℝ)) + 42) :=
        mul_le_mul_of_nonneg_left hcoef hsize0

lemma total_bound {t : NumTree} (hgood : t.Good) (hE : 1 ≤ t.E) :
    linCost t + quadCost t ≤
      (t.size : ℝ) * (24 * Real.logb 2 ((t.E : ℝ)) + 42) +
        12 * ((t.E : ℝ)) ^ 2 := by
  have h1 := linCost_le hgood hE
  have h2 := quadCost_le t hgood
  linarith


end NumTree

open NumTree
lemma starDefect_eq_zero_of_card_le_one {n K : ℕ}
    (S : Finset (ArrVertex n K)) (hcard : S.card ≤ 1) :
    starDefect S = 0 := by
  have hdef : Claims.PaperLevel.defect S = 0 := by
    unfold Claims.PaperLevel.defect
    by_cases h0 : S.card = 0
    · have hS : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS
      simp
    · have h1 : S.card = 1 := by omega
      obtain ⟨v, hsingle⟩ := Finset.card_eq_one.mp h1
      have hU : sum_unique_roots S = K := by
        rw [sum_unique_roots_eq_sum]
        calc ∑ p : Fin K, unique_roots p S = ∑ p : Fin K, 1 := by
              apply Finset.sum_congr rfl
              intro p hp
              simp [unique_roots, hsingle]
          _ = K := by simp
      rw [hU, h1]
      simp
  have hE : E_seq S.card = 0 := by
    have hcard0or1 : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcard0or1 with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; simp [E_seq, popcount]
  unfold starDefect
  rw [hdef, hE]

lemma starDefect_zero_cross_collisions_le_card {n K : ℕ}
    (S : Finset (ArrVertex n K)) (hE0 : starDefect S = 0) :
    cross_collisions S ≤ S.card := by
  by_cases hK : K = 0
  · subst K
    have hXle := cross_collision_bound_factor_one S
    have hcard : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    have hzero : S.card * S.card - S.card = 0 := by
      have : S.card = 0 ∨ S.card = 1 := by omega
      rcases this with h | h <;> simp [h]
    omega
  · have hK1 : 1 ≤ K := by omega
    have hD : Claims.PaperLevel.defect S = E_seq S.card := by
      have h := starDefect_add_defect S
      unfold starDefect at hE0
      omega
    have hRbound : S.card ≤ 3 * 2 ^ (K - 1) :=
      defect_eq_E_seq_le_three_two_pow hK1 S rfl hD
    have h3 := three_mul_cross_collisions_le hK1 hRbound S rfl hD
    omega
lemma list_sum_ofFn {α : Type*} [AddCommMonoid α] {N : ℕ} (f : Fin N → α) :
    (List.ofFn f).sum = ∑ s : Fin N, f s := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ]
      congr 1
      exact ih (fun i : Fin N => f i.succ)

lemma list_sum_map_ofFn {α β : Type*} [AddCommMonoid β] {N : ℕ}
    (f : Fin N → α) (g : α → β) :
    ((List.ofFn f).map g).sum = ∑ s : Fin N, g (f s) := by
  rw [List.map_ofFn]
  exact list_sum_ofFn (g ∘ f)

theorem exists_numTree_aux :
    ∀ R : ℕ, ∀ {n K : ℕ} (S : Finset (ArrVertex n K)),
      S.card = R →
      ∃ t : NumTree, t.Good ∧ t.size = S.card ∧ t.E = starDefect S ∧
        (cross_collisions S : ℝ) ≤ linCost t + quadCost t := by
  intro R
  induction R using Nat.strong_induction_on with
  | ind R ih =>
      intro n K S hScard
      by_cases hE0 : starDefect S = 0
      · refine ⟨NumTree.leafZero S.card, by simp [NumTree.Good], rfl, ?_, ?_⟩
        · simp [NumTree.E, hE0]
        · have hX := starDefect_zero_cross_collisions_le_card S hE0
          have hXr : (cross_collisions S : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hX
          simpa [NumTree.linCost, NumTree.quadCost] using hXr
      · have hEpos : 1 ≤ starDefect S := by omega
        have hcard2 : 2 ≤ S.card := by
          by_contra hlt
          have hle : S.card ≤ 1 := by omega
          exact hE0 (starDefect_eq_zero_of_card_le_one S hle)
        by_cases hdom : ∀ q : Fin K, ∃ s : Fin n,
            8 * (S.filter (fun v => ¬ v.1 q = s)).card < S.card
        · refine ⟨NumTree.leafPos S.card (starDefect S), by simp [NumTree.Good], rfl, rfl, ?_⟩
          have hstar := dominated_starDefect_lower S hcard2 hdom
          have hXle := cross_collision_bound_factor_one S
          have hXsqN : cross_collisions S ≤ S.card ^ 2 := by
            have h := le_trans hXle (Nat.sub_le _ _)
            simpa [pow_two] using h
          have hXsq : (cross_collisions S : ℝ) ≤ (S.card : ℝ) ^ 2 := by
            exact_mod_cast hXsqN
          have hEdge : (0 : ℝ) ≤ (starDefect S : ℝ) := by positivity
          have hRge : (0 : ℝ) ≤ (29 : ℝ) / 100 * (S.card : ℝ) := by positivity
          have hsq := mul_le_mul hstar hstar hRge hEdge
          have h12 : (cross_collisions S : ℝ) ≤
              12 * (starDefect S : ℝ) ^ 2 := by
            nlinarith [hXsq, hsq]
          simpa [NumTree.linCost, NumTree.quadCost] using h12
        · push Not at hdom
          obtain ⟨q, hq⟩ := hdom
          have hq' : ∀ s : Fin n, S.card ≤
              8 * (S.filter (fun v => ¬ v.1 q = s)).card := by
            intro s
            have hs := hq s
            simpa [Ne] using hs
          have hKpos : 0 < K := by
            have := q.isLt
            omega
          obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
          subst K
          let S' : Finset (ArrVertex n (K' + 1)) := rotToLast q S
          have hS'_card : S'.card = S.card := by
            dsimp [S']
            simp [rotToLast]
          have hstarS' : starDefect S' = starDefect S := by
            dsimp [S']
            exact starDefect_rotToLast q S
          have hXrot : cross_collisions S' = cross_collisions S := by
            dsimp [S']
            exact cross_collisions_rotToLast q S
          have hn_pos : 0 < n := by
            by_contra hn
            have hn0 : n = 0 := by omega
            subst n
            have hSempty : S = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro v hv
              exact Fin.elim0 (v.1 (Fin.last K'))
            have : S.card = 0 := by rw [hSempty]; simp
            omega
          have hMrot : 8 * maxSliceSize S' ≤ 7 * S.card := by
            dsimp [S']
            exact maxSliceSize_rotToLast_of_not_dominated S q hn_pos hq'
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hS'_cardm : S'.card = R := by rw [hS'_card, hScard]
          have hMrot' : 8 * maxSliceSize S' ≤ 7 * S'.card := by
            rw [hS'_card]
            exact hMrot
          have hneS' : S'.Nonempty :=
            Finset.card_pos.mp (by rw [hS'_card]; omega : 0 < S'.card)
          obtain ⟨v0, hv0⟩ := hneS'
          have hKm : K' ≤ m := by
            have hc := Fintype.card_le_of_injective v0.1 v0.2
            simpa using hc
          let Q : Fin (m + 1) → Finset (ArrVertex m K') := fun s =>
            restrictFinset s (sliceAt S' s) (fun _ hx => sliceAt_avoids S' s hx)
          have hQcard : ∀ s : Fin (m + 1),
              (Q s).card = (sliceAt S' s).card := fun s =>
            card_restrictFinset s (sliceAt S' s) (fun _ hx => sliceAt_avoids S' s hx)
          have hQstar : ∀ s : Fin (m + 1),
              starDefect (Q s) = starDefect (sliceAt S' s) := fun s =>
            starDefect_restrictFinset s (sliceAt S' s) (fun _ hx => sliceAt_avoids S' s hx)
          have hQcross : ∀ s : Fin (m + 1),
              cross_collisions (Q s) = cross_collisions (sliceAt S' s) := fun s =>
            cross_collisions_restrictFinset s (sliceAt S' s)
              (fun _ hx => sliceAt_avoids S' s hx) hKm
          have hslice_lt : ∀ s : Fin (m + 1),
              (sliceAt S' s).card < R := by
            intro s
            have hle := slice_card_le_max S' s
            have h8 : 8 * (sliceAt S' s).card ≤ 7 * R := by
              calc 8 * (sliceAt S' s).card
                  ≤ 8 * maxSliceSize S' := Nat.mul_le_mul_left 8 hle
                _ ≤ 7 * S'.card := hMrot'
                _ = 7 * R := by rw [hS'_cardm]
            omega
          have hQlt : ∀ s : Fin (m + 1), (Q s).card < R := by
            intro s
            rw [hQcard s]
            exact hslice_lt s
          have hchildEx : ∀ s : Fin (m + 1), ∃ t : NumTree,
              t.Good ∧ t.size = (Q s).card ∧ t.E = starDefect (Q s) ∧
                (cross_collisions (Q s) : ℝ) ≤ linCost t + quadCost t := by
            intro s
            exact ih (Q s).card (hQlt s) (Q s) rfl
          let childFn : Fin (m + 1) → NumTree := fun s =>
            Classical.choose (hchildEx s)
          have hchildSpec : ∀ s : Fin (m + 1),
              (childFn s).Good ∧ (childFn s).size = (Q s).card ∧
                (childFn s).E = starDefect (Q s) ∧
                (cross_collisions (Q s) : ℝ) ≤
                  linCost (childFn s) + quadCost (childFn s) := fun s =>
            Classical.choose_spec (hchildEx s)
          let children : List NumTree := List.ofFn childFn
          let delta : ℕ := starDeltaLast S'
          let root : NumTree := NumTree.node S.card (starDefect S) delta children
          have hchildren_good : ∀ t ∈ children, t.Good := by
            intro t ht
            obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ht
            exact (hchildSpec s).1
          have hchildren_size_sum : (children.map NumTree.size).sum = S.card := by
            dsimp [children]
            rw [list_sum_map_ofFn]
            calc ∑ s : Fin (m + 1), NumTree.size (childFn s)
                = ∑ s : Fin (m + 1), (Q s).card := by
                    apply Finset.sum_congr rfl
                    intro s hs
                    exact (hchildSpec s).2.1
              _ = ∑ s : Fin (m + 1), (sliceAt S' s).card := by
                    apply Finset.sum_congr rfl
                    intro s hs
                    exact hQcard s
              _ = S'.card := sum_card_sliceAt S'
              _ = S.card := hS'_card
          have hchildren_E_sum : (children.map NumTree.E).sum =
              ∑ s : Fin (m + 1), starDefect (sliceAt S' s) := by
            dsimp [children]
            rw [list_sum_map_ofFn]
            apply Finset.sum_congr rfl
            intro s hs
            rw [(hchildSpec s).2.2.1, hQstar s]
          have hchildren_ratio : ∀ t ∈ children, 8 * t.size ≤ 7 * S.card := by
            intro t ht
            obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ht
            have hs := (hchildSpec s).2.1
            have hle := slice_card_le_max S' s
            have h1 : 8 * (childFn s).size ≤ 7 * R := by
              rw [hs, hQcard s]
              calc 8 * (sliceAt S' s).card
                  ≤ 8 * maxSliceSize S' := Nat.mul_le_mul_left 8 hle
                _ ≤ 7 * S'.card := hMrot'
                _ = 7 * R := by rw [hS'_cardm]
            rw [hScard]
            exact h1
          have hroot_good : root.Good := by
            dsimp [root]
            simp only [NumTree.Good]
            refine ⟨hEpos, ?_, ?_, hchildren_good, hchildren_ratio⟩
            · rw [hchildren_size_sum]
            · rw [hchildren_E_sum]
              rw [← hstarS']
              exact (starDefect_last_decomposition S').symm
          have hroot_size : root.size = S.card := by simp [root, NumTree.size]
          have hroot_E : root.E = starDefect S := by simp [root, NumTree.E]
          -- cost inequality
          have hsumChild : ∑ s : Fin (m + 1),
                (cross_collisions (Q s) : ℝ) ≤
              ∑ s : Fin (m + 1),
                (linCost (childFn s) + quadCost (childFn s)) := by
            apply Finset.sum_le_sum
            intro s hs
            exact (hchildSpec s).2.2.2
          have hrec := cross_collisions_slice_recurrence S'
          have hLboundNat := sliceBoundary_sum_le_scaled S'
            (by omega : 1 ≤ S'.card)
          have hLreal : ((∑ s : Fin (m + 1),
                (sliceBoundary s (sliceAt S' s) ∩ projectionPool S').card : ℕ) : ℝ) ≤
              (23 / 5 : ℝ) * (S.card : ℝ) +
                9 * (delta : ℝ) * (starDefect S : ℝ) := by
            have h5 : (5 : ℝ) * ((∑ s : Fin (m + 1),
                (sliceBoundary s (sliceAt S' s) ∩ projectionPool S').card : ℕ) : ℝ) ≤
                23 * (S'.card : ℝ) + 45 * (delta : ℝ) * (starDefect S' : ℝ) := by
              have h := hLboundNat
              have h' : (5 * (∑ s : Fin (m + 1),
                  (sliceBoundary s (sliceAt S' s) ∩ projectionPool S').card) : ℕ) ≤
                  23 * S'.card + 45 * starDeltaLast S' * starDefect S' := by
                simpa [Nat.mul_assoc] using h
              exact_mod_cast h'
            have hcardeq : (S'.card : ℝ) = (S.card : ℝ) := by
              exact_mod_cast hS'_card
            have hstareq : (starDefect S' : ℝ) = (starDefect S : ℝ) := by
              exact_mod_cast hstarS'
            rw [hcardeq, hstareq] at h5
            nlinarith [h5]
          have hsumChildListLin : (children.map NumTree.linCost).sum =
              ∑ s : Fin (m + 1), linCost (childFn s) := by
            dsimp [children]
            exact list_sum_map_ofFn childFn NumTree.linCost
          have hsumChildListQuad : (children.map NumTree.quadCost).sum =
              ∑ s : Fin (m + 1), quadCost (childFn s) := by
            dsimp [children]
            exact list_sum_map_ofFn childFn NumTree.quadCost
          have hroot_cost : linCost root + quadCost root =
              (23 / 5 : ℝ) * (S.card : ℝ) +
                9 * (delta : ℝ) * (starDefect S : ℝ) +
                ∑ s : Fin (m + 1),
                  (linCost (childFn s) + quadCost (childFn s)) := by
            dsimp [root]
            simp only [NumTree.linCost, NumTree.quadCost]
            rw [hsumChildListLin, hsumChildListQuad]
            rw [Finset.sum_add_distrib]
            ring
          have hXreal : (cross_collisions S : ℝ) =
              (∑ s : Fin (m + 1), (cross_collisions (Q s) : ℝ)) +
                ((∑ s : Fin (m + 1),
                  (sliceBoundary s (sliceAt S' s) ∩ projectionPool S').card : ℕ) : ℝ) := by
            rw [← hXrot, hrec]
            dsimp [Q]
            push_cast
            ring
          have hcost : (cross_collisions S : ℝ) ≤ linCost root + quadCost root := by
            calc (cross_collisions S : ℝ)
                = (∑ s : Fin (m + 1), (cross_collisions (Q s) : ℝ)) +
                    ((∑ s : Fin (m + 1),
                      (sliceBoundary s (sliceAt S' s) ∩ projectionPool S').card : ℕ) : ℝ) := hXreal
              _ ≤ (∑ s : Fin (m + 1),
                      (linCost (childFn s) + quadCost (childFn s))) +
                    ((23 / 5 : ℝ) * (S.card : ℝ) +
                      9 * (delta : ℝ) * (starDefect S : ℝ)) :=
                  add_le_add hsumChild hLreal
              _ = linCost root + quadCost root := by
                  rw [hroot_cost]
                  ring
          exact ⟨root, hroot_good, hroot_size, hroot_E, hcost⟩

theorem cross_collisions_tree_bound {n K : ℕ}
    (S : Finset (ArrVertex n K)) (hE : 1 ≤ starDefect S) :
    (cross_collisions S : ℝ) ≤
      (S.card : ℝ) * (24 * Real.logb 2 ((starDefect S : ℝ)) + 42) +
        12 * ((starDefect S : ℝ)) ^ 2 := by
  obtain ⟨t, hgood, hsize, hEeq, hXle⟩ := exists_numTree_aux S.card S rfl
  have hEposT : 1 ≤ t.E := by
    rw [hEeq]
    exact hE
  have hbound := NumTree.total_bound hgood hEposT
  have hcomb : (cross_collisions S : ℝ) ≤
      (t.size : ℝ) * (24 * Real.logb 2 ((t.E : ℝ)) + 42) +
        12 * ((t.E : ℝ)) ^ 2 := hXle.trans hbound
  simpa [hsize, hEeq] using hcomb

/-- **Theorem 2 (log-free bound in the ternary band).** For `K ≥ 1` and
`|S| ≤ 3 · 2^(K−1)`, with ordinary deficit `Δ ≥ 1`,
`X(S) ≤ |S| (24 log₂ Δ + 42) + 12 Δ²`. -/
theorem theorem2_logfree {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K))
    (hband : S.card ≤ 3 * 2 ^ (K - 1))
    (hDelta : 1 ≤ sum_unique_roots S - sigma K S.card) :
    (cross_collisions S : ℝ) ≤
      (S.card : ℝ) * (24 * Real.logb 2
        ((sum_unique_roots S - sigma K S.card : ℕ) : ℝ) + 42) +
      12 * (((sum_unique_roots S - sigma K S.card : ℕ) : ℝ)) ^ 2 := by
  have hR1 : 1 ≤ S.card := by
    by_contra h
    have h0 : S.card = 0 := by omega
    have hu : sum_unique_roots S = 0 := by
      rw [Finset.card_eq_zero.mp h0, sum_unique_roots_eq_sum]
      simp [unique_roots]
    have hs : sigma K S.card = 0 := by
      rw [h0]
      exact sigma_zero K
    omega
  have hEq := delta_eq_starDefect_of_ternary hK S hR1 hband
  have hEstar : 1 ≤ starDefect S := by
    rw [← hEq]
    exact hDelta
  have h := cross_collisions_tree_bound S hEstar
  rw [← hEq] at h
  exact h
lemma four_logb_two_le_seven_mul_pred {d : ℕ} (hd : 1 ≤ d) :
    4 * Real.logb 2 (d : ℝ) ≤ 7 * ((d : ℝ) - 1) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog := Real.log_le_sub_one_of_pos hdpos
  have hlog2ge : (4 : ℝ) / 7 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hdm1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h4 : (4 : ℝ) ≤ 7 * Real.log 2 := by nlinarith [hlog2ge]
  have hmain : 4 * Real.log (d : ℝ) ≤ 7 * ((d : ℝ) - 1) * Real.log 2 := by
    calc 4 * Real.log (d : ℝ) ≤ 4 * ((d : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hlog (by norm_num)
      _ ≤ 7 * ((d : ℝ) - 1) * Real.log 2 := by nlinarith [h4, hdm1]
  unfold Real.logb
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show 4 * (Real.log (d : ℝ) / Real.log 2) =
      (4 * Real.log (d : ℝ)) / Real.log 2 by ring]
  rw [div_le_iff₀ hlog2pos]
  linarith [hmain]

/-- **Corollary 3(a).** In the ternary band `R ≤ 3 · 2^(K−1)`,
`μ*(K,R) ≤ 54 R`. -/
theorem slopeThreshold_le_fifty_four {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hband : R ≤ 3 * 2 ^ (K - 1)) :
    slopeThreshold K R ≤ 54 * R := by
  apply slopeThreshold_min
  intro d hfeas hlt
  obtain ⟨W, hWcard, hWdef, hWX⟩ := feasibleDefect_of_mem_collisionMax hfeas
  let Δ : ℕ := maxRealizedDefect K R - d
  have hΔpos : 1 ≤ Δ := by dsimp [Δ]; omega
  have hDeltaEq : Δ = sum_unique_roots W - sigma K R := by
    have hUleW := sum_unique_roots_le_card_mul W
    have hUle : sum_unique_roots W ≤ R * K := by
      rwa [hWcard] at hUleW
    have hsigW := sigma_le_sum_unique_roots W
    have hsig : sigma K R ≤ sum_unique_roots W := by
      rwa [hWcard] at hsigW
    have hcomm : R * K = K * R := Nat.mul_comm R K
    dsimp [Δ]
    rw [maxRealizedDefect_eq_cube hK hR]
    unfold cube
    unfold DefectVal at hWdef
    omega
  have hDeltaW : 1 ≤ sum_unique_roots W - sigma K W.card := by
    rw [hWcard]
    rw [← hDeltaEq]
    exact hΔpos
  have hthm2 := theorem2_logfree hK W
    (by rw [hWcard]; exact hband) hDeltaW
  have hbound : (cross_collisions W : ℝ) ≤
      (R : ℝ) * (24 * Real.logb 2 ((Δ : ℝ)) + 42) + 12 * ((Δ : ℝ)) ^ 2 := by
    rw [hWcard, ← hDeltaEq] at hthm2
    exact hthm2
  have hNat : cross_collisions W ≤ 54 * R * Δ := by
    by_cases hle : Δ ≤ R
    · have hlog := four_logb_two_le_seven_mul_pred hΔpos
      have hRreal : (0 : ℝ) ≤ (R : ℝ) := by positivity
      have h24 := mul_le_mul_of_nonneg_left hlog hRreal
      have hDreal : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔpos
      have hleR : (Δ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hle
      have hreal : (cross_collisions W : ℝ) ≤ 54 * (R : ℝ) * (Δ : ℝ) := by
        nlinarith [hbound, h24, hDreal, hleR, hRreal]
      have hreal' : (cross_collisions W : ℝ) ≤ ((54 * R * Δ : ℕ) : ℝ) := by
        push_cast
        exact hreal
      exact_mod_cast hreal'
    · have hRleD : R ≤ Δ := by omega
      have hXle := cross_collision_bound_factor_one W
      have hXsq : cross_collisions W ≤ R * R := by
        have h := hXle
        rw [hWcard] at h
        exact le_trans h (Nat.sub_le _ _)
      have hRR : R * R ≤ R * Δ := Nat.mul_le_mul_left R hRleD
      have hDelta_le : R * Δ ≤ 54 * R * Δ := by
        have h := Nat.mul_le_mul_right (R * Δ) (by norm_num : 1 ≤ 54)
        simpa [Nat.mul_assoc] using h
      exact (hXsq.trans hRR).trans hDelta_le
  have hcoll : collisionMax K R d ≤ 54 * R * Δ := by
    rw [← hWX]
    exact hNat
  have hcoll2 : collisionMax K R d ≤ 54 * R * (maxRealizedDefect K R - d) := by
    simpa [Δ] using hcoll
  exact hcoll2.trans (Nat.le_add_left _ _)

end

end Arrangement

import Arrangement.HullSliceRecurrence
import Arrangement.FractureGap

/-!
# Slice-recursion upper bound for the maximum defect

`Fb K R` is the slice recursion
`F_0 = 0`, `F_{K+1}(R) = max_{a ≥ 1} F_K(a) + G(R-a, a) + (R-a)`,
where `G(m, c)` is the best `Σ F_K(aᵢ)` over partitions of `m` into parts `≤ c`.
`defect_le_Fb` proves `defect S ≤ Fb K |S|` for every `S ⊆ A(n,K)` from the exact
slice recurrence and `|P| ≥ max slice`.  Equality (nested child maximizers) is separate.
Numerically `Fb` matches the exact maximum defect for K = 2 (R ≤ 8) and K = 3 (R ≤ 40);
see `src/slice_defect_recursion.cpp` and `src/plane_partition_defect.cpp`.
-/

namespace Arrangement

open Finset

/-- Best `Σ f(aᵢ)` over partitions of `m` into parts of size `≤ c`. -/
def Gp (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | (m + 1), c =>
    (Finset.Icc 1 (min c (m + 1))).attach.sup (fun a => f a.1 + Gp f (m + 1 - a.1) a.1)
decreasing_by
  have := Finset.mem_Icc.mp a.2
  simp_wf
  omega

lemma Gp_succ (f : ℕ → ℕ) (m c : ℕ) :
    Gp f (m + 1) c =
      (Finset.Icc 1 (min c (m + 1))).attach.sup
        (fun a => f a.1 + Gp f (m + 1 - a.1) a.1) := by
  rw [Gp]

lemma Gp_ge (f : ℕ → ℕ) {m c a : ℕ} (ha1 : 1 ≤ a) (hac : a ≤ c) (ham : a ≤ m) :
    f a + Gp f (m - a) a ≤ Gp f m c := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Gp_succ]
  have hmem : a ∈ Finset.Icc 1 (min c (m' + 1)) :=
    Finset.mem_Icc.mpr ⟨ha1, le_min hac ham⟩
  exact Finset.le_sup (f := fun x : {x // x ∈ Finset.Icc 1 (min c (m' + 1))} =>
    f x.1 + Gp f (m' + 1 - x.1) x.1) (Finset.mem_attach _ ⟨a, hmem⟩)

/-- A sum of `f(aᵢ)` with parts `≤ c` is at most the partition optimum. -/
lemma sum_le_Gp {ι : Type*} [DecidableEq ι] (f : ℕ → ℕ) (hf : f 0 = 0) :
    ∀ (N : ℕ) (T : Finset ι) (a : ι → ℕ) (c : ℕ), T.card = N →
      (∀ i ∈ T, a i ≤ c) → ∑ i ∈ T, f (a i) ≤ Gp f (∑ i ∈ T, a i) c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro T a c hN hc
    by_cases hz : ∀ i ∈ T, a i = 0
    · have : ∑ i ∈ T, f (a i) = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hz i hi, hf])
      omega
    · push Not at hz
      obtain ⟨j, hjT, hj0⟩ := hz
      obtain ⟨t, htT, htmax⟩ := Finset.exists_max_image T a ⟨j, hjT⟩
      have ht1 : 1 ≤ a t := by
        have := htmax j hjT
        omega
      have hsplit := Finset.add_sum_erase T (fun i => f (a i)) htT
      have hsplit' := Finset.add_sum_erase T a htT
      have hcard : (T.erase t).card < N := by
        rw [Finset.card_erase_of_mem htT]
        have : 0 < T.card := Finset.card_pos.mpr ⟨t, htT⟩
        omega
      have hih := ih _ hcard (T.erase t) a (a t) rfl
        (fun i hi => htmax i (Finset.mem_of_mem_erase hi))
      have hle : a t ≤ ∑ i ∈ T, a i := by omega
      have hkey := Gp_ge f ht1 (hc t htT) hle
      have hrest : ∑ i ∈ T.erase t, a i = (∑ i ∈ T, a i) - a t := by omega
      rw [hrest] at hih
      omega

/-- The slice recursion for the maximum defect. -/
def Fb (f : ℕ → ℕ) (R : ℕ) : ℕ :=
  (Finset.Icc 1 R).sup (fun a1 => f a1 + Gp f (R - a1) a1 + (R - a1))

def Fk : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | (K + 1) => Fb (Fk K)

lemma Fk_zero_arg (K : ℕ) : Fk K 0 = 0 := by
  cases K <;> simp [Fk, Fb]

/-- **Upper bound.** Every `R`-set in `A(n,K)` has defect at most `Fk K R`. -/
theorem defect_le_Fk :
    ∀ (K : ℕ) {n : ℕ} (S : Finset (ArrVertex n K)),
      Claims.PaperLevel.defect S ≤ Fk K S.card := by
  intro K
  induction K with
  | zero =>
    intro n S
    unfold Claims.PaperLevel.defect
    simp [Fk]
  | succ k ih =>
    intro n S
    by_cases hS : S.card = 0
    · unfold Claims.PaperLevel.defect
      simp [hS]
    have hn : Nonempty (Fin n) := by
      obtain ⟨v, -⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS)
      exact ⟨v.1 ⟨k, by omega⟩⟩
    obtain ⟨t, -, htmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun s => (sliceAt S s).card) Finset.univ_nonempty
    set a1 := (sliceAt S t).card with ha1
    have hsum := sum_card_sliceAt S
    have ha1pos : 1 ≤ a1 := by
      by_contra hlt
      have h0 : ∀ s, (sliceAt S s).card = 0 := fun s => by
        have := htmax s (Finset.mem_univ s)
        omega
      simp [h0] at hsum
      omega
    have ha1R : a1 ≤ S.card := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun s => (sliceAt S s).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    have hrec := defect_slice_recurrence S
    have hpool : a1 ≤ (projectionPool S).card := card_sliceAt_le_pool S t
    have hpoolS := card_pool_le S
    -- slice defects
    have hslice : ∀ s, (sliceAt S s).card * k - sum_unique_roots (sliceAt S s) ≤
        Fk k (sliceAt S s).card := fun s => ih (sliceAt S s)
    have hSig : ∑ s : Fin n, ((sliceAt S s).card * k - sum_unique_roots (sliceAt S s)) ≤
        Fk k a1 + Gp (Fk k) (S.card - a1) a1 := by
      calc _ ≤ ∑ s : Fin n, Fk k (sliceAt S s).card := Finset.sum_le_sum (fun s _ => hslice s)
        _ = Fk k a1 + ∑ s ∈ Finset.univ.erase t, Fk k (sliceAt S s).card := by
            exact (Finset.add_sum_erase Finset.univ (fun s => Fk k (sliceAt S s).card)
              (Finset.mem_univ t)).symm
        _ ≤ Fk k a1 + Gp (Fk k) (∑ s ∈ Finset.univ.erase t, (sliceAt S s).card) a1 := by
            apply Nat.add_le_add_left
            exact sum_le_Gp (Fk k) (Fk_zero_arg k) _ _ (fun s => (sliceAt S s).card) a1 rfl
              (fun s hs => htmax s (Finset.mem_univ s))
        _ = Fk k a1 + Gp (Fk k) (S.card - a1) a1 := by
            have h := Finset.add_sum_erase Finset.univ (fun s => (sliceAt S s).card)
              (Finset.mem_univ t)
            congr 2
            omega
    unfold Claims.PaperLevel.defect
    have hfk : Fk (k + 1) S.card = Fb (Fk k) S.card := rfl
    rw [hfk, Fb]
    have hmem : a1 ∈ Finset.Icc 1 S.card := Finset.mem_Icc.mpr ⟨ha1pos, ha1R⟩
    have hle := Finset.le_sup (f := fun a => Fk k a + Gp (Fk k) (S.card - a) a + (S.card - a)) hmem
    omega

end Arrangement

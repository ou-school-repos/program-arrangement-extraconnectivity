import Arrangement.A2ProfileArith
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The edge-isoperimetric profile of `A(n,2)`

A set of vertices of `A(n,2)` is a zero-diagonal `n × n` matrix of zeros and
ones. `weight` is the sum of its squared row and column sums, and row filling
maximizes it at every size `R < n(n-1)`.
-/

set_option autoImplicit false

open Finset

namespace Arrangement.A2Profile

variable {n : ℕ}

def OffDiag (S : Finset (Fin n × Fin n)) : Prop := ∀ x ∈ S, x.1 ≠ x.2

def rowSet (S : Finset (Fin n × Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => (i, j) ∈ S

def colSet (S : Finset (Fin n × Fin n)) (j : Fin n) : Finset (Fin n) :=
  univ.filter fun i => (i, j) ∈ S

def weight (S : Finset (Fin n × Fin n)) : ℤ :=
  (∑ i, ((rowSet S i).card : ℤ) ^ 2) + ∑ j, ((colSet S j).card : ℤ) ^ 2

/-- The matrix with the prescribed rows. -/
def ofRows (B : Fin n → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun x => x.2 ∈ B x.1

@[simp] lemma rowSet_ofRows (B : Fin n → Finset (Fin n)) (i : Fin n) :
    rowSet (ofRows B) i = B i := by
  ext j; simp [rowSet, ofRows]

lemma card_eq_sum_rows (S : Finset (Fin n × Fin n)) :
    S.card = ∑ i, (rowSet S i).card := by
  have h : S = univ.filter (fun x => x ∈ S) := by ext; simp
  conv_lhs => rw [h]
  unfold rowSet
  simp only [card_filter]
  rw [← univ_product_univ, sum_product]

lemma card_eq_sum_cols (S : Finset (Fin n × Fin n)) :
    S.card = ∑ j, (colSet S j).card := by
  have h : S = univ.filter (fun x => x ∈ S) := by ext; simp
  conv_lhs => rw [h]
  unfold colSet
  simp only [card_filter]
  rw [← univ_product_univ, sum_product_right]

lemma sum_cols_eq_sum_rows (S : Finset (Fin n × Fin n)) (J : Finset (Fin n)) :
    ∑ j ∈ J, (colSet S j).card = ∑ i, (rowSet S i ∩ J).card := by
  have h : ∀ i, rowSet S i ∩ J = J.filter (fun j => (i, j) ∈ S) := by
    intro i; ext j; simp [rowSet, and_comm]
  simp only [h, colSet, card_filter]
  rw [sum_comm]

lemma rowSet_subset {S : Finset (Fin n × Fin n)} (hS : OffDiag S) (i : Fin n) :
    rowSet S i ⊆ univ.erase i := by
  intro j hj
  have := hS _ (mem_filter.mp hj).2
  exact mem_erase.mpr ⟨Ne.symm this, mem_univ _⟩

lemma card_rowSet_le {S : Finset (Fin n × Fin n)} (hS : OffDiag S) (i : Fin n) :
    (rowSet S i).card ≤ n - 1 := by
  have := card_le_card (rowSet_subset hS i)
  rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this

/-- The `a` largest elements of a finite set. -/
lemma exists_top (E : Finset (Fin n)) (a : ℕ) (ha : a ≤ E.card) :
    ∃ B ⊆ E, B.card = a ∧ ∀ x ∈ B, ∀ y ∈ E, y ∉ B → y < x := by
  induction a generalizing E with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ a ih =>
    have hne : E.Nonempty := card_pos.mp (by omega)
    have hcard := card_erase_of_mem (E.max'_mem hne)
    obtain ⟨B, hBE, hBc, hB⟩ := ih (E.erase (E.max' hne)) (by omega)
    have hnot : E.max' hne ∉ B := fun h => (mem_erase.mp (hBE h)).1 rfl
    refine ⟨insert (E.max' hne) B,
      insert_subset (E.max'_mem hne) (hBE.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hnot, hBc], fun x hx y hy hyB => ?_⟩
    rw [mem_insert, not_or] at hyB
    rcases mem_insert.mp hx with rfl | hx
    · exact lt_of_le_of_ne (E.le_max' y hy) hyB.1
    · exact hB x hx y (mem_erase.mpr ⟨hyB.1, hy⟩) hyB.2

/-- The largest elements meet an upper set as much as possible. -/
lemma card_top_inter {E B T : Finset (Fin n)} (hBE : B ⊆ E)
    (hB : ∀ x ∈ B, ∀ y ∈ E, y ∉ B → y < x)
    (hT : ∀ x ∈ T, ∀ y, x ≤ y → y ∈ T) :
    (B ∩ T).card = min B.card (E ∩ T).card := by
  by_cases h : E ∩ T ⊆ B
  · have heq : B ∩ T = E ∩ T :=
      Subset.antisymm (inter_subset_inter_right hBE) (subset_inter h inter_subset_right)
    have := card_le_card h
    rw [heq]
    omega
  · obtain ⟨y, hy, hyB⟩ := not_subset.mp h
    obtain ⟨hyE, hyT⟩ := mem_inter.mp hy
    have hBT : B ⊆ T := fun x hx => hT y hyT x (hB x hx y hyE hyB).le
    have := card_le_card (subset_inter hBE hBT)
    rw [inter_eq_left.mpr hBT]
    omega

/-- Abel summation: a nondecreasing weight pairs nonnegatively with a sequence
of total zero whose upper tails are nonnegative. -/
lemma sum_mul_nonneg_of_tails : ∀ (m : ℕ) (d c : Fin m → ℤ), Monotone c →
    (∀ i, 0 ≤ c i) → (∀ k : Fin m, 0 ≤ ∑ j ∈ Ici k, d j) →
    0 ≤ ∑ j, d j * c j := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro d c hc h0 htail
    have hsplit : ∑ j, d j * c j =
        (∑ j, d j) * c 0 + ∑ j : Fin m, d j.succ * (c j.succ - c 0) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ d, add_mul, sum_mul]
      simp only [mul_sub, sum_sub_distrib]
      ring
    have hall : 0 ≤ ∑ j, d j := by
      have h := htail 0
      have huniv : Ici (0 : Fin (m + 1)) = univ := by
        ext j; simp
      rwa [huniv] at h
    have hrest : 0 ≤ ∑ j : Fin m, d j.succ * (c j.succ - c 0) := by
      refine ih _ _ (fun a b hab => ?_) (fun i => ?_) (fun k => ?_)
      · exact sub_le_sub_right (hc (Fin.succ_le_succ_iff.mpr hab)) _
      · exact sub_nonneg.mpr (hc (Fin.zero_le _))
      · have h := htail k.succ
        rwa [← Fin.map_succEmb_Ici, sum_map] at h
    rw [hsplit]
    exact add_nonneg (mul_nonneg hall (h0 0)) hrest

/-- Karamata for squares: dominating every `k`-subset by the last `k` entries
dominates the sum of squares. -/
lemma sum_sq_le_of_tails (c b : Fin n → ℕ)
    (h : ∀ (J : Finset (Fin n)) (k : Fin n), J.card = (Ici k).card →
      ∑ j ∈ J, c j ≤ ∑ j ∈ Ici k, b j) :
    ∑ j, (c j : ℤ) ^ 2 ≤ ∑ j, (b j : ℤ) ^ 2 := by
  classical
  set τ := Tuple.sort c with hτ
  have hmono : Monotone (c ∘ τ) := Tuple.monotone_sort c
  have hperm : ∀ f : Fin n → ℤ, ∑ j, f (τ j) = ∑ j, f j := fun f => Equiv.sum_comp τ f
  have htails : ∀ k : Fin n, 0 ≤ ∑ j ∈ Ici k, ((b j : ℤ) - c (τ j)) := by
    intro k
    have hk := h ((Ici k).map τ.toEmbedding) k (card_map _)
    rw [sum_map] at hk
    rw [sum_sub_distrib, sub_nonneg]
    exact_mod_cast hk
  have habel := sum_mul_nonneg_of_tails n (fun j => (b j : ℤ) - c (τ j))
    (fun j => (c (τ j) : ℤ)) (fun a b hab => Int.ofNat_le.mpr (hmono hab))
    (fun _ => Int.natCast_nonneg _) htails
  have hsq : 0 ≤ ∑ j, ((b j : ℤ) - c (τ j)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ j, (b j : ℤ) ^ 2 = (∑ j, (c (τ j) : ℤ) ^ 2) +
      2 * (∑ j, ((b j : ℤ) - c (τ j)) * c (τ j)) +
      ∑ j, ((b j : ℤ) - c (τ j)) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hexp, hperm (fun j => (c j : ℤ) ^ 2)]
  omega

/-- **Right justification.** With nonincreasing row sums, moving every row to
the right end (off the diagonal) does not decrease the weight. -/
lemma weight_le_justified {S : Finset (Fin n × Fin n)} (hS : OffDiag S)
    (hr : Antitone fun i => (rowSet S i).card) (B : Fin n → Finset (Fin n))
    (hBE : ∀ i, B i ⊆ univ.erase i) (hBc : ∀ i, (B i).card = (rowSet S i).card)
    (hB : ∀ i, ∀ x ∈ B i, ∀ y ∈ univ.erase i, y ∉ B i → y < x) :
    weight S ≤ weight (ofRows B) := by
  unfold weight
  simp only [rowSet_ofRows, hBc]
  refine add_le_add le_rfl (sum_sq_le_of_tails _ _ ?_)
  intro J k hJ
  rw [sum_cols_eq_sum_rows, sum_cols_eq_sum_rows]
  simp only [rowSet_ofRows]
  set T := Ici k with hTdef
  set P := univ.filter (fun i => J.card ≤ (rowSet S i).card) with hP
  have hleft : ∀ i, (rowSet S i ∩ J).card + (if i ∈ J ∩ P then 1 else 0) ≤
      min (rowSet S i).card J.card := by
    intro i
    have h1 := card_le_card (inter_subset_left (s₁ := rowSet S i) (s₂ := J))
    have h2 := card_le_card (inter_subset_right (s₁ := rowSet S i) (s₂ := J))
    split_ifs with hi
    · obtain ⟨hiJ, hiP⟩ := mem_inter.mp hi
      have hsub : rowSet S i ∩ J ⊆ J.erase i := fun j hj => by
        obtain ⟨hj1, hj2⟩ := mem_inter.mp hj
        exact mem_erase.mpr ⟨(mem_erase.mp (rowSet_subset hS i hj1)).1, hj2⟩
      have h3 := card_le_card hsub
      rw [card_erase_of_mem hiJ] at h3
      have h4 : J.card ≤ (rowSet S i).card := (mem_filter.mp hiP).2
      have h5 : 0 < J.card := card_pos.mpr ⟨i, hiJ⟩
      omega
    · omega
  have hright : ∀ i, (B i ∩ T).card + (if i ∈ T ∩ P then 1 else 0) =
      min (rowSet S i).card J.card := by
    intro i
    have hup : ∀ x ∈ T, ∀ y, x ≤ y → y ∈ T := fun x hx y hxy =>
      mem_Ici.mpr ((mem_Ici.mp hx).trans hxy)
    have h1 := card_top_inter (hBE i) (hB i) hup
    have h2 : univ.erase i ∩ T = T.erase i := by
      ext j; simp
    rw [h1, h2, hBc, hJ]
    by_cases hi : i ∈ T
    · have h5 : 0 < T.card := card_pos.mpr ⟨i, hi⟩
      rw [card_erase_of_mem hi]
      by_cases hiP : i ∈ P
      · have h4 : J.card ≤ (rowSet S i).card := (mem_filter.mp hiP).2
        rw [ite_eq_left (mem_inter.mpr ⟨hi, hiP⟩)]
        omega
      · have h4 : ¬J.card ≤ (rowSet S i).card := fun h =>
          hiP (mem_filter.mpr ⟨mem_univ _, h⟩)
        rw [ite_eq_right (fun h => hiP (mem_inter.mp h).2)]
        omega
    · rw [erase_eq_of_notMem hi, ite_eq_right (fun h => hi (mem_inter.mp h).1), Nat.add_zero]
  have hcount : (T ∩ P).card ≤ (J ∩ P).card := by
    rcases (T ∩ P).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    obtain ⟨hxT, hxP⟩ := mem_inter.mp hx
    have huniv : T ∪ P = univ := by
      refine eq_univ_of_forall fun i => mem_union.mpr ?_
      rcases le_total k i with hi | hi
      · exact Or.inl (mem_Ici.mpr hi)
      · refine Or.inr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        exact (mem_filter.mp hxP).2.trans (hr (hi.trans (mem_Ici.mp hxT)))
    have h1 := card_union_add_card_inter T P
    have h2 := card_union_add_card_inter J P
    have h3 := card_le_univ (J ∪ P)
    rw [huniv, card_univ] at h1
    omega
  have hsumL := sum_le_sum (s := univ) fun i _ => hleft i
  have hsumR := sum_congr rfl (s₁ := univ) fun i _ => hright i
  rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]
    at hsumL hsumR
  omega

/-- The row-filling value at size `R < n(n-1)`. -/
def profile (n R : ℕ) : ℤ := gq n (R / (n - 1) : ℕ) (R % (n - 1) : ℕ)

lemma profile_eq (n R : ℕ) (hn : 2 ≤ n) (q t : ℤ) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (ht2 : t < (n : ℤ) - 1) (h : q * ((n : ℤ) - 1) + t = R) :
    profile n R = gq n q t := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hq
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le ht
  have hb : b < n - 1 := by omega
  have hR : R = b + a * (n - 1) := by
    have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [← h1] at h
    have : a * (n - 1) + b = R := by exact_mod_cast h
    omega
  have h1 : R / (n - 1) = a := by
    rw [hR, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
  have h2 : R % (n - 1) = b := by
    rw [hR, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  unfold profile
  rw [h1, h2]

/-- Row filling at complementary sizes. -/
lemma profile_compl (n R : ℕ) (hn : 2 ≤ n) (h0 : 0 < R) (hR : R < n * (n - 1)) :
    profile n R = profile n (n * (n - 1) - R) +
      4 * ((n : ℤ) - 1) * R - 2 * n * ((n : ℤ) - 1) ^ 2 := by
  have hm : 0 < n - 1 := by omega
  obtain ⟨q, hq⟩ : ∃ q, q = R / (n - 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = R % (n - 1) := ⟨_, rfl⟩
  have htm : t < n - 1 := ht ▸ Nat.mod_lt _ hm
  have hqn : q < n := by
    rw [hq]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hsum : (q : ℤ) * ((n : ℤ) - 1) + t = R := by
    have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have h2 : q * (n - 1) + t = R := by
      rw [hq, ht, Nat.mul_comm]; exact Nat.div_add_mod R (n - 1)
    rw [← h1]; exact_mod_cast h2
  have hN : ((n * (n - 1) - R : ℕ) : ℤ) = n * ((n : ℤ) - 1) - R := by
    rw [Nat.cast_sub hR.le, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  rw [profile_eq n R hn q t (by omega) (by omega) (by omega) hsum]
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h] at hsum; omega
      · exact h
    rw [profile_eq n _ hn ((n : ℤ) - q) 0 (by omega) le_rfl (by omega)
      (by rw [hN, ← hsum]; push_cast; ring)]
    have m1 : min (0 : ℤ) ((n : ℤ) - 1 - q) = 0 := min_eq_left (by omega)
    have m2 : min (0 : ℤ) ((n : ℤ) - 1 - ((n : ℤ) - q)) = 0 := min_eq_left (by omega)
    unfold gq
    rw [Nat.cast_zero] at hsum ⊢
    rw [m1, m2, ← hsum]
    ring
  · rw [profile_eq n _ hn ((n : ℤ) - q - 1) ((n : ℤ) - 1 - t) (by omega) (by omega)
      (by omega) (by rw [hN, ← hsum]; ring)]
    have m1 : min ((n : ℤ) - 1 - t) ((n : ℤ) - 1 - ((n : ℤ) - q - 1)) =
        min (t : ℤ) ((n : ℤ) - 1 - q) + q - t := by omega
    unfold gq
    rw [m1, ← hsum]
    ring

/-- The off-diagonal complement. -/
def compl (S : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun x => x.1 ≠ x.2 ∧ x ∉ S

lemma compl_offDiag (S : Finset (Fin n × Fin n)) : OffDiag (compl S) :=
  fun _ hx => (mem_filter.mp hx).2.1

lemma card_rowSet_compl {S : Finset (Fin n × Fin n)} (hS : OffDiag S) (i : Fin n) :
    ((rowSet (compl S) i).card : ℤ) = (n : ℤ) - 1 - (rowSet S i).card := by
  have h : rowSet (compl S) i = univ.erase i \ rowSet S i := by
    ext j; simp [rowSet, compl, eq_comm]
  have h1 := card_rowSet_le hS i
  have h2 := i.isLt
  rw [h, card_sdiff_of_subset (rowSet_subset hS i), card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]
  omega

lemma card_colSet_compl {S : Finset (Fin n × Fin n)} (hS : OffDiag S) (j : Fin n) :
    ((colSet (compl S) j).card : ℤ) = (n : ℤ) - 1 - (colSet S j).card := by
  have h : colSet (compl S) j = univ.erase j \ colSet S j := by
    ext i; simp [colSet, compl]
  have hsub : colSet S j ⊆ univ.erase j := fun i hi =>
    mem_erase.mpr ⟨hS _ (mem_filter.mp hi).2, mem_univ _⟩
  have h1 := card_le_card hsub
  have h2 := j.isLt
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
  rw [h, card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]
  omega

lemma card_compl_add {S : Finset (Fin n × Fin n)} (hS : OffDiag S) :
    ((compl S).card : ℤ) = n * ((n : ℤ) - 1) - S.card := by
  rw [card_eq_sum_rows (compl S), card_eq_sum_rows S, Nat.cast_sum, Nat.cast_sum]
  simp only [card_rowSet_compl hS]
  rw [sum_sub_distrib]
  simp [mul_sub]

lemma weight_compl {S : Finset (Fin n × Fin n)} (hS : OffDiag S) :
    weight (compl S) = weight S + 2 * n * ((n : ℤ) - 1) ^ 2 -
      4 * ((n : ℤ) - 1) * S.card := by
  have hr : (S.card : ℤ) = ∑ i, ((rowSet S i).card : ℤ) := by
    exact_mod_cast card_eq_sum_rows S
  have hc : (S.card : ℤ) = ∑ j, ((colSet S j).card : ℤ) := by
    exact_mod_cast card_eq_sum_cols S
  have hsq : ∀ f : Fin n → ℤ, ∑ i, ((n : ℤ) - 1 - f i) ^ 2 =
      n * ((n : ℤ) - 1) ^ 2 - 2 * ((n : ℤ) - 1) * (∑ i, f i) + ∑ i, f i ^ 2 := by
    intro f
    have h : ∀ i, ((n : ℤ) - 1 - f i) ^ 2 =
        ((n : ℤ) - 1) ^ 2 - 2 * ((n : ℤ) - 1) * f i + f i ^ 2 := fun i => by ring
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold weight
  simp only [card_rowSet_compl hS, card_colSet_compl hS]
  rw [hsq, hsq, ← hr, ← hc]
  ring

/-- Sizes up to half suffice. -/
lemma weight_le_of_half (hn : 2 ≤ n)
    (h : ∀ S : Finset (Fin n × Fin n), OffDiag S → 2 * S.card ≤ n * (n - 1) →
      weight S ≤ profile n S.card)
    (S : Finset (Fin n × Fin n)) (hS : OffDiag S) (hlt : S.card < n * (n - 1)) :
    weight S ≤ profile n S.card := by
  by_cases hh : 2 * S.card ≤ n * (n - 1)
  · exact h S hS hh
  have h1 := card_compl_add hS
  have hc : (compl S).card = n * (n - 1) - S.card := by
    have : ((n * (n - 1) : ℕ) : ℤ) = n * ((n : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; simp
    omega
  have h2 := h _ (compl_offDiag S) (by omega)
  rw [weight_compl hS, hc] at h2
  have h3 := profile_compl n S.card hn (by omega) hlt
  linarith

lemma weight_le_three (S : Finset (Fin 3 × Fin 3)) (hS : OffDiag S)
    (hlt : S.card < 3 * (3 - 1)) : weight S ≤ profile 3 S.card := by
  refine weight_le_of_half (by norm_num) (fun S hS hh => ?_) S hS hlt
  have hr := card_eq_sum_rows S
  have hc := card_eq_sum_cols S
  have hle : ∀ i, (rowSet S i).card ≤ 2 := card_rowSet_le hS
  have hcle : ∀ j, (colSet S j).card ≤ 2 := by
    intro j
    have hsub : colSet S j ⊆ univ.erase j := fun i hi =>
      mem_erase.mpr ⟨hS _ (mem_filter.mp hi).2, mem_univ _⟩
    simpa using card_le_card hsub
  have htwo : ∀ i j, S.card = 2 → (rowSet S i).card = 2 → (colSet S j).card ≤ 1 := by
    intro i j h2 hi
    have hsub : (rowSet S i).map ⟨Prod.mk i, Prod.mk_right_injective i⟩ ⊆ S := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hb).2
    have heq := eq_of_subset_of_card_le hsub (by rw [card_map]; omega)
    refine card_le_one.mpr (fun a ha b hb => ?_)
    have key : ∀ c ∈ colSet S j, c = i := by
      intro c hc
      have h := (mem_filter.mp hc).2
      rw [← heq] at h
      obtain ⟨d, _, hd⟩ := mem_map.mp h
      exact (congrArg Prod.fst hd).symm
    rw [key a ha, key b hb]
  unfold weight
  have hR : S.card ≤ 3 := by omega
  simp only [Fin.sum_univ_three] at hr hc ⊢
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  have k0 := hcle 0; have k1 := hcle 1; have k2 := hcle 2
  have t00 := htwo 0 0; have t01 := htwo 0 1; have t02 := htwo 0 2
  have t10 := htwo 1 0; have t11 := htwo 1 1; have t12 := htwo 1 2
  have t20 := htwo 2 0; have t21 := htwo 2 1; have t22 := htwo 2 2
  generalize (rowSet S 0).card = a at *
  generalize (rowSet S 1).card = b at *
  generalize (rowSet S 2).card = c at *
  generalize (colSet S 0).card = d at *
  generalize (colSet S 1).card = e at *
  generalize (colSet S 2).card = f at *
  generalize S.card = R at *
  interval_cases R <;> norm_num [profile, gq] <;>
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
    | omega
    | (interval_cases d <;> interval_cases e <;> interval_cases f <;> omega)

/-- Simultaneous relabeling of rows and columns. -/
def relabel (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  univ.filter fun x => (σ x.1, σ x.2) ∈ S

lemma card_rowSet_relabel (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n))
    (i : Fin n) : (rowSet (relabel σ S) i).card = (rowSet S (σ i)).card := by
  have h : (rowSet (relabel σ S) i).map σ.toEmbedding = rowSet S (σ i) := by
    ext j
    simp only [mem_map_equiv, rowSet, relabel, mem_filter, mem_univ, true_and,
      Equiv.apply_symm_apply]
  rw [← h, card_map]

lemma card_colSet_relabel (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n))
    (j : Fin n) : (colSet (relabel σ S) j).card = (colSet S (σ j)).card := by
  have h : (colSet (relabel σ S) j).map σ.toEmbedding = colSet S (σ j) := by
    ext i
    simp only [mem_map_equiv, colSet, relabel, mem_filter, mem_univ, true_and,
      Equiv.apply_symm_apply]
  rw [← h, card_map]

-- The trailing `done` is what lets `first` backtrack in the `n = 4` cases.
set_option linter.unusedTactic false in
/-- The induction step at sizes up to half. -/
lemma weight_le_succ (m : ℕ) (hm : 3 ≤ m)
    (ih : ∀ S : Finset (Fin m × Fin m), OffDiag S → S.card < m * (m - 1) →
      weight S ≤ profile m S.card)
    (S : Finset (Fin (m + 1) × Fin (m + 1))) (hS : OffDiag S)
    (hhalf : 2 * S.card ≤ (m + 1) * m) :
    weight S ≤ profile (m + 1) S.card := by
  classical
  set R := S.card with hRdef
  set τ : Equiv.Perm (Fin (m + 1)) :=
    Fin.revPerm.trans (Tuple.sort fun i => (rowSet S i).card) with hτ
  set S' := relabel τ S with hS'def
  have hS' : OffDiag S' := fun x hx h =>
    hS _ (mem_filter.mp hx).2 (congrArg τ h)
  have hanti : Antitone fun i => (rowSet S' i).card := by
    intro a b hab
    simp only [hS'def, card_rowSet_relabel]
    exact Tuple.monotone_sort (fun i => (rowSet S i).card) (Fin.rev_le_rev.mpr hab)
  have hR' : S'.card = R := by
    rw [hRdef, card_eq_sum_rows S', card_eq_sum_rows S]
    simp only [hS'def, card_rowSet_relabel]
    exact Equiv.sum_comp τ (fun i => (rowSet S i).card)
  have hW : weight S' = weight S := by
    unfold weight
    simp only [hS'def, card_rowSet_relabel, card_colSet_relabel]
    rw [Equiv.sum_comp τ (fun i => ((rowSet S i).card : ℤ) ^ 2),
      Equiv.sum_comp τ (fun i => ((colSet S i).card : ℤ) ^ 2)]
  have hE : ∀ i : Fin (m + 1), (univ.erase i).card = m := by
    intro i
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have htop : ∀ i : Fin (m + 1), ∃ B ⊆ univ.erase i,
      B.card = (rowSet S' i).card ∧ ∀ x ∈ B, ∀ y ∈ univ.erase i, y ∉ B → y < x :=
    fun i => exists_top _ _ (card_le_card (rowSet_subset hS' i))
  choose B hBE hBc hB using htop
  have hjust := weight_le_justified hS' hanti B hBE hBc hB
  rw [hW] at hjust
  refine hjust.trans ?_
  set A := ofRows B with hAdef
  set r : Fin (m + 1) → ℕ := fun i => (B i).card with hr
  have hrm : ∀ i, r i ≤ m := fun i => hE i ▸ card_le_card (hBE i)
  have hsumr : ∑ i, r i = R := by
    rw [← hR', card_eq_sum_rows S']
    exact sum_congr rfl fun i _ => hBc i
  set a := r 0 with ha
  have hmax : ∀ i, r i ≤ a := by
    intro i
    rw [ha]
    simp only [hr, hBc]
    exact hanti (Fin.zero_le i)
  rcases Nat.eq_zero_or_pos R with h0 | h0
  · have hB0 : ∀ i, B i = ∅ := by
      intro i
      refine card_eq_zero.mp ?_
      have : r i ≤ R := hsumr ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      change r i = 0
      omega
    have hA : A = ∅ := by
      ext x; simp [hAdef, ofRows, hB0]
    rw [h0, hA]
    simp [weight, rowSet, colSet, profile, gq]
  have ha1 : 1 ≤ a := by
    by_contra h
    have : ∑ i, r i = 0 := sum_eq_zero fun i _ => by have := hmax i; omega
    omega
  have haR : a ≤ R := by
    rw [← hsumr, ha]
    exact single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ 0)
  -- Delete index `0`.
  set A' : Finset (Fin m × Fin m) :=
    univ.filter fun x => (x.1.succ, x.2.succ) ∈ A with hA'def
  have hA' : OffDiag A' := by
    intro x hx h
    have h1 := (mem_filter.mp ((mem_filter.mp hx).2)).2
    have h2 := (mem_erase.mp (hBE _ h1)).1
    exact h2 (congrArg Fin.succ h.symm)
  have hB0 : (0 : Fin (m + 1)) ∉ B 0 := fun h => (mem_erase.mp (hBE 0 h)).1 rfl
  have hfull : ∀ i : Fin m, (0 : Fin (m + 1)) ∈ B i.succ ↔ r i.succ = m := by
    intro i
    constructor
    · intro h
      have : B i.succ = univ.erase i.succ := by
        refine Subset.antisymm (hBE _) (fun y hy => ?_)
        by_contra hy'
        exact absurd (hB _ 0 h y hy hy') (not_lt.mpr (Fin.zero_le _))
      change (B i.succ).card = m
      rw [this, hE]
    · intro h
      have : B i.succ = univ.erase i.succ :=
        eq_of_subset_of_card_le (hBE _) (by rw [hE]; exact h.ge)
      rw [this]
      exact mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, mem_univ _⟩
  set δ : Fin m → ℕ := fun i => if r i.succ = m then 1 else 0 with hδ
  set ε : Fin m → ℕ := fun j => if j.succ ∈ B 0 then 1 else 0 with hε
  set f := ∑ i, δ i with hf
  have hrow : ∀ i, (rowSet A' i).card + δ i = r i.succ := by
    intro i
    have h1 : (rowSet A' i).map (Fin.succEmb m) = (B i.succ).erase 0 := by
      ext y
      refine Fin.cases ?_ (fun k => ?_) y
      · simp
      · simp [rowSet, hA'def, hAdef, ofRows, Fin.succ_ne_zero]
    have h2 : (rowSet A' i).card = ((B i.succ).erase 0).card := by
      rw [← h1, card_map]
    rw [h2]
    simp only [hδ, ← hfull]
    split_ifs with h
    · exact card_erase_add_one h
    · rw [erase_eq_of_notMem h]; rfl
  have hcol : ∀ j, (colSet A' j).card + ε j = (colSet A j.succ).card := by
    intro j
    have h1 : (colSet A' j).map (Fin.succEmb m) = (colSet A j.succ).erase 0 := by
      ext y
      refine Fin.cases ?_ (fun k => ?_) y
      · simp
      · simp [colSet, hA'def, Fin.succ_ne_zero]
    have h2 : (colSet A' j).card = ((colSet A j.succ).erase 0).card := by
      rw [← h1, card_map]
    have h3 : (0 : Fin (m + 1)) ∈ colSet A j.succ ↔ j.succ ∈ B 0 := by
      simp [colSet, hAdef, ofRows]
    rw [h2]
    simp only [hε, ← h3]
    split_ifs with h
    · exact card_erase_add_one h
    · rw [erase_eq_of_notMem h]; rfl
  have hc0 : (colSet A 0).card = f := by
    have h1 : colSet A 0 = (univ.filter fun i : Fin m => r i.succ = m).map
        (Fin.succEmb m) := by
      ext y
      refine Fin.cases ?_ (fun k => ?_) y
      · simp [colSet, hAdef, ofRows, hB0, Fin.succ_ne_zero]
      · simp [colSet, hAdef, ofRows, hfull]
    rw [h1, card_map, card_filter]
  have hεa : ∑ j, ε j = a := by
    have h := Fin.sum_univ_succ (fun y => if y ∈ B 0 then 1 else 0)
    rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one, ite_eq_right hB0,
      Nat.zero_add] at h
    exact h.symm
  set C := ∑ j ∈ B 0, (colSet A j).card with hC
  have hεC : ∑ j, ε j * (colSet A j.succ).card = C := by
    have h := Fin.sum_univ_succ (fun y => if y ∈ B 0 then (colSet A y).card else 0)
    rw [sum_ite_mem, univ_inter, ite_eq_right hB0, Nat.zero_add] at h
    rw [hC, h]
    exact sum_congr rfl fun j _ => by simp only [hε, ite_mul, one_mul, zero_mul]
  set P := univ.filter (fun i => r i = a) with hP
  set z := (B 0 ∩ P).card with hz
  have hCz : C + z ≤ R := by
    have h1 : ∀ i, (B i ∩ B 0).card + (if i ∈ B 0 ∩ P then 1 else 0) ≤ r i := by
      intro i
      split_ifs with h
      · obtain ⟨hi0, hiP⟩ := mem_inter.mp h
        have hsub : B i ∩ B 0 ⊆ (B 0).erase i := fun y hy => by
          obtain ⟨hy1, hy2⟩ := mem_inter.mp hy
          exact mem_erase.mpr ⟨(mem_erase.mp (hBE i hy1)).1, hy2⟩
        have h2 := card_le_card hsub
        rw [card_erase_of_mem hi0] at h2
        have h3 : r i = a := (mem_filter.mp hiP).2
        have h4 : (B 0).card = a := rfl
        omega
      · exact card_le_card inter_subset_left
    have h2 := sum_le_sum (s := univ) fun i _ => h1 i
    rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one,
      hsumr] at h2
    have h3 : C = ∑ i, (B i ∩ B 0).card := by
      rw [hC, sum_cols_eq_sum_rows]
      simp only [hAdef, rowSet_ofRows]
    omega
  have hsumr' : a + ∑ i : Fin m, r i.succ = R := by
    rw [← hsumr, Fin.sum_univ_succ]
  have hcardA' : A'.card + a + f = R := by
    have h : ∑ i, ((rowSet A' i).card + δ i) = ∑ i : Fin m, r i.succ :=
      sum_congr rfl fun i _ => hrow i
    rw [sum_add_distrib, ← card_eq_sum_rows, ← hf] at h
    omega
  have hweight : weight A = weight A' + (a : ℤ) ^ 2 + (f : ℤ) ^ 2 +
      (2 * (m : ℤ) - 1) * f + 2 * C - a := by
    have hrows : ∑ i : Fin m, (r i.succ : ℤ) ^ 2 =
        (∑ i, ((rowSet A' i).card : ℤ) ^ 2) + (2 * (m : ℤ) - 1) * f := by
      rw [hf, Nat.cast_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h := hrow i
      simp only [hδ] at h ⊢
      split_ifs at h ⊢ with hi
      · have : ((rowSet A' i).card : ℤ) = (m : ℤ) - 1 := by omega
        rw [this, hi]; push_cast; ring
      · have : (rowSet A' i).card = r i.succ := by omega
        rw [this]; push_cast; ring
    have hcols : ∑ j : Fin m, ((colSet A j.succ).card : ℤ) ^ 2 =
        (∑ j, ((colSet A' j).card : ℤ) ^ 2) + 2 * C - a := by
      have h : ∀ j : Fin m, ((colSet A j.succ).card : ℤ) ^ 2 =
          ((colSet A' j).card : ℤ) ^ 2 +
            2 * ((ε j * (colSet A j.succ).card : ℕ) : ℤ) - (ε j : ℤ) := by
        intro j
        have h := hcol j
        have he : ε j = 0 ∨ ε j = 1 := by
          simp only [hε]; split_ifs <;> simp
        rcases he with he | he <;> rw [he] at h ⊢ <;> rw [← h] <;> push_cast <;> ring
      simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← Nat.cast_sum,
        hεa, hεC]
    have hArow : ∀ i, (rowSet A i).card = r i := fun i => by
      rw [hAdef, rowSet_ofRows]
    unfold weight
    simp only [hArow]
    rw [Fin.sum_univ_succ (fun i => (r i : ℤ) ^ 2),
      Fin.sum_univ_succ (fun j => ((colSet A j).card : ℤ) ^ 2), hrows, hcols,
      hc0, ← ha]
    ring
  have hlt : A'.card < m * (m - 1) := by
    have h1 : (m + 1) * m ≤ 2 * (m * (m - 1)) := by
      have : m + 1 ≤ 2 * (m - 1) := by omega
      calc (m + 1) * m ≤ 2 * (m - 1) * m := Nat.mul_le_mul_right _ this
        _ = 2 * (m * (m - 1)) := by ring
    omega
  have hih := ih A' hA' hlt
  -- The quotient and remainder of `R`.
  obtain ⟨q, hq⟩ : ∃ q, q = R / m := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = R % m := ⟨_, rfl⟩
  have htm : t < m := ht ▸ Nat.mod_lt _ (by omega)
  have hqt : q * m + t = R := by
    rw [hq, ht, Nat.mul_comm]; exact Nat.div_add_mod R m
  have hprof : profile (m + 1) R = gq ((m : ℤ) + 1) q t := by
    unfold profile
    rw [hq, ht, Nat.add_sub_cancel]
    push_cast
    rfl
  rw [hprof, hweight]
  have hn1 : ((m : ℤ) + 1) - 1 = m := by ring
  have hqtZ : (q : ℤ) * (((m : ℤ) + 1) - 1) + t = R := by
    rw [hn1]; exact_mod_cast hqt
  have hhalfZ : 2 * ((q : ℤ) * (((m : ℤ) + 1) - 1) + t) ≤
      ((m : ℤ) + 1) * (((m : ℤ) + 1) - 1) := by
    rw [hqtZ, hn1]; exact_mod_cast hhalf
  have finish : ∀ q' t' : ℤ, 0 ≤ q' → 0 ≤ t' → t' < ((m : ℤ) + 1) - 2 →
      q' * (((m : ℤ) + 1) - 2) + t' = (A'.card : ℤ) →
      weight A' ≤ gq (m : ℤ) q' t' := by
    intro q' t' h1 h2 h3 h4
    have h5 := profile_eq m A'.card (by omega) q' t' h1 h2 (by omega)
      (by rw [← h4]; ring)
    rw [← h5]
    exact hih
  set p := P.card with hp
  have hpm : p ≤ m + 1 := by
    have := card_le_univ P
    rwa [Fintype.card_fin] at this
  have h0P : (0 : Fin (m + 1)) ∈ P := mem_filter.mpr ⟨mem_univ _, ha.symm⟩
  have hp1 : 1 ≤ p := card_pos.mpr ⟨0, h0P⟩
  rcases lt_or_eq_of_le (hrm 0) with hcase | hcase
  · rw [← ha] at hcase
    have hf0 : f = 0 := sum_eq_zero fun i _ => by
      have := hmax i.succ
      simp only [hδ]
      rw [ite_eq_right (by omega)]
    have hzp : (a + p - (m + 1) : ℤ) ≤ z := by
      have h1 := card_union_add_card_inter (B 0) P
      have h2 := card_le_univ (B 0 ∪ P)
      have h3 : (B 0).card = a := rfl
      rw [Fintype.card_fin] at h2
      omega
    have hRp : R ≤ (m + 1) * (a - 1) + p := by
      have h1 : ∀ i, r i ≤ (a - 1) + (if i ∈ P then 1 else 0) := by
        intro i
        have := hmax i
        split_ifs with h
        · omega
        · have : r i ≠ a := fun e => h (mem_filter.mpr ⟨mem_univ _, e⟩)
          omega
      have h2 := sum_le_sum (s := univ) fun i _ => h1 i
      rwa [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const,
        card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul, mul_one, hsumr,
        ← hp] at h2
    have hqa : q ≤ a := by
      have h1 : R < (a + 1) * m := by
        have h2 : (m + 1) * (a - 1) + p ≤ (m + 1) * a := by
          have : (m + 1) * a = (m + 1) * (a - 1) + (m + 1) := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel ha1]
          omega
        have h3 : (m + 1) * a = a * m + a := by ring
        have h4 : (a + 1) * m = a * m + m := by ring
        omega
      rw [hq]
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
    obtain ⟨q', t', h1, h2, h3, h4, h5⟩ := step_short ((m : ℤ) + 1) q t a p
      (by omega) (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast hqa)
      (by exact_mod_cast ha1) (by exact_mod_cast hpm)
      (by rw [hqtZ]; exact_mod_cast haR)
      (by
        rw [hqtZ]
        have : ((R : ℕ) : ℤ) ≤ (((m + 1) * (a - 1) + p : ℕ) : ℤ) := by exact_mod_cast hRp
        rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha1, Nat.cast_add,
          Nat.cast_one] at this)
      hhalfZ
    rw [hqtZ] at h4 h5
    rw [hn1] at h5
    have h6 := finish q' t' h1 h2 h3 (by omega)
    have h7 : max 0 ((a : ℤ) + p - ((m : ℤ) + 1)) ≤ z :=
      max_le (by omega) hzp
    have h8 : (C : ℤ) ≤ R - z := by omega
    rw [hf0]
    push_cast
    linarith
  · rw [← ha] at hcase
    have hfp : f + 1 = p := by
      have h : p = ∑ i, (if r i = a then 1 else 0) := by rw [hp, hP, card_filter]
      rw [Fin.sum_univ_succ, ite_eq_left ha.symm] at h
      rw [h, hf, Nat.add_comm]
      simp only [hδ, hcase]
    have hzf : z = f := by
      have hB0eq : B 0 = univ.erase 0 :=
        eq_of_subset_of_card_le (hBE 0) (by rw [hE]; exact hcase.ge)
      have h : B 0 ∩ P = P.erase 0 := by
        rw [hB0eq]; ext y; simp
      rw [hz, h, card_erase_of_mem h0P]
      omega
    have hpq : p ≤ q := by
      have h1 : p * m ≤ R := by
        have h2 : ∑ i ∈ P, r i = p * m := by
          rw [sum_congr rfl (g := fun _ => m)
            (fun i hi => ((mem_filter.mp hi).2).trans hcase), sum_const, smul_eq_mul]
        rw [← h2, ← hsumr]
        exact sum_le_sum_of_subset (subset_univ _)
      rw [hq]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have hCR : (C : ℤ) ≤ R - f := by omega
    have hfZ : (f : ℤ) = p - 1 := by omega
    have haZ : (a : ℤ) = m := by exact_mod_cast hcase
    have hstep : ∃ q' t' : ℤ, 0 ≤ q' ∧ 0 ≤ t' ∧ t' < ((m : ℤ) + 1) - 2 ∧
        q' * (((m : ℤ) + 1) - 2) + t' = (R : ℤ) - m - ((p : ℤ) - 1) ∧
        gq (m : ℤ) q' t' +
          ((m : ℤ) ^ 2 - m + ((p : ℤ) - 1) ^ 2 + (2 * (m : ℤ) - 1) * ((p : ℤ) - 1) +
            2 * R - 2 * ((p : ℤ) - 1)) ≤ gq ((m : ℤ) + 1) q t := by
      rcases lt_or_eq_of_le hm with hm4 | hm3
      · obtain ⟨q', t', h1, h2, h3, h4, h5⟩ := step_full ((m : ℤ) + 1) q t p
          (by omega) (by omega) (by omega) (by exact_mod_cast hp1)
          (by exact_mod_cast hpq) hhalfZ
        refine ⟨q', t', h1, h2, h3, ?_, ?_⟩
        · rw [h4, hqtZ, hn1]
        · have e : 2 * ((m : ℤ) + 1) - 3 = 2 * (m : ℤ) - 1 := by ring
          rwa [hqtZ, hn1, e] at h5
      · have hR3 : 3 ≤ R := by omega
        have hR6 : R ≤ 6 := by subst hm3; omega
        have hpR : p ≤ R / 3 := by rw [hm3, ← hq]; exact hpq
        have hp2 : p ≤ 2 := by omega
        subst hq ht
        rw [← hm3]
        clear_value p R
        interval_cases R <;> interval_cases p <;> norm_num at hpR <;>
          first
          | (refine ⟨0, 0, ?_⟩; norm_num [gq]; done)
          | (refine ⟨0, 1, ?_⟩; norm_num [gq]; done)
          | (refine ⟨1, 0, ?_⟩; norm_num [gq]; done)
          | (refine ⟨1, 1, ?_⟩; norm_num [gq]; done)
    obtain ⟨q', t', h1, h2, h3, h4, h5⟩ := hstep
    have h6 := finish q' t' h1 h2 h3 (by omega)
    rw [haZ, hfZ]
    have h8 : (C : ℤ) ≤ R - ((p : ℤ) - 1) := by omega
    linarith

/-- **Row filling maximizes the weight** at every size below `n(n-1)`. -/
theorem weight_le_profile (n : ℕ) (hn : 3 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : OffDiag S) (hlt : S.card < n * (n - 1)) :
    weight S ≤ profile n S.card := by
  induction n, hn using Nat.le_induction with
  | base => exact weight_le_three S hS hlt
  | succ m hm ih =>
    refine weight_le_of_half (by omega) (fun S hS hh => ?_) S hS hlt
    exact weight_le_succ m hm ih S hS (by simpa using hh)

end Arrangement.A2Profile

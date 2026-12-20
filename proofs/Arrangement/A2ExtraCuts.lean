import Arrangement.A2EdgeProfile
import Arrangement.EdgeZeroSlackCuts

/-!
# The edge-isoperimetric profile and `h`-extra edge connectivity of `A(n,2)`

* `edge_profile`: the least edge boundary of `R` vertices is
  `2(n-1)R - profile n R`.
* `extra_edge_connectivity`: `λ_h` is the minimum of that expression over
  `h + 1 ≤ R ≤ n(n-1)/2`.
-/

set_option autoImplicit false

open Finset Relation

namespace Arrangement.A2Profile

open Arrangement.EdgeConnectivity

variable {n : ℕ}

/-- The matrix cell of a vertex. -/
def cell (v : ArrVertex n 2) : Fin n × Fin n := (v.val 0, v.val 1)

lemma cell_injective : Function.Injective (cell (n := n)) := by
  intro u v h
  apply Subtype.ext
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- The vertex in a given off-diagonal cell. -/
def ofCell (i j : Fin n) (h : i ≠ j) : ArrVertex n 2 :=
  ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

@[simp] lemma cell_ofCell (i j : Fin n) (h : i ≠ j) : cell (ofCell i j h) = (i, j) := rfl

lemma cell_ne (v : ArrVertex n 2) : (cell v).1 ≠ (cell v).2 := fun h =>
  absurd (v.property h) (by decide)

lemma adj_iff (u v : ArrVertex n 2) : arr_adjacent u v ↔
    ((cell u).1 = (cell v).1 ∧ (cell u).2 ≠ (cell v).2) ∨
      ((cell u).1 ≠ (cell v).1 ∧ (cell u).2 = (cell v).2) := by
  unfold arr_adjacent cell
  rw [card_filter, Fin.sum_univ_two]
  by_cases h0 : u.val 0 = v.val 0 <;> by_cases h1 : u.val 1 = v.val 1 <;> simp [h0, h1]

def matrix (S : Finset (ArrVertex n 2)) : Finset (Fin n × Fin n) := S.image cell

lemma matrix_offDiag (S : Finset (ArrVertex n 2)) : OffDiag (matrix S) := by
  intro x hx
  obtain ⟨v, _, rfl⟩ := mem_image.mp hx
  exact cell_ne v

lemma card_matrix (S : Finset (ArrVertex n 2)) : (matrix S).card = S.card :=
  card_image_of_injective _ cell_injective

lemma card_row (S : Finset (ArrVertex n 2)) (i : Fin n) :
    (S.filter fun v => (cell v).1 = i).card = (rowSet (matrix S) i).card := by
  refine card_bij (fun v _ => (cell v).2) (fun v hv => ?_) (fun u hu v hv h => ?_)
    (fun j hj => ?_)
  · obtain ⟨hvS, hvi⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨v, hvS, Prod.ext hvi rfl⟩⟩
  · exact cell_injective (Prod.ext
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) h)
  · obtain ⟨v, hv, hc⟩ := mem_image.mp (mem_filter.mp hj).2
    exact ⟨v, mem_filter.mpr ⟨hv, congrArg Prod.fst hc⟩, congrArg Prod.snd hc⟩

lemma card_col (S : Finset (ArrVertex n 2)) (j : Fin n) :
    (S.filter fun v => (cell v).2 = j).card = (colSet (matrix S) j).card := by
  refine card_bij (fun v _ => (cell v).1) (fun v hv => ?_) (fun u hu v hv h => ?_)
    (fun i hi => ?_)
  · obtain ⟨hvS, hvj⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨v, hvS, Prod.ext rfl hvj⟩⟩
  · exact cell_injective (Prod.ext h
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))
  · obtain ⟨v, hv, hc⟩ := mem_image.mp (mem_filter.mp hi).2
    exact ⟨v, mem_filter.mpr ⟨hv, congrArg Prod.snd hc⟩, congrArg Prod.fst hc⟩

lemma matrix_univ : matrix (univ : Finset (ArrVertex n 2)) = compl ∅ := by
  ext ⟨i, j⟩
  simp only [matrix, compl, mem_image, mem_univ, true_and, mem_filter,
    notMem_empty, not_false_eq_true, and_true]
  constructor
  · rintro ⟨v, hv⟩
    have := cell_ne v
    rwa [hv] at this
  · exact fun h => ⟨ofCell i j h, rfl⟩

/-- Outgoing edges at one vertex of `S`. -/
lemma card_out (S : Finset (ArrVertex n 2)) (u : ArrVertex n 2) (hu : u ∈ S) :
    (((univ \ S).filter fun v => arr_adjacent u v).card : ℤ) =
      2 * ((n : ℤ) - 1) - (rowSet (matrix S) (cell u).1).card -
        (colSet (matrix S) (cell u).2).card := by
  have split : ∀ T : Finset (ArrVertex n 2), u ∈ T →
      (T.filter fun v => arr_adjacent u v).card + 2 =
        (T.filter fun v => (cell v).1 = (cell u).1).card +
          (T.filter fun v => (cell v).2 = (cell u).2).card := by
    intro T hT
    have h : T.filter (fun v => arr_adjacent u v) =
        (T.filter fun v => (cell v).1 = (cell u).1).erase u ∪
          (T.filter fun v => (cell v).2 = (cell u).2).erase u := by
      ext v
      have huv : v = u ↔ (cell v).1 = (cell u).1 ∧ (cell v).2 = (cell u).2 :=
        ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => cell_injective (Prod.ext h.1 h.2)⟩
      simp only [mem_filter, mem_union, mem_erase, adj_iff, ne_eq, huv,
        eq_comm (a := (cell u).1), eq_comm (a := (cell u).2)]
      tauto
    have hdisj : Disjoint ((T.filter fun v => (cell v).1 = (cell u).1).erase u)
        ((T.filter fun v => (cell v).2 = (cell u).2).erase u) := by
      refine disjoint_left.mpr (fun v h1 h2 => ?_)
      exact (mem_erase.mp h1).1 (cell_injective (Prod.ext
        (mem_filter.mp (mem_erase.mp h1).2).2 (mem_filter.mp (mem_erase.mp h2).2).2))
    have h1 := card_erase_add_one (s := T.filter fun v => (cell v).1 = (cell u).1)
      (a := u) (mem_filter.mpr ⟨hT, rfl⟩)
    have h2 := card_erase_add_one (s := T.filter fun v => (cell v).2 = (cell u).2)
      (a := u) (mem_filter.mpr ⟨hT, rfl⟩)
    rw [h, card_union_of_disjoint hdisj]
    omega
  have hA := split univ (mem_univ _)
  have hS := split S hu
  have hsum : ((univ \ S).filter fun v => arr_adjacent u v).card +
      (S.filter fun v => arr_adjacent u v).card =
      (univ.filter fun v => arr_adjacent u v).card := by
    rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint),
      ← filter_union, sdiff_union_of_subset (subset_univ _)]
  have hline : ∀ i : Fin n, (rowSet (compl ∅) i).card + 1 = n := by
    intro i
    have h : rowSet (compl ∅) i = univ.erase i := by
      ext j; simp [rowSet, compl, eq_comm]
    rw [h, card_erase_add_one (mem_univ _), card_univ, Fintype.card_fin]
  have hline' : ∀ j : Fin n, (colSet (compl ∅) j).card + 1 = n := by
    intro j
    have h : colSet (compl ∅) j = univ.erase j := by
      ext i; simp [colSet, compl]
    rw [h, card_erase_add_one (mem_univ _), card_univ, Fintype.card_fin]
  rw [card_row, card_col, matrix_univ] at hA
  rw [card_row, card_col] at hS
  have h1 := hline (cell u).1
  have h2 := hline' (cell u).2
  omega

/-- `|∂_E S| = 2(n-1)|S| - W(S)`. -/
lemma card_edgeBdry_eq (S : Finset (ArrVertex n 2)) :
    ((edgeBdry S).card : ℤ) = 2 * ((n : ℤ) - 1) * S.card - weight (matrix S) := by
  have h : (edgeBdry S).card =
      ∑ u ∈ S, ((univ \ S).filter fun v => arr_adjacent u v).card := by
    unfold edgeBdry
    simp only [card_filter, sum_product]
  have hrow : ∑ u ∈ S, ((rowSet (matrix S) (cell u).1).card : ℤ) =
      ∑ i, ((rowSet (matrix S) i).card : ℤ) ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (g := fun u => (cell u).1) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_congr rfl (g := fun _ => ((rowSet (matrix S) i).card : ℤ))
      (fun u hu => by rw [(mem_filter.mp hu).2]), sum_const, card_row,
      nsmul_eq_mul, sq]
  have hcol : ∑ u ∈ S, ((colSet (matrix S) (cell u).2).card : ℤ) =
      ∑ j, ((colSet (matrix S) j).card : ℤ) ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (g := fun u => (cell u).2) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl (fun j _ => ?_)
    rw [sum_congr rfl (g := fun _ => ((colSet (matrix S) j).card : ℤ))
      (fun u hu => by rw [(mem_filter.mp hu).2]), sum_const, card_col,
      nsmul_eq_mul, sq]
  rw [h, Nat.cast_sum, sum_congr rfl (card_out S), sum_sub_distrib,
    sum_sub_distrib, hrow, hcol, sum_const, nsmul_eq_mul]
  unfold weight
  ring

/-! ## Row filling -/

/-- A set made of the full rows `F` and the cells `C` of one further row `p` is
connected inside itself. -/
lemma rows_connected (hn : 3 ≤ n) (S : Finset (ArrVertex n 2)) (F : Finset (Fin n))
    (p : Fin n) (C : Finset (Fin n))
    (hS : ∀ v, v ∈ S ↔ (cell v).1 ∈ F ∨ ((cell v).1 = p ∧ (cell v).2 ∈ C))
    (hC : F = ∅ ∨ C = ∅ ∨ ∃ h ∈ F, ∃ c ∈ C, c ≠ h ∧ c ≠ p)
    (x y : ArrVertex n 2) (hx : x ∈ S) (hy : y ∈ S) :
    ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x y := by
  set E := fun a b : ArrVertex n 2 => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S with hE
  have hsymm : ∀ a b, E a b → E b a := fun a b h => ⟨arr_adjacent_symm h.1, h.2.2, h.2.1⟩
  have back : ∀ a b, ReflTransGen E a b → ReflTransGen E b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head (hsymm _ _ h) ih
  -- Two members of one row are equal or adjacent.
  have row : ∀ a b : ArrVertex n 2, a ∈ S → b ∈ S → (cell a).1 = (cell b).1 →
      ReflTransGen E a b := by
    intro a b ha hb h
    by_cases h2 : (cell a).2 = (cell b).2
    · rw [cell_injective (Prod.ext h h2)]
    · exact .single ⟨(adj_iff a b).mpr (Or.inl ⟨h, h2⟩), ha, hb⟩
  have col : ∀ a b : ArrVertex n 2, a ∈ S → b ∈ S → (cell a).1 ≠ (cell b).1 →
      (cell a).2 = (cell b).2 → ReflTransGen E a b := fun a b ha hb h h2 =>
    .single ⟨(adj_iff a b).mpr (Or.inr ⟨h, h2⟩), ha, hb⟩
  rcases hC with hF | hC
  · have key : ∀ v ∈ S, (cell v).1 = p := fun v hv => by
      rcases (hS v).mp hv with h | h
      · simp [hF] at h
      · exact h.1
    exact row x y hx hy ((key x hx).trans (key y hy).symm)
  -- Full rows are joined to each other through a common column.
  have full : ∀ a b : ArrVertex n 2, (cell a).1 ∈ F → (cell b).1 ∈ F →
      ReflTransGen E a b := by
    intro a b ha hb
    have haS : a ∈ S := (hS a).mpr (Or.inl ha)
    have hbS : b ∈ S := (hS b).mpr (Or.inl hb)
    by_cases hab : (cell a).1 = (cell b).1
    · exact row a b haS hbS hab
    obtain ⟨j, hj⟩ : ∃ j, j ∈ (univ.erase (cell a).1).erase (cell b).1 := by
      apply card_pos.mp
      have h1 := card_erase_of_mem (mem_univ (cell a).1)
      have h2 := pred_card_le_card_erase (a := (cell b).1) (s := univ.erase (cell a).1)
      rw [card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨hjb, hj⟩ := mem_erase.mp hj
    have hja := (mem_erase.mp hj).1
    set a' := ofCell (cell a).1 j (Ne.symm hja) with ha'
    set b' := ofCell (cell b).1 j (Ne.symm hjb) with hb'
    have haS' : a' ∈ S := (hS a').mpr (Or.inl ha)
    have hbS' : b' ∈ S := (hS b').mpr (Or.inl hb)
    exact ((row a a' haS haS' rfl).trans (col a' b' haS' hbS' hab rfl)).trans
      (row b' b hbS' hbS rfl)
  rcases hC with hC | ⟨h, hh, c, hc, hch, hcp⟩
  · have key : ∀ v ∈ S, (cell v).1 ∈ F := fun v hv => by
      rcases (hS v).mp hv with h | h
      · exact h
      · simp [hC] at h
    exact full x y (key x hx) (key y hy)
  set z := ofCell h c (Ne.symm hch) with hz
  have hzS : z ∈ S := (hS z).mpr (Or.inl hh)
  have hub : ∀ v ∈ S, ReflTransGen E v z := by
    intro v hv
    rcases (hS v).mp hv with hvF | ⟨hvp, _⟩
    · exact full v z hvF hh
    set w := ofCell p c (Ne.symm hcp) with hw
    have hwS : w ∈ S := (hS w).mpr (Or.inr ⟨rfl, hc⟩)
    have hvw : ReflTransGen E v w := row v w hv hwS hvp
    by_cases hph : p = h
    · exact hvw.trans (row w z hwS hzS hph)
    · exact hvw.trans (col w z hwS hzS hph rfl)
  exact (hub x hx).trans (back _ _ (hub y hy))

/-- The row-filled set of size `R`: it attains the profile, and both it and its
complement are connected. -/
lemma exists_rowFilled (hn : 3 ≤ n) (R : ℕ) (hR : R < n * (n - 1)) :
    ∃ S : Finset (ArrVertex n 2), S.card = R ∧
      weight (matrix S) = profile n R ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x y) ∧
      (∀ x ∈ univ \ S, ∀ y ∈ univ \ S,
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ univ \ S ∧ b ∈ univ \ S) x y) := by
  have hm : 0 < n - 1 := by omega
  obtain ⟨q, hq⟩ : ∃ q, q = R / (n - 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = R % (n - 1) := ⟨_, rfl⟩
  have htm : t < n - 1 := ht ▸ Nat.mod_lt _ hm
  have hqn : q < n := by
    rw [hq]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hqt : q * (n - 1) + t = R := by
    rw [hq, ht, Nat.mul_comm]; exact Nat.div_add_mod R (n - 1)
  set p : Fin n := ⟨q, hqn⟩ with hp
  have hE : ∀ i : Fin n, (univ.erase i).card = n - 1 := fun i => by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  obtain ⟨C, hCE, hCc, hC⟩ := exists_top (univ.erase p) t (by rw [hE]; omega)
  have hpC : p ∉ C := fun h => (mem_erase.mp (hCE h)).1 rfl
  set B : Fin n → Finset (Fin n) := fun i =>
    if i < p then univ.erase i else if i = p then C else ∅ with hB
  have hBoff : OffDiag (ofRows B) := by
    intro x hx h
    have hx' := (mem_filter.mp hx).2
    rw [← h] at hx'
    simp only [hB] at hx'
    split_ifs at hx' with h1 h2
    · exact (mem_erase.mp hx').1 rfl
    · exact hpC (h2 ▸ hx')
    · exact notMem_empty _ hx'
  set S : Finset (ArrVertex n 2) := univ.filter (fun v => cell v ∈ ofRows B) with hSdef
  have hmat : matrix S = ofRows B := by
    ext ⟨i, j⟩
    simp only [matrix, hSdef, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, hc⟩
      rwa [hc] at hv
    · intro h
      exact ⟨ofCell i j (hBoff _ h), h, rfl⟩
  have hmemS : ∀ v, v ∈ S ↔ (cell v).1 ∈ Iio p ∨
      ((cell v).1 = p ∧ (cell v).2 ∈ C) := by
    intro v
    have hne := cell_ne v
    simp only [hSdef, ofRows, mem_filter, mem_univ, true_and, mem_Iio, hB]
    split_ifs with h1 h2
    · exact ⟨fun _ => Or.inl h1, fun _ => mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩⟩
    · exact ⟨fun h => Or.inr ⟨h2, h⟩, fun h => (h.resolve_left h1).2⟩
    · simp [h1, h2]
  have hrowsum : ∀ f : ℕ → ℕ, f 0 = 0 → ∑ i, f (B i).card = q * f (n - 1) + f t := by
    intro f hf
    have h : ∀ i, f (B i).card =
        (if i ∈ Iio p then f (n - 1) else 0) + (if i = p then f t else 0) := by
      intro i
      simp only [hB, mem_Iio]
      split_ifs with h1 h2
      · exact absurd h2 (ne_of_lt h1)
      · rw [hE, Nat.add_zero]
      · rw [hCc, Nat.zero_add]
      · rw [card_empty, hf]
    simp only [h, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, Fin.card_Iio,
      smul_eq_mul, sum_ite_eq', mem_univ, ite_true, hp]
  have hcardS : S.card = R := by
    rw [← card_matrix, hmat, card_eq_sum_rows]
    simp only [rowSet_ofRows]
    have := hrowsum id rfl
    simp only [id_eq] at this
    omega
  refine ⟨S, hcardS, ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · have hcol : ∀ j, ((colSet (ofRows B) j).card : ℤ) =
        q - (if j ∈ Iio p then 1 else 0) + (if j ∈ C then 1 else 0) := by
      intro j
      have h : colSet (ofRows B) j =
          (Iio p).erase j ∪ (if j ∈ C then {p} else ∅) := by
        ext i
        simp only [colSet, ofRows, mem_filter, mem_univ, true_and, hB, mem_union,
          mem_erase, mem_Iio]
        by_cases h1 : i < p
        · have hip : i ≠ p := ne_of_lt h1
          rw [ite_eq_left h1]
          simp only [mem_erase, mem_univ, and_true, h1]
          split_ifs <;> simp [hip, ne_comm]
        rw [ite_eq_right h1]
        by_cases h2 : i = p
        · rw [ite_eq_left h2]
          split_ifs with h3 <;> simp [h2, h3]
        · rw [ite_eq_right h2]
          split_ifs <;> simp [h1, h2]
      have hdisj : Disjoint ((Iio p).erase j) (if j ∈ C then {p} else ∅) := by
        split_ifs <;> simp
      have hIio : (Iio p).card = q := Fin.card_Iio p
      rw [h, card_union_of_disjoint hdisj]
      have h1 : (((Iio p).erase j).card : ℤ) =
          q - (if j ∈ Iio p then 1 else 0) := by
        split_ifs with h
        · have := card_erase_add_one h
          omega
        · rw [erase_eq_of_notMem h]; omega
      rw [Nat.cast_add, h1]
      split_ifs <;> simp
    have htop : (C ∩ Ioi p).card = min t (n - 1 - q) := by
      have h := card_top_inter (T := Ioi p) hCE hC (fun x hx y hxy =>
        mem_Ioi.mpr ((mem_Ioi.mp hx).trans_le hxy))
      have h2 : univ.erase p ∩ Ioi p = Ioi p := by
        refine inter_eq_right.mpr (fun y hy => mem_erase.mpr ⟨?_, mem_univ _⟩)
        exact (mem_Ioi.mp hy).ne'
      rw [h, h2, hCc, Fin.card_Ioi]
    have hsplit : (C ∩ Iio p).card + (C ∩ Ioi p).card = t := by
      have h : C ∩ Iio p ∪ C ∩ Ioi p = C := by
        rw [← inter_union_distrib_left]
        refine inter_eq_left.mpr (fun y hy => mem_union.mpr ?_)
        rcases lt_or_gt_of_ne (mem_erase.mp (hCE hy)).1 with h | h
        · exact Or.inl (mem_Iio.mpr h)
        · exact Or.inr (mem_Ioi.mpr h)
      have hdisj : Disjoint (C ∩ Iio p) (C ∩ Ioi p) :=
        disjoint_left.mpr fun y h1 h2 =>
          lt_asymm (mem_Iio.mp (mem_inter.mp h1).2) (mem_Ioi.mp (mem_inter.mp h2).2)
      rw [← card_union_of_disjoint hdisj, h, hCc]
    have hsq : ∑ i, ((rowSet (ofRows B) i).card : ℤ) ^ 2 =
        q * ((n : ℤ) - 1) ^ 2 + (t : ℤ) ^ 2 := by
      simp only [rowSet_ofRows]
      have h := hrowsum (fun a => a ^ 2) (by norm_num)
      have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [← h1]
      exact_mod_cast h
    have hcsq : ∑ j, ((colSet (ofRows B) j).card : ℤ) ^ 2 =
        n * (q : ℤ) ^ 2 + q + t - 2 * (q : ℤ) ^ 2 + 2 * q * t -
          2 * ((C ∩ Iio p).card : ℤ) := by
      have h : ∀ j, ((colSet (ofRows B) j).card : ℤ) ^ 2 =
          (q : ℤ) ^ 2 + (if j ∈ Iio p then 1 - 2 * (q : ℤ) else 0) +
            (if j ∈ C then 2 * (q : ℤ) + 1 else 0) -
            (if j ∈ C ∩ Iio p then 2 else 0) := by
        intro j
        rw [hcol]
        simp only [mem_inter]
        by_cases h1 : j ∈ Iio p <;> by_cases h2 : j ∈ C <;> simp [h1, h2] <;> ring
      have hIio : (Iio p).card = q := Fin.card_Iio p
      simp only [h, sum_sub_distrib, sum_add_distrib, sum_ite_mem, univ_inter,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hIio, hCc]
      ring
    have hmin : ((C ∩ Iio p).card : ℤ) = t - min (t : ℤ) ((n : ℤ) - 1 - q) := by
      omega
    rw [hmat, profile_eq n R (by omega) q t (by omega) (by omega) (by omega)
      (by rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega]; exact_mod_cast hqt)]
    unfold weight gq
    rw [hsq, hcsq, hmin]
    ring
  · refine rows_connected hn S (Iio p) p C hmemS ?_ x y hx hy
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · refine Or.inl (card_eq_zero.mp ?_)
      rw [Fin.card_Iio]; exact h0
    rcases C.eq_empty_or_nonempty with hce | ⟨c, hc⟩
    · exact Or.inr (Or.inl hce)
    have h1n : (⟨0, by omega⟩ : Fin n) ∈ Iio p := mem_Iio.mpr (Fin.lt_def.mpr h0)
    -- The largest element of `C` is not in column `0`.
    have hne : C.Nonempty := ⟨c, hc⟩
    refine Or.inr (Or.inr ⟨⟨0, by omega⟩, h1n, C.max' hne, C.max'_mem _, ?_, ?_⟩)
    · intro h
      have hmax := C.max'_mem hne
      have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ univ.erase p ∨
          (⟨n - 2, by omega⟩ : Fin n) ∈ univ.erase p := by
        by_cases h : q = n - 1
        · exact Or.inr (mem_erase.mpr ⟨fun e => by
            have := congrArg Fin.val e; simp [hp] at this; omega, mem_univ _⟩)
        · exact Or.inl (mem_erase.mpr ⟨fun e => by
            have := congrArg Fin.val e; simp [hp] at this; omega, mem_univ _⟩)
      have hbig : ∀ w ∈ univ.erase p, 0 < w.val → False := by
        intro w hw hw0
        have hle : w ≤ C.max' hne := by
          by_cases hwC : w ∈ C
          · exact C.le_max' w hwC
          · exact (hC _ hmax w hw hwC).le
        rw [h] at hle
        have := Fin.le_def.mp hle
        simp at this
        omega
      rcases hlast with hl | hl <;> exact hbig _ hl (by simp; omega)
    · exact (mem_erase.mp (hCE (C.max'_mem _))).1
  · refine rows_connected hn (univ \ S) (Ioi p) p (univ.erase p \ C) (fun v => ?_)
      ?_ x y hx hy
    · have hne := cell_ne v
      rw [mem_sdiff, hmemS]
      simp only [mem_univ, true_and, mem_Iio, mem_Ioi, mem_sdiff, mem_erase,
        and_true]
      rcases lt_trichotomy (cell v).1 p with h | h | h
      · simp [h, h.ne, not_lt.mpr h.le]
      · rw [h] at hne ⊢
        simp [Ne.symm hne]
      · simp [h, h.ne', not_lt.mpr h.le]
    rcases Nat.lt_or_ge q (n - 1) with hq1 | hq1
    swap
    · refine Or.inl (card_eq_zero.mp ?_)
      rw [Fin.card_Ioi]; simp [hp]; omega
    have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ Ioi p :=
      mem_Ioi.mpr (Fin.lt_def.mpr hq1)
    -- The smallest column outside the diagonal is not taken by `C`.
    have hne : (univ.erase p).Nonempty := card_pos.mp (by rw [hE]; omega)
    set c := (univ.erase p).min' hne with hcdef
    have hcE : c ∈ univ.erase p := min'_mem _ _
    have hcC : c ∉ C := by
      intro hcC
      have hsub : univ.erase p ⊆ C := by
        intro w hw
        by_contra hwC
        exact absurd (hC c hcC w hw hwC) (not_lt.mpr (min'_le _ _ hw))
      have := card_le_card hsub
      rw [hE] at this
      omega
    refine Or.inr (Or.inr ⟨⟨n - 1, by omega⟩, hlast, c,
      mem_sdiff.mpr ⟨hcE, hcC⟩, fun h => ?_, (mem_erase.mp hcE).1⟩)
    have hsmall : ∀ w ∈ univ.erase p, w.val < n - 1 → False := by
      intro w hw hw1
      have hle : c ≤ w := min'_le _ _ hw
      rw [h] at hle
      have := Fin.le_def.mp hle
      simp at this
      omega
    by_cases h0 : q = 0
    · exact hsmall ⟨1, by omega⟩ (mem_erase.mpr ⟨fun e => by
        have := congrArg Fin.val e; simp [hp] at this; omega, mem_univ _⟩) (by simp; omega)
    · exact hsmall ⟨0, by omega⟩ (mem_erase.mpr ⟨fun e => by
        have := congrArg Fin.val e; simp [hp] at this; omega, mem_univ _⟩) (by simp; omega)

/-! ## The profile and the connectivity -/

lemma card_vertices : Fintype.card (ArrVertex n 2) = n * (n - 1) := by
  have h1 := card_matrix (univ : Finset (ArrVertex n 2))
  have h2 := card_compl_add (n := n) (S := ∅) (fun x hx => absurd hx (notMem_empty x))
  rw [matrix_univ, card_univ] at h1
  rw [h1, card_empty, Nat.cast_zero, sub_zero] at h2
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simpa using h2
  · have h3 : ((n * (n - 1) : ℕ) : ℤ) = n * ((n : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub h]; simp
    omega

/-- **Edge-isoperimetric profile of `A(n,2)`.** -/
theorem edge_profile (hn : 3 ≤ n) (R : ℕ) (hR : R < n * (n - 1)) :
    IsLeast {c : ℤ | ∃ S : Finset (ArrVertex n 2), S.card = R ∧ ((edgeBdry S).card : ℤ) = c}
      (2 * ((n : ℤ) - 1) * R - profile n R) := by
  constructor
  · obtain ⟨S, hS, hW, _⟩ := exists_rowFilled hn R hR
    exact ⟨S, hS, by rw [card_edgeBdry_eq, hS, hW]⟩
  · rintro c ⟨S, hS, rfl⟩
    have h := weight_le_profile n hn (matrix S) (matrix_offDiag S)
      (by rw [card_matrix, hS]; exact hR)
    rw [card_matrix, hS] at h
    rw [card_edgeBdry_eq, hS]
    omega

/-- **`h`-extra edge connectivity of `A(n,2)`**, for every admissible `h`. -/
theorem extra_edge_connectivity (hn : 3 ≤ n) (h : ℕ) (hh : 2 * (h + 1) ≤ n * (n - 1)) :
    IsLeast {c : ℤ | ∃ F : Finset (Sym2 (ArrVertex n 2)),
        IsExtraEdgeCut h F ∧ (F.card : ℤ) = c}
      (((Icc (h + 1) (n * (n - 1) / 2)).image
        fun R : ℕ => 2 * ((n : ℤ) - 1) * R - profile n R).min'
          ((nonempty_Icc.mpr (by omega)).image _)) := by
  classical
  set f : ℕ → ℤ := fun R => 2 * ((n : ℤ) - 1) * R - profile n R with hf
  have hne : (Icc (h + 1) (n * (n - 1) / 2)).Nonempty := nonempty_Icc.mpr (by omega)
  have hN : 6 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega : 2 ≤ n - 1)
  -- Every cut contains the boundary of a small side.
  have lower : ∀ F : Finset (Sym2 (ArrVertex n 2)), IsExtraEdgeCut h F →
      ((Icc (h + 1) (n * (n - 1) / 2)).image f).min' (hne.image _) ≤ F.card := by
    intro F hF
    obtain ⟨⟨x, y, hxy⟩, hcomp⟩ := hF
    set C := survivingComp F x with hC
    have hCy : survivingComp F y ⊆ univ \ C := by
      intro z hz
      refine mem_sdiff.mpr ⟨mem_univ _, fun hx => hxy ?_⟩
      exact (mem_filter.mp hx).2.trans (surviving_symm F (mem_filter.mp hz).2)
    have hC_ge : h + 1 ≤ C.card := hcomp x
    have hCc_ge : h + 1 ≤ (univ \ C).card := (hcomp y).trans (card_le_card hCy)
    set S := if 2 * C.card ≤ n * (n - 1) then C else univ \ C with hSdef
    have hS_lo : h + 1 ≤ S.card := by
      rw [hSdef]; split_ifs <;> assumption
    have hS_half : 2 * S.card ≤ n * (n - 1) := by
      rw [hSdef]
      split_ifs with hle
      · exact hle
      · rw [card_sdiff_of_subset (subset_univ _), card_univ, card_vertices]; omega
    have hbdry : (edgeBdry S).card ≤ F.card := by
      refine card_le_card_of_injOn (fun uv => s(uv.1, uv.2)) ?_ ?_
      · rintro ⟨u, v⟩ huv
        simp only [edgeBdry, mem_coe, mem_filter, mem_product, mem_sdiff, mem_univ,
          true_and] at huv ⊢
        by_contra hnotF
        have hsurv : survivingAdj F u v := ⟨huv.2, hnotF⟩
        rw [hSdef] at huv
        split_ifs at huv with hle
        · exact huv.1.2 (mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp huv.1.1).2.trans (.single hsurv)⟩)
        · have hvC : v ∈ C := by simpa using huv.1.2
          have huC : u ∉ C := (mem_sdiff.mp huv.1.1).2
          exact huC (mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp hvC).2.trans (.single (survivingAdj_symm F hsurv))⟩)
      · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
        rw [mem_coe] at h₁ h₂
        have hu₁ : u₁ ∈ S := (mem_product.mp (mem_filter.mp h₁).1).1
        have hv₂ : v₂ ∉ S := (mem_sdiff.mp (mem_product.mp (mem_filter.mp h₂).1).2).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd hu₁ hv₂
    have hlt : S.card < n * (n - 1) := by omega
    have hmem : f S.card ∈ (Icc (h + 1) (n * (n - 1) / 2)).image f :=
      mem_image_of_mem _ (mem_Icc.mpr ⟨hS_lo, by omega⟩)
    have h1 := (edge_profile hn S.card hlt).2 ⟨S, rfl, rfl⟩
    exact ((min'_le _ _ hmem).trans h1).trans (by exact_mod_cast hbdry)
  -- The row-filled set at a minimizing size gives a cut.
  obtain ⟨R, hR, hRmin⟩ := mem_image.mp (min'_mem _ (hne.image f))
  obtain ⟨hRlo, hRhi⟩ := mem_Icc.mp hR
  have hRN : R < n * (n - 1) := by omega
  obtain ⟨S, hS, hW, hin, hout⟩ := exists_rowFilled hn R hRN
  set F := (edgeBdry S).image (fun uv => s(uv.1, uv.2)) with hFdef
  have hcross : ∀ a b, arr_adjacent a b → (s(a, b) ∈ F ↔ ¬(a ∈ S ↔ b ∈ S)) := by
    intro a b hab
    constructor
    · intro hm
      obtain ⟨⟨u, v⟩, huv, he⟩ := mem_image.mp hm
      obtain ⟨hp, _⟩ := mem_filter.mp huv
      obtain ⟨hu, hv⟩ := mem_product.mp hp
      have hv' := (mem_sdiff.mp hv).2
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun h => hv' (h.mp hu)
      · exact fun h => hv' (h.mpr hu)
    · intro hne
      have mk : ∀ u v, arr_adjacent u v → u ∈ S → v ∉ S → s(u, v) ∈ F := by
        intro u v huv hu hv
        exact mem_image.mpr ⟨(u, v), mem_filter.mpr
          ⟨mem_product.mpr ⟨hu, mem_sdiff.mpr ⟨mem_univ _, hv⟩⟩, huv⟩, rfl⟩
      by_cases ha : a ∈ S
      · exact mk a b hab ha (fun hb => hne (iff_of_true ha hb))
      · have hb : b ∈ S := by
          by_contra hb
          exact hne (iff_of_false ha hb)
        rw [Sym2.eq_swap]
        exact mk b a (arr_adjacent_symm hab) hb ha
  have hinv : ∀ a b, ReflTransGen (survivingAdj F) a b → (a ∈ S ↔ b ∈ S) := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ h ih =>
      refine ih.trans ?_
      by_contra hne
      exact h.2 ((hcross _ _ h.1).mpr hne)
  have hcardc : (univ \ S).card = n * (n - 1) - R := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_vertices, hS]
  have hcut : IsExtraEdgeCut h F := by
    constructor
    · obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨y, hy⟩ : (univ \ S).Nonempty := card_pos.mp (by omega)
      exact ⟨x, y, fun hxy => (mem_sdiff.mp hy).2 ((hinv x y hxy).mp hx)⟩
    · intro x
      have lift : ∀ T : Finset (ArrVertex n 2), (∀ a b, a ∈ T → b ∈ T → (a ∈ S ↔ b ∈ S)) →
          (∀ y ∈ T, ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ T ∧ b ∈ T) x y) →
          T ⊆ survivingComp F x := by
        intro T hT hconn y hy
        refine mem_filter.mpr ⟨mem_univ _, ReflTransGen.mono (fun a b hab => ?_) x y (hconn y hy)⟩
        refine ⟨hab.1, fun hm => ?_⟩
        exact (hcross a b hab.1).mp hm (hT a b hab.2.1 hab.2.2)
      by_cases hx : x ∈ S
      · have := card_le_card (lift S (fun a b ha hb => iff_of_true ha hb) (hin x hx))
        omega
      · have hx' : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hx⟩
        have := card_le_card (lift (univ \ S)
          (fun a b ha hb => iff_of_false (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2)
          (hout x hx'))
        omega
  refine ⟨⟨F, hcut, le_antisymm ?_ (lower F hcut)⟩, ?_⟩
  · have h1 : F.card ≤ (edgeBdry S).card := card_image_le
    have h2 : ((edgeBdry S).card : ℤ) = f R := by
      rw [card_edgeBdry_eq, hS, hW]
    rw [← hRmin, ← h2]
    exact_mod_cast h1
  · rintro c ⟨F', hF', rfl⟩
    exact lower F' hF'

end Arrangement.A2Profile

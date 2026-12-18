import Arrangement.ArrDefs
import Arrangement.RootedBoundsResearch
import Mathlib.Tactic

/-!
# Rooted layers: the `L₁ → L₂` shadow (general `n, k`)

Fix a root `v0 ∈ A(n,k)`.  A *cell* is a pair `(p, x)` with `x` a symbol not
used by `v0`; the corresponding `L₁` vertex replaces coordinate `p` of `v0`
by `x`.  For a set `D` of cells we bound the number of vertices at graph
distance two from the root adjacent to `D`.  Everything is stated for the
actual graph `arr_adjacent`.
-/

namespace Arrangement
open Finset Function

variable {n k : ℕ}

/-- Replacing one coordinate by a symbol unused elsewhere stays injective. -/
lemma upd_inj {f : Fin k → Fin n} (hf : Injective f) (q : Fin k) (z : Fin n)
    (hz : ∀ r, r ≠ q → f r ≠ z) : Injective (update f q z) := by
  intro a b h
  by_cases ha : a = q <;> by_cases hb : b = q
  · rw [ha, hb]
  · subst ha
    have : z = f b := by simpa [update_apply, hb] using h
    exact absurd this.symm (hz b hb)
  · subst hb
    have : f a = z := by simpa [update_apply, ha] using h
    exact absurd this (hz a ha)
  · have : f a = f b := by simpa [update_apply, ha, hb] using h
    exact hf this

/-- Replace coordinate `q` of `u` by `z`, where `z` is used by no other coordinate. -/
def setCoord (u : ArrVertex n k) (q : Fin k) (z : Fin n)
    (hz : ∀ r, r ≠ q → u.val r ≠ z) : ArrVertex n k :=
  ⟨update u.val q z, upd_inj u.property q z hz⟩

lemma setCoord_val (u : ArrVertex n k) (q z hz) (r : Fin k) :
    (setCoord u q z hz).val r = if r = q then z else u.val r := by
  simp [setCoord, update_apply]

/-- A vertex differing from `u` in exactly the coordinate `q` is adjacent. -/
lemma adj_setCoord (u : ArrVertex n k) (q z hz) (hne : u.val q ≠ z) :
    arr_adjacent u (setCoord u q z hz) := by
  unfold arr_adjacent
  have : (Finset.univ.filter fun r : Fin k => u.val r ≠ (setCoord u q z hz).val r)
      = {q} := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_singleton, setCoord_val]
    by_cases hr : r = q
    · simp [hr, hne]
    · simp [hr]
  rw [this]; simp

/-- Adjacent vertices differing in a given coordinate agree elsewhere. -/
lemma agree_of_adj_of_ne {u w : ArrVertex n k} (h : arr_adjacent u w) (q : Fin k)
    (hq : u.val q ≠ w.val q) (r : Fin k) (hr : r ≠ q) : u.val r = w.val r := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  have hqm : q ∈ Finset.univ.filter (fun p : Fin k => u.val p ≠ w.val p) := by simp [hq]
  rw [hp] at hqm
  have hqp : q = p := mem_singleton.mp hqm
  by_contra hne
  have : r ∈ Finset.univ.filter (fun p : Fin k => u.val p ≠ w.val p) := by simp [hne]
  rw [hp] at this
  exact hr ((mem_singleton.mp this).trans hqp.symm)

/-- Two vertices differing in two distinct coordinates are not adjacent. -/
lemma not_adj_of_two_diff {u w : ArrVertex n k} (p q : Fin k) (hpq : p ≠ q)
    (hp : u.val p ≠ w.val p) (hq : u.val q ≠ w.val q) : ¬ arr_adjacent u w := by
  intro h
  exact hpq (by
    have := agree_of_adj_of_ne h p hp q (Ne.symm hpq)
    exact absurd this hq)

/-! ### Cells and their second-layer neighbours -/

/-- A cell: coordinate `p` and a symbol `x` unused by the root. -/
abbrev Cell (v0 : ArrVertex n k) := { c : Fin k × Fin n // ∀ r, v0.val r ≠ c.2 }

/-- The `L₁` vertex of a cell. -/
def cellV (v0 : ArrVertex n k) (c : Cell v0) : ArrVertex n k :=
  setCoord v0 c.1.1 c.1.2 (fun r _ => c.2 r)

lemma cellV_val (v0 : ArrVertex n k) (c : Cell v0) (r : Fin k) :
    (cellV v0 c).val r = if r = c.1.1 then c.1.2 else v0.val r := setCoord_val _ _ _ _ _

/-- Neighbours of a cell vertex that lie at distance two from the root. -/
def N2 (v0 : ArrVertex n k) (c : Cell v0) : Finset (ArrVertex n k) :=
  Finset.univ.filter fun w => arr_adjacent (cellV v0 c) w ∧ w ≠ v0 ∧ ¬ arr_adjacent v0 w

/-- Structure of a layer-two neighbour of a cell vertex. -/
lemma N2_struct (v0 : ArrVertex n k) (c : Cell v0) {w : ArrVertex n k}
    (hw : w ∈ N2 v0 c) :
    ∃ r, r ≠ c.1.1 ∧ w.val c.1.1 = c.1.2 ∧
      ∀ q, q ≠ r → w.val q = (cellV v0 c).val q := by
  simp only [N2, mem_filter, mem_univ, true_and] at hw
  obtain ⟨hadj, hne, hnadj⟩ := hw
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hadj
  have hrm : r ∈ Finset.univ.filter (fun p : Fin k => (cellV v0 c).val p ≠ w.val p) := by
    rw [hr]; simp
  have hrne : (cellV v0 c).val r ≠ w.val r := (mem_filter.mp hrm).2
  have hagree : ∀ q, q ≠ r → w.val q = (cellV v0 c).val q := fun q hq =>
    (agree_of_adj_of_ne hadj r hrne q hq).symm
  have hrp : r ≠ c.1.1 := by
    intro hrp
    by_cases hwr : w.val r = v0.val r
    · apply hne
      apply Subtype.ext; funext q
      by_cases hq : q = r
      · rw [hq]; exact hwr
      · have hq' : q ≠ c.1.1 := by rw [← hrp]; exact hq
        rw [hagree q hq, cellV_val]; simp [hq']
    · apply hnadj
      unfold arr_adjacent
      have : (Finset.univ.filter fun q : Fin k => v0.val q ≠ w.val q) = {r} := by
        ext q
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        by_cases hq : q = r
        · simp [hq, Ne.symm hwr]
        · have hq' : q ≠ c.1.1 := by rw [← hrp]; exact hq
          rw [hagree q hq, cellV_val]; simp [hq', hq]
      rw [this]; simp
  refine ⟨r, hrp, ?_, hagree⟩
  rw [hagree _ (Ne.symm hrp), cellV_val]; simp


/-- Two cells with distinct rows have at most one common layer-two neighbour,
which is determined by the two cells. -/
lemma N2_inter_form (v0 : ArrVertex n k) (c c' : Cell v0) (hp : c.1.1 ≠ c'.1.1)
    {w : ArrVertex n k} (hw : w ∈ N2 v0 c) (hw' : w ∈ N2 v0 c') (q : Fin k) :
    w.val q = if q = c'.1.1 then c'.1.2 else (cellV v0 c).val q := by
  obtain ⟨r, hr, hwp, hag⟩ := N2_struct v0 c hw
  obtain ⟨r', hr', hwp', _⟩ := N2_struct v0 c' hw'
  have hrp : r = c'.1.1 := by
    by_contra hne
    have h1 := hag c'.1.1 (Ne.symm hne)
    rw [cellV_val] at h1
    simp only [Ne.symm hp, ite_false] at h1
    exact c'.2 c'.1.1 (by rw [← h1]; exact hwp'.symm ▸ rfl)
  by_cases hq : q = c'.1.1
  · simpa [hq] using hwp'
  · simpa [hq] using hag q (by rw [hrp]; exact hq)

lemma N2_inter_le (v0 : ArrVertex n k) (c c' : Cell v0) (hne : c ≠ c') :
    (N2 v0 c ∩ N2 v0 c').card ≤
      if (c.1.1 ≠ c'.1.1 ∧ c.1.2 ≠ c'.1.2) then 1 else 0 := by
  split_ifs with hg
  · apply Finset.card_le_one.mpr
    intro w hw w' hw'
    rw [mem_inter] at hw hw'
    apply Subtype.ext; funext q
    rw [N2_inter_form v0 c c' hg.1 hw.1 hw.2 q, N2_inter_form v0 c c' hg.1 hw'.1 hw'.2 q]
  · apply Nat.le_of_eq
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_inter] at hw
    obtain ⟨r, _, hwp, _⟩ := N2_struct v0 c hw.1
    obtain ⟨r', _, hwp', _⟩ := N2_struct v0 c' hw.2
    by_cases hp : c.1.1 = c'.1.1
    · apply hne
      have hx : c.1.2 = c'.1.2 := by rw [← hwp, ← hwp', hp]
      exact Subtype.ext (Prod.ext hp hx)
    · have hx : c.1.2 = c'.1.2 := by
        by_contra hx; exact hg ⟨hp, hx⟩
      exact hp (w.property (by rw [hwp, hwp', hx]))


lemma card_unused (u : ArrVertex n k) :
    (Finset.univ.filter fun z : Fin n => ∀ r, u.val r ≠ z).card = n - k := by
  have h : (Finset.univ.filter fun z : Fin n => ∀ r, u.val r ≠ z) =
      Finset.univ \ Finset.univ.image u.val := by
    ext z; simp
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_image_of_injective _ u.property]
  simp

/-- Each cell vertex has at least `(k-1)(n-k)` layer-two neighbours. -/
lemma card_N2_ge (v0 : ArrVertex n k) (c : Cell v0) :
    (k - 1) * (n - k) ≤ (N2 v0 c).card := by
  set u := cellV v0 c with hu
  have hT : ((Finset.univ.filter fun q : Fin k => q ≠ c.1.1) ×ˢ
      (Finset.univ.filter fun z : Fin n => ∀ r, u.val r ≠ z)).card = (k - 1) * (n - k) := by
    rw [Finset.card_product, card_unused, Finset.filter_ne' , Finset.card_erase_of_mem
      (Finset.mem_univ _)]
    simp
  rw [← hT]
  let F : Fin k × Fin n → ArrVertex n k := fun qz =>
    if h : ∀ r, r ≠ qz.1 → u.val r ≠ qz.2 then setCoord u qz.1 qz.2 h else v0
  have hF : ∀ qz : Fin k × Fin n, ∀ h : (∀ r, r ≠ qz.1 → u.val r ≠ qz.2),
      F qz = setCoord u qz.1 qz.2 h := fun qz h => dite_eq_left h
  apply Finset.card_le_card_of_injOn F
  · intro qz hqz
    simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at hqz
    obtain ⟨hq, hz⟩ := hqz
    have h : ∀ r, r ≠ qz.1 → u.val r ≠ qz.2 := fun r _ => hz r
    rw [Finset.mem_coe, hF qz h]
    have hval := setCoord_val u qz.1 qz.2 h
    have hp : (setCoord u qz.1 qz.2 h).val c.1.1 = c.1.2 := by
      rw [hval]; simp [Ne.symm hq, hu, cellV_val]
    have hv0q : v0.val qz.1 = u.val qz.1 := by rw [hu, cellV_val]; simp [hq]
    simp only [N2, mem_filter, mem_univ, true_and]
    refine ⟨adj_setCoord u qz.1 qz.2 h (hz _), ?_, ?_⟩
    · intro heq
      have := congrArg (fun v : ArrVertex n k => v.val c.1.1) heq
      rw [hp] at this
      exact c.2 c.1.1 this.symm
    · apply not_adj_of_two_diff c.1.1 qz.1 (Ne.symm hq)
      · rw [hp]; exact c.2 _
      · rw [hval]; simp only [ite_true]; rw [hv0q]; exact hz _
  · intro a ha b hb hab
    simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at ha hb
    have h1 : ∀ r, r ≠ a.1 → u.val r ≠ a.2 := fun r _ => ha.2 r
    have h2 : ∀ r, r ≠ b.1 → u.val r ≠ b.2 := fun r _ => hb.2 r
    rw [hF a h1, hF b h2] at hab
    have e1 := congrArg (fun v : ArrVertex n k => v.val a.1) hab
    simp only [setCoord_val] at e1
    by_cases hq : a.1 = b.1
    · simp only [hq, ite_true] at e1
      exact Prod.ext hq e1
    · simp only [hq, ite_true, ite_false] at e1
      exact absurd e1.symm (ha.2 a.1)


/-! ### Inclusion–exclusion at pairs -/

/-- Two cells are *crossing* when they lie in different rows and different columns. -/
def gi (v0 : ArrVertex n k) (c c' : Cell v0) : ℕ :=
  if c.1.1 ≠ c'.1.1 ∧ c.1.2 ≠ c'.1.2 then 1 else 0

lemma gi_comm (v0 : ArrVertex n k) (c c' : Cell v0) : gi v0 c c' = gi v0 c' c := by
  unfold gi
  by_cases h : c.1.1 ≠ c'.1.1 ∧ c.1.2 ≠ c'.1.2
  · rw [ite_eq_left h, ite_eq_left ⟨Ne.symm h.1, Ne.symm h.2⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨Ne.symm h'.1, Ne.symm h'.2⟩)]

lemma gi_self (v0 : ArrVertex n k) (c : Cell v0) : gi v0 c c = 0 := by
  simp [gi]

/-- Union of the layer-two neighbourhoods of a set of cells. -/
def U2 (v0 : ArrVertex n k) (D : Finset (Cell v0)) : Finset (ArrVertex n k) :=
  D.biUnion (N2 v0)

/-- Bonferroni lower bound for the layer-two shadow. -/
theorem shadow_ineq (v0 : ArrVertex n k) (D : Finset (Cell v0)) :
    2 * (D.card * ((k - 1) * (n - k))) ≤
      2 * (U2 v0 D).card + ∑ x ∈ D, ∑ y ∈ D, gi v0 x y := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert c D hc ih =>
    have hU : U2 v0 (insert c D) = N2 v0 c ∪ U2 v0 D := by
      simp [U2, Finset.biUnion_insert]
    have hinter : (N2 v0 c ∩ U2 v0 D).card ≤ ∑ y ∈ D, gi v0 c y := by
      unfold U2
      rw [Finset.inter_biUnion]
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun y hy => ?_)
      have := N2_inter_le v0 c y (fun h => hc (h ▸ hy))
      simpa [gi] using this
    have hcu := Finset.card_union_add_card_inter (N2 v0 c) (U2 v0 D)
    have hN := card_N2_ge v0 c
    have hsum : ∑ x ∈ insert c D, ∑ y ∈ insert c D, gi v0 x y =
        2 * ∑ y ∈ D, gi v0 c y + ∑ x ∈ D, ∑ y ∈ D, gi v0 x y := by
      rw [Finset.sum_insert hc, Finset.sum_insert hc, gi_self, zero_add]
      have : ∑ x ∈ D, ∑ y ∈ insert c D, gi v0 x y =
          ∑ x ∈ D, gi v0 x c + ∑ x ∈ D, ∑ y ∈ D, gi v0 x y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_insert hc]
      rw [this]
      have hs : ∑ x ∈ D, gi v0 x c = ∑ y ∈ D, gi v0 c y :=
        Finset.sum_congr rfl fun x _ => gi_comm v0 x c
      rw [hs]; ring
    rw [hsum, Finset.card_insert_of_notMem hc, hU]
    have : (k - 1) * (n - k) ≤ (N2 v0 c).card := hN
    nlinarith [ih, hcu, hinter, this]


/-! ### Row/column bookkeeping -/

/-- Ordered pairs with equal keys are counted by the squares of the fibre sizes. -/
lemma sum_same_key {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (D : Finset α) (key : α → ι) :
    ∑ x ∈ D, ∑ y ∈ D, (if key x = key y then 1 else 0) =
      ∑ i, (D.filter (fun x => key x = i)).card ^ 2 := by
  have h1 : ∀ x ∈ D, ∑ y ∈ D, (if key x = key y then 1 else 0) =
      (D.filter (fun y => key y = key x)).card := by
    intro x _
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun y _ => by simp only [eq_comm]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise D key]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (D.filter (fun y => key y = i)).card)
    (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
  simp [sq]

/-- Row counts `f p` and column counts `g s` of a set of cells. -/
def rowCnt (v0 : ArrVertex n k) (D : Finset (Cell v0)) (p : Fin k) : ℕ :=
  (D.filter fun c => c.1.1 = p).card

def colCnt (v0 : ArrVertex n k) (D : Finset (Cell v0)) (s : Fin n) : ℕ :=
  (D.filter fun c => c.1.2 = s).card

lemma sum_rowCnt (v0 : ArrVertex n k) (D : Finset (Cell v0)) :
    ∑ p, rowCnt v0 D p = D.card := by
  unfold rowCnt
  simpa using Finset.sum_card_fiberwise_eq_card_filter D Finset.univ (fun c => c.1.1) |>.trans (by simp)

lemma sum_colCnt (v0 : ArrVertex n k) (D : Finset (Cell v0)) :
    ∑ s, colCnt v0 D s = D.card := by
  unfold colCnt
  simpa using Finset.sum_card_fiberwise_eq_card_filter D Finset.univ (fun c => c.1.2) |>.trans (by simp)

/-- Every ordered pair of cells is crossing, same-row, same-column, or equal;
equal pairs are both same-row and same-column. -/
lemma gi_add (v0 : ArrVertex n k) (x y : Cell v0) :
    1 + (if x = y then 1 else 0) =
      gi v0 x y + (if x.1.1 = y.1.1 then 1 else 0) + (if x.1.2 = y.1.2 then 1 else 0) := by
  unfold gi
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : ¬ (x.1.1 = y.1.1 ∧ x.1.2 = y.1.2) := fun h =>
      hxy (Subtype.ext (Prod.ext h.1 h.2))
    by_cases h1 : x.1.1 = y.1.1 <;> by_cases h2 : x.1.2 = y.1.2 <;> simp_all

/-- Total number of ordered crossing pairs. -/
lemma sum_gi (v0 : ArrVertex n k) (D : Finset (Cell v0)) :
    (∑ x ∈ D, ∑ y ∈ D, gi v0 x y) + ∑ p, rowCnt v0 D p ^ 2 + ∑ s, colCnt v0 D s ^ 2 =
      D.card ^ 2 + D.card := by
  have hr := sum_same_key D (fun c : Cell v0 => c.1.1)
  have hc := sum_same_key D (fun c : Cell v0 => c.1.2)
  have hsum : ∑ x ∈ D, ∑ y ∈ D, (1 + (if x = y then 1 else 0)) =
      ∑ x ∈ D, ∑ y ∈ D, (gi v0 x y + (if x.1.1 = y.1.1 then 1 else 0)
        + (if x.1.2 = y.1.2 then 1 else 0)) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => gi_add v0 x y
  simp only [Finset.sum_add_distrib] at hsum
  have e1 : (∑ x ∈ D, ∑ y ∈ D, (1 : ℕ)) +
      ∑ x ∈ D, ∑ y ∈ D, (if x = y then 1 else 0) = D.card ^ 2 + D.card := by
    simp [sq]
  rw [hr, hc] at hsum
  unfold rowCnt colCnt
  omega


/-! ### The exact lower bound -/

lemma two_choose_add (x : ℕ) : 2 * Nat.choose x 2 + x = x ^ 2 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [Nat.choose_two_right]
    obtain ⟨c, hc⟩ := Nat.even_mul_pred_self x
    rw [hc]
    have : (c + c) / 2 = c := by omega
    rw [this]
    have h2 : x * (x - 1) = c + c := hc
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    simp at h2 ⊢
    nlinarith [h2]

/-- The layer-two shadow of a set `D` of cells in `A(n,k)`:
`d (k-1)(n-k) + Σ C(f_p,2) + Σ C(g_s,2) ≤ |N₂(D)| + C(d,2)`,
where `f_p`, `g_s` are the row and column counts of `D`. -/
theorem shadow_rowcol (v0 : ArrVertex n k) (D : Finset (Cell v0)) :
    D.card * ((k - 1) * (n - k)) + ∑ p, Nat.choose (rowCnt v0 D p) 2 +
        ∑ s, Nat.choose (colCnt v0 D s) 2 ≤
      (U2 v0 D).card + Nat.choose D.card 2 := by
  have h1 := shadow_ineq v0 D
  have h2 := sum_gi v0 D
  have hf : 2 * ∑ p, Nat.choose (rowCnt v0 D p) 2 + D.card = ∑ p, rowCnt v0 D p ^ 2 := by
    rw [← sum_rowCnt v0 D, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => two_choose_add _
  have hg : 2 * ∑ s, Nat.choose (colCnt v0 D s) 2 + D.card = ∑ s, colCnt v0 D s ^ 2 := by
    rw [← sum_colCnt v0 D, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => two_choose_add _
  have hd := two_choose_add D.card
  omega


/-- The symbols unused by the root: the columns of the cell grid. -/
def outSyms (v0 : ArrVertex n k) : Finset (Fin n) :=
  Finset.univ.filter fun z => ∀ r, v0.val r ≠ z

lemma card_outSyms (v0 : ArrVertex n k) : (outSyms v0).card = n - k := card_unused v0

lemma colCnt_eq_zero (v0 : ArrVertex n k) (D : Finset (Cell v0)) (s : Fin n)
    (hs : s ∉ outSyms v0) : colCnt v0 D s = 0 := by
  unfold colCnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  apply hs
  simp only [outSyms, mem_filter, mem_univ, true_and]
  rw [← hc]; exact c.2

/-- Sums over the symbols can be restricted to the `n-k` unused ones. -/
lemma sum_outSyms (v0 : ArrVertex n k) (F : Fin n → ℕ) (hF : ∀ s, s ∉ outSyms v0 → F s = 0)
    (e : Fin (n - k) ≃ outSyms v0) : ∑ s, F s = ∑ j : Fin (n - k), F (e j).1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (outSyms v0)) (fun s _ hs => hF s hs),
    ← Finset.sum_coe_sort]
  exact (Fintype.sum_equiv e (fun j => F (e j).1) (fun s : outSyms v0 => F s.1)
    fun j => rfl).symm

lemma choose_le_cells (d K M : ℕ) (hK : 1 ≤ K) (_hM : 1 ≤ M) (hd : d ≤ (K + 1) * M) :
    Nat.choose d 2 ≤ d * (K * M) := by
  have h2 := two_choose_add d
  have hdd : d ≤ 2 * (K * M) + 1 := by nlinarith
  have hsq : d * d ≤ d * (2 * (K * M) + 1) := Nat.mul_le_mul_left _ hdd
  nlinarith [h2]

lemma card_cells_le (v0 : ArrVertex n k) (D : Finset (Cell v0)) :
    D.card ≤ k * (n - k) := by
  have : D.card ≤ ((Finset.univ : Finset (Fin k)) ×ˢ outSyms v0).card := by
    apply Finset.card_le_card_of_injOn (fun c : Cell v0 => c.1)
    · intro c _
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
        Finset.mem_coe, outSyms, mem_filter, mem_univ]
      exact c.2
    · intro a _ b _ h
      exact Subtype.ext h
  rwa [Finset.card_product, card_outSyms, Finset.card_univ, Fintype.card_fin] at this

/-- **Layer-two shadow, `BMin` form.**  For every set `D` of root neighbours in
`A(n,k)` (with `2 ≤ k < n`), the number of distance-two vertices adjacent to
`D` is at least `BMin k (n-k) |D|`. -/
theorem BMin_le_shadow (v0 : ArrVertex n k) (hk : 2 ≤ k) (hkn : k < n)
    (D : Finset (Cell v0)) : BMin k (n - k) D.card ≤ (U2 v0 D).card := by
  have hm : 0 < n - k := by omega
  let e : Fin (n - k) ≃ outSyms v0 := (Finset.equivFinOfCardEq (card_outSyms v0)).symm
  have hcols := sum_outSyms v0 (fun s => Nat.choose (colCnt v0 D s) 2)
    (fun s hs => by rw [colCnt_eq_zero v0 D s hs]; simp) e
  have hgsum := sum_outSyms v0 (fun s => colCnt v0 D s)
    (fun s hs => colCnt_eq_zero v0 D s hs) e
  rw [sum_colCnt] at hgsum
  have hb := bMin_le_of_rowcol k (n - k) D.card (by omega) hm (rowCnt v0 D)
    (fun j => colCnt v0 D (e j).1) (sum_rowCnt v0 D) hgsum.symm
  have hmain := shadow_rowcol v0 D
  rw [hcols] at hmain
  have : D.card * (k - 1) * (n - k) = D.card * ((k - 1) * (n - k)) := by ring
  rw [this] at hb
  have hd := card_cells_le v0 D
  have hC := choose_le_cells D.card (k - 1) (n - k) (by omega) hm
    (by have : k = (k - 1) + 1 := by omega
        rw [← this]; exact hd)
  omega

end Arrangement

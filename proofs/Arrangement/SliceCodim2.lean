import Arrangement.PenaltyExact
import Arrangement.AlphabetLocalization

/-!
# Codimension-2 slice identities for `A(n,k)`

Fix two coordinates `p ≠ q` and slice a set `V ⊆ A(n,k)` by the remaining
`k - 2` coordinates (`drop2`).  Writing `P_zp` and `P_zq` for the coordinate
`p`- and `q`-value sets in the slice over `z`:

* the two-coordinate boundary overlap satisfies
  `I_pq = ∑_z (|P_zp|·|P_zq| − |P_zp ∩ P_zq| − |V_z|)`;
* the sum of the two coordinate defects satisfies
  `D_p + D_q = ∑_z (2|V_z| − |P_zp| − |P_zq|)`;
* the remaining coordinate defects decompose over the `(p,q)`-fibers;
* the collision excess equals the score remainder `R·k·m − |∂V| − (m+1)D`
  and equals `∑_w (mult V w − 1)`;
* every two-coordinate overlap is at most the collision excess, and the
  collision excess is at most the sum over unordered coordinate pairs.

This is the Lean counterpart of `scripts/check_codim2_identities.py`.
-/

namespace Arrangement

open Finset

variable {n k : ℕ}

/-- Delete coordinates `p` and `q` from an arrangement vertex. -/
def drop2 (v : ArrVertex n k) (p q : Fin k) :
    ({r : Fin k // r ≠ p ∧ r ≠ q} → Fin n) :=
  fun r => v.1 r.1

/-- Fiber of `V` over the remaining `(k-2)`-coordinate word `z`. -/
def slice2 (V : Finset (ArrVertex n k)) (p q : Fin k)
    (z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n) : Finset (ArrVertex n k) :=
  V.filter (fun v => drop2 v p q = z)

/-- Coordinate `p` values occurring in one codimension-2 slice. -/
def slice2P (V : Finset (ArrVertex n k)) (p q : Fin k)
    (z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n) : Finset (Fin n) :=
  (slice2 V p q z).image (fun v => v.1 p)

/-- Coordinate `q` values occurring in one codimension-2 slice. -/
def slice2Q (V : Finset (ArrVertex n k)) (p q : Fin k)
    (z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n) : Finset (Fin n) :=
  (slice2 V p q z).image (fun v => v.1 q)

/-- The `(p,q)` pairs actually occurring in a codimension-2 slice. -/
def pairSet2 (V : Finset (ArrVertex n k)) (p q : Fin k)
    (z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n) :
    Finset (Fin n × Fin n) :=
  (slice2 V p q z).image (fun v => (v.1 p, v.1 q))

/-- Allowed external `(p,q)` pairs in one slice: they use a `p`-value and a
`q`-value from the slice, are distinct (injectivity), and are not already a
vertex of the slice. -/
def allowedPairs2 (V : Finset (ArrVertex n k)) (p q : Fin k)
    (z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n) :
    Finset (Fin n × Fin n) :=
  ((slice2P V p q z) ×ˢ (slice2Q V p q z)).filter
    (fun xy => xy.1 ≠ xy.2 ∧ xy ∉ pairSet2 V p q z)

/-- Per-coordinate defect `D_r(V) = |V| − |π_r(V)|`. -/
def coordDefect (V : Finset (ArrVertex n k)) (r : Fin k) : ℕ :=
  V.card - unique_roots r V

/-- The fiber of `V` with fixed `(p,q)` coordinates. -/
def slicePair (V : Finset (ArrVertex n k)) (p q : Fin k)
    (xy : Fin n × Fin n) : Finset (ArrVertex n k) :=
  V.filter (fun v => v.1 p = xy.1 ∧ v.1 q = xy.2)

/-- The `(p,q)` coordinate pairs occurring in `V`. -/
def pairImage (V : Finset (ArrVertex n k)) (p q : Fin k) :
    Finset (Fin n × Fin n) :=
  V.image (fun v => (v.1 p, v.1 q))

/-- Sum of two-coordinate boundary overlaps over unordered coordinate pairs. -/
def pairOverlapSum (V : Finset (ArrVertex n k)) : ℕ :=
  ∑ pq ∈ ((Finset.univ : Finset (Fin k × Fin k)).filter (fun pq => pq.1 < pq.2)),
    (coord_boundary V pq.1 ∩ coord_boundary V pq.2).card

lemma unique_roots_le_card (V : Finset (ArrVertex n k)) (r : Fin k) :
    unique_roots r V ≤ V.card := by
  unfold unique_roots
  exact Finset.card_image_le

lemma eq_of_drop2_eq_of_pq_eq {v w : ArrVertex n k} {p q : Fin k}
    (hd : drop2 v p q = drop2 w p q)
    (hp : v.1 p = w.1 p) (hq : v.1 q = w.1 q) : v = w := by
  apply Subtype.ext
  funext r
  by_cases hrp : r = p
  · subst hrp
    exact hp
  · by_cases hrq : r = q
    · subst hrq
      exact hq
    · have h := congrFun hd ⟨r, hrp, hrq⟩
      simpa [drop2] using h

lemma card_eq_sum_slice2 (V : Finset (ArrVertex n k)) (p q : Fin k) :
    V.card = ∑ z ∈ V.image (fun v => drop2 v p q),
      (slice2 V p q z).card := by
  classical
  exact Finset.card_eq_sum_card_fiberwise
    (f := fun v => drop2 v p q)
    (s := V)
    (t := V.image (fun v => drop2 v p q))
    (fun v hv => Finset.mem_image_of_mem _ hv)

private lemma root_fiber_card_eq_slice2Q (V : Finset (ArrVertex n k))
    {p q : Fin k} (hpq : p ≠ q)
    (z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n) :
    ((V.image (fun v => drop_pos v p)).filter
        (fun r => (fun a : {x : Fin k // x ≠ p ∧ x ≠ q} =>
          r ⟨a.1, a.2.1⟩) = z)).card =
      (slice2Q V p q z).card := by
  classical
  let R := V.image (fun v => drop_pos v p)
  let restrict : ({x : Fin k // x ≠ p} → Fin n) →
      ({x : Fin k // x ≠ p ∧ x ≠ q} → Fin n) :=
    fun r a => r ⟨a.1, a.2.1⟩
  let target := slice2Q V p q z
  let f : ({x : Fin k // x ≠ p} → Fin n) → Fin n :=
    fun r => r ⟨q, hpq.symm⟩
  have hbij : (R.filter (fun r => restrict r = z)).card = target.card := by
    apply Finset.card_bij (fun r _ => f r)
    · intro r hr
      simp only [R, target, slice2Q, Finset.mem_filter, Finset.mem_image] at hr ⊢
      obtain ⟨⟨v, hv, rfl⟩, hrestrict⟩ := hr
      refine ⟨v, ?_, rfl⟩
      simp only [slice2, Finset.mem_filter]
      refine ⟨hv, ?_⟩
      funext a
      have h := congrFun hrestrict a
      simpa [restrict, drop_pos, drop2] using h
    · intro r1 hr1 r2 hr2 heq
      simp only [R, Finset.mem_filter, Finset.mem_image] at hr1 hr2
      obtain ⟨⟨v1, hv1, rfl⟩, hrestrict1⟩ := hr1
      obtain ⟨⟨v2, hv2, rfl⟩, hrestrict2⟩ := hr2
      funext a
      by_cases haq : a.1 = q
      · have ha : a = ⟨q, hpq.symm⟩ := Subtype.ext haq
        subst ha
        exact heq
      · have h1 := congrFun hrestrict1 ⟨a.1, a.2, haq⟩
        have h2 := congrFun hrestrict2 ⟨a.1, a.2, haq⟩
        simpa [restrict, drop_pos, drop2] using h1.trans h2.symm
    · intro y hy
      simp only [target, slice2Q, Finset.mem_image] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      simp only [slice2, Finset.mem_filter] at hv
      refine ⟨drop_pos v p, ?_, rfl⟩
      simp only [R, Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨v, hv.1, rfl⟩, ?_⟩
      funext a
      have h := congrFun hv.2 a
      simpa [restrict, drop_pos, drop2] using h
  simpa [R, restrict, target] using hbij

/-- Root count at `p` decomposed over codimension-2 slices: it is the sum of
the sizes of the `q`-value sets. -/
lemma unique_roots_eq_sum_slice2Q (V : Finset (ArrVertex n k))
    {p q : Fin k} (hpq : p ≠ q) :
    unique_roots p V =
      ∑ z ∈ V.image (fun v => drop2 v p q), (slice2Q V p q z).card := by
  classical
  let Z := V.image (fun v => drop2 v p q)
  let R := V.image (fun v => drop_pos v p)
  let restrict : ({x : Fin k // x ≠ p} → Fin n) →
      ({x : Fin k // x ≠ p ∧ x ≠ q} → Fin n) :=
    fun r a => r ⟨a.1, a.2.1⟩
  have hmem : ∀ r ∈ R, restrict r ∈ Z := by
    intro r hr
    simp only [R, Finset.mem_image] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    simp only [Z, Finset.mem_image]
    exact ⟨v, hv, rfl⟩
  have h := Finset.card_eq_sum_card_fiberwise (f := restrict) (s := R) (t := Z) hmem
  have hcard : R.card = unique_roots p V := rfl
  rw [hcard] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro z _
  exact root_fiber_card_eq_slice2Q V hpq z

private lemma root_fiber_card_eq_slice2P (V : Finset (ArrVertex n k))
    {p q : Fin k} (hpq : p ≠ q)
    (z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n) :
    ((V.image (fun v => drop_pos v q)).filter
        (fun r => (fun a : {x : Fin k // x ≠ p ∧ x ≠ q} =>
          r ⟨a.1, a.2.2⟩) = z)).card =
      (slice2P V p q z).card := by
  classical
  let R := V.image (fun v => drop_pos v q)
  let restrict : ({x : Fin k // x ≠ q} → Fin n) →
      ({x : Fin k // x ≠ p ∧ x ≠ q} → Fin n) :=
    fun r a => r ⟨a.1, a.2.2⟩
  let target := slice2P V p q z
  let f : ({x : Fin k // x ≠ q} → Fin n) → Fin n :=
    fun r => r ⟨p, hpq⟩
  have hbij : (R.filter (fun r => restrict r = z)).card = target.card := by
    apply Finset.card_bij (fun r _ => f r)
    · intro r hr
      simp only [R, target, slice2P, Finset.mem_filter, Finset.mem_image] at hr ⊢
      obtain ⟨⟨v, hv, rfl⟩, hrestrict⟩ := hr
      refine ⟨v, ?_, rfl⟩
      simp only [slice2, Finset.mem_filter]
      refine ⟨hv, ?_⟩
      funext a
      have h := congrFun hrestrict a
      simpa [restrict, drop_pos, drop2] using h
    · intro r1 hr1 r2 hr2 heq
      simp only [R, Finset.mem_filter, Finset.mem_image] at hr1 hr2
      obtain ⟨⟨v1, hv1, rfl⟩, hrestrict1⟩ := hr1
      obtain ⟨⟨v2, hv2, rfl⟩, hrestrict2⟩ := hr2
      funext a
      by_cases hap : a.1 = p
      · have ha : a = ⟨p, hpq⟩ := Subtype.ext hap
        subst ha
        exact heq
      · have h1 := congrFun hrestrict1 ⟨a.1, hap, a.2⟩
        have h2 := congrFun hrestrict2 ⟨a.1, hap, a.2⟩
        simpa [restrict, drop_pos, drop2] using h1.trans h2.symm
    · intro x hx
      simp only [target, slice2P, Finset.mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      simp only [slice2, Finset.mem_filter] at hv
      refine ⟨drop_pos v q, ?_, rfl⟩
      simp only [R, Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨v, hv.1, rfl⟩, ?_⟩
      funext a
      have h := congrFun hv.2 a
      simpa [restrict, drop_pos, drop2] using h
  simpa [R, restrict, target] using hbij

/-- Root count at `q` decomposed over codimension-2 slices: it is the sum of
the sizes of the `p`-value sets. -/
lemma unique_roots_eq_sum_slice2P (V : Finset (ArrVertex n k))
    {p q : Fin k} (hpq : p ≠ q) :
    unique_roots q V =
      ∑ z ∈ V.image (fun v => drop2 v p q), (slice2P V p q z).card := by
  classical
  let Z := V.image (fun v => drop2 v p q)
  let R := V.image (fun v => drop_pos v q)
  let restrict : ({x : Fin k // x ≠ q} → Fin n) →
      ({x : Fin k // x ≠ p ∧ x ≠ q} → Fin n) :=
    fun r a => r ⟨a.1, a.2.2⟩
  have hmem : ∀ r ∈ R, restrict r ∈ Z := by
    intro r hr
    simp only [R, Finset.mem_image] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    simp only [Z, Finset.mem_image]
    exact ⟨v, hv, rfl⟩
  have h := Finset.card_eq_sum_card_fiberwise (f := restrict) (s := R) (t := Z) hmem
  have hcard : R.card = unique_roots q V := rfl
  rw [hcard] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro z _
  exact root_fiber_card_eq_slice2P V hpq z

/-- **Identity (b).** The sum of the two coordinate defects is the sum over
codimension-2 slices of `2|V_z| − |P_zp| − |P_zq|`. -/
theorem codim2_defect_pair_identity (V : Finset (ArrVertex n k))
    {p q : Fin k} (hpq : p ≠ q) :
    coordDefect V p + coordDefect V q =
      ∑ z ∈ V.image (fun v => drop2 v p q),
        (2 * (slice2 V p q z).card -
          (slice2P V p q z).card - (slice2Q V p q z).card) := by
  classical
  let Z := V.image (fun v => drop2 v p q)
  have hR := card_eq_sum_slice2 V p q
  have hUp := unique_roots_eq_sum_slice2Q V hpq
  have hUq := unique_roots_eq_sum_slice2P V hpq
  have hPle : ∀ z ∈ Z, (slice2P V p q z).card ≤ (slice2 V p q z).card := by
    intro z _
    exact Finset.card_image_le
  have hQle : ∀ z ∈ Z, (slice2Q V p q z).card ≤ (slice2 V p q z).card := by
    intro z _
    exact Finset.card_image_le
  have hDp : coordDefect V p =
      ∑ z ∈ Z, ((slice2 V p q z).card - (slice2Q V p q z).card) := by
    unfold coordDefect
    rw [hR, hUp, ← Finset.sum_tsub_distrib Z (fun z hz => hQle z hz)]
  have hDq : coordDefect V q =
      ∑ z ∈ Z, ((slice2 V p q z).card - (slice2P V p q z).card) := by
    unfold coordDefect
    rw [hR, hUq, ← Finset.sum_tsub_distrib Z (fun z hz => hPle z hz)]
  rw [hDp, hDq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have hP := hPle z hz
  have hQ := hQle z hz
  omega

lemma pairSet2_subset_product (V : Finset (ArrVertex n k)) (p q : Fin k)
    (z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n) :
    pairSet2 V p q z ⊆ slice2P V p q z ×ˢ slice2Q V p q z := by
  intro xy hxy
  simp only [pairSet2, slice2P, slice2Q, Finset.mem_image, Finset.mem_product] at hxy ⊢
  obtain ⟨v, hv, rfl⟩ := hxy
  exact ⟨⟨v, hv, rfl⟩, ⟨v, hv, rfl⟩⟩

lemma pairSet2_not_diag (V : Finset (ArrVertex n k)) {p q : Fin k}
    (hpq : p ≠ q) (z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n)
    {xy : Fin n × Fin n} (hxy : xy ∈ pairSet2 V p q z) : xy.1 ≠ xy.2 := by
  simp only [pairSet2, Finset.mem_image] at hxy
  obtain ⟨v, _, rfl⟩ := hxy
  intro h
  exact hpq (v.2 h)

lemma card_diagonal_product (A B : Finset (Fin n)) :
    ((A ×ˢ B).filter (fun xy : Fin n × Fin n => xy.1 = xy.2)).card =
      (A ∩ B).card := by
  classical
  symm
  apply Finset.card_bij (fun x _ => (x, x))
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨Finset.mem_inter.mp hx, rfl⟩
  · intro x1 _ x2 _ h
    exact congrArg Prod.fst h
  · intro xy hxy
    rw [Finset.mem_filter, Finset.mem_product] at hxy
    obtain ⟨hxyProd, heq⟩ := hxy
    obtain ⟨hxA, hxB⟩ := hxyProd
    refine ⟨xy.1, ?_, ?_⟩
    · rw [Finset.mem_inter]
      rw [← heq] at hxB
      exact ⟨hxA, hxB⟩
    · cases xy with
      | mk x y =>
        simp only at heq
        subst heq
        rfl

lemma card_pairSet2 (V : Finset (ArrVertex n k)) (p q : Fin k)
    (z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n) :
    (pairSet2 V p q z).card = (slice2 V p q z).card := by
  classical
  rw [pairSet2, Finset.card_image_of_injOn]
  intro v hv w hw hpair
  have hv' : v ∈ slice2 V p q z := by simpa using hv
  have hw' : w ∈ slice2 V p q z := by simpa using hw
  have hvd : drop2 v p q = z := (Finset.mem_filter.mp hv').2
  have hwd : drop2 w p q = z := (Finset.mem_filter.mp hw').2
  exact eq_of_drop2_eq_of_pq_eq (hvd.trans hwd.symm)
    (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

lemma card_allowedPairs2 (V : Finset (ArrVertex n k)) {p q : Fin k}
    (hpq : p ≠ q) (z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n) :
    (allowedPairs2 V p q z).card =
      (slice2P V p q z).card * (slice2Q V p q z).card -
        (slice2P V p q z ∩ slice2Q V p q z).card -
        (slice2 V p q z).card := by
  classical
  let S : Finset (Fin n × Fin n) := slice2P V p q z ×ˢ slice2Q V p q z
  let D : Finset (Fin n × Fin n) := S.filter (fun xy => xy.1 = xy.2)
  let B : Finset (Fin n × Fin n) := pairSet2 V p q z
  have hBsub : B ⊆ S := pairSet2_subset_product V p q z
  have hDsub : D ⊆ S := Finset.filter_subset _ _
  have hunion_sub : D ∪ B ⊆ S := by
    intro xy hxy
    rcases Finset.mem_union.mp hxy with h | h
    · exact hDsub h
    · exact hBsub h
  have hdisj : Disjoint D B := by
    rw [Finset.disjoint_left]
    intro xy hD hB
    simp only [D, Finset.mem_filter] at hD
    exact pairSet2_not_diag V hpq z hB hD.2
  have hallowed : allowedPairs2 V p q z = S \ (D ∪ B) := by
    ext xy
    simp only [allowedPairs2, S, D, B, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_union, not_or]
    tauto
  rw [hallowed, Finset.card_sdiff_of_subset hunion_sub]
  have hUnion : (D ∪ B).card = D.card + B.card :=
    Finset.card_union_of_disjoint hdisj
  have hS : S.card = (slice2P V p q z).card * (slice2Q V p q z).card :=
    Finset.card_product _ _
  have hD : D.card = (slice2P V p q z ∩ slice2Q V p q z).card :=
    card_diagonal_product _ _
  have hB : B.card = (slice2 V p q z).card := card_pairSet2 V p q z
  have hle : D.card + B.card ≤ S.card := by
    rw [← hUnion]
    exact Finset.card_le_card hunion_sub
  rw [hUnion, hS, hD, hB] at *
  omega

private lemma exists_glue_vertex (V : Finset (ArrVertex n k)) {p q : Fin k}
    (hpq : p ≠ q) {z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n}
    {x y : Fin n} (hx : x ∈ slice2P V p q z)
    (hy : y ∈ slice2Q V p q z) (hxy : x ≠ y) :
    ∃ w : ArrVertex n k,
      w.1 p = x ∧ w.1 q = y ∧ drop2 w p q = z ∧
        (∃ vx ∈ V, drop_pos w q = drop_pos vx q) ∧
        (∃ vy ∈ V, drop_pos w p = drop_pos vy p) := by
  classical
  obtain ⟨vx, hvxmem, hvxp⟩ := Finset.mem_image.mp hx
  obtain ⟨vy, hvymem, hvyq⟩ := Finset.mem_image.mp hy
  have hvx_slice : vx ∈ slice2 V p q z := hvxmem
  have hvy_slice : vy ∈ slice2 V p q z := hvymem
  have hvxdrop : drop2 vx p q = z := (Finset.mem_filter.mp hvx_slice).2
  have hvydrop : drop2 vy p q = z := (Finset.mem_filter.mp hvy_slice).2
  have hvxV : vx ∈ V := (Finset.mem_filter.mp hvx_slice).1
  have hvyV : vy ∈ V := (Finset.mem_filter.mp hvy_slice).1
  let wfun : Fin k → Fin n := fun r => if r = p then x else vy.1 r
  have hx_ne_vy : ∀ r : Fin k, r ≠ p → x ≠ vy.1 r := by
    intro r hrp
    by_cases hrq : r = q
    · subst hrq
      intro h
      exact hxy (h.trans hvyq)
    · intro hxr
      have hvr : vy.1 r = vx.1 r := by
        have hd : drop2 vy p q = drop2 vx p q := hvydrop.trans hvxdrop.symm
        exact congrFun hd ⟨r, hrp, hrq⟩
      have hvx_eq : vx.1 p = vx.1 r := by
        rw [hvxp, hxr, hvr]
      have hpr : p = r := vx.2 hvx_eq
      exact hrp hpr.symm
  have hwinj : Function.Injective wfun := by
    intro r1 r2 h
    by_cases h1 : r1 = p
    · by_cases h2 : r2 = p
      · exact h1.trans h2.symm
      · exfalso
        have hxeq : x = vy.1 r2 := by
          have h' := h
          simp [wfun, h1, h2] at h'
          exact h'
        exact hx_ne_vy r2 h2 hxeq
    · by_cases h2 : r2 = p
      · exfalso
        have hxeq : vy.1 r1 = x := by
          have h' := h
          simp [wfun, h1, h2] at h'
          exact h'
        exact hx_ne_vy r1 h1 hxeq.symm
      · have hveq : vy.1 r1 = vy.1 r2 := by
          have h' := h
          simp [wfun, h1, h2] at h'
          exact h'
        exact vy.2 hveq
  let w : ArrVertex n k := ⟨wfun, hwinj⟩
  have hwp : w.1 p = x := by simp [w, wfun]
  have hwq : w.1 q = y := by
    have hqp : q ≠ p := hpq.symm
    simp [w, wfun, hqp, hvyq]
  have hwdrop2 : drop2 w p q = z := by
    funext a
    have hap : a.1 ≠ p := a.2.1
    have hv := congrFun hvydrop a
    simpa [drop2, w, wfun, hap] using hv
  have hdropq : drop_pos w q = drop_pos vx q := by
    funext a
    have haq : a.1 ≠ q := a.2
    by_cases hap : a.1 = p
    · simp [drop_pos, w, wfun, hap, hvxp]
    · have hva : vy.1 a.1 = vx.1 a.1 := by
        have hd : drop2 vy p q = drop2 vx p q := hvydrop.trans hvxdrop.symm
        exact congrFun hd ⟨a.1, hap, haq⟩
      simp [drop_pos, w, wfun, hap, hva]
  have hdropp : drop_pos w p = drop_pos vy p := by
    funext a
    have hap : a.1 ≠ p := a.2
    simp [drop_pos, w, wfun, hap]
  exact ⟨w, hwp, hwq, hwdrop2, ⟨vx, hvxV, hdropq⟩, ⟨vy, hvyV, hdropp⟩⟩

private lemma fiber_boundary_overlap_card (V : Finset (ArrVertex n k))
    {p q : Fin k} (hpq : p ≠ q) (z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n) :
    (((coord_boundary V p ∩ coord_boundary V q).filter
      (fun w => drop2 w p q = z))).card = (allowedPairs2 V p q z).card := by
  classical
  let Fz := (coord_boundary V p ∩ coord_boundary V q).filter
    (fun w => drop2 w p q = z)
  let f : ArrVertex n k → Fin n × Fin n := fun w => (w.1 p, w.1 q)
  have hbij : Fz.card = (allowedPairs2 V p q z).card := by
    apply Finset.card_bij (fun w _ => f w)
    · intro w hw
      simp only [Fz, Finset.mem_filter, Finset.mem_inter, coord_boundary,
        Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨⟨⟨hwnotV, vp, hvpV, hdropvp⟩, ⟨-, vq, hvqV, hdropvq⟩⟩, hzdrop⟩ := hw
      -- x = w_p in slice2P: witness vq (shares drop q)
      have hvq_drop2 : drop2 vq p q = z := by
        funext a
        have h := congrFun hdropvq ⟨a.1, a.2.2⟩
        have h' : vq.1 a.1 = w.1 a.1 := h.symm
        -- drop_pos w q = drop_pos vq q means on a.1≠q, w = vq
        change vq.1 a.1 = z a
        rw [h']
        have := congrFun hzdrop a
        simpa [drop2] using this
      have hxP : w.1 p ∈ slice2P V p q z := by
        simp only [slice2P, Finset.mem_image]
        refine ⟨vq, ?_, ?_⟩
        · simp only [slice2, Finset.mem_filter]
          exact ⟨hvqV, hvq_drop2⟩
        · have h := congrFun hdropvq ⟨p, hpq⟩
          exact h.symm
      have hvp_drop2 : drop2 vp p q = z := by
        funext a
        have h := congrFun hdropvp ⟨a.1, a.2.1⟩
        have h' : vp.1 a.1 = w.1 a.1 := h.symm
        change vp.1 a.1 = z a
        rw [h']
        have := congrFun hzdrop a
        simpa [drop2] using this
      have hyQ : w.1 q ∈ slice2Q V p q z := by
        simp only [slice2Q, Finset.mem_image]
        refine ⟨vp, ?_, ?_⟩
        · simp only [slice2, Finset.mem_filter]
          exact ⟨hvpV, hvp_drop2⟩
        · have h := congrFun hdropvp ⟨q, hpq.symm⟩
          exact h.symm
      have hne : w.1 p ≠ w.1 q := by
        intro h
        exact hpq (w.2 h)
      have hnot : (w.1 p, w.1 q) ∉ pairSet2 V p q z := by
        intro hmem
        simp only [pairSet2, Finset.mem_image] at hmem
        obtain ⟨u, huslice, hupair⟩ := hmem
        have huV := (Finset.mem_filter.mp huslice).1
        have hudrop := (Finset.mem_filter.mp huslice).2
        have hpair : u.1 p = w.1 p ∧ u.1 q = w.1 q := by
          have := congrArg Prod.fst hupair
          have := congrArg Prod.snd hupair
          constructor <;> assumption
        have huw : u = w := eq_of_drop2_eq_of_pq_eq (hudrop.trans hzdrop.symm)
          hpair.1 hpair.2
        exact hwnotV (huw ▸ huV)
      simp only [allowedPairs2, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hxP, hyQ⟩, hne, hnot⟩
    · intro w1 hw1 w2 hw2 hpair
      simp only [Fz, Finset.mem_filter] at hw1 hw2
      have hd1 : drop2 w1 p q = z := hw1.2
      have hd2 : drop2 w2 p q = z := hw2.2
      exact eq_of_drop2_eq_of_pq_eq (hd1.trans hd2.symm)
        (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
    · intro xy hxy
      simp only [allowedPairs2, Finset.mem_filter, Finset.mem_product] at hxy
      obtain ⟨⟨hxP, hyQ⟩, hne, hnot⟩ := hxy
      obtain ⟨w, hwp, hwq, hwdrop2, ⟨vx, hvxV, hdropq⟩,
        ⟨vy, hvyV, hdropp⟩⟩ := exists_glue_vertex V hpq hxP hyQ hne
      have hw_notV : w ∉ V := by
        intro hwV
        apply hnot
        simp only [pairSet2, Finset.mem_image]
        refine ⟨w, ?_, ?_⟩
        · simp only [slice2, Finset.mem_filter]
          exact ⟨hwV, hwdrop2⟩
        · rw [hwp, hwq]
      have hw_boundary_p : w ∈ coord_boundary V p := by
        simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hw_notV, vy, hvyV, hdropp⟩
      have hw_boundary_q : w ∈ coord_boundary V q := by
        simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hw_notV, vx, hvxV, hdropq⟩
      refine ⟨w, ?_, ?_⟩
      · simp only [Fz, Finset.mem_filter, Finset.mem_inter]
        exact ⟨⟨hw_boundary_p, hw_boundary_q⟩, hwdrop2⟩
      · simp only [f]
        rw [hwp, hwq]
  simpa [Fz] using hbij

/-- **Identity (a).** Two-coordinate boundary overlap is the sum over
codimension-2 slices of `|P_zp|·|P_zq| − |P_zp ∩ P_zq| − |V_z|`. -/
theorem codim2_boundary_overlap_identity (V : Finset (ArrVertex n k))
    {p q : Fin k} (hpq : p ≠ q) :
    (coord_boundary V p ∩ coord_boundary V q).card =
      ∑ z ∈ V.image (fun v => drop2 v p q),
        ((slice2P V p q z).card * (slice2Q V p q z).card -
          (slice2P V p q z ∩ slice2Q V p q z).card -
          (slice2 V p q z).card) := by
  classical
  let Z := V.image (fun v => drop2 v p q)
  let I := coord_boundary V p ∩ coord_boundary V q
  have hcover : I = Z.biUnion (fun z => I.filter (fun w => drop2 w p q = z)) := by
    ext w
    constructor
    · intro hw
      have hwI : w ∈ I := hw
      simp only [I, Finset.mem_inter, coord_boundary, Finset.mem_filter,
        Finset.mem_univ, true_and] at hw
      obtain ⟨⟨-, v, hvV, hdropv⟩, -⟩ := hw
      have hdrop2 : drop2 w p q = drop2 v p q := by
        funext a
        have h := congrFun hdropv ⟨a.1, a.2.1⟩
        exact h
      simp only [Finset.mem_biUnion, Z, Finset.mem_image]
      refine ⟨drop2 v p q, ⟨v, hvV, rfl⟩, ?_⟩
      simp only [Finset.mem_filter]
      exact ⟨hwI, hdrop2⟩
    · intro hw
      obtain ⟨z, _, hwz⟩ := Finset.mem_biUnion.mp hw
      exact (Finset.mem_filter.mp hwz).1
  have hdisj : ∀ z1 ∈ Z, ∀ z2 ∈ Z, z1 ≠ z2 →
      Disjoint (I.filter (fun w => drop2 w p q = z1))
        (I.filter (fun w => drop2 w p q = z2)) := by
    intro z1 _ z2 _ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_filter] at hw1 hw2
    exact hne (hw1.2.symm.trans hw2.2)
  change I.card = ∑ z ∈ Z,
    ((slice2P V p q z).card * (slice2Q V p q z).card -
      (slice2P V p q z ∩ slice2Q V p q z).card -
      (slice2 V p q z).card)
  rw [hcover, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro z _
  rw [fiber_boundary_overlap_card V hpq z, card_allowedPairs2 V hpq z]

private lemma unique_roots_eq_sum_pairFiber (V : Finset (ArrVertex n k))
    {p q r : Fin k} (hrp : r ≠ p) (hrq : r ≠ q) :
    unique_roots r V =
      ∑ xy ∈ pairImage V p q,
        unique_roots r (slicePair V p q xy) := by
  classical
  let R := V.image (fun v => drop_pos v r)
  let P := pairImage V p q
  let rootPair : ({x : Fin k // x ≠ r} → Fin n) → Fin n × Fin n :=
    fun rho => (rho ⟨p, hrp.symm⟩, rho ⟨q, hrq.symm⟩)
  have hmem : ∀ rho ∈ R, rootPair rho ∈ P := by
    intro rho hrho
    simp only [R, Finset.mem_image] at hrho
    obtain ⟨v, hv, rfl⟩ := hrho
    simp only [P, pairImage, Finset.mem_image]
    refine ⟨v, hv, ?_⟩
    rfl
  have h := Finset.card_eq_sum_card_fiberwise (f := rootPair) (s := R) (t := P) hmem
  have hcard : R.card = unique_roots r V := rfl
  rw [hcard] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro xy _
  have hfilter : R.filter (fun rho => rootPair rho = xy) =
      (V.filter (fun v => rootPair (drop_pos v r) = xy)).image
        (fun v => drop_pos v r) := by
    dsimp only [R]
    exact Finset.filter_image
  rw [hfilter]
  have hpredict : V.filter (fun v => rootPair (drop_pos v r) = xy) =
      slicePair V p q xy := by
    ext v
    simp [slicePair, rootPair, drop_pos, Prod.ext_iff]
  rw [hpredict]
  rfl

private lemma card_eq_sum_pairFiber (V : Finset (ArrVertex n k)) (p q : Fin k) :
    V.card = ∑ xy ∈ pairImage V p q, (slicePair V p q xy).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun v : ArrVertex n k => (v.1 p, v.1 q))
    (s := V) (t := pairImage V p q)
    (fun v hv => Finset.mem_image_of_mem _ hv)
  rw [h]
  apply Finset.sum_congr rfl
  intro xy _
  congr 1

lemma coordDefect_eq_sum_pairFiber (V : Finset (ArrVertex n k))
    {p q r : Fin k} (hrp : r ≠ p) (hrq : r ≠ q) :
    coordDefect V r =
      ∑ xy ∈ pairImage V p q, coordDefect (slicePair V p q xy) r := by
  classical
  let P := pairImage V p q
  have hR := card_eq_sum_pairFiber V p q
  have hU := unique_roots_eq_sum_pairFiber V hrp hrq
  have hle : ∀ xy ∈ P, unique_roots r (slicePair V p q xy) ≤
      (slicePair V p q xy).card := by
    intro xy _
    exact unique_roots_le_card _ _
  unfold coordDefect
  rw [hR, hU, ← Finset.sum_tsub_distrib P hle]

/-- **Identity (c).** Remaining coordinate defects decompose over the
`(p,q)`-fibers. -/
theorem codim2_remaining_defect_identity (V : Finset (ArrVertex n k))
    {p q : Fin k} (_hpq : p ≠ q) :
    ∑ r ∈ (Finset.univ.erase p).erase q, coordDefect V r =
      ∑ xy ∈ pairImage V p q,
        ∑ r ∈ (Finset.univ.erase p).erase q,
          coordDefect (slicePair V p q xy) r := by
  classical
  let U := (Finset.univ.erase p).erase q
  let P := pairImage V p q
  calc
    ∑ r ∈ U, coordDefect V r
        = ∑ r ∈ U, ∑ xy ∈ P, coordDefect (slicePair V p q xy) r := by
            apply Finset.sum_congr rfl
            intro r hr
            dsimp only [U] at hr
            have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
            have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            exact coordDefect_eq_sum_pairFiber V hrp hrq
    _ = ∑ xy ∈ P, ∑ r ∈ U, coordDefect (slicePair V p q xy) r :=
            Finset.sum_comm

/-- Local form of the exact defect–collision score identity. -/
private lemma score_identity_codim2 (V : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    external_neighbors V + (n - k + 1) * (V.card * k - sum_unique_roots V) +
        cross_collisions V = V.card * k * (n - k) := by
  have hid := boundary_identity V hnk
  have hU := sum_unique_roots_le_rk V.card V rfl
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hU
  have hD' : V.card * k - sum_unique_roots V = D := by omega
  rw [hD']
  rw [hD] at hid ⊢
  nlinarith [hid]

/-- **Identity (d), score form.** The collision excess is the score remainder
`|V|·k·(n−k) − |∂V| − (n−k+1)·D(V)`. -/
theorem codim2_score_remainder_identity (V : Finset (ArrVertex n k))
    (hnk : k ≤ n) :
    V.card * k * (n - k) - external_neighbors V -
        (n - k + 1) * (V.card * k - sum_unique_roots V) =
      cross_collisions V := by
  have h := score_identity_codim2 V hnk
  set A := (n - k + 1) * (V.card * k - sum_unique_roots V) with hA
  set T := V.card * k * (n - k) with hT
  omega

/-- **Identity (d), multiplicity form.** The collision excess is the total
multiplicity surplus `∑_w (mult V w − 1)`. -/
theorem codim2_collision_excess_identity (V : Finset (ArrVertex n k)) :
    cross_collisions V = ∑ w : ArrVertex n k, (mult V w - 1) :=
  cross_collisions_eq_sum V

/-- **Lower half of Identity (e).** Every single two-coordinate boundary overlap
is bounded by the total collision excess. -/
theorem pair_overlap_le_cross_collisions (V : Finset (ArrVertex n k))
    {p q : Fin k} (hpq : p ≠ q) :
    (coord_boundary V p ∩ coord_boundary V q).card ≤ cross_collisions V := by
  classical
  rw [cross_collisions_eq_sum, card_eq_sum_ind]
  apply Finset.sum_le_sum
  intro w _
  split_ifs with hw
  · obtain ⟨hwp, hwq⟩ := Finset.mem_inter.mp hw
    have hsub : ({p, q} : Finset (Fin k)) ⊆
        Finset.univ.filter (fun r : Fin k => w ∈ coord_boundary V r) := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwq⟩
    have h2 : 2 ≤ mult V w := by
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hpq] at this
      simpa [mult] using this
    omega
  · exact Nat.zero_le _

private lemma mult_sub_one_le_pair_count (V : Finset (ArrVertex n k))
    (w : ArrVertex n k) :
    mult V w - 1 ≤
      (((Finset.univ : Finset (Fin k × Fin k)).filter
        (fun pq => pq.1 < pq.2 ∧
          w ∈ coord_boundary V pq.1 ∩ coord_boundary V pq.2))).card := by
  classical
  let S : Finset (Fin k) :=
    Finset.univ.filter (fun r : Fin k => w ∈ coord_boundary V r)
  let U : Finset (Fin k × Fin k) :=
    (Finset.univ : Finset (Fin k × Fin k)).filter
      (fun pq => pq.1 < pq.2 ∧
        w ∈ coord_boundary V pq.1 ∩ coord_boundary V pq.2)
  have hScard : S.card = mult V w := rfl
  by_cases hS0 : S.card = 0
  · have hmul0 : mult V w = 0 := by omega
    omega
  · have hpos : 0 < S.card := Nat.pos_of_ne_zero hS0
    obtain ⟨a, haS⟩ := Finset.card_pos.mp hpos
    let f : Fin k → Fin k × Fin k :=
      fun b => if a < b then (a, b) else (b, a)
    have hboundary : ∀ r ∈ S, w ∈ coord_boundary V r := by
      intro r hr
      exact (Finset.mem_filter.mp hr).2
    have hf : Set.MapsTo f ↑(S.erase a) ↑U := by
      intro b hb
      have hb' : b ∈ S.erase a := Finset.mem_coe.mp hb
      have hbne : b ≠ a := (Finset.mem_erase.mp hb').1
      have hbS : b ∈ S := (Finset.mem_erase.mp hb').2
      have ha_bd := hboundary a haS
      have hb_bd := hboundary b hbS
      change f b ∈ U
      rw [show U = (Finset.univ : Finset (Fin k × Fin k)).filter
          (fun pq => pq.1 < pq.2 ∧
            w ∈ coord_boundary V pq.1 ∩ coord_boundary V pq.2) from rfl]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hab : a < b
      · have hf_eq : f b = (a, b) := by simp [f, hab]
        rw [hf_eq]
        exact ⟨hab, Finset.mem_inter.mpr ⟨ha_bd, hb_bd⟩⟩
      · have hba : b < a := by
          have hle : b ≤ a := le_of_not_gt hab
          exact lt_of_le_of_ne hle hbne
        have hf_eq : f b = (b, a) := by simp [f, hab]
        rw [hf_eq]
        exact ⟨hba, Finset.mem_inter.mpr ⟨hb_bd, ha_bd⟩⟩
    have hinj : Set.InjOn f ↑(S.erase a) := by
      intro b1 hb1 b2 hb2 heq
      have hb1' : b1 ∈ S.erase a := Finset.mem_coe.mp hb1
      have hb2' : b2 ∈ S.erase a := Finset.mem_coe.mp hb2
      have hb1ne : b1 ≠ a := (Finset.mem_erase.mp hb1').1
      have hb2ne : b2 ≠ a := (Finset.mem_erase.mp hb2').1
      by_cases h1 : a < b1 <;> by_cases h2 : a < b2
      · have h := heq
        simp [f, h1, h2] at h
        exact h
      · exfalso
        have h := heq
        simp [f, h1, h2] at h
        exact hb2ne h.1.symm
      · exfalso
        have h := heq
        simp [f, h1, h2] at h
        exact hb1ne h.1
      · have h := heq
        simp [f, h1, h2] at h
        exact h
    have hle := Finset.card_le_card_of_injOn f hf hinj
    rw [Finset.card_erase_of_mem haS, hScard] at hle
    exact hle

/-- **Upper half of Identity (e).** The collision excess is bounded by the sum
of two-coordinate boundary overlaps over unordered coordinate pairs. -/
theorem cross_collisions_le_pairOverlap_sum (V : Finset (ArrVertex n k)) :
    cross_collisions V ≤ pairOverlapSum V := by
  classical
  let Pairs : Finset (Fin k × Fin k) :=
    (Finset.univ : Finset (Fin k × Fin k)).filter (fun pq => pq.1 < pq.2)
  let Pw : ArrVertex n k → Finset (Fin k × Fin k) :=
    fun w => Pairs.filter (fun pq =>
      w ∈ coord_boundary V pq.1 ∩ coord_boundary V pq.2)
  have hpoint : ∀ w : ArrVertex n k, mult V w - 1 ≤ (Pw w).card := by
    intro w
    have heq : Pw w = ((Finset.univ : Finset (Fin k × Fin k)).filter
        (fun pq => pq.1 < pq.2 ∧
          w ∈ coord_boundary V pq.1 ∩ coord_boundary V pq.2)) := by
      ext pq
      simp [Pw, Pairs]
    rw [heq]
    exact mult_sub_one_le_pair_count V w
  calc
    cross_collisions V = ∑ w : ArrVertex n k, (mult V w - 1) :=
      cross_collisions_eq_sum V
    _ ≤ ∑ w : ArrVertex n k, (Pw w).card :=
      Finset.sum_le_sum (fun w _ => hpoint w)
    _ = ∑ pq ∈ Pairs,
        (coord_boundary V pq.1 ∩ coord_boundary V pq.2).card := by
        simp only [Pw, Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro pq _
        have hfilter : (Finset.univ.filter (fun w : ArrVertex n k =>
            w ∈ coord_boundary V pq.1 ∩ coord_boundary V pq.2)) =
            coord_boundary V pq.1 ∩ coord_boundary V pq.2 := by
          ext w
          simp
        rw [← hfilter, Finset.card_filter]
        apply Finset.sum_congr rfl
        intro x _
        simp
    _ = pairOverlapSum V := by
        rfl

private lemma slice_term_add_defect_le (V : Finset (ArrVertex n k))
    {p q : Fin k} (z : {r : Fin k // r ≠ p ∧ r ≠ q} → Fin n)
    (hrpos : 0 < (slice2 V p q z).card) :
    ((slice2P V p q z).card * (slice2Q V p q z).card -
        (slice2P V p q z ∩ slice2Q V p q z).card -
        (slice2 V p q z).card) +
      (2 * (slice2 V p q z).card -
        (slice2P V p q z).card - (slice2Q V p q z).card) ≤
      (slice2 V p q z).card * (slice2 V p q z).card -
        (slice2 V p q z).card := by
  classical
  set r : ℕ := (slice2 V p q z).card with hr
  set a : ℕ := (slice2P V p q z).card with ha
  set b : ℕ := (slice2Q V p q z).card with hb
  set s : ℕ := (slice2P V p q z ∩ slice2Q V p q z).card with hs
  set d : ℕ := 2 * (slice2 V p q z).card -
    (slice2P V p q z).card - (slice2Q V p q z).card with hd
  have hrpos' : 0 < r := by simpa [hr] using hrpos
  have ha_le : a ≤ r := by
    rw [ha, hr]
    exact Finset.card_image_le
  have hb_le : b ≤ r := by
    rw [hb, hr]
    exact Finset.card_image_le
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hrpos
  have ha_pos : 0 < a := by
    rw [ha]
    exact Finset.card_pos.mpr ⟨v.1 p, by
      simp only [slice2P, Finset.mem_image]
      exact ⟨v, hv, rfl⟩⟩
  have hb_pos : 0 < b := by
    rw [hb]
    exact Finset.card_pos.mpr ⟨v.1 q, by
      simp only [slice2Q, Finset.mem_image]
      exact ⟨v, hv, rfl⟩⟩
  have hs_le_a : s ≤ a := by
    rw [hs, ha]
    exact Finset.card_le_card Finset.inter_subset_left
  have hs_le_ab : s ≤ a * b := by
    have hb1 : 1 ≤ b := hb_pos
    have : a * 1 ≤ a * b := Nat.mul_le_mul_left a hb1
    omega
  have hd_eq : d = (r - a) + (r - b) := by
    rw [hd, ha, hb, hr]
    omega
  have hu_le_d : r - a ≤ d := by omega
  have hv_le_one : r - b ≤ r - 1 := by omega
  have huv_le : (r - a) * (r - b) ≤ d * (r - 1) :=
    Nat.mul_le_mul hu_le_d hv_le_one
  have haar : a + (r - a) = r := by omega
  have hbbr : b + (r - b) = r := by omega
  have hab_delta : a * b + d ≤ r * r := by
    nlinarith [huv_le, haar, hbbr, hd_eq]
  have hr_le_ab : r ≤ a * b := by
    rw [hr, ← card_pairSet2 V p q z, ha, hb, ← Finset.card_product]
    exact Finset.card_le_card (pairSet2_subset_product V p q z)
  have hstep1 : (a * b - s - r) + r ≤ a * b := by
    by_cases h : r ≤ a * b - s
    · rw [Nat.sub_add_cancel h]
      exact Nat.sub_le (a * b) s
    · have hle : a * b - s ≤ r := le_of_not_ge h
      have hzero : a * b - s - r = 0 := Nat.sub_eq_zero_of_le hle
      rw [hzero, Nat.zero_add]
      exact hr_le_ab
  have hstep2 : (a * b - s - r) + d + r ≤ a * b + d := by
    have hcomm : (a * b - s - r) + d + r =
        ((a * b - s - r) + r) + d := by omega
    rw [hcomm]
    exact Nat.add_le_add_right hstep1 d
  have hL : (a * b - s - r) + d ≤ (a * b + d) - r :=
    Nat.le_sub_of_add_le hstep2
  have hR : (a * b + d) - r ≤ r * r - r :=
    Nat.sub_le_sub_right hab_delta r
  exact le_trans hL hR

/-- **Pair-sum upper bound from identities (a), (b).** For `p ≠ q`,
`I_pq + D_p + D_q` is bounded by the sum of `|V_z|² − |V_z|` over the
codimension-2 slices. Equivalently,
`I_pq ≤ Σ_z(|V_z|² − |V_z|) − (D_p + D_q)`. -/
theorem codim2_pair_overlap_defect_bound (V : Finset (ArrVertex n k))
    {p q : Fin k} (hpq : p ≠ q) :
    (coord_boundary V p ∩ coord_boundary V q).card +
        (coordDefect V p + coordDefect V q) ≤
      ∑ z ∈ V.image (fun v => drop2 v p q),
        ((slice2 V p q z).card * (slice2 V p q z).card -
          (slice2 V p q z).card) := by
  classical
  let Z := V.image (fun v => drop2 v p q)
  rw [codim2_boundary_overlap_identity V hpq,
    codim2_defect_pair_identity V hpq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  have hzmem : z ∈ V.image (fun v => drop2 v p q) := hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hzmem
  have hvslice : v ∈ slice2 V p q (drop2 v p q) :=
    Finset.mem_filter.mpr ⟨hv, rfl⟩
  have hrpos : 0 < (slice2 V p q (drop2 v p q)).card :=
    Finset.card_pos.mpr ⟨v, hvslice⟩
  exact slice_term_add_defect_le V (drop2 v p q) hrpos

end Arrangement

import Arrangement.AlphabetFreeze
import Mathlib.Data.Fintype.BigOperators

/-!
# The finite defect–collision hull

For fixed `k` and `R`, alphabet freezing lets us inspect only `R`-sets in the
canonical alphabet `A(k*R,k)`.  This module defines realized defect values,
their maximum collision counts, the maximum realized defect, and the least
integer slope threshold `μ*(k,R)` making the maximum-defect hull point win.
-/

namespace Arrangement

open Finset

/-- Defect `D(W) = R*k - Σ_p |π_p(W)|` for an `R`-set. -/
def DefectVal {n k : ℕ} (R : ℕ) (W : Finset (ArrVertex n k)) : ℕ :=
  R * k - sum_unique_roots W

/-- A defect value `d` is feasible for `(k,R)` if an `R`-set in `A(k*R,k)`
realizes it. -/
def FeasibleDefect (k R d : ℕ) : Prop :=
  ∃ W : Finset (ArrVertex (k * R) k),
    W.card = R ∧ DefectVal R W = d

/-- Maximum cross-collision count among `R`-sets in `A(k*R,k)` having defect
`d`.  For infeasible `d` the filtered family is empty, so the value is `0`; use
`FeasibleDefect` when quantifying over realized competitors. -/
noncomputable def collisionMax (k R d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun W : Finset (ArrVertex (k * R) k) =>
    W.card = R ∧ DefectVal R W = d)).sup cross_collisions

/-- Maximum defect realized by an `R`-set in `A(k*R,k)`. -/
noncomputable def maxRealizedDefect (k R : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun W : Finset (ArrVertex (k * R) k) =>
    W.card = R)).sup (DefectVal R)

lemma collisionMax_le_charging (k R d : ℕ) :
    collisionMax k R d ≤ R * R - R := by
  classical
  unfold collisionMax
  rw [Finset.sup_le_iff]
  intro W hW
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
  have hX := cross_collision_bound_factor_one W
  rw [hW.1] at hX
  exact hX

lemma maxRealizedDefect_upper {k R : ℕ} (W : Finset (ArrVertex (k * R) k))
    (hW : W.card = R) : DefectVal R W ≤ maxRealizedDefect k R := by
  classical
  unfold maxRealizedDefect
  apply Finset.le_sup
  simp [hW]

lemma feasibleDefect_of_mem_collisionMax {k R d : ℕ}
    (h : FeasibleDefect k R d) :
    ∃ W : Finset (ArrVertex (k * R) k),
      W.card = R ∧ DefectVal R W = d ∧
      cross_collisions W = collisionMax k R d := by
  classical
  rcases h with ⟨W0, hW0card, hW0def⟩
  let s := Finset.univ.filter (fun W : Finset (ArrVertex (k * R) k) =>
    W.card = R ∧ DefectVal R W = d)
  have hne : s.Nonempty := ⟨W0, by simp [s, hW0card, hW0def]⟩
  obtain ⟨W, hWs, hsup⟩ := Finset.exists_mem_eq_sup s hne cross_collisions
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hWs
  refine ⟨W, hWs.1, hWs.2, ?_⟩
  unfold collisionMax
  exact hsup.symm

/-- A feasible `(k,R)` admits an `R`-set attaining the maximum realized defect
and, among those, the maximum collision count. -/
theorem exists_maxDefect_collisionMax {k R : ℕ}
    (hex : ∃ W : Finset (ArrVertex (k * R) k), W.card = R) :
    ∃ H : Finset (ArrVertex (k * R) k),
      H.card = R ∧
      DefectVal R H = maxRealizedDefect k R ∧
      cross_collisions H = collisionMax k R (maxRealizedDefect k R) := by
  classical
  let s := Finset.univ.filter (fun W : Finset (ArrVertex (k * R) k) =>
    W.card = R)
  have hne : s.Nonempty := by
    obtain ⟨W, hW⟩ := hex
    exact ⟨W, by simp [s, hW]⟩
  obtain ⟨H0, hH0s, hsup⟩ :=
    Finset.exists_mem_eq_sup s hne (DefectVal R)
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hH0s
  have hH0def : DefectVal R H0 = maxRealizedDefect k R := by
    unfold maxRealizedDefect
    exact hsup.symm
  have hfeas : FeasibleDefect k R (maxRealizedDefect k R) :=
    ⟨H0, hH0s, hH0def⟩
  exact feasibleDefect_of_mem_collisionMax hfeas

/-- A slope `μ` qualifies if it dominates every realized defect below the
maximum realized defect. -/
def SlopeQualifies (k R μ : ℕ) : Prop :=
  ∀ d : ℕ, FeasibleDefect k R d → d < maxRealizedDefect k R →
    collisionMax k R d ≤
      collisionMax k R (maxRealizedDefect k R) +
        μ * (maxRealizedDefect k R - d)

lemma slopeQualifies_exists (k R : ℕ) : ∃ μ : ℕ, SlopeQualifies k R μ := by
  refine ⟨R * R - R, ?_⟩
  intro d _ hlt
  have hCd := collisionMax_le_charging k R d
  have hΔ : 1 ≤ maxRealizedDefect k R - d := by omega
  have hmul : R * R - R ≤ (R * R - R) *
      (maxRealizedDefect k R - d) := by
    calc
      R * R - R = (R * R - R) * 1 := (Nat.mul_one _).symm
      _ ≤ (R * R - R) * (maxRealizedDefect k R - d) :=
        Nat.mul_le_mul_left _ hΔ
  omega

/-- Least integer slope threshold `μ*(k,R)` from the finite hull. -/
noncomputable def slopeThreshold (k R : ℕ) : ℕ := by
  classical
  exact Nat.find (slopeQualifies_exists k R)

lemma slopeThreshold_spec (k R : ℕ) : SlopeQualifies k R (slopeThreshold k R) := by
  classical
  exact Nat.find_spec (slopeQualifies_exists k R)

lemma slopeThreshold_min {k R μ : ℕ} (h : SlopeQualifies k R μ) :
    slopeThreshold k R ≤ μ := by
  classical
  exact Nat.find_min' (slopeQualifies_exists k R) h

/-- Every frozen universe `A(k*R,k)` (`0 < k`) contains an explicit `R`-set,
obtained by partitioning `Fin (k*R)` into `R` blocks of `k` symbols. -/
lemma exists_finset_card_kR {k : ℕ} (hk : 0 < k) (R : ℕ) :
    ∃ W : Finset (ArrVertex (k * R) k), W.card = R := by
  let blockVertex : Fin R → ArrVertex (k * R) k := fun i =>
    ⟨fun r => ⟨k * i.1 + r.1, by
        have hi : i.1 + 1 ≤ R := i.2
        have hr : r.1 < k := r.2
        have hmul : k * (i.1 + 1) ≤ k * R := Nat.mul_le_mul_left k hi
        nlinarith⟩,
     fun a b hab => by
        apply Fin.ext
        have hval : k * i.1 + a.1 = k * i.1 + b.1 := congrArg Fin.val hab
        omega⟩
  have hinj : Function.Injective blockVertex := by
    intro i j hij
    apply Fin.ext
    have h0 := congrArg (fun v : ArrVertex (k * R) k => (v.1 ⟨0, hk⟩).1) hij
    dsimp [blockVertex] at h0
    exact Nat.eq_of_mul_eq_mul_left hk (by omega)
  refine ⟨Finset.univ.image blockVertex, ?_⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Support function of the finite frozen defect–collision hull on `A(k*R,k)`
at slope `s`. -/
noncomputable def frozenMaxScore (k R s : ℕ) : ℕ := by
  classical
  exact (Finset.univ.powersetCard R).sup
    (fun W : Finset (ArrVertex (k * R) k) =>
      s * (R * k - sum_unique_roots W) + cross_collisions W)


lemma slopeThreshold_le_charging_sub (k R : ℕ) :
    slopeThreshold k R ≤
      R * R - R - collisionMax k R (maxRealizedDefect k R) := by
  classical
  set Ctop := collisionMax k R (maxRealizedDefect k R)
  have hCtop : Ctop ≤ R * R - R := collisionMax_le_charging k R _
  let μ := R * R - R - Ctop
  have hCtopμ : Ctop + μ = R * R - R := by
    dsimp [μ]
    omega
  have hqual : SlopeQualifies k R μ := by
    intro d _ hlt
    have hCd := collisionMax_le_charging k R d
    have hΔ : 1 ≤ maxRealizedDefect k R - d := by omega
    have hmul : μ ≤ μ * (maxRealizedDefect k R - d) := by
      calc
        μ = μ * 1 := (Nat.mul_one _).symm
        _ ≤ μ * (maxRealizedDefect k R - d) := Nat.mul_le_mul_left _ hΔ
    omega
  exact slopeThreshold_min hqual

lemma slopeThreshold_le_gap (k R g : ℕ) (hg : 1 ≤ g)
    (hgap : ∀ d : ℕ, FeasibleDefect k R d →
      d < maxRealizedDefect k R →
      d + g ≤ maxRealizedDefect k R) :
    slopeThreshold k R ≤
      (R * R - R - collisionMax k R (maxRealizedDefect k R) + g - 1) / g := by
  classical
  set Ctop := collisionMax k R (maxRealizedDefect k R)
  have hCtop : Ctop ≤ R * R - R := collisionMax_le_charging k R _
  set A := R * R - R - Ctop
  have hqg0 : A ≤ ((A + g - 1) / g) * g := by
    have hmod := Nat.div_add_mod (A + g - 1) g
    rw [Nat.mul_comm g ((A + g - 1) / g)] at hmod
    have hmodlt := Nat.mod_lt (A + g - 1) (by omega : 0 < g)
    omega
  let q := (A + g - 1) / g
  have hqg : A ≤ q * g := by simpa [q] using hqg0
  have hqual : SlopeQualifies k R q := by
    intro d hd hlt
    have hCd := collisionMax_le_charging k R d
    have hΔg : g ≤ maxRealizedDefect k R - d := by
      have := hgap d hd hlt
      omega
    have hmul : q * g ≤ q * (maxRealizedDefect k R - d) :=
      Nat.mul_le_mul_left q hΔg
    have hCtopA : Ctop + A = R * R - R := by dsimp [A]; omega
    omega
  exact slopeThreshold_min hqual

/-- A combinatorial product box: a subset determined coordinatewise by allowed
symbol sets `P p` (without requiring the pools to have size `1` or `2`). -/
def IsProductBox {n k : ℕ} (B : Finset (ArrVertex n k)) : Prop :=
  ∃ P : Fin k → Finset (Fin n),
    ∀ v : ArrVertex n k, v ∈ B ↔ ∀ p, v.1 p ∈ P p

/-- Every combinatorial product box has zero cross-collisions. -/
theorem IsProductBox.cross_collisions_eq_zero {n k : ℕ}
    {B : Finset (ArrVertex n k)} (hB : IsProductBox B) :
    cross_collisions B = 0 := by
  classical
  obtain ⟨P, hmem⟩ := hB
  have hsame : ∀ (w v : ArrVertex n k) (p : Fin k),
      drop_pos w p = drop_pos v p → ∀ r : Fin k, r ≠ p → w.1 r = v.1 r := by
    intro w v p hd r hr
    exact congrFun hd ⟨r, hr⟩
  have hdisj : ∀ p ∈ (Finset.univ : Finset (Fin k)),
      ∀ q ∈ (Finset.univ : Finset (Fin k)), p ≠ q →
        Disjoint (coord_boundary B p) (coord_boundary B q) := by
    intro p _ q _ hpq
    rw [Finset.disjoint_left]
    intro w hp hq
    simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp hq
    obtain ⟨hwB, v, hv, hdv⟩ := hp
    obtain ⟨-, u, hu, hdu⟩ := hq
    apply hwB
    rw [hmem w]
    intro r
    by_cases hr : r = p
    · subst hr
      rw [hsame w u q hdu r hpq]
      exact (hmem u).1 hu r
    · rw [hsame w v p hdv r hr]
      exact (hmem v).1 hv r
  have hcard := Finset.card_biUnion hdisj (t := fun p => coord_boundary B p)
  rw [← external_neighbors_eq_coord_union] at hcard
  unfold cross_collisions total_coord_edges
  omega

lemma card_coord_boundary_inter_le {n k : ℕ}
    (V : Finset (ArrVertex n k)) {p q : Fin k} (hpq : p ≠ q) :
    (coord_boundary V p ∩ coord_boundary V q).card ≤
      unique_roots p V * unique_roots q V := by
  classical
  let Rp := V.image (fun v => drop_pos v p)
  let Rq := V.image (fun v => drop_pos v q)
  change _ ≤ Rp.card * Rq.card
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun w => (drop_pos w p, drop_pos w q)) ?_ ?_
  · intro w hw
    have ⟨hwp, hwq⟩ := Finset.mem_inter.mp hw
    simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ,
      true_and] at hwp hwq
    obtain ⟨-, v, hv, hdv⟩ := hwp
    obtain ⟨-, u, hu, hdu⟩ := hwq
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · change drop_pos w p ∈ Rp
      rw [hdv]; exact Finset.mem_image_of_mem _ hv
    · change drop_pos w q ∈ Rq
      rw [hdu]; exact Finset.mem_image_of_mem _ hu
  · intro w₁ _ w₂ _ heq
    apply Subtype.ext
    funext r
    by_cases hr : r = p
    · subst hr
      exact congrFun (congrArg Prod.snd heq) ⟨r, hpq⟩
    · exact congrFun (congrArg Prod.fst heq) ⟨r, hr⟩

theorem two_mul_cross_collisions_le_sq_roots {n k : ℕ}
    (V : Finset (ArrVertex n k)) :
    2 * cross_collisions V ≤ sum_unique_roots V * sum_unique_roots V := by
  classical
  let Pairs : Finset (Fin k × Fin k) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun pq => pq.1 ≠ pq.2)
  have hpoint : ∀ w : ArrVertex n k,
      2 * (mult V w - 1) ≤
        (Pairs.filter (fun pq =>
          w ∈ coord_boundary V pq.1 ∩ coord_boundary V pq.2)).card := by
    intro w
    let S := Finset.univ.filter (fun p : Fin k => w ∈ coord_boundary V p)
    have hScard : S.card = mult V w := rfl
    have hfeq : Pairs.filter (fun pq =>
        w ∈ coord_boundary V pq.1 ∩ coord_boundary V pq.2) =
        (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2) := by
      ext ⟨p, q⟩
      simp [Pairs, S, and_comm]
    rw [hfeq]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := S ×ˢ S) (p := fun pq => pq.1 ≠ pq.2)
    have hdiag : (S ×ˢ S).filter (fun pq => ¬ pq.1 ≠ pq.2) =
        S.image (fun p => (p, p)) := by
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_product, not_not,
        Finset.mem_image]
      exact ⟨fun ⟨⟨hp, _⟩, hpq⟩ => ⟨p, hp, Prod.ext rfl hpq⟩,
             fun ⟨r, hr, h⟩ => by cases h; exact ⟨⟨hr, hr⟩, rfl⟩⟩
    rw [hdiag, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
      Finset.card_product, hScard] at hpart
    rcases m : mult V w with _ | _ | m'
    · rw [m] at hpart; omega
    · rw [m] at hpart; omega
    · rw [m] at hpart
      have hEq : ((S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)).card =
          (m' + 2) * (m' + 1) := by
        nlinarith
      rw [hEq]
      have hleft : 2 * (m' + 1 + 1 - 1) = 2 * (m' + 1) := by omega
      rw [hleft]
      exact Nat.mul_le_mul_right (m' + 1) (show 2 ≤ m' + 2 by omega)
  calc 2 * cross_collisions V
      = ∑ w : ArrVertex n k, 2 * (mult V w - 1) := by
          rw [cross_collisions_eq_sum, Finset.mul_sum]
    _ ≤ ∑ w : ArrVertex n k, (Pairs.filter (fun pq =>
          w ∈ coord_boundary V pq.1 ∩ coord_boundary V pq.2)).card :=
        Finset.sum_le_sum (fun w _ => hpoint w)
    _ = ∑ pq ∈ Pairs, (coord_boundary V pq.1 ∩ coord_boundary V pq.2).card := by
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro pq hpq
          have hfilter : (Finset.univ.filter (fun w : ArrVertex n k =>
              w ∈ coord_boundary V pq.1 ∩ coord_boundary V pq.2)) =
              coord_boundary V pq.1 ∩ coord_boundary V pq.2 := by
            ext w; simp
          rw [← hfilter, Finset.card_filter]
          apply Finset.sum_congr rfl
          intro x _
          simp
    _ ≤ ∑ pq ∈ Pairs, unique_roots pq.1 V * unique_roots pq.2 V := by
          apply Finset.sum_le_sum
          intro pq hpq
          exact card_coord_boundary_inter_le V (Finset.mem_filter.mp hpq).2
    _ ≤ ∑ pq : Fin k × Fin k,
          unique_roots pq.1 V * unique_roots pq.2 V := by
          have hsd := Finset.sum_sdiff (Finset.subset_univ Pairs)
            (f := fun pq : Fin k × Fin k =>
              unique_roots pq.1 V * unique_roots pq.2 V)
          omega
    _ = sum_unique_roots V * sum_unique_roots V := by
          rw [Fintype.sum_prod_type]
          have hsum : sum_unique_roots V = ∑ p : Fin k, unique_roots p V := by
            simp [sum_unique_roots, Finset.sum]
          rw [hsum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]

private lemma mul_add_inj {k m n a b : ℕ} (ha : a < k) (hb : b < k)
    (h : k * m + a = k * n + b) : m = n ∧ a = b := by
  by_cases hmn : m < n
  · have h1 : k * m + k ≤ k * n := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left k (Nat.succ_le_of_lt hmn)
    omega
  · by_cases hnm : n < m
    · have h2 : k * n + k ≤ k * m := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left k (Nat.succ_le_of_lt hnm)
      omega
    · have h3 : m = n := by omega
      subst h3
      exact ⟨rfl, by omega⟩

private def diagBlockIdx {k R : ℕ} (hR : 1 ≤ R) (i j : Fin R) (r : Fin k) :
    Fin R :=
  if r.1 = 0 then i else if r.1 = 1 then j else ⟨0, hR⟩

private def diagGridVertex {k R : ℕ} (hR : 1 ≤ R) (i j : Fin R) :
    ArrVertex (k * R) k :=
  ⟨fun r => ⟨k * (diagBlockIdx hR i j r).1 + r.1, by
      have hb : (diagBlockIdx hR i j r).1 + 1 ≤ R := (diagBlockIdx hR i j r).2
      have hr : r.1 < k := r.2
      have hmul : k * ((diagBlockIdx hR i j r).1 + 1) ≤ k * R :=
        Nat.mul_le_mul_left k hb
      nlinarith⟩,
   fun a b hab => by
      apply Fin.ext
      exact (mul_add_inj a.2 b.2 (congrArg Fin.val hab)).2⟩

private lemma diagBlockIdx_eq_of_apply_eq {k R : ℕ} (hR : 1 ≤ R)
    (i j i' j' : Fin R) (r : Fin k)
    (h : (diagGridVertex hR i j).1 r = (diagGridVertex hR i' j').1 r) :
    diagBlockIdx hR i j r = diagBlockIdx hR i' j' r := by
  apply Fin.ext
  exact (mul_add_inj r.2 r.2 (congrArg Fin.val h)).1

private lemma diagGridVertex_inj {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R) :
    Function.Injective (fun ij : Fin R × Fin R =>
      diagGridVertex (k := k) hR ij.1 ij.2) := by
  intro ⟨i, j⟩ ⟨i', j'⟩ heq
  have h0 := diagBlockIdx_eq_of_apply_eq hR i j i' j' ⟨0, by omega⟩
    (congrFun (congrArg Subtype.val heq) ⟨0, by omega⟩)
  have h1 := diagBlockIdx_eq_of_apply_eq hR i j i' j' ⟨1, by omega⟩
    (congrFun (congrArg Subtype.val heq) ⟨1, by omega⟩)
  simp [diagBlockIdx] at h0 h1
  exact Prod.ext h0 h1

/-- The `R`-vertex 2-coordinate diagonal matching `S_diag ⊆ A(k*R, k)`. -/
def diagSet {k R : ℕ} (hR : 1 ≤ R) : Finset (ArrVertex (k * R) k) :=
  Finset.univ.image (fun i : Fin R => diagGridVertex hR i i)

lemma diagSet_card {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R) :
    (diagSet (k := k) hR).card = R := by
  unfold diagSet
  rw [Finset.card_image_of_injective, Finset.card_fin]
  intro i j hij
  exact congrArg Prod.fst (diagGridVertex_inj hk hR (a₁ := (i, i)) (a₂ := (j, j)) hij)

lemma defectVal_diagSet {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R) :
    DefectVal R (diagSet (k := k) hR) = 0 := by
  have huniq : ∀ p : Fin k, unique_roots p (diagSet (k := k) hR) = R := by
    intro p
    unfold unique_roots diagSet
    rw [Finset.image_image]
    change (Finset.univ.image
      (fun i : Fin R => drop_pos (diagGridVertex hR i i) p)).card = R
    rw [Finset.card_image_of_injective, Finset.card_fin]
    intro i j hij
    by_cases hp0 : p.1 = 0
    · let r1 : Fin k := ⟨1, by omega⟩
      have hr1 : r1 ≠ p := fun h => by
        have := congrArg Fin.val h; dsimp [r1] at this; omega
      have h1 := diagBlockIdx_eq_of_apply_eq hR i i j j r1 (congrFun hij ⟨r1, hr1⟩)
      simpa [diagBlockIdx, r1] using h1
    · let r0 : Fin k := ⟨0, by omega⟩
      have hr0 : r0 ≠ p := fun h => hp0 (congrArg Fin.val h).symm
      have h0 := diagBlockIdx_eq_of_apply_eq hR i i j j r0 (congrFun hij ⟨r0, hr0⟩)
      simpa [diagBlockIdx, r0] using h0
  unfold DefectVal
  have hsum : sum_unique_roots (diagSet (k := k) hR) =
      ∑ p : Fin k, unique_roots p (diagSet (k := k) hR) := by
    simp [sum_unique_roots, Finset.sum]
  rw [hsum]
  simp [huniq]
  rw [Nat.mul_comm R k]
  omega

lemma cross_collisions_diagSet {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R) :
    cross_collisions (diagSet (k := k) hR) = R * R - R := by
  classical
  set V := diagSet (k := k) hR
  have hup : cross_collisions V ≤ R * R - R := by
    have h := cross_collision_bound_factor_one V
    rwa [diagSet_card hk hR] at h
  let Off : Finset (Fin R × Fin R) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun ij => ij.1 ≠ ij.2)
  have hOff_card : Off.card = R * R - R := by
    change ((Finset.univ ×ˢ Finset.univ : Finset (Fin R × Fin R)).filter
      (fun ij => ij.1 ≠ ij.2)).card = R * R - R
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ ×ˢ Finset.univ : Finset (Fin R × Fin R)))
      (p := fun ij => ij.1 ≠ ij.2)
    have hdiag : ((Finset.univ ×ˢ Finset.univ : Finset (Fin R × Fin R)).filter
        (fun ij => ¬ ij.1 ≠ ij.2)) =
        Finset.univ.image (fun i : Fin R => (i, i)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hdiag, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
      Finset.card_product, Finset.card_fin] at hpart
    omega
  let g : Fin R × Fin R → ArrVertex (k * R) k :=
    fun ij => diagGridVertex hR ij.1 ij.2
  have hg_inj : Function.Injective g := diagGridVertex_inj hk hR
  have hmult_off : ∀ ij ∈ Off, 1 ≤ mult V (g ij) - 1 := by
    intro ⟨i, j⟩ hij
    have hij_ne : i ≠ j := (Finset.mem_filter.mp hij).2
    have hnotV : g (i, j) ∉ V := by
      simp only [V, diagSet, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨l, hl⟩
      have hpair := hg_inj (a₁ := (l, l)) (a₂ := (i, j)) hl
      exact hij_ne ((congrArg Prod.fst hpair).symm.trans (congrArg Prod.snd hpair))
    let p0 : Fin k := ⟨0, by omega⟩
    let p1 : Fin k := ⟨1, by omega⟩
    have hp0 : g (i, j) ∈ coord_boundary V p0 := by
      simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hnotV, g (j, j), Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, ?_⟩
      funext ⟨r, hr⟩
      have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
      dsimp [drop_pos, g, diagGridVertex, diagBlockIdx]
      simp [hr0]
    have hp1 : g (i, j) ∈ coord_boundary V p1 := by
      simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hnotV, g (i, i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
      funext ⟨r, hr⟩
      have hr1 : r.1 ≠ 1 := fun h => hr (Fin.ext h)
      dsimp [drop_pos, g, diagGridVertex, diagBlockIdx]
      by_cases hr0 : r.1 = 0 <;> simp [hr0, hr1]
    have hsub : ({p0, p1} : Finset (Fin k)) ⊆
        Finset.univ.filter (fun p => g (i, j) ∈ coord_boundary V p) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [hp0, hp1]
    have hp01 : p0 ≠ p1 := fun h => by
      have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
    have hcard2 : 2 ≤ mult V (g (i, j)) := by
      unfold mult
      calc 2 = ({p0, p1} : Finset (Fin k)).card := (Finset.card_pair hp01).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  have hlow : R * R - R ≤ cross_collisions V := by
    rw [cross_collisions_eq_sum]
    calc R * R - R
        = (Off.image g).card := by
            rw [Finset.card_image_of_injective _ hg_inj, hOff_card]
      _ = ∑ _w ∈ Off.image g, 1 := by simp
      _ ≤ ∑ w ∈ Off.image g, (mult V w - 1) := by
            apply Finset.sum_le_sum
            intro w hw
            obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hw
            exact hmult_off ij hij
      _ ≤ ∑ w : ArrVertex (k * R) k, (mult V w - 1) := by
            have hsd := Finset.sum_sdiff (Finset.subset_univ (Off.image g))
              (f := fun w : ArrVertex (k * R) k => mult V w - 1)
            omega
  exact le_antisymm hup hlow

theorem collisionMax_zero_eq {k R : ℕ} (hk : 2 ≤ k) :
    collisionMax k R 0 = R * R - R := by
  classical
  by_cases hR : 1 ≤ R
  · apply le_antisymm (collisionMax_le_charging k R 0)
    rw [← cross_collisions_diagSet hk hR]
    unfold collisionMax
    exact Finset.le_sup (f := cross_collisions)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        diagSet_card hk hR, defectVal_diagSet hk hR⟩)
  · have hR0 : R = 0 := by omega
    subst hR0
    have h := collisionMax_le_charging k 0 0
    omega

/-- **Universal diagonal lower bound on `slopeThreshold`.** -/
theorem charging_le_top_add_slopeThreshold_mul {k R : ℕ} (hk : 2 ≤ k) :
    R * R - R ≤
      collisionMax k R (maxRealizedDefect k R) +
        slopeThreshold k R * maxRealizedDefect k R := by
  by_cases hR : 1 ≤ R
  · by_cases hD : maxRealizedDefect k R = 0
    · rw [hD, collisionMax_zero_eq hk]; omega
    · have hfeas0 : FeasibleDefect k R 0 :=
        ⟨diagSet hR, diagSet_card hk hR, defectVal_diagSet hk hR⟩
      have hspec := slopeThreshold_spec k R 0 hfeas0 (by omega)
      rw [collisionMax_zero_eq hk, Nat.sub_zero] at hspec
      exact hspec
  · have hR0 : R = 0 := by omega
    subst hR0; simp

end Arrangement

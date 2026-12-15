import Arrangement.AlphabetFreeze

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

end Arrangement

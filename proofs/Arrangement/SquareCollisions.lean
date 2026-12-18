import Arrangement.ArrDefs
import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Squares and collisions in arrangement graphs

`box_downset_corner`: in a downset of an ordered-pool box whose non-maximal
pool symbols are pairwise disjoint, any two directions from an outside vertex
close up into a square.

`card_squarePairs_le`: the number of pairs (outside vertex, pair of directions)
bounding such a square is at most the number of wedges inside the set.  The
spanning-forest step from this count to square-connected collisions is not
formalized here.
-/

set_option autoImplicit false

namespace Arrangement

variable {n k : ℕ}

/-- Box-downset lemma.  `P p` is the symbol pool of coordinate `p`, ordered by
the rank `rk p`.  The corner of `u`, `v` opposite `w` belongs to `S`. -/
theorem box_downset_corner
    (P : Fin k → Finset (Fin n)) (rk : Fin k → Fin n → ℕ)
    (S : Finset (ArrVertex n k))
    (hbox : ∀ u ∈ S, ∀ r, u.val r ∈ P r)
    (hdown : ∀ u ∈ S, ∀ z : ArrVertex n k,
      (∀ r, z.val r ∈ P r ∧ rk r (z.val r) ≤ rk r (u.val r)) → z ∈ S)
    (hdisj : ∀ p q : Fin k, p ≠ q → ∀ a ∈ P p, ∀ b ∈ P q,
      (∃ a' ∈ P p, rk p a < rk p a') → (∃ b' ∈ P q, rk q b < rk q b') → a ≠ b)
    (u v w : ArrVertex n k) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∉ S)
    (p q : Fin k) (hpq : p ≠ q)
    (huw : ∀ r, r ≠ p → u.val r = w.val r)
    (hvw : ∀ r, r ≠ q → v.val r = w.val r) :
    ∃ z ∈ S, z.val p = u.val p ∧ z.val q = v.val q ∧
      ∀ r, r ≠ p → r ≠ q → z.val r = w.val r := by
  have hwbox : ∀ r, w.val r ∈ P r := by
    intro r
    by_cases hr : r = p
    · have hrq : r ≠ q := fun h => hpq (hr.symm.trans h)
      rw [← hvw r hrq]
      exact hbox v hv r
    · rw [← huw r hr]
      exact hbox u hu r
  have hltp : rk p (u.val p) < rk p (w.val p) := by
    by_contra h
    refine hw (hdown u hu w fun r => ⟨hwbox r, ?_⟩)
    by_cases hr : r = p
    · rw [hr]
      exact not_lt.mp h
    · rw [huw r hr]
  have hltq : rk q (v.val q) < rk q (w.val q) := by
    by_contra h
    refine hw (hdown v hv w fun r => ⟨hwbox r, ?_⟩)
    by_cases hr : r = q
    · rw [hr]
      exact not_lt.mp h
    · rw [hvw r hr]
  have hne : u.val p ≠ v.val q :=
    hdisj p q hpq _ (hbox u hu p) _ (hbox v hv q)
      ⟨w.val p, hwbox p, hltp⟩ ⟨w.val q, hwbox q, hltq⟩
  -- The corner is `u` with coordinate `q` replaced by `v q`.
  have hfresh : ∀ r, r ≠ q → u.val r ≠ v.val q := by
    intro r hrq h
    by_cases hrp : r = p
    · rw [hrp] at h
      exact hne h
    · have hvr : v.val r = v.val q := by
        rw [hvw r hrq, ← huw r hrp]
        exact h
      exact hrq (v.property hvr)
  have hinj : Function.Injective (Function.update u.val q (v.val q)) := by
    intro a b hab
    by_cases ha : a = q
    · by_cases hb : b = q
      · exact ha.trans hb.symm
      · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
        exact absurd hab.symm (hfresh b hb)
    · by_cases hb : b = q
      · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
        exact absurd hab (hfresh a ha)
      · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact u.property hab
  let z : ArrVertex n k := ⟨Function.update u.val q (v.val q), hinj⟩
  have hzq : z.val q = v.val q := Function.update_self _ _ _
  have hzo : ∀ r, r ≠ q → z.val r = u.val r := fun r hr =>
    Function.update_of_ne hr _ _
  refine ⟨z, hdown u hu z fun r => ?_, hzo p hpq, hzq,
    fun r hrp hrq => (hzo r hrq).trans (huw r hrp)⟩
  by_cases hr : r = q
  · rw [hr, hzq]
    refine ⟨?_, ?_⟩
    · exact hbox v hv q
    · rw [huw q hpq.symm]
      exact hltq.le
  · rw [hzo r hr]
    exact ⟨hbox u hu r, le_rfl⟩

/-- Members of `S` that differ from `z` exactly in coordinate `p`. -/
def lineNbrs (S : Finset (ArrVertex n k)) (z : ArrVertex n k) (p : Fin k) :
    Finset (ArrVertex n k) :=
  S.filter fun v => v.val p ≠ z.val p ∧ ∀ r, r ≠ p → v.val r = z.val r

/-- `w ∉ S` and directions `p < q` bound a square whose other corners lie in
`S`. -/
def IsSquarePair (S : Finset (ArrVertex n k))
    (t : ArrVertex n k × Fin k × Fin k) : Prop :=
  t.2.1 < t.2.2 ∧ t.1 ∉ S ∧ ∃ u ∈ S, ∃ v ∈ S, ∃ z ∈ S,
    u.val t.2.1 ≠ t.1.val t.2.1 ∧ (∀ r, r ≠ t.2.1 → u.val r = t.1.val r) ∧
    v.val t.2.2 ≠ t.1.val t.2.2 ∧ (∀ r, r ≠ t.2.2 → v.val r = t.1.val r) ∧
    z.val t.2.1 = u.val t.2.1 ∧ z.val t.2.2 = v.val t.2.2 ∧
    ∀ r, r ≠ t.2.1 → r ≠ t.2.2 → z.val r = t.1.val r

open scoped Classical in
/-- Wedge bound: square pairs inject into wedges `(z, {p, q}, v, u)`. -/
theorem card_squarePairs_le (S : Finset (ArrVertex n k)) :
    (Finset.univ.filter (IsSquarePair S)).card ≤
      ∑ z ∈ S, ∑ pq ∈ Finset.univ.filter (fun pq : Fin k × Fin k => pq.1 < pq.2),
        (lineNbrs S z pq.1).card * (lineNbrs S z pq.2).card := by
  have hcard :
      (S.sigma fun z =>
        (Finset.univ.filter fun pq : Fin k × Fin k => pq.1 < pq.2).sigma
          fun pq => lineNbrs S z pq.1 ×ˢ lineNbrs S z pq.2).card =
      ∑ z ∈ S, ∑ pq ∈ Finset.univ.filter (fun pq : Fin k × Fin k => pq.1 < pq.2),
        (lineNbrs S z pq.1).card * (lineNbrs S z pq.2).card := by
    simp only [Finset.card_sigma, Finset.card_product]
  rw [← hcard]
  -- A wedge `x = ⟨z, pq, v, u⟩` remembers `w` coordinate by coordinate.
  refine Finset.card_le_card_of_forall_subsingleton
    (fun t x => x.2.1 = (t.2.1, t.2.2) ∧
      x.2.2.1.val t.2.1 = t.1.val t.2.1 ∧
      x.2.2.2.val t.2.2 = t.1.val t.2.2 ∧
      ∀ r, r ≠ t.2.1 → r ≠ t.2.2 → x.1.val r = t.1.val r) ?_ ?_
  · rintro ⟨w, p, q⟩ ht
    obtain ⟨hpq, -, u, hu, v, hv, z, hz, hup, huo, hvq, hvo, hzp, hzq, hzo⟩ :=
      (Finset.mem_filter.mp ht).2
    dsimp only at hpq hup huo hvq hvo hzp hzq hzo
    have hne : p ≠ q := hpq.ne
    have hvz : v ∈ lineNbrs S z p := by
      refine Finset.mem_filter.mpr ⟨hv, ?_, fun r hr => ?_⟩
      · rw [hvo p hne, hzp]
        exact hup.symm
      · by_cases hrq : r = q
        · rw [hrq, hzq]
        · rw [hvo r hrq, hzo r hr hrq]
    have huz : u ∈ lineNbrs S z q := by
      refine Finset.mem_filter.mpr ⟨hu, ?_, fun r hr => ?_⟩
      · rw [huo q hne.symm, hzq]
        exact hvq.symm
      · by_cases hrp : r = p
        · rw [hrp, hzp]
        · rw [huo r hrp, hzo r hrp hr]
    refine ⟨⟨z, (p, q), v, u⟩, ?_, rfl, hvo p hne, huo q hne.symm, hzo⟩
    refine Finset.mem_sigma.mpr ⟨hz, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩
    · exact Finset.mem_product.mpr ⟨hvz, huz⟩
  · rintro x - ⟨w, p, q⟩ ⟨-, hpq, hp, hq, ho⟩ ⟨w', p', q'⟩ ⟨-, hpq', hp', hq', ho'⟩
    dsimp only at hpq hp hq ho hpq' hp' hq' ho'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hpq.symm.trans hpq')
    have hw : w = w' := by
      apply Subtype.ext
      funext r
      by_cases hrp : r = p
      · rw [hrp]
        exact hp.symm.trans hp'
      · by_cases hrq : r = q
        · rw [hrq]
          exact hq.symm.trans hq'
        · exact (ho r hrp hrq).symm.trans (ho' r hrp hrq)
    rw [hw]

end Arrangement

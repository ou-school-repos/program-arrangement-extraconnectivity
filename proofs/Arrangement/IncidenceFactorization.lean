import Arrangement.KappaSizeCap

/-!
# Root–vertex incidence: `A + kI = Mᵀ M`

For a vertex set `S` and `u ∈ S`, the sizes of the `k` fibers of `S` through `u`
add up to the degree of `u` inside `S` plus `k`.  Summing over `u` expresses the
induced edges through the squares of the fiber sizes.
-/

namespace Arrangement.Incidence

open Arrangement Arrangement.ExtraConnectivity Finset

variable {n k : ℕ}

/-- The members of `S` on the line through `u` in direction `p`. -/
def fiber (S : Finset (ArrVertex n k)) (p : Fin k) (u : ArrVertex n k) :
    Finset (ArrVertex n k) :=
  S.filter (fun v => drop_pos v p = drop_pos u p)

lemma mem_fiber {S : Finset (ArrVertex n k)} {p : Fin k} {u v : ArrVertex n k} :
    v ∈ fiber S p u ↔ v ∈ S ∧ ∀ q, q ≠ p → v.val q = u.val q := by
  unfold fiber
  rw [Finset.mem_filter]
  refine and_congr_right (fun _ => ⟨fun h q hq => congrFun h ⟨q, hq⟩, fun h => ?_⟩)
  funext q
  exact h q.1 q.2

/-- Degree inside `S` plus `k` is the total size of the fibers through `u`. -/
theorem sum_card_fiber_eq_degree_add (S : Finset (ArrVertex n k)) (u : ArrVertex n k)
    (hu : u ∈ S) :
    ∑ p : Fin k, (fiber S p u).card = (S.filter (fun v => arr_adjacent u v)).card + k := by
  classical
  have hmem : ∀ p : Fin k, u ∈ fiber S p u := fun p => mem_fiber.mpr ⟨hu, fun _ _ => rfl⟩
  have hne : ∀ p : Fin k, ∀ v ∈ (fiber S p u).erase u, u.val p ≠ v.val p := by
    intro p v hv h
    obtain ⟨hvu, hv⟩ := Finset.mem_erase.mp hv
    apply hvu
    apply Subtype.ext
    funext q
    by_cases hq : q = p
    · rw [hq]; exact h.symm
    · exact (mem_fiber.mp hv).2 q hq
  have hunion : S.filter (fun v => arr_adjacent u v) =
      Finset.univ.biUnion (fun p => (fiber S p u).erase u) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv, hadj⟩
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hadj
      have hdiff : ∀ q, u.val q ≠ v.val q ↔ q = p := by
        intro q
        have := Finset.ext_iff.mp hp q
        simpa using this
      refine ⟨p, Finset.mem_erase.mpr ⟨?_, mem_fiber.mpr ⟨hv, fun q hq => ?_⟩⟩⟩
      · intro h
        exact (hdiff p).mpr rfl (by rw [h])
      · by_contra h
        exact hq ((hdiff q).mp (Ne.symm h))
    · rintro ⟨p, hp⟩
      have hv := (Finset.mem_erase.mp hp).2
      refine ⟨(mem_fiber.mp hv).1, ?_⟩
      apply adjacent_of_agree_off p (Ne.symm (Finset.mem_erase.mp hp).1)
      exact fun q hq => ((mem_fiber.mp hv).2 q hq).symm
  have hdisj : ∀ p ∈ (Finset.univ : Finset (Fin k)), ∀ p' ∈ (Finset.univ : Finset (Fin k)),
      p ≠ p' → Disjoint ((fiber S p u).erase u) ((fiber S p' u).erase u) := by
    intro p _ p' _ hpp
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hne p v hv ((mem_fiber.mp (Finset.mem_erase.mp hv').2).2 p hpp).symm
  rw [hunion, Finset.card_biUnion hdisj]
  have hsplit : ∀ p : Fin k, (fiber S p u).card = ((fiber S p u).erase u).card + 1 :=
    fun p => (Finset.card_erase_add_one (hmem p)).symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

/-- Summed form: ordered induced edges plus `k |S|` counts fiber incidences. -/
theorem sum_sum_card_fiber (S : Finset (ArrVertex n k)) :
    ∑ u ∈ S, ∑ p : Fin k, (fiber S p u).card =
      (∑ u ∈ S, (S.filter (fun v => arr_adjacent u v)).card) + k * S.card := by
  rw [Finset.sum_congr rfl (fun u hu => sum_card_fiber_eq_degree_add S u hu),
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm S.card]

end Arrangement.Incidence

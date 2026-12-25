import Arrangement.ArrDefs
import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Squares and collisions in arrangement graphs

`box_downset_corner`: in a downset of an ordered-pool box whose non-maximal
pool symbols are pairwise disjoint, any two directions from an outside vertex
close up into a square.

`card_squarePairs_le`: the number of pairs (outside vertex, pair of directions)
bounding such a square is at most the number of wedges inside the set.

`card_squareConnected_le`: hence the square-connected collisions are at most
the number of wedges.  Components of the bridge graph are represented by their
least coordinate (`compMinima`).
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

/-- Two coordinates are bridged when `E` holds the pair in either order. -/
def bridgeAdj (E : Finset (Fin k × Fin k)) (p q : Fin k) : Prop :=
  (p, q) ∈ E ∨ (q, p) ∈ E

open scoped Classical in
/-- The least member in `V` of each component of the bridge graph. -/
noncomputable def compMinima (V : Finset (Fin k)) (E : Finset (Fin k × Fin k)) :
    Finset (Fin k) :=
  V.filter fun p => ∀ q ∈ V, Relation.ReflTransGen (bridgeAdj E) p q → p ≤ q

private theorem bridge_symm (E : Finset (Fin k × Fin k)) {p q : Fin k}
    (h : Relation.ReflTransGen (bridgeAdj E) p q) :
    Relation.ReflTransGen (bridgeAdj E) q p := by
  induction h with
  | refl => exact .refl
  | tail _ hcd ih => exact .head (Or.symm hcd) ih

open scoped Classical in
/-- Distinct bridge components supply at least `c - 1` missing direction
pairs.  We choose the least component minimum and pair it with every other
component minimum. -/
theorem compMinima_sub_one_le_unbridged_pairs
    (V : Finset (Fin k)) (E : Finset (Fin k × Fin k)) :
    (compMinima V E).card - 1 ≤
      (Finset.univ.filter fun pq : Fin k × Fin k =>
        pq.1 < pq.2 ∧ pq.1 ∈ V ∧ pq.2 ∈ V ∧ ¬ bridgeAdj E pq.1 pq.2).card := by
  classical
  by_cases hM : (compMinima V E).Nonempty
  · let M := compMinima V E
    let p₀ := M.min' hM
    have hp₀M : p₀ ∈ M := Finset.min'_mem M hM
    have hp₀V : p₀ ∈ V := (Finset.mem_filter.mp hp₀M).1
    have hp₀le : ∀ q ∈ M, p₀ ≤ q := fun q hq => Finset.min'_le M q hq
    have hmem : ∀ q ∈ M.erase p₀,
        (p₀, q) ∈ Finset.univ.filter (fun pq : Fin k × Fin k =>
          pq.1 < pq.2 ∧ pq.1 ∈ V ∧ pq.2 ∈ V ∧ ¬ bridgeAdj E pq.1 pq.2) := by
      intro q hq
      have hqM : q ∈ M := (Finset.mem_erase.mp hq).2
      have hqne : q ≠ p₀ := (Finset.mem_erase.mp hq).1
      have hpq : p₀ < q := lt_of_le_of_ne (hp₀le q hqM) (Ne.symm hqne)
      have hnot : ¬ bridgeAdj E p₀ q := by
        intro hadj
        have hreach : Relation.ReflTransGen (bridgeAdj E) p₀ q := .single hadj
        have hback := bridge_symm E hreach
        have hqmin := (Finset.mem_filter.mp hqM).2
        have hle : q ≤ p₀ := hqmin p₀ hp₀V hback
        exact hqne (le_antisymm hle hpq.le)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpq, hp₀V, (Finset.mem_filter.mp hqM).1, hnot⟩
    have hinj : Set.InjOn (fun q : Fin k => (p₀, q)) (M.erase p₀) := by
      intro a ha b hb hab
      exact congrArg Prod.snd hab
    have hcard := Finset.card_le_card_of_injOn (fun q : Fin k => (p₀, q)) hmem hinj
    rw [Finset.card_erase_of_mem hp₀M] at hcard
    exact hcard
  · have hzero : compMinima V E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hM
    simp [hzero]

/-- A walk using the new pair `(a, b)` starts and ends in the old components of
`a` or `b`. -/
private theorem bridge_insert (E : Finset (Fin k × Fin k)) (a b x q : Fin k)
    (h : Relation.ReflTransGen (bridgeAdj (insert (a, b) E)) x q) :
    Relation.ReflTransGen (bridgeAdj E) x q ∨
      ((Relation.ReflTransGen (bridgeAdj E) x a ∨
          Relation.ReflTransGen (bridgeAdj E) x b) ∧
        (Relation.ReflTransGen (bridgeAdj E) a q ∨
          Relation.ReflTransGen (bridgeAdj E) b q)) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail c d _ hcd ih =>
    have hcases : bridgeAdj E c d ∨ (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
      rcases hcd with h | h
      · rcases Finset.mem_insert.mp h with h | h
        · exact Or.inr (Or.inl (Prod.mk.inj h))
        · exact Or.inl (Or.inl h)
      · rcases Finset.mem_insert.mp h with h | h
        · exact Or.inr (Or.inr ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩)
        · exact Or.inl (Or.inr h)
    rcases hcases with hold | hnew
    · rcases ih with h | ⟨hx, hc | hc⟩
      · exact Or.inl (h.tail hold)
      · exact Or.inr ⟨hx, Or.inl (hc.tail hold)⟩
      · exact Or.inr ⟨hx, Or.inr (hc.tail hold)⟩
    · have hx : Relation.ReflTransGen (bridgeAdj E) x a ∨
          Relation.ReflTransGen (bridgeAdj E) x b := by
        rcases ih with h | ⟨hx, -⟩
        · rcases hnew with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact Or.inl h
          · exact Or.inr h
        · exact hx
      refine Or.inr ⟨hx, ?_⟩
      rcases hnew with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr .refl
      · exact Or.inl .refl

/-- Spanning-forest count: `|V|` minus the number of components is at most the
number of pairs. -/
theorem card_le_compMinima_add (V : Finset (Fin k)) (E : Finset (Fin k × Fin k)) :
    V.card ≤ (compMinima V E).card + E.card := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    have h : compMinima V (∅ : Finset (Fin k × Fin k)) = V := by
      refine Finset.filter_true_of_mem fun p _ q _ hpq => ?_
      induction hpq with
      | refl => exact le_rfl
      | tail _ hcd _ => simp [bridgeAdj] at hcd
    rw [h, Finset.card_empty, add_zero]
  | @insert e E he ih =>
    obtain ⟨a, b⟩ := e
    have hlost : (compMinima V E \ compMinima V (insert (a, b) E)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      obtain ⟨hxE, hxn⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hyE, hyn⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨hxV, hxmin⟩ := Finset.mem_filter.mp hxE
      obtain ⟨hyV, hymin⟩ := Finset.mem_filter.mp hyE
      -- A lost minimum reaches a smaller member through the new pair.
      have hwit : ∀ t ∈ V,
          (∀ q ∈ V, Relation.ReflTransGen (bridgeAdj E) t q → t ≤ q) →
          t ∉ compMinima V (insert (a, b) E) →
          ∃ q ∈ V, q < t ∧
            (Relation.ReflTransGen (bridgeAdj E) t a ∨
              Relation.ReflTransGen (bridgeAdj E) t b) ∧
            (Relation.ReflTransGen (bridgeAdj E) a q ∨
              Relation.ReflTransGen (bridgeAdj E) b q) := by
        intro t htV htmin htn
        have h : ¬∀ q ∈ V,
            Relation.ReflTransGen (bridgeAdj (insert (a, b) E)) t q → t ≤ q :=
          fun h => htn (Finset.mem_filter.mpr ⟨htV, h⟩)
        push Not at h
        obtain ⟨q, hqV, hreach, hlt⟩ := h
        rcases bridge_insert E a b t q hreach with hold | hnew
        · exact absurd (htmin q hqV hold) (not_le.mpr hlt)
        · exact ⟨q, hqV, hlt, hnew⟩
      have hsame : ∀ c, Relation.ReflTransGen (bridgeAdj E) x c →
          Relation.ReflTransGen (bridgeAdj E) y c → x = y := fun c hxc hyc =>
        le_antisymm (hxmin y hyV (hxc.trans (bridge_symm E hyc)))
          (hymin x hxV (hyc.trans (bridge_symm E hxc)))
      obtain ⟨q, hqV, hqx, hxab, hq⟩ := hwit x hxV hxmin hxn
      obtain ⟨r, hrV, hry, hyab, hr⟩ := hwit y hyV hymin hyn
      rcases hxab with hxa | hxb
      · rcases hyab with hya | hyb
        · exact hsame a hxa hya
        · have h1 : y ≤ q := by
            rcases hq with haq | hbq
            · exact absurd (hxmin q hqV (hxa.trans haq)) (not_le.mpr hqx)
            · exact hymin q hqV (hyb.trans hbq)
          have h2 : x ≤ r := by
            rcases hr with har | hbr
            · exact hxmin r hrV (hxa.trans har)
            · exact absurd (hymin r hrV (hyb.trans hbr)) (not_le.mpr hry)
          exact absurd ((h1.trans_lt hqx).trans_le h2) (not_lt.mpr hry.le)
      · rcases hyab with hya | hyb
        · have h1 : y ≤ q := by
            rcases hq with haq | hbq
            · exact hymin q hqV (hya.trans haq)
            · exact absurd (hxmin q hqV (hxb.trans hbq)) (not_le.mpr hqx)
          have h2 : x ≤ r := by
            rcases hr with har | hbr
            · exact absurd (hymin r hrV (hya.trans har)) (not_le.mpr hry)
            · exact hxmin r hrV (hxb.trans hbr)
          exact absurd ((h1.trans_lt hqx).trans_le h2) (not_lt.mpr hry.le)
        · exact hsame b hxb hyb
    have hsplit := Finset.card_le_card_sdiff_add_card
      (s := compMinima V E) (t := compMinima V (insert (a, b) E))
    rw [Finset.card_insert_of_notMem he]
    omega

/-- Coordinates in which some member of `S` differs from `w` alone. -/
def lineDirs (S : Finset (ArrVertex n k)) (w : ArrVertex n k) : Finset (Fin k) :=
  Finset.univ.filter fun p => (lineNbrs S w p).Nonempty

open scoped Classical in
/-- Wedge bound for square-connected collisions, `∑ (|D(w)| - c(H_w))`. -/
theorem card_squareConnected_le (S : Finset (ArrVertex n k)) :
    (∑ w, ((lineDirs S w).card -
      (compMinima (lineDirs S w)
        (Finset.univ.filter fun pq => IsSquarePair S (w, pq))).card)) ≤
      ∑ z ∈ S, ∑ pq ∈ Finset.univ.filter (fun pq : Fin k × Fin k => pq.1 < pq.2),
        (lineNbrs S z pq.1).card * (lineNbrs S z pq.2).card := by
  refine le_trans ?_ (card_squarePairs_le S)
  have hsum : (Finset.univ.filter (IsSquarePair S)).card =
      ∑ w, (Finset.univ.filter fun pq => IsSquarePair S (w, pq)).card := by
    simp only [Finset.card_filter]
    exact Fintype.sum_prod_type _
  rw [hsum]
  refine Finset.sum_le_sum fun w _ => ?_
  have h := card_le_compMinima_add (lineDirs S w)
    (Finset.univ.filter fun pq => IsSquarePair S (w, pq))
  omega

end Arrangement

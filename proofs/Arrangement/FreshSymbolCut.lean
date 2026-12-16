import Arrangement.ExtraConnectivity

/-!
# Fresh-symbol `g`-extra cuts for every `k ≥ 2`

If `H ⊆ A(n,k)` is graph-connected with `|H| = g + 1` and `n` is large enough that
there are `k + g + 1` symbols outside those used by `H`, then deleting the external
boundary of `H` is a `g`-extra cut: `H` itself is one surviving component of size
`g + 1`, and every other surviving vertex `x` has `≥ g + 1` fresh coordinate-`0`
replacements that cannot touch `H`, so its component also has size `≥ g + 1`.
-/

namespace Arrangement.ExtraConnectivity

open Arrangement Arrangement.StarCut Finset

variable {n k : ℕ}

/-- Symbols appearing in some vertex of `H`. -/
def usedSymbols (H : Finset (ArrVertex n k)) : Finset (Fin n) :=
  H.biUnion (fun v => Finset.univ.image v.1)

lemma mem_usedSymbols {H : Finset (ArrVertex n k)} {v : ArrVertex n k} (hv : v ∈ H)
    (p : Fin k) : v.1 p ∈ usedSymbols H :=
  Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩

/-- An adjacent pair differs in exactly one position. -/
lemma adj_pos {u w : ArrVertex n k} (h : arr_adjacent u w) :
    ∃ p, u.1 p ≠ w.1 p ∧ ∀ q, q ≠ p → u.1 q = w.1 q := by
  classical
  unfold arr_adjacent at h
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  refine ⟨p, ?_, ?_⟩
  · have : p ∈ Finset.univ.filter (fun r : Fin k => u.val r ≠ w.val r) := by rw [hp]; simp
    simpa using this
  · intro q hq
    by_contra hne
    have : q ∈ Finset.univ.filter (fun r : Fin k => u.val r ≠ w.val r) := by simpa using hne
    rw [hp] at this
    exact hq (by simpa using this)

lemma reachIn_mono {A B : Finset (ArrVertex n k)} (hAB : A ⊆ B) {a b : ArrVertex n k}
    (h : ReachIn A a b) : ReachIn B a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hAB hbc.1, hAB hbc.2.1, hbc.2.2⟩

/-- Walking inside the complement of `∂H` from a vertex of `H` never leaves `H`. -/
lemma reach_stays_in_H {H : Finset (ArrVertex n k)} {a b : ArrVertex n k} (ha : a ∈ H)
    (h : ReachIn (Finset.univ \ boundary H) a b) : b ∈ H := by
  classical
  induction h with
  | refl => exact ha
  | tail _ hbc ih =>
    obtain ⟨-, hc, hadj⟩ := hbc
    by_contra hcH
    apply (Finset.mem_sdiff.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcH, _, ih, hadj⟩

/-- **Fresh-symbol cut validity.** -/
theorem boundary_isGExtraCut_of_connected (hk : 2 ≤ k) {g : ℕ} {H : Finset (ArrVertex n k)}
    (hconn : ∀ x ∈ H, ∀ y ∈ H, ReachIn H x y) (hcard : H.card = g + 1)
    (hn : (usedSymbols H).card + k + g + 1 ≤ n) : IsGExtraCut (boundary H) g := by
  classical
  set U := usedSymbols H with hU
  set T := Finset.univ \ boundary H with hT
  have hHT : ∀ x ∈ H, x ∈ T := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hb => ?_⟩
    exact (Finset.mem_filter.mp hb).2.1 hx
  have hHsub : H ⊆ T := hHT
  -- two components exist: `h0 ∈ H` and a fresh vertex `w0`
  have hex : ∃ w0 : ArrVertex n k, ∀ p, w0.1 p ∉ U := by
    have hcard : Fintype.card (Fin k) ≤ Fintype.card ↥(Finset.univ \ U) := by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp; omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨⟨fun i => (e i).1, ?_⟩, ?_⟩
    · intro i j hij
      exact e.injective (Subtype.ext hij)
    · intro p
      exact (Finset.mem_sdiff.mp (e p).2).2
  obtain ⟨w0, hw0⟩ := hex
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨h0, hh0⟩ := hHne
  have hw0H : w0 ∉ H := by
    intro h
    exact hw0 ⟨0, by omega⟩ (mem_usedSymbols h _)
  have hw0b : w0 ∉ boundary H := by
    intro hb
    obtain ⟨-, -, u, hu, hadj⟩ := Finset.mem_filter.mp hb
    obtain ⟨p, -, hagree⟩ := adj_pos hadj
    obtain ⟨q, hq⟩ : ∃ q : Fin k, q ≠ p := by
      by_cases hp : p = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [hp]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun h => hp h.symm⟩
    exact hw0 q (hagree q hq ▸ mem_usedSymbols hu q)
  have hw0T : w0 ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw0b⟩
  refine ⟨⟨h0, hHT h0 hh0, w0, hw0T, fun hr => hw0H (reach_stays_in_H hh0 hr)⟩, ?_⟩
  intro x hxT
  change g + 1 ≤ (componentIn T x).card
  by_cases hxH : x ∈ H
  · -- component of `x ∈ H` contains `H`
    have : H ⊆ componentIn T x := by
      intro y hy
      refine Finset.mem_filter.mpr ⟨hHT y hy, ?_⟩
      exact reachIn_mono hHsub (hconn x hxH y hy)
    have := Finset.card_le_card this
    omega
  · -- fresh replacements
    have hxb : x ∉ boundary H := (Finset.mem_sdiff.mp hxT).2
    set Y : Finset (Fin n) := Finset.univ \ (U ∪ Finset.univ.image x.1) with hY
    have hYcard : g + 1 ≤ Y.card := by
      have h1 : (U ∪ Finset.univ.image x.1).card ≤ U.card + k := by
        calc _ ≤ U.card + (Finset.univ.image x.1).card := Finset.card_union_le _ _
          _ ≤ U.card + k := by
            have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := x.1)
            simp at this ⊢; omega
      rw [hY, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp; omega
    let k0 : Fin k := ⟨0, by omega⟩
    have hfresh : ∀ y ∈ Y, ∀ p, x.1 p ≠ y := by
      intro y hy p h
      have := (Finset.mem_sdiff.mp hy).2
      apply this
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, h⟩)
    let rep : (y : Fin n) → y ∈ Y → ArrVertex n k := fun y hy => setPos x k0 y (hfresh y hy)
    have hrepT : ∀ y (hy : y ∈ Y), rep y hy ∈ T := by
      intro y hy
      have hyU : y ∉ U := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ h)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hb => ?_⟩
      obtain ⟨-, hnotH, u, hu, hadj⟩ := Finset.mem_filter.mp hb
      obtain ⟨j, hj, hagree⟩ := adj_pos hadj
      by_cases hj0 : j = k0
      · -- `u` agrees with `x` off coordinate 0, so `x` is adjacent to `u`
        subst hj0
        have hxu : arr_adjacent u x := by
          unfold arr_adjacent
          have hux : u.1 k0 ≠ x.1 k0 := by
            intro heq
            apply hxH
            have : u = x := by
              apply Subtype.ext; funext q
              by_cases hq : q = k0
              · rw [hq]; exact heq
              · rw [hagree q hq]; exact setPos_other x k0 y _ hq
            exact this ▸ hu
          have hset : (Finset.univ.filter (fun r : Fin k => u.val r ≠ x.val r)) = {k0} := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hr; by_contra hrk
              exact hr ((hagree r hrk).trans (setPos_other x k0 y _ hrk))
            · rintro rfl; exact hux
          rw [hset]; simp
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxH, u, hu, hxu⟩) hxb
      · -- `u` has the fresh symbol `y` at coordinate 0
        have : u.1 k0 = (rep y hy).1 k0 := hagree k0 (fun h => hj0 h.symm)
        have hy' : (rep y hy).1 k0 = y := setPos_same x k0 y _
        exact hyU (hy' ▸ this ▸ mem_usedSymbols hu k0)
    have hrepR : ∀ y (hy : y ∈ Y), rep y hy ∈ componentIn T x := fun y hy =>
      Finset.mem_filter.mpr ⟨hrepT y hy, ReachIn.single hxT (hrepT y hy) (adj_setPos x k0 y _)⟩
    have hinj : ∀ y1 (h1 : y1 ∈ Y) y2 (h2 : y2 ∈ Y), rep y1 h1 = rep y2 h2 → y1 = y2 := by
      intro y1 h1 y2 h2 h
      have := congrArg (fun v : ArrVertex n k => v.1 k0) h
      simpa [rep, setPos_same] using this
    have hcardY : Y.card ≤ (componentIn T x).card := by
      apply Finset.card_le_card_of_injOn (fun y => if hy : y ∈ Y then rep y hy else x)
      · intro y hy
        have hy' : y ∈ Y := hy
        show (if h : y ∈ Y then rep y h else x) ∈ componentIn T x
        simp only [hy', dite_true]
        exact hrepR y hy'
      · intro y1 h1 y2 h2 h
        have h1' : y1 ∈ Y := h1
        have h2' : y2 ∈ Y := h2
        have h' : (if hh : y1 ∈ Y then rep y1 hh else x) =
            (if hh : y2 ∈ Y then rep y2 hh else x) := h
        simp only [h1', h2', dite_true] at h'
        exact hinj y1 h1' y2 h2' h'
    omega

end Arrangement.ExtraConnectivity

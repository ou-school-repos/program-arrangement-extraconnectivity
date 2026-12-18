import Arrangement.AlphabetLocalization
import Mathlib.Data.Fintype.EquivFin

/-!
# Freezing the alphabet

Every vertex in `A(n,k)` uses only `k` symbols, so an `R`-set uses at most
`k*R` symbols.  Relabeling those symbols into `Fin (k*R)` preserves the root
count and cross-collision count by alphabet localization (with the localized
injection only required to be injective on the used alphabet).
-/

namespace Arrangement

open Finset

variable {n m k : ℕ}

/-- All symbols occurring in a vertex. -/
def SymbolsIn {n k : ℕ} (U : Finset (Fin n)) (v : ArrVertex n k) : Prop :=
  ∀ r : Fin k, v.1 r ∈ U

/-- A total vertex map induced by a symbol map that is injective on `U`; outside
the vertices whose symbols lie in `U` it takes a fixed default value. -/
noncomputable def mapVertex (f : Fin n → Fin m) {U : Finset (Fin n)}
    (hf : Set.InjOn f (U : Set (Fin n))) (hkm : k ≤ m)
    (v : ArrVertex n k) : ArrVertex m k := by
  classical
  exact if hv : SymbolsIn U v then
    ⟨fun r => f (v.1 r), fun a b hab => v.2 (hf (hv a) (hv b) hab)⟩
  else
    ⟨fun r => Fin.castLE hkm r,
      fun a b hab => Fin.castLE_injective hkm hab⟩

lemma mapVertex_apply {f : Fin n → Fin m} {U : Finset (Fin n)}
    (hf : Set.InjOn f (U : Set (Fin n))) (hkm : k ≤ m)
    (v : ArrVertex n k) (hv : SymbolsIn U v) :
    (mapVertex f hf hkm v).1 = fun r => f (v.1 r) := by
  classical
  unfold mapVertex
  simp [hv]

lemma mapVertex_injOn {f : Fin n → Fin m} {U : Finset (Fin n)}
    (hf : Set.InjOn f (U : Set (Fin n))) (hkm : k ≤ m) :
    Set.InjOn (mapVertex (k := k) f hf hkm)
      {v : ArrVertex n k | SymbolsIn U v} := by
  intro v hv w hw heq
  apply Subtype.ext
  funext r
  have hval : (mapVertex f hf hkm v).1 = (mapVertex f hf hkm w).1 :=
    congrArg Subtype.val heq
  rw [mapVertex_apply hf hkm v hv, mapVertex_apply hf hkm w hw] at hval
  exact hf (hv r) (hw r) (congrFun hval r)

lemma drop_pos_mapVertex_iff {f : Fin n → Fin m} {U : Finset (Fin n)}
    (hf : Set.InjOn f (U : Set (Fin n))) (hkm : k ≤ m)
    (v w : ArrVertex n k) (hv : SymbolsIn U v) (hw : SymbolsIn U w)
    (p : Fin k) :
    drop_pos (mapVertex f hf hkm v) p =
        drop_pos (mapVertex f hf hkm w) p ↔
      drop_pos v p = drop_pos w p := by
  constructor
  · intro hd
    funext q
    have hq := congrFun hd q
    simp only [drop_pos] at hq
    rw [mapVertex_apply hf hkm v hv, mapVertex_apply hf hkm w hw] at hq
    exact hf (hv q.1) (hw q.1) hq
  · intro hd
    funext q
    have hq := congrFun hd q
    simp only [drop_pos] at hq ⊢
    rw [mapVertex_apply hf hkm v hv, mapVertex_apply hf hkm w hw]
    change f (v.1 q.1) = f (w.1 q.1)
    rw [hq]

lemma unique_roots_mapVertex {f : Fin n → Fin m} {U : Finset (Fin n)}
    (hf : Set.InjOn f (U : Set (Fin n))) (hkm : k ≤ m)
    (V : Finset (ArrVertex n k)) (hVU : ∀ v ∈ V, SymbolsIn U v) (p : Fin k) :
    unique_roots p (V.image (mapVertex f hf hkm)) = unique_roots p V := by
  unfold unique_roots
  set g := mapVertex (k := k) f hf hkm
  rw [Finset.image_image]
  change (V.image (fun v : ArrVertex n k => drop_pos (g v) p)).card =
    (V.image (fun v => drop_pos v p)).card
  have hcongr : Set.EqOn (fun v : ArrVertex n k => drop_pos (g v) p)
      (fun v => fun q : {x : Fin k // x ≠ p} => f (drop_pos v p q)) (V : Set _) := by
    intro v hv
    funext q
    simp only [g, drop_pos]
    rw [mapVertex_apply hf hkm v (hVU v hv)]
  rw [Finset.image_congr hcongr]
  change (V.image ((fun r : {x : Fin k // x ≠ p} → Fin n =>
      fun q => f (r q)) ∘ (fun v => drop_pos v p))).card =
    (V.image (fun v => drop_pos v p)).card
  rw [← Finset.image_image]
  rw [Finset.card_image_of_injOn]
  intro r₁ hr₁ r₂ hr₂ heq
  simp only [Finset.mem_coe, Finset.mem_image] at hr₁ hr₂
  obtain ⟨v₁, hv₁, rfl⟩ := hr₁
  obtain ⟨v₂, hv₂, rfl⟩ := hr₂
  funext q
  have hq := congrFun heq q
  exact hf (hVU v₁ hv₁ q.1) (hVU v₂ hv₂ q.1) hq

theorem sum_unique_roots_mapVertex {f : Fin n → Fin m} {U : Finset (Fin n)}
    (hf : Set.InjOn f (U : Set (Fin n))) (hkm : k ≤ m)
    (V : Finset (ArrVertex n k)) (hVU : ∀ v ∈ V, SymbolsIn U v) :
    sum_unique_roots (V.image (mapVertex f hf hkm)) = sum_unique_roots V := by
  unfold sum_unique_roots
  simp only [unique_roots_mapVertex hf hkm V hVU]

/-- A vertex with multiplicity at least two uses only symbols occurring in the
underlying set. -/
lemma mult_ge_two_symbols_in_set {n k : ℕ} (V : Finset (ArrVertex n k))
    (w : ArrVertex n k) (hw : 2 ≤ mult V w) (r : Fin k) :
    ∃ v ∈ V, ∃ r' : Fin k, v.1 r' = w.1 r := by
  exact mult_ge_two_symbols V w hw r

/-- If every vertex of `V` lies in `U`, then every vertex with multiplicity at
least two relative to `V` has all its symbols in `U`. -/
lemma symbolsIn_of_mult_ge_two {n k : ℕ} {U : Finset (Fin n)}
    {V : Finset (ArrVertex n k)} (hVU : ∀ v ∈ V, SymbolsIn U v)
    (w : ArrVertex n k) (hw : 2 ≤ mult V w) : SymbolsIn U w := by
  intro r
  obtain ⟨v, hv, r', hr'⟩ := mult_ge_two_symbols V w hw r
  rw [← hr']
  exact hVU v hv r'

/-- The localized vertex map preserves multiplicity on all vertices that can
contribute to a cross-collision. -/
lemma mult_mapVertex_eq {f : Fin n → Fin m} {U : Finset (Fin n)}
    (hf : Set.InjOn f (U : Set (Fin n))) (hkm : k ≤ m)
    (V : Finset (ArrVertex n k)) (hVU : ∀ v ∈ V, SymbolsIn U v)
    (w : ArrVertex n k) (hw : SymbolsIn U w) :
    mult (V.image (mapVertex (k := k) f hf hkm))
        (mapVertex (k := k) f hf hkm w) = mult V w := by
  unfold mult
  congr 1
  ext p
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  have hinj := mapVertex_injOn (k := k) (f := f) (U := U) hf hkm
  constructor
  · rintro ⟨hwNot, v', ⟨v, hv, rfl⟩, hd⟩
    refine ⟨?_, v, hv, ?_⟩
    · intro hmem
      apply hwNot
      refine ⟨w, hmem, ?_⟩
      rfl
    · exact (drop_pos_mapVertex_iff hf hkm w v hw (hVU v hv) p).1 hd
  · rintro ⟨hwNot, v, hv, hd⟩
    refine ⟨?_, mapVertex (k := k) f hf hkm v, ⟨v, hv, rfl⟩,
      (drop_pos_mapVertex_iff hf hkm w v hw (hVU v hv) p).2 hd⟩
    rintro ⟨u, hu, heq⟩
    have huU : SymbolsIn U u := hVU u hu
    have huw : u = w := hinj huU hw heq
    exact hwNot (huw ▸ hu)

/-- The localized vertex map preserves the cross-collision count. -/
theorem cross_collisions_mapVertex {f : Fin n → Fin m} {U : Finset (Fin n)}
    (hf : Set.InjOn f (U : Set (Fin n))) (hkm : k ≤ m)
    (V : Finset (ArrVertex n k)) (hVU : ∀ v ∈ V, SymbolsIn U v) :
    cross_collisions (V.image (mapVertex (k := k) f hf hkm)) =
      cross_collisions V := by
  classical
  let g := mapVertex (k := k) f hf hkm
  let G := V.image g
  let Dom : Finset (ArrVertex n k) :=
    Finset.univ.filter (fun w => SymbolsIn U w)
  let MapDom : Finset (ArrVertex m k) := Dom.image g
  have hinjDom : Set.InjOn g (Dom : Set (ArrVertex n k)) := by
    intro a ha b hb hab
    exact mapVertex_injOn hf hkm (by simpa [Dom] using ha)
      (by simpa [Dom] using hb) hab
  -- Every vertex outside the image of the used-symbol domain has multiplicity < 2.
  have hzero : ∀ w' ∈ (Finset.univ : Finset (ArrVertex m k)),
      w' ∉ MapDom → mult G w' - 1 = 0 := by
    intro w' _ hw'not
    have hlt : mult G w' < 2 := by
      by_contra hge
      have hge2 : 2 ≤ mult G w' := by omega
      have hpre : ∀ r : Fin k, ∃ s : Fin n, s ∈ U ∧ f s = w'.1 r := by
        intro r
        obtain ⟨v', hv', q, hq⟩ := mult_ge_two_symbols G w' hge2 r
        rw [Finset.mem_image] at hv'
        obtain ⟨v, hv, rfl⟩ := hv'
        refine ⟨v.1 q, hVU v hv q, ?_⟩
        rw [mapVertex_apply hf hkm v (hVU v hv)] at hq
        exact hq
      let s : Fin k → Fin n := fun r => Classical.choose (hpre r)
      have hsU : ∀ r, s r ∈ U := fun r =>
        (Classical.choose_spec (hpre r)).1
      have hsf : ∀ r, f (s r) = w'.1 r := fun r =>
        (Classical.choose_spec (hpre r)).2
      let w : ArrVertex n k :=
        ⟨s, fun a b hab => w'.2 (by rw [← hsf a, ← hsf b, hab])⟩
      have hwU : SymbolsIn U w := hsU
      have hgw : g w = w' := by
        apply Subtype.ext
        funext r
        dsimp only [g]
        rw [mapVertex_apply hf hkm w hwU]
        exact hsf r
      have hwDom : w ∈ Dom := by
        simp [Dom, hwU]
      apply hw'not
      exact Finset.mem_image.mpr ⟨w, hwDom, hgw⟩
    omega
  have hGsum : cross_collisions G = ∑ w' ∈ MapDom, (mult G w' - 1) := by
    rw [cross_collisions_eq_sum]
    exact (Finset.sum_subset (Finset.subset_univ MapDom)
      (fun x _ hx => hzero x (Finset.mem_univ x) hx)).symm
  have hDomMap : ∑ w' ∈ MapDom, (mult G w' - 1) =
      ∑ w ∈ Dom, (mult G (g w) - 1) := by
    dsimp [MapDom]
    rw [Finset.sum_image]
    intro a ha b hb hab
    exact hinjDom ha hb hab
  have hDomEq : ∑ w ∈ Dom, (mult G (g w) - 1) =
      ∑ w ∈ Dom, (mult V w - 1) := by
    apply Finset.sum_congr rfl
    intro w hw
    have hwU : SymbolsIn U w := by simpa [Dom] using hw
    change mult (V.image (mapVertex (k := k) f hf hkm))
        (mapVertex (k := k) f hf hkm w) - 1 = mult V w - 1
    rw [mult_mapVertex_eq hf hkm V hVU w hwU]
  have hVsum : cross_collisions V = ∑ w ∈ Dom, (mult V w - 1) := by
    rw [cross_collisions_eq_sum]
    exact (Finset.sum_subset (Finset.subset_univ Dom) (by
      intro x _ hx
      have hnot : ¬ SymbolsIn U x := by simpa [Dom] using hx
      have hlt : mult V x < 2 := by
        by_contra hge
        have hge2 : 2 ≤ mult V x := by omega
        exact hnot (symbolsIn_of_mult_ge_two hVU x hge2)
      omega)).symm
  rw [hGsum, hDomMap, hDomEq]
  exact hVsum.symm

/-- Symbols occurring in a set. -/
def usedSymbols {n k : ℕ} (V : Finset (ArrVertex n k)) : Finset (Fin n) :=
  V.biUnion (fun v => Finset.univ.image v.1)

lemma mem_usedSymbols {n k : ℕ} {V : Finset (ArrVertex n k)} {a : Fin n} :
    a ∈ usedSymbols V ↔ ∃ v ∈ V, ∃ r : Fin k, v.1 r = a := by
  simp [usedSymbols]

lemma usedSymbols_card_le {n k : ℕ} (V : Finset (ArrVertex n k)) :
    (usedSymbols V).card ≤ V.card * k := by
  calc
    (usedSymbols V).card ≤
        ∑ v ∈ V, (Finset.univ.image (fun r : Fin k => v.1 r)).card :=
      Finset.card_biUnion_le
    _ = ∑ v ∈ V, k := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.card_image_of_injective _ v.2]
      simp
    _ = V.card * k := by simp [Nat.mul_comm]

lemma symbolsIn_usedSymbols {n k : ℕ} (V : Finset (ArrVertex n k))
    (v : ArrVertex n k) (hv : v ∈ V) : SymbolsIn (usedSymbols V) v := by
  intro r
  rw [mem_usedSymbols]
  exact ⟨v, hv, r, rfl⟩

/-- **Freezing.** Every `R`-set in an arbitrarily large alphabet can be relabeled
into `A(k*R,k)` without changing its root count or its cross-collision count. -/
theorem exists_relabel_to_kR {n k R : ℕ} (hk : 0 < k)
    (V : Finset (ArrVertex n k)) (hcard : V.card = R) :
    ∃ W : Finset (ArrVertex (k * R) k),
      W.card = R ∧
      sum_unique_roots W = sum_unique_roots V ∧
      cross_collisions W = cross_collisions V := by
  classical
  by_cases hR0 : R = 0
  · have hVcard0 : V.card = 0 := by omega
    have hVempty : V = ∅ := Finset.card_eq_zero.mp hVcard0
    subst V
    have hX0 {m : ℕ} : cross_collisions (∅ : Finset (ArrVertex m k)) = 0 := by
      rw [cross_collisions_eq_sum]
      apply Finset.sum_eq_zero
      intro w _
      have hm : mult (∅ : Finset (ArrVertex m k)) w = 0 := by
        unfold mult
        simp [coord_boundary]
      simp [hm]
    refine ⟨∅, by simp [hR0], ?_, ?_⟩
    · rfl
    · rw [hX0, hX0]
  · have hRpos : 0 < R := Nat.pos_of_ne_zero hR0
    let U := usedSymbols V
    have hUle : U.card ≤ k * R := by
      rw [Nat.mul_comm]
      exact (usedSymbols_card_le V).trans (by rw [hcard])
    have hkm : k ≤ k * R := Nat.le_mul_of_pos_right k hRpos
    have hkR : 0 < k * R := Nat.mul_pos hk hRpos
    let e : U ≃ Fin U.card := Finset.equivFinOfCardEq rfl
    let f : Fin n → Fin (k * R) := fun a =>
      if ha : a ∈ U then Fin.castLE hUle (e ⟨a, ha⟩) else ⟨0, hkR⟩
    have hfU : Set.InjOn f (U : Set (Fin n)) := by
      intro a ha b hb hab
      have haU : a ∈ U := by simpa using ha
      have hbU : b ∈ U := by simpa using hb
      dsimp only [f] at hab
      simp only [haU, hbU, ↓reduceDIte] at hab
      have he : e ⟨a, haU⟩ = e ⟨b, hbU⟩ := Fin.castLE_injective hUle hab
      have := e.injective he
      exact congrArg Subtype.val this
    let W := V.image (mapVertex (k := k) f hfU hkm)
    refine ⟨W, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn]
      · exact hcard
      · intro a ha b hb hab
        exact mapVertex_injOn hfU hkm (symbolsIn_usedSymbols V a ha)
          (symbolsIn_usedSymbols V b hb) hab
    · exact sum_unique_roots_mapVertex hfU hkm V
        (fun v hv => symbolsIn_usedSymbols V v hv)
    · exact cross_collisions_mapVertex hfU hkm V
        (fun v hv => symbolsIn_usedSymbols V v hv)

end Arrangement

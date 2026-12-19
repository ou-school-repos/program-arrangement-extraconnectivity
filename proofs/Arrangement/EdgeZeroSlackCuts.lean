import Arrangement.EdgeZeroSlack

/-!
# Zero-slack edge connectivity of `A(n, k)`: the edge cuts

* `extraEdgeCut_card_ge` / `restrictedEdgeCut_card_ge`: lower bounds for undirected
  `h`-extra and `h`-restricted edge cuts.
* `fiberCliqueCut_spec`: a fiber clique `K_{h+1}` gives a matching cut.
* `zero_slack_edge_connectivity`: both connectivities equal `(h + 1) * (k * (n - k) - h)`.
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset Function

section EdgeCuts

variable {n k : ℕ}

/-- Adjacency in `A(n, k) - F` for an undirected edge-cut `F`. -/
def survivingAdj (F : Finset (Sym2 (ArrVertex n k))) (u v : ArrVertex n k) : Prop :=
  arr_adjacent u v ∧ s(u, v) ∉ F

open scoped Classical in
/-- Connected component of `x` in `A(n, k) - F`. -/
noncomputable def survivingComp (F : Finset (Sym2 (ArrVertex n k))) (x : ArrVertex n k) :
    Finset (ArrVertex n k) :=
  Finset.univ.filter fun y => Relation.ReflTransGen (survivingAdj F) x y

/-- `F` is an `h`-extra edge cut: disconnects `A(n, k)` and every component has size `≥ h + 1`. -/
def IsExtraEdgeCut (h : ℕ) (F : Finset (Sym2 (ArrVertex n k))) : Prop :=
  (∃ x y : ArrVertex n k, ¬ Relation.ReflTransGen (survivingAdj F) x y) ∧
  (∀ x : ArrVertex n k, h + 1 ≤ (survivingComp F x).card)

open scoped Classical in
/-- `F` is an `h`-restricted edge cut: disconnects `A(n, k)` and every vertex has surviving degree `≥ h`. -/
def IsRestrictedEdgeCut (h : ℕ) (F : Finset (Sym2 (ArrVertex n k))) : Prop :=
  (∃ x y : ArrVertex n k, ¬ Relation.ReflTransGen (survivingAdj F) x y) ∧
  (∀ x : ArrVertex n k, h ≤ (Finset.univ.filter (survivingAdj F x)).card)

lemma survivingAdj_symm (F : Finset (Sym2 (ArrVertex n k))) {u v : ArrVertex n k}
    (h : survivingAdj F u v) : survivingAdj F v u :=
  ⟨arr_adjacent_symm h.1, fun hm => h.2 (Sym2.eq_swap ▸ hm)⟩

lemma surviving_symm (F : Finset (Sym2 (ArrVertex n k))) {x y : ArrVertex n k}
    (h : Relation.ReflTransGen (survivingAdj F) x y) :
    Relation.ReflTransGen (survivingAdj F) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact .head (survivingAdj_symm F hab) ih

open scoped Classical in
/-- Every `h`-restricted edge cut is an `h`-extra edge cut. -/
theorem restricted_is_extra {h : ℕ} {F : Finset (Sym2 (ArrVertex n k))}
    (hF : IsRestrictedEdgeCut h F) : IsExtraEdgeCut h F := by
  refine ⟨hF.1, fun x => ?_⟩
  let N := Finset.univ.filter (survivingAdj F x)
  have hxN : x ∉ N := fun hx => arr_adjacent_irrefl x (Finset.mem_filter.mp hx).2.1
  have hsub : insert x N ⊆ survivingComp F x := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyN
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single (Finset.mem_filter.mp hyN).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hxN] at hcard
  have hdeg : h ≤ N.card := by convert hF.2 x
  omega

/-- Lower bound for every `h`-extra edge cut (`k ≥ 2`, `1 ≤ n - k`, `h ≤ n - k`). -/
theorem extraEdgeCut_card_ge {h : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ n - k) (hh : h ≤ n - k)
    {F : Finset (Sym2 (ArrVertex n k))} (hF : IsExtraEdgeCut h F) :
    (h + 1) * (k * (n - k) - h) ≤ F.card := by
  classical
  obtain ⟨⟨x, y, hxy⟩, hcomp⟩ := hF
  let C := survivingComp F x
  have hCy : survivingComp F y ⊆ Finset.univ \ C := by
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hx => hxy ?_⟩
    exact (Finset.mem_filter.mp hx).2.trans (surviving_symm F (Finset.mem_filter.mp hz).2)
  have hC_ge : h + 1 ≤ C.card := hcomp x
  have hCc_ge : h + 1 ≤ (Finset.univ \ C).card := (hcomp y).trans (Finset.card_le_card hCy)
  let S := if 2 * C.card ≤ Fintype.card (ArrVertex n k) then C else Finset.univ \ C
  have hS_lo : h + 1 ≤ S.card := by
    dsimp only [S]; split_ifs <;> assumption
  have hS_half : 2 * S.card ≤ Fintype.card (ArrVertex n k) := by
    dsimp only [S]
    split_ifs with hle
    · exact hle
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  have hbdry_le : (edgeBdry S).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun uv => s(uv.1, uv.2)) ?_ ?_
    · rintro ⟨u, v⟩ huv
      simp only [edgeBdry, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_sdiff, Finset.mem_univ, true_and] at huv ⊢
      by_contra hnotF
      have hsurv : survivingAdj F u v := ⟨huv.2, hnotF⟩
      dsimp only [S] at huv
      split_ifs at huv with hle
      · exact huv.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp huv.1.1).2.trans (.single hsurv)⟩)
      · have hvC : v ∈ C := by simpa using huv.1.2
        have huC : u ∉ C := (Finset.mem_sdiff.mp huv.1.1).2
        exact huC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hvC).2.trans (.single (survivingAdj_symm F hsurv))⟩)
    · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      rw [Finset.mem_coe] at h₁ h₂
      have hu₁ : u₁ ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1
      have hv₂ : v₂ ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hu₁ hv₂
  exact (edge_profile_lower_bound hk hm hh S hS_lo hS_half).trans hbdry_le

/-- Matching lower bound for every `h`-restricted edge cut. -/
theorem restrictedEdgeCut_card_ge {h : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ n - k) (hh : h ≤ n - k)
    {F : Finset (Sym2 (ArrVertex n k))} (hF : IsRestrictedEdgeCut h F) :
    (h + 1) * (k * (n - k) - h) ≤ F.card :=
  extraEdgeCut_card_ge hk hm hh (restricted_is_extra hF)

/-- Matching upper-bound witness: an `(h + 1)`-clique inside a single coordinate-0 fiber. -/
noncomputable def fiberClique (n k h : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ n - k) (_hh : h ≤ n - k) :
    Finset (ArrVertex n k) := by
  classical
  let p0 : Fin k := ⟨0, by omega⟩
  exact Finset.univ.filter fun w =>
    (∀ r : Fin k, r ≠ p0 → w.val r = ⟨r.val, by omega⟩) ∧
    (w.val p0 = ⟨0, by omega⟩ ∨ (k ≤ (w.val p0).val ∧ (w.val p0).val < k + h))

/-- The undirected edge boundary of `fiberClique`. -/
noncomputable def fiberCliqueCut (n k h : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ n - k) (hh : h ≤ n - k) :
    Finset (Sym2 (ArrVertex n k)) := by
  classical
  exact (edgeBdry (fiberClique n k h hk hm hh)).image fun uv => s(uv.1, uv.2)

open scoped Classical in
/-- Exact size and `h`-restricted cut validity of `fiberCliqueCut` (matching
upper bound for both `λ_h` and `λ^(h)` across all `0 ≤ h ≤ n - k`). -/
theorem fiberCliqueCut_spec (n k h : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ n - k) (hh : h ≤ n - k) :
    IsRestrictedEdgeCut h (fiberCliqueCut n k h hk hm hh) ∧
    (fiberCliqueCut n k h hk hm hh).card = (h + 1) * (k * (n - k) - h) := by
  let p0 : Fin k := ⟨0, by omega⟩
  set S := fiberClique n k h hk hm hh
  set F := fiberCliqueCut n k h hk hm hh
  have hS_card : S.card = h + 1 := by
    have hsyms : (Finset.univ.filter fun s : Fin n =>
        s = ⟨0, by omega⟩ ∨ (k ≤ s.val ∧ s.val < k + h)).card = h + 1 := by
      have hdisj : Disjoint ({⟨0, by omega⟩} : Finset (Fin n))
          (Finset.univ.filter fun s : Fin n => k ≤ s.val ∧ s.val < k + h) := by
        rw [Finset.disjoint_singleton_left]
        simp; omega
      have heq : (Finset.univ.filter fun s : Fin n =>
          s = ⟨0, by omega⟩ ∨ (k ≤ s.val ∧ s.val < k + h)) =
          {⟨0, by omega⟩} ∪ (Finset.univ.filter fun s : Fin n => k ≤ s.val ∧ s.val < k + h) := by
        ext s; simp
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
      have hrange : (Finset.univ.filter fun s : Fin n => k ≤ s.val ∧ s.val < k + h).card = h := by
        conv_rhs => rw [← Fintype.card_fin h, ← Finset.card_univ]
        refine (Finset.card_bij (fun (i : Fin h) _ => (⟨k + i.val, by omega⟩ : Fin n)) ?_ ?_ ?_).symm
        · intro i _; simp
        · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro s hs
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
          exact ⟨⟨s.val - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      rw [hrange]; omega
    rw [← hsyms]
    refine Finset.card_bij (fun w _ => w.val p0) ?_ ?_ ?_
    · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩
    · intro u hu v hv h0
      apply Subtype.ext; funext r
      by_cases hr : r = p0
      · subst hr; exact h0
      · exact (Finset.mem_filter.mp hu).2.1 r hr |>.trans ((Finset.mem_filter.mp hv).2.1 r hr).symm
    · intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      let f : Fin k → Fin n := fun r => if r = p0 then s else ⟨r.val, by omega⟩
      have hfinj : Injective f := fun a b hab => by
        by_cases ha : a = p0 <;> by_cases hb : b = p0
        · exact ha.trans hb.symm
        · simp only [f, ha, hb, ite_true, ite_false] at hab
          have : s.val = b.val := congrArg Fin.val hab
          have hb0 : 0 < b.val := by
            have hz : b.val ≠ 0 := fun hz => hb (Fin.ext (by simpa [p0] using hz))
            omega
          rcases hs' with rfl | ⟨h1, _⟩ <;> omega
        · simp only [f, ha, hb, ite_true, ite_false] at hab
          have : a.val = s.val := congrArg Fin.val hab
          have ha0 : 0 < a.val := by
            have hz : a.val ≠ 0 := fun hz => ha (Fin.ext (by simpa [p0] using hz))
            omega
          rcases hs' with rfl | ⟨h1, _⟩ <;> omega
        · simp only [f, ha, hb, ite_false] at hab
          apply Fin.ext
          exact congrArg (fun x : Fin n => x.val) hab
      refine ⟨⟨f, hfinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr => by simp [f, p0, hr],
        ?_⟩, ?_⟩
      · simpa [f, p0] using hs'
      · simp [f, p0]
  have hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → arr_adjacent u v := by
    intro u hu v hv hne
    have hrest : ∀ r : Fin k, r ≠ p0 → u.val r = v.val r := fun r hr =>
      (Finset.mem_filter.mp hu).2.1 r hr |>.trans ((Finset.mem_filter.mp hv).2.1 r hr).symm
    have h0 : u.val p0 ≠ v.val p0 := fun h0 => hne (by
      apply Subtype.ext; funext r; by_cases hr : r = p0
      · subst hr; exact h0
      · exact hrest r hr)
    exact adj_of_single_diff p0 h0 hrest
  have hF_card : F.card = (h + 1) * (k * (n - k) - h) := by
    have hinj : Set.InjOn (fun uv : ArrVertex n k × ArrVertex n k => s(uv.1, uv.2)) (edgeBdry S) := by
      rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      rw [Finset.mem_coe] at h₁ h₂
      have hu₁ : u₁ ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1
      have hv₂ : v₂ ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hu₁ hv₂
    have hFim : F.card = (edgeBdry S).card := by
      change ((edgeBdry S).image (fun uv => s(uv.1, uv.2))).card = _
      exact Finset.card_image_of_injOn hinj
    rw [hFim]
    have hsum : (edgeBdry S).card = ∑ u ∈ S, (nbrs u \ S).card := by
      have heq : edgeBdry S = (S.sigma fun u => nbrs u \ S).map
          ⟨fun x => (x.1, x.2), fun a b h => by cases a; cases b; cases h; rfl⟩ := by
        ext ⟨u, v⟩
        simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        simp only [Finset.mem_map]
        constructor
        · rintro ⟨⟨hu, hv⟩, hadj⟩
          refine ⟨(⟨u, v⟩ : Σ a : ArrVertex n k, ArrVertex n k), Finset.mem_sigma.mpr ⟨hu,
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hv⟩⟩, rfl⟩
        · rintro ⟨⟨a, b⟩, hab, heq⟩
          cases heq
          rcases Finset.mem_sigma.mp hab with ⟨ha, hb⟩
          exact ⟨⟨ha, (Finset.mem_sdiff.mp hb).2⟩, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2⟩
      rw [heq, Finset.card_map, Finset.card_sigma]
    rw [hsum]
    have hpt : ∀ u ∈ S, (nbrs u \ S).card = k * (n - k) - h := by
      intro u hu
      have hinter : nbrs u ∩ S = S.erase u := by
        ext v
        simp only [Finset.mem_inter, nbrs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨hadj, hv⟩
          exact ⟨fun h => arr_adjacent_irrefl u (h ▸ hadj), hv⟩
        · rintro ⟨hne, hv⟩
          exact ⟨hclique u hu v hv hne.symm, hv⟩
      have hsplit := Finset.card_sdiff_add_card_inter (nbrs u) S
      rw [hinter, Finset.card_erase_of_mem hu, hS_card, card_nbrs u] at hsplit
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hS_card]
    rfl
  refine ⟨⟨?_, ?_⟩, hF_card⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hV_gt : S.card < Fintype.card (ArrVertex n k) := by
      rw [hS_card, card_arrVertex]
      have := descFactorial_ge_top_two n k hk (by omega)
      have hn3 : 3 ≤ n := by omega
      have hnk : n - k + 1 ≤ n - 1 := by omega
      have hnprod : n - 1 < n * (n - 1) := by nlinarith
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega :
      0 < (Finset.univ \ S).card)
    refine ⟨x, y, fun hreach => (Finset.mem_sdiff.mp hy).2 ?_⟩
    clear hy
    induction hreach with
    | refl => exact hx
    | @tail u v _ huv ih =>
      by_contra hvS
      exact huv.2 (Finset.mem_image.mpr ⟨(u, v), by
        simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        exact ⟨⟨ih, hvS⟩, huv.1⟩, rfl⟩)
  · intro w
    by_cases hwS : w ∈ S
    · have hsub : S.erase w ⊆ Finset.univ.filter (survivingAdj F w) := by
        intro v hv
        obtain ⟨hne, hvS⟩ := Finset.mem_erase.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclique w hwS v hvS hne.symm, ?_⟩
        intro hmemF
        obtain ⟨⟨u₁, u₂⟩, huv, heq⟩ := Finset.mem_image.mp hmemF
        have hu₂ : u₂ ∉ S :=
          (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu₂ hvS
        · exact hu₂ hwS
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hwS, hS_card] at hcard
      omega
    · have hsub : nbrs w \ S ⊆ Finset.univ.filter (survivingAdj F w) := by
        intro v hv
        obtain ⟨hvn, hvS⟩ := Finset.mem_sdiff.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        refine ⟨(Finset.mem_filter.mp hvn).2, ?_⟩
        intro hmemF
        obtain ⟨⟨u₁, u₂⟩, huv, heq⟩ := Finset.mem_image.mp hmemF
        have hu₁ : u₁ ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwS hu₁
        · exact hvS hu₁
      have hcard_out := Finset.card_le_card hsub
      have hsplit := Finset.card_sdiff_add_card_inter (nbrs w) S
      rw [card_nbrs w] at hsplit
      have hkm : 2 * (n - k) ≤ k * (n - k) := Nat.mul_le_mul_right _ hk
      by_cases hL : ∀ r : Fin k, r ≠ p0 → w.val r = ⟨r.val, by omega⟩
      · have hlt : h < n - k := by
          by_contra hge
          have hhm : h = n - k := by omega
          apply hwS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, ?_⟩
          by_cases hw0 : (w.val p0).val = 0
          · exact Or.inl (Fin.ext hw0)
          · right
            refine ⟨?_, by have := (w.val p0).isLt; omega⟩
            by_contra hlt_k
            have hwval : (w.val p0).val < k := Nat.lt_of_not_ge hlt_k
            let r : Fin k := ⟨(w.val p0).val, hwval⟩
            have hr0 : r ≠ p0 := by
              intro h0
              have hz : r.val = 0 := congrArg Fin.val h0
              exact hw0 (by simpa [r, p0] using hz)
            exact hr0 (w.property ((hL r hr0).trans (Fin.ext rfl)))
        have hinter : (nbrs w ∩ S).card ≤ h + 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans_eq hS_card
        have hhm : h + 1 ≤ n - k := by omega
        have htwo : 2 * (h + 1) ≤ k * (n - k) := by nlinarith [hkm]
        have hdiff : h + 1 ≤ (nbrs w \ S).card := by omega
        exact (Nat.le_succ h).trans (hdiff.trans hcard_out)
      · rcases not_forall.mp hL with ⟨q, hq⟩
        rcases not_imp.mp hq with ⟨hq0, hwq⟩
        have hinter : (nbrs w ∩ S).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
          obtain ⟨hn₁, hS₁⟩ := Finset.mem_inter.mp hu₁
          obtain ⟨hn₂, hS₂⟩ := Finset.mem_inter.mp hu₂
          have hq₁ : w.val q ≠ u₁.val q := by
            rw [(Finset.mem_filter.mp hS₁).2.1 q hq0]; exact hwq
          have hq₂ : w.val q ≠ u₂.val q := by
            rw [(Finset.mem_filter.mp hS₂).2.1 q hq0]; exact hwq
          have h0₁ := agree_of_adj_of_ne (Finset.mem_filter.mp hn₁).2 hq₁ p0 (by simpa [p0] using hq0.symm)
          have h0₂ := agree_of_adj_of_ne (Finset.mem_filter.mp hn₂).2 hq₂ p0 (by simpa [p0] using hq0.symm)
          apply Subtype.ext; funext r
          by_cases hr : r = p0
          · subst hr; exact h0₁.symm.trans h0₂
          · exact ((Finset.mem_filter.mp hS₁).2.1 r hr).trans
              ((Finset.mem_filter.mp hS₂).2.1 r hr).symm
        have htwo : h + 1 ≤ k * (n - k) := by nlinarith [hkm, hm]
        have hdiff : h ≤ (nbrs w \ S).card := by omega
        exact hdiff.trans hcard_out

/-- **Zero-slack theorem**: `(h + 1) * (k * (n - k) - h)` is the least size of an `h`-extra
edge cut and of an `h`-restricted edge cut of `A(n, k)`, for `k ≥ 2`, `h ≤ n - k`. -/
theorem zero_slack_edge_connectivity (n k h : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ n - k)
    (hh : h ≤ n - k) :
    IsLeast {c | ∃ F : Finset (Sym2 (ArrVertex n k)), IsExtraEdgeCut h F ∧ F.card = c}
        ((h + 1) * (k * (n - k) - h)) ∧
    IsLeast {c | ∃ F : Finset (Sym2 (ArrVertex n k)), IsRestrictedEdgeCut h F ∧ F.card = c}
        ((h + 1) * (k * (n - k) - h)) := by
  obtain ⟨hr, hc⟩ := fiberCliqueCut_spec n k h hk hm hh
  refine ⟨⟨⟨_, restricted_is_extra hr, hc⟩, ?_⟩, ⟨⟨_, hr, hc⟩, ?_⟩⟩
  · rintro c ⟨F, hF, rfl⟩
    exact extraEdgeCut_card_ge hk hm hh hF
  · rintro c ⟨F, hF, rfl⟩
    exact restrictedEdgeCut_card_ge hk hm hh hF

end EdgeCuts

end Arrangement.EdgeConnectivity

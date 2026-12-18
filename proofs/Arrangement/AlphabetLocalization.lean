import Arrangement.ArrangementExtraconnectivity

/-!
# Alphabet localization

Cross-collisions only involve symbols already present in the set: a vertex
reached from `V` through two different coordinates uses only symbols occurring
in `V`. Hence embedding `A(n,k) ↪ A(n',k)` (`n ≤ n'`) leaves the defect and the
cross-collision count unchanged. This proves monotonicity of feasible defect-
collision data under alphabet enlargement. Proving stabilization for fixed
volume once `n ≥ k·R` additionally requires relabeling each set into a bounded
alphabet; that converse is proved separately in `AlphabetFreeze`.
-/

namespace Arrangement

variable {n n' k : ℕ}

/-- Embed an arrangement vertex into a larger alphabet. -/
def embedVertex (h : n ≤ n') (v : ArrVertex n k) : ArrVertex n' k :=
  ⟨fun r => Fin.castLE h (v.1 r), fun _ _ hab => v.2 (Fin.castLE_injective h hab)⟩

lemma embedVertex_injective (h : n ≤ n') :
    Function.Injective (embedVertex (k := k) h) := by
  intro v w hvw
  apply Subtype.ext
  funext r
  have := congrFun (congrArg Subtype.val hvw) r
  exact Fin.castLE_injective h this

lemma drop_pos_embed_iff (h : n ≤ n') (v w : ArrVertex n k) (p : Fin k) :
    drop_pos (embedVertex h v) p = drop_pos (embedVertex h w) p ↔
      drop_pos v p = drop_pos w p := by
  constructor
  · intro hd
    funext q
    have := congrFun hd q
    exact Fin.castLE_injective h this
  · intro hd
    funext q
    have := congrFun hd q
    simp only [drop_pos, embedVertex] at this ⊢
    rw [this]

/-- Multiplicity: number of coordinates through which `w` is reached from `V`. -/
def mult (V : Finset (ArrVertex n k)) (w : ArrVertex n k) : ℕ :=
  (Finset.univ.filter (fun p : Fin k => w ∈ coord_boundary V p)).card

lemma card_eq_sum_ind {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) :
    B.card = ∑ w, (if w ∈ B then 1 else 0) := by
  simp

lemma total_coord_edges_eq_sum_mult (V : Finset (ArrVertex n k)) :
    total_coord_edges V = ∑ w, mult V w := by
  unfold total_coord_edges mult
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  exact card_eq_sum_ind _

lemma external_neighbors_eq_sum_ind (V : Finset (ArrVertex n k)) :
    external_neighbors V = ∑ w, (if 1 ≤ mult V w then 1 else 0) := by
  rw [external_neighbors_eq_coord_union, ← Finset.card_filter]
  congr 1
  ext w
  simp [mult, Finset.mem_biUnion, Finset.one_le_card, Finset.filter_nonempty_iff]

/-- Cross-collisions as a sum of `(multiplicity − 1)` over vertices. -/
lemma cross_collisions_eq_sum (V : Finset (ArrVertex n k)) :
    cross_collisions V = ∑ w, (mult V w - 1) := by
  unfold cross_collisions
  rw [total_coord_edges_eq_sum_mult, external_neighbors_eq_sum_ind]
  rw [← Finset.sum_tsub_distrib]
  · apply Finset.sum_congr rfl
    intro w _
    split_ifs with h <;> omega
  · intro w _
    split_ifs with h <;> omega

/-- **Support lemma.** A vertex reached from `V` through two different
coordinates only uses symbols that occur in `V`. -/
lemma mult_ge_two_symbols (V : Finset (ArrVertex n k)) (w : ArrVertex n k)
    (hw : 2 ≤ mult V w) (r : Fin k) :
    ∃ v ∈ V, ∃ r' : Fin k, v.1 r' = w.1 r := by
  unfold mult at hw
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  obtain ⟨-, v, hv, hdv⟩ := hp
  obtain ⟨-, u, hu, hdu⟩ := hq
  by_cases hr : r = p
  · subst hr
    exact ⟨u, hu, r, (congrFun hdu ⟨r, hpq⟩).symm⟩
  · exact ⟨v, hv, r, (congrFun hdv ⟨r, hr⟩).symm⟩

lemma unique_roots_embed (h : n ≤ n') (V : Finset (ArrVertex n k)) (p : Fin k) :
    unique_roots p (V.image (embedVertex h)) = unique_roots p V := by
  unfold unique_roots
  rw [Finset.image_image]
  have hfun : (fun v => drop_pos (embedVertex h v) p) =
      (fun f : {x : Fin k // x ≠ p} → Fin n => fun q => Fin.castLE h (f q)) ∘
        (fun v => drop_pos v p) := rfl
  have hcomp : (fun v => drop_pos v p) ∘ embedVertex h =
      (fun v => drop_pos (embedVertex h v) p) := rfl
  show (V.image ((fun v => drop_pos v p) ∘ embedVertex h)).card = _
  rw [hcomp, hfun, ← Finset.image_image, Finset.card_image_of_injective]
  intro f g hfg
  funext q
  exact Fin.castLE_injective h (congrFun hfg q)

/-- Embedding into a larger alphabet leaves the total root count (hence the
defect) unchanged. -/
theorem sum_unique_roots_embed (h : n ≤ n') (V : Finset (ArrVertex n k)) :
    sum_unique_roots (V.image (embedVertex h)) = sum_unique_roots V := by
  unfold sum_unique_roots
  simp only [unique_roots_embed h V]

lemma mult_embed (h : n ≤ n') (V : Finset (ArrVertex n k)) (w : ArrVertex n k) :
    mult (V.image (embedVertex h)) (embedVertex h w) = mult V w := by
  unfold mult
  congr 1
  ext p
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  have hinj := embedVertex_injective (k := k) h
  constructor
  · rintro ⟨hw, v', ⟨v, hv, rfl⟩, hd⟩
    refine ⟨fun hmem => hw ⟨w, hmem, rfl⟩, v, hv, ?_⟩
    exact (drop_pos_embed_iff h w v p).1 hd
  · rintro ⟨hw, v, hv, hd⟩
    refine ⟨?_, embedVertex h v, ⟨v, hv, rfl⟩,
      (drop_pos_embed_iff h w v p).2 hd⟩
    rintro ⟨u, hu, hu'⟩
    exact hw (hinj hu' ▸ hu)

/-- A vertex outside the image of the embedding is reached through at most one
coordinate. -/
lemma mult_lt_two_of_not_range (h : n ≤ n') (V : Finset (ArrVertex n k))
    (w' : ArrVertex n' k) (hw' : ∀ w : ArrVertex n k, embedVertex h w ≠ w') :
    mult (V.image (embedVertex h)) w' < 2 := by
  by_contra hlt
  push Not at hlt
  have hsym : ∀ r : Fin k, (w'.1 r).val < n := by
    intro r
    obtain ⟨v', hv', r', hr'⟩ := mult_ge_two_symbols _ w' hlt r
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hv'
    rw [← hr']
    simp only [embedVertex, Fin.val_castLE]
    exact (v.1 r').isLt
  refine hw' ⟨fun r => ⟨(w'.1 r).val, hsym r⟩, ?_⟩ ?_
  · intro a b hab
    apply w'.2
    apply Fin.ext
    have h2 := congrArg (fun x : Fin n => x.val) hab
    exact h2
  · apply Subtype.ext
    funext r
    apply Fin.ext
    rfl

/-- **Alphabet localization.** Embedding a set into a larger alphabet leaves the
cross-collision count unchanged. Together with `sum_unique_roots_embed`, this
shows that the defect and collision count are preserved under the embedding.
It implies monotonicity of feasible defect-collision data in the alphabet size;
the converse needed for stabilization at `n ≥ k·R` is proved in
`AlphabetFreeze.exists_relabel_to_kR`. -/
theorem cross_collisions_embed (h : n ≤ n') (V : Finset (ArrVertex n k)) :
    cross_collisions (V.image (embedVertex h)) = cross_collisions V := by
  rw [cross_collisions_eq_sum, cross_collisions_eq_sum]
  have hinj := embedVertex_injective (k := k) h
  have hsub : (Finset.univ.image (embedVertex (k := k) h)) ⊆
      (Finset.univ : Finset (ArrVertex n' k)) :=
    Finset.subset_univ _
  have hzero : ∀ x ∈ (Finset.univ : Finset (ArrVertex n' k)),
      x ∉ Finset.univ.image (embedVertex h) →
        mult (V.image (embedVertex h)) x - 1 = 0 := by
    intro x _ hx
    have hlt := mult_lt_two_of_not_range h V x
      (fun w hw => hx (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩))
    omega
  calc ∑ w', (mult (V.image (embedVertex h)) w' - 1)
      = ∑ w' ∈ Finset.univ.image (embedVertex h),
          (mult (V.image (embedVertex h)) w' - 1) :=
        (Finset.sum_subset hsub hzero).symm
    _ = ∑ w, (mult (V.image (embedVertex h)) (embedVertex h w) - 1) :=
        Finset.sum_image (fun a _ b _ hab => hinj hab)
    _ = ∑ w, (mult V w - 1) :=
        Finset.sum_congr rfl (fun w _ => by rw [mult_embed])

end Arrangement

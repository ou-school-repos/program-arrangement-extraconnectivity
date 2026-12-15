import Arrangement.DefectCollisionHull
import Arrangement.PenaltyExact

/-!
# Induced edges, defect, and collisions

For an `R`-set `W ⊆ A(n,k)` let `a(W)` be the number of ordered adjacent pairs
inside `W` (so `a(W) = 2·e₁(W)`, twice the induced edge count).  Two facts:

* **Defect is dominated by induced edges.**  `2·D(W) ≤ a(W)`: vertices that agree
  off coordinate `p` are pairwise adjacent, and an adjacent pair differs in
  exactly one coordinate, so the coordinate fibers contribute disjointly.
* **Adjacent pairs never collide.**  The charging injection used for
  `X(W) ≤ R² − R` only ever produces witness pairs that differ at two
  coordinates, hence non-adjacent pairs, so `X(W) + a(W) ≤ R² − R`.

Together: `X(W) + 2·D(W) ≤ R² − R`, and the boundary lower bound
`|∂W| ≥ R·k·m − (m−1)·D − R(R−1)`.
-/

namespace Arrangement

open Finset

variable {n k : ℕ}

/-- Number of ordered adjacent pairs inside `W`.  By symmetry of adjacency this
is `2·e₁(W)`, twice the induced edge count (that parity step is not formalized;
all statements below are in ordered-pair form). -/
def adjOrdered (W : Finset (ArrVertex n k)) : ℕ :=
  (W.offDiag.filter (fun z => arr_adjacent z.1 z.2)).card

lemma arr_adjacent_ne {u v : ArrVertex n k} (h : arr_adjacent u v) : u ≠ v := by
  rintro rfl
  unfold arr_adjacent at h
  simp at h

lemma not_arr_adjacent_of_two_diff {u v : ArrVertex n k} {p q : Fin k}
    (hpq : p ≠ q) (hp : u.val p ≠ v.val p) (hq : u.val q ≠ v.val q) :
    ¬ arr_adjacent u v := by
  intro h
  unfold arr_adjacent at h
  have hsub : ({p, q} : Finset (Fin k)) ⊆
      Finset.univ.filter (fun r => u.val r ≠ v.val r) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr
    · rw [hr]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    · rw [hr]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
  have := Finset.card_le_card hsub
  rw [h, Finset.card_pair hpq] at this
  omega

/-- Agreement off coordinate `p` from equality of roots. -/
lemma eq_off_of_drop_eq {v w : ArrVertex n k} {p : Fin k}
    (h : drop_pos w p = drop_pos v p) (r : Fin k) (hr : r ≠ p) :
    w.val r = v.val r := by
  have hh := congrFun h ⟨r, hr⟩
  exact hh

/-- Distinct vertices with the same `p`-root are adjacent. -/
lemma arr_adjacent_of_drop_eq {v w : ArrVertex n k} {p : Fin k}
    (h : drop_pos w p = drop_pos v p) (hne : w ≠ v) : arr_adjacent v w := by
  unfold arr_adjacent
  rw [Finset.card_eq_one]
  have hdiff : w.val p ≠ v.val p := by
    intro hp
    apply hne
    apply Subtype.ext
    funext r
    by_cases hr : r = p
    · rw [hr]; exact hp
    · exact eq_off_of_drop_eq h r hr
  refine ⟨p, ?_⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hr
    by_contra hrp
    exact hr (eq_off_of_drop_eq h r hrp).symm
  · intro hr
    rw [hr]
    exact fun e => hdiff e.symm

/-! ### Part 1: `2·D ≤ a` -/

/-- Other vertices of `W` with the same `p`-root as `u`. -/
def rootPartners (W : Finset (ArrVertex n k)) (p : Fin k) (u : ArrVertex n k) :
    Finset (ArrVertex n k) :=
  W.filter (fun v => v ≠ u ∧ drop_pos v p = drop_pos u p)

lemma rootPartners_disjoint (W : Finset (ArrVertex n k)) (u : ArrVertex n k)
    {p q : Fin k} (hpq : p ≠ q) :
    Disjoint (rootPartners W p u) (rootPartners W q u) := by
  rw [Finset.disjoint_left]
  intro v hp hq
  simp only [rootPartners, Finset.mem_filter] at hp hq
  obtain ⟨-, hne, hdp⟩ := hp
  obtain ⟨-, -, hdq⟩ := hq
  apply hne
  apply Subtype.ext
  funext r
  by_cases hr : r = p
  · rw [hr]
    exact eq_off_of_drop_eq hdq p hpq
  · exact eq_off_of_drop_eq hdp r hr

lemma sum_rootPartners_le_adj (W : Finset (ArrVertex n k)) (u : ArrVertex n k) :
    ∑ p : Fin k, (rootPartners W p u).card ≤
      (W.filter (fun v => arr_adjacent u v)).card := by
  classical
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
    obtain ⟨p, hp⟩ := hv
    simp only [rootPartners, Finset.mem_filter] at hp
    exact Finset.mem_filter.mpr ⟨hp.1, arr_adjacent_of_drop_eq hp.2.2 hp.2.1⟩
  · intro p _ q _ hpq
    exact rootPartners_disjoint W u hpq

lemma adjOrdered_eq_sum (W : Finset (ArrVertex n k)) :
    adjOrdered W = ∑ u ∈ W, (W.filter (fun v => arr_adjacent u v)).card := by
  have h : W.offDiag.filter (fun z => arr_adjacent z.1 z.2) =
      (W ×ˢ W).filter (fun z => arr_adjacent z.1 z.2) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
    constructor
    · rintro ⟨⟨hu, hv, -⟩, ha⟩
      exact ⟨⟨hu, hv⟩, ha⟩
    · rintro ⟨⟨hu, hv⟩, ha⟩
      exact ⟨⟨hu, hv, arr_adjacent_ne ha⟩, ha⟩
  unfold adjOrdered
  rw [h, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.card_filter]

/-- Per-coordinate fiber count: `Σ_u |rootPartners| + 2·|π_p W| ≥ 2·|W|`. -/
lemma sum_rootPartners_ge (W : Finset (ArrVertex n k)) (p : Fin k) :
    2 * W.card ≤ ∑ u ∈ W, (rootPartners W p u).card + 2 * unique_roots p W := by
  classical
  set F : ({x : Fin k // x ≠ p} → Fin n) → ℕ :=
    fun r => (W.filter (fun v => drop_pos v p = r)).card with hF
  have hroot : ∀ u ∈ W, (rootPartners W p u).card + 1 = F (drop_pos u p) := by
    intro u hu
    have : rootPartners W p u = (W.filter (fun v => drop_pos v p = drop_pos u p)).erase u := by
      ext v
      simp only [rootPartners, Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [this]
    apply Finset.card_erase_add_one
    exact Finset.mem_filter.mpr ⟨hu, rfl⟩
  have h1 : ∑ u ∈ W, F (drop_pos u p) =
      ∑ u ∈ W, (rootPartners W p u).card + W.card := by
    rw [Finset.sum_congr rfl (fun u hu => (hroot u hu).symm), Finset.sum_add_distrib]
    simp
  have h2 : ∑ u ∈ W, F (drop_pos u p) =
      ∑ r ∈ W.image (fun v => drop_pos v p), F r * F r := by
    rw [Finset.sum_comp F (fun v => drop_pos v p)]
    apply Finset.sum_congr rfl
    intro r _
    rw [smul_eq_mul]
  have h3 : W.card = ∑ r ∈ W.image (fun v => drop_pos v p), F r :=
    Finset.card_eq_sum_card_image (fun v => drop_pos v p) W
  have key : ∀ t : ℕ, 3 * t ≤ t * t + 2 := by
    intro t
    rcases Nat.lt_or_ge t 3 with h | h
    · have h3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases h3 with rfl | rfl | rfl <;> omega
    · have := Nat.mul_le_mul_right t h
      omega
  have h4 : 3 * W.card ≤
      ∑ r ∈ W.image (fun v => drop_pos v p), F r * F r + 2 * unique_roots p W := by
    calc 3 * W.card = ∑ r ∈ W.image (fun v => drop_pos v p), 3 * F r := by
          rw [← Finset.mul_sum, ← h3]
      _ ≤ ∑ r ∈ W.image (fun v => drop_pos v p), (F r * F r + 2) :=
          Finset.sum_le_sum (fun r _ => key (F r))
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          unfold unique_roots
          omega
  omega

theorem two_mul_defect_le_adjOrdered (W : Finset (ArrVertex n k)) (R : ℕ)
    (hR : W.card = R) : 2 * DefectVal R W ≤ adjOrdered W := by
  have hsum : sum_unique_roots W = ∑ p : Fin k, unique_roots p W := by
    simp [sum_unique_roots, Finset.sum]
  have hle := sum_unique_roots_le_rk R W hR
  have hp : ∀ p ∈ (Finset.univ : Finset (Fin k)),
      2 * R ≤ ∑ u ∈ W, (rootPartners W p u).card + 2 * unique_roots p W := by
    intro p _
    have := sum_rootPartners_ge W p
    omega
  have hsumle : ∑ _p : Fin k, 2 * R ≤
      ∑ p : Fin k, (∑ u ∈ W, (rootPartners W p u).card + 2 * unique_roots p W) :=
    Finset.sum_le_sum hp
  have e1 : ∑ _p : Fin k, 2 * R = 2 * (R * k) := by
    simp [Finset.sum_const]
    ring
  have e2 : ∑ p : Fin k, (∑ u ∈ W, (rootPartners W p u).card + 2 * unique_roots p W) =
      ∑ p : Fin k, ∑ u ∈ W, (rootPartners W p u).card +
        2 * ∑ p : Fin k, unique_roots p W := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hcomm : ∑ p : Fin k, ∑ u ∈ W, (rootPartners W p u).card =
      ∑ u ∈ W, ∑ p : Fin k, (rootPartners W p u).card := Finset.sum_comm
  have hadj : ∑ u ∈ W, ∑ p : Fin k, (rootPartners W p u).card ≤ adjOrdered W := by
    rw [adjOrdered_eq_sum]
    exact Finset.sum_le_sum (fun u _ => sum_rootPartners_le_adj W u)
  unfold DefectVal
  rw [hsum] at hle ⊢
  omega

/-! ### Part 2: adjacent pairs never collide -/

/-- The charging injection of `tagged_coordinate_overlaps_card_le`, with its
target restricted to **non-adjacent** ordered pairs: every witness pair of a
two-coordinate overlap differs at both coordinates. -/
lemma tagged_overlaps_card_le_nonadj (V : Finset (ArrVertex n k)) :
    (tagged_coordinate_overlaps V).card ≤
      2 * (V.offDiag.filter (fun z => ¬ arr_adjacent z.1 z.2)).card := by
  classical
  let target := (V.offDiag.filter (fun z => ¬ arr_adjacent z.1 z.2)) ×ˢ
    (Finset.univ : Finset Bool)
  let charge : {x // x ∈ tagged_coordinate_overlaps V} →
      (ArrVertex n k × ArrVertex n k) × Bool := fun x =>
    let p := x.1.1
    let q := x.1.2.1
    let w := x.1.2.2
    let hx := (mem_tagged_coordinate_overlaps V p q w).mp x.2
    (overlap_witness_pair V p q hx.1 w hx.2, decide (p < q))
  have hmaps : ∀ x ∈ (tagged_coordinate_overlaps V).attach, charge x ∈ target := by
    intro x _
    let p := x.1.1
    let q := x.1.2.1
    let w := x.1.2.2
    have htag := (mem_tagged_coordinate_overlaps V p q w).mp x.2
    have hz := overlap_witness_pair_spec V p q htag.1 w htag.2
    have hd := coord_overlap_witness_differs_at_both V htag.1 htag.2
      hz.1 hz.2.1 hz.2.2.2.1 hz.2.2.2.2.1
    have hna := not_arr_adjacent_of_two_diff htag.1 hd.1 hd.2
    change charge x ∈ target
    simp only [charge, target, Finset.mem_product, Finset.mem_filter,
      Finset.mem_offDiag, Finset.mem_univ, and_true]
    exact ⟨⟨hz.1, hz.2.1, hz.2.2.1⟩, hna⟩
  have hinj : Set.InjOn charge ↑((tagged_coordinate_overlaps V).attach) := by
    intro x _ y _ hxy
    rcases x with ⟨⟨p, ⟨q, w⟩⟩, htagx_raw⟩
    rcases y with ⟨⟨p', ⟨q', w'⟩⟩, htagy_raw⟩
    have htagx := (mem_tagged_coordinate_overlaps V p q w).mp htagx_raw
    have htagy := (mem_tagged_coordinate_overlaps V p' q' w').mp htagy_raw
    let zx := overlap_witness_pair V p q htagx.1 w htagx.2
    let zy := overlap_witness_pair V p' q' htagy.1 w' htagy.2
    have hsx := overlap_witness_pair_spec V p q htagx.1 w htagx.2
    have hsy := overlap_witness_pair_spec V p' q' htagy.1 w' htagy.2
    change (zx, decide (p < q)) = (zy, decide (p' < q')) at hxy
    have hpair : zx = zy := (Prod.mk.inj hxy).1
    have horientation : decide (p < q) = decide (p' < q') := (Prod.mk.inj hxy).2
    have hsy' := hsy
    have hpair' := hpair
    dsimp [zx, zy] at hpair'
    rw [← hpair'] at hsy'
    have hdiff := coord_overlap_witness_differs_at_both V htagx.1 htagx.2
      hsx.1 hsx.2.1 hsx.2.2.2.1 hsx.2.2.2.2.1
    have hcoords := diff_pair_eq_or_swap htagx.1 hdiff.1 hdiff.2 hsy'.2.2.2.2.2
    rcases hcoords with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hsy_p := hsy'.2.2.2.1
      have hsy_q := hsy'.2.2.2.2.1
      rw [← hp] at hsy_p
      rw [← hq] at hsy_q
      have hw := coord_overlap_vertex_unique htagx.1
        hsx.2.2.2.1 hsx.2.2.2.2.1 hsy_p hsy_q
      apply Subtype.ext
      apply Sigma.ext hp
      cases hp.symm
      cases hq.symm
      cases hw
      rfl
    · have hbit : decide (p < q) = decide (q < p) := by
        simpa [hp, hq] using horientation
      rcases lt_trichotomy p q with hpq | hpq | hpq
      · have hnot : ¬ q < p := not_lt_of_ge (le_of_lt hpq)
        simp [hpq, hnot] at hbit
      · exact False.elim (htagx.1 hpq)
      · have hnot : ¬ p < q := not_lt_of_ge (le_of_lt hpq)
        simp [hpq, hnot] at hbit
  have hcard := Finset.card_le_card_of_injOn charge hmaps hinj
  calc
    (tagged_coordinate_overlaps V).card =
        ((tagged_coordinate_overlaps V).attach).card := by simp
    _ ≤ target.card := hcard
    _ = 2 * (V.offDiag.filter (fun z => ¬ arr_adjacent z.1 z.2)).card := by
      simp [target, Finset.card_product, Nat.mul_comm]

/-- **Adjacent pairs never collide.**  `X(V) + a(V) ≤ R² − R`, i.e.
`X(V) ≤ R(R−1) − 2·e₁(V)`. -/
theorem cross_collisions_add_adjOrdered_le (V : Finset (ArrVertex n k)) :
    cross_collisions V + adjOrdered V ≤ V.card * V.card - V.card := by
  classical
  have hhalf : 2 * cross_collisions V ≤ coordinate_ordered_overlap V := by
    unfold cross_collisions total_coord_edges coordinate_ordered_overlap
    rw [external_neighbors_eq_coord_union V]
    exact card_biUnion_excess_two_le_ordered_overlap
      (Finset.univ : Finset (Fin k)) (fun p => coord_boundary V p)
  have hov := tagged_overlaps_card_le_nonadj V
  rw [tagged_coordinate_overlaps_card] at hov
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := V.offDiag) (fun z : ArrVertex n k × ArrVertex n k => arr_adjacent z.1 z.2)
  have hoff := Finset.offDiag_card V
  unfold adjOrdered
  omega

/-- **Defect and collisions share the quadratic budget.**
`X(V) + 2·D(V) ≤ R² − R`. -/
theorem cross_collisions_add_two_mul_defect_le (V : Finset (ArrVertex n k)) (R : ℕ)
    (hV : V.card = R) :
    cross_collisions V + 2 * DefectVal R V ≤ R * R - R := by
  have h1 := cross_collisions_add_adjOrdered_le V
  have h2 := two_mul_defect_le_adjOrdered V R hV
  rw [hV] at h1
  omega

/-- **Boundary lower bound with a defect-dependent quadratic error.**
`R·k·m ≤ |∂V| + (m−1)·D(V) + (R² − R)` for every `R`-set in `A(n,k)`. -/
theorem boundary_lower_of_edge_collision (V : Finset (ArrVertex n k)) (R : ℕ)
    (hV : V.card = R) (hnk : k ≤ n) :
    R * k * (n - k) ≤
      external_neighbors V + (n - k - 1) * DefectVal R V + (R * R - R) := by
  have hid := boundary_identity V hnk
  have hle := sum_unique_roots_le_rk R V hV
  have hX := cross_collisions_add_two_mul_defect_le V R hV
  rw [hV] at hid
  unfold DefectVal at hX ⊢
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hle
  have hDe : R * k - sum_unique_roots V = D := by omega
  rw [hDe] at hX ⊢
  obtain ⟨m, hm⟩ : ∃ m, n - k = m := ⟨_, rfl⟩
  rw [hm] at hid ⊢
  rcases m with _ | m'
  · simp
  · have hN : cross_collisions V + 2 * D ≤ R * R - R := hX
    have hm1 : m' + 1 - 1 = m' := by omega
    rw [hm1]
    obtain ⟨N, hNe⟩ : ∃ N, N = R * R - R := ⟨_, rfl⟩
    rw [← hNe] at hN ⊢
    obtain ⟨T, hT⟩ : ∃ T, T = R * k := ⟨_, rfl⟩
    rw [← hT] at hD hid ⊢
    obtain ⟨U, hU⟩ : ∃ U, U = sum_unique_roots V := ⟨_, rfl⟩
    rw [← hU] at hD hid
    subst hD
    nlinarith [hid, hN]

end Arrangement

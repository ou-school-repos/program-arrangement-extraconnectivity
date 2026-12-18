import Arrangement.LevRudnevDeficit

/-!
# The slope threshold is linear in `R` for every fixed `K`

`I_{pq}(W) ≤ 4|W| + (U(W) - σ_K(|W|))²`, by slicing down to two coordinates:
slice deficits add up to at most the deficit of the whole set.  Hence
`2 X(W) ≤ K(K-1)(4|W| + Δ²)` and `μ*(K,R) ≤ (K(K-1)(4R + cube K R) + 1)/2`.
Together with `slope_lower_bound` this gives `μ*(K,R) = Θ_K(R)`.
-/

namespace Arrangement

open Finset Classical

/-- External vertices reached through both coordinate `p` and coordinate `q`. -/
noncomputable def overlapPQ {n k : ℕ} (W : Finset (ArrVertex n k)) (p q : Fin k) : ℕ :=
  (coord_boundary W p ∩ coord_boundary W q).card

lemma sigma_two_sq_le (r : ℕ) : sigma 2 r ^ 2 ≤ 9 * r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [sigma_zero]
  set t := Nat.sqrt (4 * r) with ht
  have h1 : t * t ≤ 4 * r := Nat.sqrt_le _
  have h2 : 4 * r < (t + 1) * (t + 1) := Nat.lt_succ_sqrt _
  have h3 : sigma 2 r ≤ t + 1 := sigma2_le r (t + 1) (by nlinarith)
  have h4 : t ≤ 2 * r := by nlinarith
  calc sigma 2 r ^ 2 ≤ (t + 1) ^ 2 := Nat.pow_le_pow_left h3 2
    _ ≤ 9 * r := by nlinarith

/-- The two-coordinate base case. -/
lemma overlap_two {n : ℕ} (W : Finset (ArrVertex n 2)) :
    overlapPQ W 0 1 ≤ 4 * W.card + (sum_unique_roots W - sigma 2 W.card) ^ 2 := by
  have hI := overlap_add_card_le W (p := (0 : Fin 2)) (q := 1) (by decide)
  have hU : sum_unique_roots W = unique_roots 0 W + unique_roots 1 W := by
    show (∑ p : Fin 2, unique_roots p W) = _
    rw [Fin.sum_univ_two]
  have hs := sigma_le_sum_unique_roots W
  have h9 := sigma_two_sq_le W.card
  obtain ⟨δ, hδ⟩ : ∃ δ, sum_unique_roots W = sigma 2 W.card + δ :=
    ⟨sum_unique_roots W - sigma 2 W.card, by omega⟩
  rw [hδ, Nat.add_sub_cancel_left]
  unfold overlapPQ
  set a := unique_roots 0 W
  set b := unique_roots 1 W
  set c := sigma 2 W.card
  have hab : a + b = c + δ := by omega
  have h4ab : 4 * (a * b) ≤ (c + δ) ^ 2 := by
    rw [← hab]
    have := two_mul_le_add_sq (a : ℤ) b
    have h : (4 : ℤ) * (a * b) ≤ ((a : ℤ) + b) ^ 2 := by nlinarith
    exact_mod_cast h
  have hcd : (c + δ) ^ 2 ≤ 2 * c ^ 2 + 2 * δ ^ 2 := by
    have h : ((c : ℤ) + δ) ^ 2 ≤ 2 * (c : ℤ) ^ 2 + 2 * (δ : ℤ) ^ 2 := by
      nlinarith [sq_nonneg ((c : ℤ) - δ)]
    exact_mod_cast h
  omega

/-- Overlaps of two non-last coordinates split over the last-coordinate slices. -/
lemma overlap_le_sum_slices {n k : ℕ} (W : Finset (ArrVertex n (k + 1))) (p q : Fin k)
    (_hpq : p ≠ q) :
    overlapPQ W p.castSucc q.castSucc ≤ ∑ s : Fin n, overlapPQ (sliceAt W s) p q := by
  have key : ∀ (r : Fin k) (w v : ArrVertex n (k + 1)),
      drop_pos w r.castSucc = drop_pos v r.castSucc →
      lastSym w = lastSym v ∧ drop_pos (projLast w) r = drop_pos (projLast v) r := by
    intro r w v h
    refine ⟨congrFun h ⟨Fin.last k, (Fin.castSucc_lt_last r).ne'⟩, funext fun x => ?_⟩
    exact congrFun h ⟨x.1.castSucc, fun e => x.2 (Fin.castSucc_injective _ e)⟩
  unfold overlapPQ
  calc (coord_boundary W p.castSucc ∩ coord_boundary W q.castSucc).card
      ≤ (Finset.univ.sigma
          (fun s : Fin n => coord_boundary (sliceAt W s) p ∩ coord_boundary (sliceAt W s) q)).card := by
        refine Finset.card_le_card_of_injOn (fun w => ⟨lastSym w, projLast w⟩) ?_ ?_
        · intro w hw
          simp only [coord_boundary, Finset.coe_inter, Set.mem_inter_iff, Finset.coe_filter,
            Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
          obtain ⟨⟨hwW, v, hv, hd⟩, ⟨_, v', hv', hd'⟩⟩ := hw
          have hav : ∀ i, (projLast w).1 i ≠ lastSym w := by
            intro i h
            exact (Fin.castSucc_lt_last i).ne (w.2 h)
          have hnot : projLast w ∉ sliceAt W (lastSym w) := by
            intro h
            rw [mem_sliceAt] at h
            obtain ⟨u, hu, hl, hpu⟩ := h
            apply hwW
            have : u = w := by
              have h1 := appendLast_projLast u
              have h2 := appendLast_projLast w
              apply Subtype.ext
              funext i
              induction i using Fin.lastCases with
              | last => exact hl
              | cast i => exact congrFun (congrArg Subtype.val hpu) i
            exact this ▸ hu
          have mk : ∀ (r : Fin k) (u : ArrVertex n (k + 1)), u ∈ W →
              drop_pos w r.castSucc = drop_pos u r.castSucc →
              projLast w ∈ coord_boundary (sliceAt W (lastSym w)) r := by
            intro r u hu h
            obtain ⟨hl, hd⟩ := key r w u h
            simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hnot, projLast u, mem_sliceAt.mpr ⟨u, hu, hl.symm, rfl⟩, hd⟩
          simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ,
            true_and, Finset.mem_coe, Finset.mem_inter]
          exact ⟨mk p v hv hd, mk q v' hv' hd'⟩
        · intro a _ b _ h
          simp only [Sigma.mk.injEq, heq_eq_eq] at h
          apply Subtype.ext
          funext i
          induction i using Fin.lastCases with
          | last => exact h.1
          | cast i => exact congrFun (congrArg Subtype.val h.2) i
    _ = _ := Finset.card_sigma _ _

lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq (∑ i ∈ s, f i), Finset.sum_mul]
  refine Finset.sum_le_sum (fun i hi => ?_)
  rw [sq]
  exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)

/-- The first two coordinates, in every dimension. -/
theorem overlap_first_two {n : ℕ} : ∀ (k : ℕ) (W : Finset (ArrVertex n (k + 2))),
    overlapPQ W 0 1 ≤ 4 * W.card + (sum_unique_roots W - sigma (k + 2) W.card) ^ 2 := by
  intro k
  induction k with
  | zero => intro W; exact overlap_two W
  | succ k ih =>
    intro W
    rcases W.eq_empty_or_nonempty with h0 | ⟨v0, hv0⟩
    · subst h0; simp [overlapPQ, coord_boundary]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨lastSym v0, Finset.mem_univ _⟩
    obtain ⟨s0, _, hs0⟩ := Finset.exists_max_image Finset.univ
      (fun s => (sliceAt W s).card) hne
    have hmax : ∀ s, (sliceAt W s).card ≤ (sliceAt W s0).card :=
      fun s => hs0 s (Finset.mem_univ _)
    have hsplit := overlap_le_sum_slices (k := k + 2) W 0 1 (by
      intro h; exact absurd (congrArg Fin.val h) (by simp))
    have h01 : ((0 : Fin (k + 2)).castSucc = (0 : Fin (k + 3))) ∧
        ((1 : Fin (k + 2)).castSucc = (1 : Fin (k + 3))) := ⟨rfl, rfl⟩
    rw [h01.1, h01.2] at hsplit
    have hdec := sigma_deficit_decomposition W s0 hmax
    set δ : Fin n → ℕ :=
      fun s => sum_unique_roots (sliceAt W s) - sigma (k + 2) (sliceAt W s).card with hδ
    have hsumδ : ∑ s, δ s ≤ sum_unique_roots W - sigma (k + 3) W.card := by
      rw [hdec]; exact Nat.le_add_left _ _
    calc overlapPQ W 0 1 ≤ ∑ s : Fin n, overlapPQ (sliceAt W s) 0 1 := hsplit
      _ ≤ ∑ s : Fin n, (4 * (sliceAt W s).card + δ s ^ 2) :=
          Finset.sum_le_sum (fun s _ => ih (sliceAt W s))
      _ = 4 * W.card + ∑ s, δ s ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_card_sliceAt]
      _ ≤ 4 * W.card + (sum_unique_roots W - sigma (k + 3) W.card) ^ 2 :=
          Nat.add_le_add_left
            (le_trans (sum_sq_le_sq_sum _ _) (Nat.pow_le_pow_left hsumδ 2)) _

/-! ### Permuting coordinates -/

/-- Reindex the coordinates of an arrangement word. -/
def permEmb {n k : ℕ} (e : Fin k ≃ Fin k) : ArrVertex n k ↪ ArrVertex n k :=
  ⟨fun v => ⟨fun i => v.1 (e i), v.2.comp e.injective⟩, by
    intro u v h
    apply Subtype.ext; funext i
    have := congrFun (congrArg Subtype.val h) (e.symm i)
    simpa using this⟩

lemma permEmb_surj {n k : ℕ} (e : Fin k ≃ Fin k) (w : ArrVertex n k) :
    permEmb e (permEmb e.symm w) = w := by
  apply Subtype.ext; funext i
  show w.1 (e.symm (e i)) = w.1 i
  rw [e.symm_apply_apply]

lemma drop_perm_iff {n k : ℕ} (e : Fin k ≃ Fin k) (p : Fin k) (u v : ArrVertex n k) :
    drop_pos (permEmb e u) p = drop_pos (permEmb e v) p ↔
      drop_pos u (e p) = drop_pos v (e p) := by
  constructor
  · intro h; funext x
    have := congrFun h ⟨e.symm x.1, fun hx => x.2 (e.symm_apply_eq.mp hx)⟩
    change u.1 (e (e.symm x.1)) = v.1 (e (e.symm x.1)) at this
    rwa [e.apply_symm_apply] at this
  · intro h; funext x
    exact congrFun h ⟨e x.1, fun hx => x.2 (e.injective hx)⟩

lemma coord_boundary_perm {n k : ℕ} (e : Fin k ≃ Fin k) (W : Finset (ArrVertex n k))
    (p : Fin k) :
    coord_boundary (W.map (permEmb e)) p = (coord_boundary W (e p)).map (permEmb e) := by
  ext w
  obtain ⟨w', rfl⟩ : ∃ w', permEmb e w' = w := ⟨_, permEmb_surj e w⟩
  rw [Finset.mem_map' (permEmb e)]
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map' (permEmb e)]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨u, hu, (drop_perm_iff e p _ _).mp h⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨permEmb e u, Finset.mem_map_of_mem _ hu, (drop_perm_iff e p _ _).mpr h⟩

lemma unique_roots_perm {n k : ℕ} (e : Fin k ≃ Fin k) (W : Finset (ArrVertex n k))
    (p : Fin k) : unique_roots p (W.map (permEmb e)) = unique_roots (e p) W := by
  let r : {x : Fin k // x ≠ p} ≃ {x : Fin k // x ≠ e p} :=
    e.subtypeEquiv (fun a => by simp)
  have himg : (W.map (permEmb e)).image (fun v => drop_pos v p) =
      (W.image (fun v => drop_pos v (e p))).image (fun φ => φ ∘ r) := by
    rw [Finset.map_eq_image, Finset.image_image, Finset.image_image]
    rfl
  unfold unique_roots
  rw [himg, Finset.card_image_of_injective]
  intro f g h
  funext x
  simpa using congrFun h (r.symm x)

lemma sum_unique_roots_perm {n k : ℕ} (e : Fin k ≃ Fin k) (W : Finset (ArrVertex n k)) :
    sum_unique_roots (W.map (permEmb e)) = sum_unique_roots W := by
  show (∑ p, unique_roots p (W.map (permEmb e))) = ∑ p, unique_roots p W
  simp_rw [unique_roots_perm]
  exact Equiv.sum_comp e (fun p => unique_roots p W)

/-- **Small-deficit overlap bound**, for every pair of coordinates. -/
theorem overlap_le {n k : ℕ} (W : Finset (ArrVertex n k)) {p q : Fin k} (hpq : p ≠ q) :
    overlapPQ W p q ≤ 4 * W.card + (sum_unique_roots W - sigma k W.card) ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := by
    refine ⟨k - 2, ?_⟩
    have h1 := p.isLt
    have h2 := q.isLt
    have h3 : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    omega
  have h01 : (0 : Fin (j + 2)) ≠ 1 := by
    intro h; exact absurd (congrArg Fin.val h) (by simp)
  set f : Fin (j + 2) ≃ Fin (j + 2) := Equiv.swap 0 p with hf
  set e : Fin (j + 2) ≃ Fin (j + 2) := f.trans (Equiv.swap (f 1) q) with he
  have hf0 : f 0 = p := Equiv.swap_apply_left _ _
  have he1 : e 1 = q := by simp [he]
  have he0 : e 0 = p := by
    have : p ≠ f 1 := by
      rw [← hf0]; exact fun h => h01 (f.injective h)
    simp only [he, Equiv.trans_apply, hf0]
    exact Equiv.swap_apply_of_ne_of_ne this hpq
  have h := overlap_first_two j (W.map (permEmb e))
  rw [Finset.card_map, sum_unique_roots_perm] at h
  have : overlapPQ (W.map (permEmb e)) 0 1 = overlapPQ W p q := by
    unfold overlapPQ
    rw [coord_boundary_perm, coord_boundary_perm, ← Finset.map_inter, Finset.card_map,
      he0, he1]
  rwa [this] at h

/-- `2 X ≤ K(K-1)(4R + Δ²)` for every set. -/
theorem two_mul_cross_collisions_le_deficit {n k : ℕ} (W : Finset (ArrVertex n k)) :
    2 * cross_collisions W ≤
      (k * k - k) * (4 * W.card + (sum_unique_roots W - sigma k W.card) ^ 2) := by
  refine (two_mul_cross_collisions_le_overlaps W).trans ?_
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin k)).offDiag
    (fun x => (coord_boundary W x.1 ∩ coord_boundary W x.2).card)
    (4 * W.card + (sum_unique_roots W - sigma k W.card) ^ 2)
    (fun x hx => overlap_le W (Finset.mem_offDiag.mp hx).2.2)
  simpa [Finset.offDiag_card, smul_eq_mul] using h

/-- **The slope threshold is linear in `R` for fixed `K`.** -/
theorem slope_linear_upper_bound {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    slopeThreshold K R ≤ ((K * K - K) * (4 * R + cube K R) + 1) / 2 := by
  apply slopeThreshold_min
  intro d _ hlt
  rw [maxRealizedDefect_eq_cube hK hR] at hlt ⊢
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, cube K R = d + Δ := ⟨cube K R - d, by omega⟩
  have e2 : cube K R - d = Δ := by omega
  rw [e2]
  set μ := ((K * K - K) * (4 * R + cube K R) + 1) / 2 with hμ
  have hC : collisionMax K R d ≤ μ * Δ := by
    unfold collisionMax
    apply Finset.sup_le
    intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    obtain ⟨hc, hd⟩ := hW
    have hX := two_mul_cross_collisions_le_deficit W
    have hsur : sum_unique_roots W - sigma K W.card = Δ := by
      have h1 := sum_unique_roots_le W
      have h2 := sigma_le_mul K R
      have e : K * R = R * K := Nat.mul_comm _ _
      rw [hc] at h1 ⊢
      unfold DefectVal at hd
      unfold cube at hΔ
      omega
    rw [hsur, hc] at hX
    have h3 : 4 * R + Δ ^ 2 ≤ Δ * (4 * R + cube K R) := by
      have a1 : 4 * R ≤ Δ * (4 * R) := Nat.le_mul_of_pos_left _ (by omega)
      have a2 : Δ * Δ ≤ Δ * cube K R := Nat.mul_le_mul_left _ (by omega)
      rw [sq, Nat.mul_add]; omega
    have h4 : (K * K - K) * (4 * R + cube K R) ≤ 2 * μ := by omega
    have : 2 * cross_collisions W ≤ 2 * (μ * Δ) := by
      calc 2 * cross_collisions W ≤ (K * K - K) * (4 * R + Δ ^ 2) := hX
        _ ≤ (K * K - K) * (Δ * (4 * R + cube K R)) := Nat.mul_le_mul_left _ h3
        _ = Δ * ((K * K - K) * (4 * R + cube K R)) := by ring
        _ ≤ Δ * (2 * μ) := Nat.mul_le_mul_left _ h4
        _ = 2 * (μ * Δ) := by ring
    omega
  omega

end Arrangement

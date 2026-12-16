import Arrangement.LevRudnevSlopeSharp
import Arrangement.ProfileBridge

/-!
# Punctured semi-cubes

For `M = (s+1)^i s^(K-i)` and `d < s`:

* `σ_K(M-d) = σ_K(M)` (`sigma_semicube_sub`);
* `C_max(K, M-d) ≥ (K-1) d` at maximum defect (`collisionMax_semicube_lower`).
-/

namespace Arrangement

open Finset Classical

/-- `σ` is constant on the last `s` volumes below a semi-cube. -/
theorem sigma_semicube_sub : ∀ (n s i d : ℕ), i < n + 1 → d < s →
    sigma (n + 1) (chainSize (n + 1) ((n + 1) * s + i) - d) =
      bsig (n + 1) ((n + 1) * s + i) := by
  intro n
  induction n with
  | zero =>
    intro s i d hi hd
    obtain rfl : i = 0 := by omega
    rw [chainSize_eq (by omega) hi, bsig_eq (by omega) hi]
    have e : (s + 1) ^ 0 * s ^ (0 + 1 - 0) = s := by simp
    rw [e]
    simp [sigma, boxSigma, show s - d ≠ 0 by omega]
  | succ n ih =>
    intro s i d hi hd
    have hN : 0 < n + 2 := by omega
    have hN1 : 0 < n + 1 := by omega
    have htn : n + 2 ≤ (n + 2) * s + i :=
      le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < s)) (Nat.le_add_right _ _)
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [Nat.sub_zero, sigma_closed hN htn]
    have hs2 : 2 ≤ s := by omega
    have ht3 : n + 3 ≤ (n + 2) * s + i := by
      have := Nat.mul_le_mul_left (n + 2) hs2
      omega
    have hj : i - 1 < n + 1 := by omega
    set t := (n + 2) * s + i with ht
    set t' := (n + 1) * s + (i - 1) with ht'
    have hF : chainSize (n + 2) t =
        chainSize (n + 2) (t - 1) + chainSize (n + 1) t' := by
      rcases i with _ | j
      · obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
        have e : t - 1 = (n + 2) * u + (n + 1) := by
          rw [ht, Nat.mul_add]; omega
        rw [e, ht, ht', chainSize_eq hN hi, chainSize_eq hN (show n + 1 < n + 2 by omega),
          chainSize_eq hN1 (by omega : 0 - 1 < n + 1)]
        have a1 : n + 2 - 0 = n + 2 := rfl
        have a2 : n + 2 - (n + 1) = 1 := by omega
        have a3 : n + 1 - (0 - 1) = n + 1 := by omega
        have a4 : 0 - 1 = 0 := rfl
        rw [a1, a2, a3, a4]; simp only [pow_zero, one_mul, pow_one]
        rw [pow_succ (u + 1) (n + 1)]; ring
      · have e : t - 1 = (n + 2) * s + j := by omega
        have e' : t' = (n + 1) * s + j := by omega
        rw [e, ht, e', chainSize_eq hN hi, chainSize_eq hN (show j < n + 2 by omega),
          chainSize_eq hN1 (show j < n + 1 by omega)]
        obtain ⟨b, hb⟩ : ∃ b, n = j + b := ⟨n - j, by omega⟩
        have a1 : n + 2 - (j + 1) = b + 1 := by omega
        have a2 : n + 2 - j = b + 2 := by omega
        have a3 : n + 1 - j = b + 1 := by omega
        rw [a1, a2, a3]; ring
    have hdF : d < chainSize (n + 1) t' := by
      rw [ht', chainSize_eq hN1 hj]
      have h1 : s ≤ s ^ (n + 1 - (i - 1)) := Nat.le_self_pow (by omega) _
      have h2 : 1 ≤ (s + 1) ^ (i - 1) := Nat.one_le_pow _ _ (by omega)
      have h3 := Nat.mul_le_mul h2 h1
      omega
    have hsh := sigma_shell (n := n) (t := t - 1) (x := chainSize (n + 2) t - d)
      (by omega) (by omega)
      (by rw [show t - 1 + 1 = t by omega]; omega)
    have hx : chainSize (n + 2) t - d - chainSize (n + 2) (t - 1) =
        chainSize (n + 1) t' - d := by omega
    obtain ⟨t'', ht'', h1, h2⟩ := closed_step (n := n) (t := t) ht3
    have htt : t'' = t' := by
      have hc : chainSize (n + 1) t'' = chainSize (n + 1) t' := by omega
      have ht'n : n + 1 ≤ t' :=
        le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < s)) (Nat.le_add_right _ _)
      rcases lt_trichotomy t'' t' with h | h | h
      · exact absurd hc (chainSize_lt_of_lt hN1 ht'' h).ne
      · exact h
      · exact absurd hc (chainSize_lt_of_lt hN1 ht'n h).ne'
    rw [hsh, hx, sigma_closed hN (by omega), ht', ih s (i - 1) d hj hd, h2, htt]

/-- **Punctured semi-cubes are maximum-defect sets with `(K-1)d` collisions.** -/
theorem collisionMax_semicube_lower {K s i d : ℕ} (hK : 1 ≤ K) (hi : i < K) (hd : d < s) :
    (K - 1) * d ≤
      collisionMax K ((s + 1) ^ i * s ^ (K - i) - d)
        (maxRealizedDefect K ((s + 1) ^ i * s ^ (K - i) - d)) := by
  set M := (s + 1) ^ i * s ^ (K - i) with hM
  set b : Fin K → ℕ := fun p => if p.val < i then s + 1 else s with hb
  have hbs : ∀ p, s ≤ b p := fun p => by simp only [hb]; split <;> omega
  have hbS : ∀ p, b p ≤ s + 1 := fun p => by simp only [hb]; split <;> omega
  let f : (∀ p, Fin (b p)) → ArrVertex (K * (s + 1)) K := fun x =>
    ⟨fun p => finProdFinEquiv (p, (⟨(x p).val, lt_of_lt_of_le (x p).isLt (hbS p)⟩ : Fin (s + 1))),
      fun p q h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩
  have hf : Function.Injective f := by
    intro x y h
    funext p
    have := congrFun (congrArg Subtype.val h) p
    have := congrArg Prod.snd (finProdFinEquiv.injective this)
    exact Fin.ext (congrArg Fin.val this :)
  set B := Finset.univ.image f with hB
  have hprod : ∏ p, b p = M := by
    have h := Fin.prod_univ_eq_prod_range (fun p => if p < i then s + 1 else s) K
    rw [show (∏ p, b p) = ∏ p ∈ Finset.range K, (if p < i then s + 1 else s) from h]
    obtain ⟨c, rfl⟩ : ∃ c, K = i + c := ⟨K - i, by omega⟩
    rw [Finset.prod_range_add]
    have e1 : ∏ x ∈ Finset.range i, (if x < i then s + 1 else s) = (s + 1) ^ i := by
      rw [Finset.prod_congr rfl (fun x hx => ite_eq_left (Finset.mem_range.mp hx)),
        Finset.prod_const, Finset.card_range]
    have e2 : ∏ x ∈ Finset.range c, (if i + x < i then s + 1 else s) = s ^ c := by
      rw [Finset.prod_congr rfl (fun x _ => ite_eq_right (show ¬ i + x < i by omega)),
        Finset.prod_const, Finset.card_range]
    rw [e1, e2, hM, Nat.add_sub_cancel_left]
  have hBc : B.card = M := by
    rw [hB, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_pi]
    simpa using hprod
  have hdM : d ≤ M := by
    have h1 : s ≤ s ^ (K - i) := Nat.le_self_pow (by omega) _
    have h2 : 1 ≤ (s + 1) ^ i := Nat.one_le_pow _ _ (by omega)
    have h3 := Nat.mul_le_mul h2 h1
    omega
  obtain ⟨T, hTB, hTc⟩ := Finset.exists_subset_card_eq (s := B) (n := d) (by omega)
  set W := B \ T with hW
  have hWc : W.card = M - d := by
    rw [hW, Finset.card_sdiff_of_subset hTB, hBc, hTc]
  -- projections are no larger than those of the box
  have hroot : ∀ p, unique_roots p W ≤ M / b p := by
    intro p
    have hbp : 0 < b p := by have := hbs p; omega
    let g : (∀ q : {q : Fin K // q ≠ p}, Fin (b q.1)) →
        ({x : Fin K // x ≠ p} → Fin (K * (s + 1))) := fun y q =>
      finProdFinEquiv (q.1, (⟨(y q).val, lt_of_lt_of_le (y q).isLt (hbS q.1)⟩ : Fin (s + 1)))
    have hsub : W.image (fun v => drop_pos v p) ⊆ Finset.univ.image g := by
      intro φ hφ
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hφ
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hv).1
      exact Finset.mem_image.mpr ⟨fun q => x q.1, Finset.mem_univ _, rfl⟩
    have hcard : Fintype.card (∀ q : {q : Fin K // q ≠ p}, Fin (b q.1)) = M / b p := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin]
      have h := Fintype.prod_eq_mul_prod_subtype_ne b p
      rw [hprod] at h
      rw [h, Nat.mul_div_cancel_left _ hbp]
    unfold unique_roots
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ, hcard]
  have hsumbox : ∑ p, M / b p = boxSigma K s i := by
    have h := Fin.sum_univ_eq_sum_range (fun p => M / (if p < i then s + 1 else s)) K
    rw [show (∑ p, M / b p) = ∑ p ∈ Finset.range K, M / (if p < i then s + 1 else s) from h]
    have hs : 0 < s := by omega
    obtain ⟨c, hc⟩ : ∃ c, K = i + (c + 1) := ⟨K - i - 1, by omega⟩
    have eM : M = (s + 1) ^ i * s ^ (c + 1) := by
      rw [hM, show K - i = c + 1 by omega]
    have hsum : ∑ p ∈ Finset.range K, M / (if p < i then s + 1 else s) =
        i * (M / (s + 1)) + (c + 1) * (M / s) := by
      rw [hc, Finset.sum_range_add]
      congr 1
      · rw [Finset.sum_congr rfl (fun x hx => by
          rw [ite_eq_left (Finset.mem_range.mp hx)]), Finset.sum_const, Finset.card_range,
          smul_eq_mul]
      · rw [Finset.sum_congr rfl (fun x _ => by
          rw [ite_eq_right (show ¬ i + x < i by omega)]), Finset.sum_const, Finset.card_range,
          smul_eq_mul]
    have q2 : M / s = (s + 1) ^ i * s ^ c := by
      rw [eM, pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ hs]
    have q1 : i * (M / (s + 1)) = i * (s + 1) ^ (i - 1) * s ^ (c + 1) := by
      rcases i with _ | j
      · simp
      · have : M / (s + 1) = (s + 1) ^ j * s ^ (c + 1) := by
          rw [eM, pow_succ (s + 1) j,
            show (s + 1) ^ j * (s + 1) * s ^ (c + 1) =
              (s + 1) ^ j * s ^ (c + 1) * (s + 1) by ring,
            Nat.mul_div_cancel _ (by omega)]
        rw [this, Nat.add_sub_cancel]; ring
    rw [hsum, q1, q2]
    unfold boxSigma
    rw [show K - i = c + 1 by omega, Nat.add_sub_cancel]; ring
  have hsig : sigma K (M - d) = boxSigma K s i := by
    obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    have h := sigma_semicube_sub n s i d hi hd
    rw [chainSize_eq (by omega) hi, bsig_eq (by omega) hi] at h
    exact h
  have hU : sum_unique_roots W = sigma K (M - d) := by
    refine le_antisymm ?_ (hWc ▸ sigma_le_sum_unique_roots W)
    rw [hsig, ← hsumbox]
    exact Finset.sum_le_sum (fun p _ => hroot p)
  -- every removed point is seen from all K directions
  have hmult : ∀ t ∈ T, mult W t = K := by
    intro t ht
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (hTB ht)
    have hall : ∀ p, t ∈ coord_boundary W p := by
      intro p
      simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => (Finset.mem_sdiff.mp h).2 ht, ?_⟩
      set line := Finset.univ.image (fun a : Fin (b p) => f (Function.update x p a)) with hline
      have hlc : line.card = b p := by
        rw [hline, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
        intro a c h
        have := congrFun (hf h) p
        simpa using this
      have : ¬ line ⊆ T := by
        intro h
        have := Finset.card_le_card h
        have := hbs p
        omega
      obtain ⟨v, hvl, hvT⟩ := Finset.not_subset.mp this
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hvl
      refine ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hvT⟩, ?_⟩
      rw [← hx]
      funext q
      show finProdFinEquiv (q.1, _) = finProdFinEquiv (q.1, _)
      congr 2
      apply Fin.ext
      show (x q.1).val = (Function.update x p a q.1).val
      rw [Function.update_of_ne q.2]
    unfold mult
    rw [Finset.filter_true_of_mem (fun p _ => hall p), Finset.card_univ, Fintype.card_fin]
  have hX : (K - 1) * d ≤ cross_collisions W := by
    rw [cross_collisions_eq_sum]
    have h1 : ∑ t ∈ T, (mult W t - 1) = (K - 1) * d := by
      rw [Finset.sum_congr rfl (fun t ht => by rw [hmult t ht]), Finset.sum_const, hTc,
        smul_eq_mul, Nat.mul_comm]
    rw [← h1]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ T)
  -- move to the frozen alphabet
  obtain ⟨V, hVc, hVU, hVX⟩ := alphabet_freezing (by omega : 0 < K) W hWc
  refine hX.trans (hVX ▸ ?_)
  unfold collisionMax
  apply Finset.le_sup
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hVc, ?_⟩
  have hR : 1 ≤ M - d := by
    have h1 : s ≤ s ^ (K - i) := Nat.le_self_pow (by omega) _
    have h2 : 1 ≤ (s + 1) ^ i := Nat.one_le_pow _ _ (by omega)
    have h3 := Nat.mul_le_mul h2 h1
    omega
  rw [maxRealizedDefect_eq_cube hK hR]
  unfold DefectVal cube
  rw [hVU, hU, Nat.mul_comm]

end Arrangement

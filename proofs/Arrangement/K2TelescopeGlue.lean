import Arrangement.K2TelescopeBase
import Arrangement.LevRudnevThm24

/-!
# K = 2 telescoping base: the real `σ₂`

`sigma 2 R` satisfies `σ ≤ R+1` and `(σ-1)² < 4R`, hence `σ² ≤ 6R`.
-/

namespace Arrangement

theorem sigma2_le_succ (R : ℕ) : sigma 2 R ≤ R + 1 :=
  sigma2_le R (R + 1) (by zify; nlinarith [sq_nonneg ((R : ℤ) - 1)])

theorem sigma2_prev_sq_lt (R : ℕ) (hR : 1 ≤ R) : (sigma 2 R - 1) * (sigma 2 R - 1) < 4 * R := by
  by_cases h0 : sigma 2 R = 0
  · rw [h0]; simp; omega
  · by_contra h
    have h' : 4 * R ≤ (sigma 2 R - 1) * (sigma 2 R - 1) := not_lt.mp h
    have := sigma2_le R (sigma 2 R - 1) h'
    omega

theorem sigma2_sq_le_six (R : ℕ) (hR : 1 ≤ R) : sigma 2 R * sigma 2 R ≤ 6 * R := by
  by_cases h0 : sigma 2 R = 0
  · rw [h0]; omega
  · exact K2TelescopeBase.sigma_sq_le R _ (sigma2_le_succ R) (sigma2_prev_sq_lt R hR) (by omega)

/-- `L_c` for `K = 2`: vertices outside `S` with an `S`-neighbor via coordinate `c`
(agreeing on `o`) and one via coordinate `o` (agreeing on `c`). -/
def lq2 {n : ℕ} (c o : Fin 2) (S : Finset (ArrVertex n 2)) : Finset (ArrVertex n 2) :=
  Finset.univ.filter fun w => w ∉ S ∧ (∃ u ∈ S, u.1 o = w.1 o) ∧ ∃ v ∈ S, v.1 c = w.1 c

theorem coordPair_injective {n : ℕ} (c o : Fin 2) (hco : c ≠ o) :
    Function.Injective fun v : ArrVertex n 2 => (v.1 o, v.1 c) := by
  intro u v h
  simp only [Prod.mk.injEq] at h
  apply Subtype.ext
  funext i
  have : i = o ∨ i = c := by omega
  rcases this with rfl | rfl
  · exact h.1
  · exact h.2

theorem lq2_card_add_le {n : ℕ} (c o : Fin 2) (hco : c ≠ o) (S : Finset (ArrVertex n 2)) :
    (lq2 c o S).card + S.card ≤
      (S.image fun v => v.1 o).card * (S.image fun v => v.1 c).card := by
  classical
  set g : ArrVertex n 2 → Fin n × Fin n := fun v => (v.1 o, v.1 c) with hg
  have hinj : Function.Injective g := coordPair_injective c o hco
  have key := K2TelescopeBase.lq_le_Pb_sub_R (S.image g) ((lq2 c o S).image g)
  have h1 : ((lq2 c o S).image g).card = (lq2 c o S).card := Finset.card_image_of_injective _ hinj
  have h2 : (S.image g).card = S.card := Finset.card_image_of_injective _ hinj
  have hdb : K2TelescopeBase.doubleBoundary (S.image g) ((lq2 c o S).image g) =
      (lq2 c o S).image g := by
    apply Finset.filter_true_of_mem
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    simp only [lq2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hn, ⟨u, hu, hu1⟩, ⟨v, hv, hv2⟩⟩ := hx
    refine ⟨fun hm => ?_, ⟨g u, Finset.mem_image_of_mem g hu, hu1⟩,
      ⟨g v, Finset.mem_image_of_mem g hv, hv2⟩⟩
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
    exact hn (hinj hyx ▸ hy)
  have himg1 : ((S.image g).image Prod.fst) = S.image fun v => v.1 o := by
    rw [Finset.image_image]; rfl
  have himg2 : ((S.image g).image Prod.snd) = S.image fun v => v.1 c := by
    rw [Finset.image_image]; rfl
  rw [hdb, h1, h2, himg1, himg2] at key
  exact key

/-- **K = 2 telescoping base step, C' = 2, all R.**  Slices are the fibers over
coordinate `c`; `P`, `b` are the numbers of distinct values of coordinates `o`, `c`;
`Δ = P + b - σ₂(R)`.  If `P ≤ b` and `R ≥ 2` then
`2 L ≤ 2 (R ⌈log₂ R⌉ - Σ a_s ⌈log₂ a_s⌉) + 2 Δ²`. -/
theorem k2_telescope_step {n : ℕ} (c o : Fin 2) (hco : c ≠ o) (S : Finset (ArrVertex n 2))
    (hR : 2 ≤ S.card)
    (hPb : (S.image fun v => v.1 o).card ≤ (S.image fun v => v.1 c).card) :
    2 * (lq2 c o S).card ≤
      2 * (S.card * Nat.clog 2 S.card -
        ∑ s ∈ S.image (fun v => v.1 c),
          (S.filter fun v => v.1 c = s).card * Nat.clog 2 (S.filter fun v => v.1 c = s).card)
      + 2 * ((S.image fun v => v.1 o).card + (S.image fun v => v.1 c).card
          - sigma 2 S.card) ^ 2 := by
  classical
  set B := S.image fun v => v.1 c with hB
  set Pq := S.image fun v => v.1 o with hPq
  set f : Fin n → ℕ := fun s => (S.filter fun v => v.1 c = s).card with hf
  have hsum : ∑ s ∈ B, f s = S.card := by
    rw [hB]
    exact (Finset.card_eq_sum_card_image (fun v : ArrVertex n 2 => v.1 c) S).symm
  have hL : (lq2 c o S).card + S.card ≤ Pq.card * B.card := lq2_card_add_le c o hco S
  have hs6 := sigma2_sq_le_six S.card (by omega)
  have hd : 1 ≤ Nat.clog 2 S.card := Nat.clog_pos (by norm_num) (by omega)
  have hRd : S.card ≤ 2 ^ Nat.clog 2 S.card := Nat.le_pow_clog (by norm_num) _
  have h1 : ∀ s ∈ B, 1 ≤ f s := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hP : ∀ s ∈ B, f s ≤ Pq.card := by
    intro s _
    have : (S.filter fun v => v.1 c = s).card ≤ Pq.card := by
      apply Finset.card_le_card_of_injOn (fun v => v.1 o)
      · intro v hv
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hv).1
      · intro u hu v hv huv
        have hu' := (Finset.mem_filter.mp hu).2
        have hv' := (Finset.mem_filter.mp hv).2
        apply Subtype.ext
        funext i
        have : i = o ∨ i = c := by omega
        rcases this with rfl | rfl
        · exact huv
        · rw [hu', hv']
    exact this
  have hle : sigma 2 S.card ≤ Pq.card + B.card := by
    apply sigma2_le
    nlinarith [sq_nonneg ((Pq.card : ℤ) - B.card), hL]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Pq.card + B.card = sigma 2 S.card + Δ := ⟨Pq.card + B.card - sigma 2 S.card, by omega⟩
  have key := K2TelescopeBase.base_step B f Pq.card (sigma 2 S.card) Δ (lq2 c o S).card
    (Nat.clog 2 S.card) hd (by rw [hsum]; exact hRd) hPb h1 hP (by rw [hsum]; exact hs6)
    (by omega) (by rw [hsum]; exact hL)
  rw [hsum] at key
  have hΔ' : Pq.card + B.card - sigma 2 S.card = Δ := by omega
  rw [hΔ']
  exact key

/-- Better-coordinate form: for every `S` with `|S| ≥ 2` some ordering `(c, o)` of the two
coordinates satisfies the base step. -/
theorem k2_telescope_exists {n : ℕ} (S : Finset (ArrVertex n 2)) (hR : 2 ≤ S.card) :
    ∃ c o : Fin 2, c ≠ o ∧
      2 * (lq2 c o S).card ≤
        2 * (S.card * Nat.clog 2 S.card -
          ∑ s ∈ S.image (fun v => v.1 c),
            (S.filter fun v => v.1 c = s).card * Nat.clog 2 (S.filter fun v => v.1 c = s).card)
        + 2 * ((S.image fun v => v.1 o).card + (S.image fun v => v.1 c).card
            - sigma 2 S.card) ^ 2 := by
  by_cases h : (S.image fun v => v.1 (1 : Fin 2)).card ≤ (S.image fun v => v.1 (0 : Fin 2)).card
  · exact ⟨0, 1, by decide, k2_telescope_step 0 1 (by decide) S hR h⟩
  · exact ⟨1, 0, by decide, k2_telescope_step 1 0 (by decide) S hR (by omega)⟩

end Arrangement

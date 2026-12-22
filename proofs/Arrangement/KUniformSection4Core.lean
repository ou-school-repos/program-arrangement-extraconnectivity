import Arrangement.KUniformSection4
import Mathlib.Analysis.MeanInequalities

/-!
# Core inequalities for Section 4

This module develops the finite-sum Hölder and Loomis--Whitney inequalities
used in the `R > 2^K` branch of the dimension-uniform collision bound.
-/

namespace Arrangement

open Finset Classical

noncomputable section

/-! ## Finite-sum Hölder with equal exponents -/

/-- Generalized Hölder for `m` nonnegative functions with equal exponents `1/m`. -/
lemma holder_eq_rpow_sum_le {ι : Type*} [DecidableEq ι] {m : ℕ} (s : Finset ι)
    (f : Fin m → ι → ℝ) (hf : ∀ j, ∀ i ∈ s, 0 ≤ f j i) (hm : 1 ≤ m) :
    ∑ i ∈ s, (∏ j : Fin m, f j i) ^ (1 / (m : ℝ)) ≤
      ∏ j : Fin m, (∑ i ∈ s, f j i) ^ (1 / (m : ℝ)) := by
  induction m with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          simp
      | succ m =>
          let n : ℕ := m + 1
          have hn1 : 1 ≤ n := by dsimp [n]; omega
          let p : ℝ := ((n + 1 : ℕ) : ℝ) / (n : ℝ)
          let q : ℝ := ((n + 1 : ℕ) : ℝ)
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by dsimp [n]; omega))
          have hpq : Real.HolderConjugate p q := by
            rw [Real.holderConjugate_iff]
            constructor
            · dsimp [p, q]
              rw [lt_div_iff₀ hnpos]
              rw [one_mul]
              exact_mod_cast (show n < n + 1 by omega)
            · dsimp [p, q]
              field_simp [hnpos.ne']
              norm_num
          let A : ι → ℝ := fun i => (∏ j : Fin n, f j.castSucc i) ^ (1 / ((n + 1 : ℕ) : ℝ))
          let B : ι → ℝ := fun i => f (Fin.last n) i ^ (1 / ((n + 1 : ℕ) : ℝ))
          have hA_nonneg : ∀ i ∈ s, 0 ≤ A i := by
            intro i hi
            exact Real.rpow_nonneg (Finset.prod_nonneg fun j _ => hf _ i hi) _
          have hB_nonneg : ∀ i ∈ s, 0 ≤ B i := by
            intro i hi
            exact Real.rpow_nonneg (hf _ i hi) _
          have hpoint : ∀ i ∈ s,
              (∏ j : Fin (n + 1), f j i) ^ (1 / ((n + 1 : ℕ) : ℝ)) = A i * B i := by
            intro i hi
            rw [Fin.prod_univ_castSucc]
            dsimp [A, B]
            exact Real.mul_rpow (Finset.prod_nonneg fun j _ => hf _ i hi) (hf _ i hi)
          have hAp : ∀ i ∈ s, A i ^ p =
              (∏ j : Fin n, f j.castSucc i) ^ (1 / (n : ℝ)) := by
            intro i hi
            dsimp [A]
            rw [← Real.rpow_mul (Finset.prod_nonneg fun j _ => hf _ i hi)]
            congr 1
            dsimp [p]
            field_simp [hnpos.ne']
          have hBq : ∀ i ∈ s, B i ^ q = f (Fin.last n) i := by
            intro i hi
            dsimp [B, q]
            rw [← Real.rpow_mul (hf _ i hi)]
            have hcast : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            rw [show 1 / ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) = 1 by
              field_simp]
            exact Real.rpow_one _
          have hA_sum : ∑ i ∈ s, A i ^ p =
              ∑ i ∈ s, (∏ j : Fin n, f j.castSucc i) ^ (1 / (n : ℝ)) :=
            Finset.sum_congr rfl hAp
          have hB_sum : ∑ i ∈ s, B i ^ q = ∑ i ∈ s, f (Fin.last n) i :=
            Finset.sum_congr rfl hBq
          calc ∑ i ∈ s, (∏ j : Fin (n + 1), f j i) ^ (1 / ((n + 1 : ℕ) : ℝ))
              = ∑ i ∈ s, A i * B i := Finset.sum_congr rfl hpoint
            _ ≤ (∑ i ∈ s, A i ^ p) ^ (1 / p) * (∑ i ∈ s, B i ^ q) ^ (1 / q) :=
                Real.inner_le_Lp_mul_Lq_of_nonneg s hpq hA_nonneg hB_nonneg
            _ = (∑ i ∈ s, (∏ j : Fin n, f j.castSucc i) ^ (1 / (n : ℝ))) ^ (1 / p) *
                  (∑ i ∈ s, f (Fin.last n) i) ^ (1 / q) := by
                rw [hA_sum, hB_sum]
            _ ≤ (∏ j : Fin n, (∑ i ∈ s, f j.castSucc i) ^ (1 / (n : ℝ))) ^ (1 / p) *
                  (∑ i ∈ s, f (Fin.last n) i) ^ (1 / q) := by
                have hih := ih (fun j => f j.castSucc)
                  (fun j i hi => hf j.castSucc i hi) hn1
                have hpow : (∑ i ∈ s, (∏ j : Fin n, f j.castSucc i) ^ (1 / (n : ℝ))) ^ (1 / p) ≤
                    (∏ j : Fin n, (∑ i ∈ s, f j.castSucc i) ^ (1 / (n : ℝ))) ^ (1 / p) :=
                  Real.rpow_le_rpow
                    (Finset.sum_nonneg fun i hi =>
                      Real.rpow_nonneg (Finset.prod_nonneg fun j _ => hf j.castSucc i hi) _)
                    hih (by positivity)
                exact mul_le_mul_of_nonneg_right hpow
                  (Real.rpow_nonneg (Finset.sum_nonneg fun i hi => hf _ i hi) _)
            _ = ∏ j : Fin (n + 1), (∑ i ∈ s, f j i) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
                conv_rhs => rw [Fin.prod_univ_castSucc]
                congr 1
                · rw [← Real.finsetProd_rpow Finset.univ
                    (fun j : Fin n => (∑ i ∈ s, f j.castSucc i) ^ (1 / (n : ℝ)))]
                  · apply Finset.prod_congr rfl
                    intro j _
                    rw [← Real.rpow_mul (Finset.sum_nonneg fun i hi => hf j.castSucc i hi)]
                    congr 1
                    dsimp [p]
                    field_simp [hnpos.ne']
                  · intro j _
                    exact Real.rpow_nonneg (Finset.sum_nonneg fun i hi => hf j.castSucc i hi) _


/-! ## Loomis--Whitney for finite sets of coordinate tuples -/

/-- Number of distinct projections of an `(n+1)`-tuple set obtained by deleting
coordinate `c`. -/
def projCard {α : Type*} [DecidableEq α] {n : ℕ}
    (S : Finset (Fin (n + 1) → α)) (c : Fin (n + 1)) : ℕ :=
  (S.image (fun f => c.removeNth f)).card

/-- Fiber of a set of `(m+1)`-tuples over the last coordinate value `a`. -/
def lastFiber {α : Type*} [DecidableEq α] {m : ℕ}
    (S : Finset (Fin (m + 1) → α)) (a : α) : Finset (Fin m → α) :=
  (S.filter (fun f => f (Fin.last m) = a)).image Fin.init

lemma lastFiber_inj {α : Type*} [DecidableEq α] {m : ℕ} (a : α)
    {f g : Fin (m + 1) → α} (hf : f (Fin.last m) = a) (hg : g (Fin.last m) = a)
    (h : Fin.init f = Fin.init g) : f = g := by
  rw [← Fin.snoc_init_self f, ← Fin.snoc_init_self g, h, hf, hg]

lemma card_lastFiber_eq {α : Type*} [DecidableEq α] {m : ℕ}
    (S : Finset (Fin (m + 1) → α)) (a : α) :
    (lastFiber S a).card = (S.filter (fun f => f (Fin.last m) = a)).card := by
  classical
  unfold lastFiber
  rw [Finset.card_image_of_injOn (by
    intro f hf g hg hfg
    have hfa : f (Fin.last m) = a := (Finset.mem_filter.mp hf).2
    have hga : g (Fin.last m) = a := (Finset.mem_filter.mp hg).2
    exact lastFiber_inj a hfa hga hfg)]

lemma card_eq_sum_lastFiber {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (S : Finset (Fin (m + 1) → α)) :
    S.card = ∑ a : α, (lastFiber S a).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin (m + 1) → α => f (Fin.last m))
    (s := S) (t := Finset.univ) (fun x _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro a _
  rw [card_lastFiber_eq]

lemma lastFiber_subset_init_image {α : Type*} [DecidableEq α] {m : ℕ}
    (S : Finset (Fin (m + 1) → α)) (a : α) :
    lastFiber S a ⊆ S.image Fin.init := by
  intro g hg
  unfold lastFiber at hg
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
  exact Finset.mem_image.mpr ⟨f, (Finset.mem_filter.mp hf).1, rfl⟩

lemma removeNth_last_eq_init {α : Type*} {m : ℕ} (f : Fin (m + 1) → α) :
    (Fin.last m).removeNth f = Fin.init f := by
  ext i
  simp [Fin.removeNth, Fin.init]

lemma init_removeNth_castSucc {α : Type*} {r : ℕ} (j : Fin (r + 1))
    (f : Fin (r + 2) → α) :
    Fin.init ((Fin.castSucc j).removeNth f) = j.removeNth (Fin.init f) := by
  ext t
  simp only [Fin.init, Fin.removeNth]
  rw [Fin.castSucc_succAbove_castSucc]

lemma last_removeNth_castSucc {α : Type*} {r : ℕ} (j : Fin (r + 1))
    (f : Fin (r + 2) → α) :
    ((Fin.castSucc j).removeNth f) (Fin.last r) = f (Fin.last (r + 1)) := by
  have hpne : Fin.castSucc j ≠ Fin.last (r + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    have hj := j.isLt
    omega
  simp only [Fin.removeNth]
  rw [Fin.succAbove_ne_last_last hpne]

lemma projCard_castSucc_eq_sum {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (S : Finset (Fin (r + 2) → α)) (j : Fin (r + 1)) :
    projCard S (Fin.castSucc j) =
      ∑ a : α, projCard (lastFiber S a) j := by
  classical
  unfold projCard
  let U : Finset (Σ a : α, Fin r → α) :=
    Finset.univ.sigma (fun a => (lastFiber S a).image (fun g => j.removeNth g))
  have hUcard : U.card = ∑ a : α,
      ((lastFiber S a).image (fun g => j.removeNth g)).card := by
    dsimp [U]
    rw [Finset.card_sigma]
  rw [← hUcard]
  refine Finset.card_bij
    (fun t _ => Sigma.mk (t (Fin.last r)) (Fin.init t)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨f, hfS, rfl⟩ := Finset.mem_image.mp ht
    dsimp [U]
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
    refine Finset.mem_image.mpr ⟨Fin.init f, ?_, ?_⟩
    · unfold lastFiber
      refine Finset.mem_image.mpr ⟨f, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨hfS, ?_⟩
      rw [← last_removeNth_castSucc j f]
    · rw [init_removeNth_castSucc]
  · intro t1 ht1 t2 ht2 h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    have hlast : t1 (Fin.last r) = t2 (Fin.last r) := h.1
    have hinit : Fin.init t1 = Fin.init t2 := h.2
    rw [← Fin.snoc_init_self t1, ← Fin.snoc_init_self t2, hinit, hlast]
  · rintro ⟨a, h⟩ hx
    dsimp [U] at hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    unfold lastFiber at hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    have hfS : f ∈ S := (Finset.mem_filter.mp hf).1
    have hflast : f (Fin.last (r + 1)) = a := (Finset.mem_filter.mp hf).2
    refine ⟨(Fin.castSucc j).removeNth f, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨f, hfS, rfl⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq]
      constructor
      · rw [last_removeNth_castSucc, hflast]
      · rw [init_removeNth_castSucc]

/-- Integer Loomis--Whitney inequality:
`|S|^r ≤ ∏_c |π_{-c} S|` for finite sets of `(r+1)`-tuples. -/
theorem loomis_whitney_int {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ r : ℕ, ∀ S : Finset (Fin (r + 1) → α), S.Nonempty →
      S.card ^ r ≤ ∏ c : Fin (r + 1), projCard S c := by
  intro r
  induction r with
  | zero =>
      intro S hS
      have hpos : 0 < projCard S (0 : Fin 1) := by
        apply Finset.card_pos.mpr
        exact hS.image _
      simp [projCard]
      omega
  | succ r ih =>
      intro S hS
      let b : α → ℕ := fun a => (lastFiber S a).card
      let p : α → Fin (r + 1) → ℕ := fun a j => projCard (lastFiber S a) j
      have hPfiber : ∀ a : α, b a ≠ 0 → b a ^ r ≤ ∏ j : Fin (r + 1), p a j := by
        intro a ha0
        have hne : (lastFiber S a).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero ha0)
        have h := ih (lastFiber S a) hne
        simpa [b, p] using h
      have hPcast : ∀ j : Fin (r + 1),
          projCard S (Fin.castSucc j) = ∑ a : α, p a j := by
        intro j
        exact projCard_castSucc_eq_sum S j
      have hPlast : projCard S (Fin.last (r + 1)) = (S.image Fin.init).card := by
        unfold projCard
        congr 1
        ext g
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨f, hf, rfl⟩
          exact ⟨f, hf, (removeNth_last_eq_init f).symm⟩
        · rintro ⟨f, hf, rfl⟩
          exact ⟨f, hf, removeNth_last_eq_init f⟩
      have hba : ∀ a : α, b a ≤ projCard S (Fin.last (r + 1)) := by
        intro a
        rw [hPlast]
        dsimp [b]
        exact Finset.card_le_card (lastFiber_subset_init_image S a)
      have hmpos : 1 ≤ r + 1 := by omega
      have hm0posR : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hbd : (S.card : ℝ) = ∑ a : α, (b a : ℝ) := by
        have hsum := card_eq_sum_lastFiber S
        exact_mod_cast (by simpa [b] using hsum)
      have hpterm : ∀ a : α,
          (b a : ℝ) ≤ ((projCard S (Fin.last (r + 1)) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ))) *
            (∏ j : Fin (r + 1), (p a j : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ)) := by
        intro a
        by_cases hba0 : b a = 0
        · rw [hba0]
          norm_num
          positivity
        have hbnonneg : (0 : ℝ) ≤ (b a : ℝ) := by positivity
        have hbaR : (b a : ℝ) ≤ (projCard S (Fin.last (r + 1)) : ℝ) := by
          exact_mod_cast hba a
        have hbpow_le : (b a : ℝ) ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) ≤
            (∏ j : Fin (r + 1), (p a j : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ)) := by
          have hnat := hPfiber a hba0
          have hcast : ((b a ^ r : ℕ) : ℝ) ≤ ((∏ j : Fin (r + 1), p a j : ℕ) : ℝ) := by
            exact_mod_cast hnat
          have hpow := Real.rpow_le_rpow (by positivity) hcast
            (by positivity : (0 : ℝ) ≤ 1 / ((r + 1 : ℕ) : ℝ))
          have hl : ((b a ^ r : ℕ) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) =
              (b a : ℝ) ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast (b a : ℝ) r, ← Real.rpow_mul hbnonneg]
            congr 1
            ring
          have hr : ((∏ j : Fin (r + 1), p a j : ℕ) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) =
              (∏ j : Fin (r + 1), (p a j : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ)) := by
            rw [Nat.cast_prod]
          rw [← hl, ← hr]
          exact hpow
        have hsplit : (b a : ℝ) = (b a : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) *
            (b a : ℝ) ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add_of_nonneg hbnonneg (by positivity) (by positivity)]
          have hexp : (1 / ((r + 1 : ℕ) : ℝ) + (r : ℝ) / ((r + 1 : ℕ) : ℝ)) = 1 := by
            have hr : (r : ℝ) = ((r + 1 : ℕ) : ℝ) - 1 := by
              norm_num
            rw [hr]
            field_simp [hm0posR.ne']
            ring
          rw [hexp, Real.rpow_one]
        rw [hsplit]
        have h1 : (b a : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) * (b a : ℝ) ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ))
            ≤ (b a : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) *
              (∏ j : Fin (r + 1), (p a j : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbpow_le
            (Real.rpow_nonneg hbnonneg _)
        have h2 : (b a : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) *
              (∏ j : Fin (r + 1), (p a j : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ))
            ≤ ((projCard S (Fin.last (r + 1)) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ))) *
              (∏ j : Fin (r + 1), (p a j : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hbnonneg hbaR (by positivity))
            (Real.rpow_nonneg (Finset.prod_nonneg fun j _ => by positivity) _)
        exact h1.trans h2
      have hsum_le : (S.card : ℝ) ≤
          (projCard S (Fin.last (r + 1)) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) *
            ∑ a : α, (∏ j : Fin (r + 1), (p a j : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ)) := by
        rw [hbd, Finset.mul_sum]
        exact Finset.sum_le_sum (fun a _ => hpterm a)
      have hholder := holder_eq_rpow_sum_le (Finset.univ : Finset α)
        (fun j : Fin (r + 1) => fun a => (p a j : ℝ))
        (fun j a _ => by exact_mod_cast Nat.zero_le (p a j)) (by omega)
      have hholder' :
          (∑ a : α, (∏ j : Fin (r + 1), (p a j : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ))) ≤
            ∏ j : Fin (r + 1), (∑ a : α, (p a j : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ)) := by
        exact hholder
      have hmainR : (S.card : ℝ) ≤
          (projCard S (Fin.last (r + 1)) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) *
            ∏ j : Fin (r + 1), (∑ a : α, (p a j : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hholder' (by positivity))
      have hpowR : (S.card : ℝ) ^ (r + 1) ≤
          ((projCard S (Fin.last (r + 1)) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) *
            ∏ j : Fin (r + 1), (∑ a : α, (p a j : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ))) ^ (r + 1) := by
        have h := Real.rpow_le_rpow (by positivity) hmainR (by positivity : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ))
        simpa only [Real.rpow_natCast] using h
      have hrhs : ((projCard S (Fin.last (r + 1)) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) *
            ∏ j : Fin (r + 1), (∑ a : α, (p a j : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ))) ^ (r + 1) =
          (projCard S (Fin.last (r + 1)) : ℝ) *
            ∏ j : Fin (r + 1), (∑ a : α, (p a j : ℝ)) := by
        rw [mul_pow, ← Finset.prod_pow]
        congr 1
        · have hnb : (0 : ℝ) ≤ (projCard S (Fin.last (r + 1)) : ℝ) := by positivity
          rw [← Real.rpow_natCast ((projCard S (Fin.last (r + 1)) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ))) (r + 1),
            ← Real.rpow_mul hnb]
          have h1 : (1 / ((r + 1 : ℕ) : ℝ)) * ((r + 1 : ℕ) : ℝ) = 1 := by field_simp
          rw [h1, Real.rpow_one]
        · apply Finset.prod_congr rfl
          intro j hj
          have hnb : (0 : ℝ) ≤ ∑ a : α, (p a j : ℝ) := by positivity
          rw [← Real.rpow_natCast ((∑ a : α, (p a j : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ))) (r + 1),
            ← Real.rpow_mul hnb]
          have h1 : (1 / ((r + 1 : ℕ) : ℝ)) * ((r + 1 : ℕ) : ℝ) = 1 := by field_simp
          rw [h1, Real.rpow_one]
      have hmainR' : (S.card : ℝ) ^ (r + 1) ≤
          (projCard S (Fin.last (r + 1)) : ℝ) *
            ∏ j : Fin (r + 1), (∑ a : α, (p a j : ℝ)) := by
        rwa [hrhs] at hpowR
      have hnat : S.card ^ (r + 1) ≤ projCard S (Fin.last (r + 1)) *
          ∏ j : Fin (r + 1), (∑ a : α, p a j) := by
        have hcast : ((S.card ^ (r + 1) : ℕ) : ℝ) ≤
            ((projCard S (Fin.last (r + 1)) *
              ∏ j : Fin (r + 1), (∑ a : α, p a j) : ℕ) : ℝ) := by
          simpa [Nat.cast_pow, Nat.cast_mul, Nat.cast_prod, Nat.cast_sum] using hmainR'
        exact_mod_cast hcast
      have hprod_split : ∏ c : Fin (r + 2), projCard S c =
          (∏ j : Fin (r + 1), projCard S (Fin.castSucc j)) *
            projCard S (Fin.last (r + 1)) := by
        rw [Fin.prod_univ_castSucc]
      rw [hprod_split]
      have hcast_prod : (∏ j : Fin (r + 1), projCard S (Fin.castSucc j)) =
          ∏ j : Fin (r + 1), (∑ a : α, p a j) := by
        apply Finset.prod_congr rfl
        intro j _
        exact hPcast j
      rw [hcast_prod]
      calc S.card ^ (r + 1)
          ≤ projCard S (Fin.last (r + 1)) * ∏ j : Fin (r + 1), (∑ a : α, p a j) := hnat
        _ = (∏ j : Fin (r + 1), (∑ a : α, p a j)) *
              projCard S (Fin.last (r + 1)) := by ring

/-- Real Loomis--Whitney lower bound for finite sets of `m`-tuples (`m = r+1`). -/
theorem loomis_whitney_real {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (S : Finset (Fin (r + 1) → α)) (hS : S.Nonempty) :
    ((r + 1 : ℕ) : ℝ) * (S.card : ℝ) ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) ≤
      ∑ c : Fin (r + 1), (projCard S c : ℝ) := by
  have hint := loomis_whitney_int r S hS
  have hnonneg : ∀ c : Fin (r + 1), (0 : ℝ) ≤ (projCard S c : ℝ) := fun _ => by positivity
  set s : ℝ := ∑ c : Fin (r + 1), (projCard S c : ℝ)
  have hmpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hprod : (S.card : ℝ) ^ (r : ℝ) ≤
      ∏ c : Fin (r + 1), (projCard S c : ℝ) := by
    have hcast : ((S.card ^ r : ℕ) : ℝ) ≤ ((∏ c : Fin (r + 1), projCard S c : ℕ) : ℝ) := by
      exact_mod_cast hint
    simpa [Nat.cast_pow, Nat.cast_prod, Real.rpow_natCast] using hcast
  have hamgm : (∏ c : Fin (r + 1), (projCard S c : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ)) ≤
      s / ((r + 1 : ℕ) : ℝ) := by
    have h := Real.geom_mean_le_arith_mean_weighted
      (s := (Finset.univ : Finset (Fin (r + 1))))
      (w := fun _ : Fin (r + 1) => 1 / ((r + 1 : ℕ) : ℝ))
      (z := fun c : Fin (r + 1) => (projCard S c : ℝ))
      (fun c _ => by positivity)
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne])
      (fun c _ => hnonneg c)
    have hprod_eq : (∏ c : Fin (r + 1), (projCard S c : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ))) =
        (∏ c : Fin (r + 1), (projCard S c : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ)) :=
      Real.finsetProd_rpow Finset.univ (fun c => (projCard S c : ℝ)) (fun c _ => hnonneg c) _
    rw [← hprod_eq]
    calc (∏ c : Fin (r + 1), (projCard S c : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)))
        ≤ ∑ c : Fin (r + 1), (1 / ((r + 1 : ℕ) : ℝ)) * (projCard S c : ℝ) := h
      _ = s / ((r + 1 : ℕ) : ℝ) := by
          simp only [s, div_eq_mul_inv, one_mul]
          rw [← Finset.mul_sum, mul_comm]
  have hpow : (S.card : ℝ) ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) ≤
      (∏ c : Fin (r + 1), (projCard S c : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ)) := by
    have hpos : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
    have h := Real.rpow_le_rpow (by positivity) hprod
      (by positivity : (0 : ℝ) ≤ 1 / ((r + 1 : ℕ) : ℝ))
    have hl : ((S.card : ℝ) ^ (r : ℝ)) ^ (1 / ((r + 1 : ℕ) : ℝ)) =
        (S.card : ℝ) ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_mul hpos]
      congr 1
      ring
    rw [hl] at h
    exact h
  have hle : (S.card : ℝ) ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) ≤ s / ((r + 1 : ℕ) : ℝ) :=
    hpow.trans hamgm
  calc ((r + 1 : ℕ) : ℝ) * (S.card : ℝ) ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ))
      ≤ ((r + 1 : ℕ) : ℝ) * (s / ((r + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = s := by field_simp

/-! ## Bridging Loomis--Whitney to arrangement projections -/

/-- Equivalence between `Fin (K-1)` and the subtype of coordinates different from `c`. -/
noncomputable def finSubtypeEquiv {r : ℕ} (c : Fin (r + 1)) :
    Fin r ≃ {i : Fin (r + 1) // i ≠ c} := by
  refine
    { toFun := fun j => ⟨c.succAbove j, Fin.succAbove_ne c j⟩
      invFun := fun i => Classical.choose (Fin.exists_succAbove_eq i.2)
      left_inv := ?_
      right_inv := ?_ }
  · intro j
    have h := Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne c j))
    exact Fin.succAbove_right_injective h
  · intro i
    have h := Classical.choose_spec (Fin.exists_succAbove_eq i.2)
    apply Subtype.ext
    exact h

/-- Precomposition equivalence between `Fin (K-1)`-tuples and functions omitting
coordinate `c`. -/
noncomputable def dropFunEquiv {n r : ℕ} (c : Fin (r + 1)) :
    (Fin r → Fin n) ≃ ({i : Fin (r + 1) // i ≠ c} → Fin n) where
  toFun g := fun i => g ((finSubtypeEquiv c).symm i)
  invFun h := fun j => h (finSubtypeEquiv c j)
  left_inv g := by
    funext j
    exact congrArg g ((finSubtypeEquiv c).symm_apply_apply j)
  right_inv h := by
    funext i
    exact congrArg h ((finSubtypeEquiv c).apply_symm_apply i)

lemma dropFunEquiv_removeNth {n r : ℕ} (c : Fin (r + 1)) (f : Fin (r + 1) → Fin n) :
    dropFunEquiv c (c.removeNth f) = fun i : {i : Fin (r + 1) // i ≠ c} => f i.1 := by
  funext i
  simp only [dropFunEquiv, Equiv.coe_fn_mk, Fin.removeNth]
  have h : (finSubtypeEquiv c) ((finSubtypeEquiv c).symm i) = i :=
    (finSubtypeEquiv c).apply_symm_apply i
  have hv : c.succAbove ((finSubtypeEquiv c).symm i) = i.1 := by
    have := congrArg Subtype.val h
    simpa [finSubtypeEquiv] using this
  rw [hv]

lemma projCard_arr_eq_unique_roots {n r : ℕ} (S : Finset (ArrVertex n (r + 1)))
    (c : Fin (r + 1)) :
    projCard (S.image (fun v : ArrVertex n (r + 1) => v.1)) c = unique_roots c S := by
  classical
  unfold projCard unique_roots
  let e := dropFunEquiv (n := n) c
  let f : ArrVertex n (r + 1) → (Fin r → Fin n) := fun v => c.removeNth v.1
  let g : ArrVertex n (r + 1) → ({i : Fin (r + 1) // i ≠ c} → Fin n) := fun v => drop_pos v c
  have hgf : ∀ v, e (f v) = g v := by
    intro v
    change dropFunEquiv c (c.removeNth v.1) = drop_pos v c
    exact dropFunEquiv_removeNth c v.1
  have himg : S.image g = (S.image f).map e.toEmbedding := by
    ext h
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨f v, ⟨v, hv, rfl⟩, (hgf v)⟩
    · rintro ⟨t, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, (hgf v).symm⟩
  have hL : (S.image (fun v : ArrVertex n (r + 1) => v.1)).image
      (fun f => c.removeNth f) = S.image f := by
    rw [Finset.image_image]
    rfl
  rw [hL]
  change (S.image f).card = (S.image g).card
  rw [himg, Finset.card_map]

lemma sum_unique_roots_eq_sum_projCard {n r : ℕ} (S : Finset (ArrVertex n (r + 1))) :
    sum_unique_roots S = ∑ c : Fin (r + 1),
      projCard (S.image (fun v : ArrVertex n (r + 1) => v.1)) c := by
  rw [sum_unique_roots_eq_sum]
  apply Finset.sum_congr rfl
  intro c _
  exact (projCard_arr_eq_unique_roots S c).symm

/-- **Real Loomis--Whitney for arrangement sets.**
For nonempty `S ⊆ A(n,K)`, `K |S|^((K-1)/K) ≤ ∑_c |π_c(S)|`. -/
theorem loomis_whitney_arr {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K)) (hS : S.Nonempty) :
    (K : ℝ) * (S.card : ℝ) ^ (((K : ℝ) - 1) / (K : ℝ)) ≤
      (sum_unique_roots S : ℝ) := by
  obtain ⟨r, rfl⟩ : ∃ r, K = r + 1 := ⟨K - 1, by omega⟩
  let F : Finset (Fin (r + 1) → Fin n) := S.image (fun v : ArrVertex n (r + 1) => v.1)
  have hF : F.Nonempty := hS.image _
  have hFcard : F.card = S.card := by
    dsimp [F]
    rw [Finset.card_image_of_injective]
    intro u v h
    exact Subtype.ext h
  have h := loomis_whitney_real F hF
  rw [hFcard] at h
  have hsum : (∑ c : Fin (r + 1), (projCard F c : ℝ)) = (sum_unique_roots S : ℝ) := by
    rw [sum_unique_roots_eq_sum_projCard (r := r) S]
    norm_cast
  rw [← hsum]
  simpa [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_comm, mul_assoc] using h

/-- **Loomis--Whitney lower bound for `σ_d(a)`**:
for `d ≥ 1` and `a ≥ 1`, `d a^((d-1)/d) ≤ σ_d(a)`. -/
theorem sigma_lower_real {d a : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ a) :
    (d : ℝ) * (a : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤ (sigma d a : ℝ) := by
  obtain ⟨Q, hcard, hdef, -, -, -⟩ := Fam_all (n := d * a) ha d hd le_rfl
  let W := Q a
  have hWcard : W.card = a := hcard a le_rfl
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hdefW : Claims.PaperLevel.defect W = cube d a := hdef a le_rfl
  have hsig : sum_unique_roots W = sigma d a := by
    unfold Claims.PaperLevel.defect at hdefW
    rw [hWcard] at hdefW
    unfold cube at hdefW
    have hle := sigma_le_mul d a
    have hUle := sum_unique_roots_le_card_mul W
    rw [hWcard] at hUle
    have hcomm : a * d = d * a := Nat.mul_comm a d
    omega
  have hLW := loomis_whitney_arr hd W hWne
  rw [hWcard, hsig] at hLW
  exact hLW

end

end Arrangement

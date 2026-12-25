import Arrangement.EdgeNextWindowMain
import Arrangement.EdgeZeroSlackCuts

/-!
# The next window: the assembled bound and `λ_(m+1)(A(n,k))`
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset Relation

/-! ## Arithmetic -/

private lemma fat_arith (K M q d a b t : ℤ) (h3 : 3 ≤ K * M) (hd : 1 ≤ d) (dq : d ≤ q)
    (q1 : q ≤ M + 1) (sum : M + 2 ≤ q + d)
    (fA : q * ((K + 1) * M) ≤ a + q * (q - 1)) (fB : d * ((K + 1) * M) ≤ b + d * (d - 1))
    (h : a + b ≤ t + 2 * d) : (M + 1) * (K * M) + (K + 1) * M - 2 ≤ t := by
  obtain ⟨e, he⟩ : ∃ e, e = M + 1 - q := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by omega
  have hq : q = M + 1 - e := by omega
  obtain ⟨c, hc⟩ : ∃ c, d = c + e := ⟨d - e, by omega⟩
  have c1 : 1 ≤ c := by omega
  have c2 : c ≤ M + 1 := by omega
  -- Moving mass to the large side only lowers the bound.
  have step : e * (c + e - q - e + 1) ≤ 0 := by
    rcases eq_or_lt_of_le he0 with h | h
    · rw [← h]; simp
    · exact mul_nonpos_of_nonneg_of_nonpos he0 (by omega)
  have last : 0 ≤ (c - 1) * ((K + 1) * M - c - 2) :=
    mul_nonneg (by omega) (by
      have : (K + 1) * M = K * M + M := by ring
      omega)
  subst hq hc
  nlinarith

private lemma thin_arith (K M x : ℤ) (hK : 2 ≤ K) (hM : 1 ≤ M)
    (r1 : M + 2 ≤ x) (r2 : x ≤ 2 * M + 2) :
    2 * (K * ((M + 1) * (K * M) + (K + 1) * M - 2)) ≤
      (K + 1) * (x * (2 * (K * M) + 3 - x)) := by
  have ea : 2 * (K * ((M + 1) * (K * M) + (K + 1) * M - 2)) ≤
      (K + 1) * ((M + 2) * (2 * (K * M) + 3 - (M + 2))) := by
    have e : (K + 1) * ((M + 2) * (2 * (K * M) + 3 - (M + 2))) -
        2 * (K * ((M + 1) * (K * M) + (K + 1) * M - 2)) =
        (K - 1) * (M ^ 2 + M) + 6 * K + 2 := by ring
    have : 0 ≤ (K - 1) * (M ^ 2 + M) :=
      mul_nonneg (by omega) (add_nonneg (sq_nonneg _) (by omega))
    omega
  have eb : 2 * (K * ((M + 1) * (K * M) + (K + 1) * M - 2)) ≤
      (K + 1) * ((2 * M + 2) * (2 * (K * M) + 3 - (2 * M + 2))) := by
    have e : (K + 1) * ((2 * M + 2) * (2 * (K * M) + 3 - (2 * M + 2))) -
        2 * (K * ((M + 1) * (K * M) + (K + 1) * M - 2)) =
        (2 * K ^ 2 - 4) * M ^ 2 - 2 * M + (6 * K + 2) := by ring
    have h1 : 4 ≤ 2 * K ^ 2 - 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg M),
      mul_nonneg (show (0 : ℤ) ≤ M by omega) (show (0 : ℤ) ≤ M - 1 by omega)]
  -- A concave quadratic lies above both endpoint values.
  have hcon : 0 ≤ (K + 1) * ((x - (M + 2)) * (2 * M + 2 - x)) :=
    mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
  have lerp : M * ((K + 1) * (x * (2 * (K * M) + 3 - x))) =
      (2 * M + 2 - x) * ((K + 1) * ((M + 2) * (2 * (K * M) + 3 - (M + 2)))) +
      (x - (M + 2)) * ((K + 1) * ((2 * M + 2) * (2 * (K * M) + 3 - (2 * M + 2)))) +
      M * ((K + 1) * ((x - (M + 2)) * (2 * M + 2 - x))) := by ring
  refine le_of_mul_le_mul_left ?_ (show (0 : ℤ) < M by omega)
  rw [lerp]
  nlinarith [mul_le_mul_of_nonneg_left ea (show (0 : ℤ) ≤ 2 * M + 2 - x by omega),
    mul_le_mul_of_nonneg_left eb (show (0 : ℤ) ≤ x - (M + 2) by omega),
    mul_nonneg (show (0 : ℤ) ≤ M by omega) hcon]

/-! ## All slices small -/

set_option maxHeartbeats 1000000 in
-- Three volume ranges with nonlinear arithmetic in one context.
private lemma next_window_small (m k' : ℕ) (hm : 1 ≤ m) (hk' : 2 ≤ k') (h31 : k' = 2 → 2 ≤ m)
    (S : Finset (ArrVertex (k' + m + 1) (k' + 1))) (hlo : m + 2 ≤ S.card)
    (hsmall : ∀ (p : Fin (k' + 1)) (s), (sliceAt0 (front p S) s).card ≤ m + 1) :
    (m + 1) * (k' * m) + (k' + 1) * m - 2 ≤ (edgeBdry S).card := by
  classical
  have h3 : 3 ≤ k' * m := by
    rcases eq_or_lt_of_le hk' with h | h
    · have := h31 h.symm
      nlinarith
    · exact le_trans h (Nat.le_mul_of_pos_right _ hm)
  have h2 : 2 ≤ (k' + 1) * m := by nlinarith
  set T := (m + 1) * (k' * m) + (k' + 1) * m - 2 with hT
  set R := S.card with hR
  have hTz : (T : ℤ) = (m + 1) * (k' * m) + (k' + 1) * m - 2 := by
    rw [hT, Nat.cast_sub (le_trans h2 (Nat.le_add_left _ _))]
    push_cast
    ring
  have hid := sum_inSlice_front (n := k' + m) (k := k') S
  have hsumR : ∀ p : Fin (k' + 1), ∑ s, (sliceAt0 (front p S) s).card = R := fun p => by
    rw [card_sliceAt0_sum, card_front]
  have simple : ∀ U : Finset (ArrVertex (k' + m) k'),
      U.card * (k' * m) ≤ (edgeBdry U).card + U.card * (U.card - 1) := by
    intro U
    have h := edgeBdry_ge_simple U
    rwa [show k' + m - k' = m by omega] at h
  -- Summing a linear per-slice bound over all slices and coordinates.
  have total : ∀ a b : ℕ, (∀ (p : Fin (k' + 1)) s,
        (sliceAt0 (front p S) s).card * a ≤ b * (edgeBdry (sliceAt0 (front p S) s)).card) →
      (k' + 1) * (R * a) ≤ b * (k' * (edgeBdry S).card) := by
    intro a b h
    rw [← hid, mul_sum]
    have : ∀ p : Fin (k' + 1), R * a ≤
        b * ∑ s, (edgeBdry (sliceAt0 (front p S) s)).card := by
      intro p
      rw [← hsumR p, sum_mul, mul_sum]
      exact sum_le_sum fun s _ => h p s
    refine le_trans (le_of_eq ?_) (sum_le_sum fun p _ => this p)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hk0 : 0 < k' := by omega
  by_cases hbig : 2 * m + 3 ≤ R
  · have h := total ((k' - 1) * m) 1 (fun p s => by
      set U := sliceAt0 (front p S) s with hU
      have hUm : U.card ≤ m + 1 := hsmall p s
      have h := simple U
      rcases Nat.eq_zero_or_pos U.card with h0 | h0
      · simp [h0]
      have e : U.card * (k' * m) = U.card * ((k' - 1) * m) + U.card * m := by
        rw [← Nat.mul_add]
        congr 1
        rw [← Nat.succ_mul]
        congr 1
        omega
      have : U.card * (U.card - 1) ≤ U.card * m := Nat.mul_le_mul_left _ (by omega)
      omega)
    rw [one_mul] at h
    have key : k' * T ≤ (k' + 1) * (R * ((k' - 1) * m)) := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbig))
      have : (k' : ℤ) * T ≤ (k' + 1) * ((2 * m + 3) * ((k' - 1) * m)) := by
        have a : (2 : ℤ) ≤ k' := by exact_mod_cast hk'
        have b : (1 : ℤ) ≤ m := by exact_mod_cast hm
        rw [hTz]
        have e : ((k' : ℤ) + 1) * ((2 * m + 3) * ((k' - 1) * m)) -
            k' * ((m + 1) * (k' * m) + (k' + 1) * m - 2) =
            ((k' : ℤ) ^ 2 - 2) * m ^ 2 + (k' ^ 2 - k' - 3) * m + 2 * k' := by ring
        have c1 : (0 : ℤ) ≤ ((k' : ℤ) ^ 2 - 2) * m ^ 2 + (k' ^ 2 - k' - 3) * m := by
          have d : (k' : ℤ) ^ 2 - k' - 3 ≥ -1 := by nlinarith
          have f : ((k' : ℤ) ^ 2 - 2) ≥ 2 := by nlinarith
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ m by omega) (show (0 : ℤ) ≤ m - 1 by omega)]
        nlinarith
      have e : ((k' - 1 : ℕ) : ℤ) = k' - 1 := by omega
      exact_mod_cast (e ▸ this :
        (k' : ℤ) * T ≤ (k' + 1) * ((2 * m + 3) * (((k' - 1 : ℕ) : ℤ) * m)))
    exact Nat.le_of_mul_le_mul_left (key.trans h) hk0
  by_cases hfat : ∃ (p : Fin (k' + 1)) (s : Fin (k' + m + 1)),
      R ≤ 2 * (sliceAt0 (front p S) s).card
  · -- One slice carries at least half of the set.
    obtain ⟨p, s, hs⟩ := hfat
    set S' := front p S with hS'
    set A := S'.filter fun w => w.val 0 = s with hA
    set B := S'.filter fun w => w.val 0 ≠ s with hB
    have hsplit := card_edgeBdry_split (n := k' + m) (k := k') S' s
    rw [← hA, ← hB, hS', card_edgeBdry_front] at hsplit
    have hAB : A.card + B.card = R := by
      have := card_filter_add_card_filter_not (s := S') (fun w => w.val 0 = s)
      rwa [hS', card_front] at this
    have hAq : A.card = (sliceAt0 S' s).card := card_filter_zero S' s
    have full : ∀ U : Finset (ArrVertex (k' + m + 1) (k' + 1)),
        U.card * ((k' + 1) * m) ≤ (edgeBdry U).card + U.card * (U.card - 1) := by
      intro U
      have h := edgeBdry_ge_simple U
      rwa [show k' + m + 1 - (k' + 1) = m by omega] at h
    have fA := full A
    have fB := full B
    have q1 : A.card ≤ m + 1 := hAq ▸ hsmall p s
    have q2 : R ≤ 2 * A.card := hAq ▸ hs
    have d1 : 1 ≤ B.card := by omega
    have hApos : 1 ≤ A.card := by omega
    have dq : B.card ≤ A.card := by omega
    have sum2 : m + 2 ≤ A.card + B.card := by omega
    have : (T : ℤ) ≤ (edgeBdry S).card := by
      zify [hApos, d1] at fA fB hsplit q1 dq sum2
      rw [hTz]
      exact fat_arith k' m A.card B.card _ _ _ (by exact_mod_cast h3) (by omega) dq q1 sum2
        fA fB hsplit
    exact_mod_cast this
  · push Not at hfat
    have h := total (2 * (k' * m) + 3 - R) 2 (fun p s => by
      set U := sliceAt0 (front p S) s with hU
      have hUR : 2 * U.card < R := hfat p s
      have h := simple U
      rcases Nat.eq_zero_or_pos U.card with h0 | h0
      · simp [h0]
      have hkm2 : 2 * m ≤ k' * m := Nat.mul_le_mul_right _ hk'
      have hR2 : R ≤ 2 * (k' * m) + 3 := by omega
      zify [h0, hR2] at h ⊢
      have : (2 * (U.card : ℤ) + 1) ≤ R := by exact_mod_cast hUR
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ U.card by positivity)
        (show (0 : ℤ) ≤ R - 2 * U.card - 1 by omega)])
    have key : 2 * (k' * T) ≤ (k' + 1) * (R * (2 * (k' * m) + 3 - R)) := by
      have hkm2 : 2 * m ≤ k' * m := Nat.mul_le_mul_right _ hk'
      have hR2 : R ≤ 2 * (k' * m) + 3 := by omega
      have : 2 * ((k' : ℤ) * T) ≤ (k' + 1) * (R * (2 * (k' * m) + 3 - R)) := by
        rw [hTz]
        exact thin_arith k' m R (by omega) (by omega) (by exact_mod_cast hlo) (by exact_mod_cast (show R ≤ 2 * m + 2 by omega))
      have e : ((2 * (k' * m) + 3 - R : ℕ) : ℤ) = 2 * (k' * m) + 3 - R := by omega
      exact_mod_cast (e ▸ this :
        2 * ((k' : ℤ) * T) ≤ (k' + 1) * (R * ((2 * (k' * m) + 3 - R : ℕ) : ℤ)))
    have h' : 2 * (k' * T) ≤ 2 * (k' * (edgeBdry S).card) := key.trans h
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h' two_pos) hk0

/-! ## The assembled lower bound -/

/-- **The next edge window.** For `m + 2 ≤ |S| ≤ |V| / 2` in `A(k + m, k)`, the edge
boundary is at least `(m+1)(k-1)m + km - 2`. -/
theorem next_window_bound (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    ∀ n, n = k + m → ∀ S : Finset (ArrVertex n k), m + 2 ≤ S.card →
      2 * S.card ≤ n.descFactorial k →
      (m + 1) * ((k - 1) * m) + k * m - 2 ≤ (edgeBdry S).card := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn S hlo hhalf
    obtain rfl : n = 2 + m := hn
    have e : (2 + m).descFactorial 2 = (2 + m) * (m + 1) := by
      rw [show 2 + m = m + 2 by omega]
      simp [Nat.descFactorial_succ, Nat.mul_comm]
    have h := next_window_two m hm S hlo (e ▸ hhalf)
    simpa using h
  | succ k' hk' ih =>
    intro n hn S hlo hhalf
    obtain rfl : n = k' + m + 1 := by omega
    change (m + 1) * (k' * m) + (k' + 1) * m - 2 ≤ (edgeBdry S).card
    by_cases h31 : k' = 2 ∧ m = 1
    · obtain ⟨rfl, rfl⟩ := h31
      have e : (2 + 1 + 1).descFactorial (2 + 1) = 24 := rfl
      exact next_window_four_three S hlo (by omega)
    have h31' : k' = 2 → 2 ≤ m := fun h => by
      have : m ≠ 1 := fun hm1 => h31 ⟨h, hm1⟩
      omega
    by_cases hbig : ∃ (p : Fin (k' + 1)) (s : Fin (k' + m + 1)),
        m + 2 ≤ (sliceAt0 (front p S) s).card
    · obtain ⟨p, s, hs⟩ := hbig
      have hhalf' : 2 * S.card ≤ (k' + m + 1) * (k' + m).descFactorial k' := by
        rwa [Nat.succ_descFactorial_succ] at hhalf
      have h := next_window_step m k' hm hk' h31' (fun U h1 h2 => ih (k' + m) rfl U h1 h2)
        (front p S) (by rwa [card_front]) (by rwa [card_front]) ⟨s, hs⟩
      rwa [card_edgeBdry_front] at h
    · push Not at hbig
      exact next_window_small m k' hm hk' h31' S hlo fun p s => by
        have := hbig p s
        omega

/-! ## The witness: a full line with one pendant -/

section Witness

variable {m j : ℕ}

private def base (hm : 1 ≤ m) : ArrVertex (j + 2 + m) (j + 2) :=
  ⟨fun r => ⟨r.val, by omega⟩, fun a b h => by
    apply Fin.ext
    exact congrArg (fun x : Fin (j + 2 + m) => x.val) h⟩

private def pendant (hm : 1 ≤ m) : ArrVertex (j + 2 + m) (j + 2) :=
  ⟨fun r => if r = 1 then ⟨j + 2, by omega⟩ else ⟨r.val, by omega⟩, fun a b h => by
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · rw [ha, hb]
    · simp only [ha, hb, ite_true, ite_false, Fin.mk.injEq] at h
      have := b.isLt
      omega
    · simp only [ha, hb, ite_true, ite_false, Fin.mk.injEq] at h
      have := a.isLt
      omega
    · simp only [ha, hb, ite_false, Fin.mk.injEq] at h
      exact Fin.ext h⟩

private noncomputable def line (hm : 1 ≤ m) : Finset (ArrVertex (j + 2 + m) (j + 2)) :=
  univ.filter fun w => ∀ r, r ≠ 0 → w.val r = (base hm).val r

/-- **A witness of size `m + 2`** with boundary exactly `(m+1)(k-1)m + km - 2`, on
which the set itself is connected and every outside vertex keeps many outside
neighbors. -/
lemma exists_line_pendant (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ S : Finset (ArrVertex (k + m) k), S.card = m + 2 ∧
      (edgeBdry S).card = (m + 1) * ((k - 1) * m) + k * m - 2 ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x y) ∧
      (∀ y ∉ S, (nbrs y ∩ S).card ≤ 2 ∧ (m = 1 → (nbrs y ∩ S).card ≤ 1)) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  set u := base (j := j) hm with hu
  set v := pendant (j := j) hm with hv
  set L := line (j := j) hm with hL
  have memL : ∀ w, w ∈ L ↔ ∀ r, r ≠ 0 → w.val r = u.val r := fun w => by
    simp [hL, line, hu]
  have h10 : (1 : Fin (j + 2)) ≠ 0 := fun h => by simpa using congrArg Fin.val h
  have h01 : (0 : Fin (j + 2)) ≠ 1 := h10.symm
  have v1 : (v.val 1).val = j + 2 := by simp [hv, pendant]
  have vne : ∀ r, r ≠ 1 → v.val r = u.val r := fun r hr => by
    simp [hv, hu, pendant, base, hr]
  have u1 : (u.val 1).val = 1 := by simp [hu, base]
  have u0 : (u.val 0).val = 0 := by simp [hu, base]
  have v1u : v.val 1 ≠ u.val 1 := fun h => by
    have := congrArg Fin.val h
    omega
  have huL : u ∈ L := (memL u).mpr fun _ _ => rfl
  have hvL : v ∉ L := fun h => v1u ((memL v).mp h 1 h10)
  have huv : arr_adjacent u v :=
    adj_of_single_diff 1 v1u.symm fun r hr => (vne r hr).symm
  have lineAdj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → arr_adjacent a b := by
    intro a ha b hb hab
    have hrest : ∀ r, r ≠ 0 → a.val r = b.val r := fun r hr =>
      ((memL a).mp ha r hr).trans ((memL b).mp hb r hr).symm
    refine adj_of_single_diff 0 (fun h => hab (Subtype.ext (funext fun r => ?_))) hrest
    by_cases hr : r = 0
    · rw [hr]; exact h
    · exact hrest r hr
  have hLcard : L.card = m + 1 := by
    have himg : L.image (fun w => w.val 0) =
        insert (u.val 0) (univ.filter fun s => ∀ r, u.val r ≠ s) := by
      ext s
      simp only [mem_image, mem_insert, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, rfl⟩
        by_cases h : w.val 0 = u.val 0
        · exact Or.inl h
        refine Or.inr fun r hr => ?_
        by_cases hr0 : r = 0
        · rw [hr0] at hr; exact h hr.symm
        · have := w.property (((memL w).mp hw r hr0).trans hr)
          exact hr0 this
      · rintro (rfl | hs)
        · exact ⟨u, huL, rfl⟩
        have hinj : Function.Injective (Function.update u.val 0 s) := by
          intro a b hab
          by_cases ha : a = 0 <;> by_cases hb : b = 0
          · rw [ha, hb]
          · subst ha
            rw [Function.update_self, Function.update_of_ne hb] at hab
            exact absurd hab.symm (hs b)
          · subst hb
            rw [Function.update_self, Function.update_of_ne ha] at hab
            exact absurd hab (hs a)
          · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
            exact u.property hab
        refine ⟨⟨_, hinj⟩, (memL _).mpr fun r hr => Function.update_of_ne hr _ _, ?_⟩
        exact Function.update_self (0 : Fin (j + 2)) s u.val
    have hinj : Set.InjOn (fun w : ArrVertex (j + 2 + m) (j + 2) => w.val 0) L := by
      intro a ha b hb h
      refine Subtype.ext (funext fun r => ?_)
      by_cases hr : r = 0
      · rw [hr]; exact h
      · exact ((memL a).mp ha r hr).trans ((memL b).mp hb r hr).symm
    rw [← card_image_of_injOn hinj, himg, card_insert_of_notMem, card_unused]
    · omega
    · simp
  set S := insert v L with hS
  have hScard : S.card = m + 2 := by rw [hS, card_insert_of_notMem hvL, hLcard]
  have memN : ∀ x y : ArrVertex (j + 2 + m) (j + 2), y ∈ nbrs x ↔ arr_adjacent x y :=
    fun x y => by simp [nbrs]
  -- A word off the line has at most one neighbor on it.
  have offLine : ∀ y ∉ L, ∀ a ∈ L, ∀ b ∈ L, arr_adjacent y a → arr_adjacent y b → a = b := by
    intro y hy a ha b hb hya hyb
    by_contra hab
    have hab0 : a.val 0 ≠ b.val 0 := fun h => hab (Subtype.ext (funext fun r => by
      by_cases hr : r = 0
      · rw [hr]; exact h
      · exact ((memL a).mp ha r hr).trans ((memL b).mp hb r hr).symm))
    obtain ⟨p, hp⟩ : ∃ p, y.val p ≠ a.val p := by
      by_contra h
      push Not at h
      exact hy (Subtype.ext (funext h) ▸ ha)
    have hrest := agree_of_adj_of_ne hya hp
    by_cases hp0 : p = 0
    · exact hy ((memL y).mpr fun r hr => (hrest r (hp0 ▸ hr)).trans ((memL a).mp ha r hr))
    have y0 : y.val 0 ≠ b.val 0 := by
      rw [hrest 0 (Ne.symm hp0)]; exact hab0
    have hp' := agree_of_adj_of_ne hyb y0 p hp0
    exact hp (hp'.trans (((memL b).mp hb p hp0).trans ((memL a).mp ha p hp0).symm))
  have nbrL : ∀ a ∈ L, arr_adjacent a v → a = u := by
    intro a ha hav
    by_contra hau
    have a0 : a.val 0 ≠ v.val 0 := by
      rw [vne 0 h01]
      exact fun h => hau (Subtype.ext (funext fun r => by
        by_cases hr : r = 0
        · rw [hr]; exact h
        · exact (memL a).mp ha r hr))
    have := agree_of_adj_of_ne hav a0 1 h10
    exact v1u (this.symm.trans ((memL a).mp ha 1 h10))
  refine ⟨S, hScard, ?_, ?_, ?_⟩
  · have hsum := card_edgeBdry_add_inner S
    rw [hScard, show j + 2 + m - (j + 2) = m by omega] at hsum
    have hv' : nbrs v ∩ S = {u} := by
      ext z
      rw [mem_inter, memN, mem_singleton, hS, mem_insert]
      constructor
      · rintro ⟨h, rfl | hz⟩
        · exact absurd h (arr_adjacent_irrefl _)
        · exact nbrL z hz (arr_adjacent_symm h)
      · rintro rfl
        exact ⟨arr_adjacent_symm huv, Or.inr huL⟩
    have hline : ∀ a ∈ L, a ≠ u → nbrs a ∩ S = L.erase a := by
      intro a ha hau
      ext z
      rw [mem_inter, memN, mem_erase, hS, mem_insert]
      constructor
      · rintro ⟨h, rfl | hz⟩
        · exact absurd (nbrL a ha h) hau
        · exact ⟨fun e => arr_adjacent_irrefl a (e ▸ h), hz⟩
      · rintro ⟨hne, hz⟩
        exact ⟨lineAdj a ha z hz hne.symm, Or.inr hz⟩
    have hu' : nbrs u ∩ S = insert v (L.erase u) := by
      ext z
      rw [mem_inter, memN, hS, mem_insert, mem_insert, mem_erase]
      constructor
      · rintro ⟨h, rfl | hz⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun e => arr_adjacent_irrefl u (e ▸ h), hz⟩
      · rintro (rfl | ⟨hne, hz⟩)
        · exact ⟨huv, Or.inl rfl⟩
        · exact ⟨lineAdj u huL z hz hne.symm, Or.inr hz⟩
    have hinner : ∑ x ∈ S, (nbrs x ∩ S).card = m * m + m + 2 := by
      conv_lhs => arg 1; rw [hS]
      rw [sum_insert hvL, hv', card_singleton, ← add_sum_erase L _ huL, hu',
        card_insert_of_notMem (fun h => hvL (mem_of_mem_erase h)),
        card_erase_of_mem huL, hLcard,
        sum_congr rfl (g := fun _ => m) (fun a ha => by
          rw [hline a (mem_of_mem_erase ha) (ne_of_mem_erase ha),
            card_erase_of_mem (mem_of_mem_erase ha), hLcard]
          rfl),
        sum_const, card_erase_of_mem huL, hLcard, smul_eq_mul]
      simp only [Nat.add_sub_cancel]
      ring
    rw [hinner] at hsum
    have e : (m + 2) * ((j + 2) * m) + 2 =
        (m + 1) * ((j + 2 - 1) * m) + (j + 2) * m + (m * m + m + 2) := by
      rw [show j + 2 - 1 = j + 1 by omega]
      ring
    have h2 : 2 ≤ (m + 1) * ((j + 2 - 1) * m) + (j + 2) * m := by
      have : 2 ≤ (j + 2) * m := le_trans (by omega) (Nat.mul_le_mul_left (j + 2) hm)
      omega
    omega
  · have toU : ∀ x ∈ S, ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x u ∧
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) u x := by
      intro x hx
      have huS : u ∈ S := mem_insert_of_mem huL
      by_cases hxu : x = u
      · rw [hxu]; exact ⟨.refl, .refl⟩
      have hadj : arr_adjacent x u := by
        rcases mem_insert.mp hx with h | h
        · rw [h]; exact arr_adjacent_symm huv
        · exact lineAdj x h u huL hxu
      exact ⟨.single ⟨hadj, hx, huS⟩, .single ⟨arr_adjacent_symm hadj, huS, hx⟩⟩
    exact fun x hx y hy => (toU x hx).1.trans (toU y hy).2
  · intro y hy
    have hyv : y ≠ v := fun h => hy (h ▸ mem_insert_self _ _)
    have hyL : y ∉ L := fun h => hy (mem_insert_of_mem h)
    have one : (nbrs y ∩ L).card ≤ 1 := card_le_one.mpr fun a ha b hb => by
      rw [mem_inter, memN] at ha hb
      exact offLine y hyL a ha.2 b hb.2 ha.1 hb.1
    refine ⟨?_, fun hm1 => ?_⟩
    · have hsub : nbrs y ∩ S ⊆ insert v (nbrs y ∩ L) := by
        intro z hz
        rw [mem_inter, hS, mem_insert] at hz
        rcases hz.2 with h | h
        · exact mem_insert.mpr (Or.inl h)
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hz.1, h⟩)
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [mem_inter, memN, hS, mem_insert] at ha hb
    -- With one spare letter, no outside word sees both the line and the pendant.
    have both : ∀ x ∈ L, arr_adjacent y x → arr_adjacent y v → False := by
      intro x hx hyx hyv'
      obtain ⟨p, hp⟩ : ∃ p, y.val p ≠ x.val p := by
        by_contra h
        push Not at h
        exact hyL (Subtype.ext (funext h) ▸ hx)
      have hrest := agree_of_adj_of_ne hyx hp
      have hp0 : p ≠ 0 := fun h =>
        hyL ((memL y).mpr fun r hr => (hrest r (h ▸ hr)).trans ((memL x).mp hx r hr))
      have y0 : y.val 0 = x.val 0 := hrest 0 (Ne.symm hp0)
      -- A letter outside `0, …, k-1` is the single spare one.
      have spare : ∀ z : Fin (j + 2 + m), j + 2 ≤ z.val → z.val = j + 2 := fun z h => by
        have := z.isLt
        omega
      by_cases hxu : x = u
      · rw [hxu] at hrest hp y0
        have y0v : y.val 0 = v.val 0 := y0.trans (vne 0 h01).symm
        by_cases hp1 : p = 1
        · rw [hp1] at hrest hp
          have hbig : j + 2 ≤ (y.val 1).val := by
            by_contra hlt
            push Not at hlt
            have hr : (⟨(y.val 1).val, hlt⟩ : Fin (j + 2)) ≠ 1 := fun h => by
              have e1 := congrArg Fin.val h
              exact hp (Fin.ext (by rw [u1]; simpa using e1))
            have h2 := hrest _ hr
            have h3 : y.val ⟨(y.val 1).val, hlt⟩ = y.val 1 := h2.trans (by
              apply Fin.ext
              simp [hu, base])
            exact hr (y.property h3)
          refine hyv (Subtype.ext (funext fun r => ?_))
          by_cases hr : r = 1
          · rw [hr]; exact Fin.ext (by rw [v1]; exact spare _ hbig)
          · rw [vne r hr]; exact hrest r hr
        · have y1 : y.val 1 ≠ v.val 1 := by
            rw [hrest 1 (Ne.symm hp1)]; exact v1u.symm
          have h := agree_of_adj_of_ne hyv' y1 p hp1
          exact hp (h.trans (vne p hp1))
      · have x0 : x.val 0 ≠ u.val 0 := fun h => hxu (Subtype.ext (funext fun r => by
          by_cases hr : r = 0
          · rw [hr]; exact h
          · exact (memL x).mp hx r hr))
        have hbig : j + 2 ≤ (x.val 0).val := by
          by_contra hlt
          push Not at hlt
          have hr : (⟨(x.val 0).val, hlt⟩ : Fin (j + 2)) ≠ 0 := fun h => by
            have e1 := congrArg Fin.val h
            exact x0 (Fin.ext (by rw [u0]; simpa using e1))
          have h2 := (memL x).mp hx _ hr
          have h3 : x.val ⟨(x.val 0).val, hlt⟩ = x.val 0 := h2.trans (by
            apply Fin.ext
            simp [hu, base])
          exact hr (x.property h3)
        have y0v : y.val 0 ≠ v.val 0 := by
          rw [y0, vne 0 h01]; exact x0
        have h := agree_of_adj_of_ne hyv' y0v 1 h10
        have : y.val 1 = y.val 0 := h.trans (Fin.ext (by
          rw [v1, y0]; exact (spare _ hbig).symm))
        exact h10 (y.property this)
    rcases ha.2 with ha2 | ha2 <;> rcases hb.2 with hb2 | hb2
    · rw [ha2, hb2]
    · exact (both b hb2 hb.1 (ha2 ▸ ha.1)).elim
    · exact (both a ha2 ha.1 (hb2 ▸ hb.1)).elim
    · exact offLine y hyL a ha2 b hb2 ha.1 hb.1

end Witness

/-! ## The cut theorem -/

/-- **`λ_(m+1)(A(k+m, k)) = (m+1)(k-1)m + km - 2`** for all `k ≥ 2` and `m ≥ 1`. -/
theorem next_extra_edge_connectivity (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        IsExtraEdgeCut (m + 1) F ∧ F.card = c}
      ((m + 1) * ((k - 1) * m) + k * m - 2) := by
  classical
  set N := (k + m).descFactorial k with hN
  have hV : Fintype.card (ArrVertex (k + m) k) = N := card_arrVertex _ _
  have hNbig : 2 * (m + 2) ≤ N := by
    have h1 : (m + 2) * (m + 1) ≤ N := by
      rw [hN, show k + m = (m + 1 + (k - 2)) + 1 by omega,
        show k = (k - 2) + 1 + 1 by omega, Nat.succ_descFactorial_succ]
      have h2 : m + 1 ≤ (m + 1 + (k - 2)).descFactorial (k - 2 + 1) := by
        rcases Nat.eq_zero_or_pos (k - 2) with h | h
        · rw [h]; simp
        · refine le_trans ?_ (Nat.descFactorial_le (k - 2 + 1)
            (show m + (k - 2) ≤ m + 1 + (k - 2) by omega))
          exact le_trans (Nat.le_mul_of_pos_right _ hm) (desc_two m (k - 2) h)
      rw [show k - 2 + 1 + 1 - 2 = k - 2 by omega]
      exact Nat.mul_le_mul (by omega) h2
    nlinarith
  refine ⟨?_, fun c hc => ?_⟩
  swap
  · obtain ⟨F, ⟨⟨x, y, hxy⟩, hcomp⟩, rfl⟩ := hc
    set C := survivingComp F x with hC
    have hCy : survivingComp F y ⊆ univ \ C := by
      intro z hz
      refine mem_sdiff.mpr ⟨mem_univ _, fun hx => hxy ?_⟩
      exact (mem_filter.mp hx).2.trans (surviving_symm F (mem_filter.mp hz).2)
    have hC_ge : m + 2 ≤ C.card := hcomp x
    have hCc_ge : m + 2 ≤ (univ \ C).card := (hcomp y).trans (card_le_card hCy)
    set S := if 2 * C.card ≤ N then C else univ \ C with hSdef
    have hS_lo : m + 2 ≤ S.card := by
      rw [hSdef]; split_ifs <;> assumption
    have hS_half : 2 * S.card ≤ N := by
      rw [hSdef]
      split_ifs with hle
      · exact hle
      · rw [card_sdiff_of_subset (subset_univ _), card_univ, hV]; omega
    have hbdry : (edgeBdry S).card ≤ F.card := by
      refine card_le_card_of_injOn (fun uv => s(uv.1, uv.2)) ?_ ?_
      · rintro ⟨u, v⟩ huv
        simp only [edgeBdry, mem_coe, mem_filter, mem_product, mem_sdiff, mem_univ,
          true_and] at huv ⊢
        by_contra hnotF
        have hsurv : survivingAdj F u v := ⟨huv.2, hnotF⟩
        rw [hSdef] at huv
        split_ifs at huv with hle
        · exact huv.1.2 (mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp huv.1.1).2.trans (.single hsurv)⟩)
        · have hvC : v ∈ C := by simpa using huv.1.2
          have huC : u ∉ C := (mem_sdiff.mp huv.1.1).2
          exact huC (mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp hvC).2.trans (.single (survivingAdj_symm F hsurv))⟩)
      · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
        rw [mem_coe] at h₁ h₂
        have hu₁ : u₁ ∈ S := (mem_product.mp (mem_filter.mp h₁).1).1
        have hv₂ : v₂ ∉ S := (mem_sdiff.mp (mem_product.mp (mem_filter.mp h₂).1).2).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd hu₁ hv₂
    exact (next_window_bound m hm k hk _ rfl S hS_lo hS_half).trans hbdry
  -- A set of size `m + 2` with the right boundary and large connected sides.
  obtain ⟨S, hS, hbd, hin, hout⟩ : ∃ S : Finset (ArrVertex (k + m) k), S.card = m + 2 ∧
      (edgeBdry S).card = (m + 1) * ((k - 1) * m) + k * m - 2 ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x y) ∧
      (∀ x ∉ S, ∃ T : Finset (ArrVertex (k + m) k), m + 2 ≤ T.card ∧ Disjoint T S ∧
        ∀ y ∈ T, ReflTransGen (fun a b => arr_adjacent a b ∧ a ∉ S ∧ b ∉ S) x y) := by
    rcases eq_or_lt_of_le hk with h2 | h3
    · subst h2
      -- For `k = 2` the row filling of `m + 2` words has both sides connected.
      have hn : 3 ≤ 2 + m := by omega
      have hVV : (2 + m) * (2 + m - 1) = N := by
        rw [hN, show 2 + m = m + 2 by omega, show m + 2 - 1 = m + 1 by omega]
        simp [Nat.descFactorial_succ, Nat.mul_comm]
      obtain ⟨S, hS, hW, hin, hout⟩ := Arrangement.A2Profile.exists_rowFilled hn (m + 2)
        (by omega)
      refine ⟨S, hS, ?_, hin, fun x hx => ?_⟩
      · have h := Arrangement.A2Profile.card_edgeBdry_eq S
        rw [hS, hW] at h
        have hp : Arrangement.A2Profile.profile (2 + m) (m + 2) =
            Arrangement.A2Profile.gq ((m : ℤ) + 2) 1 1 := by
          rw [Arrangement.A2Profile.profile_eq (2 + m) (m + 2) (by omega) 1 1 (by norm_num)
            (by norm_num) (by push_cast; omega) (by push_cast; ring)]
          congr 1
          push_cast
          ring
        rw [hp] at h
        unfold Arrangement.A2Profile.gq at h
        rw [min_eq_left (by omega)] at h
        have : ((edgeBdry S).card : ℤ) = (m + 1) * m + 2 * m - 2 := by
          rw [h]; push_cast; ring
        have h2 : 2 ≤ (m + 1) * m + 2 * m := by omega
        have e : ((2 - 1) * m : ℕ) = m := by omega
        rw [e]
        have : (((m + 1) * m + 2 * m - 2 : ℕ) : ℤ) = (edgeBdry S).card := by
          rw [Nat.cast_sub h2, this]
          push_cast
          ring
        exact_mod_cast this.symm
      · have hx' : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hx⟩
        refine ⟨univ \ S, ?_, sdiff_disjoint, fun y hy => ?_⟩
        · rw [card_sdiff_of_subset (subset_univ _), card_univ, hV, hS]; omega
        · exact ReflTransGen.mono (fun a b hab =>
            ⟨hab.1, (mem_sdiff.mp hab.2.1).2, (mem_sdiff.mp hab.2.2).2⟩) x y (hout x hx' y hy)
    · obtain ⟨S, hS, hbd, hin, hfew⟩ := exists_line_pendant m k hm hk
      refine ⟨S, hS, hbd, hin, fun x hx => ?_⟩
      refine ⟨insert x (nbrs x \ S), ?_, ?_, fun y hy => ?_⟩
      · have hx0 : x ∉ nbrs x \ S := fun h =>
          arr_adjacent_irrefl x (mem_filter.mp (mem_sdiff.mp h).1).2
        have h1 := card_sdiff_add_card_inter (nbrs x) S
        rw [card_nbrs, show k + m - k = m by omega] at h1
        rw [card_insert_of_notMem hx0]
        obtain ⟨h2, h1'⟩ := hfew x hx
        have h3m : 3 * m ≤ k * m := Nat.mul_le_mul_right _ h3
        by_cases hm1 : m = 1
        · have := h1' hm1
          omega
        · omega
      · refine disjoint_left.mpr fun y hy => ?_
        rcases mem_insert.mp hy with h | h
        · exact h ▸ hx
        · exact (mem_sdiff.mp h).2
      · rcases mem_insert.mp hy with h | h
        · rw [h]
        · obtain ⟨hn, hyS⟩ := mem_sdiff.mp h
          exact .single ⟨(mem_filter.mp hn).2, hx, hyS⟩
  set F := (edgeBdry S).image (fun uv => s(uv.1, uv.2)) with hFdef
  have memB : ∀ u v, (u, v) ∈ edgeBdry S ↔ (u ∈ S ∧ v ∉ S) ∧ arr_adjacent u v := by
    intro u v
    simp only [edgeBdry, mem_filter, mem_product, mem_sdiff, mem_univ, true_and]
  have hFcard : F.card = (edgeBdry S).card := by
    refine card_image_of_injOn ?_
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    rw [mem_coe, memB] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₁.1.1 h₂.1.2
  have hcross : ∀ a b, arr_adjacent a b → (s(a, b) ∈ F ↔ ¬(a ∈ S ↔ b ∈ S)) := by
    intro a b hab
    constructor
    · intro hm'
      obtain ⟨⟨u, v⟩, huv, he⟩ := mem_image.mp hm'
      rw [memB] at huv
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun h => huv.1.2 (h.mp huv.1.1)
      · exact fun h => huv.1.2 (h.mpr huv.1.1)
    · intro hne
      by_cases ha : a ∈ S
      · exact mem_image.mpr ⟨(a, b), (memB _ _).mpr
          ⟨⟨ha, fun hb => hne (iff_of_true ha hb)⟩, hab⟩, rfl⟩
      · have hb : b ∈ S := by
          by_contra hb
          exact hne (iff_of_false ha hb)
        exact mem_image.mpr ⟨(b, a), (memB _ _).mpr ⟨⟨hb, ha⟩, arr_adjacent_symm hab⟩,
          Sym2.eq_swap⟩
  have hinv : ∀ a b, ReflTransGen (survivingAdj F) a b → (a ∈ S ↔ b ∈ S) := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ h ih =>
      refine ih.trans ?_
      by_contra hne
      exact h.2 ((hcross _ _ h.1).mpr hne)
  refine ⟨F, ⟨?_, fun x => ?_⟩, hFcard.trans hbd⟩
  · obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨y, hy⟩ : (univ \ S).Nonempty := card_pos.mp (by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hV]; omega)
    exact ⟨x, y, fun hxy => (mem_sdiff.mp hy).2 ((hinv x y hxy).mp hx)⟩
  · by_cases hx : x ∈ S
    · have : S ⊆ survivingComp F x := fun y hy =>
        mem_filter.mpr ⟨mem_univ _, ReflTransGen.mono (fun a b hab =>
          ⟨hab.1, fun h => (hcross a b hab.1).mp h (iff_of_true hab.2.1 hab.2.2)⟩) x y
          (hin x hx y hy)⟩
      have := card_le_card this
      omega
    · obtain ⟨T, hT, hTS, hconn⟩ := hout x hx
      have : T ⊆ survivingComp F x := fun y hy =>
        mem_filter.mpr ⟨mem_univ _, ReflTransGen.mono (fun a b hab =>
          ⟨hab.1, fun h => (hcross a b hab.1).mp h (iff_of_false hab.2.1 hab.2.2)⟩) x y
          (hconn y hy)⟩
      have := card_le_card this
      omega

end Arrangement.EdgeConnectivity

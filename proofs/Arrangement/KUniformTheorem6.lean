import Arrangement.KUniformSlope
import Arrangement.EseqRealBounds

namespace Arrangement
open Finset Classical

noncomputable section

/-- The defect of the empty set is `0`. This is a local restatement of
`defect_empty` from `FractureGap`, which this file does not import; the prime
distinguishes the two. -/
lemma defect_empty' {n k : ℕ} :
    Claims.PaperLevel.defect (∅ : Finset (ArrVertex n k)) = 0 := by
  unfold Claims.PaperLevel.defect
  simp

lemma sliceAt_filter_last_ne {n K : ℕ} (T : Finset (ArrVertex n (K + 1)))
    (s0 s : Fin n) (hs : s ≠ s0) :
    sliceAt (T.filter (fun v => ¬ lastSym v = s0)) s = sliceAt T s := by
  unfold sliceAt
  have hset : (T.filter (fun v => ¬ lastSym v = s0)).filter
      (fun v => lastSym v = s) = T.filter (fun v => lastSym v = s) := by
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hv, hne⟩, heq⟩
      exact ⟨hv, heq⟩
    · rintro ⟨hv, heq⟩
      exact ⟨⟨hv, by rw [heq]; exact hs⟩, heq⟩
  rw [hset]

lemma sliceAt_filter_last_eq_empty {n K : ℕ} (T : Finset (ArrVertex n (K + 1)))
    (s0 : Fin n) :
    sliceAt (T.filter (fun v => ¬ lastSym v = s0)) s0 = ∅ := by
  unfold sliceAt
  have h : (T.filter (fun v => ¬ lastSym v = s0)).filter
      (fun v => lastSym v = s0) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    rw [Finset.mem_filter, Finset.mem_filter] at hv
    exact hv.1.2 hv.2
  rw [h]
  simp


lemma appendLast_mem_slice {n k : ℕ} {S : Finset (ArrVertex n (k + 1))}
    {s : Fin n} {q : ArrVertex n k} (hq : q ∈ sliceAt S s) :
    appendLast q s (sliceAt_avoids S s hq) ∈ S := by
  obtain ⟨v, hv, hlast, hproj⟩ := (mem_sliceAt).mp hq
  have hvAvoid : Avoids s q := by
    rw [← hlast, ← hproj]
    exact avoids_lastSym_projLast v
  have hv' : appendLast q s hvAvoid = v := by
    have h := appendLast_projLast v
    simpa [hproj, hlast] using h
  have hp : appendLast q s (sliceAt_avoids S s hq) =
      appendLast q s hvAvoid := appendLast_proof_irrel q s _ _
  rw [hp, hv']
  exact hv

lemma slice_filter_exceptions_le {n k : ℕ}
    (T : Finset (ArrVertex n (k + 1))) (s0 : Fin n) (c : Fin k) (s : Fin n) :
    ((sliceAt T s0).filter (fun q => ¬ q.1 c = s)).card ≤
      (T.filter (fun v => ¬ v.1 c.castSucc = s)).card := by
  classical
  by_cases hT : T.Nonempty
  · let v0 : ArrVertex n (k + 1) := Classical.choose hT
    let f : ArrVertex n k → ArrVertex n (k + 1) := fun q =>
      if hq : q ∈ sliceAt T s0 then
        appendLast q s0 (sliceAt_avoids T s0 hq)
      else v0
    have hmaps : Set.MapsTo f
        ↑((sliceAt T s0).filter (fun q => ¬ q.1 c = s))
        ↑(T.filter (fun v => ¬ v.1 c.castSucc = s)) := by
      intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      obtain ⟨hqslice, hqne⟩ := hq
      rw [Finset.mem_coe, Finset.mem_filter]
      dsimp [f]
      rw [dite_eq_left hqslice]
      constructor
      · exact appendLast_mem_slice hqslice
      · rw [appendLast_castSucc]
        exact hqne
    have hinj : Set.InjOn f
        ↑((sliceAt T s0).filter (fun q => ¬ q.1 c = s)) := by
      intro q hq q' hq' heq
      rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
      dsimp [f] at heq
      rw [dite_eq_left hq.1] at heq
      rw [dite_eq_left hq'.1] at heq
      have hproj := congrArg projLast heq
      simpa using hproj
    exact Finset.card_le_card_of_injOn f hmaps hinj
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    simp [sliceAt]

lemma logb_two_div_eight {R : ℝ} (hR : 0 < R) :
    Real.logb 2 (R / 8) = Real.logb 2 R - 3 := by
  unfold Real.logb
  have hlog2 : Real.log 2 ≠ 0 :=
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_div hR.ne' (by norm_num : (8 : ℝ) ≠ 0), hlog8]
  field_simp [hlog2]

lemma two_mul_E_add_le_real {R w : ℕ} (hR : 0 < R) (hw : 8 * w < R) :
    (2 : ℝ) * ((E_seq w : ℝ) + (w : ℝ)) ≤
      (Real.logb 2 (R : ℝ) - 1) * (w : ℝ) := by
  rcases Nat.eq_zero_or_pos w with rfl | hwpos
  · simp [E_seq]
  · have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hwposR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hwpos
    have hw8 : (8 : ℝ) * (w : ℝ) < (R : ℝ) := by exact_mod_cast hw
    have hlt : (w : ℝ) < (R : ℝ) / 8 := by nlinarith
    have hloglt := Real.logb_lt_logb (b := 2) (by norm_num : (1:ℝ) < 2)
      hwposR hlt
    rw [logb_two_div_eight hRpos] at hloglt
    have hE := E_seq_upper_real w
    have hmul := mul_lt_mul_of_pos_left hloglt hwposR
    nlinarith [hE, hmul, hwposR]

/-- Splitting a last-coordinate symbol from a set does not increase the defect
by more than the number of remaining points (up to the defect of the slice). -/
lemma defect_filter_last_le {n K : ℕ} (T : Finset (ArrVertex n (K + 1)))
    (s0 : Fin n) :
    Claims.PaperLevel.defect T ≤
      Claims.PaperLevel.defect (sliceAt T s0) +
      Claims.PaperLevel.defect (T.filter (fun v => ¬ lastSym v = s0)) +
      (T.filter (fun v => ¬ lastSym v = s0)).card := by
  classical
  let B := T.filter (fun v => ¬ lastSym v = s0)
  let P := (projectionPool T).card
  let PB := (projectionPool B).card
  have hrecT := defect_slice_recurrence T
  have hrecB := defect_slice_recurrence B
  have hsumB : ∑ s : Fin n, Claims.PaperLevel.defect (sliceAt B s) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
        Claims.PaperLevel.defect (sliceAt T s) := by
    have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin n)))
      (f := fun s => Claims.PaperLevel.defect (sliceAt B s))
      (Finset.mem_univ s0)
    rw [← hsplit]
    rw [sliceAt_filter_last_eq_empty]
    rw [defect_empty', zero_add]
    apply Finset.sum_congr rfl
    intro s hs
    have hne : s ≠ s0 := (Finset.mem_erase.mp hs).1
    rw [sliceAt_filter_last_ne T s0 s hne]
  have hsumT : ∑ s : Fin n, Claims.PaperLevel.defect (sliceAt T s) =
      Claims.PaperLevel.defect (sliceAt T s0) +
        ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
          Claims.PaperLevel.defect (sliceAt T s) := by
    exact (Finset.add_sum_erase (s := (Finset.univ : Finset (Fin n)))
      (f := fun s => Claims.PaperLevel.defect (sliceAt T s))
      (Finset.mem_univ s0)).symm
  have hA : (T.filter (fun v => lastSym v = s0)).card = (sliceAt T s0).card :=
    (card_sliceAt T s0).symm
  have hTcard : T.card = (T.filter (fun v => lastSym v = s0)).card + B.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := T) (p := fun v => lastSym v = s0)
    simpa [B] using h.symm
  have hP : (sliceAt T s0).card ≤ P := card_sliceAt_le_pool T s0
  have hPB : PB ≤ B.card := card_pool_le B
  -- rewrite recurrences and combine
  unfold Claims.PaperLevel.defect at *
  rw [hrecT, hrecB, hsumB, hsumT]
  dsimp [P, PB, B] at *
  omega

theorem defect_le_dominated (k : ℕ) :
    ∀ {n : ℕ} (R : ℕ) (_hRpos : 0 < R)
      (_hRlog : 1 ≤ Real.logb 2 (R : ℝ))
      (T : Finset (ArrVertex n k)) (_hT : T.card ≤ R)
      (_hdom : ∀ c : Fin k, ∃ s : Fin n,
        8 * (T.filter (fun v => ¬ v.1 c = s)).card < R),
      (2 : ℝ) * (Claims.PaperLevel.defect T : ℝ) ≤
        (Real.logb 2 (R : ℝ) - 1) * (T.card : ℝ) := by
  induction k with
  | zero =>
      intro n R _ _ T _ _
      have hd : Claims.PaperLevel.defect T = 0 := by
        unfold Claims.PaperLevel.defect
        simp [sum_unique_roots]
      rw [hd]
      have hcard : (0 : ℝ) ≤ (T.card : ℝ) := by positivity
      have hcoef : 0 ≤ Real.logb 2 (R : ℝ) - 1 := by linarith
      simpa using mul_nonneg hcoef hcard
  | succ k ih =>
      intro n R hRpos hRlog T hT hdom
      classical
      obtain ⟨s0, hws⟩ := hdom (Fin.last k)
      let B : Finset (ArrVertex n (k + 1)) :=
        T.filter (fun v => ¬ lastSym v = s0)
      let w : ℕ := B.card
      have hwR : 8 * w < R := by
        have hw_eq : w = (T.filter (fun v => ¬ v.1 (Fin.last k) = s0)).card := by
          dsimp [w, B]
          rfl
        rw [hw_eq]
        exact hws
      let A : Finset (ArrVertex n k) := sliceAt T s0
      have hsplit : T.card = A.card + w := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := T) (p := fun v => lastSym v = s0)
        have hslice : A.card = (T.filter (fun v => lastSym v = s0)).card :=
          card_sliceAt T s0
        dsimp [A, B, w] at *
        dsimp [lastSym] at *
        omega
      have hAmean : A.card ≤ R := by omega
      have hdomA : ∀ c : Fin k, ∃ s : Fin n,
          8 * (A.filter (fun q => ¬ q.1 c = s)).card < R := by
        intro c
        obtain ⟨s, hs⟩ := hdom c.castSucc
        refine ⟨s, ?_⟩
        have hle := slice_filter_exceptions_le T s0 c s
        dsimp [A] at hle ⊢
        omega
      have ihA := ih R hRpos hRlog A hAmean hdomA
      have hdef_le := defect_filter_last_le T s0
      have hdefB : (Claims.PaperLevel.defect B : ℝ) ≤ (E_seq w : ℝ) := by
        have h := defect_le_E_seq B
        have hw_cast : ((E_seq B.card : ℕ) : ℝ) = (E_seq w : ℝ) := by
          dsimp [w]
        exact_mod_cast h
      have hbound_w := two_mul_E_add_le_real hRpos hwR
      -- cast hdef_le to real
      have hdef_real : (Claims.PaperLevel.defect T : ℝ) ≤
          (Claims.PaperLevel.defect A : ℝ) +
            (Claims.PaperLevel.defect B : ℝ) + (w : ℝ) := by
        have h' : Claims.PaperLevel.defect T ≤
            Claims.PaperLevel.defect A + Claims.PaperLevel.defect B + w := by
          simpa [A, B, w] using hdef_le
        exact_mod_cast h'
      have hcard_real : (T.card : ℝ) = (A.card : ℝ) + (w : ℝ) := by
        exact_mod_cast hsplit
      have hdefB' := hdefB
      -- combine
      have hbound_w' := hbound_w
      nlinarith [ihA, hdef_real, hdefB', hbound_w', hcard_real, hT]

lemma dominated_card_ge_nine {n K : ℕ} (S : Finset (ArrVertex n K))
    (hcard : 2 ≤ S.card)
    (hdom : ∀ c : Fin K, ∃ s : Fin n,
      8 * (S.filter (fun v => ¬ v.1 c = s)).card < S.card) :
    9 ≤ S.card := by
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hne_val : u.1 ≠ v.1 := by
    intro h
    exact huv (Subtype.ext h)
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hne_val
  obtain ⟨s, hs⟩ := hdom c
  have hpos : 0 < (S.filter (fun w => ¬ w.1 c = s)).card := by
    apply Finset.card_pos.mpr
    by_cases hus : u.1 c = s
    · refine ⟨v, Finset.mem_filter.mpr ⟨hv, ?_⟩⟩
      intro hvs
      exact hc (by rw [hus, hvs])
    · refine ⟨u, Finset.mem_filter.mpr ⟨hu, ?_⟩⟩
      intro hus'
      exact hus hus'
  omega

lemma dominated_starDefect_lower {n K : ℕ}
    (S : Finset (ArrVertex n K)) (hcard : 2 ≤ S.card)
    (hdom : ∀ c : Fin K, ∃ s : Fin n,
      8 * (S.filter (fun v => ¬ v.1 c = s)).card < S.card) :
    (29 : ℝ) / 100 * (S.card : ℝ) ≤ (starDefect S : ℝ) := by
  classical
  have hRge9 := dominated_card_ge_nine S hcard hdom
  have hRpos : 0 < S.card := by omega
  have hRlog : 1 ≤ Real.logb 2 (S.card : ℝ) := by
    have hRge2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ S.card)
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num : (1:ℝ) < 2)
      (by norm_num) hRge2
    rwa [logb_two_two] at h
  have hD := defect_le_dominated K S.card hRpos hRlog S le_rfl hdom
  have hDleE := defect_le_E_seq S
  have hstar : (starDefect S : ℝ) =
      (E_seq S.card : ℝ) - (Claims.PaperLevel.defect S : ℝ) := by
    have h := starDefect_add_defect S
    have hcast : (starDefect S : ℝ) + (Claims.PaperLevel.defect S : ℝ) =
        (E_seq S.card : ℝ) := by exact_mod_cast h
    linarith
  have hE := E_seq_lower_real S.card
  rw [hstar]
  nlinarith [hD, hE]

lemma E_seq_two_pow_pred {K : ℕ} (hK : 1 ≤ K) :
    E_seq (2 ^ K) = K * 2 ^ (K - 1) := by
  have h := E_seq_pow K
  have h2 : 2 ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have hEq : 2 * E_seq (2 ^ K) = 2 * (K * 2 ^ (K - 1)) := by
    rw [h, h2]
    ring
  exact Nat.mul_left_cancel (by norm_num : 0 < 2) hEq

lemma sigma_two_pow {K : ℕ} (hK : 1 ≤ K) :
    sigma K (2 ^ K) = K * 2 ^ (K - 1) := by
  have h2 : 2 ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have hband : 2 ^ K ≤ 3 * 2 ^ (K - 1) := by
    rw [h2]
    have hpos : 0 < 2 ^ (K - 1) := pow_pos (by norm_num) (K - 1)
    omega
  have hR1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have h := (sigma_add_E_seq_eq_iff hK hR1).2 hband
  rw [E_seq_two_pow_pred hK] at h
  have hmul : K * 2 ^ K = 2 * (K * 2 ^ (K - 1)) := by
    rw [h2]
    ring
  omega

lemma sigma_mul_pow_le {K : ℕ} (hK : 1 ≤ K) :
    ∀ n : ℕ, sigma K (n * 2 ^ K) ≤ n * (K * 2 ^ (K - 1)) := by
  intro n
  induction n with
  | zero => simp [sigma_zero]
  | succ n ih =>
      have hstep := sigma_add_le hK (n * 2 ^ K) (2 ^ K)
      have hpow := sigma_two_pow hK
      have hEq : (n + 1) * 2 ^ K = n * 2 ^ K + 2 ^ K := by
        rw [Nat.add_mul, one_mul]
      rw [hEq]
      calc sigma K (n * 2 ^ K + 2 ^ K)
          ≤ sigma K (n * 2 ^ K) + sigma K (2 ^ K) := hstep
        _ ≤ n * (K * 2 ^ (K - 1)) + K * 2 ^ (K - 1) :=
            Nat.add_le_add ih hpow.le
        _ = (n + 1) * (K * 2 ^ (K - 1)) := by ring

lemma sigma_le_three_quarters {K R : ℕ} (hK : 1 ≤ K) (hR : 2 ^ K ≤ R) :
    4 * sigma K R ≤ 3 * K * R := by
  classical
  let M := 2 ^ K
  let n := R / M
  let r := R % M
  have hMpos : 0 < M := pow_pos (by norm_num) K
  have hR_eq : R = n * M + r := by
    have h := Nat.div_add_mod R M
    rw [Nat.mul_comm M (R / M)] at h
    dsimp [n, r]
    omega
  have hrlt : r < M := by
    dsimp [r, M]
    exact Nat.mod_lt R (pow_pos (by norm_num) K)
  have hn1 : 1 ≤ n := by
    dsimp [n]
    exact Nat.div_pos (by omega) hMpos
  have hadd : sigma K R ≤ sigma K (n * M) + sigma K r := by
    rw [hR_eq]
    exact sigma_add_le hK (n * M) r
  have hsigM : sigma K (n * M) ≤ n * (K * 2 ^ (K - 1)) := by
    dsimp [M]
    exact sigma_mul_pow_le hK n
  have hsigr : sigma K r ≤ K * r := sigma_le_mul K r
  have hM : M = 2 ^ K := rfl
  have hRcast : R = n * M + r := hR_eq
  have hKpos : 1 ≤ K := hK
  -- arithmetic
  have hmain : 4 * sigma K R ≤ 4 * (n * (K * 2 ^ (K - 1)) + K * r) := by
    omega
  -- show 4*(...) ≤ 3*K*(n*M+r)
  have hM2 : M = 2 * 2 ^ (K - 1) := by
    dsimp [M]
    conv_lhs => rw [show K = (K - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have hmul : 4 * (n * (K * 2 ^ (K - 1)) + K * r) =
      2 * n * K * M + 4 * K * r := by
    rw [hM2]
    ring
  have hkr : K * r ≤ n * K * M := by
    have hrM : r ≤ n * M := by
      have h1 : r ≤ M := le_of_lt hrlt
      have h2 : M ≤ n * M := Nat.le_mul_of_pos_left M hn1
      omega
    calc K * r ≤ K * (n * M) := Nat.mul_le_mul_left K hrM
      _ = n * K * M := by ring
  have htarget : 3 * K * R = 3 * n * K * M + 3 * K * r := by
    rw [hR_eq]
    ring
  have hstep : 2 * n * K * M + 4 * K * r ≤
      2 * n * K * M + 3 * K * r + n * K * M := by
    calc 2 * n * K * M + 4 * K * r
        = 2 * n * K * M + (3 * K * r + K * r) := by ring
      _ ≤ 2 * n * K * M + (3 * K * r + n * K * M) :=
          Nat.add_le_add_left (Nat.add_le_add_left hkr (3 * K * r)) _
      _ = 2 * n * K * M + 3 * K * r + n * K * M := by ring
  calc 4 * sigma K R
      ≤ 4 * (n * (K * 2 ^ (K - 1)) + K * r) := hmain
    _ = 2 * n * K * M + 4 * K * r := hmul
    _ ≤ 2 * n * K * M + 3 * K * r + n * K * M := hstep
    _ = 3 * n * K * M + 3 * K * r := by ring
    _ = 3 * K * R := htarget.symm

lemma dominated_unique_roots_lower {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K))
    (hdom : ∀ c : Fin K, ∃ s : Fin n,
      8 * (S.filter (fun v => ¬ v.1 c = s)).card < S.card) :
    ∀ c : Fin K, 7 * S.card < 8 * unique_roots c S := by
  classical
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  intro c
  obtain ⟨s, hs⟩ := hdom c
  have hpart := Finset.card_filter_add_card_filter_not
    (s := S) (p := fun v => v.1 c = s)
  have hrotroot : unique_roots (Fin.last K') (rotToLast c S) =
      unique_roots c S := by
    unfold rotToLast
    rw [unique_roots_perm]
    have hswap : (Equiv.swap (Fin.last K') c) (Fin.last K') = c :=
      Equiv.swap_apply_left _ _
    rw [hswap]
  have hslice_le : (sliceAt (rotToLast c S) s).card ≤ unique_roots c S := by
    rw [← hrotroot, unique_roots_last_eq_card_pool]
    exact card_sliceAt_le_pool (rotToLast c S) s
  rw [card_sliceAt_rotToLast] at hslice_le
  have hbound : 7 * S.card < 8 * (S.filter (fun v => v.1 c = s)).card := by
    omega
  exact lt_of_lt_of_le hbound (Nat.mul_le_mul_left 8 hslice_le)

theorem dominated_delta_lower {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K))
    (hdom : ∀ c : Fin K, ∃ s : Fin n,
      8 * (S.filter (fun v => ¬ v.1 c = s)).card < S.card)
    (hRpow : 2 ^ K ≤ S.card) :
    K * S.card ≤ 8 * (sum_unique_roots S - sigma K S.card) := by
  classical
  have hroots := dominated_unique_roots_lower hK S hdom
  have hsumle : (Finset.univ : Finset (Fin K)).sum
      (fun _ => 7 * S.card + 1) ≤
      (Finset.univ : Finset (Fin K)).sum
        (fun c => 8 * unique_roots c S) := by
    apply Finset.sum_le_sum
    intro c hc
    have h := hroots c
    omega
  have hsumK : K * (7 * S.card + 1) ≤ 8 * sum_unique_roots S := by
    calc K * (7 * S.card + 1)
        = (Finset.univ : Finset (Fin K)).sum (fun _ => 7 * S.card + 1) := by
          simp [Finset.sum_const]
      _ ≤ (Finset.univ : Finset (Fin K)).sum
            (fun c => 8 * unique_roots c S) := hsumle
      _ = 8 * sum_unique_roots S := by
          rw [sum_unique_roots_eq_sum, Finset.mul_sum]
  have hsig := sigma_le_three_quarters hK hRpow
  have hUge : sigma K S.card ≤ sum_unique_roots S :=
    sigma_le_sum_unique_roots S
  have hsig8 : 8 * sigma K S.card ≤ 6 * K * S.card := by nlinarith
  have hall : 8 * sigma K S.card + K * S.card ≤ 8 * sum_unique_roots S := by
    nlinarith
  rw [Nat.mul_sub_left_distrib]
  omega

end

end Arrangement

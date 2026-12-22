import Arrangement.KUniformSlope
import Arrangement.EseqRealBounds
import Arrangement.FractureGap
import Arrangement.KappaTernaryClosed

namespace Arrangement
open Finset Classical

noncomputable section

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
    rw [defect_empty, zero_add]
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

/-! ## Auxiliary lemmas for Theorem 6 -/

lemma exists_mem_eq_foldr_max : ∀ (l : List ℕ), l ≠ [] →
    ∃ x ∈ l, x = l.foldr max 0
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: t, _ => by
      obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_foldr_max (b :: t) (by simp)
      have hfold : (a :: b :: t).foldr max 0 = max a ((b :: t).foldr max 0) := rfl
      rw [hfold]
      by_cases h : a ≤ x
      · refine ⟨x, by simp [hx], ?_⟩
        rw [← hxeq]
        exact (max_eq_right h).symm
      · refine ⟨a, by simp, ?_⟩
        have hlt : x ≤ a := le_of_not_ge h
        rw [← hxeq]
        exact (max_eq_left hlt).symm

lemma exists_sliceAt_card_eq_maxSliceSize {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (hn : 0 < n) :
    ∃ s : Fin n, (sliceAt S s).card = maxSliceSize S := by
  have hne : (List.finRange n).map (fun s => (sliceAt S s).card) ≠ [] := by
    intro hempty
    have hr : List.finRange n = [] := List.map_eq_nil_iff.mp hempty
    have : n = 0 := by simpa using congrArg List.length hr
    omega
  obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_foldr_max _ hne
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  refine ⟨s, ?_⟩
  dsimp [maxSliceSize]
  exact hxeq

lemma starDefect_restrictFinset {m k : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k)) (hQ : ∀ q ∈ Q, Avoids s q) :
    starDefect (restrictFinset s Q hQ) = starDefect Q := by
  unfold starDefect Claims.PaperLevel.defect
  rw [card_restrictFinset, mdc_sum_unique_roots_restrictFinset]

private lemma ten_mul_add_five_le {n : ℕ} (hn : 4 ≤ n) :
    10 * n + 5 ≤ 9 * 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hpow : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
        have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [hpow]
      have hge : 10 ≤ 9 * 2 ^ (n - 1) := by omega
      omega

private lemma five_mul_sq_le_nine_pow_ge4 (d : ℕ) (hd4 : 4 ≤ d) :
    5 * d ^ 2 ≤ 9 * (2 ^ (d - 1) + 1) := by
  induction d, hd4 using Nat.le_induction with
  | base => norm_num
  | succ d hd4 ih =>
      have ha := ten_mul_add_five_le hd4
      have hpow : 2 ^ (d + 1 - 1) = 2 * 2 ^ (d - 1) := by
        have hsub : d + 1 - 1 = (d - 1) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [hpow]
      have hsq : 5 * (d + 1) ^ 2 = 5 * d ^ 2 + (10 * d + 5) := by ring
      rw [hsq]
      calc 5 * d ^ 2 + (10 * d + 5)
          ≤ 9 * (2 ^ (d - 1) + 1) + 9 * 2 ^ (d - 1) :=
              Nat.add_le_add ih ha
        _ = 9 * (2 * 2 ^ (d - 1) + 1) := by ring

private lemma five_mul_sq_le_nine_pow (d : ℕ) (hd1 : 1 ≤ d) :
    5 * d ^ 2 ≤ 9 * (2 ^ (d - 1) + 1) := by
  by_cases h4 : d ≤ 4
  · interval_cases d <;> norm_num
  · exact five_mul_sq_le_nine_pow_ge4 d (by omega)

/-- The elementary bound `5 * (clog₂ R)^2 ≤ 9 R` for `R ≥ 1`. -/
lemma five_mul_clog_sq_le_nine_mul {R : ℕ} (hR : 1 ≤ R) :
    5 * (Nat.clog 2 R) ^ 2 ≤ 9 * R := by
  set d := Nat.clog 2 R with hd
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hd1 : 1 ≤ d := by omega
    have hlow : 2 ^ (d - 1) < R := by
      have h := Nat.pow_lt_of_lt_clog (b := 2) (x := R) (y := d - 1)
        (by omega : d - 1 < Nat.clog 2 R)
      simpa [hd] using h
    have hRge : 2 ^ (d - 1) + 1 ≤ R := by omega
    have hmain := five_mul_sq_le_nine_pow d hd1
    calc 5 * d ^ 2 ≤ 9 * (2 ^ (d - 1) + 1) := hmain
      _ ≤ 9 * R := Nat.mul_le_mul_left 9 hRge

/-- If the largest slice has at most `7R/8` points and `R ≥ 2`, then the
`CL`-drop of slicing is at least `R/8`. -/
lemma clog_drop_ge_of_maxSlice {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (hR2 : 2 ≤ S.card)
    (hM : 8 * maxSliceSize S ≤ 7 * S.card) :
    S.card ≤ 8 * (S.card * Nat.clog 2 S.card -
      ∑ s : Fin n,
        (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card) := by
  classical
  set R := S.card with hR
  set d := Nat.clog 2 R with hd
  have hdpos : 1 ≤ d := Nat.clog_pos (by norm_num) hR2
  have hRpow : R ≤ 2 ^ d := Nat.le_pow_clog (by norm_num) R
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ]
    ring
  set h := 2 ^ (d - 1) with hh
  have hRh : R ≤ 2 * h := by omega
  have hsum_card : ∑ s : Fin n, (sliceAt S s).card = R := by
    dsimp [R]
    exact sum_card_sliceAt S
  have hcard_le_R : ∀ s : Fin n, (sliceAt S s).card ≤ R := by
    intro s
    rw [← hsum_card]
    exact Finset.single_le_sum (f := fun t : Fin n => (sliceAt S t).card)
      (fun t _ => Nat.zero_le _) (Finset.mem_univ s)
  have hsum_le_CL : ∑ s : Fin n,
      (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card ≤ R * d := by
    have hterm : ∀ s : Fin n,
        (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card ≤
          (sliceAt S s).card * d := by
      intro s
      apply Nat.mul_le_mul_left
      exact Nat.clog_mono_right 2 (hcard_le_R s)
    calc ∑ s : Fin n, (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card
        ≤ ∑ s : Fin n, (sliceAt S s).card * d := Finset.sum_le_sum (fun s _ => hterm s)
      _ = (∑ s : Fin n, (sliceAt S s).card) * d := by rw [Finset.sum_mul]
      _ = R * d := by rw [hsum_card]
  have hRd : R * d = R * (d - 1) + R := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [Nat.mul_add, mul_one]
  have hfinal : R + 8 * (∑ s : Fin n,
      (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card) ≤ 8 * (R * d) := by
    by_cases hlight : ∀ s : Fin n, (sliceAt S s).card ≤ h
    · have hterm : ∀ s : Fin n,
          (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card ≤
            (sliceAt S s).card * (d - 1) := by
        intro s
        apply Nat.mul_le_mul_left
        apply Nat.clog_le_of_le_pow
        exact hlight s
      have hsum_le : ∑ s : Fin n,
          (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card ≤ R * (d - 1) := by
        calc ∑ s : Fin n, (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card
            ≤ ∑ s : Fin n, (sliceAt S s).card * (d - 1) :=
                Finset.sum_le_sum (fun s _ => hterm s)
          _ = (∑ s : Fin n, (sliceAt S s).card) * (d - 1) := by rw [Finset.sum_mul]
          _ = R * (d - 1) := by rw [hsum_card]
      have h1 : R + 8 * (∑ s : Fin n,
          (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card) ≤
          R + 8 * (R * (d - 1)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 8 hsum_le) R
      have h2 : R + 8 * (R * (d - 1)) ≤ 8 * (R * d) := by
        rw [hRd, Nat.mul_add]
        omega
      exact h1.trans h2
    · push_neg at hlight
      obtain ⟨s0, hs0⟩ := hlight
      have hother_le : ∀ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
          (sliceAt S s).card ≤ h := by
        intro s hs
        by_contra hgt
        have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin n)))
          (f := fun s => (sliceAt S s).card) (Finset.mem_univ s0)
        have htot : (sliceAt S s0).card +
            ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0, (sliceAt S s).card = R := by
          rw [hsplit, hsum_card]
        have hsingle : (sliceAt S s).card ≤
            ∑ t ∈ (Finset.univ : Finset (Fin n)).erase s0, (sliceAt S t).card :=
          Finset.single_le_sum (f := fun t : Fin n => (sliceAt S t).card)
            (fun t _ => Nat.zero_le _) hs
        omega
      have hterm_other : ∀ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
          (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card ≤
            (sliceAt S s).card * (d - 1) := by
        intro s hs
        apply Nat.mul_le_mul_left
        apply Nat.clog_le_of_le_pow
        exact hother_le s hs
      have hsum_other : ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
          (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card ≤
          (∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0, (sliceAt S s).card) * (d - 1) := by
        calc ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
              (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card
            ≤ ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
                (sliceAt S s).card * (d - 1) :=
                  Finset.sum_le_sum (fun s hs => hterm_other s hs)
          _ = (∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
                (sliceAt S s).card) * (d - 1) := by rw [Finset.sum_mul]
      have hsum_other_card : (∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
          (sliceAt S s).card) = R - (sliceAt S s0).card := by
        have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin n)))
          (f := fun s => (sliceAt S s).card) (Finset.mem_univ s0)
        have htot : (sliceAt S s0).card +
            ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0, (sliceAt S s).card = R := by
          rw [hsplit, hsum_card]
        omega
      have hs0_clog_le : Nat.clog 2 (sliceAt S s0).card ≤ d :=
        Nat.clog_mono_right 2 (hcard_le_R s0)
      have hs0_term_le : (sliceAt S s0).card * Nat.clog 2 (sliceAt S s0).card ≤
          (sliceAt S s0).card * d := Nat.mul_le_mul_left _ hs0_clog_le
      have hsum_split : ∑ s : Fin n,
          (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card =
          (sliceAt S s0).card * Nat.clog 2 (sliceAt S s0).card +
          ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
            (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card := by
        have hsplit := Finset.add_sum_erase
          (s := (Finset.univ : Finset (Fin n)))
          (f := fun s => (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card)
          (Finset.mem_univ s0)
        rw [← hsplit]
      have hsum_le : ∑ s : Fin n,
          (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card ≤
          R * (d - 1) + (sliceAt S s0).card := by
        rw [hsum_split]
        have hother := hsum_other
        rw [hsum_other_card] at hother
        calc (sliceAt S s0).card * Nat.clog 2 (sliceAt S s0).card +
              ∑ s ∈ (Finset.univ : Finset (Fin n)).erase s0,
                (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card
            ≤ (sliceAt S s0).card * d +
                (R - (sliceAt S s0).card) * (d - 1) :=
              Nat.add_le_add hs0_term_le hother
          _ = R * (d - 1) + (sliceAt S s0).card := by
              have hle : (sliceAt S s0).card ≤ R := hcard_le_R s0
              cases' Nat.le.dest hle with k hk
              rw [show R - (sliceAt S s0).card = k by omega]
              rw [show R = (sliceAt S s0).card + k by omega]
              have hd' : d = (d - 1) + 1 := by omega
              have hmul : (sliceAt S s0).card * d =
                  (sliceAt S s0).card * (d - 1) + (sliceAt S s0).card := by
                calc (sliceAt S s0).card * d
                    = (sliceAt S s0).card * ((d - 1) + 1) := by
                        exact congrArg (fun x => (sliceAt S s0).card * x) hd'
                  _ = (sliceAt S s0).card * (d - 1) +
                        (sliceAt S s0).card * 1 := by rw [Nat.mul_add]
                  _ = (sliceAt S s0).card * (d - 1) +
                        (sliceAt S s0).card := by rw [Nat.mul_one]
              rw [hmul]
              ring
      have ha0_le_max : (sliceAt S s0).card ≤ maxSliceSize S := slice_card_le_max S s0
      have h8a0 : 8 * (sliceAt S s0).card ≤ 7 * R := by
        dsimp [R]
        omega
      have h1 : R + 8 * (∑ s : Fin n,
          (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card) ≤
          R + 8 * (R * (d - 1) + (sliceAt S s0).card) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 8 hsum_le) R
      have h2 : R + 8 * (R * (d - 1) + (sliceAt S s0).card) ≤ 8 * (R * d) := by
        have hdist : 8 * (R * (d - 1) + (sliceAt S s0).card) =
            8 * (R * (d - 1)) + 8 * (sliceAt S s0).card := by ring
        rw [hdist, hRd, Nat.mul_add]
        omega
      exact h1.trans h2
  have hsum_le_prod : (∑ s : Fin n,
      (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card) ≤ R * d := hsum_le_CL
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Scaled numerical form of Proposition 5: `5 L ≤ 23 R + 45 δ* Δ*`. -/
lemma sliceBoundary_sum_le_scaled {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card) :
    5 * (∑ s : Fin n,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) ≤
      23 * S.card + 45 * starDeltaLast S * starDefect S := by
  classical
  set L := ∑ s : Fin n,
    (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card with hLdef
  set R := S.card with hRdef
  set t := starDeltaLast S with htdef
  set E := starDefect S with hEdef
  set d := Nat.clog 2 R with hddef
  have hL := sliceBoundary_sum_le S hS
  have htE : t ≤ E := starDeltaLast_le_starDefect S
  by_cases ht0 : t = 0
  · have hLle : L ≤ R := by
      dsimp [L, R, t] at *
      rw [ht0] at hL
      simpa using hL
    have h5 : 5 * L ≤ 5 * R := Nat.mul_le_mul_left 5 hLle
    have hRle : 5 * R ≤ 23 * R + 45 * t * E := by omega
    exact h5.trans hRle
  · have htpos : 1 ≤ t := by omega
    have hE1 : 1 ≤ E := le_trans htpos htE
    have hL5 : 5 * L ≤ 5 * (R + (1 + 2 * d + 6 * E) * t) :=
      Nat.mul_le_mul_left 5 hL
    have htr : t ≤ t * E := by
      calc t = t * 1 := by rw [mul_one]
        _ ≤ t * E := Nat.mul_le_mul_left t hE1
    have hmid : 5 * (R + (1 + 2 * d + 6 * E) * t) ≤
        23 * R + 45 * t * E := by
      by_cases hdE : d ≤ E
      · have hdt : d * t ≤ t * E := by
          calc d * t = t * d := Nat.mul_comm d t
            _ ≤ t * E := Nat.mul_le_mul_left t hdE
        nlinarith [hL5, htr, hdt]
      · have hEd : E ≤ d := by omega
        have htd : t ≤ d := le_trans htE hEd
        have hdt_le : d * t ≤ d * d := Nat.mul_le_mul_left d htd
        have hd2 := five_mul_clog_sq_le_nine_mul (R := R) (by omega : 1 ≤ R)
        nlinarith [hL5, htr, hdt_le, hd2]
    exact hL5.trans hmid

/-- If one coordinate is not dominated by a single symbol, then the maximum
slice in that coordinate has size at most `7R/8`. -/
lemma maxSliceSize_rotToLast_of_not_dominated {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (q : Fin (K + 1)) (hn : 0 < n)
    (h : ∀ s : Fin n, S.card ≤
      8 * (S.filter (fun v => ¬ v.1 q = s)).card) :
    8 * maxSliceSize (rotToLast q S) ≤ 7 * S.card := by
  classical
  obtain ⟨s0, hs0⟩ := exists_sliceAt_card_eq_maxSliceSize (rotToLast q S) hn
  rw [← hs0, card_sliceAt_rotToLast]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := S) (p := fun v => v.1 q = s0)
  have hne := h s0
  nlinarith [hpart, hne]

/-- `clog` weighted sum of the slice sizes is at most the weighted sum for the
whole set. -/
lemma sum_slice_clog_le {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    (∑ s : Fin n,
        (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card) ≤
      S.card * Nat.clog 2 S.card := by
  classical
  have hcard_le : ∀ s : Fin n, (sliceAt S s).card ≤ S.card := by
    intro s
    rw [← sum_card_sliceAt S]
    exact Finset.single_le_sum (f := fun t : Fin n => (sliceAt S t).card)
      (fun t _ => Nat.zero_le _) (Finset.mem_univ s)
  have hterm : ∀ s : Fin n,
      (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card ≤
        (sliceAt S s).card * Nat.clog 2 S.card :=
    fun s => Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (hcard_le s))
  calc (∑ s : Fin n,
        (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card)
      ≤ ∑ s : Fin n, (sliceAt S s).card * Nat.clog 2 S.card :=
          Finset.sum_le_sum (fun s _ => hterm s)
    _ = (∑ s : Fin n, (sliceAt S s).card) * Nat.clog 2 S.card := by
          rw [Finset.sum_mul]
    _ = S.card * Nat.clog 2 S.card := by rw [sum_card_sliceAt]

/-- The squared starred deficits of the slices sum to at most the square of the
starred deficit of the whole set. -/
lemma sum_slice_starDefect_sq_le {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) :
    (∑ s : Fin n, (starDefect (sliceAt S s)) ^ 2) ≤ (starDefect S) ^ 2 := by
  classical
  set t := starDeltaLast S
  set A := ∑ s : Fin n, starDefect (sliceAt S s)
  set E := starDefect S
  have hdecomp : E = t + A := starDefect_last_decomposition S
  have hA_le : A ≤ E := by omega
  have hsq : (∑ s : Fin n, (starDefect (sliceAt S s)) ^ 2) ≤ A ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun s => starDefect (sliceAt S s)) (fun _ _ => Nat.zero_le _)
  have hAsq : A ^ 2 ≤ E ^ 2 := by
    nlinarith
  exact hsq.trans hAsq

/-- Quadratic telescoping inequality for starred deficits. -/
lemma starDefect_quadratic_telescope {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) :
    45 * (starDeltaLast S * starDefect S) ≤
      60 * (starDefect S ^ 2 -
        ∑ s : Fin n, (starDefect (sliceAt S s)) ^ 2) := by
  classical
  set t := starDeltaLast S
  set A := ∑ s : Fin n, starDefect (sliceAt S s)
  set E := starDefect S
  set SQ := ∑ s : Fin n, (starDefect (sliceAt S s)) ^ 2
  have hdecomp : E = t + A := starDefect_last_decomposition S
  have hsq : SQ ≤ A ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun s => starDefect (sliceAt S s)) (fun _ _ => Nat.zero_le _)
  have hcore : t * E + A ^ 2 ≤ E ^ 2 := by
    rw [hdecomp]
    nlinarith
  have hcomb : t * E + SQ ≤ E ^ 2 := by omega
  have hsub : t * E ≤ E ^ 2 - SQ := by omega
  have h45 : 45 * (t * E) ≤ 45 * (E ^ 2 - SQ) := Nat.mul_le_mul_left 45 hsub
  have h60 : 45 * (E ^ 2 - SQ) ≤ 60 * (E ^ 2 - SQ) := by
    have := Nat.mul_le_mul_right (E ^ 2 - SQ) (by norm_num : 45 ≤ 60)
    simpa [Nat.mul_comm] using this
  exact h45.trans h60

private lemma combine_scaled {A L R SC SQ RD TE EE : ℕ}
    (h1 : 5 * A ≤ 185 * SC + 60 * SQ)
    (h2 : 5 * L ≤ 23 * R + 45 * TE)
    (h3 : 23 * R + 185 * SC ≤ 185 * RD)
    (h4 : 45 * TE + 60 * SQ ≤ 60 * EE) :
    5 * (A + L) ≤ 185 * RD + 60 * EE := by
  omega
/-- **Theorem 6 (scaled integer form).** For every finite `S`,
`5 X(S) ≤ 185 |S| ceil(log₂ |S|) + 60 Δ*(S)^2`. -/
theorem cross_collisions_le_star_aux :
    ∀ R : ℕ, ∀ {n K : ℕ} (S : Finset (ArrVertex n K)),
      S.card = R →
      5 * cross_collisions S ≤
        185 * (S.card * Nat.clog 2 S.card) + 60 * (starDefect S) ^ 2 := by
  intro R
  induction R using Nat.strong_induction_on with
  | ind R ih =>
      intro n K S hScard
      by_cases hR1 : R ≤ 1
      · have hle := cross_collision_bound_factor_one S
        have hzero : S.card * S.card - S.card = 0 := by
          rw [hScard]
          have : R = 0 ∨ R = 1 := by omega
          rcases this with rfl | rfl <;> simp
        have hX0 : cross_collisions S = 0 := by omega
        rw [hX0]
        exact Nat.zero_le _
      · have hR2 : 2 ≤ R := by omega
        by_cases hdom : ∀ q : Fin K, ∃ s : Fin n,
            8 * (S.filter (fun v => ¬ v.1 q = s)).card < R
        · have hdomS : ∀ q : Fin K, ∃ s : Fin n,
              8 * (S.filter (fun v => ¬ v.1 q = s)).card < S.card := by
            intro q
            obtain ⟨s, hs⟩ := hdom q
            exact ⟨s, by omega⟩
          have hstar_real := dominated_starDefect_lower S (by omega : 2 ≤ S.card) hdomS
          have hstar_re : (29 : ℝ) * (S.card : ℝ) ≤
              100 * (starDefect S : ℝ) := by nlinarith
          have hstar_int : 29 * S.card ≤ 100 * starDefect S := by
            exact_mod_cast hstar_re
          have hXle := cross_collision_bound_factor_one S
          have hXsq : cross_collisions S ≤ S.card * S.card :=
            le_trans hXle (Nat.sub_le _ _)
          have h5X := Nat.mul_le_mul_left 5 hXsq
          have hsq29 := Nat.mul_le_mul hstar_int hstar_int
          have h5le60 : 5 * (S.card * S.card) ≤ 60 * (starDefect S) ^ 2 := by
            nlinarith [hsq29]
          exact h5X.trans (h5le60.trans (Nat.le_add_left _ _))
        · push_neg at hdom
          obtain ⟨q, hq⟩ := hdom
          have hq' : ∀ s : Fin n, S.card ≤
              8 * (S.filter (fun v => ¬ v.1 q = s)).card := by
            intro s
            have hs := hq s
            rw [hScard]
            simpa [Ne] using hs
          have hKpos : 0 < K := by
            have := q.isLt
            omega
          obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
          subst K
          let S' : Finset (ArrVertex n (K' + 1)) := rotToLast q S
          have hS'_card : S'.card = S.card := by
            dsimp [S']
            simp [rotToLast]
          have hstarS' : starDefect S' = starDefect S := by
            dsimp [S']
            exact starDefect_rotToLast q S
          have hXrot : cross_collisions S' = cross_collisions S := by
            dsimp [S']
            exact cross_collisions_rotToLast q S
          have hn_pos : 0 < n := by
            by_contra hn
            have hn0 : n = 0 := by omega
            subst n
            have hSempty : S = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro v hv
              exact Fin.elim0 (v.1 (Fin.last K'))
            have : S.card = 0 := by rw [hSempty]; simp
            omega
          have hMrot : 8 * maxSliceSize S' ≤ 7 * S.card := by
            dsimp [S']
            exact maxSliceSize_rotToLast_of_not_dominated S q hn_pos hq'
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hS'_cardm : S'.card = R := by rw [hS'_card, hScard]
          have hMrot' : 8 * maxSliceSize S' ≤ 7 * S'.card := by
            rw [hS'_card]
            exact hMrot
          have hneS' : S'.Nonempty :=
            Finset.card_pos.mp (by omega : 0 < S'.card)
          obtain ⟨v0, hv0⟩ := hneS'
          have hKm : K' ≤ m := by
            have hc := Fintype.card_le_of_injective v0.1 v0.2
            simpa using hc
          let Q : Fin (m + 1) → Finset (ArrVertex m K') := fun s =>
            restrictFinset s (sliceAt S' s) (fun _ hx => sliceAt_avoids S' s hx)
          have hQcard : ∀ s : Fin (m + 1),
              (Q s).card = (sliceAt S' s).card := fun s =>
            card_restrictFinset s (sliceAt S' s) (fun _ hx => sliceAt_avoids S' s hx)
          have hQstar : ∀ s : Fin (m + 1),
              starDefect (Q s) = starDefect (sliceAt S' s) := fun s =>
            starDefect_restrictFinset s (sliceAt S' s) (fun _ hx => sliceAt_avoids S' s hx)
          have hQcross : ∀ s : Fin (m + 1),
              cross_collisions (Q s) = cross_collisions (sliceAt S' s) := fun s =>
            cross_collisions_restrictFinset s (sliceAt S' s)
              (fun _ hx => sliceAt_avoids S' s hx) hKm
          have hslice_lt : ∀ s : Fin (m + 1),
              (sliceAt S' s).card < R := by
            intro s
            have hle := slice_card_le_max S' s
            have h8 : 8 * (sliceAt S' s).card ≤ 7 * R := by
              calc 8 * (sliceAt S' s).card
                  ≤ 8 * maxSliceSize S' := Nat.mul_le_mul_left 8 hle
                _ ≤ 7 * S'.card := hMrot'
                _ = 7 * R := by rw [hS'_cardm]
            omega
          have hQlt : ∀ s : Fin (m + 1), (Q s).card < R := by
            intro s
            rw [hQcard s]
            exact hslice_lt s
          have hterm : ∀ s : Fin (m + 1),
              5 * cross_collisions (Q s) ≤
                185 * ((Q s).card * Nat.clog 2 (Q s).card) +
                60 * (starDefect (Q s)) ^ 2 := by
            intro s
            exact ih (Q s).card (hQlt s) (Q s) rfl
          have hsumX : 5 * (∑ s : Fin (m + 1), cross_collisions (Q s)) ≤
              185 * (∑ s : Fin (m + 1),
                (Q s).card * Nat.clog 2 (Q s).card) +
              60 * (∑ s : Fin (m + 1), (starDefect (Q s)) ^ 2) := by
            have h := Finset.sum_le_sum
              (s := (Finset.univ : Finset (Fin (m + 1))))
              (fun s _ => hterm s)
            rw [Finset.sum_add_distrib] at h
            have hLsum : (∑ s : Fin (m + 1), 5 * cross_collisions (Q s)) =
                5 * (∑ s : Fin (m + 1), cross_collisions (Q s)) :=
              (Finset.mul_sum (s := (Finset.univ : Finset (Fin (m + 1))))
                (f := fun s => cross_collisions (Q s)) 5).symm
            have hAsum : (∑ s : Fin (m + 1),
                185 * ((Q s).card * Nat.clog 2 (Q s).card)) =
                185 * (∑ s : Fin (m + 1),
                  (Q s).card * Nat.clog 2 (Q s).card) :=
              (Finset.mul_sum (s := (Finset.univ : Finset (Fin (m + 1))))
                (f := fun s => (Q s).card * Nat.clog 2 (Q s).card) 185).symm
            have hBsum : (∑ s : Fin (m + 1), 60 * (starDefect (Q s)) ^ 2) =
                60 * (∑ s : Fin (m + 1), (starDefect (Q s)) ^ 2) :=
              (Finset.mul_sum (s := (Finset.univ : Finset (Fin (m + 1))))
                (f := fun s => (starDefect (Q s)) ^ 2) 60).symm
            rw [hLsum, hAsum, hBsum] at h
            exact h
          have hsumX' : 5 * (∑ s : Fin (m + 1), cross_collisions (Q s)) ≤
              185 * (∑ s : Fin (m + 1),
                (sliceAt S' s).card * Nat.clog 2 (sliceAt S' s).card) +
              60 * (∑ s : Fin (m + 1),
                (starDefect (sliceAt S' s)) ^ 2) := by
            have hcard_sum : (∑ s : Fin (m + 1),
                (Q s).card * Nat.clog 2 (Q s).card) =
                ∑ s : Fin (m + 1),
                  (sliceAt S' s).card * Nat.clog 2 (sliceAt S' s).card := by
              apply Finset.sum_congr rfl
              intro s _
              rw [hQcard s]
            have hstar_sum : (∑ s : Fin (m + 1), (starDefect (Q s)) ^ 2) =
                ∑ s : Fin (m + 1), (starDefect (sliceAt S' s)) ^ 2 := by
              apply Finset.sum_congr rfl
              intro s _
              rw [hQstar s]
            rwa [hcard_sum, hstar_sum] at hsumX
          let SC : ℕ := ∑ s : Fin (m + 1),
            (sliceAt S' s).card * Nat.clog 2 (sliceAt S' s).card
          let SQ : ℕ := ∑ s : Fin (m + 1),
            (starDefect (sliceAt S' s)) ^ 2
          have h1 : 5 * (∑ s : Fin (m + 1), cross_collisions (Q s)) ≤
              185 * SC + 60 * SQ := hsumX'
          let RD : ℕ := S'.card * Nat.clog 2 S'.card
          have hSC_le : SC ≤ RD := sum_slice_clog_le S'
          have hLscaled := sliceBoundary_sum_le_scaled S' (by omega : 1 ≤ S'.card)
          have h2 : 5 * (∑ s : Fin (m + 1),
              (sliceBoundary s (sliceAt S' s) ∩ projectionPool S').card) ≤
              23 * S'.card +
                45 * (starDeltaLast S' * starDefect S') := by
            simpa [mul_assoc] using hLscaled
          have hdrop := clog_drop_ge_of_maxSlice S' (by omega : 2 ≤ S'.card) hMrot'
          have hdrop_expand : S'.card + 8 * SC ≤ 8 * RD := by
            have hsub : 8 * (RD - SC) = 8 * RD - 8 * SC :=
              Nat.mul_sub_left_distrib 8 RD SC
            have hrd : S'.card ≤ 8 * (RD - SC) := by
              simpa [RD, SC] using hdrop
            rw [hsub] at hrd
            omega
          have hdrop23 : 23 * S'.card + 184 * SC ≤ 184 * RD := by
            calc 23 * S'.card + 184 * SC
                = 23 * (S'.card + 8 * SC) := by ring
              _ ≤ 23 * (8 * RD) := Nat.mul_le_mul_left 23 hdrop_expand
              _ = 184 * RD := by ring
          have h3 : 23 * S'.card + 185 * SC ≤ 185 * RD := by
            calc 23 * S'.card + 185 * SC
                = (23 * S'.card + 184 * SC) + SC := by ring
              _ ≤ 184 * RD + RD := Nat.add_le_add hdrop23 hSC_le
              _ = 185 * RD := by ring
          have hSQ_le : SQ ≤ (starDefect S') ^ 2 := sum_slice_starDefect_sq_le S'
          have hquad := starDefect_quadratic_telescope S'
          have hquad' : 45 * (starDeltaLast S' * starDefect S') ≤
              60 * ((starDefect S') ^ 2 - SQ) := by
            simpa [SQ] using hquad
          have h4 : 45 * (starDeltaLast S' * starDefect S') + 60 * SQ ≤
              60 * ((starDefect S') ^ 2) := by
            have hsub : 60 * ((starDefect S') ^ 2 - SQ) =
                60 * ((starDefect S') ^ 2) - 60 * SQ :=
              Nat.mul_sub_left_distrib 60 ((starDefect S') ^ 2) SQ
            rw [hsub] at hquad'
            omega
          have hcomb := combine_scaled
            (A := ∑ s : Fin (m + 1), cross_collisions (Q s))
            (L := ∑ s : Fin (m + 1),
              (sliceBoundary s (sliceAt S' s) ∩ projectionPool S').card)
            (R := S'.card) (SC := SC) (SQ := SQ) (RD := RD)
            (TE := starDeltaLast S' * starDefect S')
            (EE := (starDefect S') ^ 2)
            h1 h2 h3 h4
          have hrec := cross_collisions_slice_recurrence S'
          rw [← hXrot, hrec]
          have hcomb' : 5 * ((∑ s : Fin (m + 1), cross_collisions (Q s)) +
              (∑ s : Fin (m + 1),
                (sliceBoundary s (sliceAt S' s) ∩ projectionPool S').card)) ≤
              185 * (S'.card * Nat.clog 2 S'.card) +
                60 * (starDefect S') ^ 2 := by
            simpa [RD] using hcomb
          have hgoal := hcomb'.trans (le_of_eq (by
            rw [hS'_cardm, hstarS']))
          -- `hgoal` should have the desired RHS; adjust S'.card to S.card
          simpa [Q, hScard] using hgoal

/-- **Theorem 6 (real form).** For every finite set `S`,
`X(S) ≤ 37 |S| ceil(log₂ |S|) + 12 Δ*(S)^2`. -/
theorem cross_collisions_le_star {n K : ℕ}
    (S : Finset (ArrVertex n K)) :
    (cross_collisions S : ℝ) ≤
      37 * ((S.card * Nat.clog 2 S.card : ℕ) : ℝ) +
        12 * ((starDefect S : ℕ) : ℝ) ^ 2 := by
  have h := cross_collisions_le_star_aux S.card S rfl
  have hreal : (5 : ℝ) * (cross_collisions S : ℝ) ≤
      185 * ((S.card * Nat.clog 2 S.card : ℕ) : ℝ) +
        60 * ((starDefect S : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast h
  nlinarith

/-- Scaled integer form of Theorem 6. -/
theorem five_mul_cross_collisions_le_star {n K : ℕ}
    (S : Finset (ArrVertex n K)) :
    5 * cross_collisions S ≤
      185 * (S.card * Nat.clog 2 S.card) + 60 * (starDefect S) ^ 2 :=
  cross_collisions_le_star_aux S.card S rfl

end

end Arrangement

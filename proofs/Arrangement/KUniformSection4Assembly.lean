import Arrangement.KUniformSection4Large
import Arrangement.KUniformSection4
import Arrangement.KUniformTheorem6
import Arrangement.KappaTernaryClosed

/-!
# Theorem 1 on the `R > 2^K` range

This file assembles the induction step of Theorem 1
(`uniform_collision_bound_all`) from Proposition 10
(`large_slice_bound`), the last-coordinate collision recurrence,
the low-volume branch, and the dominated-coordinate branch.
-/

namespace Arrangement

open Finset Classical

noncomputable section

/-- **Ceiling-log drop.**  If the last coordinate has
`R - max_s |Q_s| >= R / 8`, then its ceiling-log drop
`R * clog(R) - sum_s |Q_s| * clog(|Q_s|)` is at least `R / 8`. -/
lemma clog_drop_ge_of_y_ge {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (hR2 : 2 ≤ S.card)
    (hy : S.card ≤ 8 * (S.card - maxSliceSize S)) :
    (S.card : ℝ) ≤
      8 * ((S.card : ℝ) * (Nat.clog 2 S.card : ℝ) -
        ∑ s : Fin n, ((sliceAt S s).card : ℝ) *
          (Nat.clog 2 (sliceAt S s).card : ℝ)) := by
  classical
  set R : ℕ := S.card with hRdef
  set M : ℕ := maxSliceSize S with hMdef
  set d : ℕ := Nat.clog 2 R with hddef
  have hRpos : 0 < R := by omega
  have hd1 : 1 ≤ d := by
    dsimp [d]
    exact Nat.clog_pos (by norm_num) hR2
  have hRlepow : R ≤ 2 ^ d := by
    dsimp [d]
    exact Nat.le_pow_clog (by norm_num) R
  have hpwlt : 2 ^ (d - 1) < R := by
    have hlt : d - 1 < Nat.clog 2 R := by omega
    have h := Nat.pow_lt_of_lt_clog (b := 2) (x := R) (y := d - 1) hlt
    simpa [d] using h
  have hsum_card : (∑ s : Fin n, (sliceAt S s).card) = R := by
    simpa [R] using sum_card_sliceAt S
  have hsum_cast : (∑ s : Fin n, ((sliceAt S s).card : ℝ)) = (R : ℝ) := by
    exact_mod_cast hsum_card
  have hMle : M ≤ R := by
    have h := (maxSliceSize_le_pool S).trans (card_pool_le S)
    simpa [M, R] using h
  have hyNat : R ≤ 8 * (R - M) := by
    simpa [R, M] using hy
  have hyR : (R : ℝ) ≤ 8 * ((R : ℝ) - (M : ℝ)) := by
    have hcast : (R : ℝ) ≤ 8 * ((R - M : ℕ) : ℝ) := by
      exact_mod_cast hyNat
    rwa [Nat.cast_sub hMle] at hcast
  have hd_eq : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
    have hd' : d = (d - 1) + 1 := by omega
    exact_mod_cast hd'
  by_cases hsmall : ∀ s : Fin n, (sliceAt S s).card ≤ 2 ^ (d - 1)
  · have hterm_le : ∀ s : Fin n,
        ((sliceAt S s).card : ℝ) * (Nat.clog 2 (sliceAt S s).card : ℝ) ≤
          ((sliceAt S s).card : ℝ) * ((d - 1 : ℕ) : ℝ) := by
      intro s
      have hclog : Nat.clog 2 (sliceAt S s).card ≤ d - 1 :=
        Nat.clog_le_of_le_pow (by simpa using hsmall s)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hclog) (Nat.cast_nonneg _)
    have hsum_le : (∑ s : Fin n, ((sliceAt S s).card : ℝ) *
          (Nat.clog 2 (sliceAt S s).card : ℝ)) ≤
        (∑ s : Fin n, ((sliceAt S s).card : ℝ) * ((d - 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum (fun s _ => hterm_le s)
    have hsum_const : (∑ s : Fin n, ((sliceAt S s).card : ℝ) * ((d - 1 : ℕ) : ℝ)) =
        (R : ℝ) * ((d - 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_mul, hsum_cast]
    have hRnonneg : (0 : ℝ) ≤ (R : ℝ) := by positivity
    have hdrop_ge : (R : ℝ) ≤ (R : ℝ) * (d : ℝ) -
        (∑ s : Fin n, ((sliceAt S s).card : ℝ) *
          (Nat.clog 2 (sliceAt S s).card : ℝ)) := by
      nlinarith [hsum_le, hsum_const, hd_eq, hRnonneg]
    have hgoalR : (R : ℝ) ≤ 8 * ((R : ℝ) * (d : ℝ) -
        (∑ s : Fin n, ((sliceAt S s).card : ℝ) *
          (Nat.clog 2 (sliceAt S s).card : ℝ))) := by
      nlinarith [hdrop_ge, hRnonneg]
    simpa [R, d] using hgoalR
  · have hbig : ∃ s : Fin n, 2 ^ (d - 1) < (sliceAt S s).card := by
      by_contra h
      apply hsmall
      intro s
      exact Nat.le_of_not_gt (fun hs => h ⟨s, hs⟩)
    obtain ⟨s0, hs0⟩ := hbig
    have hnpos : 0 < n := by
      by_contra hn
      have h0 : n = 0 := by omega
      subst n
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨v, -⟩ := hSne
      exact Fin.elim0 (v.1 ⟨0, Nat.succ_pos K⟩)
    obtain ⟨smax, hsmax⟩ := exists_sliceAt_card_eq_maxSliceSize S hnpos
    have hM_eq : M = (sliceAt S smax).card := by
      dsimp [M]
      exact hsmax.symm
    have hsmax_big : 2 ^ (d - 1) < (sliceAt S smax).card := by
      rw [hsmax]
      exact lt_of_lt_of_le hs0 (slice_card_le_max S s0)
    have hother : ∀ s : Fin n, s ≠ smax → (sliceAt S s).card ≤ 2 ^ (d - 1) := by
      intro s hne
      by_contra hle
      have hgt : 2 ^ (d - 1) < (sliceAt S s).card := Nat.lt_of_not_ge hle
      have hpair_sub : ({s, smax} : Finset (Fin n)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hsum_pair_le : (∑ t ∈ ({s, smax} : Finset (Fin n)), (sliceAt S t).card) ≤ R := by
        calc (∑ t ∈ ({s, smax} : Finset (Fin n)), (sliceAt S t).card)
            ≤ ∑ t : Fin n, (sliceAt S t).card :=
              Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
                (fun _ _ _ => Nat.zero_le _)
          _ = R := hsum_card
      have hpair_val : (∑ t ∈ ({s, smax} : Finset (Fin n)), (sliceAt S t).card) =
          (sliceAt S s).card + (sliceAt S smax).card := Finset.sum_pair hne
      rw [hpair_val] at hsum_pair_le
      have hpow2 : 2 ^ (d - 1) + 2 ^ (d - 1) = 2 ^ d := by
        have hd' : d = (d - 1) + 1 := by omega
        conv_rhs => rw [hd']
        rw [pow_succ]
        ring
      omega
    have hclog_max : Nat.clog 2 (sliceAt S smax).card ≤ d := by
      have hle : (sliceAt S smax).card ≤ R := by
        simpa [R] using card_sliceAt_le_card S smax
      dsimp [d]
      exact Nat.clog_mono_right 2 hle
    have hclog_other : ∀ s : Fin n, s ≠ smax →
        Nat.clog 2 (sliceAt S s).card ≤ d - 1 := by
      intro s hs
      exact Nat.clog_le_of_le_pow (by simpa using hother s hs)
    have hsum_le_max :
        (∑ s : Fin n, ((sliceAt S s).card : ℝ) *
          (Nat.clog 2 (sliceAt S s).card : ℝ)) ≤
        (R : ℝ) * ((d - 1 : ℕ) : ℝ) + ((sliceAt S smax).card : ℝ) := by
      have hsum_all_le :
          (∑ s : Fin n, ((sliceAt S s).card : ℝ) *
            (Nat.clog 2 (sliceAt S s).card : ℝ)) ≤
          (∑ s : Fin n, (((sliceAt S s).card : ℝ) * ((d - 1 : ℕ) : ℝ) +
            (if s = smax then ((sliceAt S s).card : ℝ) else 0))) := by
        apply Finset.sum_le_sum
        intro s _
        by_cases hs : s = smax
        · subst hs
          have hle : (Nat.clog 2 (sliceAt S s).card : ℝ) ≤ (d : ℝ) := by
            exact_mod_cast hclog_max
          have hterm := mul_le_mul_of_nonneg_left hle
            (Nat.cast_nonneg ((sliceAt S s).card))
          rw [ite_eq_left rfl]
          rw [hd_eq] at hterm
          simpa [mul_add, mul_one] using hterm
        · have hle : (Nat.clog 2 (sliceAt S s).card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
            exact_mod_cast hclog_other s hs
          have hterm := mul_le_mul_of_nonneg_left hle
            (Nat.cast_nonneg ((sliceAt S s).card))
          rw [ite_eq_right hs]
          simpa using hterm
      have hsum_rhs_eq :
          (∑ s : Fin n, (((sliceAt S s).card : ℝ) * ((d - 1 : ℕ) : ℝ) +
            (if s = smax then ((sliceAt S s).card : ℝ) else 0))) =
          (R : ℝ) * ((d - 1 : ℕ) : ℝ) + ((sliceAt S smax).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_cast]
        congr 1
        simp
      exact hsum_all_le.trans (le_of_eq hsum_rhs_eq)
    have hMcast : (M : ℝ) = ((sliceAt S smax).card : ℝ) := by
      exact_mod_cast hM_eq
    have hy_a : (R : ℝ) ≤
        8 * ((R : ℝ) - ((sliceAt S smax).card : ℝ)) := by
      simpa [hMcast] using hyR
    have hRminus : (R : ℝ) - ((sliceAt S smax).card : ℝ) ≤
        (R : ℝ) * (d : ℝ) -
          (∑ s : Fin n, ((sliceAt S s).card : ℝ) *
            (Nat.clog 2 (sliceAt S s).card : ℝ)) := by
      nlinarith [hsum_le_max, hd_eq]
    have hgoalR : (R : ℝ) ≤ 8 * ((R : ℝ) * (d : ℝ) -
        (∑ s : Fin n, ((sliceAt S s).card : ℝ) *
          (Nat.clog 2 (sliceAt S s).card : ℝ))) := by
      calc (R : ℝ)
          ≤ 8 * ((R : ℝ) - ((sliceAt S smax).card : ℝ)) := hy_a
        _ ≤ 8 * ((R : ℝ) * (d : ℝ) -
              (∑ s : Fin n, ((sliceAt S s).card : ℝ) *
                (Nat.clog 2 (sliceAt S s).card : ℝ))) :=
            mul_le_mul_of_nonneg_left hRminus (by norm_num)
    simpa [R, d] using hgoalR

/-- **Theorem 1, `R > 2^K` assembly.**  Strong induction on the dimension,
with the `R ≤ 2^K` branch from Theorem 6, the dominated branch from Lemma 1,
and the non-dominated branch from Proposition 10 plus the slice recurrence. -/
theorem uniform_collision_bound_aux (K : ℕ) :
    ∀ (_hK : 1 ≤ K) (n : ℕ) (S : Finset (ArrVertex n K)),
      cross_collisions S ≤
        16920 * (S.card * Nat.clog 2 S.card +
          (sum_unique_roots S - sigma K S.card) ^ 2) := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    intro _hK n S
    by_cases hK2 : K ≤ 2
    · have hcases : K = 1 ∨ K = 2 := by omega
      rcases hcases with rfl | rfl
      · have hX0 : cross_collisions S = 0 := by
          rw [cross_collisions_eq_sum]
          apply Finset.sum_eq_zero
          intro w _
          have hm : mult S w ≤ 1 := by
            unfold mult
            calc (Finset.univ.filter
                    (fun p : Fin 1 => w ∈ coord_boundary S p)).card
                ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_filter_le _ _
              _ = 1 := by simp
          omega
        rw [hX0]
        exact Nat.zero_le _
      · exact uniform_collision_bound_two S
    · have hK3 : 3 ≤ K := by omega
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      have hK'2 : 2 ≤ K' := by omega
      have hK'1 : 1 ≤ K' := by omega
      by_cases hRle1 : S.card ≤ 1
      · have hX0 := cross_collisions_eq_zero_of_card_le_one hRle1
        rw [hX0]
        exact Nat.zero_le _
      have hR2 : 2 ≤ S.card := by omega
      by_cases hRband : S.card ≤ 2 ^ (K' + 1)
      · exact uniform_collision_bound_le_two_pow
          (by omega : 1 ≤ K' + 1) S hRband
      have hRlarge : 2 ^ (K' + 1) < S.card := by omega
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨v0, hv0⟩ := hSne
      have hnpos : 0 < n := by
        have hlt := (v0.1 ⟨0, Nat.succ_pos K'⟩).isLt
        omega
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hK'le_n' : K' ≤ n' := by
        have hcardle : Fintype.card (Fin (K' + 1)) ≤
            Fintype.card (Fin (n' + 1)) :=
          Fintype.card_le_of_injective v0.1 v0.2
        simp at hcardle
        omega
      by_cases hgood : ∃ q : Fin (K' + 1),
          S.card ≤ 8 * (S.card - maxSliceSize (rotToLast q S))
      · obtain ⟨q, hq⟩ := hgood
        let T : Finset (ArrVertex (n' + 1) (K' + 1)) := rotToLast q S
        have hTcard : T.card = S.card := by
          dsimp [T, rotToLast]
          exact Finset.card_map _
        have hTX : cross_collisions T = cross_collisions S :=
          cross_collisions_rotToLast q S
        have hTdelta : deltaDef T = deltaDef S := deltaDef_rotToLast q S
        have hRlargeT : 2 ^ (K' + 1) < T.card := by
          simpa [hTcard] using hRlarge
        have hyT : T.card ≤ 8 * (T.card - maxSliceSize T) := by
          simpa [T, hTcard] using hq
        have hL := large_slice_bound (n := n' + 1) (K := K') hK'2
          T hRlargeT hyT
        have hrec := cross_collisions_slice_recurrence T
        have hrec' : cross_collisions T =
            (∑ s : Fin (n' + 1), cross_collisions (sliceAt T s)) +
            (∑ s : Fin (n' + 1),
              (sliceBoundary s (sliceAt T s) ∩ projectionPool T).card) := by
          rw [hrec]
          congr 1
          apply Finset.sum_congr rfl
          intro s _
          exact cross_collisions_restrictFinset s (sliceAt T s)
            (fun q hqmem => sliceAt_avoids T s hqmem) hK'le_n'
        have hXsumNat : (∑ s : Fin (n' + 1),
              cross_collisions (sliceAt T s)) ≤
            ∑ s : Fin (n' + 1),
              16920 * ((sliceAt T s).card *
                Nat.clog 2 (sliceAt T s).card +
                (deltaDef (sliceAt T s)) ^ 2) := by
          apply Finset.sum_le_sum
          intro s _
          exact ih K' (by omega) hK'1 (n' + 1) (sliceAt T s)
        have hXsumR : ((∑ s : Fin (n' + 1),
              cross_collisions (sliceAt T s) : ℕ) : ℝ) ≤
            ∑ s : Fin (n' + 1),
              16920 * (((sliceAt T s).card : ℝ) *
                (Nat.clog 2 (sliceAt T s).card : ℝ) +
                (deltaDef (sliceAt T s) : ℝ) ^ 2) := by
          have hcast : ((∑ s : Fin (n' + 1),
              cross_collisions (sliceAt T s) : ℕ) : ℝ) ≤
              ((∑ s : Fin (n' + 1),
                16920 * ((sliceAt T s).card *
                  Nat.clog 2 (sliceAt T s).card +
                  (deltaDef (sliceAt T s)) ^ 2) : ℕ) : ℝ) := by
            exact_mod_cast hXsumNat
          calc ((∑ s : Fin (n' + 1),
                cross_collisions (sliceAt T s) : ℕ) : ℝ)
              ≤ ((∑ s : Fin (n' + 1),
                  16920 * ((sliceAt T s).card *
                    Nat.clog 2 (sliceAt T s).card +
                    (deltaDef (sliceAt T s)) ^ 2) : ℕ) : ℝ) := hcast
            _ = ∑ s : Fin (n' + 1),
                  16920 * (((sliceAt T s).card : ℝ) *
                    (Nat.clog 2 (sliceAt T s).card : ℝ) +
                    (deltaDef (sliceAt T s) : ℝ) ^ 2) := by
                push_cast
                rfl
        have hLreal : ((∑ s : Fin (n' + 1),
              (sliceBoundary s (sliceAt T s) ∩ projectionPool T).card : ℕ) : ℝ) ≤
            2115 * (T.card : ℝ) +
              4224 * ((deltaDef T : ℝ) ^ 2 -
                ∑ s : Fin (n' + 1),
                  (deltaDef (sliceAt T s) : ℝ) ^ 2) := hL
        have hdrop := clog_drop_ge_of_y_ge T
          (by omega : 2 ≤ T.card) hyT
        have hdecNat : deltaDef T =
            deltaLast T + ∑ s : Fin (n' + 1),
              deltaDef (sliceAt T s) := deltaDef_last_decomposition T
        have hdecR : (deltaDef T : ℝ) =
            (deltaLast T : ℝ) +
              ∑ s : Fin (n' + 1),
                (deltaDef (sliceAt T s) : ℝ) := by
          have h := congrArg (fun z : ℕ => (z : ℝ)) hdecNat
          push_cast at h
          exact h
        have hsumEs_le : (∑ s : Fin (n' + 1),
              (deltaDef (sliceAt T s) : ℝ)) ≤ (deltaDef T : ℝ) := by
          have hLast_nonneg : (0 : ℝ) ≤ (deltaLast T : ℝ) := by positivity
          nlinarith [hdecR, hLast_nonneg]
        have hEs_le : ∀ s : Fin (n' + 1),
            (deltaDef (sliceAt T s) : ℝ) ≤ (deltaDef T : ℝ) := by
          intro s
          have hsingle := Finset.single_le_sum
            (f := fun t : Fin (n' + 1) => (deltaDef (sliceAt T t) : ℝ))
            (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ s)
          exact hsingle.trans hsumEs_le
        have hsumSq_le : (∑ s : Fin (n' + 1),
              (deltaDef (sliceAt T s) : ℝ) ^ 2) ≤ (deltaDef T : ℝ) ^ 2 := by
          calc (∑ s : Fin (n' + 1),
                (deltaDef (sliceAt T s) : ℝ) ^ 2)
              ≤ ∑ s : Fin (n' + 1),
                  (deltaDef T : ℝ) * (deltaDef (sliceAt T s) : ℝ) := by
                apply Finset.sum_le_sum
                intro s _
                have hle := hEs_le s
                have hnn : (0 : ℝ) ≤ (deltaDef (sliceAt T s) : ℝ) :=
                  Nat.cast_nonneg _
                nlinarith
            _ = (deltaDef T : ℝ) *
                  ∑ s : Fin (n' + 1),
                    (deltaDef (sliceAt T s) : ℝ) := by
                rw [Finset.mul_sum]
            _ ≤ (deltaDef T : ℝ) * (deltaDef T : ℝ) :=
                mul_le_mul_of_nonneg_left hsumEs_le (Nat.cast_nonneg _)
            _ = (deltaDef T : ℝ) ^ 2 := by ring
        have hXTreal : (cross_collisions T : ℝ) =
            ((∑ s : Fin (n' + 1),
                cross_collisions (sliceAt T s) : ℕ) : ℝ) +
              ((∑ s : Fin (n' + 1),
                (sliceBoundary s (sliceAt T s) ∩ projectionPool T).card : ℕ) : ℝ) := by
          have h := congrArg (fun z : ℕ => (z : ℝ)) hrec'
          push_cast at h ⊢
          exact h
        let sumC : ℝ := ∑ s : Fin (n' + 1),
          ((sliceAt T s).card : ℝ) *
            (Nat.clog 2 (sliceAt T s).card : ℝ)
        let sumSq : ℝ := ∑ s : Fin (n' + 1),
          (deltaDef (sliceAt T s) : ℝ) ^ 2
        have hXsumTerm : (∑ s : Fin (n' + 1),
              16920 * (((sliceAt T s).card : ℝ) *
                (Nat.clog 2 (sliceAt T s).card : ℝ) +
                (deltaDef (sliceAt T s) : ℝ) ^ 2)) =
            16920 * (sumC + sumSq) := by
          dsimp [sumC, sumSq]
          calc (∑ s : Fin (n' + 1),
                16920 * (((sliceAt T s).card : ℝ) *
                  (Nat.clog 2 (sliceAt T s).card : ℝ) +
                  (deltaDef (sliceAt T s) : ℝ) ^ 2))
              = ∑ s : Fin (n' + 1),
                  (16920 * (((sliceAt T s).card : ℝ) *
                    (Nat.clog 2 (sliceAt T s).card : ℝ)) +
                   16920 * ((deltaDef (sliceAt T s) : ℝ) ^ 2)) := by
                apply Finset.sum_congr rfl
                intro s _
                ring
            _ = (∑ s : Fin (n' + 1),
                  16920 * (((sliceAt T s).card : ℝ) *
                    (Nat.clog 2 (sliceAt T s).card : ℝ))) +
                (∑ s : Fin (n' + 1),
                  16920 * ((deltaDef (sliceAt T s) : ℝ) ^ 2)) :=
                Finset.sum_add_distrib
            _ = 16920 * (∑ s : Fin (n' + 1),
                  ((sliceAt T s).card : ℝ) *
                    (Nat.clog 2 (sliceAt T s).card : ℝ)) +
                16920 * (∑ s : Fin (n' + 1),
                  (deltaDef (sliceAt T s) : ℝ) ^ 2) := by
                rw [Finset.mul_sum, Finset.mul_sum]
            _ = 16920 * ((∑ s : Fin (n' + 1),
                  ((sliceAt T s).card : ℝ) *
                    (Nat.clog 2 (sliceAt T s).card : ℝ)) +
                (∑ s : Fin (n' + 1),
                  (deltaDef (sliceAt T s) : ℝ) ^ 2)) := by ring
        have hdropC : (T.card : ℝ) ≤
            8 * ((T.card : ℝ) * (Nat.clog 2 T.card : ℝ) - sumC) := by
          dsimp [sumC]
          exact hdrop
        have hclogPart : 2115 * (T.card : ℝ) + 16920 * sumC ≤
            16920 * ((T.card : ℝ) * (Nat.clog 2 T.card : ℝ)) := by
          nlinarith [hdropC]
        have hsqPart : 4224 * (deltaDef T : ℝ) ^ 2 + 12696 * sumSq ≤
            16920 * (deltaDef T : ℝ) ^ 2 := by
          dsimp [sumSq]
          nlinarith [hsumSq_le]
        have hXT_le : (cross_collisions T : ℝ) ≤
            16920 * ((T.card : ℝ) * (Nat.clog 2 T.card : ℝ) +
              (deltaDef T : ℝ) ^ 2) := by
          calc (cross_collisions T : ℝ)
              = ((∑ s : Fin (n' + 1),
                    cross_collisions (sliceAt T s) : ℕ) : ℝ) +
                  ((∑ s : Fin (n' + 1),
                    (sliceBoundary s (sliceAt T s) ∩ projectionPool T).card : ℕ) : ℝ) := hXTreal
            _ ≤ (∑ s : Fin (n' + 1),
                  16920 * (((sliceAt T s).card : ℝ) *
                    (Nat.clog 2 (sliceAt T s).card : ℝ) +
                    (deltaDef (sliceAt T s) : ℝ) ^ 2)) +
                  (2115 * (T.card : ℝ) +
                    4224 * ((deltaDef T : ℝ) ^ 2 -
                      ∑ s : Fin (n' + 1),
                        (deltaDef (sliceAt T s) : ℝ) ^ 2)) :=
                add_le_add hXsumR hLreal
            _ = (2115 * (T.card : ℝ) + 16920 * sumC) +
                  (4224 * (deltaDef T : ℝ) ^ 2 + 12696 * sumSq) := by
                rw [hXsumTerm]
                dsimp [sumSq]
                ring
            _ ≤ 16920 * ((T.card : ℝ) * (Nat.clog 2 T.card : ℝ)) +
                  16920 * (deltaDef T : ℝ) ^ 2 :=
                add_le_add hclogPart hsqPart
            _ = 16920 * ((T.card : ℝ) * (Nat.clog 2 T.card : ℝ) +
                  (deltaDef T : ℝ) ^ 2) := by ring
        have hXS_real : (cross_collisions S : ℝ) ≤
            16920 * ((S.card : ℝ) * (Nat.clog 2 S.card : ℝ) +
              (deltaDef S : ℝ) ^ 2) := by
          simpa [hTX, hTcard, hTdelta] using hXT_le
        have htarget_real : (cross_collisions S : ℝ) ≤
            ((16920 * (S.card * Nat.clog 2 S.card +
              (sum_unique_roots S - sigma (K' + 1) S.card) ^ 2) : ℕ) : ℝ) := by
          dsimp [deltaDef] at hXS_real
          push_cast
          exact hXS_real
        exact_mod_cast htarget_real
      · have hnot : ∀ q : Fin (K' + 1),
            ¬ S.card ≤ 8 * (S.card - maxSliceSize (rotToLast q S)) := by
          intro q hq
          exact hgood ⟨q, hq⟩
        have hdom : ∀ c : Fin (K' + 1), ∃ s : Fin (n' + 1),
            8 * (S.filter (fun v => ¬ v.1 c = s)).card < S.card := by
          intro c
          have hlt := not_le.mp (hnot c)
          let T : Finset (ArrVertex (n' + 1) (K' + 1)) := rotToLast c S
          obtain ⟨s0, hs0⟩ := exists_sliceAt_card_eq_maxSliceSize T hnpos
          have hmaxfilter : (S.filter (fun v => v.1 c = s0)).card =
              maxSliceSize T := by
            rw [← card_sliceAt_rotToLast c S s0, hs0]
          have hsplit := Finset.card_filter_add_card_filter_not
            (s := S) (p := fun v => v.1 c = s0)
          have hcomp : (S.filter (fun v => ¬ v.1 c = s0)).card =
              S.card - (S.filter (fun v => v.1 c = s0)).card := by
            omega
          refine ⟨s0, ?_⟩
          rw [hcomp, hmaxfilter]
          simpa [T] using hlt
        have hDeltaLower := dominated_delta_lower (n := n' + 1) (K := K' + 1)
          (by omega) S hdom (le_of_lt hRlarge)
        set D : ℕ := sum_unique_roots S - sigma (K' + 1) S.card with hDdef
        change (K' + 1) * S.card ≤ 8 * D at hDeltaLower
        have hRleD : S.card ≤ 8 * D := by
          have hfac : 1 ≤ K' + 1 := by omega
          have hRleKR : S.card ≤ (K' + 1) * S.card := by
            simpa using Nat.mul_le_mul_right S.card hfac
          omega
        have hXsq : cross_collisions S ≤ S.card * S.card := by
          have h := cross_collision_bound_factor_one S
          exact h.trans (Nat.sub_le _ _)
        have hDle : S.card * S.card ≤ 64 * (D * D) := by
          calc S.card * S.card
              ≤ (8 * D) * (8 * D) := Nat.mul_le_mul hRleD hRleD
            _ = 64 * (D * D) := by ring
        have h64D : 64 * (D * D) ≤
            16920 * (S.card * Nat.clog 2 S.card + D * D) := by
          have hle : D * D ≤ S.card * Nat.clog 2 S.card + D * D :=
            Nat.le_add_left _ _
          exact (Nat.mul_le_mul_right (D * D) (by norm_num : 64 ≤ 16920)).trans
            (Nat.mul_le_mul_left 16920 hle)
        have hXle : cross_collisions S ≤ 16920 *
            (S.card * Nat.clog 2 S.card + D * D) :=
          hXsq.trans (hDle.trans h64D)
        simpa [pow_two] using hXle

/-- **Theorem 1 (dimension-uniform collision bound).**  For every `K ≥ 1`,
`n`, and `S ⊆ A(n,K)`,
`X(S) ≤ 16920 (CL(|S|) + Δ(S)^2)`. -/
theorem uniform_collision_bound_all {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K)) :
    cross_collisions S ≤
      16920 * (S.card * Nat.clog 2 S.card +
        (sum_unique_roots S - sigma K S.card) ^ 2) :=
  uniform_collision_bound_aux K hK n S

end

end Arrangement

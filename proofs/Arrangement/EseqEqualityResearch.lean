import Arrangement.ArrangementExtraconnectivity
import Arrangement.CrossCollisionsResearch

/-!
# Equality case of `E_add_min_le` (Lemma B) — complete research file

**Status: proved, no `sorry`.** This file is deliberately *not* a root of the
default `Proofs` library, so it does not enter the `ProofAudit` / capstone
dependency chain. It records Lemma B, which is used conditionally by the
shellability reduction in `docs/shellability-strategies.md`.

`E_add_min_le` proves `E(a) + E(b) + min a b ≤ E(a + b)`. Lemma B
(`docs/shellability-strategies.md`, Strategy 2) characterizes equality.
For `a ≤ b` with top bit `T = 2^j ≤ b < 2T`:

* `a = 0`, `a = b`, or `b` a power of two: equality;
* `T ≤ a`: equality iff it holds for `(a - T, b - T)`;
* `a < T < b`: strict inequality.

Checked numerically for all `1 ≤ a ≤ b < 400` (no exceptions).

Proof plan: everything reduces to the top-bit split
`E(2^j + x) = E(2^j) + E(x) + x` for `x ≤ 2^j` (`E_seq_two_pow_add`), which in
turn follows from `popcount (2^j + i) = popcount i + 1` for `i < 2^j`
(`popcount_two_pow_add` in `CrossCollisionsResearch.lean`).
-/

/-- The equality pairs of Lemma B, for `a ≤ b`. -/
inductive EqPair : ℕ → ℕ → Prop
  | zero (b : ℕ) : EqPair 0 b
  | diag (a : ℕ) : EqPair a a
  | pow (j a : ℕ) : a ≤ 2 ^ j → EqPair a (2 ^ j)
  | shift (j a b : ℕ) : 2 ^ j ≤ a → a ≤ b → b < 2 ^ (j + 1) →
      EqPair (a - 2 ^ j) (b - 2 ^ j) → EqPair a b

/-- Top-bit split of `E_seq`. Sum `popcount_two_pow_add` over `i < x`. -/
lemma E_seq_two_pow_add (j x : ℕ) (hx : x ≤ 2 ^ j) :
    E_seq (2 ^ j + x) = E_seq (2 ^ j) + E_seq x + x := by
  have h := Arrangement.E_seq_sum_decomposition (j + 1) x (by simpa using hx)
  simpa using h

/-- Case `a = b`: `E(2a) = 2 E(a) + a` (this is `E_seq_even`). -/
lemma E_eq_case_diag (a : ℕ) : E_seq (a + a) = E_seq a + E_seq a + a := by
  rw [← two_mul, E_seq_even]; ring

/-- Case `b = 2^j`, `a ≤ b`: immediate from `E_seq_two_pow_add`. -/
lemma E_eq_case_pow (j a : ℕ) (ha : a ≤ 2 ^ j) :
    E_seq (a + 2 ^ j) = E_seq a + E_seq (2 ^ j) + a := by
  rw [add_comm a, E_seq_two_pow_add j a ha]; ring

/-- Shift step: with `T = 2^j ≤ a ≤ b < 2T`, equality for `(a, b)` is
    equivalent to equality for `(a - T, b - T)`.

    Sketch: write `a = T + a'`, `b = T + b'` with `a' ≤ b' < T`. Then
    `a + b = 2T + (a' + b')` with `a' + b' < 2T`, so `E_seq_two_pow_add`
    (at `j + 1`) and `E(2T) = 2E(T) + T` expand both sides; after cancelling
    `2E(T) + T + a' + b'`, what remains is exactly the equality for `(a', b')`. -/
lemma E_eq_shift_iff (j a b : ℕ) (hTa : 2 ^ j ≤ a) (hab : a ≤ b)
    (hb : b < 2 ^ (j + 1)) :
    E_seq (a + b) = E_seq a + E_seq b + a ↔
      E_seq ((a - 2 ^ j) + (b - 2 ^ j)) =
        E_seq (a - 2 ^ j) + E_seq (b - 2 ^ j) + (a - 2 ^ j) := by
  have hbT : 2 ^ j ≤ b := le_trans hTa hab
  have ha_eq : a = 2 ^ j + (a - 2 ^ j) := (Nat.add_sub_of_le hTa).symm
  have hb_eq : b = 2 ^ j + (b - 2 ^ j) := (Nat.add_sub_of_le hbT).symm
  have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
    rw [pow_succ]
    ring
  have ha'_le : a - 2 ^ j ≤ 2 ^ j := by omega
  have hb'_le : b - 2 ^ j ≤ 2 ^ j := by omega
  have hsum_lt : (a - 2 ^ j) + (b - 2 ^ j) ≤ 2 ^ (j + 1) := by
    omega
  have hsum_eq :
      a + b = 2 ^ (j + 1) + ((a - 2 ^ j) + (b - 2 ^ j)) := by
    omega
  have hEa : E_seq a = E_seq (2 ^ j) + E_seq (a - 2 ^ j) + (a - 2 ^ j) := by
    conv_lhs => rw [ha_eq]
    rw [E_seq_two_pow_add j (a - 2 ^ j) ha'_le]
  have hEb : E_seq b = E_seq (2 ^ j) + E_seq (b - 2 ^ j) + (b - 2 ^ j) := by
    conv_lhs => rw [hb_eq]
    rw [E_seq_two_pow_add j (b - 2 ^ j) hb'_le]
  have hEsum :
      E_seq (a + b) =
        E_seq (2 ^ (j + 1)) + E_seq ((a - 2 ^ j) + (b - 2 ^ j)) +
          ((a - 2 ^ j) + (b - 2 ^ j)) := by
    conv_lhs => rw [hsum_eq]
    rw [E_seq_two_pow_add (j + 1) ((a - 2 ^ j) + (b - 2 ^ j)) hsum_lt]
  have hEpow : E_seq (2 ^ (j + 1)) = E_seq (2 ^ j) + E_seq (2 ^ j) + 2 ^ j := by
    conv_lhs => rw [hpow]
    rw [E_seq_two_pow_add j (2 ^ j) (le_refl _)]
  rw [hEa, hEb, hEsum, hEpow]
  constructor <;> intro h <;> omega

/-- Strict case: `a < T = 2^j < b < 2T` gives strict inequality.

    Write `b = T + b'` with `0 < b' < T`. Split on whether `a + b'` crosses
    `T`. In the low case `E_add_min_le a b'` is strict because
    `min a b' > 0`. In the carry case `c = a + b' - T` satisfies
    `c < min a b'`, so the top-bit splits and `E_add_min_le` again give
    strictness. -/
lemma E_lt_of_below_top (j a b : ℕ) (ha : a < 2 ^ j) (ha0 : 0 < a)
    (hTb : 2 ^ j < b) (hb : b < 2 ^ (j + 1)) :
    E_seq a + E_seq b + a < E_seq (a + b) := by
  let T := 2 ^ j
  have hT : T = 2 ^ j := rfl
  have hpow : 2 ^ (j + 1) = T + T := by
    dsimp [T]
    rw [pow_succ]
    omega
  have hy_pos : 0 < b - T := by omega
  have hy_lt : b - T < T := by omega
  have hb_eq : b = T + (b - T) := (Nat.add_sub_of_le (by omega : T ≤ b)).symm
  have hsum : a + b = T + (a + (b - T)) := by omega
  have hEb : E_seq b = E_seq T + E_seq (b - T) + (b - T) := by
    rw [hb_eq]
    simpa [T] using E_seq_two_pow_add j (b - T) (by omega)
  by_cases hlow : a + (b - T) < T
  · have hEab : E_seq (a + b) = E_seq T + E_seq (a + (b - T)) +
        (a + (b - T)) := by
      rw [hsum, E_seq_two_pow_add j (a + (b - T)) (by simpa [T] using le_of_lt hlow)]
    have hsub := E_add_min_le a (b - T)
    have hmin : 0 < min a (b - T) := by omega
    omega
  · have hc_le : a + (b - T) - T ≤ T := by omega
    have hsplit : a + (b - T) = T + (a + (b - T) - T) := by omega
    have hEay : E_seq (a + (b - T)) =
        E_seq T + E_seq (a + (b - T) - T) + (a + (b - T) - T) := by
      rw [hsplit]
      simpa [T, Nat.add_sub_cancel_left] using
        E_seq_two_pow_add j (a + (b - T) - T) (by simpa [T] using hc_le)
    have h2T : a + b = 2 ^ (j + 1) + (a + (b - T) - T) := by omega
    have hEab : E_seq (a + b) = E_seq (2 ^ (j + 1)) +
        E_seq (a + (b - T) - T) + (a + (b - T) - T) := by
      rw [h2T]
      exact E_seq_two_pow_add (j + 1) _ (by omega)
    have hE2T : E_seq (2 ^ (j + 1)) = 2 * E_seq T + T := by
      rw [pow_succ, mul_comm, E_seq_even]
    have hsub := E_add_min_le a (b - T)
    have hmin : a + (b - T) - T < min a (b - T) := by omega
    omega

/-- **Lemma B.** Equality in `E_add_min_le` (for `a ≤ b`) holds exactly on
    `EqPair`. -/
theorem E_add_min_eq_iff (a b : ℕ) (hab : a ≤ b) :
    E_seq (a + b) = E_seq a + E_seq b + a ↔ EqPair a b := by
  constructor
  · revert a
    induction b using Nat.strong_induction_on with
    | ind b ih =>
      intro a hab hEq
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · exact EqPair.zero b
      by_cases hab_eq : a = b
      · subst hab_eq
        exact EqPair.diag a
      have hlt : a < b := lt_of_le_of_ne hab hab_eq
      have hb0 : b ≠ 0 := by omega
      let j := Nat.log2 b
      let T := 2 ^ j
      have hlog : T ≤ b ∧ b < 2 ^ (j + 1) := by
        have := (Nat.log2_eq_iff hb0).mp rfl
        simpa [T, j] using this
      have hTle : T ≤ b := hlog.1
      have hTlt : b < 2 ^ (j + 1) := hlog.2
      by_cases hbpow : b = T
      · have hbT : b = 2 ^ j := by simpa [T] using hbpow
        rw [hbT]
        exact EqPair.pow j a (by omega)
      · have hTb : T < b := lt_of_le_of_ne hTle (Ne.symm hbpow)
        by_cases haT : T ≤ a
        · have hEq' : E_seq ((a - T) + (b - T)) =
              E_seq (a - T) + E_seq (b - T) + (a - T) :=
            (E_eq_shift_iff j a b (by simpa [T] using haT) hab hTlt).mp hEq
          have hbTlt : b - T < b := by omega
          have hab' : a - T ≤ b - T := by omega
          have hpair := ih (b - T) hbTlt (a - T) hab' hEq'
          exact EqPair.shift j a b (by simpa [T] using haT) hab hTlt hpair
        · have haT' : a < T := lt_of_not_ge haT
          have hcontr := E_lt_of_below_top j a b
            (by simpa [T] using haT') ha0
            (by simpa [T] using hTb) hTlt
          omega
  · intro h
    induction h with
    | zero b => simp [E_seq]
    | diag a => exact E_eq_case_diag a
    | pow j a ha => exact E_eq_case_pow j a ha
    | shift j a b hTa hab hb hrec =>
        rename_i ihEq
        exact (E_eq_shift_iff j a b hTa hab hb).mpr (ihEq (by omega))

private lemma pow_two_mono (i j : ℕ) (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := by
  induction h with
  | refl => rfl
  | @step j _ ih =>
    calc
      2 ^ i ≤ 2 ^ j := ih
      _ ≤ 2 ^ (j + 1) := by rw [pow_succ]; omega

/-- **Two-slice classification.** Let `a < b` be a two-slice equality pair
    whose smaller slice does *not* give the drop
    (`popcount (a - 1) + 1 ≠ popcount (a + b - 1)`). Then it is a leftover:
    the gap is below the lowest set bit of `a`, and the larger slice gives the
    drop, `popcount (b - 1) = popcount (a + b - 1)`. So every two-slice
    equality pair either has a smaller-slice drop or is a leftover; there is no
    third (unclassified) kind. -/
theorem EqPair_leftover_low_block (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (heq : E_seq (a + b) = E_seq a + E_seq b + a)
    (hno : popcount (a - 1) + 1 ≠ popcount (a + b - 1)) :
    (∃ j, 2 ^ j ∣ a ∧ b - a < 2 ^ j) ∧
      popcount (b - 1) = popcount (a + b - 1) := by
  have hp := (E_add_min_eq_iff a b (Nat.le_of_lt hab)).mp heq
  induction hp with
  | zero b => omega
  | diag a => omega
  | pow j a hpow =>
    have hR : a + 2 ^ j - 1 = 2 ^ j + (a - 1) := by omega
    have hpop := Arrangement.popcount_two_pow_add (j := j) (m := a - 1) (by omega)
    have : popcount (a + 2 ^ j - 1) = popcount (a - 1) + 1 := by
      rw [hR, hpop]
    omega
  | @shift j a b hTa hab' hb hp ih =>
    have ha'lt : a - 2 ^ j < b - 2 ^ j := by omega
    have hsum' : a - 2 ^ j + (b - 2 ^ j) - 1 < 2 ^ (j + 1) := by omega
    by_cases hzero : a - 2 ^ j = 0
    · refine ⟨⟨j, ?_, ?_⟩, ?_⟩
      · have haeq : a = 2 ^ j + (a - 2 ^ j) := (Nat.add_sub_of_le hTa).symm
        rw [haeq, hzero]
        simp
      · omega
      · -- `a = 2^j`, `b = 2^j + c` with `0 < c < 2^j`.
        have hc : b - 2 ^ j - 1 < 2 ^ j := by omega
        have hB : b - 1 = 2 ^ j + (b - 2 ^ j - 1) := by omega
        have hR : a + b - 1 = 2 ^ (j + 1) + (b - 2 ^ j - 1) := by
          rw [pow_succ]; omega
        rw [hB, hR, Arrangement.popcount_two_pow_add hc,
          Arrangement.popcount_two_pow_add (by rw [pow_succ]; omega)]
    · have ha' : 0 < a - 2 ^ j := by omega
      have hlastA : popcount (a - 1) = popcount (a - 2 ^ j - 1) + 1 := by
        have hidx : a - 1 = 2 ^ j + (a - 2 ^ j - 1) := by omega
        rw [hidx, Arrangement.popcount_two_pow_add (by omega)]
      have hlastB : popcount (b - 1) = popcount (b - 2 ^ j - 1) + 1 := by
        have hidx : b - 1 = 2 ^ j + (b - 2 ^ j - 1) := by omega
        rw [hidx, Arrangement.popcount_two_pow_add (by omega)]
      have hlastR : popcount (a + b - 1) =
          popcount (a - 2 ^ j + (b - 2 ^ j) - 1) + 1 := by
        have hidx : a + b - 1 = 2 ^ (j + 1) +
            (a - 2 ^ j + (b - 2 ^ j) - 1) := by omega
        rw [hidx, Arrangement.popcount_two_pow_add (by simpa [pow_succ] using hsum')]
      have hno' : popcount (a - 2 ^ j - 1) + 1 ≠
          popcount (a - 2 ^ j + (b - 2 ^ j) - 1) := by omega
      have heq' : E_seq ((a - 2 ^ j) + (b - 2 ^ j)) =
          E_seq (a - 2 ^ j) + E_seq (b - 2 ^ j) + (a - 2 ^ j) :=
        (E_add_min_eq_iff _ _ (Nat.le_of_lt ha'lt)).mpr hp
      obtain ⟨⟨i, hdiv, hgap⟩, hlast'⟩ := ih ha' ha'lt heq' hno'
      have hpowle : 2 ^ i ≤ a - 2 ^ j := Nat.le_of_dvd ha' hdiv
      have hij : i < j := by
        by_contra hnot
        have hji : j ≤ i := Nat.le_of_not_gt hnot
        have := pow_two_mono j i hji
        omega
      have hdivT : 2 ^ i ∣ 2 ^ j := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hij)
        rw [pow_add]
        exact ⟨2 ^ d, by ring⟩
      have haeq : a = 2 ^ j + (a - 2 ^ j) := (Nat.add_sub_of_le hTa).symm
      refine ⟨⟨i, ?_, ?_⟩, ?_⟩
      · rw [haeq]
        exact dvd_add hdivT hdiv
      · omega
      · omega

/-! ## Multi-slice strictness with a unique largest slice -/

/-- With at least two positive entries, the maximum is below the sum. -/
lemma foldr_max_lt_sum_of_two_pos (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hlen : 2 ≤ l.length) : l.foldr max 0 < l.sum := by
  match l, hlen with
  | x :: y :: t, _ =>
    have hx : 0 < x := hpos x (by simp)
    have hy : 0 < y := hpos y (by simp)
    have hrest := foldr_max_le_sum (y :: t)
    have hys : y ≤ (y :: t).sum := by simp
    change max x ((y :: t).foldr max 0) < x + (y :: t).sum
    omega

/-- If every entry is below `a`, so is the maximum (for a nonempty list). -/
lemma foldr_max_lt_of_forall_lt (l : List ℕ) (a : ℕ) (ha : 0 < a)
    (hlt : ∀ x ∈ l, x < a) : l.foldr max 0 < a := by
  induction l with
  | nil => simpa using ha
  | cons x t ih =>
    have hx : x < a := hlt x (by simp)
    have ht := ih (fun y hy => hlt y (by simp [hy]))
    change max x (t.foldr max 0) < a
    omega

/-- **Unique largest slice forces two slices.** If `a` is strictly larger than
    every other slice size and there are at least two other (positive) slices,
    the multi-slice bound `Σ E(a_i) + R - max ≤ E(R)` is strict. Hence an
    equality configuration with a unique largest slice has exactly two slices.

    Proof: with `S = l.sum` and `M = max l`, `E_seq_list_sum_le` gives
    `Σ E(l) + S - M ≤ E(S)`, and `M < min a S`, so `E_add_min_le a S` is
    strict. -/
theorem E_list_strict_of_unique_max (a : ℕ) (l : List ℕ)
    (hlt : ∀ x ∈ l, x < a) (hpos : ∀ x ∈ l, 0 < x) (hlen : 2 ≤ l.length) :
    E_seq a + (l.map E_seq).sum + l.sum < E_seq (a + l.sum) := by
  have hMS := foldr_max_lt_sum_of_two_pos l hpos hlen
  have hne : l ≠ [] := by rintro rfl; simp at hlen
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hne
  have ha : 0 < a := lt_of_le_of_lt (Nat.zero_le x) (hlt x hx)
  have hMa := foldr_max_lt_of_forall_lt l a ha hlt
  have htail := E_seq_list_sum_le l (l.foldr max 0) le_rfl
  have hle := foldr_max_le_sum l
  have hpair := E_add_min_le a l.sum
  have hmin : l.foldr max 0 < min a l.sum := lt_min hMa hMS
  omega

/-- **Three or more slices force a tie.** If `a` is the largest slice size, the
    other entries are positive, there are at least two of them, and the
    multi-slice bound is an equality, then some other slice also has size `a`.
    This is the contrapositive of `E_list_strict_of_unique_max`. -/
theorem three_slices_tied (a : ℕ) (l : List ℕ)
    (hmax : ∀ x ∈ l, x ≤ a) (hpos : ∀ x ∈ l, 0 < x)
    (hlen : 2 ≤ l.length)
    (heq : E_seq (a + l.sum) = E_seq a + (l.map E_seq).sum + l.sum) :
    ∃ x ∈ l, x = a := by
  by_contra h
  have hlt : ∀ x ∈ l, x < a := by
    intro x hx
    have hxle := hmax x hx
    have hne : x ≠ a := by
      intro hxa
      exact h ⟨x, hx, hxa⟩
    omega
  have hstrict := E_list_strict_of_unique_max a l hlt hpos hlen
  omega

/-! ## Multi-slice equality: the smallest slice gives the drop -/

/-- **Smallest-slice drop.** Let `s` be the smallest slice and `l` the other
    slices, at least two of them. If the multi-slice bound is an equality, then
    the rest `B = Σ l` is a power of two `≥ 2s`, and removing one vertex from
    the `s`-slice changes `E` by exactly the right amount:
    `popcount (s - 1) + 1 = popcount (R - 1)`, `R = s + Σ l`.

    The maximum of the whole partition is `l.foldr max 0`, because `s` is no
    larger than every entry of `l`. The statement does not itself assume tied
    maxima; it applies to every equality configuration with at least three
    slices, and `E_list_strict_of_unique_max` is what forces at least three
    slices in the tied case.

    Proof: equality forces `E(s + B) = E(s) + E(B) + s`, so `EqPair s B` by
    Lemma B. Since `B ≥ 2s`, the `diag` and `shift` cases are impossible, so
    `B = 2^j` with `s ≤ 2^j`, and `E_seq_two_pow_add` at `s` and `s - 1` gives
    the popcount identity. -/
theorem smallest_slice_drop (s : ℕ) (l : List ℕ) (hs : 0 < s)
    (hge : ∀ x ∈ l, s ≤ x) (hlen : 2 ≤ l.length)
    (heq : E_seq (s + l.sum) + l.foldr max 0 =
      E_seq s + (l.map E_seq).sum + (s + l.sum)) :
    (∃ j, l.sum = 2 ^ j) ∧
      popcount (s - 1) + 1 = popcount (s + l.sum - 1) := by
  have h2s : 2 * s ≤ l.sum := by
    match l, hlen with
    | x :: y :: t, _ =>
      have hx := hge x (by simp)
      have hy := hge y (by simp)
      simp only [List.sum_cons]
      omega
  have htail := E_seq_list_sum_le l (l.foldr max 0) le_rfl
  have hle := foldr_max_le_sum l
  have hpair := E_add_min_le s l.sum
  have hmin : min s l.sum = s := min_eq_left (by omega)
  have hEq : E_seq (s + l.sum) = E_seq s + E_seq l.sum + s := by omega
  generalize hB : l.sum = B at h2s hEq ⊢
  have hP := (E_add_min_eq_iff s B (by omega)).mp hEq
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  cases hP with
  | diag => omega
  | shift j _ _ hTa _ hb _ =>
    have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    omega
  | pow j _ hj =>
    refine ⟨⟨j, rfl⟩, ?_⟩
    have h1 := E_seq_two_pow_add j (t + 1) hj
    have h0 := E_seq_two_pow_add j t (by omega)
    have hs1 : E_seq (t + 1) = E_seq t + popcount t := rfl
    have hR : E_seq (2 ^ j + t + 1) = E_seq (2 ^ j + t) + popcount (2 ^ j + t) :=
      rfl
    have hidx : t + 1 + 2 ^ j - 1 = 2 ^ j + t := by omega
    rw [show t + 1 - 1 = t by omega, hidx]
    rw [← add_assoc] at h1
    omega

/-- **No four slices.** An equality configuration has at most three slices.
    Let `s ≤ t` be the two smallest slices and `l` the rest (at least two
    slices, all `≥ t`). Tightness makes the tail `t :: l` an equality
    configuration too, so `smallest_slice_drop` applies twice: `t + Σ l = 2^j`
    and `Σ l = 2^{j'}`. Then `t = 2^j - 2^{j'} ≥ 2^{j'}`, while `Σ l ≥ 2t`,
    which is impossible. -/
theorem no_four_slices (s t : ℕ) (l : List ℕ) (hs : 0 < s) (hst : s ≤ t)
    (htl : ∀ x ∈ l, t ≤ x) (hlen : 2 ≤ l.length)
    (heq : E_seq (s + (t :: l).sum) + (t :: l).foldr max 0 =
      E_seq s + ((t :: l).map E_seq).sum + (s + (t :: l).sum)) : False := by
  have hsl : ∀ x ∈ t :: l, s ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hst
    · exact le_trans hst (htl x hx)
  have hlen' : 2 ≤ (t :: l).length := by simp; omega
  obtain ⟨j, hj⟩ := (smallest_slice_drop s (t :: l) hs hsl hlen' heq).1
  -- The tail is itself an equality configuration.
  have htail := E_seq_list_sum_le (t :: l) ((t :: l).foldr max 0) le_rfl
  have hle := foldr_max_le_sum (t :: l)
  have hpair := E_add_min_le s (t :: l).sum
  have h2s : 2 * s ≤ (t :: l).sum := by
    match l, hlen with
    | x :: y :: r, _ =>
      have hx := htl x (by simp)
      have hy := htl y (by simp)
      simp only [List.sum_cons]
      omega
  have hmin : min s (t :: l).sum = s := min_eq_left (by omega)
  have htailEq : E_seq (t :: l).sum + (t :: l).foldr max 0 =
      ((t :: l).map E_seq).sum + (t :: l).sum := by omega
  -- The maximum of `t :: l` is the maximum of `l`.
  have hmax : (t :: l).foldr max 0 = l.foldr max 0 := by
    match l, hlen with
    | x :: r, _ =>
      have hx := htl x (by simp)
      change max t (max x (r.foldr max 0)) = max x (r.foldr max 0)
      omega
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have heq' : E_seq (t + l.sum) + l.foldr max 0 =
      E_seq t + (l.map E_seq).sum + (t + l.sum) := by
    simp only [List.sum_cons, List.map_cons, List.foldr_cons] at htailEq hmax ⊢
    omega
  obtain ⟨j', hj'⟩ := (smallest_slice_drop t l ht htl hlen heq').1
  have hsum : (t :: l).sum = t + l.sum := by simp
  have h2t : 2 * t ≤ l.sum := by
    match l, hlen with
    | x :: y :: r, _ =>
      have hx := htl x (by simp)
      have hy := htl y (by simp)
      simp only [List.sum_cons]
      omega
  have hlt : j' < j := by
    by_contra hnot
    have := pow_two_mono j j' (Nat.le_of_not_gt hnot)
    omega
  have := pow_two_mono (j' + 1) j hlt
  rw [pow_succ] at this
  omega

/-- **Two equal slices.** The remaining tied-largest case is exactly two equal
    slices `(a,a)`. The smaller (either) slice already gives the required drop,
    because `2a - 1 = 2(a - 1) + 1`. -/
lemma two_equal_slices_drop (a : ℕ) (ha : 0 < a) :
    popcount (a - 1) + 1 = popcount (a + a - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
  have h2 : t + 1 + (t + 1) - 1 = 2 * t + 1 := by omega
  rw [show t + 1 - 1 = t by omega, h2, popcount_odd]

/-- Sanity check on one equality pair `(4, 7)` and one strict pair `(5, 7)`.
    `popcount` is well-founded recursion, so `decide` cannot reduce it;
    `native_decide` trusts `Lean.ofReduceBool`. -/
example : E_seq (4 + 7) = E_seq 4 + E_seq 7 + 4 ∧
    E_seq (5 + 7) ≠ E_seq 5 + E_seq 7 + 5 := by
  native_decide

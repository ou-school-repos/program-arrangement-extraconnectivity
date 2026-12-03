import Arrangement.ArrangementExtraconnectivity

/-!
# Equality case of `E_add_min_le` (Lemma B) — research skeleton

**Status: skeleton.** Every `sorry` below is open. This file is deliberately
*not* a root of the default `Proofs` library, so it does not enter the
`ProofAudit` / capstone dependency chain.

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
  sorry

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
  sorry

/-- Strict case: `a < T = 2^j < b < 2T` gives strict inequality.

    This is the only genuinely new estimate. Plan: write `b = T + b'` with
    `0 < b' < T`; reduce to a strict form of `E_add_min_le` for
    `(a, b')` against the carry produced when `a + b'` crosses `T`. -/
lemma E_lt_of_below_top (j a b : ℕ) (ha : a < 2 ^ j) (ha0 : 0 < a)
    (hTb : 2 ^ j < b) (hb : b < 2 ^ (j + 1)) :
    E_seq a + E_seq b + a < E_seq (a + b) := by
  sorry

/-- **Lemma B.** Equality in `E_add_min_le` (for `a ≤ b`) holds exactly on
    `EqPair`. -/
theorem E_add_min_eq_iff (a b : ℕ) (hab : a ≤ b) :
    E_seq (a + b) = E_seq a + E_seq b + a ↔ EqPair a b := by
  sorry

/-- Sanity check on one equality pair `(4, 7)` and one strict pair `(5, 7)`.
    `popcount` is well-founded recursion, so `decide` cannot reduce it;
    `native_decide` trusts `Lean.ofReduceBool`. -/
example : E_seq (4 + 7) = E_seq 4 + E_seq 7 + 4 ∧
    E_seq (5 + 7) ≠ E_seq 5 + E_seq 7 + 5 := by
  native_decide

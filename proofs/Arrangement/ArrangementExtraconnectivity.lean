import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Arrangement.ArrDefs

/-!
# Arrangement Graph Boundary Framework

Formal verification of the boundary identities and conditional isoperimetric
framework for the arrangement graph A(n,k). The unrestricted lower-bound claim
is refuted by the Star counterexample documented below.

## Main Result

The formal development proves the exact boundary identities, the defect bound,
and the Hamming-ball evaluation. The global minimum-boundary conclusion is
conditional on an explicit lower-bound premise; no
unrestricted isoperimetric theorem is claimed here.

## Proof Architecture

1. **Subadditivity of A000788** — `E_add_min_le`: The core combinatorial inequality
   E(x) + E(y) + min(x,y) ≤ E(x+y) proven by strong induction on x+y.

2. **Hypercube Embedding** — `embed_cube`, `can_embed_hypercube`: Maps Q_d into A(n,k)
   via symbol substitution, preserving injectivity.

3. **The Defect Bound** — `sum_unique_roots_lower_bound`: D(V') ≤ E(|V'|) where
   D(V') = |V'|·k − sum_unique_roots(V') measures root duplication.

4. **Total Coordinate Edges** — `total_coord_edges_eq`: the unconditional fiber-counting
   identity `external_neighbors V' + cross_collisions V' + R·k = U(V')·(n−k+1)`, from
   which the exact penalty identities in `Arrangement/PenaltyExact.lean` follow with no
   further hypotheses. (An earlier "Collision-Adjusted Bound" hypothesis that attempted
   a dimension-independent bound on combined waste was refuted by the Star Graph
   counterexample and has been removed; see `docs/lean-proof-status.md`'s "Superseded"
   note.)

5. **Conditional boundary composition** — the legacy Hamming-ball composition
   statements below are explicitly conditional; they are not unconditional
   isoperimetric results. The refuted unrestricted inequality is kept outside
   the active source tree under `Arrangement/refuted/`.

The active development proves boundary identities, defect bounds, the global
factor-one collision estimate, and an unconditional small-volume lower bound.
It does not prove a universal Hamming-ball minimum-boundary theorem. The
Hamming-ball cross-collision evaluation is proved by
`CrossTop.hb_cross_collisions_closed`. See `docs/lean-proof-status.md` for the
current theorem status.

## References

- Cheng & Lipták, "Fault tolerant measures for arrangement graphs"
- See `docs/collision-axiom-roadmap.md` for the Kruskal-Katona formalization path
-/

/-!
## Subadditivity of A000788

The binary weight sequence E(n) = Σ_{i<n} popcount(i) (OEIS A000788) satisfies
the subadditivity inequality E(x) + E(y) + min(x,y) ≤ E(x+y). This is the
combinatorial engine that drives the defect bound.
-/

/-- Population count (Hamming weight): number of 1-bits in the binary representation. -/
def popcount (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else (n % 2) + popcount (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- OEIS A000788: cumulative popcount, `E(n) = Σ_{i<n} popcount(i)`.
    This is the coefficient sequence in the isoperimetric formula. -/
def E_seq : ℕ → ℕ
  | 0 => 0
  | n + 1 => E_seq n + popcount n

lemma popcount_even (m : ℕ) : popcount (2 * m) = popcount m := by
  if h : m = 0 then subst h; rfl
  else
    have h1 : 2 * m ≠ 0 := by omega
    have h_pop : popcount (2 * m) = if h : 2 * m = 0 then 0 else (2 * m) % 2 + popcount ((2 * m) / 2) := by rw [popcount]
    rw [h_pop, dite_eq_right h1]
    have h2 : (2 * m) % 2 = 0 := by omega
    have h3 : (2 * m) / 2 = m := by omega
    rw [h2, h3, Nat.zero_add]

lemma popcount_odd (m : ℕ) : popcount (2 * m + 1) = popcount m + 1 := by
  have h1 : 2 * m + 1 ≠ 0 := by omega
  have h_pop : popcount (2 * m + 1) = if h : 2 * m + 1 = 0 then 0 else (2 * m + 1) % 2 + popcount ((2 * m + 1) / 2) := by rw [popcount]
  rw [h_pop, dite_eq_right h1]
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  have h3 : (2 * m + 1) / 2 = m := by omega
  rw [h2, h3, Nat.add_comm]

lemma E_seq_even (m : ℕ) : E_seq (2 * m) = 2 * E_seq m + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc E_seq (2 * (m + 1))
      _ = E_seq (2 * m + 1) + popcount (2 * m + 1) := rfl
      _ = E_seq (2 * m) + popcount (2 * m) + popcount (2 * m + 1) := rfl
      _ = 2 * E_seq m + m + popcount m + (popcount m + 1) := by rw [ih, popcount_even, popcount_odd]
      _ = 2 * (E_seq m + popcount m) + (m + 1) := by omega
      _ = 2 * E_seq (m + 1) + (m + 1) := rfl

lemma E_seq_odd (m : ℕ) : E_seq (2 * m + 1) = E_seq m + E_seq (m + 1) + m := by
  calc E_seq (2 * m + 1)
    _ = E_seq (2 * m) + popcount (2 * m) := rfl
    _ = 2 * E_seq m + m + popcount m := by rw [E_seq_even, popcount_even]
    _ = E_seq m + (E_seq m + popcount m) + m := by omega
    _ = E_seq m + E_seq (m + 1) + m := rfl

/-- **Subadditivity of A000788**: E(x) + E(y) + min(x,y) ≤ E(x+y).
    Proven by strong induction on x+y, case-splitting on the parity of both
    arguments and applying the even/odd recurrences. -/
theorem E_add_min_le (x y : ℕ) : E_seq x + E_seq y + min x y ≤ E_seq (x + y) := by
  induction h : x + y using Nat.strong_induction_on generalizing x y
  case ind n ih =>
  subst h
  if hx : x = 0 then
    subst hx; show E_seq 0 + E_seq y + min 0 y ≤ E_seq (0 + y); simp [show E_seq 0 = 0 from rfl]
  else if hy : y = 0 then
    subst hy; show E_seq x + E_seq 0 + min x 0 ≤ E_seq (x + 0); simp [show E_seq 0 = 0 from rfl]
  else
    obtain ⟨a, rfl | rfl⟩ : ∃ a, x = 2 * a ∨ x = 2 * a + 1 := ⟨x / 2, by omega⟩
    · obtain ⟨b, rfl | rfl⟩ : ∃ b, y = 2 * b ∨ y = 2 * b + 1 := ⟨y / 2, by omega⟩
      · -- Case: Even, Even
        have h_lt : a + b < 2 * a + 2 * b := by omega
        have ih1 := ih (a + b) h_lt a b rfl
        rw [E_seq_even a, E_seq_even b]
        have h_sum : 2 * a + 2 * b = 2 * (a + b) := by omega
        rw [h_sum, E_seq_even (a + b)]
        have hmin : min (2 * a) (2 * b) = 2 * min a b := by omega
        omega
      · -- Case: Even, Odd
        have h_lt1 : a + b < 2 * a + (2 * b + 1) := by omega
        have h_lt2 : a + (b + 1) < 2 * a + (2 * b + 1) := by omega
        have ih1 := ih (a + b) h_lt1 a b rfl
        have ih2 := ih (a + b + 1) h_lt2 a (b + 1) rfl
        rw [E_seq_even a, E_seq_odd b]
        have h_sum : 2 * a + (2 * b + 1) = 2 * (a + b) + 1 := by omega
        rw [h_sum, E_seq_odd]
        have hmin : min (2 * a) (2 * b + 1) ≤ min a b + min a (b + 1) := by omega
        omega
    · obtain ⟨b, rfl | rfl⟩ : ∃ b, y = 2 * b ∨ y = 2 * b + 1 := ⟨y / 2, by omega⟩
      · -- Case: Odd, Even
        have h_lt1 : a + b < 2 * a + 1 + 2 * b := by omega
        have h_lt2 : a + 1 + b < 2 * a + 1 + 2 * b := by omega
        have ih1 := ih (a + b) h_lt1 a b rfl
        have ih2 := ih (a + 1 + b) h_lt2 (a + 1) b rfl
        rw [E_seq_odd a, E_seq_even b]
        have h_sum : 2 * a + 1 + 2 * b = 2 * (a + b) + 1 := by omega
        rw [h_sum, E_seq_odd]
        have h_eq : a + 1 + b = a + b + 1 := by omega
        rw [h_eq] at ih2
        have hmin : min (2 * a + 1) (2 * b) ≤ min a b + min (a + 1) b := by omega
        omega
      · -- Case: Odd, Odd
        have h_lt1 : a + b + 1 < 2 * a + 1 + (2 * b + 1) := by omega
        have h_lt2 : a + 1 + b < 2 * a + 1 + (2 * b + 1) := by omega
        have ih1 := ih (a + b + 1) h_lt1 a (b + 1) rfl
        have ih2 := ih (a + 1 + b) h_lt2 (a + 1) b rfl
        rw [E_seq_odd a, E_seq_odd b]
        have h_sum : 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) := by omega
        rw [h_sum, E_seq_even]
        have h_eq : a + 1 + b = a + b + 1 := by omega
        rw [h_eq] at ih2
        have hmin1 : min (2 * a + 1) (2 * b + 1) = 2 * min a b + 1 := by omega
        have hmin2 : 2 * min a b ≤ min a (b + 1) + min (a + 1) b := by omega
        omega



/-!
## Hypercube Embedding

The Hamming Ball in A(n,k) is constructed by embedding the d-dimensional
hypercube Q_d into A(n,k) via symbol substitution: bit 0 → base symbol p,
bit 1 → fresh symbol (k + p). The dimension d = ⌈log₂ R⌉ suffices to
embed R vertices.
-/

/-- A vertex in the d-dimensional hypercube Q_d is a d-bit vector. -/
abbrev Cube (d : ℕ) := Fin d → Bool
variable {n k : ℕ}

-- ArrVertex, arr_adjacent, external_neighbors imported from ArrDefs

/-- Bit length: ⌈log₂(x+1)⌉, the number of bits needed to represent x. -/
def bit_length (x : ℕ) : ℕ := Nat.size x

/-- Embedding precondition: can we embed R vertices of Q_d into A(n,k)?
    Requires `d ≤ k` (enough coordinates to flip) and `k + d ≤ n` (enough
    fresh symbols). Uses addition to avoid the ℕ saturating subtraction trap. -/
def can_embed_hypercube (R n k : ℕ) : Prop :=
  k + bit_length (R - 1) ≤ n ∧ bit_length (R - 1) ≤ k

/-- Map hypercube vertex to arrangement graph vertex.
    If bit p is true → use fresh symbol (k + p), else → use base symbol p. -/
def embed_cube (n k d : ℕ) (_hk : d ≤ k) (hnk : k + d ≤ n) (v : Cube d) : Fin k → Fin n :=
  fun p =>
    if hp : p.val < d then
      if v ⟨p.val, hp⟩ = true then
        ⟨k + p.val, by omega⟩
      else
        ⟨p.val, by omega⟩
    else
      ⟨p.val, by omega⟩

/-- The embedding is injective: fresh symbols (≥ k) never collide with base
    symbols (< k), and within each class the mapping is injective by construction. -/
lemma embedding_is_injective (d : ℕ) (v : Cube d)
    (hk : d ≤ k) (hnk : k + d ≤ n) :
    Function.Injective (embed_cube n k d hk hnk v) := by
  intro p1 p2 heq
  ext
  simp only [embed_cube] at heq
  have hval := Fin.val_eq_of_eq heq
  by_cases h1 : p1.val < d <;> by_cases h2 : p2.val < d <;> simp [h1, h2] at hval
  · by_cases hv1 : v ⟨p1.val, h1⟩ = true <;> by_cases hv2 : v ⟨p2.val, h2⟩ = true <;>
      simp [hv1, hv2] at hval <;> omega
  · by_cases hv1 : v ⟨p1.val, h1⟩ = true <;> simp [hv1] at hval <;> omega
  · by_cases hv2 : v ⟨p2.val, h2⟩ = true <;> simp [hv2] at hval <;> omega
  · omega

def embed_vertex (n k d : ℕ) (v : Cube d) (hk : d ≤ k) (hnk : k + d ≤ n) :
    ArrVertex n k :=
  ⟨embed_cube n k d hk hnk v, embedding_is_injective d v hk hnk⟩

/-- Cumulative bit length: `sum_bit_length(R) = Σ_{i=1}^{R-1} bit_length(i)`. -/
def sum_bit_length : ℕ → ℕ
  | 0 => 0
  | n + 1 => sum_bit_length n + bit_length n

/-- The collision constant used by the Hamming-ball boundary formula. It records
    external multiplicity excess/open-square corner overlap, not the number of
    induced 4-cycles. -/
def C_constant (R : ℕ) : ℕ :=
  (R - 1) + sum_bit_length R - E_seq R

/-!
## Root Projection and Unique Roots

Drop coordinate p from a k-length injective sequence to get a (k−1)-length
"root". The number of distinct roots `unique_roots(p, V')` controls the
coordinate-wise boundary size. The "defect" D(V') = |V'|·k − Σ unique_roots
measures how much root duplication exists.
-/

/-- Drop coordinate `p` from an arrangement vertex to get a (k-1)-sequence root -/
def drop_pos {n k : ℕ} (v : ArrVertex n k) (p : Fin k) : {x : Fin k // x ≠ p} → Fin n :=
  fun q => v.val q.val

/-- The number of unique roots when projecting V' along coordinate `p`.
    This exactly formalizes `anon_coeff` from the C++ predictor! -/
def unique_roots {n k : ℕ} (p : Fin k) (V' : Finset (ArrVertex n k)) : ℕ :=
  (V'.image (fun v => drop_pos v p)).card

/-- Sum of unique_roots across all k dimensions -/
def sum_unique_roots {n k : ℕ} (V' : Finset (ArrVertex n k)) : ℕ :=
  (Finset.univ : Finset (Fin k)).val.map (fun p => unique_roots p V') |>.sum

/-!
## The Algebraic Squeeze

Generalizes `E_add_min_le` from binary splits to arbitrary partitions.
This is the algebraic engine that powers the Defect Bound.

**Key Insight (Triangle Anomaly)**: The naive path (sum edges over dimensions,
apply Harper) is WRONG because Harper bounds edges in *hypercubes*, not
arrangement graph cliques. Example: R=3 in A(n,1), the triangle K₃ has
3 edges > E(3) = 2.

Instead, we prove D(V') ≤ E(|V'|) where D(V') = |V'|·k − sum_unique_roots
is the "Defect". This bound holds even for cliques (the triangle has
defect 3·1 − 1 = 2 ≤ E(3) = 2).
-/

lemma foldr_max_le_sum (l : List ℕ) : l.foldr max 0 ≤ l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change max a (t.foldr max 0) ≤ a + t.sum
    omega

lemma E_seq_add_bound (a E_t S_t Mt y : ℕ)
    (h1 : E_t + S_t - Mt ≤ E_seq S_t)
    (h2 : a ≤ y)
    (h3 : Mt ≤ y)
    (h4 : Mt ≤ S_t) :
    E_seq a + E_t + (a + S_t) - y ≤ E_seq (a + S_t) := by
  have step3 : E_seq a + E_t + (a + S_t) - y ≤
    E_seq a + (E_t + S_t - Mt) + min a S_t := by omega
  have step4 : E_seq a + (E_t + S_t - Mt) + min a S_t ≤
    E_seq a + E_seq S_t + min a S_t := by omega
  have step5 := E_add_min_le a S_t
  omega

/--
  The generalized subadditivity of A000788 for any partition.
  If y ≥ max(partition sizes), the defect bound holds.
-/
lemma E_seq_list_sum_le (l : List ℕ) (y : ℕ) (hy : l.foldr max 0 ≤ y) :
    (l.map E_seq).sum + l.sum - y ≤ E_seq l.sum := by
  induction l generalizing y with
  | nil =>
    simp only [List.foldr, List.map, List.sum_nil] at hy ⊢
    omega
  | cons a t ih =>
    simp only [List.foldr, List.map, List.sum_cons] at hy ⊢
    let Mt := t.foldr max 0
    have h1 : (t.map E_seq).sum + t.sum - Mt ≤ E_seq t.sum := ih Mt (by rfl)
    have h2 : a ≤ y := by omega
    have h3 : Mt ≤ y := by omega
    have h4 : Mt ≤ t.sum := foldr_max_le_sum t
    exact E_seq_add_bound a (t.map E_seq).sum t.sum Mt y h1 h2 h3 h4

/-!
## Fiber Partition Infrastructure

Decompose V' by fixing a coordinate p and grouping vertices by their symbol
at position p. Each fiber `fiber(V', p, s)` is the set of v ∈ V' with v(p) = s.
This partition drives the inductive step of the Defect Bound.
-/

/-- Fiber: vertices in V' with symbol s at position p. -/
private def fiber {n k : ℕ} (V' : Finset (ArrVertex n k)) (p : Fin k) (s : Fin n) :
    Finset (ArrVertex n k) :=
  V'.filter (fun v => v.val p = s)

/--
  The key fiber decomposition lemma (captures all Finset plumbing).

  For any V' with |V'| ≥ 2, there exists:
  - A list `l` of fiber sizes (one per active symbol at some coordinate p)
  - A count `y` = unique_roots at position p
  such that:
  - l.sum = |V'| (partition is exhaustive)
  - y ≥ max(l) (projection is injective on fibers)
  - Each fiber is strictly smaller than V'
  - The Defect decomposes: D(V') ≤ sum E_seq(c_i) + R - y
    (using IH: D(F_i) ≤ E_seq(c_i) for each fiber)

  The proof requires:
  1. Finding a coordinate p where vertices disagree (exists since R ≥ 2)
  2. Partitioning V' by v.val p into fibers F_s
  3. Showing drop_pos is injective on fibers → unique_roots(p, F_s) = c_s
  4. Showing roots at q ≠ p are disjoint across fibers (key: drop_pos at q
     includes position p, so different symbols at p → different roots)
  5. Composing: sum_unique_roots V' = y + sum_s (sum_unique_roots F_s - c_s)
-/
private lemma defect_fiber_bound {n k : ℕ} (V' : Finset (ArrVertex n k))
    (hR : V'.card ≥ 2)
    (ih : ∀ (W : Finset (ArrVertex n k)), W.card < V'.card →
          sum_unique_roots W ≥ W.card * k - E_seq W.card) :
    ∃ (l : List ℕ) (y : ℕ),
      l.sum = V'.card ∧
      l.foldr max 0 ≤ y ∧
      (∀ c ∈ l, c < V'.card) ∧
      V'.card * k - sum_unique_roots V' ≤ (l.map E_seq).sum + l.sum - y := by
  -- 1. Find a coordinate p where two vertices disagree
  have h1 : 1 < V'.card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
  have hval : u.val ≠ v.val := fun h => huv (Subtype.ext h)
  have hdiff : ∃ p : Fin k, u.val p ≠ v.val p := Function.ne_iff.mp hval
  obtain ⟨p, hp⟩ := hdiff
  -- 2. Define the partition variables
  let active_syms := V'.image (fun w => w.val p)
  refine ⟨active_syms.toList.map (fun s => (fiber V' p s).card),
          unique_roots p V', ?_, ?_, ?_, ?_⟩
  · -- Subgoal 1: l.sum = V'.card (Exhaustiveness)
    -- Bridge List.sum to Finset.sum, then use fiberwise partition identity
    rw [Finset.sum_map_toList]
    -- Now: active_syms.sum (fun s => (fiber V' p s).card) = V'.card
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun w hw => Finset.mem_image_of_mem _ hw)
  · -- Subgoal 2: l.foldr max 0 ≤ unique_roots p V' (Injective Projection)
    -- Each fiber size ≤ unique_roots p V', so max ≤ unique_roots p V'.
    have h_le : ∀ s ∈ active_syms, (fiber V' p s).card ≤ unique_roots p V' := by
      intro s _
      unfold unique_roots
      -- |fiber| ≤ |V'.image drop_pos| via injective mapping
      exact Finset.card_le_card_of_injOn (fun w => drop_pos w p)
        (fun w hw => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hw).1)
        (fun a ha b hb hab => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Subtype.ext (funext fun q => by
            by_cases hq : q = p
            · subst hq; rw [ha', hb']
            · exact congr_fun hab ⟨q, hq⟩))
    -- Lift to: foldr max 0 (map ...) ≤ unique_roots p V'
    suffices ∀ (l : List ℕ) (b : ℕ), (∀ x ∈ l, x ≤ b) → l.foldr max 0 ≤ b by
      exact this _ _ (by
        intro x hx; simp only [List.mem_map] at hx
        obtain ⟨s, hs, rfl⟩ := hx
        exact h_le s (active_syms.mem_toList.mp hs))
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a t iht =>
      intro b hl
      simp only [List.foldr_cons]
      exact Nat.max_le.mpr ⟨hl a (@List.mem_cons_self _ a t),
        iht b (fun x hx => hl x (List.mem_cons_of_mem a hx))⟩
  · -- Subgoal 3: ∀ c ∈ l, c < V'.card (Strict Decrease)
    intro c hc
    simp only [List.mem_map, Finset.mem_toList] at hc
    obtain ⟨s, hs, rfl⟩ := hc
    -- c = (fiber V' p s).card, need this < V'.card
    -- fiber V' p s ⊂ V' because ∃ w ∈ V' with w.val p ≠ s
    have : fiber V' p s ⊂ V' := by
      constructor
      · intro w hw; simp [fiber] at hw; exact hw.1
      · -- V' has an element NOT in this fiber
        -- Either u.val p ≠ s or v.val p ≠ s (since u.val p ≠ v.val p)
        simp only [Finset.not_subset]
        by_cases hus : u.val p = s
        · -- u is in fiber s, so v is not (since v.val p ≠ u.val p = s)
          refine ⟨v, hv, ?_⟩
          simp [fiber]; intro _; exact fun hvs => hp (hus ▸ hvs ▸ rfl)
        · refine ⟨u, hu, ?_⟩
          simp [fiber]; intro _; exact hus
    exact Finset.card_lt_card this
  · -- Subgoal 4: D(V') ≤ ∑ E_seq(cₛ) + R - y
    -- Step A: Apply IH to each fiber → D(Fₛ) ≤ E_seq(cₛ)
    -- Step B: Prove decomposition D(V') ≤ ∑ D(Fₛ) + R - y
    -- Step C: Combine to get the result
    --
    -- Step B requires: sum_unique_roots V' ≥ y + ∑ₛ sum_unique_roots(Fₛ) - R
    -- which follows from root disjointness at q ≠ p and injectivity at p.


    -- Step A: IH gives D(Fₛ) ≤ E_seq(cₛ) for each fiber
    have h_ih_fibers : ∀ s ∈ active_syms,
        (fiber V' p s).card * k - sum_unique_roots (fiber V' p s) ≤
        E_seq (fiber V' p s).card := by
      intro s hs
      have h_lt : (fiber V' p s).card < V'.card := by
        exact Finset.card_lt_card (by
          constructor
          · intro w hw; exact (Finset.mem_filter.mp hw).1
          · simp only [Finset.not_subset]
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
            by_cases hus : u.val p = w.val p
            · refine ⟨v, hv, ?_⟩
              simp [fiber]; intro _; exact fun hvs => hp (hus ▸ hvs ▸ rfl)
            · refine ⟨u, hu, ?_⟩
              simp [fiber]; intro _; exact hus)
      have := ih (fiber V' p s) h_lt
      omega

    -- Step B: Decomposition identity (root disjointness)
    have h_decomp : V'.card * k - sum_unique_roots V' ≤
        (active_syms.toList.map (fun s =>
          (fiber V' p s).card * k - sum_unique_roots (fiber V' p s))).sum +
        V'.card - unique_roots p V' := by
      rw [Finset.sum_map_toList]

      -- sum_unique_roots is definitionally a Finset.sum
      have h_sure : ∀ W : Finset (ArrVertex n k),
          sum_unique_roots W = ∑ q : Fin k, unique_roots q W := by
        intro W; rfl

      -- 1. For q ≠ p, roots from different fibers are disjoint
      have h_q_eq : ∀ q ∈ Finset.univ.erase p,
          unique_roots q V' = ∑ s ∈ active_syms, unique_roots q (fiber V' p s) := by
        intro q hq
        have hpq : p ≠ q := by
          intro heq; exact (Finset.mem_erase.mp hq).1 (heq ▸ rfl)
        unfold unique_roots
        have h_fibers : ∀ s ∈ active_syms,
            (V'.image (fun v => drop_pos v q)).filter (fun r => r ⟨p, hpq⟩ = s) =
            (fiber V' p s).image (fun v => drop_pos v q) := by
          intro s _; ext r
          simp only [Finset.mem_filter, Finset.mem_image, fiber]
          constructor
          · rintro ⟨⟨w, hw, rfl⟩, heq⟩; exact ⟨w, ⟨hw, heq⟩, rfl⟩
          · rintro ⟨w, ⟨hw, heq⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, heq⟩
        have h_maps : Set.MapsTo (fun (r : {i : Fin k // i ≠ q} → Fin n) => r ⟨p, hpq⟩)
            ↑(V'.image (fun v => drop_pos v q)) ↑active_syms := by
          intro r hr
          simp only [Finset.coe_image, Set.mem_image] at hr
          obtain ⟨w, hw, rfl⟩ := hr
          simp only [active_syms, Finset.mem_coe, Finset.mem_image]
          exact ⟨w, hw, by simp [drop_pos]⟩
        have h_sum := Finset.card_eq_sum_card_fiberwise h_maps
        rw [h_sum]
        exact Finset.sum_congr rfl (fun s hs => congr_arg _ (h_fibers s hs))

      -- 2. At p, unique_roots p F_s = c_s (injectivity on fiber)
      have h_p_eq : ∑ s ∈ active_syms, unique_roots p (fiber V' p s) = V'.card := by
        have h_inj : ∀ s ∈ active_syms,
            unique_roots p (fiber V' p s) = (fiber V' p s).card := by
          intro s _; unfold unique_roots
          exact Finset.card_image_of_injOn (fun v1 hv1 v2 hv2 heq => by
            rw [Finset.mem_coe] at hv1 hv2
            simp only [fiber, Finset.mem_filter] at hv1 hv2
            exact Subtype.ext (funext fun q' => by
              by_cases hq' : q' = p
              · subst hq'; exact hv1.2 ▸ hv2.2 ▸ rfl
              · exact congr_fun heq ⟨q', hq'⟩))
        rw [Finset.sum_congr rfl h_inj]
        have h_maps : Set.MapsTo (fun (w : ArrVertex n k) => w.val p) ↑V' ↑active_syms := by
          intro w hw
          simp only [active_syms, Finset.mem_coe, Finset.mem_image]
          exact ⟨w, Finset.mem_coe.mp hw, rfl⟩
        exact (Finset.card_eq_sum_card_fiberwise h_maps).symm

      -- 3. sum_unique_roots F_s ≤ c_s * k (for Nat.sub_add_cancel)
      have h_bounds : ∀ s ∈ active_syms,
          sum_unique_roots (fiber V' p s) ≤ (fiber V' p s).card * k := by
        intro s _; rw [h_sure]
        calc ∑ q : Fin k, unique_roots q (fiber V' p s)
            ≤ ∑ q : Fin k, (fiber V' p s).card :=
              Finset.sum_le_sum (fun q _ => Finset.card_image_le)
          _ = (fiber V' p s).card * k := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

      -- 4. ∑ D(F_s) + ∑ S_s = R*k
      have h_sum_sub_aux :
          (∑ s ∈ active_syms, ((fiber V' p s).card * k - sum_unique_roots (fiber V' p s))) +
          ∑ s ∈ active_syms, sum_unique_roots (fiber V' p s) = V'.card * k := by
        rw [← Finset.sum_add_distrib]
        have h_maps : Set.MapsTo (fun (w : ArrVertex n k) => w.val p) ↑V' ↑active_syms := by
          intro w hw
          simp only [active_syms, Finset.mem_coe, Finset.mem_image]
          exact ⟨w, Finset.mem_coe.mp hw, rfl⟩
        have h_card_rw := Finset.card_eq_sum_card_fiberwise h_maps
        have h_rhs : V'.card * k = ∑ s ∈ active_syms, (fiber V' p s).card * k := by
          rw [h_card_rw, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun s _ => by simp [fiber])
        rw [h_rhs]
        exact Finset.sum_congr rfl (fun s hs => Nat.sub_add_cancel (h_bounds s hs))

      -- 5. Split sum_unique_roots V' = y + ∑_{q≠p} unique_roots q V'
      have h_split_V : sum_unique_roots V' =
          unique_roots p V' + ∑ q ∈ Finset.univ.erase p, unique_roots q V' := by
        rw [h_sure, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]

      -- 6. Split ∑_s sum_unique_roots F_s = R + ∑_s ∑_{q≠p} unique_roots q F_s
      have h_split_s : ∑ s ∈ active_syms, sum_unique_roots (fiber V' p s) =
          V'.card + ∑ s ∈ active_syms, ∑ q ∈ Finset.univ.erase p,
            unique_roots q (fiber V' p s) := by
        have h_split_each : ∀ s, sum_unique_roots (fiber V' p s) =
            unique_roots p (fiber V' p s) + ∑ q ∈ Finset.univ.erase p,
              unique_roots q (fiber V' p s) :=
          fun s => by rw [h_sure, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        simp_rw [h_split_each]
        rw [Finset.sum_add_distrib, h_p_eq]

      -- 7. Swap double sum via disjointness
      have h_sum_comm : ∑ q ∈ Finset.univ.erase p, unique_roots q V' =
          ∑ s ∈ active_syms, ∑ q ∈ Finset.univ.erase p,
            unique_roots q (fiber V' p s) := by
        rw [show ∑ q ∈ Finset.univ.erase p, unique_roots q V' =
            ∑ q ∈ Finset.univ.erase p, ∑ s ∈ active_syms,
              unique_roots q (fiber V' p s) from
          Finset.sum_congr rfl h_q_eq, Finset.sum_comm]

      --  THE INDUCTIVE ALGEBRAIC SQUEEZE
      -- omega combines the fiber splits and disjointness identities to
      -- prove the overall bound for V' from its fibers.
      omega

    -- Step C: Chain IH bounds with decomposition
    -- ∑ₛ D(Fₛ) ≤ ∑ₛ E_seq(cₛ) (from h_ih_fibers)
    have h_sum_ih : (active_syms.toList.map (fun s =>
        (fiber V' p s).card * k - sum_unique_roots (fiber V' p s))).sum ≤
        (active_syms.toList.map (fun s => E_seq (fiber V' p s).card)).sum := by
      -- Pointwise D(F_s) ≤ E_seq(c_s) → sum D(F_s) ≤ sum E_seq(c_s)
      suffices ∀ (l : List (Fin n)),
          (l.map (fun s => (fiber V' p s).card * k - sum_unique_roots (fiber V' p s))).sum ≤
          (l.map (fun s => E_seq (fiber V' p s).card)).sum by
        exact this _
      intro l
      induction l with
      | nil => simp
      | cons s t iht =>
        simp only [List.map_cons, List.sum_cons]
        apply Nat.add_le_add _ iht
        -- Need: D(F_s) ≤ E_seq(c_s) for this specific s
        -- If s ∈ active_syms, use h_ih_fibers. If s ∉ active_syms, fiber is empty.
        by_cases hs : s ∈ active_syms
        · exact h_ih_fibers s hs
        · -- s not active → fiber V' p s = ∅ → both sides are 0
          have h_empty : fiber V' p s = ∅ := by
            ext w; simp [fiber, Finset.mem_filter]
            intro hw
            exact fun heq => hs (Finset.mem_image.mpr ⟨w, hw, heq⟩)
          simp [h_empty, E_seq]
    -- Chain h_decomp + h_sum_ih
    -- Goal involves (l.map E_seq).sum where l = active_syms.toList.map (fiber sizes)
    -- which is ((active_syms.toList.map f).map E_seq).sum = (active_syms.toList.map (E_seq ∘ f)).sum
    -- Also need l.sum = V'.card
    have h_map_eq : (active_syms.toList.map (fun s => (fiber V' p s).card)).map E_seq =
        active_syms.toList.map (fun s => E_seq (fiber V' p s).card) := by
      simp [List.map_map]
    -- l.sum = V'.card (from Subgoal 1, but we need it in context)
    have h_l_sum : (active_syms.toList.map (fun s => (fiber V' p s).card)).sum = V'.card := by
      rw [Finset.sum_map_toList]
      symm
      exact Finset.card_eq_sum_card_fiberwise (fun w hw => Finset.mem_image_of_mem _ hw)
    rw [h_map_eq]
    omega

/-!
## The Defect Bound

The central inductive lemma: for any R-element subset V' of A(n,k),
the defect D(V') = R·k − sum_unique_roots(V') ≤ E(R).

Proven by strong induction on R, decomposing V' along the coordinate
with maximum unique roots and applying `E_seq_list_sum_le`.
-/

/-- **The Defect Bound**: sum_unique_roots(V') ≥ |V'|·k − E(|V'|).
    Equivalently, the defect D(V') ≤ E(|V'|). Proven by strong induction. -/
lemma sum_unique_roots_lower_bound {n k : ℕ}
    (R : ℕ) (V' : Finset (ArrVertex n k)) (hR : V'.card = R) :
    sum_unique_roots V' ≥ R * k - E_seq R := by
  -- We prove: ∀ R, ∀ V' with |V'| = R, defect ≤ E_seq R
  -- by strong induction on R
  revert V'
  induction R using Nat.strongRecOn with
  | ind R ih =>
  intro V' hR
  by_cases hR2 : R ≤ 1
  · -- Base case: R ≤ 1
    by_cases h0 : R = 0
    · -- R = 0: goal is sum_unique_roots V' ≥ 0, trivially true
      subst h0; omega
    · -- R = 1: goal is sum_unique_roots V' ≥ k - E_seq 1 = k
      have hR1 : R = 1 := by omega
      subst hR1
      -- V' is non-empty (card = 1)
      have hne : V'.Nonempty := Finset.card_pos.mp (by omega)
      -- Each unique_roots p V' ≥ 1 (non-empty image has positive card)
      have h_each : ∀ p : Fin k, unique_roots p V' ≥ 1 := by
        intro p; unfold unique_roots
        exact Finset.card_pos.mpr (Finset.image_nonempty.mpr hne)
      show sum_unique_roots V' ≥ 1 * k - E_seq 1
      have h_bound : sum_unique_roots V' ≥ k := by
        unfold sum_unique_roots
        suffices ∀ (m : Multiset (Fin k)),
            (∀ p ∈ m, unique_roots p V' ≥ 1) →
            (m.map (fun p => unique_roots p V')).sum ≥ m.card by
          have huniv : (Finset.univ : Finset (Fin k)).val.card = k := by
            simp [Finset.card_univ, Fintype.card_fin]
          have := this Finset.univ.val (fun p _ => h_each p)
          omega
        intro m hm
        induction m using Multiset.induction with
        | empty => simp
        | cons a s his =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
          have ha := hm a (Multiset.mem_cons_self a s)
          have hs := his (fun p hp => hm p (Multiset.mem_cons_of_mem hp))
          omega
      omega
  · -- Inductive case: R ≥ 2
    have hR2' : V'.card ≥ 2 := by omega
    -- Pass the IH into defect_fiber_bound
    have ih_typed : ∀ (W : Finset (ArrVertex n k)), W.card < V'.card →
        sum_unique_roots W ≥ W.card * k - E_seq W.card := by
      intro W hW
      exact ih W.card (by omega) W rfl
    obtain ⟨l, y, hsum, hmax, hlt, hdefect⟩ := defect_fiber_bound V' hR2' ih_typed
    have h_alg := E_seq_list_sum_le l y hmax
    rw [hsum, hR] at h_alg
    rw [hsum, hR] at hdefect
    omega

/-!
## Fiber Double-Counting: `total_coord_edges`

The double-counting argument:
1. For each coordinate p and unique root r at p, there are exactly
   (n − k + 1 − fiber_size) external neighbors reachable through (p, r).
2. Summing gives: Σ_p |coord_boundary(p)| = sum_unique_roots · (n−k) − defect
3. But `external_neighbors` counts UNIQUE vertices, not edges.
   The overcounting (`cross_collisions`) measures how many external neighbors
   are reachable through multiple coordinates.
4. `total_coord_edges_eq` below is an unconditional PROVED identity relating
   `total_coord_edges`, `sum_unique_roots`, and the dimension factor
   `(n − k)` — it is not a bound and requires no hypothesis. (An earlier
   "Collision-Adjusted Bound" hypothesis that instead attempted a
   dimension-independent bound `cross_collisions + defect ≤ C_constant(R)`
   was refuted by the Star Graph counterexample and has been removed; see
   `docs/lean-proof-status.md`'s "Superseded" note and the module docstring
   above.)

This mechanizes the (n−k) scaling factor, from which the exact penalty identities
in `Arrangement/PenaltyExact.lean` follow unconditionally.
-/


/-- External neighbors of V' reachable by changing only coordinate p.
    w ∈ coord_boundary V' p iff w ∉ V' and w shares a root at p with some v ∈ V'. -/
def coord_boundary {n k : ℕ} (V' : Finset (ArrVertex n k)) (p : Fin k) :
    Finset (ArrVertex n k) :=
  Finset.univ.filter (fun w => w ∉ V' ∧ ∃ v ∈ V', drop_pos w p = drop_pos v p)

/-- Total coordinate-wise boundary edges across all positions. -/
def total_coord_edges {n k : ℕ} (V' : Finset (ArrVertex n k)) : ℕ :=
  (Finset.univ : Finset (Fin k)).sum (fun p => (coord_boundary V' p).card)


/-- The number of "extra" edge-vertex incidences: total_coord_edges - external_neighbors.
    Each external neighbor reachable through m coordinates contributes (m-1) to this. -/
def cross_collisions {n k : ℕ} (V' : Finset (ArrVertex n k)) : ℕ :=
  total_coord_edges V' - external_neighbors V'

/-- Decomposition: external_neighbors = total_coord_edges − cross_collisions. -/
lemma external_neighbors_decomp {n k : ℕ} (V' : Finset (ArrVertex n k))
    (h : external_neighbors V' ≤ total_coord_edges V') :
    external_neighbors V' = total_coord_edges V' - cross_collisions V' := by
  unfold cross_collisions
  omega

/-- If v and w are adjacent in A(n,k), they share a root at their differing position. -/
private lemma adj_implies_drop_pos_eq {n k : ℕ} (v w : ArrVertex n k)
    (hadj : arr_adjacent v w) :
    ∃ p : Fin k, drop_pos w p = drop_pos v p := by
  unfold arr_adjacent at hadj
  rw [Finset.card_eq_one] at hadj
  obtain ⟨p₀, hp₀⟩ := hadj
  refine ⟨p₀, funext fun ⟨q, hq⟩ => ?_⟩
  unfold drop_pos
  show w.val q = v.val q
  by_contra h_ne
  have hmem : q ∈ Finset.univ.filter (fun p => v.val p ≠ w.val p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ q, fun h => h_ne h.symm⟩
  rw [hp₀] at hmem
  exact hq (Finset.mem_singleton.mp hmem)

private lemma drop_pos_eq_implies_adj {n k : ℕ} (v w : ArrVertex n k)
    (p : Fin k) (hdrop : drop_pos w p = drop_pos v p) (hne : w ≠ v) :
    arr_adjacent v w := by
  have hsame : ∀ q : Fin k, q ≠ p → w.val q = v.val q := by
    intro q hq
    let hq' : {x : Fin k // x ≠ p} := ⟨q, hq⟩
    have hh := congrFun hdrop hq'
    unfold drop_pos at hh
    have hqeq : (↑hq' : Fin k) = q := by
      apply Fin.ext
      simp [hq']
    rw [hqeq] at hh
    exact hh
  have hp : v.val p ≠ w.val p := by
    intro heq
    apply hne
    apply Subtype.ext
    funext q
    by_cases hq : q = p
    · subst q
      exact heq.symm
    · exact hsame q hq
  unfold arr_adjacent
  have hfilter :
      Finset.univ.filter (fun q : Fin k => v.val q ≠ w.val q) = {p} := by
    ext q
    by_cases hq : q = p
    · subst q
      simp [hp]
    · simp [hq, hsame q hq]
  rw [hfilter]
  simp

private lemma drop_eq_off {n k : ℕ} {v w : ArrVertex n k} {p : Fin k}
    (h : drop_pos w p = drop_pos v p) :
    ∀ r : Fin k, r ≠ p → w.val r = v.val r := by
  intro r hr
  let r' : {x : Fin k // x ≠ p} := ⟨r, hr⟩
  have hh := congrFun h r'
  unfold drop_pos at hh
  have hre : (↑r' : Fin k) = r := by
    apply Fin.ext
    simp [r']
  rw [hre] at hh
  exact hh

lemma coord_overlap_has_two_coordinate_witness {n k : ℕ}
    (V' : Finset (ArrVertex n k)) {p q : Fin k} (hpq : p ≠ q)
    {w : ArrVertex n k} (hw : w ∈ coord_boundary V' p ∩ coord_boundary V' q) :
    ∃ v ∈ V', ∃ t ∈ V', v ≠ t ∧
      drop_pos w p = drop_pos v p ∧ drop_pos w q = drop_pos t q ∧
      (∀ r : Fin k, r ≠ p → r ≠ q → v.val r = t.val r) := by
  rw [Finset.mem_inter] at hw
  rcases hw with ⟨hp_mem, hq_mem⟩
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
    at hp_mem hq_mem
  obtain ⟨hw_not, v, hv, hpdrop⟩ := hp_mem
  obtain ⟨_, t, ht, hqdrop⟩ := hq_mem
  refine ⟨v, hv, t, ht, ?_, hpdrop, hqdrop, ?_⟩
  · intro hvt
    apply hw_not
    have hwv : w = v := by
      apply Subtype.ext
      funext r
      by_cases hrp : r = p
      · rw [hrp]
        exact (drop_eq_off hqdrop p hpq).trans
          (congrArg (fun z : ArrVertex n k => z.val p) hvt.symm)
      · exact drop_eq_off hpdrop r hrp
    exact hwv ▸ hv
  · intro r hrp hrq
    exact (drop_eq_off hpdrop r hrp).symm.trans (drop_eq_off hqdrop r hrq)

lemma coord_overlap_witness_differs_at_both {n k : ℕ}
    (V' : Finset (ArrVertex n k)) {p q : Fin k} (hpq : p ≠ q)
    {w : ArrVertex n k} (hw : w ∈ coord_boundary V' p ∩ coord_boundary V' q)
    {v t : ArrVertex n k} (hv : v ∈ V') (ht : t ∈ V')
    (hvp : drop_pos w p = drop_pos v p)
    (htq : drop_pos w q = drop_pos t q) :
    v.val p ≠ t.val p ∧ v.val q ≠ t.val q := by
  rw [Finset.mem_inter] at hw
  rcases hw with ⟨hp_mem, _⟩
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
    at hp_mem
  obtain ⟨hw_not, _, _, _⟩ := hp_mem
  constructor
  · intro hpt
    have hwv : w = v := by
      apply Subtype.ext
      funext r
      by_cases hr : r = p
      · rw [hr]
        exact (drop_eq_off htq p hpq).trans hpt.symm
      · exact drop_eq_off hvp r hr
    exact hw_not (hwv ▸ hv)
  · intro hqt
    have hwt : w = t := by
      apply Subtype.ext
      funext r
      by_cases hr : r = q
      · rw [hr]
        exact (drop_eq_off hvp q (Ne.symm hpq)).trans hqt
      · exact drop_eq_off htq r hr
    exact hw_not (hwt ▸ ht)

/-- Given the two member witnesses and the ordered coordinates, the overlap
    vertex is uniquely determined. This is the injectivity ingredient for the
    eventual charging map. -/
lemma coord_overlap_vertex_unique {n k : ℕ}
    {p q : Fin k} (hpq : p ≠ q)
    {v t w₁ w₂ : ArrVertex n k}
    (h₁p : drop_pos w₁ p = drop_pos v p)
    (h₁q : drop_pos w₁ q = drop_pos t q)
    (h₂p : drop_pos w₂ p = drop_pos v p)
    (h₂q : drop_pos w₂ q = drop_pos t q) :
    w₁ = w₂ := by
  apply Subtype.ext
  funext r
  by_cases hrp : r = p
  · rw [hrp]
    have h₁ := drop_eq_off h₁q p hpq
    have h₂ := drop_eq_off h₂q p hpq
    exact h₁.trans h₂.symm
  · by_cases hrq : r = q
    · rw [hrq]
      have h₁ := drop_eq_off h₁p q (Ne.symm hpq)
      have h₂ := drop_eq_off h₂p q (Ne.symm hpq)
      exact h₁.trans h₂.symm
    · have h₁ := drop_eq_off h₁p r hrp
      have h₂ := drop_eq_off h₂p r hrp
      exact h₁.trans h₂.symm

/-- For fixed members and fixed distinct coordinates, there is at most one
    overlap vertex realizing the prescribed two-coordinate swap pattern. -/
def prescribed_common_neighbors {n k : ℕ} (v t : ArrVertex n k)
    (p q : Fin k) : Finset (ArrVertex n k) :=
  Finset.univ.filter (fun w =>
    drop_pos w p = drop_pos v p ∧ drop_pos w q = drop_pos t q)

lemma prescribed_common_neighbors_card_le_one {n k : ℕ}
    (v t : ArrVertex n k) (p q : Fin k) (hpq : p ≠ q) :
    (prescribed_common_neighbors v t p q).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro w hw z hz
  simp only [prescribed_common_neighbors, Finset.mem_filter,
    Finset.mem_univ, true_and] at hw hz
  exact coord_overlap_vertex_unique hpq hw.1 hw.2 hz.1 hz.2

lemma diff_pair_eq_or_swap {n k : ℕ} {s t : ArrVertex n k}
    {p q p' q' : Fin k} (hpq : p ≠ q)
    (hp : s.val p ≠ t.val p) (hq : s.val q ≠ t.val q)
    (hout : ∀ r, r ≠ p' → r ≠ q' → s.val r = t.val r) :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  have h1 : p = p' ∨ p = q' := by
    by_contra h
    rw [not_or] at h
    exact hp (hout p h.1 h.2)
  have h2 : q = p' ∨ q = q' := by
    by_contra h
    rw [not_or] at h
    exact hq (hout q h.1 h.2)
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hpq
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hpq

def tagged_coordinate_overlaps {n k : ℕ}
    (V' : Finset (ArrVertex n k)) :
    Finset (Σ _ : Fin k, Σ _ : Fin k, ArrVertex n k) :=
  (Finset.univ : Finset (Fin k)).sigma (fun p =>
    ((Finset.univ : Finset (Fin k)).filter (fun q => p ≠ q)).sigma
      (fun q => coord_boundary V' p ∩ coord_boundary V' q))

lemma mem_tagged_coordinate_overlaps {n k : ℕ}
    (V' : Finset (ArrVertex n k)) (p q : Fin k) (w : ArrVertex n k) :
    (⟨p, ⟨q, w⟩⟩ : Σ _ : Fin k, Σ _ : Fin k, ArrVertex n k) ∈
        tagged_coordinate_overlaps V' ↔
      p ≠ q ∧ w ∈ coord_boundary V' p ∩ coord_boundary V' q := by
  simp [tagged_coordinate_overlaps]

lemma exists_overlap_witness_pair {n k : ℕ}
    (V' : Finset (ArrVertex n k)) (p q : Fin k) (hpq : p ≠ q)
    (w : ArrVertex n k)
    (hw : w ∈ coord_boundary V' p ∩ coord_boundary V' q) :
    ∃ z : ArrVertex n k × ArrVertex n k,
      z.1 ∈ V' ∧ z.2 ∈ V' ∧ z.1 ≠ z.2 ∧
        drop_pos w p = drop_pos z.1 p ∧ drop_pos w q = drop_pos z.2 q ∧
          (∀ r : Fin k, r ≠ p → r ≠ q → z.1.val r = z.2.val r) := by
  obtain ⟨v, hv, t, ht, hvt, hp, hq, hagree⟩ :=
    coord_overlap_has_two_coordinate_witness V' hpq hw
  exact ⟨(v, t), hv, ht, hvt, hp, hq, hagree⟩

noncomputable def overlap_witness_pair {n k : ℕ}
    (V' : Finset (ArrVertex n k)) (p q : Fin k) (hpq : p ≠ q)
    (w : ArrVertex n k)
    (hw : w ∈ coord_boundary V' p ∩ coord_boundary V' q) :
    ArrVertex n k × ArrVertex n k :=
  Classical.choose (exists_overlap_witness_pair V' p q hpq w hw)

lemma overlap_witness_pair_spec {n k : ℕ}
    (V' : Finset (ArrVertex n k)) (p q : Fin k) (hpq : p ≠ q)
    (w : ArrVertex n k)
    (hw : w ∈ coord_boundary V' p ∩ coord_boundary V' q) :
    (overlap_witness_pair V' p q hpq w hw).1 ∈ V' ∧
      (overlap_witness_pair V' p q hpq w hw).2 ∈ V' ∧
      (overlap_witness_pair V' p q hpq w hw).1 ≠
        (overlap_witness_pair V' p q hpq w hw).2 ∧
      drop_pos w p = drop_pos (overlap_witness_pair V' p q hpq w hw).1 p ∧
      drop_pos w q = drop_pos (overlap_witness_pair V' p q hpq w hw).2 q ∧
      (∀ r : Fin k, r ≠ p → r ≠ q →
        (overlap_witness_pair V' p q hpq w hw).1.val r =
          (overlap_witness_pair V' p q hpq w hw).2.val r) := by
  exact Classical.choose_spec (exists_overlap_witness_pair V' p q hpq w hw)

lemma external_neighbors_eq_coord_union {n k : ℕ}
    (V' : Finset (ArrVertex n k)) :
    external_neighbors V' =
      ((Finset.univ : Finset (Fin k)).biUnion
        (fun p => coord_boundary V' p)).card := by
  unfold external_neighbors
  apply congrArg Finset.card
  ext w
  constructor
  · intro hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hw_not, v, hv, hadj⟩ := hw
    obtain ⟨p, hdrop⟩ := adj_implies_drop_pos_eq v w hadj
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_not, v, hv, hdrop⟩⟩
  · intro hw
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hw
    obtain ⟨p, hp⟩ := hw
    simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hw_not, v, hv, hdrop⟩ := hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_not, v, hv, ?_⟩
    apply drop_pos_eq_implies_adj v w p hdrop
    intro heq
    exact hw_not (heq ▸ hv)

/-- Every external neighbor belongs to at least one coord_boundary (union bound). -/
lemma external_neighbors_le_total_coord {n k : ℕ} (V' : Finset (ArrVertex n k)) :
    external_neighbors V' ≤ total_coord_edges V' := by
  unfold external_neighbors total_coord_edges
  -- |ext_boundary| ≤ |⋃_p coord_boundary p| ≤ Σ_p |coord_boundary p|
  apply le_trans _ Finset.card_biUnion_le
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨hw_not, v, hv, hadj⟩ := hw
  obtain ⟨p₀, hdrop⟩ := adj_implies_drop_pos_eq v w hadj
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨p₀, ?_⟩
  unfold coord_boundary
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_not, v, hv, hdrop⟩

/-- A combinatorial product box `B` (determined coordinatewise by allowed
symbol pools `P p`) has zero cross-collisions: its coordinate boundaries are
pairwise disjoint. This is the shared collision argument used by both
`IsBox` and `IsProductBox`. -/
lemma cross_collisions_eq_zero_of_forall_mem_iff {n k : ℕ}
    {B : Finset (ArrVertex n k)} {P : Fin k → Finset (Fin n)}
    (hmem : ∀ v : ArrVertex n k, v ∈ B ↔ ∀ p, v.1 p ∈ P p) :
    cross_collisions B = 0 := by
  classical
  have hsame : ∀ (w v : ArrVertex n k) (p : Fin k),
      drop_pos w p = drop_pos v p → ∀ r : Fin k, r ≠ p → w.1 r = v.1 r := by
    intro w v p hd r hr
    exact congrFun hd ⟨r, hr⟩
  have hdisj : ∀ p ∈ (Finset.univ : Finset (Fin k)),
      ∀ q ∈ (Finset.univ : Finset (Fin k)), p ≠ q →
        Disjoint (coord_boundary B p) (coord_boundary B q) := by
    intro p _ q _ hpq
    rw [Finset.disjoint_left]
    intro w hp hq
    simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp hq
    obtain ⟨hwB, v, hv, hdv⟩ := hp
    obtain ⟨-, u, hu, hdu⟩ := hq
    apply hwB
    rw [hmem w]
    intro r
    by_cases hr : r = p
    · subst hr
      rw [hsame w u q hdu r hpq]
      exact (hmem u).1 hu r
    · rw [hsame w v p hdv r hr]
      exact (hmem v).1 hv r
  have hcard := Finset.card_biUnion hdisj (t := fun p => coord_boundary B p)
  rw [← external_neighbors_eq_coord_union] at hcard
  unfold cross_collisions total_coord_edges
  omega

/-- Ordered pair-overlap count for a finite family of finite sets. -/
def ordered_overlap {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (s : Finset ι)
    (f : ι → Finset α) : ℕ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, (f i ∩ f j).card

lemma ordered_overlap_insert {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (s : Finset ι) (f : ι → Finset α) (a : ι) (ha : a ∉ s) :
    ordered_overlap (insert a s) f =
      ordered_overlap s f +
        2 * (∑ b ∈ s, (f a ∩ f b).card) := by
  unfold ordered_overlap
  simp only [Finset.sum_insert ha, Finset.erase_insert ha]
  have h_rows :
      (∑ i ∈ s, ∑ j ∈ (insert a s).erase i, (f i ∩ f j).card) =
        ∑ i ∈ s, ((f i ∩ f a).card +
          ∑ j ∈ s.erase i, (f i ∩ f j).card) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : a ≠ i := by
      intro hai
      exact ha (hai ▸ hi)
    simp [Finset.erase_insert_of_ne hne, ha]
  rw [h_rows, Finset.sum_add_distrib]
  have h_comm :
      (∑ i ∈ s, (f i ∩ f a).card) =
        ∑ b ∈ s, (f a ∩ f b).card := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.inter_comm]
  rw [h_comm]
  omega

lemma card_biUnion_le_ordered_overlap {α ι : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq ι] (s : Finset ι) (f : ι → Finset α) :
    (∑ i ∈ s, (f i).card) ≤
      (s.biUnion f).card + ordered_overlap s f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ordered_overlap]
  | @insert a s ha ih =>
      let u : Finset α := s.biUnion f
      have h_inter :
          (f a ∩ u).card ≤ ∑ b ∈ s, (f a ∩ f b).card := by
        have h_eq : f a ∩ u = s.biUnion (fun b => f a ∩ f b) := by
          ext x
          simp [u, and_assoc, and_comm]
        rw [h_eq]
        exact Finset.card_biUnion_le
      have h_union := Finset.card_union_add_card_inter (f a) u
      have h_overlap := ordered_overlap_insert s f a ha
      dsimp [u] at h_inter h_union
      have h_arith :
          (f a).card + ∑ i ∈ s, (f i).card ≤
            (f a ∪ s.biUnion f).card + ordered_overlap s f +
              2 * (∑ b ∈ s, (f a ∩ f b).card) := by
        omega
      have h_arith' :
          (f a).card + ∑ i ∈ s, (f i).card ≤
            (f a ∪ s.biUnion f).card + ordered_overlap (insert a s) f := by
        calc
          (f a).card + ∑ i ∈ s, (f i).card ≤
              (f a ∪ s.biUnion f).card + ordered_overlap s f +
                2 * (∑ b ∈ s, (f a ∩ f b).card) := h_arith
          _ = (f a ∪ s.biUnion f).card + ordered_overlap (insert a s) f := by
            rw [h_overlap]
            omega
      simpa [u, Finset.sum_insert ha] using h_arith'

/-- Twice the excess incidence count of a finite family is bounded by its
    ordered pair-overlap count. Pointwise, an element lying in `t` family
    members contributes `2(t-1)` to the left and `t(t-1)` to the right. -/
lemma card_biUnion_excess_two_le_ordered_overlap {α ι : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq ι] (s : Finset ι) (f : ι → Finset α) :
    2 * ((∑ i ∈ s, (f i).card) - (s.biUnion f).card) ≤
      ordered_overlap s f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ordered_overlap]
  | @insert a s ha ih =>
      let u : Finset α := s.biUnion f
      let total : ℕ := ∑ i ∈ s, (f i).card
      have hinter : (f a ∩ u).card ≤ ∑ b ∈ s, (f a ∩ f b).card := by
        have heq : f a ∩ u = s.biUnion (fun b => f a ∩ f b) := by
          ext x
          simp [u, and_assoc, and_comm]
        rw [heq]
        exact Finset.card_biUnion_le
      have htotal : u.card ≤ total := by
        dsimp [u, total]
        exact Finset.card_biUnion_le
      have hnew_union : (insert a s).biUnion f = f a ∪ u := by
        simp [u]
      have hunion := Finset.card_union_add_card_inter (f a) u
      have hexcess :
          ((∑ i ∈ insert a s, (f i).card) -
              ((insert a s).biUnion f).card) =
            (total - u.card) + (f a ∩ u).card := by
        rw [Finset.sum_insert ha, hnew_union]
        dsimp [total]
        omega
      rw [hexcess, ordered_overlap_insert s f a ha]
      have hprev : 2 * (total - u.card) ≤ ordered_overlap s f := by
        simpa [total, u] using ih
      have hnext := Nat.mul_le_mul_left 2 hinter
      omega

def coordinate_ordered_overlap {n k : ℕ}
    (V' : Finset (ArrVertex n k)) : ℕ :=
  ordered_overlap (Finset.univ : Finset (Fin k))
    (fun p => coord_boundary V' p)

lemma tagged_coordinate_overlaps_card {n k : ℕ}
    (V' : Finset (ArrVertex n k)) :
    (tagged_coordinate_overlaps V').card = coordinate_ordered_overlap V' := by
  have hfilter (p : Fin k) :
      (Finset.univ : Finset (Fin k)).filter (fun q => p ≠ q) =
        (Finset.univ : Finset (Fin k)).erase p := by
    ext q
    simp [eq_comm]
  simp only [tagged_coordinate_overlaps, coordinate_ordered_overlap,
    ordered_overlap, Finset.card_sigma]
  simp_rw [hfilter]

/-- A global charge for every tagged ordered coordinate-overlap vertex.
    The Boolean remembers the orientation of the two disagreement coordinates;
    the witness pair alone determines only their unordered set. -/
lemma tagged_coordinate_overlaps_card_le {n k : ℕ}
    (V' : Finset (ArrVertex n k)) :
    (tagged_coordinate_overlaps V').card ≤
      2 * (V'.card * V'.card - V'.card) := by
  classical
  let target := V'.offDiag ×ˢ (Finset.univ : Finset Bool)
  let charge : {x // x ∈ tagged_coordinate_overlaps V'} →
      (ArrVertex n k × ArrVertex n k) × Bool := fun x =>
    let p := x.1.1
    let q := x.1.2.1
    let w := x.1.2.2
    let hx := (mem_tagged_coordinate_overlaps V' p q w).mp x.2
    (overlap_witness_pair V' p q hx.1 w hx.2, decide (p < q))
  have hmaps : ∀ x ∈ (tagged_coordinate_overlaps V').attach,
      charge x ∈ target := by
    intro x hx
    let p := x.1.1
    let q := x.1.2.1
    let w := x.1.2.2
    have htag := (mem_tagged_coordinate_overlaps V' p q w).mp x.2
    let z := overlap_witness_pair V' p q htag.1 w htag.2
    have hz := overlap_witness_pair_spec V' p q htag.1 w htag.2
    change charge x ∈ target
    simp only [charge, target, Finset.mem_product, Finset.mem_offDiag,
      Finset.mem_univ, and_true]
    exact ⟨hz.1, hz.2.1, hz.2.2.1⟩
  have hinj : Set.InjOn charge ↑((tagged_coordinate_overlaps V').attach) := by
    intro x hx y hy hxy
    rcases x with ⟨⟨p, ⟨q, w⟩⟩, htagx_raw⟩
    rcases y with ⟨⟨p', ⟨q', w'⟩⟩, htagy_raw⟩
    have htagx := (mem_tagged_coordinate_overlaps V' p q w).mp htagx_raw
    have htagy := (mem_tagged_coordinate_overlaps V' p' q' w').mp htagy_raw
    let zx := overlap_witness_pair V' p q htagx.1 w htagx.2
    let zy := overlap_witness_pair V' p' q' htagy.1 w' htagy.2
    have hsx := overlap_witness_pair_spec V' p q htagx.1 w htagx.2
    have hsy := overlap_witness_pair_spec V' p' q' htagy.1 w' htagy.2
    change (zx, decide (p < q)) = (zy, decide (p' < q')) at hxy
    have hpair : zx = zy := (Prod.mk.inj hxy).1
    have horientation : decide (p < q) = decide (p' < q') :=
      (Prod.mk.inj hxy).2
    have hsy' := hsy
    have hpair' := hpair
    dsimp [zx, zy] at hpair'
    rw [← hpair'] at hsy'
    have hdiff := coord_overlap_witness_differs_at_both V' htagx.1 htagx.2
      hsx.1 hsx.2.1 hsx.2.2.2.1 hsx.2.2.2.2.1
    have hcoords := diff_pair_eq_or_swap htagx.1 hdiff.1 hdiff.2
      hsy'.2.2.2.2.2
    rcases hcoords with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hsy_p := hsy'.2.2.2.1
      have hsy_q := hsy'.2.2.2.2.1
      rw [← hp] at hsy_p
      rw [← hq] at hsy_q
      have hw := coord_overlap_vertex_unique htagx.1
        hsx.2.2.2.1 hsx.2.2.2.2.1 hsy_p hsy_q
      apply Subtype.ext
      apply Sigma.ext hp
      cases hp.symm
      cases hq.symm
      cases hw
      rfl
    · have hbit : decide (p < q) = decide (q < p) := by
        simpa [hp, hq] using horientation
      rcases lt_trichotomy p q with hpq | hpq | hpq
      · have hnot : ¬ q < p := not_lt_of_ge (le_of_lt hpq)
        simp [hpq, hnot] at hbit
      · exact False.elim (htagx.1 hpq)
      · have hnot : ¬ p < q := not_lt_of_ge (le_of_lt hpq)
        simp [hpq, hnot] at hbit
  have hcard := Finset.card_le_card_of_injOn charge hmaps hinj
  calc
    (tagged_coordinate_overlaps V').card =
        ((tagged_coordinate_overlaps V').attach).card := by
      simp
    _ ≤ target.card := hcard
    _ = 2 * (V'.card * V'.card - V'.card) := by
      simp [target, Finset.card_product, Finset.offDiag_card, Nat.mul_two,
        Nat.mul_comm]

lemma coordinate_bonferroni_ordered {n k : ℕ}
    (V' : Finset (ArrVertex n k)) :
    total_coord_edges V' ≤
      ((Finset.univ : Finset (Fin k)).biUnion (fun p => coord_boundary V' p)).card +
        coordinate_ordered_overlap V' := by
  have h := card_biUnion_le_ordered_overlap
    (s := (Finset.univ : Finset (Fin k)))
    (f := fun p => coord_boundary V' p)
  unfold total_coord_edges coordinate_ordered_overlap at *
  exact h

/-- The fiber of all ArrVertex sharing a given root r at position p. -/
def root_fiber {n k : ℕ} (p : Fin k) (r : {x : Fin k // x ≠ p} → Fin n) :
    Finset (ArrVertex n k) :=
  Finset.univ.filter (fun w => drop_pos w p = r)

/-- coord_boundary at p equals (⋃ root_fiber over V'-roots) minus V'. -/
private lemma coord_boundary_eq_sdiff {n k : ℕ} (V' : Finset (ArrVertex n k)) (p : Fin k) :
    coord_boundary V' p =
      ((V'.image (fun v => drop_pos v p)).biUnion (root_fiber p)) \ V' := by
  ext w
  simp only [coord_boundary, root_fiber, Finset.mem_filter, Finset.mem_univ, true_and,
             Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · intro ⟨hw_not, v, hv, hdrop⟩
    refine ⟨⟨drop_pos v p, ⟨v, hv, rfl⟩, ?_⟩, hw_not⟩
    exact hdrop
  · intro ⟨⟨r, ⟨v, hv, hr⟩, hw_mem⟩, hw_not⟩
    refine ⟨hw_not, v, hv, ?_⟩
    subst hr; exact hw_mem

/-- V' ⊆ ⋃ root_fiber over V'-roots at position p. -/
private lemma V'_subset_biUnion_fiber {n k : ℕ} (V' : Finset (ArrVertex n k)) (p : Fin k) :
    V' ⊆ (V'.image (fun v => drop_pos v p)).biUnion (root_fiber p) := by
  intro v hv
  simp only [Finset.mem_biUnion, Finset.mem_image, root_fiber, Finset.mem_filter,
             Finset.mem_univ, true_and]
  exact ⟨drop_pos v p, ⟨v, hv, rfl⟩, rfl⟩

/-- |coord_boundary p| + |V'| = |⋃ fibers over V'-roots| -/
private lemma coord_boundary_add_card {n k : ℕ} (V' : Finset (ArrVertex n k)) (p : Fin k) :
    (coord_boundary V' p).card + V'.card =
      ((V'.image (fun v => drop_pos v p)).biUnion (root_fiber p)).card := by
  rw [coord_boundary_eq_sdiff]
  have h_sub := V'_subset_biUnion_fiber V' p
  let B := (V'.image (fun v => drop_pos v p)).biUnion (root_fiber p)
  -- (B \ V').card + (B ∩ V').card = B.card
  have h1 : (B \ V').card + (B ∩ V').card = B.card :=
    Finset.card_sdiff_add_card_inter B V'
  have h2 : B ∩ V' = V' := by
    rw [Finset.inter_comm]; exact Finset.inter_eq_left.mpr h_sub
  rw [h2] at h1
  linarith

-- ============================================================================
-- The Finset Bijection Layer (Formally replaces total_coord_edges_eq axiom)
-- ============================================================================

-- We need to prove that if `v : ArrVertex n k`, its `drop_pos v p` is injective.
private lemma drop_pos_inj {n k : ℕ} (v : ArrVertex n k) (p : Fin k) :
    Function.Injective (drop_pos v p) := by
  intro x y hxy
  unfold drop_pos at hxy
  have : v.val x.val = v.val y.val := hxy
  have : x.val = y.val := v.property this
  exact Subtype.ext this

private def root_used_syms {n k : ℕ} (p : Fin k) (r : {x : Fin k // x ≠ p} → Fin n) :
    Finset (Fin n) :=
  (Finset.univ : Finset {x : Fin k // x ≠ p}).image r

private lemma root_used_syms_card {n k : ℕ} (p : Fin k) (r : {x : Fin k // x ≠ p} → Fin n)
    (hinj : Function.Injective r) : (root_used_syms p r).card = k - 1 := by
  unfold root_used_syms
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_subtype_compl]
  simp

private def root_unused_syms {n k : ℕ} (p : Fin k) (r : {x : Fin k // x ≠ p} → Fin n) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)) \ root_used_syms p r

private lemma root_unused_syms_card {n k : ℕ} (p : Fin k) (r : {x : Fin k // x ≠ p} → Fin n)
    (hinj : Function.Injective r) (hnk : k ≤ n) : (root_unused_syms p r).card = n - k + 1 := by
  unfold root_unused_syms
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
  rw [root_used_syms_card p r hinj]
  simp only [Finset.card_univ, Fintype.card_fin]
  have : 1 ≤ k := by
    have h := Fintype.card_pos_iff.mpr (Nonempty.intro p)
    rw [Fintype.card_fin] at h; exact h
  omega

private def root_fiber_all {n k : ℕ} (p : Fin k) (r : {x : Fin k // x ≠ p} → Fin n) :
    Finset (ArrVertex n k) :=
  Finset.univ.filter (fun w => drop_pos w p = r)

private def sym_to_vertex {n k : ℕ} (p : Fin k) (r : {x : Fin k // x ≠ p} → Fin n)
    (hinj : Function.Injective r) (s : Fin n) (hs : s ∈ root_unused_syms p r) :
    ArrVertex n k :=
  ⟨fun x => if h : x = p then s else r ⟨x, h⟩, by
    intro x y hxy
    dsimp only at hxy
    split_ifs at hxy with hx hy
    · exact hx.trans hy.symm
    · rename_i hx hy
      unfold root_unused_syms at hs
      rw [Finset.mem_sdiff] at hs
      have hs2 := hs.2
      unfold root_used_syms at hs2
      have h_in : r ⟨y, hy⟩ ∈ (Finset.univ : Finset {x : Fin k // x ≠ p}).image r := by
        rw [Finset.mem_image]; exact ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩
      rw [← hxy] at h_in
      exact False.elim (hs2 h_in)
    · rename_i hx hy
      unfold root_unused_syms at hs
      rw [Finset.mem_sdiff] at hs
      have hs2 := hs.2
      unfold root_used_syms at hs2
      have h_in : r ⟨x, hx⟩ ∈ (Finset.univ : Finset {x : Fin k // x ≠ p}).image r := by
        rw [Finset.mem_image]; exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
      rw [hxy] at h_in
      exact False.elim (hs2 h_in)
    · rename_i hx hy
      have : (⟨x, hx⟩ : {x : Fin k // x ≠ p}) = ⟨y, hy⟩ := hinj hxy
      exact congr_arg Subtype.val this⟩

private lemma sym_to_vertex_mem {n k : ℕ} (p : Fin k) (r : {x : Fin k // x ≠ p} → Fin n)
    (hinj : Function.Injective r) (s : Fin n) (hs : s ∈ root_unused_syms p r) :
    sym_to_vertex p r hinj s hs ∈ root_fiber_all p r := by
  rw [root_fiber_all, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold drop_pos
  ext ⟨x, hx⟩
  dsimp [sym_to_vertex]
  rw [dite_eq_right hx]

private lemma root_fiber_surj {n k : ℕ} (p : Fin k) (r : {x : Fin k // x ≠ p} → Fin n)
    (hinj : Function.Injective r) (w : ArrVertex n k) (hw : w ∈ root_fiber_all p r) :
    ∃ hs : w.val p ∈ root_unused_syms p r, sym_to_vertex p r hinj (w.val p) hs = w := by
  rw [root_fiber_all, Finset.mem_filter] at hw
  have hdrop : drop_pos w p = r := hw.2
  have hs : w.val p ∈ root_unused_syms p r := by
    unfold root_unused_syms root_used_syms
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hc
    rw [Finset.mem_image] at hc
    rcases hc with ⟨⟨x, hx⟩, _, heq⟩
    have h_eval : r ⟨x, hx⟩ = w.val x := by
      have : drop_pos w p ⟨x, hx⟩ = w.val x := rfl
      rw [← this, hdrop]
    rw [h_eval] at heq
    have : x = p := w.property heq
    exact hx this
  use hs
  apply Subtype.ext; funext x
  dsimp [sym_to_vertex]
  split_ifs with h
  · rw [h]
  · have h_eval : r ⟨x, h⟩ = w.val x := by
      have : drop_pos w p ⟨x, h⟩ = w.val x := rfl
      rw [← this, hdrop]
    exact h_eval

private lemma root_fiber_all_eq_image {n k : ℕ} (p : Fin k) (r : {x : Fin k // x ≠ p} → Fin n)
    (hinj : Function.Injective r) :
    root_fiber_all p r = (root_unused_syms p r).attach.image
      (fun ⟨s, hs⟩ => sym_to_vertex p r hinj s hs) := by
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨hs, heq⟩ := root_fiber_surj p r hinj w hw
    use ⟨w.val p, hs⟩
    exact ⟨Finset.mem_attach _ _, heq⟩
  · rintro ⟨⟨s, hs⟩, _, rfl⟩
    exact sym_to_vertex_mem p r hinj s hs

private lemma sym_to_vertex_inj {n k : ℕ} (p : Fin k) (r : {x : Fin k // x ≠ p} → Fin n)
    (hinj : Function.Injective r) :
    ∀ s1 hs1 s2 hs2, sym_to_vertex p r hinj s1 hs1 = sym_to_vertex p r hinj s2 hs2 → s1 = s2 := by
  intro s1 hs1 s2 hs2 h
  have hval := congr_arg Subtype.val h
  have h_at_p := congr_fun hval p
  dsimp [sym_to_vertex] at h_at_p
  rw [dite_eq_left rfl, dite_eq_left rfl] at h_at_p
  exact h_at_p

lemma root_fiber_card_eq {n k : ℕ} (p : Fin k) (r : {x : Fin k // x ≠ p} → Fin n)
    (hinj : Function.Injective r) (hnk : k ≤ n) : (root_fiber_all p r).card = n - k + 1 := by
  rw [root_fiber_all_eq_image p r hinj]
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_attach, root_unused_syms_card p r hinj hnk]
  · intro ⟨s1, hs1⟩ _ ⟨s2, hs2⟩ _ heq
    exact Subtype.ext (sym_to_vertex_inj p r hinj s1 hs1 s2 hs2 heq)

/-- Cardinality of the public root fiber, matching `root_fiber_all`. -/
lemma root_fiber_card_eq' {n k : ℕ} (p : Fin k) (r : {x : Fin k // x ≠ p} → Fin n)
    (hinj : Function.Injective r) (hnk : k ≤ n) : (root_fiber p r).card = n - k + 1 := by
  simpa [root_fiber, root_fiber_all] using root_fiber_card_eq p r hinj hnk

private def unique_roots_set {n k : ℕ} (V' : Finset (ArrVertex n k)) (p : Fin k) :
    Finset ({x : Fin k // x ≠ p} → Fin n) :=
  V'.image (fun v => drop_pos v p)

private lemma unique_roots_card {n k : ℕ} (V' : Finset (ArrVertex n k)) (p : Fin k) :
    (unique_roots_set V' p).card = unique_roots p V' := rfl

private lemma root_fiber_all_disjoint {n k : ℕ} (p : Fin k)
    (r1 r2 : {x : Fin k // x ≠ p} → Fin n) (hne : r1 ≠ r2) :
    Disjoint (root_fiber_all p r1) (root_fiber_all p r2) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rw [root_fiber_all, Finset.mem_filter] at hw1 hw2
  exact hne (hw1.2.symm.trans hw2.2)

private lemma W_p_eq_biUnion {n k : ℕ} (V' : Finset (ArrVertex n k)) (p : Fin k) :
    Finset.univ.filter (fun w => ∃ v ∈ V', drop_pos w p = drop_pos v p) =
    Finset.biUnion (unique_roots_set V' p) (fun r => root_fiber_all p r) := by
  ext w
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · intro ⟨_, v, hv, heq⟩
    use drop_pos v p
    refine ⟨Finset.mem_image_of_mem _ hv, ?_⟩
    rw [root_fiber_all, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, heq⟩
  · intro ⟨r, hr, hw_fib⟩
    unfold unique_roots_set at hr
    rw [Finset.mem_image] at hr
    obtain ⟨v, hv, hr_eq⟩ := hr
    rw [root_fiber_all, Finset.mem_filter] at hw_fib
    refine ⟨Finset.mem_univ _, v, hv, hw_fib.2.trans hr_eq.symm⟩

private lemma W_p_card {n k : ℕ} (V' : Finset (ArrVertex n k)) (p : Fin k) (hnk : k ≤ n) :
    (Finset.univ.filter (fun w => ∃ v ∈ V', drop_pos w p = drop_pos v p)).card =
    unique_roots p V' * (n - k + 1) := by
  rw [W_p_eq_biUnion V' p]
  rw [Finset.card_biUnion]
  · have h_sum : ∑ r ∈ unique_roots_set V' p, (root_fiber_all p r).card =
        ∑ r ∈ unique_roots_set V' p, (n - k + 1) := by
      apply Finset.sum_congr rfl
      intro r hr
      unfold unique_roots_set at hr
      rw [Finset.mem_image] at hr
      obtain ⟨v, _, rfl⟩ := hr
      exact root_fiber_card_eq p (drop_pos v p) (drop_pos_inj v p) hnk
    rw [h_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    unfold unique_roots
    rfl
  · intro r1 _ r2 _ hne
    exact root_fiber_all_disjoint p r1 r2 hne

private lemma V_subset_W_p {n k : ℕ} (V' : Finset (ArrVertex n k)) (p : Fin k) :
    V' ⊆ Finset.univ.filter (fun w => ∃ v ∈ V', drop_pos w p = drop_pos v p) := by
  intro v hv
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, v, hv, rfl⟩

private lemma coord_boundary_card_eq {n k : ℕ} (V' : Finset (ArrVertex n k)) (p : Fin k)
    (hnk : k ≤ n) :
    (coord_boundary V' p).card + V'.card = unique_roots p V' * (n - k + 1) := by
  have h_eq : coord_boundary V' p =
      Finset.univ.filter (fun w => ∃ v ∈ V', drop_pos w p = drop_pos v p) \ V' := by
    apply Finset.ext; intro w
    unfold coord_boundary
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    tauto
  rw [h_eq]
  have h_sub := V_subset_W_p V' p
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h_sub]
  have h_W_card := W_p_card V' p hnk
  rw [h_W_card]
  have h_v_le := Finset.card_le_card h_sub
  rw [h_W_card] at h_v_le
  omega

/-- PROVED: The exact fiber double-counting identity replacing the axiom! -/
lemma total_coord_edges_eq {n k : ℕ} (V' : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    total_coord_edges V' + V'.card * k = sum_unique_roots V' * (n - k) + sum_unique_roots V' := by
  unfold total_coord_edges sum_unique_roots
  have h_sum : (∑ p : Fin k, ((coord_boundary V' p).card + V'.card)) =
      ∑ p : Fin k, (unique_roots p V' * (n - k + 1)) := by
    apply Finset.sum_congr rfl
    intro p _
    exact coord_boundary_card_eq V' p hnk
  rw [Finset.sum_add_distrib] at h_sum
  have h_vk : (∑ p : Fin k, V'.card) = V'.card * k := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [h_vk] at h_sum
  have h_rhs : (∑ p : Fin k, unique_roots p V' * (n - k + 1)) =
      (∑ p : Fin k, unique_roots p V') * (n - k) + ∑ p : Fin k, unique_roots p V' := by
    calc (∑ p : Fin k, unique_roots p V' * (n - k + 1))
      _ = ∑ p : Fin k, (unique_roots p V' * (n - k) + unique_roots p V') := by
        apply Finset.sum_congr rfl; intro p _
        have h_add : n - k + 1 = (n - k) + 1 := by omega
        rw [h_add, mul_add, mul_one]
      _ = (∑ p : Fin k, unique_roots p V' * (n - k)) + ∑ p : Fin k, unique_roots p V' :=
        Finset.sum_add_distrib
      _ = (∑ p : Fin k, unique_roots p V') * (n - k) + ∑ p : Fin k, unique_roots p V' := by
        rw [← Finset.sum_mul]
  rw [h_rhs] at h_sum
  exact h_sum

/-- sum_unique_roots ≤ R·k (each unique_roots ≤ R, summed over k positions). -/
lemma sum_unique_roots_le_rk {n k : ℕ} (R : ℕ) (V' : Finset (ArrVertex n k)) (hR : V'.card = R) :
    sum_unique_roots V' ≤ R * k := by
  unfold sum_unique_roots
  have h_le : ∀ p ∈ (Finset.univ : Finset (Fin k)), unique_roots p V' ≤ R := by
    intro p _
    unfold unique_roots
    rw [← hR]
    exact Finset.card_image_le
  have h_sum := Finset.sum_le_sum h_le
  have h_rhs : (∑ _p : Fin k, R) = R * k := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [h_rhs] at h_sum
  exact h_sum

/-!
## The collision-count bound

The ordered overlap count is at most `2 * (R^2-R)` by a global injection into
ordered source pairs and an orientation bit. A sharper factor-one bound on
`cross_collisions` follows by observing that each external vertex of
multiplicity `t` contributes `t(t-1)` to ordered overlaps but only `t-1` to
collision excess. Do not confuse this with a factor-one bound on the ordered
overlap count: that stronger statement is false (the example in `A(5,3)` has
ordered overlap 4 for `R=2`).
-/

/-- The unconditional collision estimate proved by global ordered charging. -/
def CrossCollisionBoundTwice {n k : ℕ} (V' : Finset (ArrVertex n k)) : Prop :=
  cross_collisions V' ≤ 2 * (V'.card * V'.card - V'.card)

lemma coordinate_ordered_overlap_le_global_bound {n k : ℕ}
    (V' : Finset (ArrVertex n k)) :
    coordinate_ordered_overlap V' ≤
      2 * (V'.card * V'.card - V'.card) := by
  rw [← tagged_coordinate_overlaps_card V']
  exact tagged_coordinate_overlaps_card_le V'

lemma cross_collision_bound_global {n k : ℕ}
    (V' : Finset (ArrVertex n k)) : CrossCollisionBoundTwice V' := by
  have hbonf := coordinate_bonferroni_ordered V'
  rw [← external_neighbors_eq_coord_union V'] at hbonf
  have hoverlap := coordinate_ordered_overlap_le_global_bound V'
  unfold CrossCollisionBoundTwice cross_collisions
  omega

/-- Factor-one collision estimate. The family lemma bounds twice the excess
    incidence count by ordered overlaps; the existing source-pair injection
    bounds those overlaps by `2 * (R^2-R)`. -/
lemma cross_collision_bound_factor_one {n k : ℕ}
    (V' : Finset (ArrVertex n k)) :
    cross_collisions V' ≤ V'.card * V'.card - V'.card := by
  have hhalf : 2 * cross_collisions V' ≤ coordinate_ordered_overlap V' := by
    unfold cross_collisions total_coord_edges coordinate_ordered_overlap
    rw [external_neighbors_eq_coord_union V']
    exact card_biUnion_excess_two_le_ordered_overlap
      (Finset.univ : Finset (Fin k)) (fun p => coord_boundary V' p)
  have hoverlap := coordinate_ordered_overlap_le_global_bound V'
  omega

/-- Lower boundary estimate using the factor-one collision bound. -/
lemma external_neighbors_lower_bound_factor_one
    {n k : ℕ} (V' : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    (V'.card * k - E_seq V'.card) * (n - k + 1) - V'.card * k -
        (V'.card * V'.card - V'.card) ≤ external_neighbors V' := by
  have htotal := total_coord_edges_eq V' hnk
  have hdefect := sum_unique_roots_lower_bound V'.card V' rfl
  have hcollision := cross_collision_bound_factor_one V'
  have hdecomp := external_neighbors_decomp V'
    (external_neighbors_le_total_coord V')
  have hproduct := Nat.mul_le_mul_right (n - k + 1) hdefect
  have htotalR :
      total_coord_edges V' + V'.card * k =
        sum_unique_roots V' * (n - k) + sum_unique_roots V' := htotal
  have hfactor :
      sum_unique_roots V' * (n - k) + sum_unique_roots V' =
        sum_unique_roots V' * (n - k + 1) := by
    have hm : n - k + 1 = (n - k) + 1 := by omega
    rw [hm, Nat.mul_add, Nat.mul_one]
  have hincidences :
      external_neighbors V' + cross_collisions V' = total_coord_edges V' := by
    rw [hdecomp]
    unfold cross_collisions
    omega
  have hidentity :
      external_neighbors V' + cross_collisions V' + V'.card * k =
        sum_unique_roots V' * (n - k + 1) := by
    calc
      external_neighbors V' + cross_collisions V' + V'.card * k =
          total_coord_edges V' + V'.card * k := by rw [hincidences]
      _ = sum_unique_roots V' * (n - k) + sum_unique_roots V' := htotal
      _ = sum_unique_roots V' * (n - k + 1) := hfactor
  omega

/-- Legacy algebraic consequence of the weaker factor-two collision estimate. -/
lemma external_neighbors_lower_bound_of_collision_bound
    {n k : ℕ} (V' : Finset (ArrVertex n k)) (hnk : k ≤ n)
    (hcollision : CrossCollisionBoundTwice V') :
    (V'.card * k - E_seq V'.card) * (n - k + 1) - V'.card * k -
        2 * (V'.card * V'.card - V'.card) ≤
      external_neighbors V' := by
  have htotal := total_coord_edges_eq V' hnk
  have hdefect := sum_unique_roots_lower_bound V'.card V' rfl
  have hcoll := hcollision
  have hdecomp := external_neighbors_decomp V'
    (external_neighbors_le_total_coord V')
  have hproduct := Nat.mul_le_mul_right (n - k + 1) hdefect
  unfold CrossCollisionBoundTwice at hcoll
  have htotalR :
      total_coord_edges V' + V'.card * k =
        sum_unique_roots V' * (n - k) + sum_unique_roots V' := by
    exact htotal
  have hXle : cross_collisions V' ≤ total_coord_edges V' := by
    exact Nat.sub_le _ _
  have hfactor :
      sum_unique_roots V' * (n - k) + sum_unique_roots V' =
        sum_unique_roots V' * (n - k + 1) := by
    rw [Nat.mul_add]
    simp
  have hidentity :
      external_neighbors V' + cross_collisions V' + V'.card * k =
        sum_unique_roots V' * (n - k + 1) := by
    omega
  omega

/-- Legacy unconditional lower bound from the factor-two overlap estimate. -/
theorem external_neighbors_lower_bound_global
    {n k : ℕ} (V' : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    (V'.card * k - E_seq V'.card) * (n - k + 1) - V'.card * k -
        2 * (V'.card * V'.card - V'.card) ≤ external_neighbors V' := by
  exact external_neighbors_lower_bound_of_collision_bound V' hnk
    (cross_collision_bound_global V')

/-- The global lower bound expressed as an error from the Hamming linear term.
    Unlike the refuted unrestricted Hamming-ball claim, this allows the
    explicit quadratic error `R²-R`. -/
theorem restricted_lower_bound_up_to_error {n k : ℕ}
    (V' : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    (V'.card * k - E_seq V'.card) * (n - k) ≤
      external_neighbors V' + E_seq V'.card +
        (V'.card * V'.card - V'.card) := by
  have hglobal := external_neighbors_lower_bound_factor_one V' hnk
  by_cases hE : E_seq V'.card ≤ V'.card * k
  · have hsub : V'.card * k - E_seq V'.card + E_seq V'.card =
        V'.card * k := Nat.sub_add_cancel hE
    have hfactor :
        (V'.card * k - E_seq V'.card) * (n - k + 1) =
          (V'.card * k - E_seq V'.card) * (n - k) +
            (V'.card * k - E_seq V'.card) := by
      rw [Nat.mul_add]
      simp
    rw [hfactor] at hglobal
    omega
  · have hzero : V'.card * k - E_seq V'.card = 0 := by
      exact Nat.sub_eq_zero_of_le (Nat.le_of_lt (lt_of_not_ge hE))
    simp [hzero]

/-- Boundary at most the Hamming linear term forces the defect to be close
    to its cube-isoperimetric maximum. The hypothesis `E_seq R ≤ R*k` is
    necessary with natural-number subtraction (and holds in the embedded
    Hamming-ball range). -/
theorem defect_rigidity {n k : ℕ}
    (V' : Finset (ArrVertex n k)) (hnk : k ≤ n)
    (hE : E_seq V'.card ≤ V'.card * k)
    (hH : external_neighbors V' ≤
      (V'.card * k - E_seq V'.card) * (n - k)) :
    (E_seq V'.card - (V'.card * k - sum_unique_roots V')) *
        (n - k + 1) ≤
      E_seq V'.card + (V'.card * V'.card - V'.card) := by
  let R := V'.card
  let e := E_seq R
  let U := sum_unique_roots V'
  let D := R * k - U
  let gap := e - D
  let A := R * k - e
  have hU0 := sum_unique_roots_le_rk V'.card V' rfl
  have hU : U ≤ R * k := by simpa [U, R] using hU0
  have hD : D + U = R * k := Nat.sub_add_cancel hU
  have hA : A + e = R * k := Nat.sub_add_cancel hE
  have hX := cross_collision_bound_factor_one V'
  have hX' : cross_collisions V' ≤ R * R - R := by
    simpa [R] using hX
  have htotal := total_coord_edges_eq V' hnk
  have hdecomp := external_neighbors_decomp V'
    (external_neighbors_le_total_coord V')
  have hfactor : U * (n - k) + U = U * (n - k + 1) := by
    rw [Nat.mul_add]
    simp
  have hXle : cross_collisions V' ≤ total_coord_edges V' := Nat.sub_le _ _
  have hid : external_neighbors V' + cross_collisions V' + R * k =
      U * (n - k + 1) := by
    calc
      external_neighbors V' + cross_collisions V' + R * k =
          total_coord_edges V' + R * k := by
            rw [hdecomp]
            omega
      _ = U * (n - k) + U := htotal
      _ = U * (n - k + 1) := hfactor
  by_cases hd : D ≤ e
  · have hgap : gap + D = e := Nat.sub_add_cancel hd
    have hUA : U = A + gap := by
      dsimp [U, A, gap, D]
      omega
    have hfacA : A * (n - k + 1) = A * (n - k) + A := by
      rw [Nat.mul_add]
      simp
    rw [hUA, Nat.add_mul, hfacA] at hid
    have hR : R * k = A + e := hA.symm
    have hfacGap : gap * (n - k + 1) = gap * (n - k) + gap := by
      rw [Nat.mul_add]
      simp
    have hH' : external_neighbors V' ≤ A * (n - k) := by
      simpa [A, R, e] using hH
    change gap * (n - k + 1) ≤ e + (R * R - R)
    rw [hfacGap]
    omega
  · have hgap0 : gap = 0 := by
      dsimp [gap]
      exact Nat.sub_eq_zero_of_le (Nat.le_of_lt (lt_of_not_ge hd))
    have hgoal : gap * (n - k + 1) ≤ e + (R * R - R) := by
      rw [hgap0]
      omega
    simpa [gap, D, e, R] using hgoal

/-- If the dimension is larger than the total rigidity error, equality with
    the Hamming defect bound is forced for any set whose boundary is no larger
    than the Hamming linear term. -/
theorem defect_eq_popcount_of_small_error {n k : ℕ}
    (V' : Finset (ArrVertex n k)) (hnk : k ≤ n)
    (hE : E_seq V'.card ≤ V'.card * k)
    (hlarge : E_seq V'.card +
      (V'.card * V'.card - V'.card) < n - k + 1)
    (hH : external_neighbors V' ≤
      (V'.card * k - E_seq V'.card) * (n - k)) :
    V'.card * k - sum_unique_roots V' = E_seq V'.card := by
  have hrigid := defect_rigidity V' hnk hE hH
  have hdef := sum_unique_roots_lower_bound V'.card V' rfl
  have hdef_le : V'.card * k - sum_unique_roots V' ≤ E_seq V'.card := by
    omega
  by_contra hne
  have hgap : 1 ≤ E_seq V'.card -
      (V'.card * k - sum_unique_roots V') := by
    omega
  have hmul := Nat.mul_le_mul_right (n - k + 1) hgap
  simp only [Nat.one_mul] at hmul
  omega

/-!
The ordered source-pair charging bounds the ordered coordinate-overlap count.
The active factor-one collision estimate follows by combining that bound with
`card_biUnion_excess_two_le_ordered_overlap`. The older factor-two lower-bound
lemmas remain available for comparison. The factor-one claim for ordered
overlaps themselves is false; only the cross-collision excess has the sharper
bound.
-/

/-- Convert a natural number to a d-dimensional hypercube vertex via testBit -/
def nat_to_cube (d : ℕ) (i : ℕ) : Cube d :=
  fun p => i.testBit p.val

/-- nat_to_cube is injective on [0, 2^d) -/
lemma nat_to_cube_injective (d : ℕ) (i j : ℕ) (hi : i < 2^d) (hj : j < 2^d)
    (heq : nat_to_cube d i = nat_to_cube d j) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · exact congr_fun heq ⟨k, hk⟩
  · -- For k ≥ d, both i and j are < 2^d ≤ 2^k, so testBit k = false
    have hid : i < 2^k := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega))
    have hjd : j < 2^k := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_eq_false_of_lt hid, Nat.testBit_eq_false_of_lt hjd]

/-- The explicitly constructed Hamming Ball subset in A(n,k).
    Maps natural numbers 0..R-1 to hypercube vertices via testBit,
    then embeds into A(n,k) via fresh symbol assignment. -/
def hamming_ball_subset (R n k d : ℕ) (hk : d ≤ k) (hnk : k + d ≤ n) :
    Finset (ArrVertex n k) :=
  (Finset.range R).image (fun i => embed_vertex n k d (nat_to_cube d i) hk hnk)

/-- bit_length(R-1) dimensions suffice: R ≤ 2^bit_length(R-1) -/
private lemma le_pow_bit_length (R : ℕ) : R ≤ 2 ^ bit_length (R - 1) := by
  unfold bit_length
  have := Nat.lt_size_self (R - 1)
  omega

/-- embed_vertex is injective in the cube argument -/
lemma embed_vertex_injective_cube (n k d : ℕ) (hk : d ≤ k) (hnk : k + d ≤ n) :
    Function.Injective (fun v => embed_vertex n k d v hk hnk) := by
  intro v1 v2 heq
  have hval : embed_cube n k d hk hnk v1 = embed_cube n k d hk hnk v2 :=
    congr_arg Subtype.val heq
  funext ⟨p, hp⟩
  have hpf := congr_fun hval ⟨p, by omega⟩
  simp only [embed_cube] at hpf
  split at hpf
  · -- p < d case: compare bit values
    split at hpf <;> split at hpf <;> simp_all <;> omega
  · -- p ≥ d case: both map to p, trivially equal
    simp_all

-- ============================================================================
-- HAMMING BALL EXACT EVALUATION (Eliminating Axiom 2)
-- ============================================================================

/-- Extracted cardinality proof for the Hamming Ball. -/
lemma hamming_ball_card {R n k d : ℕ} (hk : d ≤ k) (hnk : k + d ≤ n) (hd : d = bit_length (R - 1)) :
    (hamming_ball_subset R n k d hk hnk).card = R := by
  unfold hamming_ball_subset
  have hR_le : R ≤ 2^d := by
    subst hd
    exact le_pow_bit_length R
  have hinj := embed_vertex_injective_cube n k d hk hnk
  have h_inj_on : Set.InjOn (fun i => embed_vertex n k d (nat_to_cube d i) hk hnk) ↑(Finset.range R) := by
    intro i hi j hj heq
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hi' : i < 2^d := lt_of_lt_of_le hi hR_le
    have hj' : j < 2^d := lt_of_lt_of_le hj hR_le
    exact nat_to_cube_injective d i j hi' hj' (hinj heq)
  rw [Finset.card_image_of_injOn h_inj_on, Finset.card_range]

/-! ### Phase 1: The Internal Defect Identity (The Popcount Induction) -/

lemma unique_roots_insert {n k : ℕ} (V' : Finset (ArrVertex n k)) (v : ArrVertex n k) (p : Fin k) :
    unique_roots p (insert v V') = unique_roots p V' + if drop_pos v p ∈ V'.image (fun w => drop_pos w p) then 0 else 1 := by
  unfold unique_roots
  rw [Finset.image_insert]
  by_cases h : drop_pos v p ∈ V'.image (fun w => drop_pos w p)
  · rw [Finset.insert_eq_of_mem h, ite_eq_left h, add_zero]
  · rw [Finset.card_insert_of_notMem h, ite_eq_right h]

lemma sum_unique_roots_insert {n k : ℕ} (V' : Finset (ArrVertex n k)) (v : ArrVertex n k) :
    sum_unique_roots (insert v V') + (Finset.univ.filter (fun p => drop_pos v p ∈ V'.image (fun w => drop_pos w p))).card =
    sum_unique_roots V' + k := by
  have h_eq1 : sum_unique_roots (insert v V') = ∑ p : Fin k, unique_roots p (insert v V') := rfl
  have h_eq2 : sum_unique_roots V' = ∑ p : Fin k, unique_roots p V' := rfl
  rw [h_eq1, h_eq2]
  have h_sum : (∑ p : Fin k, unique_roots p (insert v V')) =
      (∑ p : Fin k, unique_roots p V') + ∑ p : Fin k, (if drop_pos v p ∈ V'.image (fun w => drop_pos w p) then 0 else 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    exact unique_roots_insert V' v p
  rw [h_sum]
  have h_split : (∑ p : Fin k, (if drop_pos v p ∈ V'.image (fun w => drop_pos w p) then 0 else 1)) +
                 (∑ p : Fin k, (if drop_pos v p ∈ V'.image (fun w => drop_pos w p) then 1 else 0)) =
                 ∑ p : Fin k, 1 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> rfl
  have h_k : (∑ p : Fin k, 1) = k := by simp [Finset.card_univ, Fintype.card_fin]
  have h_card : (∑ p : Fin k, (if drop_pos v p ∈ V'.image (fun w => drop_pos w p) then 1 else 0)) =
                (Finset.univ.filter (fun p => drop_pos v p ∈ V'.image (fun w => drop_pos w p))).card := by
    rw [Finset.sum_boole]
    rfl
  omega

lemma hamming_ball_succ {n k d : ℕ} (R : ℕ) (hk : d ≤ k) (hnk : k + d ≤ n) :
    hamming_ball_subset (R + 1) n k d hk hnk =
    insert (embed_vertex n k d (nat_to_cube d R) hk hnk) (hamming_ball_subset R n k d hk hnk) := by
  unfold hamming_ball_subset
  rw [Finset.range_add_one, Finset.image_insert]

-- ============================================================================
-- PURE BITWISE HELPERS (Isolating the Nat arithmetic from the Graph Theory)
-- ============================================================================

-- 1. XOR strictly decreases a number if the flipped bit was 1.
private lemma xor_two_pow_lt (R p_val : ℕ) (hbit : R.testBit p_val = true) :
    R ^^^ (1 <<< p_val) < R := by
  apply Nat.lt_of_testBit (i := p_val)
  · rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
    simp [hbit]
  · exact hbit
  · intro q hq
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
    have : (p_val ≤ q && Nat.testBit 1 (q - p_val)) = false := by
      simp [Nat.le_of_lt hq]
      apply Nat.testBit_eq_false_of_lt
      have : 1 < 2 ^ (q - p_val) := by
        apply Nat.one_lt_pow
        · omega
        · decide
      exact this
    rw [this, Bool.xor_false]

-- 2. XORing by 1 shifted by p_val flips ONLY the p_val bit.
private lemma testBit_xor_two_pow (R p_val q : ℕ) :
    (R ^^^ (1 <<< p_val)).testBit q = if q = p_val then !(R.testBit q) else R.testBit q := by
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases h : q = p_val
  · rw [ite_eq_left h]; subst h
    simp
  · rw [ite_eq_right h]
    have : (p_val ≤ q && Nat.testBit 1 (q - p_val)) = false := by
      by_cases hle : p_val ≤ q
      · simp [hle]
        apply Nat.testBit_eq_false_of_lt
        have : 1 < 2 ^ (q - p_val) := by
          apply Nat.one_lt_pow
          · omega
          · decide
        exact this
      · simp [hle]
    rw [this, Bool.xor_false]

-- 3. If i matches R on all bits < d except p, but i < R, R cannot have a 0 at p.
private lemma lt_implies_testBit_true {i R d p : ℕ} (hi : i < R) (hR : R < 2^d) (hp : p < d)
    (hmatch : ∀ q < d, q ≠ p → i.testBit q = R.testBit q) : R.testBit p = true := by
  by_contra hc
  have hRp : R.testBit p = false := Bool.eq_false_of_ne_true hc
  have hi_pow : i < 2^d := by omega
  have h_eq : i.testBit p = false → i = R := by
    intro hip
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases hq : q < d
    · by_cases hqp : q = p
      · subst hqp; rw [hip, hRp]
      · exact hmatch q hq hqp
    · have h_pow : 2^d ≤ 2^q := Nat.pow_le_pow_right (by omega) (by omega)
      have hi_q : i < 2^q := lt_of_lt_of_le hi_pow h_pow
      have hR_q : R < 2^q := lt_of_lt_of_le hR h_pow
      rw [Nat.testBit_eq_false_of_lt hi_q, Nat.testBit_eq_false_of_lt hR_q]
  have hip : i.testBit p = true := by
    by_contra hc2
    have : i = R := h_eq (Bool.eq_false_of_ne_true hc2)
    omega
  have h_lt : R < i := by
    apply Nat.lt_of_testBit (i := p)
    · exact hRp
    · exact hip
    · intro q hq
      by_cases hqd : q < d
      · have : q ≠ p := by omega
        exact (hmatch q hqd this).symm
      · have h_pow : 2^d ≤ 2^q := Nat.pow_le_pow_right (by omega) (by omega)
        have hi_q : i < 2^q := lt_of_lt_of_le hi_pow h_pow
        have hR_q : R < 2^q := lt_of_lt_of_le hR h_pow
        rw [Nat.testBit_eq_false_of_lt hi_q, Nat.testBit_eq_false_of_lt hR_q]
  omega

-- 4. If p >= d, i and R match on all bits < d. Since both < 2^d, they must be equal.
private lemma eq_of_match_except_out_of_bounds {i R d p : ℕ} (hi : i < 2^d) (hR : R < 2^d) (hp : d ≤ p)
    (hmatch : ∀ q < d, q ≠ p → i.testBit q = R.testBit q) : i = R := by
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : q < d
  · have hq_ne : q ≠ p := by omega
    exact hmatch q hq hq_ne
  · have h_pow : 2^d ≤ 2^q := Nat.pow_le_pow_right (by omega) (by omega)
    have hi_q : i < 2^q := lt_of_lt_of_le hi h_pow
    have hR_q : R < 2^q := lt_of_lt_of_le hR h_pow
    rw [Nat.testBit_eq_false_of_lt hi_q, Nat.testBit_eq_false_of_lt hR_q]

/-- PROVEN: Witness construction using XOR -/
private lemma nat_exists_lt_eq_except_bit (R d p_val : ℕ) (hR : R < 2^d) :
    (∃ i < R, ∀ q < d, q ≠ p_val → i.testBit q = R.testBit q) ↔
    (p_val < d ∧ R.testBit p_val = true) := by
  constructor
  · rintro ⟨i, hi, hmatch⟩
    have hi_pow : i < 2^d := by omega
    by_cases hp : p_val < d
    · refine ⟨hp, lt_implies_testBit_true hi hR hp hmatch⟩
    · have hp2 : d ≤ p_val := by omega
      have h_eq : i = R := eq_of_match_except_out_of_bounds hi_pow hR hp2 hmatch
      omega
  · rintro ⟨hp, hbit⟩
    use R ^^^ (1 <<< p_val)
    refine ⟨xor_two_pow_lt R p_val hbit, ?_⟩
    intro q _ hq_ne
    rw [testBit_xor_two_pow R p_val q, ite_eq_right hq_ne]

/-- Helper: bits above the representation width are zero. -/
private lemma testBit_high (R d i : ℕ) (hR : R < 2^d) (hi : d ≤ i) :
    R.testBit i = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hR (Nat.pow_le_pow_right (by omega) hi))

/-- Shifting the filter: positions 1..d with R.testBit biject with positions 0..d-1 with (R/2).testBit -/
private lemma card_filter_shift (R d : ℕ) :
    ((Finset.range d).filter (fun i => R.testBit (i + 1) = true)).card =
    ((Finset.range d).filter (fun i => (R / 2).testBit i = true)).card := by
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [Nat.testBit_succ]

/-- Split a range (d+1) filter into the bit-0 contribution and the shifted tail. -/
private lemma card_filter_succ (R d : ℕ) :
    ((Finset.range (d + 1)).filter (fun i => R.testBit i = true)).card =
    (if R.testBit 0 = true then 1 else 0) +
    ((Finset.range d).filter (fun i => (R / 2).testBit i = true)).card := by
  -- Rewrite range(d+1) using range_succ: range(d+1) = insert d (range d)
  -- This peels from the top. Instead, we'll manipulate the filter directly.
  -- Strategy: partition the filter by whether i = 0 or i ≥ 1
  have h_eq : (Finset.range (d + 1)).filter (fun i => R.testBit i = true) =
      ((Finset.range (d + 1)).filter (fun i => i = 0 ∧ R.testBit i = true)) ∪
      ((Finset.range (d + 1)).filter (fun i => i ≠ 0 ∧ R.testBit i = true)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨hx, hb⟩
      by_cases h0 : x = 0
      · left; exact ⟨hx, h0, hb⟩
      · right; exact ⟨hx, h0, hb⟩
    · rintro (⟨hx, _, hb⟩ | ⟨hx, _, hb⟩) <;> exact ⟨hx, hb⟩
  have h_disj : Disjoint
      ((Finset.range (d + 1)).filter (fun i => i = 0 ∧ R.testBit i = true))
      ((Finset.range (d + 1)).filter (fun i => i ≠ 0 ∧ R.testBit i = true)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact h2.1 h1.1
  rw [h_eq, Finset.card_union_of_disjoint h_disj]
  congr 1
  · -- The i=0 part: card is 0 or 1
    by_cases hb : R.testBit 0 = true
    · simp only [hb, ite_true]
      convert Finset.card_singleton 0
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl, _⟩; rfl
      · intro h; subst h; exact ⟨by omega, rfl, hb⟩
    · have hb0 : R.testBit 0 = false := Bool.eq_false_of_ne_true hb
      have hE : (Finset.range (d + 1)).filter (fun i => i = 0 ∧ R.testBit i = true) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        obtain ⟨_, h0, h1⟩ := hx
        rw [h0] at h1; exact hb h1
      rw [hE]; simp [hb0]
  · -- The i≥1 part: biject with range d via i ↦ i-1
    have h_bij : ((Finset.range (d + 1)).filter (fun i => i ≠ 0 ∧ R.testBit i = true)).image (· - 1) =
        (Finset.range d).filter (fun i => (R / 2).testBit i = true) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨y, ⟨hy_lt, hy_ne, hy_bit⟩, rfl⟩
        refine ⟨by omega, ?_⟩
        have : y = (y - 1) + 1 := by omega
        rw [this, Nat.testBit_succ] at hy_bit
        exact hy_bit
      · intro ⟨hx_lt, hx_bit⟩
        refine ⟨x + 1, ⟨by omega, by omega, ?_⟩, by omega⟩
        rw [Nat.testBit_succ]
        exact hx_bit
    rw [← h_bij]
    exact (Finset.card_image_of_injOn (by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      dsimp at hab
      omega)).symm

/-- Core: popcount R = number of set bits in positions 0..d-1, when R < 2^d.
    Proved by induction on d, generalizing R. -/
private lemma popcount_eq_card_range_filter (R d : ℕ) (hR : R < 2^d) :
    ((Finset.range d).filter (fun i => R.testBit i = true)).card = popcount R := by
  induction d generalizing R with
  | zero =>
    simp only [Nat.pow_zero] at hR
    have hR0 : R = 0 := by omega
    subst hR0
    have : (Finset.range 0).filter (fun i => Nat.testBit 0 i = true) = ∅ := by
      rw [Finset.range_zero, Finset.filter_empty]
    rw [this, Finset.card_empty, popcount, dite_eq_left rfl]
  | succ d' ih =>
    rw [card_filter_succ]
    have hR_div : R / 2 < 2^d' := by omega
    rw [ih (R / 2) hR_div]
    -- Now: (if testBit 0 then 1 else 0) + popcount(R/2) = popcount R
    if hR0 : R = 0 then
      subst hR0
      rw [Nat.zero_testBit, popcount, dite_eq_left rfl]
      decide
    else
      -- Unfold popcount R on the RHS
      conv_rhs => rw [popcount, dite_eq_right hR0]
      -- Goal: (if R.testBit 0 = true then 1 else 0) + popcount (R / 2) = R % 2 + popcount (R / 2)
      congr 1
      rw [Nat.testBit_zero]
      have hmod : R % 2 = 0 ∨ R % 2 = 1 := Nat.mod_two_eq_zero_or_one R
      rcases hmod with h | h <;> simp [h]

/-- PROVED (was axiom): The Fin k filter version, lifting from the range d result. -/
lemma nat_popcount_eq_card_filter (R d k : ℕ) (hR : R < 2^d) (hk : d ≤ k) :
    (Finset.univ.filter (fun p : Fin k => p.val < d ∧ R.testBit p.val = true)).card = popcount R := by
  rw [← popcount_eq_card_range_filter R d hR]
  -- Bijection: Fin k filter ↔ range d filter via Fin.val
  have h_image : (Finset.univ.filter (fun p : Fin k => p.val < d ∧ R.testBit p.val = true)).image Fin.val =
      (Finset.range d).filter (fun i => R.testBit i = true) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨p, ⟨hp_lt, hp_bit⟩, rfl⟩; exact ⟨hp_lt, hp_bit⟩
    · intro ⟨hi_lt, hi_bit⟩; exact ⟨⟨i, by omega⟩, ⟨hi_lt, hi_bit⟩, rfl⟩
  rw [← h_image]
  exact (Finset.card_image_of_injOn (fun _ _ _ _ h => Fin.ext h)).symm

-- ============================================================================
-- THE GRAPH THEORY TO BIT-VECTOR BIJECTION
-- ============================================================================

/-- PROVEN: Evaluate the conditional branches of embed_cube into a pure bitwise iff. -/
private lemma embed_cube_val_eq {n k d : ℕ} (i j : ℕ) (hk : d ≤ k) (hnk : k + d ≤ n) (q : Fin k) :
    (embed_cube n k d hk hnk (nat_to_cube d i)) q = (embed_cube n k d hk hnk (nat_to_cube d j)) q ↔
    (q.val < d → i.testBit q.val = j.testBit q.val) := by
  unfold embed_cube nat_to_cube
  dsimp only
  by_cases hq : q.val < d
  · simp only [hq, forall_true_left]
    by_cases hi : i.testBit q.val = true <;> by_cases hj : j.testBit q.val = true
    · simp [hi, hj]
    · simp [hi, hj]
      intro hc
      omega
    · simp [hi, hj]
      intro hc
      omega
    · simp [hi, hj]
  · simp [hq]

/-- PROVEN: Dropping position p yields equal roots IF AND ONLY IF the underlying
    binary representations match at all bits OTHER than p. -/
private lemma drop_pos_eq_iff_testBit {n k d : ℕ} (i j : ℕ) (p : Fin k) (hk : d ≤ k) (hnk : k + d ≤ n) :
    drop_pos (embed_vertex n k d (nat_to_cube d i) hk hnk) p =
    drop_pos (embed_vertex n k d (nat_to_cube d j) hk hnk) p ↔
    (∀ q : Fin k, q ≠ p → q.val < d → i.testBit q.val = j.testBit q.val) := by
  unfold drop_pos embed_vertex
  dsimp only
  constructor
  · intro h q hq_ne hq_lt
    have h_eval := congr_fun h ⟨q, hq_ne⟩
    exact (embed_cube_val_eq i j hk hnk q).mp h_eval hq_lt
  · intro h
    funext ⟨q, hq_ne⟩
    apply (embed_cube_val_eq i j hk hnk ⟨q, q.prop⟩).mpr
    intro hq_lt
    exact h ⟨q, q.prop⟩ hq_ne hq_lt

/-- PROVEN: A root at position p collides if and only if bit p was flipped 1 -> 0. -/
lemma root_collision_iff_testBit_true {n k d : ℕ} (R : ℕ) (hR : R < 2^d) (p : Fin k) (hk : d ≤ k) (hnk : k + d ≤ n) :
    (drop_pos (embed_vertex n k d (nat_to_cube d R) hk hnk) p) ∈
      (hamming_ball_subset R n k d hk hnk).image (fun v => drop_pos v p) ↔
    (p.val < d ∧ R.testBit p.val = true) := by
  unfold hamming_ball_subset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, heq⟩
    rw [Finset.mem_image] at hv
    rcases hv with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    have h_drop := (drop_pos_eq_iff_testBit i R p hk hnk).mp heq
    have h_exists : ∃ i < R, ∀ q < d, q ≠ p.val → i.testBit q = R.testBit q := by
      use i, hi
      intro q_val hq_lt hq_ne
      have hq_k : q_val < k := by omega
      have h_eval := h_drop ⟨q_val, hq_k⟩ (by intro hc; exact hq_ne (congr_arg Fin.val hc)) hq_lt
      exact h_eval
    exact (nat_exists_lt_eq_except_bit R d p.val hR).mp h_exists
  · intro h
    have h_exists := (nat_exists_lt_eq_except_bit R d p.val hR).mpr h
    rcases h_exists with ⟨i, hi, h_match⟩
    use embed_vertex n k d (nat_to_cube d i) hk hnk
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_image]
      exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · apply (drop_pos_eq_iff_testBit i R p hk hnk).mpr
      intro q hq_ne hq_lt
      have hq_ne_val : q.val ≠ p.val := fun hc => hq_ne (Fin.ext hc)
      exact (h_match q.val hq_lt hq_ne_val)

/-- PROVEN: The total number of root collisions equals the popcount of R! -/
lemma sum_root_collisions_eq_popcount {n k d : ℕ} (R : ℕ) (hR : R < 2^d) (hk : d ≤ k) (hnk : k + d ≤ n) :
    (Finset.univ.filter (fun p : Fin k =>
      (drop_pos (embed_vertex n k d (nat_to_cube d R) hk hnk) p) ∈
      (hamming_ball_subset R n k d hk hnk).image (fun v => drop_pos v p))).card =
    popcount R := by
  have h_filter : Finset.univ.filter (fun p : Fin k =>
      (drop_pos (embed_vertex n k d (nat_to_cube d R) hk hnk) p) ∈
      (hamming_ball_subset R n k d hk hnk).image (fun v => drop_pos v p)) =
      Finset.univ.filter (fun p : Fin k => p.val < d ∧ R.testBit p.val = true) := by
    apply Finset.filter_congr
    intro p _
    exact root_collision_iff_testBit_true R hR p hk hnk
  rw [h_filter]
  exact nat_popcount_eq_card_filter R d k hR hk

lemma hb_sum_unique_roots_fixed_d {n k d : ℕ} (R : ℕ) (hR : R ≤ 2^d) (hk : d ≤ k) (hnk : k + d ≤ n) :
    sum_unique_roots (hamming_ball_subset R n k d hk hnk) + E_seq R = R * k := by
  induction R with
  | zero =>
    unfold hamming_ball_subset
    rw [Finset.range_zero, Finset.image_empty]
    have h1 : sum_unique_roots (∅ : Finset (ArrVertex n k)) = 0 := by
      unfold sum_unique_roots unique_roots
      simp
    calc sum_unique_roots (∅ : Finset (ArrVertex n k)) + E_seq 0
      _ = 0 + 0 := by rw [h1]; rfl
      _ = 0 * k := by ring
  | succ R_prev ih =>
    have hR_prev : R_prev < 2^d := by omega
    have hR_prev_le : R_prev ≤ 2^d := by omega
    have h_ih := ih hR_prev_le
    rw [hamming_ball_succ R_prev hk hnk]
    have h_insert := sum_unique_roots_insert (hamming_ball_subset R_prev n k d hk hnk) (embed_vertex n k d (nat_to_cube d R_prev) hk hnk)
    rw [sum_root_collisions_eq_popcount R_prev hR_prev hk hnk] at h_insert
    calc sum_unique_roots (insert (embed_vertex n k d (nat_to_cube d R_prev) hk hnk) (hamming_ball_subset R_prev n k d hk hnk)) + E_seq (R_prev + 1)
      _ = sum_unique_roots (insert (embed_vertex n k d (nat_to_cube d R_prev) hk hnk) (hamming_ball_subset R_prev n k d hk hnk)) + (E_seq R_prev + popcount R_prev) := rfl
      _ = (sum_unique_roots (insert (embed_vertex n k d (nat_to_cube d R_prev) hk hnk) (hamming_ball_subset R_prev n k d hk hnk)) + popcount R_prev) + E_seq R_prev := by omega
      _ = (sum_unique_roots (hamming_ball_subset R_prev n k d hk hnk) + k) + E_seq R_prev := by rw [h_insert]
      _ = (sum_unique_roots (hamming_ball_subset R_prev n k d hk hnk) + E_seq R_prev) + k := by omega
      _ = R_prev * k + k := by rw [h_ih]
      _ = (R_prev + 1) * k := by ring

lemma hb_sum_unique_roots {R n k d : ℕ} (hk : d ≤ k) (hnk : k + d ≤ n)
    (hd : d = bit_length (R - 1)) :
    sum_unique_roots (hamming_ball_subset R n k d hk hnk) + E_seq R = R * k := by
  have hR : R ≤ 2^d := by
    subst hd
    exact le_pow_bit_length R
  exact hb_sum_unique_roots_fixed_d R hR hk hnk

/-! ### Phase 2 & 3: Total Edges and Collisions -/

/-- PHASE 2: PROVEN! Total outward edges via our proven double-counting identity. -/
lemma hb_total_coord_edges {R n k d : ℕ} (hk : d ≤ k) (hnk : k + d ≤ n)
    (hd : d = bit_length (R - 1)) :
    total_coord_edges (hamming_ball_subset R n k d hk hnk) + E_seq R =
    (R * k - E_seq R) * (n - k) := by
  have h_ident := total_coord_edges_eq (hamming_ball_subset R n k d hk hnk) (by omega)
  have h_card := hamming_ball_card hk hnk hd
  have h_roots := hb_sum_unique_roots hk hnk hd
  rw [h_card] at h_ident
  have h_sub : sum_unique_roots (hamming_ball_subset R n k d hk hnk) = R * k - E_seq R := by omega
  have h_goal : total_coord_edges (hamming_ball_subset R n k d hk hnk) + E_seq R + R * k = (R * k - E_seq R) * (n - k) + R * k := by
    calc total_coord_edges (hamming_ball_subset R n k d hk hnk) + E_seq R + R * k
      _ = (total_coord_edges (hamming_ball_subset R n k d hk hnk) + R * k) + E_seq R := by omega
      _ = (sum_unique_roots (hamming_ball_subset R n k d hk hnk) * (n - k) + sum_unique_roots (hamming_ball_subset R n k d hk hnk)) + E_seq R := by rw [h_ident]
      _ = sum_unique_roots (hamming_ball_subset R n k d hk hnk) * (n - k) + (sum_unique_roots (hamming_ball_subset R n k d hk hnk) + E_seq R) := by omega
      _ = sum_unique_roots (hamming_ball_subset R n k d hk hnk) * (n - k) + R * k := by rw [h_roots]
      _ = (R * k - E_seq R) * (n - k) + R * k := by rw [h_sub]
  omega

/-- PHASE 3: The Cross-Collision Count.
    Cross-collisions happen when an external neighbor is reachable
    via multiple dimensions. In the Hamming Ball, this corresponds exactly to
    swapping two active symbols, yielding C_constant R - E_seq R overlaps.

    This counts external multiplicity excess in the Hamming Ball. It is not an
    induced 4-cycle count, and no Kruskal--Katona equivalence is asserted; the
    closed form is proved directly in CrossTop. -/
def HBCrossCollisions (R n k d : ℕ) (hk : d ≤ k) (hnk : k + d ≤ n) : Prop :=
  cross_collisions (hamming_ball_subset R n k d hk hnk) + E_seq R = C_constant R

/-- THE AXIOM KILLER: We formally prove the Hamming Ball evaluation
    by composing the double-counting identity with Phase 1 and Phase 2. -/
lemma hamming_ball_eval {R n k d : ℕ} (hk : d ≤ k) (hnk : k + d ≤ n)
    (hd : d = bit_length (R - 1))
    (h_cross : HBCrossCollisions R n k d hk hnk) :
    external_neighbors (hamming_ball_subset R n k d hk hnk) =
      (R * k - E_seq R) * (n - k) - C_constant R := by
  unfold HBCrossCollisions at h_cross
  have h_total := hb_total_coord_edges hk hnk hd
  have h_le := external_neighbors_le_total_coord (hamming_ball_subset R n k d hk hnk)
  have h_decomp := external_neighbors_decomp _ h_le
  omega

lemma exists_optimal_embedding (R n k : ℕ) (h_cond : can_embed_hypercube R n k)
    (h_cross : ∀ (d : ℕ) (hk : d ≤ k) (hnk : k + d ≤ n)
      (_hd : d = bit_length (R - 1)), HBCrossCollisions R n k d hk hnk) :
    ∃ V' : Finset (ArrVertex n k), V'.card = R ∧
      external_neighbors V' = (R * k - E_seq R) * (n - k) - C_constant R := by
  obtain ⟨h_nk, h_k⟩ := h_cond
  let d := bit_length (R - 1)
  have hk : d ≤ k := h_k
  have hnk : k + d ≤ n := by omega
  refine ⟨hamming_ball_subset R n k d hk hnk, ?_, hamming_ball_eval hk hnk rfl (h_cross d hk hnk rfl)⟩
  exact hamming_ball_card hk hnk rfl


/-!
## The Capstone

**Naming note:** despite the file name, nothing below proves anything about
the graph's actual extraconnectivity metric κ_g (minimum vertex-cut sizes,
or the number/size of resulting components). Both theorems in this section
conclude a statement about `external_neighbors V'` only — the external
vertex-boundary of an R-element subset — which is the *boundary-to-
extraconnectivity reduction*'s input, not its output. That reduction
(showing deleting a minimum-boundary set's boundary leaves every remaining
component with at least R vertices, and that every minimum (R-1)-extra cut
reduces to this) is open and is not addressed anywhere in this file; see
`paper/sections/08_conclusion.tex` and the remark after Proposition
`prop:restricted_lower_bound` in `paper/sections/04_defect_framework.tex`. Treat
"extraconnectivity" in these names as legacy/aspirational, not descriptive.
-/

/--
  The Arrangement Graph Boundary-Minimum Theorem.
  By squeezing the lower bound (via bridge lemmas) against the existence
  of a constructive witness (the Hamming ball), we establish the
  **conditional** boundary profile of A(n,k) within the embeddable range.
  The embedding condition makes the Hamming-ball witness available, but does
  not prove a universal lower bound: that remains an explicit per-instance
  premise, which is not established in general. This is a statement about
  `external_neighbors`, not extraconnectivity itself (see the naming note above).
-/
theorem arrangement_boundary_minimum_of_cross_and_lower_bound_premise
    (R n k : ℕ) (h_cond : can_embed_hypercube R n k)
    (h_lower : can_embed_hypercube R n k →
      ∀ (V' : Finset (ArrVertex n k)), V'.card = R → k ≤ n →
        external_neighbors V' ≥ (R * k - E_seq R) * (n - k) - C_constant R)
    (h_cross : ∀ (d : ℕ) (hk : d ≤ k) (hnk : k + d ≤ n)
      (_hd : d = bit_length (R - 1)), HBCrossCollisions R n k d hk hnk) :
    (∃ V' : Finset (ArrVertex n k), V'.card = R ∧ external_neighbors V' = (R * k - E_seq R) * (n - k) - C_constant R) ∧
    (∀ V' : Finset (ArrVertex n k), V'.card = R → external_neighbors V' ≥ (R * k - E_seq R) * (n - k) - C_constant R) := by
  have hnk : k ≤ n := by obtain ⟨h1, _⟩ := h_cond; omega
  exact ⟨exists_optimal_embedding R n k h_cond h_cross, fun V' hR => h_lower h_cond V' hR hnk⟩

/--
  CONDITIONAL GROWTH-STRATEGY COROLLARY.

  Under the supplied per-instance lower-bound premise, this
  composition returns the conditional boundary profile and Hamming-ball
  witness. It does not establish an unconditional growth strategy or exclude
  competing cliques, paths, Stars, or other topologies.
-/
theorem globally_optimal_growth_strategy_of_cross_and_lower_bound_premise
    (n k R : ℕ) (h_cond : can_embed_hypercube R n k)
    (h_lower : can_embed_hypercube R n k →
      ∀ (V' : Finset (ArrVertex n k)), V'.card = R → k ≤ n →
        external_neighbors V' ≥ (R * k - E_seq R) * (n - k) - C_constant R)
    (h_cross : ∀ (d : ℕ) (hk : d ≤ k) (hnk : k + d ≤ n)
      (_hd : d = bit_length (R - 1)), HBCrossCollisions R n k d hk hnk) :
    (∀ V' : Finset (ArrVertex n k), V'.card = R → external_neighbors V' ≥ (R * k - E_seq R) * (n - k) - C_constant R) ∧
    (∃ V' : Finset (ArrVertex n k), V'.card = R ∧ external_neighbors V' = (R * k - E_seq R) * (n - k) - C_constant R) :=
  let ⟨h_exists, h_univ⟩ :=
    arrangement_boundary_minimum_of_cross_and_lower_bound_premise
      R n k h_cond h_lower h_cross
  ⟨h_univ, h_exists⟩

/-!
## Open Problems
-/

/--
  OPEN EQUALITY-CASE CONJECTURE (NOT USED BY THE CAPSTONE).

  `penalty_defect` (in `Arrangement/PenaltyExact.lean`) gives the *exact*,
  unconditional identity `|∂V₁| + (X₁+D₁) = |∂V₂| + (X₂+D₂) + ΔD·(n−k)` for any
  two same-size subsets, where `ΔD = D₂ − D₁` is the defect gap. This identity
  alone does NOT force a defect tie: for a fixed `(n,k)`, a topology with
  `ΔD > 0` (fewer internal edges than the Hamming Ball) can still match or beat
  its boundary, provided its cross-collision/defect offset
  `(X_sub + D_sub) − (X_opt + D_opt)` is at least `ΔD·(n-k)`. Since `X` and `D`
  are combinatorial constants fixed by the abstract topology alone (they do not
  grow with `(n-k)`, see paper eq:penalty-expansion), that offset is bounded
  while `ΔD·(n-k)` grows without bound, so this compensation can only work for
  finitely many `(n-k)`.

  What is forced, per the paper's Theorem `them:penalty`, is the asymptotic
  reading: every topology with `ΔD > 0` has a topology-dependent threshold
  `(n-k)_0` beyond which it strictly LOSES (a genuine inequality, not a tie).
  Consequently `ΔD = 0` (i.e. matching `E_seq(R)`) is necessary only for a
  topology to remain tied with the Hamming Ball for ALL sufficiently large
  `(n-k)` — it is not a consequence of `penalty_defect` for an individual,
  fixed `(n,k)`. The discussion above is asymptotic; the uniqueness
  conjecture below remains a stronger, pointwise statement for each fixed
  `(R,n,k)`.

  However, the exact boundary formula is `|N(V')| = U*(n-k) - (X(V') + D(V'))`. If two graphs
  tie in unique roots `U`, the one that maximizes cross-collisions `X(V')` wins.

  Any uniqueness or tie-breaking claim requires a separate extremal theorem;
  it does not follow from the penalty identity or from Kruskal--Katona alone.

  The blanket uniqueness statement is not established and is false for the
  defect-maximization problem: a three-vertex triangle in one arrangement line
  has the same defect as the three-vertex Boolean initial segment but is not
  isomorphic to that path-shaped segment. Any boundary-minimizer equality
  theorem needs additional hypotheses and a separate classification.
-/
def uniqueness_conjecture (R n k : ℕ) : Prop :=
  ∀ (V₁ V₂ : Finset (ArrVertex n k)),
    V₁.card = R → V₂.card = R →
    external_neighbors V₁ = (R * k - E_seq R) * (n - k) - C_constant R →
    external_neighbors V₂ = (R * k - E_seq R) * (n - k) - C_constant R →
    ∃ (σ : Fin n → Fin n) (hσ : Function.Bijective σ)
      (τ : Fin k → Fin k) (hτ : Function.Bijective τ),
      V₂ = V₁.image (fun v =>
        ⟨σ ∘ v.val ∘ τ, (hσ.injective.comp v.prop).comp hτ.injective⟩)

/--
  A vertex set V' is connected if every pair of vertices in V' is linked
  by a path of adjacent vertices all within V'.
-/
def is_connected_subgraph (V' : Finset (ArrVertex n k)) : Prop :=
  ∀ u ∈ V', ∀ v ∈ V',
    Relation.ReflTransGen (fun x y => arr_adjacent x y ∧ x ∈ V' ∧ y ∈ V') u v

/--
  CONDITIONAL CONNECTED ISOPERIMETRIC SANDWICH

  The lower side is conditional on a per-instance lower-bound premise. The proposed sparse
  upper side is retained only as a testable conjecture and is not used by the
  capstone.

  HALF 1: CONDITIONAL.
  The lower bound follows only from the supplied premise for this instance;
  the Hamming Ball does not universally bound
  all subsets.
-/
theorem sandwich_lower_bound_conditional (R n k : ℕ) (h_embed : can_embed_hypercube R n k)
    (V' : Finset (ArrVertex n k)) (hR : V'.card = R) (_hConn : is_connected_subgraph V')
    (h_lower : can_embed_hypercube R n k →
      ∀ (W : Finset (ArrVertex n k)), W.card = R → k ≤ n →
        external_neighbors W ≥ (R * k - E_seq R) * (n - k) - C_constant R) :
    (R * k - E_seq R) * (n - k) - C_constant R ≤ external_neighbors V' := by
  have hnk : k ≤ n := by obtain ⟨h1, _⟩ := h_embed; omega
  exact h_lower h_embed V' hR hnk

/--
  HALF 2: REFUTED AS STATED.
  The path on four vertices in A(6,3) has boundary 22, while this proposed
  right-hand side is 21. The definition is retained only as a historical
  conjecture interface and must not be cited as a bound.
-/
def sandwich_upper_bound_conjecture (R n k : ℕ) : Prop :=
  ∀ V' : Finset (ArrVertex n k),
    V'.card = R → is_connected_subgraph V' →
    external_neighbors V' ≤ (R * k - (R - 1)) * (n - k) - (R * (R - 1)) / 2

/--
  TODO(review): this conjecture currently depends on the fracture-gap reading
  flagged in review; keep it marked as tentative until the statement is
  rechecked against counterexamples.

  CONJECTURE 3: The Hypercube Fracture Gap.

  As encoded below, this conjecture quantifies over every connected
  R=2^d subset of A(n,k); it has no triangle-free or separately specified
  shape-class hypothesis. The paper-level fracture theorem is stronger and
  applies to all subsets, but has not yet been formalized here.
  Specifically for R=8 (d=3), the gap between optimal (E=12) and the next connected
  topology (E=10) is 2, making E=11 mathematically impossible.
-/
def hypercube_fracture_gap_conjecture (n k d : ℕ) : Prop :=
  let R := 2^d
  let E_opt := d * 2^(d-1)
  ∀ V' : Finset (ArrVertex n k),
    V'.card = R → is_connected_subgraph V' →
    (R * k - sum_unique_roots V') < E_opt →
    (R * k - sum_unique_roots V') ≤ E_opt - d + 1

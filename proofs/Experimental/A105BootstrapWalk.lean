import Experimental.A105ProfileClosureResearch
import Arrangement.SliceEnvelopeResearch
import Experimental.SliceCascade

/-!
# Bootstrap of the `A(10,5)` profile window: `[26,60]` shrinks to `[26,32]`

Three rungs of plain slice recursion, each `A(N,K) → A(N+1,K+1)` with
`N+1-K = 6`: `Φ_{8,3}(27..60) ≥ 45`, then `Φ_{9,4}(27..60) ≥ 170`, then
`Φ_{10,5}(33..60) ≥ 298`.  `walk` visits non-increasing slice shapes and prunes
a prefix once `Σ φ` alone reaches the target; only the remaining shapes need the
full bound.  Planning tools: `src/a105_bootstrap_plan.cpp`,
`scripts/a105_walk_count.py`.  Plain recursion cannot close `26..30`.
-/

namespace Arrangement.Bootstrap
open Arrangement Finset

/-- `60 · min_{1 ≤ x ≤ c} φ x / x`, rounded down. -/
def slope (φ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 60 * φ 1
  | c + 2 => min (slope φ (c + 1)) (60 * φ (c + 2) / (c + 2))

lemma slope_le (φ : ℕ → ℕ) : ∀ c x, 1 ≤ x → x ≤ c → slope φ c * x ≤ 60 * φ x := by
  intro c
  induction c with
  | zero => intro x h1 h2; omega
  | succ c ih =>
    intro x h1 h2
    cases c with
    | zero =>
      obtain rfl : x = 1 := by omega
      simp [slope]
    | succ c =>
      rw [slope]
      rcases Nat.lt_or_ge x (c + 2) with h | h
      · exact (Nat.mul_le_mul_right x (min_le_left _ _)).trans (ih x h1 (by omega))
      · obtain rfl : x = c + 2 := by omega
        exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)

/-- The full test for one shape `l` (positive parts, largest first). -/
def leafOK (N K R T : ℕ) (φ : ℕ → ℕ) (l : List ℕ) : Bool :=
  decide (T ≤ (l.map φ).sum + (N + 1 - K - l.length) * l.headD 0) ||
  (List.range (R + 1 - l.headD 0)).all fun i =>
    decide (T ≤ plainBoundListFull N K R (l.headD 0 + i)
      (l ++ List.replicate (N + 1 - l.length) 0) φ)

/-- Walk all shapes, pruning a prefix once every completion reaches `T`. -/
def walk (N K R T : ℕ) (φ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | slots, rem, cap, acc, pre =>
    if rem = 0 then leafOK N K R T φ pre.reverse else
    match slots with
    | 0 => true
    | s + 1 =>
      decide (60 * T ≤ 60 * acc + rem * slope φ (min cap rem)) ||
      (List.range (min cap rem)).all fun i =>
        walk N K R T φ s (rem - (i + 1)) (i + 1) (acc + φ (i + 1)) ((i + 1) :: pre)

lemma sum_slope (φ : ℕ → ℕ) (c : ℕ) (t : List ℕ) (ht : ∀ x ∈ t, 1 ≤ x ∧ x ≤ c) :
    slope φ c * t.sum ≤ 60 * (t.map φ).sum := by
  induction t with
  | nil => simp
  | cons a t ih =>
    have ha := ht a (by simp)
    have h1 := slope_le φ c a ha.1 ha.2
    have h2 := ih fun x hx => ht x (by simp [hx])
    simp only [List.sum_cons, List.map_cons, Nat.mul_add]
    omega

lemma walk_sound (N K R T : ℕ) (φ : ℕ → ℕ) : ∀ (t : List ℕ) (slots cap acc : ℕ)
    (pre : List ℕ), walk N K R T φ slots t.sum cap acc pre = true →
    t.length ≤ slots → t.Pairwise (· ≥ ·) → (∀ x ∈ t, 1 ≤ x ∧ x ≤ cap) →
    acc = (pre.map φ).sum → leafOK N K R T φ (pre.reverse ++ t) = true := by
  intro t
  induction t with
  | nil =>
    intro slots cap acc pre h _ _ _ _
    rw [walk.eq_def] at h
    simpa using h
  | cons a t ih =>
    intro slots cap acc pre h hlen hpw hmem hacc
    have ha := hmem a (by simp)
    have h0 : (a :: t).sum ≠ 0 := by simp; omega
    cases slots with
    | zero => simp at hlen
    | succ s =>
      rw [walk.eq_def] at h
      simp only [h0, ite_false, Bool.or_eq_true] at h
      have hcap : ∀ x ∈ a :: t, 1 ≤ x ∧ x ≤ min cap (a :: t).sum := fun x hx =>
        ⟨(hmem x hx).1, le_min (hmem x hx).2 (List.le_sum_of_mem hx)⟩
      rcases h with h | h
      · have h1 := of_decide_eq_true h
        have h2 := sum_slope φ _ _ hcap
        rw [Nat.mul_comm] at h2
        have h3 : T ≤ ((pre.reverse ++ a :: t).map φ).sum := by
          rw [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, ← hacc]
          omega
        unfold leafOK
        rw [Bool.or_eq_true]
        exact Or.inl (decide_eq_true (h3.trans (Nat.le_add_right _ _)))
      · have hai : a - 1 ∈ List.range (min cap (a :: t).sum) := by
          have := (hcap a (by simp)).2
          rw [List.mem_range]; omega
        have h1 := List.all_eq_true.mp h _ hai
        rw [show a - 1 + 1 = a by omega,
          show (a :: t).sum - a = t.sum by simp] at h1
        have h2 := ih s a (acc + φ a) (a :: pre) h1 (by simpa using hlen)
          (List.pairwise_cons.mp hpw).2
          (fun x hx => ⟨(hmem x (by simp [hx])).1, (List.pairwise_cons.mp hpw).1 x hx⟩)
          (by simp [hacc, Nat.add_comm])
        simpa using h2

lemma sum_filter_ne_zero (f : ℕ → ℕ) (hf : f 0 = 0) (t : List ℕ) :
    ((t.filter fun x => x ≠ 0).map f).sum = (t.map f).sum := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    rw [List.filter_cons]
    by_cases hx : x = 0 <;> simp [hx, hf, ← ih]

/-- One rung `A(N,K) → A(N+1,K+1)` at volume `R`. -/
def rung (N K R T : ℕ) (φ : ℕ → ℕ) : Bool := walk N K R T φ (N + 1) R R 0 []

theorem rung_sound {N K R T : ℕ} (hK : K ≤ N + 1) (φ : ℕ → ℕ)
    (hφ : ∀ a, 0 < a → φ a ≤ boundary_profile a N K) (hR : 0 < R)
    (h : rung N K R T φ = true)
    (S : Finset (ArrVertex (N + 1) (K + 1))) (hS : S.card = R) :
    T ≤ external_neighbors S := by
  set a : Fin (N + 1) → ℕ := fun s => (sliceAt S s).card with ha
  set P := (projectionPool S).card with hP
  refine le_trans ?_ (plainBound_le_external_neighbors S hS hP φ hφ)
  have hsum : R = ∑ s, a s := by rw [← hS]; exact (sum_card_sliceAt S).symm
  set full := sortedSliceList N a with hfull
  set l := full.filter (fun x => x ≠ 0) with hl
  have hperm := sortedSliceList_perm N a
  have hlsum : l.sum = R := by
    have : l.sum = full.sum := by
      simpa [hl] using sum_filter_ne_zero id rfl full
    rw [this, hfull]; exact sortedSliceList_sum N R a hsum.symm
  have hlen : l.length ≤ N + 1 :=
    (List.length_filter_le _ _).trans (sortedSliceList_length N a).le
  have hmem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ R := by
    intro x hx
    have h1 := List.le_sum_of_mem hx
    have h2 : x ≠ 0 := by simpa using (List.mem_filter.mp hx).2
    omega
  have hpw : l.Pairwise (· ≥ ·) := (sortedSliceList_pairwise N a).filter _
  have hpad : (l ++ List.replicate (N + 1 - l.length) 0).Perm (List.ofFn a) := by
    refine List.Perm.trans ?_ hperm
    have h1 := List.filter_append_perm (fun x => x ≠ 0) full
    refine List.Perm.trans ?_ h1
    refine List.Perm.append_left _ ?_
    have h2 : full.filter (fun x => !decide (x ≠ 0)) =
        List.replicate (N + 1 - l.length) 0 := by
      refine List.eq_replicate_iff.mpr ⟨?_, fun x hx => by simpa using (List.mem_filter.mp hx).2⟩
      have h3 := h1.length_eq
      rw [List.length_append, ← hl] at h3
      have h4 : full.length = N + 1 := sortedSliceList_length N a
      omega
    rw [h2]
  have hbound : plainBound N K R P a φ =
      plainBoundListFull N K R P (l ++ List.replicate (N + 1 - l.length) 0) φ := by
    rw [plainBound_eq_listFull]; exact (plainBoundListFull_perm N K R P φ hpad).symm
  have hleP : ∀ s, a s ≤ P := fun s => Finset.card_le_card (sliceAt_subset_pool S s)
  have hPR : P ≤ R := by
    rw [hP, ← hS]; exact Finset.card_image_le
  have hne : l ≠ [] := by
    intro h0; rw [h0] at hlsum; simp at hlsum; omega
  have hhead : l.headD 0 ∈ l := by
    cases hc : l with
    | nil => exact absurd hc hne
    | cons x t => simp
  have hheadP : l.headD 0 ≤ P := by
    have h1 : l.headD 0 ∈ full := (List.mem_filter.mp hhead).1
    have h2 := hperm.mem_iff.mp h1
    obtain ⟨s, hs⟩ := List.mem_ofFn.mp h2
    rw [← hs]; exact hleP s
  have hleaf := walk_sound N K R T φ l (N + 1) R 0 [] (by rw [hlsum]; exact h) hlen hpw hmem
    (by simp)
  simp only [List.reverse_nil, List.nil_append] at hleaf
  unfold leafOK at hleaf
  rw [Bool.or_eq_true] at hleaf
  rcases hleaf with hc | hc
  · have h1 := of_decide_eq_true hc
    have h2 := plainBound_ge_max_occupied_and_pool hK R P a φ hsum
    have hocc : ∑ s ∈ occupiedSlices a, φ (a s) = (l.map φ).sum := by
      have h3 : (l.map φ).sum =
          ((List.ofFn a).map (fun x => if x = 0 then 0 else φ x)).sum := by
        rw [← (hperm.map _).sum_eq, ← hfull, hl,
          ← sum_filter_ne_zero (fun x => if x = 0 then 0 else φ x) rfl full]
        refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
        have : x ≠ 0 := by simpa using (List.mem_filter.mp hx).2
        simp [this]
      rw [h3, List.map_ofFn, List.sum_ofFn, occupiedSlices, Finset.sum_filter]
      exact Finset.sum_congr rfl fun s _ => by simp [Function.comp, ite_not]
    have hcard : (occupiedSlices a).card = l.length := by
      have h3 : l.length = ((List.ofFn a).filter (fun x => x ≠ 0)).length :=
        (hperm.filter _).length_eq
      have h4 : ∀ (m : ℕ) (b : Fin m → ℕ),
          ((List.ofFn b).filter (fun x => x ≠ 0)).length =
            (univ.filter fun s => b s ≠ 0).card := by
        intro m
        induction m with
        | zero => intro b; simp
        | succ m ih =>
          intro b
          rw [List.ofFn_succ, Fin.card_filter_univ_succ, List.filter_cons]
          by_cases h0 : b 0 = 0 <;> simp [h0] <;> simpa using ih (fun i => b i.succ)
      rw [h3, h4]; rfl
    have hfew : T ≤ (l.map φ).sum + (N + 1 - K - l.length) * P :=
      h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hheadP) _)
    rcases le_or_gt l.length (N + 1 - K) with hm | hm
    · have h5 := le_trans (le_max_right _ _) h2
      have h6 : (l.map φ).sum ≤ ∑ s ∈ occupiedSlices a, max (φ (a s)) (P - a s) := by
        rw [← hocc]; exact Finset.sum_le_sum fun s _ => le_max_left _ _
      rw [hcard] at h5
      have h7 : ((((N + 1 : ℕ) : ℤ) - (K : ℤ) - (l.length : ℤ)) * (P : ℤ)) =
          (((N + 1 - K - l.length) * P : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_sub hK]
      rw [h7] at h5
      have h8 : (N + 1 - K - l.length) * P +
          ∑ s ∈ occupiedSlices a, max (φ (a s)) (P - a s) ≤ plainBound N K R P a φ := by
        exact_mod_cast h5
      exact hfew.trans ((Nat.add_le_add_right h6 _).trans ((Nat.add_comm _ _).le.trans h8))
    · have h5 := le_trans (le_max_left _ _) h2
      rw [hocc] at h5
      rw [Nat.sub_eq_zero_of_le hm.le, Nat.zero_mul, Nat.add_zero] at h1
      have h8 : (l.map φ).sum ≤ plainBound N K R P a φ := by exact_mod_cast h5
      exact h1.trans h8
  · have hi : P - l.headD 0 ∈ List.range (R + 1 - l.headD 0) := by
      rw [List.mem_range]; omega
    have h1 := of_decide_eq_true (List.all_eq_true.mp hc _ hi)
    rw [show l.headD 0 + (P - l.headD 0) = P by omega, ← hbound] at h1
    exact h1

/-! ## The three rungs -/

lemma profile_ge {N K R T : ℕ} (hex : ∃ V : Finset (ArrVertex N K), V.card = R)
    (h : ∀ S : Finset (ArrVertex N K), S.card = R → T ≤ external_neighbors S) :
    T ≤ boundary_profile R N K := by
  obtain ⟨S, hS, hprof⟩ := boundary_profile_attained hex
  rw [← hprof]; exact h S hS

def low83 (x : ℕ) : ℕ := if x ≤ 26 then phi83better x else if x ≤ 60 then 45 else 0
def low94 (x : ℕ) : ℕ := if x ≤ 26 then phi94ext x else if x ≤ 60 then 170 else 0

lemma check83 : (List.range 34).all (fun i => rung 7 2 (27 + i) 45 phi72) = true := by
  decide +kernel
lemma check94 : (List.range 34).all (fun i => rung 8 3 (27 + i) 170 low83) = true := by
  decide +kernel
lemma check105 : (List.range 28).all (fun i => rung 9 4 (33 + i) 298 low94) = true := by
  decide +kernel

lemma exists_vertices (n k R : ℕ) (_hk : k ≤ n) (h : R ≤ n.descFactorial k) :
    ∃ V : Finset (ArrVertex n k), V.card = R := by
  refine exists_card_arrVertex_of_le ?_
  have : Fintype.card (ArrVertex n k) = n.descFactorial k := by
    have h1 : Fintype.card (ArrVertex n k) = Fintype.card (Fin k ↪ Fin n) :=
      Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
    rw [h1, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  omega

lemma low83_sound : ∀ a, 0 < a → low83 a ≤ boundary_profile a 8 3 := by
  intro a ha
  unfold low83
  split_ifs with h1 h2
  · exact phi83better_sound a ha
  · refine profile_ge (exists_vertices 8 3 a (by omega)
      (le_trans h2 (by decide))) fun S hS => ?_
    have h3 := List.all_eq_true.mp check83 (a - 27) (List.mem_range.mpr (by omega))
    rw [show 27 + (a - 27) = a by omega] at h3
    exact rung_sound (by omega) phi72 phi72_sound ha h3 S hS
  · exact Nat.zero_le _

lemma low94_sound : ∀ a, 0 < a → low94 a ≤ boundary_profile a 9 4 := by
  intro a ha
  unfold low94
  split_ifs with h1 h2
  · exact phi94ext_sound a ha
  · refine profile_ge (exists_vertices 9 4 a (by omega)
      (le_trans h2 (by decide))) fun S hS => ?_
    have h3 := List.all_eq_true.mp check94 (a - 27) (List.mem_range.mpr (by omega))
    rw [show 27 + (a - 27) = a by omega] at h3
    exact rung_sound (by omega) low83 low83_sound ha h3 S hS
  · exact Nat.zero_le _

/-- `Φ_{10,5}(r) ≥ 298` for `33 ≤ r ≤ 60`. -/
theorem profile_105_window {r : ℕ} (h1 : 33 ≤ r) (h2 : r ≤ 60) :
    298 ≤ boundary_profile r 10 5 := by
  refine profile_ge (exists_vertices 10 5 r (by omega)
    (le_trans h2 (by decide))) fun S hS => ?_
  have h3 := List.all_eq_true.mp check105 (r - 33) (List.mem_range.mpr (by omega))
  rw [show 33 + (r - 33) = r by omega] at h3
  exact rung_sound (by omega) low94 low94_sound (by omega) h3 S hS

/-- The `A(10,5)` lower bound now needs only the window `[26,32]`. -/
theorem kappa25_A105_ge_298_of_window_26_32
    (h : ∀ r : ℕ, 26 ≤ r → r ≤ 32 → 298 ≤ boundary_profile r 10 5) :
    (298 : ℕ∞) ≤ ExtraConnectivity.kappa 25 10 5 := by
  refine Arrangement.Cascade.kappa25_A105_ge_298_of_profile_window fun r h1 h2 => ?_
  rcases Nat.lt_or_ge r 33 with hr | hr
  · exact h r h1 (by omega)
  · exact profile_105_window hr h2

end Arrangement.Bootstrap

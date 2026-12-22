import Arrangement.LevRudnevThm24
import Arrangement.AllKRigidBound

/-!
# Tight partitions and the collision function `τ`

`tau K R` is defined along the cube-order chain like `sigma K R`: with `B` the largest closed box
not exceeding `R`, `N` the size of its next face and `x = R - B`,

* `tau K R = 0` if `x = 0`, and `tau K R = N - x + tau (K - 1) x` otherwise.

The Lev–Rudnev partition inequality is `σ_K(∑ L) ≤ a + ∑ σ_{K-1}(L_z)`, `a = max L`. The main result
`tau_tight` says that whenever a partition into positive parts attains equality,
`∑ (τ_{K-1}(L_z) + a - L_z) ≤ τ_K(∑ L)`.

Slicing a maximum-defect set gives such a partition, so its number of cross-collisions is at most
`τ_K(R)` (`rigid_cross_collisions_le_tau`). As `τ_K(R) < R` (`tau_lt`), the largest collision count
at maximum defect is smaller than `R` for all `K, R ≥ 1` (`collisionMax_top_lt`).
-/

namespace Arrangement

/-- Bound for the collisions of a maximum-defect set of `m` points in dimension `n`. -/
def tau : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, m =>
    if m - chainSize (n + 2) (chainIdx (n + 2) m) = 0 then 0 else
      fsz (n + 2) (chainIdx (n + 2) m) - (m - chainSize (n + 2) (chainIdx (n + 2) m))
        + tau (n + 1) (m - chainSize (n + 2) (chainIdx (n + 2) m))

lemma tau_one (m : ℕ) : tau 1 m = 0 := rfl

/-- `τ` vanishes at closed boxes. -/
lemma tau_closed {d t : ℕ} (hd : 1 ≤ d) (ht : d ≤ t) : tau d (chainSize d t) = 0 := by
  rcases d with _ | _ | n
  · omega
  · rfl
  · simp only [tau]
    rw [chainIdx_chain (by omega) ht]
    simp

/-- The recursion for `τ` inside a shell, including its upper end. -/
lemma tau_shell {n t x : ℕ} (ht : n + 2 ≤ t) (hx1 : 1 ≤ x) (hx : x ≤ fsz (n + 2) t) :
    tau (n + 2) (chainSize (n + 2) t + x) + x = fsz (n + 2) t + tau (n + 1) x := by
  have hs := chainSize_succ_eq (N := n + 2) (t := t) (by omega)
  rcases hx.lt_or_eq with hlt | heq
  · have hidx : chainIdx (n + 2) (chainSize (n + 2) t + x) = t :=
      chainIdx_eq (by omega) ht (Nat.le_add_right _ _) (by omega)
    simp only [tau]
    rw [hidx, Nat.add_sub_cancel_left, ite_eq_right (by omega)]
    omega
  · obtain ⟨t', ht', hc⟩ := fsz_closed (n := n) ht
    have h0 : tau (n + 1) x = 0 := by
      rw [heq, ← hc]; exact tau_closed (by omega) ht'
    have h1 : tau (n + 2) (chainSize (n + 2) t + x) = 0 := by
      rw [heq, ← hs]; exact tau_closed (by omega) (by omega)
    omega

lemma tau_ones {d : ℕ} (hd : 1 ≤ d) : tau d 1 = 0 := by
  have := tau_closed hd (le_refl d)
  rwa [chainSize_n (by omega)] at this

/-! ## Folding two parts against a closed box -/

/-- One transfer step, for `σ` and, in case of equality, for `τ`. -/
theorem transfer_step_tau {n : ℕ}
    (IH : ∀ l m1 m2 I t : ℕ, n + 1 ≤ t → chainSize (n + 1) t = I → 1 ≤ l → m1 ≤ I → m2 ≤ I →
      m1 + m2 = l + I → sigma (n + 1) l + sigma (n + 1) I = sigma (n + 1) m1 + sigma (n + 1) m2 →
      tau (n + 1) m1 + tau (n + 1) m2 ≤ tau (n + 1) l)
    {m1 m2 L w : ℕ} (hm1 : 2 ≤ m1) (h12 : m1 ≤ m2) (hw : n + 2 ≤ w)
    (hL : chainSize (n + 2) w = L) (hlt : m2 < L) :
    ∃ δ, 1 ≤ δ ∧ δ < m1 ∧ m2 + δ ≤ L ∧
      sigma (n + 2) (m1 - δ) + sigma (n + 2) (m2 + δ) ≤ sigma (n + 2) m1 + sigma (n + 2) m2 ∧
      (sigma (n + 2) (m1 - δ) + sigma (n + 2) (m2 + δ) = sigma (n + 2) m1 + sigma (n + 2) m2 →
        tau (n + 2) m1 + tau (n + 2) m2 ≤ tau (n + 2) (m1 - δ) + tau (n + 2) (m2 + δ)) := by
  have hN : 0 < n + 2 := by omega
  have H1 := (LR_all (n + 1) (by omega)).1
  have H2 := (LR_all (n + 1) (by omega)).2
  obtain ⟨hu, hB1, hB2⟩ := chainIdx_spec hN (by omega : 1 ≤ m2)
  obtain ⟨u, hu_def⟩ : ∃ u, chainIdx (n + 2) m2 = u := ⟨_, rfl⟩
  rw [hu_def] at hu hB1 hB2
  have hsucc := chainSize_succ_eq (N := n + 2) (t := u) hN
  have hK : chainSize (n + 2) (u + 1) ≤ L := by
    rcases le_or_gt (u + 1) w with h | h
    · rw [← hL]; exact chainSize_le_of_le hN (by omega) h
    · have : chainSize (n + 2) w ≤ chainSize (n + 2) u := chainSize_le_of_le hN hw (by omega)
      omega
  obtain ⟨ht1, hc1, hc2⟩ := chainIdx_spec hN (by omega : 1 ≤ m1 - 1)
  obtain ⟨t1, ht1_def⟩ : ∃ t1, chainIdx (n + 2) (m1 - 1) = t1 := ⟨_, rfl⟩
  rw [ht1_def] at ht1 hc1 hc2
  have hsucc1 := chainSize_succ_eq (N := n + 2) (t := t1) hN
  have ht1u : t1 ≤ u := shell_idx_le hN hu (x := m1) (y := m2) (by omega) h12 hB2
  have hF1F : fsz (n + 2) t1 ≤ fsz (n + 2) u := fsz_mono' hN ht1u
  have shu : ∀ x, x ≤ fsz (n + 2) u → sigma (n + 2) (chainSize (n + 2) u + x) =
      sigma (n + 2) (chainSize (n + 2) u) + sigma (n + 1) x := fun x hx =>
    sigma_add_face (e := n + 2) (by omega) hu hx
  have sh1 : ∀ x, x ≤ fsz (n + 2) t1 → sigma (n + 2) (chainSize (n + 2) t1 + x) =
      sigma (n + 2) (chainSize (n + 2) t1) + sigma (n + 1) x := fun x hx =>
    sigma_add_face (e := n + 2) (by omega) ht1 hx
  have tu := fun x h1 h2 => tau_shell (n := n) (t := u) (x := x) hu h1 h2
  have t1' := fun x h1 h2 => tau_shell (n := n) (t := t1) (x := x) ht1 h1 h2
  have hBpos1 := chainSize_pos hN ht1
  have hu0 : tau (n + 2) (chainSize (n + 2) u) = 0 := tau_closed (by omega) hu
  have h10 : tau (n + 2) (chainSize (n + 2) t1) = 0 := tau_closed (by omega) ht1
  obtain ⟨t', ht', hct⟩ := fsz_closed (n := n) hu
  have huF : tau (n + 2) (chainSize (n + 2) u + fsz (n + 2) u) = 0 := by
    rw [← hsucc]; exact tau_closed (by omega) (by omega)
  obtain ⟨p, hp⟩ : ∃ p, m1 = chainSize (n + 2) t1 + p := ⟨m1 - chainSize (n + 2) t1, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, m2 = chainSize (n + 2) u + r := ⟨m2 - chainSize (n + 2) u, by omega⟩
  generalize chainSize (n + 2) t1 = B1 at *
  generalize chainSize (n + 2) u = Bu at *
  generalize fsz (n + 2) u = F at *
  generalize fsz (n + 2) t1 = F1 at *
  subst hp hr
  have e1 := sh1 p (by omega)
  have e2 := shu r (by omega)
  have g1 := t1' p (by omega) (by omega)
  by_cases hcase : p + r ≤ F
  · refine ⟨p, by omega, by omega, by omega, ?_⟩
    have e3 := shu (r + p) (by omega)
    rw [show B1 + p - p = B1 by omega, show Bu + r + p = Bu + (r + p) by ring]
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have g2 := tu p (by omega) (by omega)
      simp only [Nat.zero_add, Nat.add_zero] at *
      constructor
      · rw [sigma_zero] at e2; omega
      · intro _; omega
    · have := H2 r p hr0 (by omega)
      constructor
      · omega
      · intro h; omega
  · have hr0 : 1 ≤ r := by omega
    refine ⟨F - r, by omega, by omega, by omega, ?_⟩
    have e3 := shu F le_rfl
    have e4 := sh1 (p + r - F) (by omega)
    have key : sigma (n + 1) (p + r - F) + sigma (n + 1) F ≤
        sigma (n + 1) p + sigma (n + 1) r := by
      have := fold_two' (d := n + 1) (u := t') (x := p) (y := r) (I := F) (by omega) ht' hct
        (by omega) (by omega) (by omega)
      exact this
    rw [show B1 + p - (F - r) = B1 + (p + r - F) by omega, show Bu + r + (F - r) = Bu + F by omega]
    refine ⟨by omega, fun h => ?_⟩
    have g2 := tu r hr0 (by omega)
    have g3 := t1' (p + r - F) (by omega) (by omega)
    have := IH (p + r - F) p r F t' ht' hct (by omega) (by omega) (by omega) (by omega) (by omega)
    omega

/-- If folding `m1, m2` into a closed box `I` and the rest `l` does not change `σ`, it does not
decrease `τ`. -/
theorem tau_fold : ∀ d, 1 ≤ d → ∀ l m1 m2 I t : ℕ, d ≤ t → chainSize d t = I → 1 ≤ l →
    m1 ≤ I → m2 ≤ I → m1 + m2 = l + I →
    sigma d l + sigma d I = sigma d m1 + sigma d m2 → tau d m1 + tau d m2 ≤ tau d l := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => intro l m1 m2 I t _ _ _ _ _ _ _; simp [tau_one]
  | succ d hd ih =>
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    intro l m1 m2 I t ht hI hl
    change m1 ≤ I → m2 ≤ I → m1 + m2 = l + I →
      sigma (n + 2) l + sigma (n + 2) I = sigma (n + 2) m1 + sigma (n + 2) m2 →
      tau (n + 2) m1 + tau (n + 2) m2 ≤ tau (n + 2) l
    have H1 := (LR_all (n + 2) (by omega)).1
    have main : ∀ k m1 m2 : ℕ, I - m2 = k → m1 ≤ m2 → m2 ≤ I → m1 + m2 = l + I →
        sigma (n + 2) l + sigma (n + 2) I = sigma (n + 2) m1 + sigma (n + 2) m2 →
        tau (n + 2) m1 + tau (n + 2) m2 ≤ tau (n + 2) l := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro m1 m2 hk h12 h2 hsum hsig
        rcases h2.eq_or_lt with h | h
        · have h1 : m1 = l := by omega
          have : tau (n + 2) m2 = 0 := by rw [h, ← hI]; exact tau_closed (by omega) ht
          rw [h1]; omega
        · obtain ⟨δ, hδ1, hδ2, hδ3, hδ4, hδ5⟩ :=
            transfer_step_tau (n := n) ih (m1 := m1) (m2 := m2) (by omega) h12 ht hI h
          have h3 := H1 l I (m1 - δ) (m2 + δ) (by omega) (by omega) hδ3 (by omega) ⟨t, ht, hI⟩
          have h4 := ihk (I - (m2 + δ)) (by omega) (m1 - δ) (m2 + δ) rfl (by omega) hδ3 (by omega)
            (by omega)
          have h5 := hδ5 (by omega)
          omega
    intro h1 h2 hsum hsig
    rcases le_total m1 m2 with h | h
    · exact main _ m1 m2 rfl h h2 hsum hsig
    · have := main _ m2 m1 rfl h h1 (by omega) (by omega)
      omega

/-! ## Attaching one part -/

/-- Adding a slice of `y` points, not larger than the current face, to `R` points. -/
theorem attach {n u R y : ℕ} (hu : n + 2 ≤ u) (h1 : chainSize (n + 2) u ≤ R)
    (h2 : R < chainSize (n + 2) (u + 1)) (hy1 : 1 ≤ y) (hy : y ≤ fsz (n + 2) u) :
    sigma (n + 2) (R + y) ≤ sigma (n + 2) R + sigma (n + 1) y ∧
    (sigma (n + 2) (R + y) = sigma (n + 2) R + sigma (n + 1) y →
      tau (n + 2) R + tau (n + 1) y + fsz (n + 2) u ≤ tau (n + 2) (R + y) + y) := by
  have hN : 0 < n + 2 := by omega
  have hsucc := chainSize_succ_eq (N := n + 2) (t := u) hN
  have hmono := fsz_mono (N := n + 2) (t := u) hN
  have H2 := (LR_all (n + 1) (by omega)).2
  obtain ⟨x, rfl⟩ : ∃ x, R = chainSize (n + 2) u + x := ⟨R - chainSize (n + 2) u, by omega⟩
  have e1 := sigma_add_face (e := n + 2) (t := u) (x := x) (by omega) hu (by omega)
  have ef := sigma_add_face (e := n + 2) (t := u) (x := fsz (n + 2) u) (by omega) hu le_rfl
  simp only [show n + 2 - 1 = n + 1 by omega] at e1 ef
  by_cases hc : x + y ≤ fsz (n + 2) u
  · have e2 := sigma_add_face (e := n + 2) (t := u) (x := x + y) (by omega) hu hc
    simp only [show n + 2 - 1 = n + 1 by omega] at e2
    rw [show chainSize (n + 2) u + x + y = chainSize (n + 2) u + (x + y) by ring]
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · have g := tau_shell (n := n) (t := u) (x := y) hu hy1 hy
      have g0 : tau (n + 2) (chainSize (n + 2) u) = 0 := tau_closed (by omega) hu
      simp only [Nat.zero_add, Nat.add_zero] at *
      exact ⟨by omega, fun _ => by omega⟩
    · have := H2 x y hx hy1
      exact ⟨by omega, fun h => by omega⟩
  · obtain ⟨t', ht', hct⟩ := fsz_closed (n := n) hu
    have hx1 : 1 ≤ x := by omega
    have g1 := tau_shell (n := n) (t := u) (x := x) hu hx1 (by omega)
    have e3 := sigma_add_face (e := n + 2) (t := u + 1) (x := x + y - fsz (n + 2) u) (by omega)
      (by omega) (by omega)
    simp only [show n + 2 - 1 = n + 1 by omega] at e3
    have g3 := tau_shell (n := n) (t := u + 1) (x := x + y - fsz (n + 2) u) (by omega)
      (by omega) (by omega)
    rw [show chainSize (n + 2) (u + 1) + (x + y - fsz (n + 2) u) = chainSize (n + 2) u + x + y by
      omega] at e3 g3
    rw [hsucc] at e3
    have key := fold_two' (d := n + 1) (u := t') (x := x) (y := y) (by omega) ht' hct
      (by omega) (by omega) (by omega)
    refine ⟨by omega, fun h => ?_⟩
    have := tau_fold (n + 1) (by omega) (x + y - fsz (n + 2) u) x y _ t' ht' hct (by omega)
      (by omega) (by omega) (by omega) (by omega)
    omega

/-! ## The tight partition theorem -/

/-- Tight partitions in dimension `N`: `∑ (τ_{N-1}(z) + a - z) ≤ τ_N(∑ z)`. -/
def TauTight (N : ℕ) : Prop :=
  ∀ (a : ℕ) (L : List ℕ), a ∈ L → (∀ x ∈ L, 1 ≤ x ∧ x ≤ a) →
    sigma N L.sum = a + (L.map (sigma (N - 1))).sum →
    (L.map (tau (N - 1))).sum + L.length * a ≤ tau N L.sum + L.sum

lemma list_map_tau_one : ∀ L : List ℕ, (L.map (tau 1)).sum = 0 := by
  intro L; induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, List.sum_cons, tau_one, Nat.zero_add]; exact ih

lemma list_map_sigma_one : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → (L.map (sigma 1)).sum = L.length := by
  intro L; induction L with
  | nil => intro _; rfl
  | cons x L ih =>
    intro h
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.length_cons, h1, sigma_one_dim]
    rw [ite_eq_right (by omega)]; omega

theorem tauTight_two : TauTight 2 := by
  intro a L ha hL hs
  have hs1 := list_map_sigma_one L (fun x hx => (hL x hx).1)
  simp only [show 2 - 1 = 1 by rfl] at *
  rw [list_map_tau_one, Nat.zero_add]
  rw [hs1] at hs
  have hR : 1 ≤ L.sum := le_trans (hL a ha).1 (List.single_le_sum (by simp) a ha)
  generalize L.sum = R at *
  generalize L.length = b at *
  obtain ⟨hu, h1, h2⟩ := chainIdx_spec (n := 2) (by omega) hR
  generalize chainIdx 2 R = u at *
  obtain ⟨s, i, hi, rfl⟩ : ∃ s i, i < 2 ∧ u = 2 * s + i :=
    ⟨u / 2, u % 2, Nat.mod_lt _ (by omega), by omega⟩
  have hsz := chainSize_eq (n := 2) (s := s) (i := i) (by omega) hi
  have hf := fsz_eq (N := 2) (s := s) (i := i) (by omega) hi
  have hsucc := chainSize_succ_eq (N := 2) (t := 2 * s + i) (by omega)
  have hsg := sigma_closed (n := 2) (by omega) hu
  rw [bsig_eq (by omega) hi] at hsg
  obtain ⟨x, rfl⟩ : ∃ x, R = chainSize 2 (2 * s + i) + x :=
    ⟨R - chainSize 2 (2 * s + i), by omega⟩
  have e1 := sigma_add_face (e := 2) (t := 2 * s + i) (x := x) (by omega) hu (by omega)
  simp only [show 2 - 1 = 1 by rfl, sigma_one_dim] at e1
  rw [e1, hsg] at hs
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [Nat.add_zero, hsz]
    rcases hi' with rfl | rfl <;> simp [boxSigma] at hs ⊢ <;> nlinarith [sq_nonneg ((a : ℤ) - b),
      sq_nonneg ((a : ℤ) - s), Nat.zero_le (tau 2 (s ^ 2))]
  · have g := tau_shell (n := 0) (t := 2 * s + i) (x := x) hu hx
      (by have : x ≤ fsz 2 (2 * s + i) := by omega
          exact this)
    simp only [Nat.zero_add] at g
    rw [tau_one, hf] at g
    rw [ite_eq_right (by omega)] at hs
    rw [show tau 2 (chainSize 2 (2 * s + i) + x) + (chainSize 2 (2 * s + i) + x) =
      chainSize 2 (2 * s + i) + (tau 2 (chainSize 2 (2 * s + i) + x) + x) by ring, g, hsz]
    rcases hi' with rfl | rfl
    · simp [boxSigma] at hs ⊢
      have hab : a + b = 2 * s + 1 := by omega
      have : b * a ≤ s ^ 2 + s := by
        rcases le_total a s with h | h
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
          have : b = a + 2 * k + 1 := by omega
          subst this; nlinarith
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
          rcases k with _ | k
          · have : b = s + 1 := by omega
            subst this; nlinarith
          · have : s = b + k := by omega
            subst this; nlinarith [Nat.zero_le (k * k)]
      omega
    · simp [boxSigma] at hs ⊢
      have hab : a + b = 2 * s + 2 := by omega
      nlinarith [sq_nonneg ((a : ℤ) - b)]

/-! ### Evaluation near a stack of equal boxes -/

section Eval
variable {n s j : ℕ}

lemma stack_succ_idx (hj : j < n + 2) :
    (s + 1) * chainSize (n + 2) ((n + 2) * s + j) =
      chainSize (n + 3) ((n + 3) * s + (j + 1)) ∧
    fsz (n + 3) ((n + 3) * s + (j + 1)) = (s + 1) * fsz (n + 2) ((n + 2) * s + j) := by
  constructor
  · rw [chainSize_eq (by omega) hj, chainSize_eq (by omega) (by omega)]
    rw [show n + 3 - (j + 1) = n + 2 - j by omega]; ring
  · rw [fsz_eq (by omega) (by omega), fsz_eq (by omega) hj]
    rw [show n + 3 - 1 - (j + 1) = n + 2 - 1 - j by omega]; ring

lemma stack_idx (hj : j < n + 2) :
    s * chainSize (n + 2) ((n + 2) * s + j) = chainSize (n + 3) ((n + 3) * s + j) ∧
    fsz (n + 3) ((n + 3) * s + j) = chainSize (n + 2) ((n + 2) * s + j) := by
  constructor
  · rw [chainSize_eq (by omega) hj, chainSize_eq (by omega) (by omega)]
    obtain ⟨e, he⟩ : ∃ e, n + 2 - j = e + 1 := ⟨n + 1 - j, by omega⟩
    rw [show n + 3 - j = e + 2 by omega, he]; ring
  · rw [fsz_eq (by omega) (by omega), chainSize_eq (by omega) hj]
    rw [show n + 3 - 1 - j = n + 2 - j by omega]

/-- Admissible heights and remainders for the evaluation lemmas. -/
def Adm (n s j M D : ℕ) : Prop :=
  (M ≤ s ∧ D ≤ chainSize (n + 2) ((n + 2) * s + j)) ∨
  (M = s + 1 ∧ D ≤ (s + 1) * fsz (n + 2) ((n + 2) * s + j))

lemma sigma_stack_le (hj : j < n + 2) (hs : 1 ≤ s) {M D : ℕ} (hM : 1 ≤ M) (h : Adm n s j M D) :
    sigma (n + 3) (M * chainSize (n + 2) ((n + 2) * s + j) + D) ≤
      chainSize (n + 2) ((n + 2) * s + j) +
        M * sigma (n + 2) (chainSize (n + 2) ((n + 2) * s + j)) + sigma (n + 2) D := by
  rcases h with ⟨-, hD⟩ | ⟨rfl, hD⟩
  · have := T24_all (n + 3) (by omega) (chainSize (n + 2) ((n + 2) * s + j))
      (D :: List.replicate M (chainSize (n + 2) ((n + 2) * s + j)))
      (List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
      (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hD
        · rw [(List.mem_replicate.mp hx).2])
    simp only [List.sum_cons, List.map_cons, List.sum_replicate, List.map_replicate, smul_eq_mul,
      show n + 3 - 1 = n + 2 by omega] at this
    rw [Nat.add_comm (M * _) D]; omega
  · exact (eval_succ (d := n + 2) (by omega) hj hs D hD).le

/-- If a box `I = (s+1)^j s^(d-j)`, stacked `M` times, with a remainder `D`, is tight, then
`τ_{d+1}(M I + D) ≥ M f - D + τ_d(D)`, where `f = I / s`. -/
lemma tau_stack (hj : j < n + 2) (hs : 1 ≤ s)
    (hI : ∀ L : List ℕ, chainSize (n + 2) ((n + 2) * s + j) ∈ L →
      (∀ x ∈ L, 1 ≤ x ∧ x ≤ chainSize (n + 2) ((n + 2) * s + j)) →
      sigma (n + 3) L.sum = chainSize (n + 2) ((n + 2) * s + j) + (L.map (sigma (n + 2))).sum →
      (L.map (tau (n + 2))).sum + L.length * chainSize (n + 2) ((n + 2) * s + j) ≤
        tau (n + 3) L.sum + L.sum)
    {M D : ℕ} (hM : 1 ≤ M) (hD1 : 1 ≤ D) (h : Adm n s j M D)
    (heq : sigma (n + 3) (M * chainSize (n + 2) ((n + 2) * s + j) + D) =
      chainSize (n + 2) ((n + 2) * s + j) +
        M * sigma (n + 2) (chainSize (n + 2) ((n + 2) * s + j)) + sigma (n + 2) D) :
    tau (n + 2) D + M * fsz (n + 2) ((n + 2) * s + j) ≤
      tau (n + 3) (M * chainSize (n + 2) ((n + 2) * s + j) + D) + D := by
  have hIF := I_eq_sF (d := n + 2) (s := s) (j := j) (by omega) hj
  have hu : n + 2 ≤ (n + 2) * s + j := by nlinarith
  rcases h with ⟨hMs, hD⟩ | ⟨rfl, hD⟩
  · rcases hMs.lt_or_eq with hlt | rfl
    · have hI1 : 1 ≤ chainSize (n + 2) ((n + 2) * s + j) := chainSize_pos (by omega) hu
      have ht0 : tau (n + 2) (chainSize (n + 2) ((n + 2) * s + j)) = 0 := tau_closed (by omega) hu
      have hMf : M * fsz (n + 2) ((n + 2) * s + j) ≤ s * fsz (n + 2) ((n + 2) * s + j) :=
        Nat.mul_le_mul_right _ hMs
      generalize chainSize (n + 2) ((n + 2) * s + j) = I at *
      have := hI (D :: List.replicate M I)
        (List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
        (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨hD1, hD⟩
          · rw [(List.mem_replicate.mp hx).2]; exact ⟨hI1, le_rfl⟩)
        (by
          simp only [List.sum_cons, List.map_cons, List.sum_replicate, List.map_replicate,
            smul_eq_mul]
          rw [Nat.add_comm D, heq]; omega)
      simp only [List.sum_cons, List.map_cons, List.sum_replicate, List.map_replicate,
        smul_eq_mul, List.length_cons, List.length_replicate, ht0, Nat.mul_zero, Nat.add_zero,
        Nat.add_mul, Nat.one_mul] at this
      rw [Nat.add_comm D (M * I)] at this
      omega
    · obtain ⟨e1, e2⟩ := stack_idx (n := n) (s := M) (j := j) hj
      have := tau_shell (n := n + 1) (t := (n + 3) * M + j) (x := D) (by nlinarith) hD1
        (by rw [show n + 1 + 2 = n + 3 by omega, e2]; exact hD)
      simp only [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at this
      rw [← e1, e2] at this
      omega
  · obtain ⟨e1, e2⟩ := stack_succ_idx (n := n) (s := s) (j := j) hj
    have := tau_shell (n := n + 1) (t := (n + 3) * s + (j + 1)) (x := D) (by nlinarith) hD1
      (by rw [show n + 1 + 2 = n + 3 by omega, e2]; exact hD)
    simp only [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at this
    rw [← e1, e2] at this
    omega

end Eval

/-! ### Residues of the parts in the top shell -/

lemma tau_zero_right (d : ℕ) : tau d 0 = 0 := by
  rcases d with _ | _ | n <;> simp [tau]

lemma list_tau_residue {n u : ℕ} (hu : n + 2 ≤ u) :
    ∀ B : List ℕ, (∀ x ∈ B, chainSize (n + 2) u ≤ x ∧ x ≤ chainSize (n + 2) u + fsz (n + 2) u) →
    (B.map (tau (n + 2))).sum + (B.map (fun x => x - chainSize (n + 2) u)).sum =
      ((B.map (fun x => x - chainSize (n + 2) u)).map (tau (n + 1))).sum +
      ((B.map (fun x => x - chainSize (n + 2) u)).filter (fun x => decide (0 < x))).length *
        fsz (n + 2) u := by
  intro B
  induction B with
  | nil => simp
  | cons x B ih =>
    intro h
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨hx1, hx2⟩ := h x (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    rcases Nat.eq_zero_or_pos (x - chainSize (n + 2) u) with h0 | h0
    · have hx : x = chainSize (n + 2) u := by omega
      have ht : tau (n + 2) x = 0 := by rw [hx]; exact tau_closed (by omega) hu
      rw [h0, ht, tau_zero_right, List.filter_cons_of_neg (by simp)]
      omega
    · have g := tau_shell (n := n) (t := u) (x := x - chainSize (n + 2) u) hu h0 (by omega)
      rw [show chainSize (n + 2) u + (x - chainSize (n + 2) u) = x by omega] at g
      rw [List.filter_cons_of_pos (by simpa using h0), List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

lemma residue_bound {n u a : ℕ} (hT : TauTight (n + 2)) (hu : n + 2 ≤ u) (B : List ℕ)
    (ha : a ∈ B) (hIa : chainSize (n + 2) u < a) (haI : a ≤ chainSize (n + 2) u + fsz (n + 2) u)
    (hB : ∀ x ∈ B, chainSize (n + 2) u ≤ x ∧ x ≤ a)
    (heq : sigma (n + 2) (B.map (fun x => x - chainSize (n + 2) u)).sum =
      (a - chainSize (n + 2) u) +
        ((B.map (fun x => x - chainSize (n + 2) u)).map (sigma (n + 1))).sum) :
    (B.map (tau (n + 2))).sum + B.length * (a - chainSize (n + 2) u) ≤
      tau (n + 2) (B.map (fun x => x - chainSize (n + 2) u)).sum + B.length * fsz (n + 2) u := by
  have h1 := list_tau_residue (n := n) (u := u) hu B
    (fun x hx => ⟨(hB x hx).1, le_trans (hB x hx).2 haI⟩)
  have hlen : (B.map (fun x => x - chainSize (n + 2) u)).length = B.length := by simp
  have hmem : a - chainSize (n + 2) u ∈ B.map (fun x => x - chainSize (n + 2) u) :=
    List.mem_map.mpr ⟨a, ha, rfl⟩
  have hle : ∀ x ∈ B.map (fun x => x - chainSize (n + 2) u), x ≤ a - chainSize (n + 2) u := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    have := (hB b hb).2; omega
  generalize B.map (fun x => x - chainSize (n + 2) u) = Rs at *
  obtain ⟨f1, f2⟩ := list_filter_pos (sigma (n + 1)) (sigma_zero _) Rs
  obtain ⟨-, f3⟩ := list_filter_pos (tau (n + 1)) (tau_zero_right _) Rs
  have hfl := List.length_filter_le (fun x => decide (0 < x)) Rs
  have key := hT (a - chainSize (n + 2) u) (Rs.filter (fun x => decide (0 < x)))
    (by rw [List.mem_filter]; exact ⟨hmem, by simpa using hIa⟩)
    (by
      intro x hx
      rw [List.mem_filter] at hx
      exact ⟨by have := hx.2; simp at this; omega, hle x hx.1⟩)
    (by simp only [show n + 2 - 1 = n + 1 by omega]; rw [f1, f2]; exact heq)
  simp only [show n + 2 - 1 = n + 1 by omega] at key
  rw [f1, f3] at key
  rw [hlen] at hfl
  generalize (Rs.filter (fun x => decide (0 < x))).length = p at *
  obtain ⟨α, hα⟩ : ∃ α, a - chainSize (n + 2) u = α := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, fsz (n + 2) u = α + g := ⟨fsz (n + 2) u - α, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, B.length = p + c := ⟨B.length - p, by omega⟩
  rw [hα] at key ⊢
  rw [hg] at h1 ⊢
  rw [hc]
  have e1 : p * (α + g) = p * α + p * g := by ring
  have e2 : (p + c) * (α + g) = p * α + p * g + c * α + c * g := by ring
  have e3 : (p + c) * α = p * α + c * α := by ring
  rw [e1] at h1
  rw [e2, e3]
  have : 0 ≤ c * g := Nat.zero_le _
  omega

/-! ### The induction -/

lemma perm_split (I : ℕ) (L : List ℕ) :
    (L.filter (fun x => decide (x < I)) ++ L.filter (fun x => decide (I ≤ x))).Perm L := by
  have h := List.filter_append_perm (fun x => decide (x < I)) L
  have e : (fun x : ℕ => !decide (x < I)) = (fun x => decide (I ≤ x)) := by
    funext x
    by_cases hx : x < I
    · simp [hx]
    · simp [hx, not_lt.mp hx]
  rwa [e] at h

/-- The statement `TauTight` is invariant under permutations of the list. -/
lemma tight_of_perm {N a : ℕ} {L L' : List ℕ} (h : L'.Perm L)
    (H : (L'.map (tau (N - 1))).sum + L'.length * a ≤ tau N L'.sum + L'.sum) :
    (L.map (tau (N - 1))).sum + L.length * a ≤ tau N L.sum + L.sum := by
  rwa [h.sum_eq, h.length_eq, (h.map (tau (N - 1))).sum_eq] at H

section Main
variable {n s j a : ℕ}

/-- Short lists without a part below `I`. -/
lemma tight_short_nil (hT : TauTight (n + 2)) (hj : j < n + 2) (hs : 1 ≤ s)
    (hI : ∀ L : List ℕ, chainSize (n + 2) ((n + 2) * s + j) ∈ L →
      (∀ x ∈ L, 1 ≤ x ∧ x ≤ chainSize (n + 2) ((n + 2) * s + j)) →
      sigma (n + 3) L.sum = chainSize (n + 2) ((n + 2) * s + j) + (L.map (sigma (n + 2))).sum →
      (L.map (tau (n + 2))).sum + L.length * chainSize (n + 2) ((n + 2) * s + j) ≤
        tau (n + 3) L.sum + L.sum)
    (hIa : chainSize (n + 2) ((n + 2) * s + j) < a)
    (haI : a ≤ chainSize (n + 2) ((n + 2) * s + j) + fsz (n + 2) ((n + 2) * s + j))
    (B : List ℕ) (ha : a ∈ B) (hB : ∀ x ∈ B, chainSize (n + 2) ((n + 2) * s + j) ≤ x ∧ x ≤ a)
    (hlen : B.length ≤ s + 1)
    (heq : sigma (n + 3) B.sum = a + (B.map (sigma (n + 2))).sum) :
    (B.map (tau (n + 2))).sum + B.length * a ≤ tau (n + 3) B.sum + B.sum := by
  have hu : n + 2 ≤ (n + 2) * s + j := by nlinarith
  have hIF := I_eq_sF (d := n + 2) (s := s) (j := j) (by omega) hj
  have hsum := list_sum_split _ B (fun x hx => (hB x hx).1)
  have hsig := list_sigma_split (d := n + 2) (by omega) hu B
    (fun x hx => ⟨(hB x hx).1, le_trans (hB x hx).2 haI⟩)
  have hD : (B.map (fun x => x - chainSize (n + 2) ((n + 2) * s + j))).sum ≤
      B.length * fsz (n + 2) ((n + 2) * s + j) := by
    have := list_sum_le (fsz (n + 2) ((n + 2) * s + j))
      (B.map (fun x => x - chainSize (n + 2) ((n + 2) * s + j)))
      (by intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx; have := (hB b hb).2; omega)
    rwa [List.length_map] at this
  have hmem : a - chainSize (n + 2) ((n + 2) * s + j) ∈
      B.map (fun x => x - chainSize (n + 2) ((n + 2) * s + j)) := List.mem_map.mpr ⟨a, ha, rfl⟩
  have hD1 : a - chainSize (n + 2) ((n + 2) * s + j) ≤
      (B.map (fun x => x - chainSize (n + 2) ((n + 2) * s + j))).sum :=
    List.single_le_sum (by simp) _ hmem
  have hres := T24_all (n + 2) (by omega) _ _ hmem
    (by intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx; have := (hB b hb).2; omega)
  have hRB := residue_bound (a := a) hT hu B ha hIa haI hB
  simp only [show n + 2 - 1 = n + 1 by omega, List.map_map] at hres hsig hRB
  have hcomp : (sigma (n + 1) ∘ fun x => x - chainSize (n + 2) ((n + 2) * s + j)) =
      fun x => sigma (n + 1) (x - chainSize (n + 2) ((n + 2) * s + j)) := rfl
  rw [hcomp] at hres hRB
  have hM : 1 ≤ B.length := List.length_pos_of_mem ha
  generalize (B.map (fun x => x - chainSize (n + 2) ((n + 2) * s + j))).sum = D at *
  have hadm : Adm n s j B.length D := by
    rcases hlen.lt_or_eq with h | h
    · refine Or.inl ⟨by omega, ?_⟩
      rw [hIF]
      exact le_trans hD (Nat.mul_le_mul_right _ (by omega))
    · exact Or.inr ⟨h, by rw [← h]; exact hD⟩
  have hle := sigma_stack_le (n := n) hj hs hM hadm
  have hG := tau_stack (n := n) hj hs hI hM (by omega) hadm
  rw [hsum, hsig] at heq
  rw [hsum]
  have h1 := hRB (by omega)
  have h2 := hG (by omega)
  obtain ⟨α, hα⟩ : ∃ α, a = chainSize (n + 2) ((n + 2) * s + j) + α := ⟨_, (Nat.add_sub_cancel'
    hIa.le).symm⟩
  rw [hα, Nat.add_sub_cancel_left] at h1
  rw [hα, Nat.mul_add]
  omega

/-- Short lists with exactly one part `y` below `I`. -/
lemma tight_short_cons (hT : TauTight (n + 2)) (hj : j < n + 2) (hs : 1 ≤ s)
    (hI : ∀ L : List ℕ, chainSize (n + 2) ((n + 2) * s + j) ∈ L →
      (∀ x ∈ L, 1 ≤ x ∧ x ≤ chainSize (n + 2) ((n + 2) * s + j)) →
      sigma (n + 3) L.sum = chainSize (n + 2) ((n + 2) * s + j) + (L.map (sigma (n + 2))).sum →
      (L.map (tau (n + 2))).sum + L.length * chainSize (n + 2) ((n + 2) * s + j) ≤
        tau (n + 3) L.sum + L.sum)
    (hIa : chainSize (n + 2) ((n + 2) * s + j) < a)
    (haI : a ≤ chainSize (n + 2) ((n + 2) * s + j) + fsz (n + 2) ((n + 2) * s + j))
    (B : List ℕ) (ha : a ∈ B) (hB : ∀ x ∈ B, chainSize (n + 2) ((n + 2) * s + j) ≤ x ∧ x ≤ a)
    (hlen : B.length ≤ s) {y : ℕ} (hy1 : 1 ≤ y) (hy : y < chainSize (n + 2) ((n + 2) * s + j))
    (heq : sigma (n + 3) (y + B.sum) = a + (sigma (n + 2) y + (B.map (sigma (n + 2))).sum)) :
    tau (n + 2) y + (B.map (tau (n + 2))).sum + (B.length + 1) * a ≤
      tau (n + 3) (y + B.sum) + (y + B.sum) := by
  have hu : n + 2 ≤ (n + 2) * s + j := by nlinarith
  have hIF := I_eq_sF (d := n + 2) (s := s) (j := j) (by omega) hj
  have hsum := list_sum_split _ B (fun x hx => (hB x hx).1)
  have hsig := list_sigma_split (d := n + 2) (by omega) hu B
    (fun x hx => ⟨(hB x hx).1, le_trans (hB x hx).2 haI⟩)
  have hD : (B.map (fun x => x - chainSize (n + 2) ((n + 2) * s + j))).sum ≤
      B.length * fsz (n + 2) ((n + 2) * s + j) := by
    have := list_sum_le (fsz (n + 2) ((n + 2) * s + j))
      (B.map (fun x => x - chainSize (n + 2) ((n + 2) * s + j)))
      (by intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx; have := (hB b hb).2; omega)
    rwa [List.length_map] at this
  have hDI := le_trans hD (Nat.mul_le_mul_right _ hlen)
  rw [← hIF] at hDI
  have hmem : a - chainSize (n + 2) ((n + 2) * s + j) ∈
      B.map (fun x => x - chainSize (n + 2) ((n + 2) * s + j)) := List.mem_map.mpr ⟨a, ha, rfl⟩
  have hD1 : a - chainSize (n + 2) ((n + 2) * s + j) ≤
      (B.map (fun x => x - chainSize (n + 2) ((n + 2) * s + j))).sum :=
    List.single_le_sum (by simp) _ hmem
  have hres := T24_all (n + 2) (by omega) _ _ hmem
    (by intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx; have := (hB b hb).2; omega)
  have hRB := residue_bound (a := a) hT hu B ha hIa haI hB
  simp only [show n + 2 - 1 = n + 1 by omega, List.map_map] at hres hsig hRB
  have hcomp : (sigma (n + 1) ∘ fun x => x - chainSize (n + 2) ((n + 2) * s + j)) =
      fun x => sigma (n + 1) (x - chainSize (n + 2) ((n + 2) * s + j)) := rfl
  rw [hcomp] at hres hRB
  have hM : 1 ≤ B.length := List.length_pos_of_mem ha
  generalize (B.map (fun x => x - chainSize (n + 2) ((n + 2) * s + j))).sum = D at *
  rw [hsum, hsig] at heq
  rw [hsum]
  by_cases hc : D + y ≤ chainSize (n + 2) ((n + 2) * s + j)
  · exfalso
    have hle := sigma_stack_le (n := n) (M := B.length) (D := D + y) hj hs hM (Or.inl ⟨hlen, hc⟩)
    have hst := (LR_all (n + 2) (by omega)).2 D y (by omega) hy1
    rw [show y + (B.length * chainSize (n + 2) ((n + 2) * s + j) + D) =
      B.length * chainSize (n + 2) ((n + 2) * s + j) + (D + y) by ring] at heq
    omega
  · obtain ⟨w, hw⟩ : ∃ w, D + y = chainSize (n + 2) ((n + 2) * s + j) + w :=
      ⟨D + y - chainSize (n + 2) ((n + 2) * s + j), by omega⟩
    have hadm : Adm n s j (B.length + 1) w := by
      rcases hlen.lt_or_eq with h | h
      · exact Or.inl ⟨h, by omega⟩
      · refine Or.inr ⟨by omega, ?_⟩
        rw [Nat.add_mul, ← hIF]; omega
    have hle := sigma_stack_le (n := n) hj hs (by omega : 1 ≤ B.length + 1) hadm
    have hG := tau_stack (n := n) hj hs hI (by omega : 1 ≤ B.length + 1) (by omega) hadm
    have hf := fold_two' (d := n + 2) (x := D) (y := y) (by omega) hu rfl hDI hy.le (by omega)
    rw [show D + y - chainSize (n + 2) ((n + 2) * s + j) = w by omega] at hf
    rw [show y + (B.length * chainSize (n + 2) ((n + 2) * s + j) + D) =
      (B.length + 1) * chainSize (n + 2) ((n + 2) * s + j) + w by
        rw [Nat.add_mul B.length 1 (chainSize _ _), Nat.one_mul]; omega] at heq ⊢
    rw [Nat.add_mul B.length 1 (sigma _ _), Nat.one_mul] at hle hG
    have h1 := hRB (by omega)
    have h2 := hG (by omega)
    have h3 := tau_fold (n + 2) (by omega) w D y _ _ hu rfl (by omega) hDI hy.le (by omega)
      (by omega)
    obtain ⟨α, hα⟩ : ∃ α, a = chainSize (n + 2) ((n + 2) * s + j) + α := ⟨_, (Nat.add_sub_cancel'
      hIa.le).symm⟩
    rw [hα, Nat.add_sub_cancel_left] at h1
    rw [Nat.add_mul B.length 1 (fsz _ _), Nat.one_mul] at h2
    rw [Nat.add_mul B.length 1 a, Nat.one_mul, hα, Nat.mul_add]
    rw [Nat.add_mul B.length 1, Nat.one_mul] at h2 ⊢
    omega

/-- Removing one part from a long list whose remaining parts are at least `I`. -/
lemma tight_long (hj : j < n + 2) (hs : 1 ≤ s)
    (haI : a ≤ chainSize (n + 2) ((n + 2) * s + j) + fsz (n + 2) ((n + 2) * s + j))
    (B : List ℕ) (ha : a ∈ B) (hB : ∀ x ∈ B, chainSize (n + 2) ((n + 2) * s + j) ≤ x ∧ x ≤ a)
    (hlen : s + 1 ≤ B.length) {y : ℕ} (hy1 : 1 ≤ y) (hy : y ≤ a)
    (hIH : sigma (n + 3) B.sum = a + (B.map (sigma (n + 2))).sum →
      (B.map (tau (n + 2))).sum + B.length * a ≤ tau (n + 3) B.sum + B.sum)
    (heq : sigma (n + 3) (y + B.sum) = a + (sigma (n + 2) y + (B.map (sigma (n + 2))).sum)) :
    tau (n + 2) y + (B.map (tau (n + 2))).sum + (B.length + 1) * a ≤
      tau (n + 3) (y + B.sum) + (y + B.sum) := by
  have hIF := I_eq_sF (d := n + 2) (s := s) (j := j) (by omega) hj
  have hsum := list_sum_split _ B (fun x hx => (hB x hx).1)
  obtain ⟨e1, e2⟩ := stack_succ_idx (n := n) (s := s) (j := j) hj
  have hR : chainSize (n + 3) ((n + 3) * s + (j + 1)) ≤ B.sum := by
    rw [← e1, hsum]
    exact le_trans (Nat.mul_le_mul_right _ hlen) (Nat.le_add_right _ _)
  have hidx : n + 3 ≤ (n + 3) * s + (j + 1) := by nlinarith
  have hpos := chainSize_pos (by omega) hidx
  obtain ⟨hu, h1, h2⟩ := chainIdx_spec (n := n + 3) (m := B.sum) (by omega) (by omega)
  generalize chainIdx (n + 3) B.sum = u at *
  have hle : (n + 3) * s + (j + 1) ≤ u := by
    by_contra hc
    have := chainSize_le_of_le (n := n + 3) (a := u + 1) (b := (n + 3) * s + (j + 1)) (by omega)
      (by omega) (by omega)
    omega
  have hface := fsz_mono' (N := n + 3) (by omega) hle
  rw [e2, Nat.add_mul, ← hIF, Nat.one_mul] at hface
  have hT := T24_all (n + 3) (by omega) a B ha (fun x hx => (hB x hx).2)
  simp only [show n + 3 - 1 = n + 2 by omega] at hT
  obtain ⟨a1, a2⟩ := attach (n := n + 1) (u := u) (R := B.sum) (y := y) hu h1 h2 hy1 (by
    simp only [show n + 1 + 2 = n + 3 by omega]; omega)
  simp only [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at a1 a2
  rw [Nat.add_comm y B.sum] at heq ⊢
  have h3 := hIH (by omega)
  have h4 := a2 (by omega)
  rw [Nat.add_mul, Nat.one_mul]
  omega

end Main

theorem tauTight_succ (n : ℕ) (hT : TauTight (n + 2)) : TauTight (n + 3) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  simp only [show n + 3 - 1 = n + 2 by omega] at *
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · -- all parts are `1`
    intro L ha hL _
    have ha1 : a = 1 := by have := (hL a ha).1; omega
    subst ha1
    have hrep : L = List.replicate L.length 1 :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx => by have := hL x hx; omega⟩
    rw [hrep]
    simp [tau_ones (show 1 ≤ n + 2 by omega)]
  · obtain ⟨hu1, hu2, hu3⟩ := chainIdx_spec (n := n + 2) (by omega) (show 1 ≤ a - 1 by omega)
    generalize chainIdx (n + 2) (a - 1) = u at hu1 hu2 hu3
    obtain ⟨s, j, hj, rfl⟩ : ∃ s j, j < n + 2 ∧ u = (n + 2) * s + j :=
      ⟨u / (n + 2), u % (n + 2), Nat.mod_lt _ (by omega), (Nat.div_add_mod u (n + 2)).symm⟩
    have hs : 1 ≤ s := by
      by_contra h
      have : s = 0 := by omega
      subst this; omega
    have hsucc := chainSize_succ_eq (N := n + 2) (t := (n + 2) * s + j) (by omega)
    have hIa : chainSize (n + 2) ((n + 2) * s + j) < a := by omega
    have haI : a ≤ chainSize (n + 2) ((n + 2) * s + j) + fsz (n + 2) ((n + 2) * s + j) := by omega
    have hII := iha _ hIa
    have hI1 := chainSize_pos (by omega) hu1
    have hbox : ∃ t, n + 2 ≤ t ∧ chainSize (n + 2) t = chainSize (n + 2) ((n + 2) * s + j) :=
      ⟨_, hu1, rfl⟩
    obtain ⟨I, hId⟩ : ∃ I, chainSize (n + 2) ((n + 2) * s + j) = I := ⟨_, rfl⟩
    suffices H : ∀ m k, ∀ L : List ℕ, L.length = m →
        (L.filter (fun x => decide (x < I))).length = k → a ∈ L → (∀ x ∈ L, 1 ≤ x ∧ x ≤ a) →
        sigma (n + 3) L.sum = a + (L.map (sigma (n + 2))).sum →
        (L.map (tau (n + 2))).sum + L.length * a ≤ tau (n + 3) L.sum + L.sum from
      fun L ha hL h => H _ _ L rfl rfl ha hL h
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
    intro L hm hk ha hL heq
    have hp := perm_split I L
    have hBmem : ∀ x ∈ L.filter (fun x => decide (I ≤ x)), I ≤ x ∧ x ≤ a := by
      intro x hx; rw [List.mem_filter] at hx
      exact ⟨by simpa using hx.2, (hL x hx.1).2⟩
    have haB : a ∈ L.filter (fun x => decide (I ≤ x)) := by
      rw [List.mem_filter]; exact ⟨ha, by simpa using (by omega : I ≤ a)⟩
    have hSmem : ∀ x ∈ L.filter (fun x => decide (x < I)), 1 ≤ x ∧ x < I := by
      intro x hx; rw [List.mem_filter] at hx
      exact ⟨(hL x hx.1).1, by simpa using hx.2⟩
    have hSf : ∀ x ∈ L.filter (fun x => decide (I ≤ x)), ¬ x < I := by
      intro x hx; have := (hBmem x hx).1; omega
    generalize L.filter (fun x => decide (I ≤ x)) = B at hp hBmem haB hSf
    generalize L.filter (fun x => decide (x < I)) = S at hp hk hSmem
    refine tight_of_perm (N := n + 3) hp ?_
    simp only [show n + 3 - 1 = n + 2 by omega]
    rw [← hp.sum_eq, ← (hp.map (sigma (n + 2))).sum_eq] at heq
    rw [← hp.length_eq] at hm
    rcases S with _ | ⟨y, _ | ⟨x, S⟩⟩
    · -- no part below `I`
      simp only [List.nil_append] at heq hm ⊢
      rcases Nat.lt_or_ge (s + 1) B.length with hlong | hshort
      · have hpB := List.perm_cons_erase haB
        have hlB := hpB.length_eq
        rw [List.length_cons] at hlB
        rcases hBe : B.erase a with _ | ⟨z, B'⟩
        · rw [hBe] at hlB; simp at hlB; omega
        · rw [hBe] at hpB hlB
          have hpz : B.Perm (z :: a :: B') := hpB.trans (List.Perm.swap z a B')
          have hz := hBmem z (hpz.mem_iff.mpr (List.mem_cons_self ..))
          refine tight_of_perm (N := n + 3) hpz.symm ?_
          simp only [show n + 3 - 1 = n + 2 by omega]
          rw [hpz.sum_eq, (hpz.map (sigma (n + 2))).sum_eq] at heq
          have hB' : ∀ x ∈ a :: B', I ≤ x ∧ x ≤ a := fun x hx =>
            hBmem x (hpz.mem_iff.mpr (List.mem_cons_of_mem _ hx))
          rw [List.length_cons] at hlB
          have := tight_long (n := n) (a := a) hj hs haI (a :: B') (List.mem_cons_self ..)
            (by rw [hId]; exact hB') (by rw [List.length_cons]; omega) (y := z) (by omega) hz.2
            (fun h => ihm (a :: B').length (by rw [List.length_cons]; omega) _ (a :: B') rfl rfl
              (List.mem_cons_self ..)
              (fun x hx => ⟨by have := (hB' x hx).1; omega, (hB' x hx).2⟩) h)
            (by simpa only [List.map_cons, List.sum_cons] using heq)
          simpa only [List.map_cons, List.sum_cons, List.length_cons] using this
      · exact tight_short_nil hT hj hs hII hIa haI B haB (by rw [hId]; exact hBmem) hshort heq
    · -- one part below `I`
      have hy := hSmem y (List.mem_cons_self ..)
      simp only [List.cons_append, List.nil_append, List.map_cons, List.sum_cons,
        List.length_cons] at heq hm ⊢
      rcases Nat.lt_or_ge s B.length with hlong | hshort
      · exact tight_long (n := n) (a := a) hj hs haI B haB (by rw [hId]; exact hBmem) hlong
          hy.1 (by omega)
          (fun h => ihm B.length (by omega) _ B rfl rfl haB
            (fun x hx => ⟨by have := (hBmem x hx).1; omega, (hBmem x hx).2⟩) h) heq
      · exact tight_short_cons hT hj hs hII hIa haI B haB (by rw [hId]; exact hBmem) hshort
          hy.1 (by rw [hId]; exact hy.2) heq
    · -- two parts below `I`: fold them
      have hy := hSmem y (List.mem_cons_self ..)
      have hx := hSmem x (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hS' : ∀ z ∈ S ++ B, 1 ≤ z ∧ z ≤ a := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · have := hSmem z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)); omega
        · have := hBmem z hz; omega
      have haS : a ∈ S ++ B := List.mem_append_right _ haB
      simp only [List.cons_append, List.map_cons, List.sum_cons, List.length_cons] at heq hm hk ⊢
      by_cases hc : y + x ≤ I
      · exfalso
        have h1 := T24_all (n + 3) (by omega) a ((y + x) :: (S ++ B)) (List.mem_cons_of_mem _ haS)
          (by
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · omega
            · exact (hS' z hz).2)
        have h2 := (LR_all (n + 2) (by omega)).2 y x hy.1 hx.1
        simp only [List.map_cons, List.sum_cons, show n + 3 - 1 = n + 2 by omega] at h1
        rw [← Nat.add_assoc] at heq
        omega
      · obtain ⟨w, hw⟩ : ∃ w, y + x = w + I := ⟨y + x - I, by omega⟩
        have hf := fold_two' (d := n + 2) (x := y) (y := x) (by omega) hu1 hId hy.2.le hx.2.le
          (by omega)
        rw [show y + x - I = w by omega] at hf
        have hmemL : ∀ z ∈ w :: I :: (S ++ B), 1 ≤ z ∧ z ≤ a := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · omega
          rcases List.mem_cons.mp hz with rfl | hz
          · omega
          · exact hS' z hz
        have h1 := T24_all (n + 3) (by omega) a (w :: I :: (S ++ B))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ haS)) (fun z hz => (hmemL z hz).2)
        simp only [List.map_cons, List.sum_cons, show n + 3 - 1 = n + 2 by omega] at h1
        have hR : y + (x + (S ++ B).sum) = w + (I + (S ++ B).sum) := by omega
        rw [hR] at heq ⊢
        have hcnt : ((w :: I :: (S ++ B)).filter (fun x => decide (x < I))).length = S.length + 1 := by
          have hwI : w < I := by omega
          have e1 : S.filter (fun x => decide (x < I)) = S :=
            List.filter_eq_self.mpr (fun z hz => by
              simpa using (hSmem z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2)
          have e2 : B.filter (fun x => decide (x < I)) = [] :=
            List.filter_eq_nil_iff.mpr (fun z hz => by simpa using (hBmem z hz).1)
          rw [List.filter_cons_of_pos (by simpa using hwI), List.filter_cons_of_neg (by simp),
            List.filter_append, e1, e2]
          simp
        have h2 := ihk (S.length + 1) (by omega) (w :: I :: (S ++ B))
          (by simp only [List.length_cons]; omega) hcnt
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ haS)) hmemL
          (by simp only [List.map_cons, List.sum_cons]; omega)
        have h3 := tau_fold (n + 2) (by omega) w y x I _ hu1 hId (by omega) hy.2.le hx.2.le hw
          (by omega)
        have h4 : tau (n + 2) I = 0 := by rw [← hId]; exact tau_closed (by omega) hu1
        simp only [List.map_cons, List.sum_cons, List.length_cons] at h2
        omega

/-- **Tight partitions.** If a partition into positive parts with maximum `a` attains equality in
the Lev–Rudnev partition inequality, then `∑ (τ_{N-1}(z) + a - z) ≤ τ_N(∑ z)`. -/
theorem tauTight_all (N : ℕ) (hN : 2 ≤ N) : TauTight N := by
  induction N, hN using Nat.le_induction with
  | base => exact tauTight_two
  | succ N hN ih =>
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    exact tauTight_succ n ih

/-! ## `τ` is smaller than the volume -/

lemma fsz_le_chainSize {d t : ℕ} (hd : 1 ≤ d) (ht : d ≤ t) : fsz d t ≤ chainSize d t := by
  obtain ⟨s, i, hi, rfl⟩ : ∃ s i, i < d ∧ t = d * s + i :=
    ⟨t / d, t % d, Nat.mod_lt _ hd, (Nat.div_add_mod t d).symm⟩
  rw [I_eq_sF hd hi]
  have hs : 1 ≤ s := by
    by_contra h
    have : s = 0 := by omega
    subst this; omega
  exact Nat.le_mul_of_pos_left _ hs

/-- `τ_K(R) < R` for every `K` and every `R ≥ 1`. -/
theorem tau_lt : ∀ K R : ℕ, 1 ≤ R → tau K R < R := by
  intro K
  induction K with
  | zero => intro R hR; exact hR
  | succ K ih =>
    intro R hR
    rcases K with _ | n
    · exact hR
    · obtain ⟨hu, h1, h2⟩ := chainIdx_spec (n := n + 2) (by omega) hR
      generalize chainIdx (n + 2) R = u at *
      have hsucc := chainSize_succ_eq (N := n + 2) (t := u) (by omega)
      have hF := fsz_le_chainSize (d := n + 2) (by omega) hu
      obtain ⟨x, rfl⟩ : ∃ x, R = chainSize (n + 2) u + x := ⟨_, (Nat.add_sub_cancel' h1).symm⟩
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · have : tau (n + 2) (chainSize (n + 2) u) = 0 := tau_closed (by omega) hu
        change tau (n + 2) (chainSize (n + 2) u + 0) < _
        simp only [Nat.add_zero] at *
        omega
      · have g := tau_shell (n := n) (t := u) (x := x) hu hx (by omega)
        have := ih x hx
        change tau (n + 2) (chainSize (n + 2) u + x) < _
        omega

/-- Sharper form: `τ_K(R)` is smaller than the next face `B / s` of the largest closed box
`B ≤ R`. -/
theorem tau_lt_face {n R : ℕ} (hR : 1 ≤ R) :
    tau (n + 2) R < fsz (n + 2) (chainIdx (n + 2) R) := by
  obtain ⟨hu, h1, h2⟩ := chainIdx_spec (n := n + 2) (by omega) hR
  generalize chainIdx (n + 2) R = u at *
  have hsucc := chainSize_succ_eq (N := n + 2) (t := u) (by omega)
  obtain ⟨x, rfl⟩ : ∃ x, R = chainSize (n + 2) u + x := ⟨_, (Nat.add_sub_cancel' h1).symm⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have h0 : tau (n + 2) (chainSize (n + 2) u) = 0 := tau_closed (by omega) hu
    simp only [Nat.add_zero] at *
    omega
  · have g := tau_shell (n := n) (t := u) (x := x) hu hx (by omega)
    have := tau_lt (n + 1) x hx
    omega

/-! ## Maximum-defect sets -/

section Sets

open Finset Classical

/-- Boundary of the slices of a rigid set inside the projection pool. -/
lemma rigid_boundary_sum_add_card_le {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (hU : sum_unique_roots S = sigma (K + 1) S.card)
    (s0 : Fin n) (hmax : ∀ s, (sliceAt S s).card ≤ (sliceAt S s0).card) :
    (∑ s : Fin n, (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) + S.card ≤
      (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)).card *
        (sliceAt S s0).card := by
  obtain ⟨hP, -, -⟩ := rigid_last_slice_decomp S hU s0 hmax
  have hsum := sum_card_active_slices (K := K) S
  have hB : ∀ s : Fin n, (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card +
      (sliceAt S s).card ≤ (projectionPool S).card := by
    intro s
    have hsub : sliceBoundary s (sliceAt S s) ∩ projectionPool S ⊆
        projectionPool S \ sliceAt S s := by
      intro w hw
      rw [Finset.mem_inter] at hw
      rw [Finset.mem_sdiff]
      exact ⟨hw.2, (mem_sliceBoundary_iff.mp hw.1).2.1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (sliceAt_subset_pool S s)] at hcard
    have := Finset.card_le_card (sliceAt_subset_pool S s)
    omega
  have hzero : ∑ s : Fin n, (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card =
      ∑ s ∈ Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card),
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro s _ hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have h0 : sliceAt S s = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [sliceBoundary, h0]
  rw [hzero]
  conv_lhs => rw [← hsum]
  rw [← Finset.sum_add_distrib, ← hP, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun s _ => hB s)

/-- **Collisions of maximum-defect sets.** If `∑_c |π_c S| = σ_D(|S|)`, then
`X(S) ≤ τ_D(|S|)`. -/
theorem rigid_cross_collisions_le_tau :
    ∀ (D : ℕ), 1 ≤ D → ∀ {n : ℕ} (S : Finset (ArrVertex n D)),
      sum_unique_roots S = sigma D S.card → cross_collisions S ≤ tau D S.card := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base =>
      intro n S _
      rw [tau_one, cross_collisions_eq_sum]
      refine (Finset.sum_eq_zero fun w _ => ?_).le
      have hm : mult S w ≤ 1 := by
        unfold mult
        exact (Finset.card_filter_le _ _).trans (by simp)
      omega
  | succ K hK ih =>
      intro n S hU
      by_cases hR1 : S.card ≤ 1
      · rw [cross_collisions_eq_zero_of_card_le_one hR1]; exact Nat.zero_le _
      cases n with
      | zero =>
          exfalso
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          exact Fin.elim0 (v.1 ⟨0, Nat.succ_pos K⟩)
      | succ m =>
          obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1)))
            (fun s => (sliceAt S s).card) Finset.univ_nonempty
          have hmax : ∀ s : Fin (m + 1), (sliceAt S s).card ≤ (sliceAt S s0).card :=
            fun s => hs0 s (Finset.mem_univ _)
          obtain ⟨-, hEq, hrigid⟩ := rigid_last_slice_decomp S hU s0 hmax
          have hB := rigid_boundary_sum_add_card_le S hU s0 hmax
          have hsum := sum_card_active_slices (K := K) S
          have hsig := sum_sigma_active_slices (K := K) S
          obtain ⟨sp, hsp⟩ := exists_pos_slice S (by omega)
          have hpos0 : 0 < (sliceAt S s0).card := lt_of_lt_of_le hsp (hmax sp)
          have hXQ : ∑ s : Fin (m + 1), cross_collisions
              (restrictFinset s (sliceAt S s) (fun _ hx => sliceAt_avoids S s hx)) ≤
              ∑ s : Fin (m + 1), tau K (sliceAt S s).card := by
            apply Finset.sum_le_sum
            intro s _
            have hcardQ := card_restrictFinset s (sliceAt S s) (fun _ hx => sliceAt_avoids S s hx)
            have h := ih (restrictFinset s (sliceAt S s) (fun _ hx => sliceAt_avoids S s hx))
              (by rw [hcardQ, mdc_sum_unique_roots_restrictFinset]; exact hrigid s)
            rwa [hcardQ] at h
          have htau : ∑ s ∈ Finset.univ.filter (fun s : Fin (m + 1) => 0 < (sliceAt S s).card),
              tau K (sliceAt S s).card = ∑ s : Fin (m + 1), tau K (sliceAt S s).card := by
            refine Finset.sum_subset (Finset.subset_univ _) ?_
            intro s _ hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            rw [show (sliceAt S s).card = 0 by omega, tau_zero_right]
          have hrec := cross_collisions_slice_recurrence S
          have hs0T : s0 ∈ Finset.univ.filter (fun s : Fin (m + 1) => 0 < (sliceAt S s).card) := by
            simpa using hpos0
          have hposT : ∀ s ∈ Finset.univ.filter (fun s : Fin (m + 1) => 0 < (sliceAt S s).card),
              0 < (sliceAt S s).card := fun s hs => (Finset.mem_filter.mp hs).2
          generalize Finset.univ.filter (fun s : Fin (m + 1) => 0 < (sliceAt S s).card) = T at *
          have key := tauTight_all (K + 1) (by omega) (sliceAt S s0).card
            (T.toList.map (fun s => (sliceAt S s).card))
            (List.mem_map.mpr ⟨s0, Finset.mem_toList.mpr hs0T, rfl⟩)
            (by
              intro x hx
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
              exact ⟨hposT s (Finset.mem_toList.mp hs), hmax s⟩)
          simp only [Nat.add_sub_cancel, List.map_map, List.length_map, Finset.length_toList] at key
          have c1 := Finset.sum_map_toList T (fun s => (sliceAt S s).card)
          have c2 := Finset.sum_map_toList T (sigma K ∘ fun s => (sliceAt S s).card)
          have c3 := Finset.sum_map_toList T (tau K ∘ fun s => (sliceAt S s).card)
          simp only [Function.comp_def] at c2 c3 key
          rw [c1, c2, c3, hsum, hsig, htau] at key
          have := key hEq.symm
          omega

/-- The largest collision count at maximum defect is at most `τ_K(R)`. -/
theorem collisionMax_top_le_tau {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    collisionMax K R (maxRealizedDefect K R) ≤ tau K R := by
  rw [maxRealizedDefect_eq_cube hK hR]
  unfold collisionMax
  apply Finset.sup_le
  intro W hW
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
  obtain ⟨hWcard, hWdef⟩ := hW
  have hsigR := sigma_le_sum_unique_roots W
  rw [hWcard] at hsigR
  have hUle : sum_unique_roots W ≤ R * K := sum_unique_roots_le_rk R W hWcard
  have hU : sum_unique_roots W = sigma K W.card := by
    rw [hWcard]
    unfold DefectVal cube at hWdef
    have e : R * K = K * R := Nat.mul_comm _ _
    omega
  have hX := rigid_cross_collisions_le_tau K hK W hU
  rwa [hWcard] at hX

/-- **Linear top collision bound.** For all `K, R ≥ 1`, every maximum-defect set of `R` vertices
has fewer than `R` cross-collisions. -/
theorem collisionMax_top_lt {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    collisionMax K R (maxRealizedDefect K R) < R :=
  lt_of_le_of_lt (collisionMax_top_le_tau hK hR) (tau_lt K R hR)

/-- **Face form.** With `B = (s+1)^i s^(K-i)` the largest closed box not exceeding `R`, the count is
smaller than the face size `(s+1)^i s^(K-1-i) = B / s`. -/
theorem collisionMax_top_lt_face {n R : ℕ} (hR : 1 ≤ R) :
    collisionMax (n + 2) R (maxRealizedDefect (n + 2) R) <
      fsz (n + 2) (chainIdx (n + 2) R) :=
  lt_of_le_of_lt (collisionMax_top_le_tau (by omega) hR) (tau_lt_face hR)

/-- **Slope lower bound at every volume**, with no restriction on `R`. -/
theorem sq_le_slopeThreshold_mul_cube {K R : ℕ} (hK : 2 ≤ K) (hR : 1 ≤ R) :
    (R - 1) ^ 2 ≤ slopeThreshold K R * cube K R := by
  have h := charging_le_top_add_slopeThreshold_mul (k := K) (R := R) hK
  have hC := collisionMax_top_lt (K := K) (R := R) (by omega) hR
  rw [maxRealizedDefect_eq_cube (by omega) hR] at h hC
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by omega⟩
  have e1 : (r + 1) * (r + 1) = r ^ 2 + 2 * r + 1 := by ring
  have e2 : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
  have e3 : (r + 1) * r = r ^ 2 + r := by ring
  have e4 : r * (r + 1) = r ^ 2 + r := by ring
  simp only [Nat.add_sub_cancel] at h ⊢
  omega

/-- `R ≤ 2 K μ*(K, R)` for all `K ≥ 2` and `R ≥ 4`. -/
theorem slope_linear_lower_bound_all {K R : ℕ} (hK : 2 ≤ K) (hR : 4 ≤ R) :
    R ≤ 2 * K * slopeThreshold K R := by
  have h := sq_le_slopeThreshold_mul_cube (K := K) (R := R) hK (by omega)
  have hc : cube K R ≤ K * R := Nat.sub_le _ _
  have h2 := h.trans (Nat.mul_le_mul_left (slopeThreshold K R) hc)
  have h3 : R * R ≤ 2 * (R - 1) ^ 2 := by
    obtain ⟨r, rfl⟩ : ∃ r, R = r + 4 := ⟨R - 4, by omega⟩
    rw [show r + 4 - 1 = r + 3 by omega]
    nlinarith
  have h4 : R * R ≤ R * (2 * K * slopeThreshold K R) := by
    have e : R * (2 * K * slopeThreshold K R) = 2 * (slopeThreshold K R * (K * R)) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

end Sets

end Arrangement

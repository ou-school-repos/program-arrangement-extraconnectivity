import Arrangement.LevRudnevSlice3
import Arrangement.SliceStacking
import Arrangement.CubeOrderPartition

/-!
# Lev–Rudnev Theorem 2.4 (list form), assembled from Lemma 2.3 and the slice function

`T24 N` : for every list `L` of sizes with maximum `a`, `σ_N(∑ L) ≤ a + ∑ σ_{N-1}(L_z)`.
-/

namespace Arrangement

lemma sigma_add_le {d : ℕ} (hd : 1 ≤ d) (a b : ℕ) :
    sigma d (a + b) ≤ sigma d a + sigma d b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [sigma_zero]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [sigma_zero]
  exact ((LR_all d hd).2 a b ha hb).le

/-- One fold step of two sizes against a closed size `I`. -/
lemma fold_two {d u x y : ℕ} (hd : 1 ≤ d) (hu : d ≤ u) (hxI : x ≤ chainSize d u)
    (hyI : y ≤ chainSize d u) (hxy : chainSize d u < x + y) :
    sigma d (x + y - chainSize d u) + sigma d (chainSize d u) ≤ sigma d x + sigma d y := by
  have H := (LR_all d hd).1
  rcases le_total x y with h | h
  · exact H (x + y - chainSize d u) (chainSize d u) x y (by omega) h hyI (by omega) ⟨u, hu, rfl⟩
  · have := H (x + y - chainSize d u) (chainSize d u) y x (by omega) h hxI (by omega) ⟨u, hu, rfl⟩
    omega

/-- Version of `fold_two` with the closed size named `I` and `chainSize d u = I` as a hypothesis. -/
lemma fold_two' {d u x y I : ℕ} (hd : 1 ≤ d) (hu : d ≤ u) (hI : chainSize d u = I) (hxI : x ≤ I)
    (hyI : y ≤ I) (hxy : I < x + y) :
    sigma d (x + y - I) + sigma d I ≤ sigma d x + sigma d y := by
  subst hI; exact fold_two hd hu hxI hyI hxy

lemma fold_list {d u : ℕ} (hd : 1 ≤ d) (hu : d ≤ u) :
    ∀ S : List ℕ, (∀ x ∈ S, 1 ≤ x ∧ x < chainSize d u) →
      ∃ M y, y < chainSize d u ∧ S.sum = M * chainSize d u + y ∧
        M * sigma d (chainSize d u) + sigma d y ≤ (S.map (sigma d)).sum ∧
        M + (if y = 0 then 0 else 1) ≤ S.length := by
  intro S
  induction S with
  | nil => intro _; exact ⟨0, 0, chainSize_pos (by omega) hu, by simp, by simp [sigma_zero], by simp⟩
  | cons x S ih =>
    intro hS
    obtain ⟨M, y, hy, hsum, hsig, hcnt⟩ := ih (fun z hz => hS z (List.mem_cons_of_mem _ hz))
    obtain ⟨hx1, hxI⟩ := hS x (List.mem_cons_self ..)
    set I := chainSize d u with hId
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨M, x, hxI, by omega, ?_, ?_⟩
      · rw [sigma_zero] at hsig; omega
      · simp only [ite_eq_right (show x ≠ 0 by omega)]; simp at hcnt; omega
    · simp only [hy0, ite_false] at hcnt
      rcases lt_trichotomy (x + y) I with hlt | heq | hgt
      · refine ⟨M, x + y, hlt, by omega, ?_, ?_⟩
        · have := sigma_add_le hd x y; omega
        · simp only [ite_eq_right (show x + y ≠ 0 by omega)]; omega
      · refine ⟨M + 1, 0, by omega, by rw [Nat.add_mul]; omega, ?_, ?_⟩
        · have := sigma_add_le hd x y
          rw [heq] at this
          rw [sigma_zero, Nat.add_mul, one_mul]; omega
        · simp; omega
      · have h3 := fold_two (d := d) (u := u) (x := x) (y := y) hd hu hxI.le hy.le hgt
        simp only [← hId] at h3
        refine ⟨M + 1, x + y - I, by omega, by rw [Nat.add_mul]; omega, ?_, ?_⟩
        · rw [Nat.add_mul, one_mul]; omega
        · split_ifs <;> omega

/-- In dimension 2: `σ_2(R) ≤ x` as soon as `4R ≤ x²`. -/
lemma sigma2_le (R x : ℕ) (h : 4 * R ≤ x * x) : sigma 2 R ≤ x := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [sigma_zero]
  obtain ⟨s, i, hi, hs, ht, hex, hB, hB2⟩ := shell_data 0 R hR
  simp only [Nat.zero_add] at hi ht hB hB2
  have hnt : 2 ≤ 2 * s + i := by nlinarith
  have hsucc := chainSize_succ_eq (N := 2) (t := 2 * s + i) (by omega)
  have hsh := sigma_shell (n := 0) (t := 2 * s + i) hnt hB (by rw [hsucc]; omega)
  have hbox := sigma_closed_box (d := 2) (s := s) (j := i) (by omega) hi hs
  have hc := chainSize_eq (n := 2) (s := s) (i := i) (by omega) hi
  have hf := fsz_eq (N := 2) (s := s) (i := i) (by omega) hi
  rw [hsh, hbox]
  interval_cases i
  · simp [boxSigma] at hbox hc hf hB hB2 ⊢
    rw [hc] at hB hB2 ⊢
    rw [hf] at hB2
    rw [sigma_one_dim]
    split_ifs with h0
    · by_contra hx; rw [not_le] at hx
      have : R = s ^ 2 := by omega
      nlinarith
    · by_contra hx; rw [not_le] at hx
      have : s ^ 2 + 1 ≤ R := by omega
      nlinarith
  · simp [boxSigma] at hbox hc hf hB hB2 ⊢
    rw [hc] at hB hB2 ⊢
    rw [hf] at hB2
    rw [sigma_one_dim]
    split_ifs with h0
    · by_contra hx; rw [not_le] at hx
      have : R = (s + 1) * s := by omega
      nlinarith
    · by_contra hx; rw [not_le] at hx
      have : (s + 1) * s + 1 ≤ R := by omega
      nlinarith

/-- Lev–Rudnev Theorem 2.4 in dimension `N` (list form). -/
def T24 (N : ℕ) : Prop :=
  ∀ (a : ℕ) (L : List ℕ), a ∈ L → (∀ x ∈ L, x ≤ a) →
    sigma N L.sum ≤ a + (L.map (sigma (N - 1))).sum

lemma sum_le_mul_sigma_one (a : ℕ) :
    ∀ L : List ℕ, (∀ x ∈ L, x ≤ a) → L.sum ≤ a * (L.map (sigma 1)).sum := by
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    intro h
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    simp only [List.sum_cons, List.map_cons]
    rw [Nat.mul_add]
    have : x ≤ a * sigma 1 x := by
      rcases Nat.eq_zero_or_pos x with rfl | hp
      · simp
      · simp [sigma, hp.ne']; exact hx
    omega

theorem T24_two : T24 2 := by
  intro a L ha hL
  have h1 := sum_le_mul_sigma_one a L hL
  show sigma 2 L.sum ≤ a + (L.map (sigma 1)).sum
  set H := (L.map (sigma 1)).sum
  apply sigma2_le
  rcases le_total a H with h | h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk] at h1 ⊢; nlinarith [Nat.zero_le (k * k)]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk] at h1 ⊢; nlinarith [Nat.zero_le (k * k)]

section CapEval
variable {d s j : ℕ}

lemma I_eq_sF (hd : 1 ≤ d) (hj : j < d) :
    chainSize d (d * s + j) = s * fsz d (d * s + j) := by
  rw [chainSize_eq (by omega) hj, fsz_eq (by omega) hj]
  obtain ⟨e, he⟩ : ∃ e, d - j = e + 1 := ⟨d - j - 1, by omega⟩
  rw [he, show d - 1 - j = e by omega]; ring

lemma eval_succ (hd : 1 ≤ d) (hj : j < d) (hs : 1 ≤ s) (D : ℕ)
    (hD : D ≤ (s + 1) * fsz d (d * s + j)) :
    sigma (d + 1) ((s + 1) * chainSize d (d * s + j) + D) =
      chainSize d (d * s + j) + (s + 1) * sigma d (chainSize d (d * s + j)) + sigma d D := by
  have hI : chainSize d (d * s + j) = (s + 1) ^ j * s ^ (d - j) := chainSize_eq (by omega) hj
  have hS : (s + 1) * chainSize d (d * s + j) = chainSize (d + 1) ((d + 1) * s + (j + 1)) := by
    rw [hI, chainSize_eq (by omega) (by omega)]
    rw [show d + 1 - (j + 1) = d - j by omega]; ring
  have hF : fsz (d + 1) ((d + 1) * s + (j + 1)) = (s + 1) * fsz d (d * s + j) := by
    rw [fsz_eq (by omega) (by omega), fsz_eq (by omega) hj]
    rw [show d + 1 - 1 - (j + 1) = d - 1 - j by omega]; ring
  have h := sigma_add_face (e := d + 1) (t := (d + 1) * s + (j + 1)) (x := D) (by omega)
    (by nlinarith) (by rw [hF]; exact hD)
  rw [← hS] at h
  rw [h, box_cap_s1 hd hj hs]
  simp

lemma eval_base (hd : 1 ≤ d) (hj : j < d) (hs : 1 ≤ s) (y : ℕ)
    (hy : y ≤ chainSize d (d * s + j)) :
    sigma (d + 1) (s * chainSize d (d * s + j) + y) =
      chainSize d (d * s + j) + s * sigma d (chainSize d (d * s + j)) + sigma d y := by
  have hI : chainSize d (d * s + j) = (s + 1) ^ j * s ^ (d - j) := chainSize_eq (by omega) hj
  have hS : s * chainSize d (d * s + j) = chainSize (d + 1) ((d + 1) * s + j) := by
    rw [hI, chainSize_eq (by omega) (by omega)]
    obtain ⟨e, he⟩ : ∃ e, d - j = e + 1 := ⟨d - j - 1, by omega⟩
    rw [show d + 1 - j = e + 2 by omega, he]; ring
  have hF : fsz (d + 1) ((d + 1) * s + j) = chainSize d (d * s + j) := by
    rw [fsz_eq (by omega) (by omega), hI]
    rw [show d + 1 - 1 - j = d - j by omega]
  have h := sigma_add_face (e := d + 1) (t := (d + 1) * s + j) (x := y) (by omega)
    (by nlinarith) (by rw [hF]; exact hy)
  rw [← hS] at h
  rw [h, box_cap_s hd hj hs]
  simp

end CapEval

/-- Stage A statement at maximum `a`: short lists (length at most `kedge d a`). -/
def TA (d a : ℕ) : Prop :=
  ∀ L : List ℕ, a ∈ L → (∀ x ∈ L, 1 ≤ x ∧ x ≤ a) → L.length ≤ kedge d a →
    sigma (d + 1) L.sum ≤ a + (L.map (sigma d)).sum

lemma kedge_closed_ge {d s j : ℕ} (hd : 1 ≤ d) (hj : j < d) (hs : 2 ≤ s) :
    s ≤ kedge d (chainSize d (d * s + j)) := by
  have hu1 : d ≤ d * s + j - 1 := by have := Nat.mul_le_mul_left d hs; omega
  have hlt := chainSize_pred_lt (n := d) (t := d * s + j) (by omega) (by nlinarith)
  have hpos := chainSize_pos (n := d) (t := d * s + j - 1) (by omega) hu1
  have hge := le_chainIdx (n := d) (t := d * s + j - 1) (x := chainSize d (d * s + j) - 1)
    (by omega) hu1 (by omega) (by omega)
  unfold kedge
  have : s - 1 ≤ (d * s + j - 1) / d := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have e1 : d * (s' + 1) = d * s' + d := by ring
    have e2 : s' * d = d * s' := by ring
    omega
  have := Nat.div_le_div_right (c := d) hge
  omega

/-- Final evaluation for `M·I + y` with `M ≤ s+1`, `y < I`. -/
lemma fin_P2 {d s j : ℕ} (hd : 1 ≤ d) (hj : j < d) (hs : 1 ≤ s)
    (hTA : TA d (chainSize d (d * s + j))) {M y : ℕ} (hM1 : 1 ≤ M) (hMs : M ≤ s + 1)
    (hy : y < chainSize d (d * s + j)) :
    sigma (d + 1) (M * chainSize d (d * s + j) + y) ≤
      chainSize d (d * s + j) + M * sigma d (chainSize d (d * s + j)) + sigma d y := by
  set I := chainSize d (d * s + j) with hId
  have hIF := I_eq_sF (d := d) (s := s) (j := j) hd hj
  rw [← hId] at hIF
  rcases Nat.lt_or_ge M s with hlt | hge
  · -- M ≤ s - 1: use the induction hypothesis on the list [I^M, y]
    have hs2 : 2 ≤ s := by omega
    have hk := kedge_closed_ge (d := d) (s := s) (j := j) hd hj hs2
    rw [← hId] at hk
    have hI1 : 1 ≤ I := chainSize_pos (by omega) (by nlinarith)
    set L := List.replicate M I ++ (if y = 0 then [] else [y]) with hL
    have hmem : I ∈ L := by
      rw [hL]; apply List.mem_append_left; rw [List.mem_replicate]; exact ⟨by omega, rfl⟩
    have hb : ∀ x ∈ L, 1 ≤ x ∧ x ≤ I := by
      intro x hx
      rw [hL, List.mem_append, List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩ | hx
      · exact ⟨hI1, le_refl _⟩
      · by_cases hy0 : y = 0
        · simp [hy0] at hx
        · simp [hy0] at hx; subst hx; omega
    have hlen : L.length ≤ kedge d I := by
      rw [hL, List.length_append, List.length_replicate]
      split_ifs <;> simp <;> omega
    have := hTA L hmem hb hlen
    have e1 : L.sum = M * I + y := by
      rw [hL, List.sum_append, List.sum_replicate, smul_eq_mul]
      split_ifs with h0 <;> simp [h0]
    have e2 : (L.map (sigma d)).sum = M * sigma d I + sigma d y := by
      rw [hL, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, smul_eq_mul]
      split_ifs with h0 <;> simp [h0, sigma_zero]
    rw [e1, e2] at this
    omega
  · rcases hge.eq_or_lt with heq | hgt
    · subst heq
      have := eval_base (d := d) (s := s) (j := j) hd hj hs y hy.le
      rw [← hId] at this
      exact this.le
    · have hM : M = s + 1 := by omega
      subst hM
      have := eval_succ (d := d) (s := s) (j := j) hd hj hs y (by
        have := Nat.mul_le_mul_left (fsz d (d * s + j)) (Nat.le_succ s)
        nlinarith)
      rw [← hId] at this
      exact this.le

lemma P2_step {d s j : ℕ} (hd : 1 ≤ d) (hj : j < d) (hs : 1 ≤ s)
    (hTA : TA d (chainSize d (d * s + j))) {M D y : ℕ} (hM1 : 1 ≤ M) (hMs : M ≤ s + 1)
    (hD : D ≤ M * fsz d (d * s + j)) (hy : y < chainSize d (d * s + j))
    (hMy : M = s + 1 → y = 0) :
    sigma (d + 1) (M * chainSize d (d * s + j) + D + y) ≤
      chainSize d (d * s + j) + M * sigma d (chainSize d (d * s + j)) + sigma d D + sigma d y := by
  have hIF := I_eq_sF (d := d) (s := s) (j := j) hd hj
  have hu : d ≤ d * s + j := by nlinarith
  have hfin := fun {M y : ℕ} (h1 : 1 ≤ M) (h2 : M ≤ s + 1) (h3 : y < chainSize d (d * s + j)) =>
    fin_P2 (d := d) (s := s) (j := j) hd hj hs hTA h1 h2 h3
  set I := chainSize d (d * s + j) with hId
  clear_value I
  by_cases hMe : M = s + 1
  · have hy0 := hMy hMe
    subst hy0
    subst hMe
    have := eval_succ (d := d) (s := s) (j := j) hd hj hs D hD
    rw [← hId] at this
    simp only [Nat.add_zero, sigma_zero]
    omega
  · have hMs' : M ≤ s := by omega
    have hDI : D ≤ I := by
      calc D ≤ M * fsz d (d * s + j) := hD
        _ ≤ s * fsz d (d * s + j) := Nat.mul_le_mul_right _ hMs'
        _ = I := hIF.symm
    have hadd := sigma_add_le hd D y
    rcases lt_trichotomy (D + y) I with hlt | heq | hgt
    · have := hfin (M := M) (y := D + y) hM1 (by omega) hlt
      have e : M * I + D + y = M * I + (D + y) := by ring
      rw [e]; omega
    · have := hfin (M := M + 1) (y := 0) (by omega) (by omega) (by omega)
      have e : M * I + D + y = (M + 1) * I + 0 := by rw [Nat.add_mul, one_mul]; omega
      rw [e]
      rw [sigma_zero] at this
      rw [heq] at hadd
      have h5 : (M + 1) * sigma d I = M * sigma d I + sigma d I := by ring
      linarith
    · have h3 := fold_two' (d := d) (u := d * s + j) (x := D) (y := y) hd hu hId.symm hDI hy.le hgt
      have := hfin (M := M + 1) (y := D + y - I) (by omega) (by omega) (by omega)
      have e : M * I + D + y = (M + 1) * I + (D + y - I) := by rw [Nat.add_mul, one_mul]; omega
      rw [e]
      have h5 : (M + 1) * sigma d I = M * sigma d I + sigma d I := by ring
      linarith

lemma list_sum_split (I : ℕ) : ∀ B : List ℕ, (∀ x ∈ B, I ≤ x) →
    B.sum = B.length * I + (B.map (fun x => x - I)).sum := by
  intro B
  induction B with
  | nil => simp
  | cons x B ih =>
    intro h
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    rw [Nat.add_mul, one_mul]; omega

lemma list_sigma_split {d u : ℕ} (hd : 1 ≤ d) (hu : d ≤ u) :
    ∀ B : List ℕ, (∀ x ∈ B, chainSize d u ≤ x ∧ x ≤ chainSize d u + fsz d u) →
    (B.map (sigma d)).sum = B.length * sigma d (chainSize d u) +
      (B.map (fun x => sigma (d - 1) (x - chainSize d u))).sum := by
  intro B
  induction B with
  | nil => simp
  | cons x B ih =>
    intro h
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨hx1, hx2⟩ := h x (List.mem_cons_self ..)
    have := sigma_add_face (e := d) (t := u) (x := x - chainSize d u) hd hu (by omega)
    rw [show chainSize d u + (x - chainSize d u) = x by omega] at this
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.add_mul, one_mul]; omega

lemma list_sum_le (F : ℕ) : ∀ R : List ℕ, (∀ x ∈ R, x ≤ F) → R.sum ≤ R.length * F := by
  intro R
  induction R with
  | nil => simp
  | cons x R ih =>
    intro h
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    simp only [List.sum_cons, List.length_cons]
    rw [Nat.add_mul, one_mul]; omega

lemma kedge_one {d : ℕ} (hd : 1 ≤ d) : kedge d 1 = 1 := by
  unfold kedge
  rw [Nat.sub_self]
  have : chainIdx d 0 < d := by
    by_contra hc
    rw [not_lt] at hc
    have hne : chainIdx d 0 ≠ 0 := by omega
    have hp : chainSize d (chainIdx d 0) ≤ 0 :=
      Nat.findGreatest_of_ne_zero (P := fun t => chainSize d t ≤ 0) (n := d * (0 + 1)) rfl hne
    have := chainSize_pos (n := d) (t := chainIdx d 0) (by omega) hc
    omega
  rw [Nat.div_eq_of_lt this]

/-- Stage A: lists of length at most `kedge d a`, by strong induction on the maximum. -/
theorem TA_step {d : ℕ} (hd : 2 ≤ d) (hT : T24 d) :
    ∀ a, (∀ b < a, TA d b) → TA d a := by
  intro a ih L ha hL hlen
  have hd0 : 0 < d := by omega
  have ha1 : 1 ≤ a := (hL a ha).1
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · -- a = 1
    have ha1' : a = 1 := by omega
    subst ha1'
    rw [kedge_one (by omega)] at hlen
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp
      (le_antisymm hlen (List.length_pos_of_mem ha))
    have hx : x = 1 := by simp at ha; omega
    subst hx
    simp [sigma_one hd0, sigma_one (show 0 < d + 1 by omega)]
  · obtain ⟨hu1, hu2, hu3⟩ := chainIdx_spec hd0 (show 1 ≤ a - 1 by omega)
    generalize hu0 : chainIdx d (a - 1) = u at hu1 hu2 hu3
    have hk : kedge d a = u / d + 1 := by unfold kedge; rw [hu0]
    obtain ⟨s, j, hj, hus⟩ : ∃ s j, j < d ∧ u = d * s + j :=
      ⟨u / d, u % d, Nat.mod_lt _ hd0, (Nat.div_add_mod u d).symm⟩
    subst hus
    have hs : 1 ≤ s := by
      by_contra h
      have : s = 0 := by omega
      subst this; omega
    have hks : kedge d a = s + 1 := by
      rw [hk, Nat.mul_add_div hd0, Nat.div_eq_of_lt hj]
    rw [hks] at hlen
    have hF : chainSize d (d * s + j + 1) = chainSize d (d * s + j) + fsz d (d * s + j) :=
      chainSize_succ_eq hd0
    have hIF := I_eq_sF (d := d) (s := s) (j := j) (by omega) hj
    obtain ⟨I, hId⟩ : ∃ I, chainSize d (d * s + j) = I := ⟨_, rfl⟩
    obtain ⟨F, hFd⟩ : ∃ F, fsz d (d * s + j) = F := ⟨_, rfl⟩
    rw [hId, hFd] at hF hIF
    rw [hId] at hu2
    rw [hF] at hu3
    have hIa : I < a := by omega
    have haIF : a ≤ I + F := by omega
    have hTI : TA d I := by
      have := ih I hIa; exact this
    have hTI' : TA d (chainSize d (d * s + j)) := by rw [hId]; exact hTI
    -- split the list
    have hperm := List.filter_append_perm (fun x => decide (I ≤ x)) L
    have hsumL : (L.filter (fun x => decide (I ≤ x))).sum + (L.filter (fun x => !decide (I ≤ x))).sum = L.sum := by
      rw [← List.sum_append]; exact hperm.sum_eq
    have hsigL : ((L.filter (fun x => decide (I ≤ x))).map (sigma d)).sum +
        ((L.filter (fun x => !decide (I ≤ x))).map (sigma d)).sum = (L.map (sigma d)).sum := by
      rw [← List.sum_append, ← List.map_append]; exact (hperm.map _).sum_eq
    have hlenL : (L.filter (fun x => decide (I ≤ x))).length + (L.filter (fun x => !decide (I ≤ x))).length
        = L.length := by
      rw [← List.length_append]; exact hperm.length_eq
    generalize hBdef : L.filter (fun x => decide (I ≤ x)) = B at hsumL hsigL hlenL
    generalize hSdef : L.filter (fun x => !decide (I ≤ x)) = S at hsumL hsigL hlenL
    have hBmem : ∀ x ∈ B, x ∈ L ∧ I ≤ x := by
      intro x hx; rw [← hBdef, List.mem_filter] at hx; simpa using hx
    have hSmem : ∀ x ∈ S, x ∈ L ∧ x < I := by
      intro x hx; rw [← hSdef, List.mem_filter] at hx; simpa using hx
    have haB : a ∈ B := by rw [← hBdef, List.mem_filter]; exact ⟨ha, by simpa using hIa.le⟩
    -- fold the small part
    obtain ⟨M', y, hy, hSsum, hSsig, hScnt⟩ := fold_list (d := d) (u := d * s + j) (by omega) (by nlinarith) S
      (by intro x hx; obtain ⟨h1, h2⟩ := hSmem x hx; rw [hId]; exact ⟨(hL x h1).1, h2⟩)
    rw [hId] at hy hSsum hSsig
    -- the big part
    have hBb : ∀ x ∈ B, I ≤ x ∧ x ≤ I + F := fun x hx => ⟨(hBmem x hx).2, le_trans ((hL x (hBmem x hx).1).2) haIF⟩
    have hBsum := list_sum_split I B (fun x hx => (hBb x hx).1)
    have hBsig := list_sigma_split (d := d) (u := d * s + j) (by omega) (by nlinarith) B
      (by intro x hx; rw [hId, hFd]; exact hBb x hx)
    rw [hId] at hBsig
    set M := B.length with hM
    set Rs := B.map (fun x => x - I) with hRs
    have hRlen : Rs.length = M := by simp [hRs, hM]
    have hDF : Rs.sum ≤ M * F := by
      have := list_sum_le F Rs (by
        intro x hx; rw [hRs, List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; have := hBb b hb; omega)
      rw [hRlen] at this; exact this
    have hM1 : 1 ≤ M := List.length_pos_of_mem haB
    have hRT := hT (a - I) Rs (by rw [hRs, List.mem_map]; exact ⟨a, haB, rfl⟩)
      (by intro x hx; rw [hRs, List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; have := hBb b hb; have := (hL b (hBmem b hb).1).2; omega)
    have hRmap : (Rs.map (sigma (d - 1))).sum = (B.map (fun x => sigma (d - 1) (x - I))).sum := by
      rw [hRs, List.map_map]; rfl
    rw [hRmap] at hRT
    -- Stage A combination
    have hMy : M + M' = s + 1 → y = 0 := by
      intro hh
      by_contra hy0
      simp only [hy0, ite_false] at hScnt
      omega
    have hP := P2_step (d := d) (s := s) (j := j) (by omega) hj hs hTI' (M := M + M') (D := Rs.sum) (y := y)
      (by omega) (by omega) (by rw [hFd]; calc Rs.sum ≤ M * F := hDF
        _ ≤ (M + M') * F := Nat.mul_le_mul_right _ (by omega)) (by rw [hId]; exact hy) hMy
    rw [hId] at hP
    have e1 : L.sum = (M + M') * I + Rs.sum + y := by
      rw [← hsumL, hBsum, hSsum, Nat.add_mul]; omega
    rw [e1]
    rw [← hsigL, hBsig]
    have e2 : (M + M') * sigma d I = M * sigma d I + M' * sigma d I := Nat.add_mul _ _ _
    omega

theorem TA_all {d : ℕ} (hd : 2 ≤ d) (hT : T24 d) : ∀ a, TA d a := fun a =>
  Nat.strong_induction_on a (fun a ih => TA_step hd hT a ih)

lemma range_map_sum (f : ℕ → ℕ) (K : ℕ) :
    ((List.range K).map f).sum = ∑ c ∈ Finset.range K, f c := by
  induction K with
  | zero => simp
  | succ K ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma list_sum_swap (g : ℕ → ℕ → ℕ) (K : ℕ) :
    ∀ L : List ℕ, ∑ c ∈ Finset.range K, (L.map (g c)).sum =
      (L.map (fun z => ∑ c ∈ Finset.range K, g c z)).sum := by
  intro L
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

lemma list_map_sum_le {g h : ℕ → ℕ} : ∀ L : List ℕ, (∀ z ∈ L, g z ≤ h z) →
    (L.map g).sum ≤ (L.map h).sum := by
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    intro H
    simp only [List.map_cons, List.sum_cons]
    have := ih (fun z hz => H z (List.mem_cons_of_mem _ hz))
    have := H x (List.mem_cons_self ..)
    omega

lemma alpha_le_zero (k m : ℕ) : ∀ c, alpha k c m ≤ alpha k 0 m := by
  intro c
  induction c with
  | zero => exact le_refl _
  | succ c ih => exact le_trans (alpha_anti k c m) ih

lemma list_filter_pos (f : ℕ → ℕ) (hf : f 0 = 0) : ∀ L : List ℕ,
    (L.filter (fun x => decide (0 < x))).sum = L.sum ∧
    ((L.filter (fun x => decide (0 < x))).map f).sum = (L.map f).sum := by
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    by_cases hx : 0 < x
    · simp [hx]
      exact ⟨ih.1, ih.2⟩
    · have : x = 0 := by omega
      subst this
      simp [hf]
      exact ⟨ih.1, ih.2⟩

theorem T24_succ (e : ℕ) (hT : T24 (e + 2)) : T24 (e + 3) := by
  have hd : 2 ≤ e + 2 := by omega
  have hTA := TA_all hd hT
  suffices H : ∀ n, ∀ (a : ℕ) (L : List ℕ), L.length ≤ n → a ∈ L → (∀ x ∈ L, x ≤ a) →
      sigma (e + 3) L.sum ≤ a + (L.map (sigma (e + 2))).sum from
    fun a L ha hL => H L.length a L le_rfl ha hL
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a L hlen ha hL
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · have : L.sum = 0 := List.sum_eq_zero (fun x hx => by have := hL x hx; omega)
    rw [this]; simp [sigma_zero]
  obtain ⟨hs1, hs2⟩ := list_filter_pos (sigma (e + 3)) (sigma_zero _) L
  obtain ⟨hs3, hs4⟩ := list_filter_pos (sigma (e + 2)) (sigma_zero _) L
  have hlen1 : (L.filter (fun x => decide (0 < x))).length ≤ n :=
    le_trans (List.length_filter_le _ _) hlen
  have ha1 : a ∈ L.filter (fun x => decide (0 < x)) := by
    rw [List.mem_filter]; exact ⟨ha, by simpa using hapos⟩
  have hb1 : ∀ x ∈ L.filter (fun x => decide (0 < x)), 1 ≤ x ∧ x ≤ a := by
    intro x hx; rw [List.mem_filter] at hx
    exact ⟨by have := hx.2; simp at this; omega, hL x hx.1⟩
  rw [← hs3, ← hs4]
  generalize L.filter (fun x => decide (0 < x)) = L1 at *
  by_cases hK : L1.length ≤ kedge (e + 2) a
  · exact hTA a L1 ha1 hb1 hK
  · rw [not_le] at hK
    set K := kedge (e + 2) a with hKd
    have hKpos : 0 < K := by rw [hKd]; unfold kedge; exact Nat.succ_pos _
    have hLe : ∀ z ∈ L1, z ≤ a := fun z hz => (hb1 z hz).2
    set f : ℕ → ℕ := fun c => (L1.map (alpha (e + 1) c)).sum with hf
    have hLTlen : ((List.range K).map f).length = K := by simp
    have hmem : f 0 ∈ (List.range K).map f := List.mem_map.mpr ⟨0, List.mem_range.mpr hKpos, rfl⟩
    have hle : ∀ x ∈ (List.range K).map f, x ≤ f 0 := by
      intro x hx
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      exact list_map_sum_le L1 (fun z _ => alpha_le_zero (e + 1) z c)
    have hIH := ih K (by omega) (f 0) ((List.range K).map f) hLTlen.le hmem hle
    -- sums
    have hsumLT : ((List.range K).map f).sum = L1.sum := by
      rw [range_map_sum, hf]
      simp only []
      rw [list_sum_swap (fun c z => alpha (e + 1) c z) K L1]
      have : L1.map (fun z => ∑ c ∈ Finset.range K, alpha (e + 1) c z) = L1.map id := by
        apply List.map_congr_left; intro z hz
        exact alpha_sum_kedge (e + 1) z a (hLe z hz)
      rw [this, List.map_id]
    rw [hsumLT] at hIH
    -- sigma_{e+2} of the transposed slices
    have hcol : ∀ c, sigma (e + 2) (f c) ≤ alpha (e + 1) c a +
        (L1.map (fun z => sigma (e + 1) (alpha (e + 1) c z))).sum := by
      intro c
      have := hT (alpha (e + 1) c a) (L1.map (alpha (e + 1) c))
        (List.mem_map.mpr ⟨a, ha1, rfl⟩)
        (by intro x hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx; exact alpha_mono _ _ (hLe z hz))
      rw [List.map_map] at this
      exact this
    have hLTsig : (((List.range K).map f).map (sigma (e + 2))).sum ≤
        a + (L1.map (fun z => ∑ c ∈ Finset.range K, sigma (e + 1) (alpha (e + 1) c z))).sum := by
      rw [List.map_map, range_map_sum]
      calc ∑ c ∈ Finset.range K, (sigma (e + 2) ∘ f) c
          ≤ ∑ c ∈ Finset.range K, (alpha (e + 1) c a +
              (L1.map (fun z => sigma (e + 1) (alpha (e + 1) c z))).sum) :=
            Finset.sum_le_sum (fun c _ => hcol c)
        _ = a + (L1.map (fun z => ∑ c ∈ Finset.range K, sigma (e + 1) (alpha (e + 1) c z))).sum := by
            rw [Finset.sum_add_distrib, alpha_sum_kedge (e + 1) a a le_rfl,
              list_sum_swap (fun c z => sigma (e + 1) (alpha (e + 1) c z)) K L1]
    have hL1sig : (L1.map (sigma (e + 2))).sum =
        f 0 + (L1.map (fun z => ∑ c ∈ Finset.range K, sigma (e + 1) (alpha (e + 1) c z))).sum := by
      have : L1.map (sigma (e + 2)) = L1.map (fun z => alpha (e + 1) 0 z +
          ∑ c ∈ Finset.range K, sigma (e + 1) (alpha (e + 1) c z)) := by
        apply List.map_congr_left; intro z hz
        exact alpha_sigma_kedge (e + 1) z a (hLe z hz)
      rw [this, List.sum_map_add]
    omega

theorem T24_one : T24 1 := by
  intro a L ha hL
  show sigma 1 L.sum ≤ a + (L.map (sigma 0)).sum
  have h0 : (L.map (sigma 0)).sum = 0 := by
    apply List.sum_eq_zero; intro x hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx; simp [sigma]
  rw [h0]
  rcases Nat.eq_zero_or_pos a with rfl | hp
  · have : L.sum = 0 := List.sum_eq_zero (fun x hx => by have := hL x hx; omega)
    rw [this]; simp [sigma]
  · have : sigma 1 L.sum ≤ 1 := by simp only [sigma]; split_ifs <;> omega
    omega

theorem T24_ge_two : ∀ e, T24 (e + 2) := by
  intro e
  induction e with
  | zero => exact T24_two
  | succ e ih => exact T24_succ e ih

/-- **Lev–Rudnev Theorem 2.4**, for every dimension `N ≥ 1` (list form). -/
theorem T24_all (N : ℕ) (hN : 1 ≤ N) : T24 N := by
  rcases Nat.lt_or_ge N 2 with h | h
  · have : N = 1 := by omega
    subst this; exact T24_one
  · obtain ⟨e, rfl⟩ : ∃ e, N = e + 2 := ⟨N - 2, by omega⟩
    exact T24_ge_two e

lemma sigma_le_mul (n : ℕ) : ∀ m, sigma n m ≤ n * m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro m; simp [sigma]
  intro m
  induction m with
  | zero => simp [sigma_zero]
  | succ m ih =>
    have := sigma_add_le hn m 1
    rw [sigma_one hn] at this
    rw [Nat.mul_succ]; omega

lemma list_cube_add_sigma (K : ℕ) : ∀ L : List ℕ,
    (L.map (cube K)).sum + (L.map (sigma K)).sum = K * L.sum := by
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    have := sigma_le_mul K x
    simp only [List.map_cons, List.sum_cons, cube]
    rw [Nat.mul_add]; omega

/-- **The cube order attains the maximum defect.**  `F_K(R) = K R - σ_K(R)` for all `K`, `R`. -/
theorem Fk_eq_cube : ∀ K R, Fk K R = cube K R := by
  intro K
  induction K with
  | zero => intro R; simp [Fk, cube, sigma]
  | succ K ih =>
    intro R
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp [Fk_zero_arg, cube, sigma_zero]
    have hFK : Fk K = cube K := funext ih
    apply le_antisymm
    · -- upper bound from Theorem 2.4
      obtain ⟨a1, ha1, haR, l, hl, hp, hF⟩ := Fk_succ_realized K R hR
      rw [hFK] at hF
      have hT := T24_all (K + 1) (by omega) a1 (a1 :: l) (List.mem_cons_self ..)
        (by intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact le_refl _
            · exact (hp x hx).2)
      have hsum : (a1 :: l).sum = R := by simp [hl]; omega
      rw [hsum] at hT
      have hid := list_cube_add_sigma K (a1 :: l)
      rw [hsum] at hid
      simp only [Nat.add_sub_cancel] at hT
      unfold cube
      have := sigma_le_mul (K + 1) R
      have e : (K + 1) * R = K * R + R := by ring
      omega
    · -- lower bound from the slice partition of the cube order
      set Kk := kedge (K + 1) R with hKk
      have hKpos : 0 < Kk := by rw [hKk]; unfold kedge; exact Nat.succ_pos _
      have hThe : (Finset.range Kk).Nonempty := ⟨0, Finset.mem_range.mpr hKpos⟩
      have hsum : ∑ c ∈ Finset.range Kk, alpha K c R = R := alpha_sum_kedge K R R le_rfl
      have hsup : (Finset.range Kk).sup' hThe (fun c => alpha K c R) = alpha K 0 R := by
        apply le_antisymm
        · exact Finset.sup'_le hThe _ (fun c _ => alpha_le_zero K R c)
        · exact Finset.le_sup' (fun c => alpha K c R) (Finset.mem_range.mpr hKpos)
      have h := Fk_partition_score_lower (K := K) (Finset.range Kk) hThe (fun c => alpha K c R) hsum hR
      rw [hsup, hFK] at h
      have hpt : ∀ c ∈ Finset.range Kk, cube K (alpha K c R) + sigma K (alpha K c R) =
          K * alpha K c R := by
        intro c _
        unfold cube
        have := sigma_le_mul K (alpha K c R)
        omega
      have hsC := Finset.sum_congr rfl hpt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum] at hsC
      have hdec := alpha_sigma_kedge K R R le_rfl
      rw [← hKk] at hdec
      have h0R : alpha K 0 R ≤ R := by
        have := Finset.single_le_sum (f := fun c => alpha K c R) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hKpos)
        omega
      have e : (K + 1) * R = K * R + R := by ring
      unfold cube
      omega

end Arrangement

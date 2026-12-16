import Arrangement.LevRudnevLemma

/-!
# Lev–Rudnev Theorem 2.4 (list form) — proof development

This file develops the arithmetic list inequality `T_N` behind Lev–Rudnev's
Theorem 2.4 for the projection-sum function `sigma`.
-/

namespace Arrangement

/-- Dimension 2 base: `4 m ≤ q^2` forces `σ_2(m) ≤ q`. -/
lemma sigma_two_le_of_four_mul_le_sq {m q : ℕ} (hm : 1 ≤ m)
    (hq : 4 * m ≤ q ^ 2) : sigma 2 m ≤ q := by
  have hN : 0 < 2 := by omega
  obtain ⟨hu2, hBle0, hBlt0⟩ := chainIdx_spec hN hm
  set u := chainIdx 2 m with hu
  have hBle : chainSize 2 u ≤ m := hBle0
  have hBlt : m < chainSize 2 u + fsz 2 u := by
    rw [chainSize_succ_eq hN (t := u)] at hBlt0
    exact hBlt0
  obtain ⟨s, i, hi, hu_eq⟩ : ∃ s i, i < 2 ∧ u = 2 * s + i :=
    ⟨u / 2, u % 2, Nat.mod_lt _ hN, (Nat.div_add_mod u 2).symm⟩
  have hs : 1 ≤ s := by omega
  have hB_eq : chainSize 2 u = (s + 1) ^ i * s ^ (2 - i) := by
    rw [hu_eq]; exact chainSize_eq hN hi
  have hF_eq : fsz 2 u = (s + 1) ^ i * s ^ (2 - 1 - i) := by
    rw [hu_eq]; exact fsz_eq hN hi
  have hsigma := sigma_unfold 0 m (by omega)
  rw [show (0 : ℕ) + 2 = 2 by norm_num] at hsigma
  have hsigma_closed := sigma_closed (n := 2) (t := u) hN hu2
  have hunfold : sigma 2 m = sigma 2 (chainSize 2 u) + sigma 1 (m - chainSize 2 u) := by
    rw [hsigma, ← hu, ← hsigma_closed]
  have hchain_le : chainSize 2 u ≤ m := hBle
  have hres : m - chainSize 2 u < fsz 2 u := by
    omega
  have hdiv0 : ∀ j, j < 2 → (2 * s + j) / 2 = s := by
    intro j hj
    rw [Nat.mul_add_div hN, Nat.div_eq_of_lt hj]
    simp
  have hmod0 : ∀ j, j < 2 → (2 * s + j) % 2 = j := by
    intro j hj
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hj
  interval_cases i
  · -- i = 0, closed box s^2, face s
    have hBval : chainSize 2 u = s ^ 2 := by
      rw [hB_eq]; simp
    have hsigB : sigma 2 (chainSize 2 u) = 2 * s := by
      rw [hsigma_closed]
      unfold bsig
      rw [hu_eq, hdiv0 0 (by omega), hmod0 0 (by omega)]
      unfold boxSigma
      simp
    have hFval : fsz 2 u = s := by
      rw [hF_eq]; simp
    rw [hunfold, hsigB, hBval, sigma_one_dim]
    by_cases hz : m - s ^ 2 = 0
    · simp [hz]
      nlinarith [hs]
    · have hpos : 1 ≤ m - s ^ 2 := by omega
      simp [hz]
      have hm_ge : s ^ 2 + 1 ≤ m := by omega
      have hq_ge : 2 * s + 1 ≤ q := by
        by_contra hlt
        have hqle : q ≤ 2 * s := by omega
        have : q ^ 2 ≤ (2 * s) ^ 2 := Nat.pow_le_pow_left hqle 2
        nlinarith
      omega
  · -- i = 1, closed box s(s+1), face s+1
    have hBval : chainSize 2 u = (s + 1) * s := by
      rw [hB_eq]; simp
    have hsigB : sigma 2 (chainSize 2 u) = 2 * s + 1 := by
      rw [hsigma_closed]
      unfold bsig
      rw [hu_eq, hdiv0 1 (by omega), hmod0 1 (by omega)]
      unfold boxSigma
      simp
      omega
    have hFval : fsz 2 u = s + 1 := by
      rw [hF_eq]; simp
    rw [hunfold, hsigB, hBval, sigma_one_dim]
    by_cases hz : m - (s + 1) * s = 0
    · simp [hz]
      have hq_ge : 2 * s + 1 ≤ q := by
        have hm_eq : m = (s + 1) * s := by omega
        rw [hm_eq] at hq
        by_contra hlt
        have hqle : q ≤ 2 * s := by omega
        have : q ^ 2 ≤ (2 * s) ^ 2 := Nat.pow_le_pow_left hqle 2
        nlinarith
      omega
    · have hpos : 1 ≤ m - (s + 1) * s := by omega
      simp [hz]
      have hm_ge : (s + 1) * s + 1 ≤ m := by omega
      have hq_ge : 2 * s + 2 ≤ q := by
        by_contra hlt
        have hqle : q ≤ 2 * s + 1 := by omega
        have : q ^ 2 ≤ (2 * s + 1) ^ 2 := Nat.pow_le_pow_left hqle 2
        nlinarith [hs]
      omega


/-! ## List form of Theorem 2.4 -/

/-- `TList d` is Lev–Rudnev Theorem 2.4 in dimension `d+1`, list form:
for every nonempty positive list `l` (the slab sizes),
`σ_{d+1}(sum l) ≤ max l + Σ σ_d(l_i)`. -/
def TList (d : ℕ) : Prop :=
  ∀ l : List ℕ, l ≠ [] → (∀ x ∈ l, 1 ≤ x) →
    sigma (d + 1) l.sum ≤ l.foldr max 0 + (l.map (sigma d)).sum

lemma list_sum_le_foldr_max_mul_length (l : List ℕ) :
    l.sum ≤ l.foldr max 0 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.foldr, List.length_cons, Nat.mul_succ]
    have ha : a ≤ max a (t.foldr max 0) := le_max_left _ _
    have ht : t.sum ≤ t.foldr max 0 * t.length := ih
    have ht' : t.foldr max 0 * t.length ≤ max a (t.foldr max 0) * t.length :=
      Nat.mul_le_mul_right _ (le_max_right _ _)
    nlinarith

lemma foldr_max_pos {l : List ℕ} (hne : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x) :
    1 ≤ l.foldr max 0 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hne
  exact le_trans (hpos x hx) (fz_le_foldr_max l x hx)

lemma sum_map_sigma_one (l : List ℕ) (hpos : ∀ x ∈ l, 1 ≤ x) :
    (l.map (sigma 1)).sum = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    rw [List.map_cons, List.sum_cons, ih ht]
    simp only [sigma_one_dim, show a ≠ 0 by omega, if_false]
    simp
    omega

/-- Base `T_1`: `σ_1(sum l) ≤ max l`. -/
theorem TList_zero : TList 0 := by
  intro l hne hpos
  have hposmax := foldr_max_pos hne hpos
  have hsumpos : 1 ≤ l.sum := by
    rcases l with _ | ⟨a, t⟩
    · exact absurd rfl hne
    · have := hpos a (by simp); simp; omega
  have hsig : sigma (0 + 1) l.sum = 1 := by
    simp [sigma, show l.sum ≠ 0 by omega]
  have hmap : (l.map (sigma 0)).sum = 0 := by simp [sigma]
  rw [hsig, hmap, add_zero]
  exact hposmax

/-- Base `T_2`: the dimension-2 case from the quadratic bound on `σ_2`. -/
theorem TList_one : TList 1 := by
  intro l hne hpos
  set M := l.foldr max 0 with hM
  set H := l.length with hH
  have hM1 : 1 ≤ M := foldr_max_pos hne hpos
  have hsumpos : 1 ≤ l.sum := by
    rcases l with _ | ⟨a, t⟩
    · exact absurd rfl hne
    · have := hpos a (by simp); simp; omega
  have hsum_le : l.sum ≤ M * H := list_sum_le_foldr_max_mul_length l
  have h4 : 4 * l.sum ≤ (M + H) ^ 2 := by
    nlinarith [sq_nonneg ((M : ℤ) - (H : ℤ))]
  have hsig := sigma_two_le_of_four_mul_le_sq hsumpos h4
  have hmap : (l.map (sigma 1)).sum = H := sum_map_sigma_one l hpos
  simpa [hM, hH, hmap, add_comm] using hsig


/-! ## Closed-box scaling identities -/

lemma boxSigma_scale_s (d s j : ℕ) (hd : 1 ≤ d) (hj : j < d) :
    boxSigma (d + 1) s j =
      (s + 1) ^ j * s ^ (d - j) + s * boxSigma d s j := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rcases j with _ | j
  · simp [boxSigma]
    ring
  · simp only [boxSigma]
    have e1 : j + 1 - 1 = j := by omega
    have e3 : k + 1 + 1 - (j + 1) - 1 = k - j := by omega
    have e5 : k + 1 - (j + 1) - 1 = k - j - 1 := by omega
    have e2 : k + 1 + 1 - (j + 1) = k + 1 - j := by omega
    have e4 : k + 1 - (j + 1) = k - j := by omega
    rw [e3, e5, e2, e4, e1]
    have hkj : 1 ≤ k - j := by omega
    have hpow : s ^ (k + 1 - j) = s * s ^ (k - j) := by
      have hk : k + 1 - j = (k - j) + 1 := by omega
      rw [hk, pow_succ]; ring
    have hpow2 : s * s ^ (k - j - 1) = s ^ (k - j) := by
      calc s * s ^ (k - j - 1) = s ^ ((k - j - 1) + 1) := by rw [pow_succ]; ring
        _ = s ^ (k - j) := by congr 1; omega
    have hpow3 : s ^ 2 * s ^ (k - j - 1) = s * s ^ (k - j) := by
      calc s ^ 2 * s ^ (k - j - 1) = s * (s * s ^ (k - j - 1)) := by ring
        _ = s * s ^ (k - j) := by rw [hpow2]
    have hkj1 : k + 1 - j = (k - j) + 1 := by omega
    rw [hkj1]
    have hpow' : s ^ (k - j + 1) = s * s ^ (k - j) := by rw [pow_succ]; ring
    rw [hpow']
    ring_nf
    rw [hpow3, hpow2]
    ring

lemma boxSigma_scale_succ (d s j : ℕ) (hd : 1 ≤ d) (hj : j < d) :
    boxSigma (d + 1) s (j + 1) =
      (s + 1) ^ j * s ^ (d - j) + (s + 1) * boxSigma d s j := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hface := face_identity_pos j (k - j) s
  have hd : j + 1 + (k - j) + 1 = k + 1 + 1 := by omega
  have hdin : j + (k - j) + 1 = k + 1 := by omega
  rw [hd, hdin] at hface
  rw [hface, boxSigma_scale_s (k + 1) s j (by omega) (by omega)]
  ring


/-! ## Folding small slabs -/

open Finset

lemma card_erase_two {T : Finset ℕ} {i j : ℕ} (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) :
    ((T.erase i).erase j).card = T.card - 2 := by
  have hcard2 : 2 ≤ T.card := by
    have h1 : 1 < T.card := Finset.one_lt_card.mpr ⟨j, hj, i, hi, hij.symm⟩
    omega
  have hj' : j ∈ T.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
  omega

lemma sum_erase_two_add (f : ℕ → ℕ) {T : Finset ℕ} {i j : ℕ}
    (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) :
    f i + f j + ∑ x ∈ (T.erase i).erase j, f x = ∑ x ∈ T, f x := by
  have hj' : j ∈ T.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have h1 := Finset.add_sum_erase T f hi
  have h2 := Finset.add_sum_erase (T.erase i) f hj'
  omega

lemma mem_erase_two_of_mem {T : Finset ℕ} {i j x : ℕ} (hx : x ∈ T)
    (hxi : x ≠ i) (hxj : x ≠ j) : x ∈ (T.erase i).erase j := by
  exact Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hx⟩⟩

lemma smallcard_le_one_of_not_lt_two (T : Finset ℕ) (a : ℕ → ℕ) (I : ℕ)
    (h : ¬ 2 ≤ (T.filter (fun x => a x < I)).card) :
    (T.filter (fun x => a x < I)).card ≤ 1 := by omega

/-- One-step fold: if there are at least two slabs below the closed cap `I`,
replace two of them by one slab (or by a residual plus the cap), preserving the
sum and the maximum `a0 > I`, not increasing the `σ_d` sum or the cardinality,
and strictly decreasing the number of slabs below `I`. -/
lemma fold_step_exists {d I a0 : ℕ} (hd : 1 ≤ d) (hLR1 : LR1 d) (hLR2 : LR2 d)
    (hIpos : 1 ≤ I) (hIlt : I < a0)
    (hIclosed : ∃ t, d ≤ t ∧ chainSize d t = I)
    {T : Finset ℕ} (hT : T.Nonempty) (a : ℕ → ℕ)
    (hpos : ∀ x ∈ T, 1 ≤ a x)
    (hmax : T.sup' hT a = a0)
    (hsmall : 2 ≤ (T.filter (fun x => a x < I)).card) :
    ∃ (T' : Finset ℕ) (a' : ℕ → ℕ),
      T'.Nonempty ∧ (∀ x ∈ T', 1 ≤ a' x) ∧
      (∀ x ∈ T', a' x ≤ a0) ∧ (∃ m ∈ T', a' m = a0) ∧
      (∑ x ∈ T', a' x) = ∑ x ∈ T, a x ∧
      (∑ x ∈ T', sigma d (a' x)) ≤ ∑ x ∈ T, sigma d (a x) ∧
      T'.card ≤ T.card ∧
      (T'.filter (fun x => a' x < I)).card <
        (T.filter (fun x => a x < I)).card := by
  obtain ⟨m, hmT, hmval0⟩ := Finset.exists_mem_eq_sup T hT a
  have hmval : a m = a0 := by
    rw [← hmax, Finset.sup'_eq_sup hT a, hmval0]
  have hm_le : ∀ x ∈ T, a x ≤ a0 := by
    intro x hx
    rw [← hmax]
    exact Finset.le_sup' a hx
  obtain ⟨i, hiS, j, hjS, hij⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (T.filter (fun x => a x < I)).card)
  have hilt_i : a i < I := (Finset.mem_filter.mp hiS).2
  have hilt_j : a j < I := (Finset.mem_filter.mp hjS).2
  have hiT : i ∈ T := (Finset.mem_filter.mp hiS).1
  have hjT : j ∈ T := (Finset.mem_filter.mp hjS).1
  have hmi : m ≠ i := by intro h; subst h; omega
  have hmj : m ≠ j := by intro h; subst h; omega
  have hmi' : i ≠ m := Ne.symm hmi
  have hmj' : j ≠ m := Ne.symm hmj
  set t0 := T.max' hT + 1 with ht0def
  have ht0_not : t0 ∉ T := by
    intro h
    have := Finset.le_max' T t0 h
    omega
  have hm_erased : m ∈ (T.erase i).erase j :=
    mem_erase_two_of_mem hmT hmi hmj
  have hsum_split := sum_erase_two_add a hiT hjT hij
  have hsig_split := sum_erase_two_add (fun x => sigma d (a x)) hiT hjT hij
  have hcard_erased := card_erase_two hiT hjT hij
  have hsmall_orig2 : 2 ≤ (T.filter (fun x => a x < I)).card := hsmall
  rcases le_or_gt (a i + a j) I with hle | hgt
  · -- fold into a single slab `a i + a j ≤ I`
    let T' : Finset ℕ := insert t0 ((T.erase i).erase j)
    let a' : ℕ → ℕ := fun x => if x = t0 then a i + a j else a x
    have ht0_mem : t0 ∈ T' := Finset.mem_insert_self _ _
    have hT'ne : T'.Nonempty := ⟨t0, ht0_mem⟩
    have ht0_not_erased : t0 ∉ (T.erase i).erase j := by
      intro h
      exact ht0_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hpos' : ∀ x ∈ T', 1 ≤ a' x := by
      intro x hx
      by_cases hx0 : x = t0
      · simp only [a', hx0, if_true]
        have := hpos i hiT; have := hpos j hjT; omega
      · simp only [a', hx0, if_false]
        have hxold : x ∈ (T.erase i).erase j :=
          (Finset.mem_insert.mp hx).resolve_left hx0
        exact hpos x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxold))
    have hmaxle' : ∀ x ∈ T', a' x ≤ a0 := by
      intro x hx
      by_cases hx0 : x = t0
      · simp only [a', hx0, if_true]; omega
      · simp only [a', hx0, if_false]
        have hxold : x ∈ (T.erase i).erase j :=
          (Finset.mem_insert.mp hx).resolve_left hx0
        exact hm_le x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxold))
    have hmaxmem' : ∃ x ∈ T', a' x = a0 := by
      refine ⟨m, ?_, ?_⟩
      · exact Finset.mem_insert.mpr (Or.inr hm_erased)
      · have hmne : m ≠ t0 := by
          intro h; apply ht0_not; rw [← h]; exact hmT
        simp [a', hmne, hmval]
    have hsum' : (∑ x ∈ T', a' x) = ∑ x ∈ T, a x := by
      rw [show T' = insert t0 ((T.erase i).erase j) from rfl,
        Finset.sum_insert ht0_not_erased]
      have ht0val : a' t0 = a i + a j := by simp [a']
      rw [ht0val]
      have hrest : ∑ x ∈ (T.erase i).erase j, a' x =
          ∑ x ∈ (T.erase i).erase j, a x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxt0 : x ≠ t0 := fun h => ht0_not_erased (h ▸ hx)
        simp [a', hxt0]
      rw [hrest]
      omega
    have hsig' : (∑ x ∈ T', sigma d (a' x)) ≤ ∑ x ∈ T, sigma d (a x) := by
      rw [show T' = insert t0 ((T.erase i).erase j) from rfl,
        Finset.sum_insert ht0_not_erased]
      have hrest : ∑ x ∈ (T.erase i).erase j, sigma d (a' x) =
          ∑ x ∈ (T.erase i).erase j, sigma d (a x) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxt0 : x ≠ t0 := fun h => ht0_not_erased (h ▸ hx)
        simp [a', hxt0]
      rw [hrest]
      have hnew : sigma d (a i + a j) < sigma d (a i) + sigma d (a j) :=
        hLR2 (a i) (a j) (hpos i hiT) (hpos j hjT)
      have ht0val : a' t0 = a i + a j := by simp [a']
      rw [ht0val]
      omega
    have hcard' : T'.card ≤ T.card := by
      change (insert t0 ((T.erase i).erase j)).card ≤ T.card
      have hTcard2 : 2 ≤ T.card := by
        have h1 : (T.filter (fun x => a x < I)).card ≤ T.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        omega
      have hci := Finset.card_insert_le t0 ((T.erase i).erase j)
      omega
    have hsmall' : (T'.filter (fun x => a' x < I)).card <
        (T.filter (fun x => a x < I)).card := by
      let p : ℕ → Prop := fun x => a' x < I
      let p0 : ℕ → Prop := fun x => a x < I
      have hEfilt : ((T.erase i).erase j).filter p =
          ((T.filter p0).erase i).erase j := by
        have hcongr : ∀ x ∈ (T.erase i).erase j, p x ↔ p0 x := by
          intro x hx
          have hxt0 : x ≠ t0 := fun h => ht0_not_erased (h ▸ hx)
          simp [p, p0, a', hxt0]
        rw [Finset.filter_congr hcongr]
        rw [Finset.filter_erase p0 j (T.erase i), Finset.filter_erase p0 i T]
      have hp0card : (T.filter p0).card =
          (T.filter (fun x => a x < I)).card := rfl
      have hcardE : (((T.filter p0).erase i).erase j).card =
          (T.filter p0).card - 2 :=
        card_erase_two hiS hjS hij
      have hT'filt1 : T' = insert t0 ((T.erase i).erase j) := rfl
      rw [hT'filt1, Finset.filter_insert]
      by_cases hpt : p t0
      · rw [if_pos hpt]
        have ht0_not_filt : t0 ∉ ((T.erase i).erase j).filter p := by
          intro h
          exact ht0_not_erased (Finset.mem_of_mem_filter t0 h)
        rw [Finset.card_insert_of_notMem ht0_not_filt, hEfilt, hcardE]
        omega
      · rw [if_neg hpt, hEfilt, hcardE]
        omega
    refine ⟨T', a', hT'ne, hpos', hmaxle', hmaxmem', hsum', hsig', hcard', hsmall'⟩
  · -- fold into residual `a i + a j - I` and the cap `I`
    set y := a i + a j - I with hydef
    have hypos : 1 ≤ y := by omega
    have hylt : y < I := by omega
    have hyi : y < a i := by omega
    have hyj : y < a j := by omega
    have hyle_i : y ≤ a i := by omega
    have hyle_j : y ≤ a j := by omega
    let t1 : ℕ := t0 + 1
    have ht1_not : t1 ∉ T := by
      intro h
      have h1 := Finset.le_max' T t1 h
      omega
    have ht0_ne_t1 : t0 ≠ t1 := by omega
    let T' : Finset ℕ := insert t0 (insert t1 ((T.erase i).erase j))
    let a' : ℕ → ℕ := fun x =>
      if x = t0 then y else if x = t1 then I else a x
    have ht0_mem : t0 ∈ T' := Finset.mem_insert_self _ _
    have hT'ne : T'.Nonempty := ⟨t0, ht0_mem⟩
    have ht0_not_erased : t0 ∉ (T.erase i).erase j := by
      intro h
      exact ht0_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have ht1_not_erased : t1 ∉ (T.erase i).erase j := by
      intro h
      exact ht1_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have ht0_not_insert1 : t0 ∉ insert t1 ((T.erase i).erase j) := by
      intro h
      rcases Finset.mem_insert.mp h with h0 | h0
      · exact ht0_ne_t1 h0
      · exact ht0_not_erased h0
    have hpos' : ∀ x ∈ T', 1 ≤ a' x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · simp only [a', if_true]; exact hypos
      · rcases Finset.mem_insert.mp hx1 with rfl | hxold
        · simp only [a', ht0_ne_t1.symm, if_false, if_true]; exact hIpos
        · have hx0 : x ≠ t0 := by
            intro h
            subst h
            exact ht0_not_erased hxold
          have hx1 : x ≠ t1 := by
            intro h
            subst h
            exact ht1_not_erased hxold
          simp only [a', hx0, hx1, if_false]
          exact hpos x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxold))
    have hmaxle' : ∀ x ∈ T', a' x ≤ a0 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · simp only [a', if_true]; omega
      · rcases Finset.mem_insert.mp hx1 with rfl | hxold
        · simp only [a', ht0_ne_t1.symm, if_false, if_true]; omega
        · have hx0 : x ≠ t0 := by
            intro h
            subst h
            exact ht0_not_erased hxold
          have hx1 : x ≠ t1 := by
            intro h
            subst h
            exact ht1_not_erased hxold
          simp only [a', hx0, hx1, if_false]
          exact hm_le x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxold))
    have hmaxmem' : ∃ x ∈ T', a' x = a0 := by
      refine ⟨m, ?_, ?_⟩
      · rw [Finset.mem_insert]
        right; rw [Finset.mem_insert]
        right; exact hm_erased
      · have hm0 : m ≠ t0 := by
          intro h; apply ht0_not; rw [← h]; exact hmT
        have hm1 : m ≠ t1 := by
          intro h; apply ht1_not; rw [← h]; exact hmT
        simp [a', hm0, hm1, hmval]
    have hsum' : (∑ x ∈ T', a' x) = ∑ x ∈ T, a x := by
      rw [show T' = insert t0 (insert t1 ((T.erase i).erase j)) from rfl,
        Finset.sum_insert ht0_not_insert1, Finset.sum_insert ht1_not_erased]
      have ht0val : a' t0 = y := by simp [a']
      have ht1val : a' t1 = I := by simp [a', ht0_ne_t1.symm]
      rw [ht0val, ht1val]
      have hrest : ∑ x ∈ (T.erase i).erase j, a' x =
          ∑ x ∈ (T.erase i).erase j, a x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx0 : x ≠ t0 := fun h => ht0_not_erased (h ▸ hx)
        have hx1 : x ≠ t1 := fun h => ht1_not_erased (h ▸ hx)
        simp [a', hx0, hx1]
      rw [hrest]
      omega
    have hsig' : (∑ x ∈ T', sigma d (a' x)) ≤ ∑ x ∈ T, sigma d (a x) := by
      rw [show T' = insert t0 (insert t1 ((T.erase i).erase j)) from rfl,
        Finset.sum_insert ht0_not_insert1, Finset.sum_insert ht1_not_erased]
      have ht0val : a' t0 = y := by simp [a']
      have ht1val : a' t1 = I := by simp [a', ht0_ne_t1.symm]
      rw [ht0val, ht1val]
      have hrest : ∑ x ∈ (T.erase i).erase j, sigma d (a' x) =
          ∑ x ∈ (T.erase i).erase j, sigma d (a x) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx0 : x ≠ t0 := fun h => ht0_not_erased (h ▸ hx)
        have hx1 : x ≠ t1 := fun h => ht1_not_erased (h ▸ hx)
        simp [a', hx0, hx1]
      rw [hrest]
      have hLR : sigma d y + sigma d I ≤ sigma d (a i) + sigma d (a j) := by
        rcases le_total (a i) (a j) with hleij | hleji
        · have := hLR1 y I (a i) (a j) hyle_i hleij (by omega) (by omega) hIclosed
          simpa using this
        · have := hLR1 y I (a j) (a i) hyle_j hleji (by omega) (by omega) hIclosed
          omega
      omega
    have hcard' : T'.card ≤ T.card := by
      change (insert t0 (insert t1 ((T.erase i).erase j))).card ≤ T.card
      have hTcard2 : 2 ≤ T.card := by
        have h1 : (T.filter (fun x => a x < I)).card ≤ T.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        omega
      have h1 := Finset.card_insert_le t0 (insert t1 ((T.erase i).erase j))
      have h2 := Finset.card_insert_le t1 ((T.erase i).erase j)
      omega
    have hsmall' : (T'.filter (fun x => a' x < I)).card <
        (T.filter (fun x => a x < I)).card := by
      let p : ℕ → Prop := fun x => a' x < I
      let p0 : ℕ → Prop := fun x => a x < I
      have hEfilt : ((T.erase i).erase j).filter p =
          ((T.filter p0).erase i).erase j := by
        have hcongr : ∀ x ∈ (T.erase i).erase j, p x ↔ p0 x := by
          intro x hx
          have hx0 : x ≠ t0 := fun h => ht0_not_erased (h ▸ hx)
          have hx1 : x ≠ t1 := fun h => ht1_not_erased (h ▸ hx)
          simp [p, p0, a', hx0, hx1]
        rw [Finset.filter_congr hcongr]
        rw [Finset.filter_erase p0 j (T.erase i), Finset.filter_erase p0 i T]
      have hp0card : (T.filter p0).card =
          (T.filter (fun x => a x < I)).card := rfl
      have hcardE : (((T.filter p0).erase i).erase j).card =
          (T.filter p0).card - 2 :=
        card_erase_two hiS hjS hij
      have hpt : p t0 := by simp [p, a']; exact hylt
      have hp1 : ¬ p t1 := by
        simp [p, a', ht0_ne_t1.symm, hIlt]
      have hT'filt : T'.filter p =
          insert t0 (((T.erase i).erase j).filter p) := by
        change (insert t0 (insert t1 ((T.erase i).erase j))).filter p = _
        rw [Finset.filter_insert, if_pos hpt]
        congr 1
        rw [Finset.filter_insert, if_neg hp1]
      rw [hT'filt, hEfilt]
      have ht0_not_filt : t0 ∉ ((T.filter p0).erase i).erase j := by
        intro h
        have h1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
        exact ht0_not (Finset.mem_of_mem_filter t0 h1)
      rw [Finset.card_insert_of_notMem ht0_not_filt, hcardE]
      omega
    refine ⟨T', a', hT'ne, hpos', hmaxle', hmaxmem', hsum', hsig', hcard', hsmall'⟩


/-- Iterating the fold leaves at most one slab below `I`. -/
lemma fold_normal_exists {d I a0 : ℕ} (hd : 1 ≤ d) (hLR1 : LR1 d) (hLR2 : LR2 d)
    (hIpos : 1 ≤ I) (hIlt : I < a0)
    (hIclosed : ∃ t, d ≤ t ∧ chainSize d t = I)
    {T : Finset ℕ} (hT : T.Nonempty) (a : ℕ → ℕ)
    (hpos : ∀ x ∈ T, 1 ≤ a x)
    (hmax : T.sup' hT a = a0) :
    ∃ (T' : Finset ℕ) (a' : ℕ → ℕ),
      T'.Nonempty ∧ (∀ x ∈ T', 1 ≤ a' x) ∧
      (∀ x ∈ T', a' x ≤ a0) ∧ (∃ m ∈ T', a' m = a0) ∧
      (∑ x ∈ T', a' x) = ∑ x ∈ T, a x ∧
      (∑ x ∈ T', sigma d (a' x)) ≤ ∑ x ∈ T, sigma d (a x) ∧
      T'.card ≤ T.card ∧
      (T'.filter (fun x => a' x < I)).card ≤ 1 := by
  obtain ⟨m, hmT, hmval0⟩ := Finset.exists_mem_eq_sup T hT a
  have hmval : a m = a0 := by
    rw [← hmax, Finset.sup'_eq_sup hT a, hmval0]
  have hmaxle : ∀ x ∈ T, a x ≤ a0 := by
    intro x hx
    rw [← hmax]
    exact Finset.le_sup' a hx
  have hmaxmem : ∃ m ∈ T, a m = a0 := ⟨m, hmT, hmval⟩
  suffices H : ∀ n (T : Finset ℕ) (a : ℕ → ℕ),
      (T.filter (fun x => a x < I)).card = n →
      T.Nonempty → (∀ x ∈ T, 1 ≤ a x) →
      (∀ x ∈ T, a x ≤ a0) → (∃ m ∈ T, a m = a0) →
      ∃ (T' : Finset ℕ) (a' : ℕ → ℕ),
        T'.Nonempty ∧ (∀ x ∈ T', 1 ≤ a' x) ∧
        (∀ x ∈ T', a' x ≤ a0) ∧ (∃ m ∈ T', a' m = a0) ∧
        (∑ x ∈ T', a' x) = ∑ x ∈ T, a x ∧
        (∑ x ∈ T', sigma d (a' x)) ≤ ∑ x ∈ T, sigma d (a x) ∧
        T'.card ≤ T.card ∧
        (T'.filter (fun x => a' x < I)).card ≤ 1 by
    exact H _ T a rfl hT hpos hmaxle hmaxmem
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T a hn hT hpos hmaxle hmaxmem
    by_cases hsmall : (T.filter (fun x => a x < I)).card ≤ 1
    · exact ⟨T, a, hT, hpos, hmaxle, hmaxmem, rfl, le_refl _, le_refl _, hsmall⟩
    · have hsmall2 : 2 ≤ (T.filter (fun x => a x < I)).card := by omega
      have hsup : T.sup' hT a = a0 := by
        apply le_antisymm
        · exact Finset.sup'_le hT a hmaxle
        · obtain ⟨m', hm'T, hm'eq⟩ := hmaxmem
          rw [← hm'eq]
          exact Finset.le_sup' a hm'T
      obtain ⟨T1, a1, hT1, hpos1, hmaxle1, hmaxmem1, hsum1, hsig1, hcard1, hsmall1⟩ :=
        fold_step_exists hd hLR1 hLR2 hIpos hIlt hIclosed hT a hpos hsup hsmall2
      have hsmall1lt : (T1.filter (fun x => a1 x < I)).card < n := by
        rw [← hn]
        exact hsmall1
      obtain ⟨T2, a2, hT2, hpos2, hmaxle2, hmaxmem2, hsum2, hsig2, hcard2, hsmall2'⟩ :=
        ih _ hsmall1lt T1 a1 rfl hT1 hpos1 hmaxle1 hmaxmem1
      refine ⟨T2, a2, hT2, hpos2, hmaxle2, hmaxmem2, ?_, ?_, ?_, hsmall2'⟩
      · rw [hsum2, hsum1]
      · exact le_trans hsig2 hsig1
      · exact le_trans hcard2 hcard1


lemma sum_sigma_of_card_le_one {d : ℕ} {S : Finset ℕ} {a : ℕ → ℕ}
    (h : S.card ≤ 1) :
    (∑ x ∈ S, sigma d (a x)) = sigma d (∑ x ∈ S, a x) := by
  rcases lt_or_eq_of_le h with h0 | h1
  · have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS; simp [sigma_zero]
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    simp [sigma_zero]

lemma foldr_max_map_eq_sup' {T : Finset ℕ} (hT : T.Nonempty) (f : ℕ → ℕ)
    (hpos : ∀ x ∈ T, 1 ≤ f x) :
    (T.toList.map f).foldr max 0 = T.sup' hT f := by
  have hne : T.toList.map f ≠ [] := by
    obtain ⟨x, hx⟩ := hT
    intro hnil
    have : f x ∈ T.toList.map f := by
      rw [List.mem_map]
      exact ⟨x, Finset.mem_toList.mpr hx, rfl⟩
    rw [hnil] at this
    simp at this
  have hposmap : ∀ y ∈ T.toList.map f, 1 ≤ y := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hpos x (Finset.mem_toList.mp hx)
  apply le_antisymm
  · have hvmem : (T.toList.map f).foldr max 0 ∈ T.toList.map f :=
      fz_foldr_max_mem _ hne hposmap
    rw [List.mem_map] at hvmem
    obtain ⟨x, hx, hfx⟩ := hvmem
    rw [← hfx]
    exact Finset.le_sup' f (Finset.mem_toList.mp hx)
  · apply Finset.sup'_le hT
    intro x hx
    have hxmem : f x ∈ T.toList.map f :=
      List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩
    exact fz_le_foldr_max _ (f x) hxmem

lemma toList_toFinset_eq (T : Finset ℕ) : T.toList.toFinset = T := by
  ext x
  simp [Finset.mem_toList]

/-- Finset form of the list theorem `TList`. -/
lemma TList_finset {d : ℕ} (hTd : TList d) :
    ∀ {T : Finset ℕ} (hT : T.Nonempty) (f : ℕ → ℕ),
      (∀ x ∈ T, 1 ≤ f x) →
      sigma (d + 1) (∑ x ∈ T, f x) ≤
        T.sup' hT f + ∑ x ∈ T, sigma d (f x) := by
  intro T hT f hpos
  let l : List ℕ := T.toList.map f
  have hThe : l ≠ [] := by
    obtain ⟨x, hx⟩ := hT
    intro hnil
    have hmem : f x ∈ l := by
      rw [List.mem_map]
      exact ⟨x, Finset.mem_toList.mpr hx, rfl⟩
    rw [hnil] at hmem; simp at hmem
  have hlpos : ∀ y ∈ l, 1 ≤ y := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hpos x (Finset.mem_toList.mp hx)
  have h := hTd l hThe hlpos
  have hsum : l.sum = ∑ x ∈ T, f x := by
    have := List.sum_toFinset f (Finset.nodup_toList T)
    simpa [l, toList_toFinset_eq] using this.symm
  have hsig : (l.map (sigma d)).sum = ∑ x ∈ T, sigma d (f x) := by
    have hmap : l.map (sigma d) = T.toList.map (fun x => sigma d (f x)) := by
      simp [l, List.map_map]
    rw [hmap]
    have := List.sum_toFinset (fun x => sigma d (f x)) (Finset.nodup_toList T)
    simpa [toList_toFinset_eq] using this.symm
  have hmax := foldr_max_map_eq_sup' hT f hpos
  rw [hsum, hsig, hmax] at h
  exact h


/-! ## Shell and closed-box helpers for the short-list induction -/

lemma sigma_init_shell_T {d u z : ℕ} (hd : 1 ≤ d) (hu : d ≤ u)
    (hz : z ≤ fsz d u) :
    sigma d (chainSize d u + z) =
      sigma d (chainSize d u) + sigma (d - 1) z := by
  rcases lt_or_ge d 2 with hlt | hge
  · have hd1 : d = 1 := by omega
    subst hd1
    have hIpos : chainSize 1 u ≠ 0 := by
      have := chainSize_pos (by omega) hu
      omega
    have hsumpos : chainSize 1 u + z ≠ 0 := by omega
    simp [sigma, hIpos, hsumpos, sigma_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    have hsucc := chainSize_succ_eq (N := k + 2) (t := u) (by omega)
    have hxle : chainSize (k + 2) u + z ≤ chainSize (k + 2) (u + 1) := by
      rw [hsucc]; omega
    have hxge : chainSize (k + 2) u ≤ chainSize (k + 2) u + z := Nat.le_add_right _ _
    have h := sigma_shell (n := k) (t := u) (x := chainSize (k + 2) u + z)
      (by omega) hxge hxle
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    simpa [Nat.add_sub_cancel_left] using h

lemma fsz_mul_eq_T {d s j : ℕ} (hj : j < d) (hs : 1 ≤ s) :
    s * fsz d (d * s + j) = chainSize d (d * s + j) := by
  have hd : 0 < d := by omega
  rw [chainSize_eq hd hj, fsz_eq hd hj]
  have hexp : d - 1 - j + 1 = d - j := by omega
  rw [← hexp, pow_succ]
  ring

lemma sigma_closed_box_T {d s j : ℕ} (hd : 1 ≤ d) (hj : j < d) (hs : 1 ≤ s) :
    sigma d (chainSize d (d * s + j)) = boxSigma d s j := by
  rw [sigma_closed (by omega) (by nlinarith), bsig_eq (by omega) hj]

lemma sigma_scale_s_T {d s j : ℕ} (hd : 1 ≤ d) (hj : j < d) (hs : 1 ≤ s) :
    sigma (d + 1) (s * chainSize d (d * s + j)) =
      chainSize d (d * s + j) + s * sigma d (chainSize d (d * s + j)) := by
  set I := chainSize d (d * s + j)
  have hIeq : I = (s + 1) ^ j * s ^ (d - j) := chainSize_eq (by omega) hj
  have hS : s * I = chainSize (d + 1) ((d + 1) * s + j) := by
    rw [show s * I = I * s by ring, hIeq, chainSize_eq (by omega) (by omega)]
    rw [show d + 1 - j = d - j + 1 by omega, pow_succ]
    ring
  rw [hS, sigma_closed_box_T (d := d + 1) (s := s) (j := j) (by omega) (by omega) hs,
    sigma_closed_box_T hd hj hs, hIeq]
  exact boxSigma_scale_s d s j hd hj

lemma sigma_scale_s1_T {d s j : ℕ} (hd : 1 ≤ d) (hj : j < d) (hs : 1 ≤ s) :
    sigma (d + 1) ((s + 1) * chainSize d (d * s + j)) =
      chainSize d (d * s + j) + (s + 1) * sigma d (chainSize d (d * s + j)) := by
  set I := chainSize d (d * s + j)
  have hIeq : I = (s + 1) ^ j * s ^ (d - j) := chainSize_eq (by omega) hj
  have hS : (s + 1) * I = chainSize (d + 1) ((d + 1) * s + (j + 1)) := by
    rw [hIeq, chainSize_eq (by omega) (by omega)]
    rw [show d + 1 - (j + 1) = d - j by omega]
    ring
  have hj1 : j + 1 < d + 1 := by omega
  rw [hS, sigma_closed_box_T (d := d + 1) (s := s) (j := j + 1) (by omega) hj1 hs,
    sigma_closed_box_T hd hj hs, hIeq]
  exact boxSigma_scale_succ d s j hd hj

lemma sigma_add_le_T {d a b : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    sigma d (a + b) ≤ sigma d a + sigma d b :=
  (LR_all d hd).2 a b ha hb |>.le

lemma sigma_add_le_zero_T {d a b : ℕ} (hd : 1 ≤ d) :
    sigma d (a + b) ≤ sigma d a + sigma d b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [sigma_zero]
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [sigma_zero]
    · exact sigma_add_le_T hd ha hb

/-- Number of slabs allowed in the short-list regime with maximum size `a0`. -/
def shortBound (d a0 : ℕ) : ℕ :=
  if a0 ≤ 1 then 1 else chainIdx d (a0 - 1) / d + 1

lemma shortBound_eq {d a0 : ℕ} (ha0 : 2 ≤ a0) :
    shortBound d a0 = chainIdx d (a0 - 1) / d + 1 := by
  unfold shortBound
  rw [if_neg (by omega)]

lemma shortBound_one (d : ℕ) : shortBound d 1 = 1 := by
  unfold shortBound; simp


lemma mul_sub_one_eq_T {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) :
    d * s - 1 = d * (s - 1) + (d - 1) := by
  have h1 : d * s = d * (s - 1) + d := by
    calc d * s = d * ((s - 1) + 1) := by rw [Nat.sub_add_cancel hs]
      _ = d * (s - 1) + d * 1 := by rw [Nat.mul_add]
      _ = d * (s - 1) + d := by rw [Nat.mul_one]
  rw [h1, Nat.add_sub_assoc hd]

lemma chainSize_mul_T {d s : ℕ} (hd : 0 < d) :
    chainSize d (d * s) = s ^ d := by
  have h := chainSize_eq hd (n := d) (s := s) (i := 0) hd
  simpa using h

lemma shortBound_ge_s {d s j : ℕ} (hd : 1 ≤ d) (hj : j < d) (hs : 1 ≤ s) :
    s ≤ shortBound d (chainSize d (d * s + j)) := by
  have hdpos : 0 < d := by omega
  set u := d * s + j with hu
  set I := chainSize d u with hIdef
  have hFpos : 1 ≤ fsz d u := by
    rw [hu, fsz_eq hdpos hj]
    exact Nat.mul_pos (pow_pos (by omega) _) (pow_pos hs _)
  have hI_eq_sF : I = s * fsz d u := by
    rw [hIdef, hu]
    exact (fsz_mul_eq_T hj hs).symm
  have hIge_s : s ≤ I := by
    rw [hI_eq_sF]
    calc s = s * 1 := by ring
      _ ≤ s * fsz d u := Nat.mul_le_mul_left _ hFpos
  by_cases hIle : I ≤ 1
  · have hs1 : s = 1 := by omega
    have hb : shortBound d I = 1 := by
      unfold shortBound
      rw [if_pos hIle]
    omega
  · have hIge2 : 2 ≤ I := by omega
    rw [shortBound_eq (d := d) (a0 := I) hIge2, hIdef]
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      have hs2 : 2 ≤ s := by
        by_contra hlt
        have hsle : s ≤ 1 := by omega
        have hspos : s = 1 := by omega
        subst hspos
        have hI1 : I = 1 := by
          rw [hIdef, hu, show d * 1 + 0 = d by ring, chainSize_n hdpos]
        omega
      set t := d * s - 1 with htdef
      have htpar : t = d * (s - 1) + (d - 1) := by
        rw [htdef]; exact mul_sub_one_eq_T hd hs
      have ht_ge : d ≤ t := by
        rw [htpar]
        have hmul : d ≤ d * (s - 1) := by
          calc d = d * 1 := by ring
            _ ≤ d * (s - 1) := Nat.mul_le_mul_left d (by omega)
        omega
      have htdiv : t / d = s - 1 := by
        rw [htpar, Nat.mul_add_div hdpos, Nat.div_eq_of_lt (by omega)]
        simp
      have hchain_t : chainSize d t = s ^ (d - 1) * (s - 1) := by
        rw [htpar, chainSize_eq hdpos (by omega : d - 1 < d)]
        rw [Nat.sub_add_cancel hs, show d - (d - 1) = 1 by omega, pow_one]
      have hIval : I = s ^ d := by
        rw [hIdef, hu, show d * s + 0 = d * s by omega, chainSize_mul_T hdpos]
      have ht_le : chainSize d t ≤ I - 1 := by
        rw [hchain_t, hIval]
        have hApos : 1 ≤ s ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
        have hsd : s ^ d = s ^ (d - 1) * s := by
          obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
          rw [hk, show k + 1 - 1 = k by omega, pow_succ]
        have hstep : s ^ (d - 1) * (s - 1) + 1 ≤ s ^ (d - 1) * s := by
          have hs1 : s = (s - 1) + 1 := by omega
          calc s ^ (d - 1) * (s - 1) + 1
              ≤ s ^ (d - 1) * (s - 1) + s ^ (d - 1) :=
                Nat.add_le_add_left hApos _
            _ = s ^ (d - 1) * ((s - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = s ^ (d - 1) * s := by rw [Nat.sub_add_cancel hs]
        omega
      have ht_lt : I - 1 < chainSize d (t + 1) := by
        have ht1 : t + 1 = d * s := by omega
        have hcs : chainSize d (d * s) = I := by
          rw [show d * s = u by omega, hIdef]
        rw [ht1, hcs]; omega
      have hidx : chainIdx d (I - 1) = t := chainIdx_eq hdpos ht_ge ht_le ht_lt
      change chainIdx d (I - 1) / d + 1 ≥ s
      rw [hidx, htdiv]
      omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hjp : j' < d := by omega
      have hspos : 1 ≤ s := hs
      set t := u - 1 with htdef
      have ht_eq : t = d * s + j' := by rw [htdef, hu]; omega
      have ht_ge : d ≤ t := by rw [ht_eq]; nlinarith
      have htdiv : t / d = s := by
        rw [ht_eq, Nat.mul_add_div hdpos, Nat.div_eq_of_lt (by omega)]
        simp
      have hsucc : chainSize d u = chainSize d t + fsz d t := by
        have hstep := chainSize_succ_eq (N := d) (t := t) hdpos
        have htu : t + 1 = u := by omega
        rwa [htu] at hstep
      have hFpos_t : 1 ≤ fsz d t := by
        rw [ht_eq, fsz_eq hdpos hjp]
        exact Nat.mul_pos (pow_pos (by omega) _) (pow_pos hspos _)
      have ht_le : chainSize d t ≤ I - 1 := by
        have hpos : 1 ≤ fsz d t := hFpos_t
        omega
      have ht_lt : I - 1 < chainSize d (t + 1) := by
        have htu : t + 1 = u := by omega
        rw [htu, ← hIdef]
        omega
      have hidx : chainIdx d (I - 1) = t := chainIdx_eq hdpos ht_ge ht_le ht_lt
      change chainIdx d (I - 1) / d + 1 ≥ s
      rw [hidx, htdiv]
      omega


/-- Short-list bound specialized to `M` copies of `I` (with no residual). -/
lemma short_repeat_zero {d I M : ℕ} (hIpos : 1 ≤ I) (hM : 1 ≤ M)
    (hcard : M ≤ shortBound d I)
    (hIH : ∀ {T : Finset ℕ} (hT : T.Nonempty) (a : ℕ → ℕ),
      (∀ x ∈ T, 1 ≤ a x) → T.sup' hT a = I → T.card ≤ shortBound d I →
      sigma (d + 1) (∑ x ∈ T, a x) ≤ I + ∑ x ∈ T, sigma d (a x)) :
    sigma (d + 1) (M * I) ≤ I + M * sigma d I := by
  let T : Finset ℕ := Finset.range M
  let a : ℕ → ℕ := fun _ => I
  have hThe : T.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hpos : ∀ x ∈ T, 1 ≤ a x := fun _ _ => hIpos
  have hsup : T.sup' hThe a = I := by
    apply le_antisymm
    · exact Finset.sup'_le hThe a (fun _ _ => le_refl I)
    · have h0 : 0 ∈ T := Finset.mem_range.mpr (by omega)
      have := Finset.le_sup' a h0
      simpa [a] using this
  have hcardT : T.card ≤ shortBound d I := by simpa [T] using hcard
  have h := hIH hThe a hpos hsup hcardT
  have hsum : (∑ x ∈ T, a x) = M * I := by
    simp [T, a, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsig : (∑ x ∈ T, sigma d (a x)) = M * sigma d I := by
    simp [T, a, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum, hsig] at h
  exact h

/-- Short-list bound specialized to `M` copies of `I` plus one residual `y ∈ (0,I)`. -/
lemma short_repeat_pos {d I M y : ℕ} (hIpos : 1 ≤ I) (hM : 1 ≤ M)
    (hypos : 1 ≤ y) (hylt : y < I)
    (hcard : M + 1 ≤ shortBound d I)
    (hIH : ∀ {T : Finset ℕ} (hT : T.Nonempty) (a : ℕ → ℕ),
      (∀ x ∈ T, 1 ≤ a x) → T.sup' hT a = I → T.card ≤ shortBound d I →
      sigma (d + 1) (∑ x ∈ T, a x) ≤ I + ∑ x ∈ T, sigma d (a x)) :
    sigma (d + 1) (M * I + y) ≤ I + M * sigma d I + sigma d y := by
  let T : Finset ℕ := insert M (Finset.range M)
  let a : ℕ → ℕ := fun x => if x = M then y else I
  have hnot : M ∉ Finset.range M := by simp
  have hThe : T.Nonempty := ⟨M, Finset.mem_insert_self _ _⟩
  have hpos : ∀ x ∈ T, 1 ≤ a x := by
    intro x hx
    by_cases hxM : x = M
    · simp [a, hxM]; exact hypos
    · simp [a, hxM]; exact hIpos
  have hsup : T.sup' hThe a = I := by
    apply le_antisymm
    · apply Finset.sup'_le hThe a
      intro x hx
      by_cases hxM : x = M
      · simp [a, hxM]; omega
      · simp [a, hxM]
    · have h0 : 0 ∈ T := by
        rw [show T = insert M (Finset.range M) from rfl, Finset.mem_insert]
        right; exact Finset.mem_range.mpr (by omega)
      have h0ne : (0 : ℕ) ≠ M := by omega
      have hle := Finset.le_sup' a h0
      have ha0 : a 0 = I := by simp [a, h0ne]
      rwa [ha0] at hle
  have hcardT : T.card ≤ shortBound d I := by
    have hc : T.card = M + 1 := by
      simp [T, Finset.card_insert_of_notMem, hnot]
    omega
  have h := hIH hThe a hpos hsup hcardT
  have hsum : (∑ x ∈ T, a x) = M * I + y := by
    rw [show T = insert M (Finset.range M) from rfl, Finset.sum_insert hnot]
    have hrest : ∑ x ∈ Finset.range M, a x = M * I := by
      have : ∀ x ∈ Finset.range M, a x = I := by
        intro x hx
        have hxlt := Finset.mem_range.mp hx
        have hxne : x ≠ M := by omega
        simp [a, hxne]
      rw [Finset.sum_congr rfl this]
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hrest]
    simp [a]
    omega
  have hsig : (∑ x ∈ T, sigma d (a x)) = sigma d y + M * sigma d I := by
    rw [show T = insert M (Finset.range M) from rfl, Finset.sum_insert hnot]
    have hrest : ∑ x ∈ Finset.range M, sigma d (a x) = M * sigma d I := by
      have : ∀ x ∈ Finset.range M, sigma d (a x) = sigma d I := by
        intro x hx
        have hxlt := Finset.mem_range.mp hx
        have hxne : x ≠ M := by omega
        simp [a, hxne]
      rw [Finset.sum_congr rfl this]
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hrest]
    simp [a]
  rw [hsum, hsig] at h
  omega

end Arrangement

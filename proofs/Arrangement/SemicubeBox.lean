import Arrangement.SemicubeList
import Arrangement.MixedBoxErase

/-!
# Extremal sets just below a semi-cube lie in a symbol-disjoint box

A set of size `M - d` (`M = (s+1)^i s^(K-i)`, `d < s`) with the minimal projection
sum `σ_K(M)` is contained in a disjoint-pool box of size `M` (`d = 0`, any `K ≥ 1`;
`d < s`, `K ≥ 3`).  Consequently `C_max(K, M - d) = (K-1) d`.
-/

namespace Arrangement

lemma card_poolBox {n k : ℕ} (Pbox : Fin k → Finset (Fin n))
    (hdisj : ∀ p q : Fin k, p ≠ q → Disjoint (Pbox p) (Pbox q)) :
    (poolBox Pbox).card = ∏ p, (Pbox p).card := by
  rw [← Fintype.card_piFinset]
  refine Finset.card_bij (fun v _ => v.1) (fun v hv => ?_) (fun v _ w _ h => Subtype.ext h)
    (fun x hx => ?_)
  · exact Fintype.mem_piFinset.mpr (mem_poolBox.mp hv)
  · have hx' := Fintype.mem_piFinset.mp hx
    have hinj : Function.Injective x := by
      intro p q h
      by_contra hpq
      exact Finset.disjoint_left.mp (hdisj p q hpq) (hx' p) (h ▸ hx' q)
    exact ⟨⟨x, hinj⟩, mem_poolBox.mpr hx', rfl⟩

lemma card_poolBox_filter {n k : ℕ} (Pbox : Fin k → Finset (Fin n))
    (hdisj : ∀ p q : Fin k, p ≠ q → Disjoint (Pbox p) (Pbox q))
    (p : Fin k) (t : Fin n) (ht : t ∈ Pbox p) :
    ((poolBox Pbox).filter (fun v => v.1 p = t)).card * (Pbox p).card =
      (poolBox Pbox).card := by
  set Q := Function.update Pbox p {t} with hQ
  have hQsub : ∀ q, Q q ⊆ Pbox q := by
    intro q
    by_cases h : q = p
    · subst h; simpa [hQ] using ht
    · rw [hQ, Function.update_of_ne h]
  have hQd : ∀ a b : Fin k, a ≠ b → Disjoint (Q a) (Q b) := fun a b h =>
    (hdisj a b h).mono (hQsub a) (hQsub b)
  have hfil : (poolBox Pbox).filter (fun v => v.1 p = t) = poolBox Q := by
    ext v
    simp only [Finset.mem_filter, mem_poolBox]
    constructor
    · rintro ⟨h1, h2⟩ q
      by_cases h : q = p
      · subst h; simp [hQ, h2]
      · rw [hQ, Function.update_of_ne h]; exact h1 q
    · intro h
      refine ⟨fun q => hQsub q (h q), ?_⟩
      have := h p
      simpa [hQ] using this
  rw [hfil, card_poolBox Q hQd, card_poolBox Pbox hdisj,
    Fintype.prod_eq_mul_prod_compl p, Fintype.prod_eq_mul_prod_compl p (fun q => (Pbox q).card)]
  have : ∏ q ∈ {p}ᶜ, (Q q).card = ∏ q ∈ {p}ᶜ, (Pbox q).card := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [hQ, Function.update_of_ne (by simpa using hq)]
  rw [this]; simp [hQ, Nat.mul_comm]

/-- The box conclusion. -/
def InBox {n k : ℕ} (S : Finset (ArrVertex n k)) (s M : ℕ) : Prop :=
  ∃ Pbox : Fin k → Finset (Fin n),
    (∀ p q : Fin k, p ≠ q → Disjoint (Pbox p) (Pbox q)) ∧
    (∀ p, s ≤ (Pbox p).card ∧ (Pbox p).card ≤ s + 1) ∧
    (poolBox Pbox).card = M ∧ S ⊆ poolBox Pbox

/-- Pools of size at least `t` with product `t ^ k` all have size `t`. -/
lemma card_eq_of_prod_pow {k t : ℕ} (c : Fin k → ℕ) (ht : 0 < t) (hc : ∀ p, t ≤ c p)
    (hprod : ∏ p, c p = t ^ k) (p : Fin k) : c p = t := by
  by_contra h
  have h1 := Finset.mul_prod_erase Finset.univ c (Finset.mem_univ p)
  have h2 : t ^ (Finset.univ.erase p).card ≤ ∏ q ∈ Finset.univ.erase p, c q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun q _ => hc q)
  have h3 : t * t ^ (Finset.univ.erase p).card = t ^ k := by
    rw [← pow_succ', Finset.card_erase_add_one (Finset.mem_univ p), Finset.card_univ,
      Fintype.card_fin]
  have h4 := Nat.mul_le_mul (show t + 1 ≤ c p by have := hc p; omega) h2
  rw [h1, hprod, Nat.add_mul, one_mul, h3] at h4
  have : 0 < t ^ (Finset.univ.erase p).card := pow_pos ht _
  omega

lemma sum_map_filter_pos {n : ℕ} (f : Fin n → ℕ) (g : ℕ → ℕ) (hg : g 0 = 0) :
    let T := Finset.univ.filter (fun t => 0 < f t)
    (T.toList.map (fun t => g (f t))).sum = ∑ t, g (f t) := by
  intro T
  rw [Finset.sum_map_toList]
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun t _ ht => ?_)
  have : f t = 0 := by simpa [T] using ht
  rw [this, hg]

/-- One slicing step: from the box theorem in dimension `k` to dimension `k+1`. -/
lemma inBox_step {n k s i d : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hi : i < k + 1) (hd : d < s)
    (hdk : d = 0 ∨ 2 ≤ k)
    (IH : ∀ (s' i' : ℕ), 1 ≤ s' → i' < k → ∀ Q : Finset (ArrVertex n k),
      Q.card = (s' + 1) ^ i' * s' ^ (k - i') → sum_unique_roots Q = boxSigma k s' i' →
      InBox Q s' ((s' + 1) ^ i' * s' ^ (k - i')))
    (S : Finset (ArrVertex n (k + 1)))
    (hS : S.card = (s + 1) ^ i * s ^ (k + 1 - i) - d)
    (hU : sum_unique_roots S = boxSigma (k + 1) s i) :
    InBox S s ((s + 1) ^ i * s ^ (k + 1 - i)) := by
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 1 := ⟨k - 1, by omega⟩
  set M := (s + 1) ^ i * s ^ (e + 1 + 1 - i) with hM
  have hMs : s ≤ M := by
    have h1 : s ≤ s ^ (e + 1 + 1 - i) := Nat.le_self_pow (by omega) _
    have h2 : 1 ≤ (s + 1) ^ i := Nat.one_le_pow _ _ (by omega)
    have := Nat.mul_le_mul h2 h1
    omega
  have hSpos : 0 < S.card := by omega
  have hsigS : sigma (e + 1 + 1) S.card = boxSigma (e + 1 + 1) s i := by
    have h := sigma_semicube_sub (e + 1) s i d hi hd
    rw [chainSize_eq (by omega) hi, bsig_eq (by omega) hi] at h
    rw [hS]; exact h
  -- the maximal slice
  have hn : Nonempty (Fin n) := by
    obtain ⟨v, _⟩ := Finset.card_pos.mp hSpos
    exact ⟨v.1 0⟩
  obtain ⟨s0, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun t => (sliceAt S t).card) Finset.univ_nonempty
  have hmax' : ∀ t, (sliceAt S t).card ≤ (sliceAt S s0).card :=
    fun t => hmax t (Finset.mem_univ _)
  set f : Fin n → ℕ := fun t => (sliceAt S t).card with hf
  set T := Finset.univ.filter (fun t => 0 < f t) with hT
  set L := T.toList.map f with hL
  have hfsum : ∑ t, f t = S.card := sum_card_sliceAt S
  have hLsum : L.sum = S.card := by
    have := sum_map_filter_pos f id rfl
    simpa [hL, hT, hfsum] using this
  have hLsig : (L.map (sigma (e + 1))).sum = ∑ t, sigma (e + 1) (f t) := by
    rw [hL, List.map_map]
    exact sum_map_filter_pos f (sigma (e + 1)) (sigma_zero _)
  have hs0pos : 0 < f s0 := by
    by_contra h
    have : ∑ t, f t = 0 := Finset.sum_eq_zero (fun t _ => by
      have h1 : f t ≤ f s0 := hmax' t
      omega)
    omega
  have hmem : f s0 ∈ L :=
    List.mem_map.mpr ⟨s0, by simp [hT, hs0pos], rfl⟩
  have hLb : ∀ x ∈ L, 1 ≤ x ∧ x ≤ f s0 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have : 0 < f t := by simpa [hT] using ht
    exact ⟨this, hmax' t⟩
  -- every term of the deficit decomposition vanishes
  have hdec := sigma_deficit_decomposition S s0 hmax'
  have hT24 := T24_all (e + 2) (by omega) (f s0) L hmem (fun x hx => (hLb x hx).2)
  simp only [show e + 2 - 1 = e + 1 from rfl] at hT24
  rw [hLsum, hLsig] at hT24
  change sum_unique_roots S - sigma (e + 1 + 1) S.card =
    ((projectionPool S).card - f s0) +
      (f s0 + ∑ t, sigma (e + 1) (f t) - sigma (e + 1 + 1) S.card) +
      ∑ t, (sum_unique_roots (sliceAt S t) - sigma (e + 1) (f t)) at hdec
  rw [hU, hsigS, Nat.sub_self] at hdec
  change sigma (e + 1 + 1) S.card ≤ _ at hT24
  rw [hsigS] at hT24
  have hP : (projectionPool S).card ≤ f s0 := by omega
  have hval : f s0 + ∑ t, sigma (e + 1) (f t) = boxSigma (e + 1 + 1) s i := by omega
  have htight : sum_unique_roots (sliceAt S s0) = sigma (e + 1) (f s0) := by
    have h1 : ∑ t, (sum_unique_roots (sliceAt S t) - sigma (e + 1) (f t)) = 0 := by omega
    have h2 := (Finset.sum_eq_zero_iff.mp h1) s0 (Finset.mem_univ _)
    have h3 := sigma_le_sum_unique_roots (sliceAt S s0)
    change sigma (e + 1) (f s0) ≤ _ at h3
    omega
  -- all slices lie in the maximal one
  have hPeq : sliceAt S s0 = projectionPool S :=
    Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s0) hP
  -- the list lemma
  have hrig := list_rigidity e s i d hs hi hd (by omega) (f s0) L hmem hLb
    (by rw [hLsum, hS, hM]) (by rw [hLsig]; exact hval)
  have hLlen : L.length = T.card := by simp [hL]
  rw [hLlen] at hrig
  obtain ⟨hmul, hcount⟩ := hrig
  change f s0 * T.card = M at hmul
  -- the maximal slice is a semi-cube one dimension down
  have key : InBox (sliceAt S s0) s (f s0) ∧
      (T.card = s + 1 → ∀ Pbox : Fin (e + 1) → Finset (Fin n),
        (∀ p, s ≤ (Pbox p).card) → True) := ⟨?_, fun _ _ _ => trivial⟩
  swap
  · have hA : ∀ s' i', 1 ≤ s' → i' < e + 1 → f s0 = (s' + 1) ^ i' * s' ^ (e + 1 - i') →
        sigma (e + 1) (f s0) = boxSigma (e + 1) s' i' ∧
          InBox (sliceAt S s0) s' (f s0) := by
      intro s' i' hs' hi' hfa
      have hsg : sigma (e + 1) (f s0) = boxSigma (e + 1) s' i' := by
        have h := sigma_closed (n := e + 1) (t := (e + 1) * s' + i') (by omega)
          (le_trans (Nat.le_mul_of_pos_right _ hs') (Nat.le_add_right _ _))
        rw [chainSize_eq (by omega) hi', bsig_eq (by omega) hi'] at h
        rw [hfa]; exact h
      refine ⟨hsg, ?_⟩
      rw [hfa]
      exact IH s' i' hs' hi' _ hfa (htight.trans hsg)
    obtain ⟨hsemi, _⟩ := semicube_face (k := e + 1) (s := s) (i := i) hi
    rcases hcount with hH | ⟨hH, hi1⟩
    · rcases Nat.eq_zero_or_pos i with h0 | hipos
      · have hfa : f s0 = (s + 1) ^ 0 * s ^ (e + 1 - 0) := by
          apply Nat.eq_of_mul_eq_mul_right (show 0 < s by omega)
          rw [← hH, hmul, hM, h0, hH]; simp [pow_succ]
        have := (hA s 0 hs (by omega) hfa).2
        exact this
      · rcases Nat.lt_or_ge i (e + 1) with hik | hik
        · have hfa : f s0 = (s + 1) ^ i * s ^ (e + 1 - i) := by
            apply Nat.eq_of_mul_eq_mul_right (show 0 < s by omega)
            rw [← hH, hmul, hM, hH, show e + 1 + 1 - i = e + 1 - i + 1 by omega, pow_succ,
              Nat.mul_assoc]
          exact (hA s i hs hik hfa).2
        · have hie : i = e + 1 := by omega
          have hfa : f s0 = (s + 1 + 1) ^ 0 * (s + 1) ^ (e + 1 - 0) := by
            apply Nat.eq_of_mul_eq_mul_right (show 0 < s by omega)
            rw [← hH, hmul, hM, hH, hie, show e + 1 + 1 - (e + 1) = 1 by omega]; simp
          obtain ⟨Pbox, h1, h2, h3, h4⟩ := (hA (s + 1) 0 (by omega) (by omega) hfa).2
          have hall : ∀ p, (Pbox p).card = s + 1 := by
            refine card_eq_of_prod_pow _ (by omega) (fun p => (h2 p).1) ?_
            rw [← card_poolBox Pbox h1, h3, hfa]; simp
          exact ⟨Pbox, h1, fun p => by rw [hall p]; omega, h3, h4⟩
    · have hl : (if i = 0 then s else s + 1) = s + 1 := ite_eq_right (by omega)
      rw [hl] at hsemi
      have hfa : f s0 = (s + 1) ^ (i - 1) * s ^ (e + 1 - (i - 1)) := by
        apply Nat.eq_of_mul_eq_mul_right (show 0 < s + 1 by omega)
        rw [← hH, hmul, hM, hsemi, hH, Nat.mul_comm]
      exact (hA s (i - 1) hs (by omega) hfa).2
  obtain ⟨⟨Pbox, hdisj, hsize, hbc, hsub⟩, _⟩ := key
  have hbox : sliceAt S s0 = poolBox Pbox :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hbc])
  have hsliceP : ∀ t, sliceAt S t ⊆ poolBox Pbox := fun t => by
    rw [← hbox, hPeq]; exact sliceAt_subset_pool S t
  have hTcard : T.card = s ∨ T.card = s + 1 := by
    rcases hcount with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  -- no slice symbol belongs to a pool
  have hTdisj : ∀ t ∈ T, ∀ p, t ∉ Pbox p := by
    intro t ht p htp
    have havoid : sliceAt S t ⊆ (poolBox Pbox).filter (fun v => ¬ v.1 p = t) := by
      intro q hq
      exact Finset.mem_filter.mpr ⟨hsliceP t hq, sliceAt_avoids S t hq p⟩
    have h1 := Finset.card_le_card havoid
    have h2 := card_poolBox_filter Pbox hdisj p t htp
    have h3 := Finset.card_filter_add_card_filter_not (s := poolBox Pbox) (fun v => v.1 p = t)
    set c := ((poolBox Pbox).filter (fun v => v.1 p = t)).card with hc
    have hfa : (poolBox Pbox).card = f s0 := hbc
    change f t ≤ _ at h1
    -- the deficiencies of the slices add up to `d`
    have hdef : f s0 - f t ≤ d := by
      have hsumd : ∑ u ∈ T, (f s0 - f u) = d := by
        rw [Finset.sum_tsub_distrib _ (fun u _ => hmax' u), Finset.sum_const, smul_eq_mul]
        have : ∑ u ∈ T, f u = S.card := by
          rw [← hfsum]
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun u _ hu => ?_)
          simpa [hT] using hu
        rw [this, Nat.mul_comm, hmul, hS]
        omega
      rw [← hsumd]
      exact Finset.single_le_sum (f := fun u => f s0 - f u) (fun _ _ => Nat.zero_le _) ht
    have hcd : c ≤ d := by omega
    have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h
      · rw [h0, Nat.zero_mul, hfa] at h2; omega
      · exact h
    rcases hdk with h0 | h2k
    · omega
    · have hbig : s * s ≤ f s0 := by
        have hTs : T.card ≤ s + 1 := by omega
        have h4 : s * s * T.card ≤ M := by
          rcases hcount with h | ⟨h, hi1⟩
          · rw [h, hM]
            have h5 : s ^ (e + 1 + 1 - i) * s ^ i = s ^ (e + 2) := by
              rw [← pow_add]; congr 1; omega
            have h6 : s ^ i ≤ (s + 1) ^ i := Nat.pow_le_pow_left (by omega) _
            have h7 : s ^ 3 ≤ s ^ (e + 2) := Nat.pow_le_pow_right hs (by omega)
            have h8 : s * s * s = s ^ 3 := by ring
            have h9 := Nat.mul_le_mul_right (s ^ (e + 1 + 1 - i)) h6
            rw [Nat.mul_comm (s ^ i)] at h9
            omega
          · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
            rw [h, hM, pow_succ (s + 1) j]
            have h5 : s ^ (e + 1 + 1 - (j + 1)) * s ^ j = s ^ (e + 1) := by
              rw [← pow_add]; congr 1; omega
            have h6 : s ^ j ≤ (s + 1) ^ j := Nat.pow_le_pow_left (by omega) _
            have h7 : s ^ 2 ≤ s ^ (e + 1) := Nat.pow_le_pow_right hs (by omega)
            have h8 : s * s = s ^ 2 := by ring
            have h9 := Nat.mul_le_mul_right (s ^ (e + 1 + 1 - (j + 1))) h6
            rw [Nat.mul_comm (s ^ j)] at h9
            have h10 : s * s ≤ (s + 1) ^ j * s ^ (e + 1 + 1 - (j + 1)) := by omega
            calc s * s * (s + 1) ≤ (s + 1) ^ j * s ^ (e + 1 + 1 - (j + 1)) * (s + 1) :=
                  Nat.mul_le_mul_right _ h10
              _ = _ := by ring
        rw [← hmul] at h4
        exact Nat.le_of_mul_le_mul_right h4 (by omega)
      have h5 : c * (Pbox p).card ≤ d * (s + 1) := Nat.mul_le_mul hcd (hsize p).2
      rw [h2, hfa] at h5
      have h6 : (d + 1) * (s + 1) ≤ s * (s + 1) := Nat.mul_le_mul_right _ (by omega)
      have h7 : (d + 1) * (s + 1) = d * (s + 1) + (s + 1) := by ring
      have h8 : s * (s + 1) = s * s + s := by ring
      omega
  -- assemble the box in dimension `k+1`
  set Q : Fin (e + 1 + 1) → Finset (Fin n) := Fin.lastCases T Pbox with hQ
  have hQlast : Q (Fin.last _) = T := by simp [hQ]
  have hQc : ∀ p : Fin (e + 1), Q p.castSucc = Pbox p := fun p => by simp [hQ]
  have hQd : ∀ a b, a ≠ b → Disjoint (Q a) (Q b) := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact absurd rfl hab
      | cast b =>
        rw [hQlast, hQc]
        exact Finset.disjoint_left.mpr (fun t ht => hTdisj t ht b)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        rw [hQlast, hQc]
        exact (Finset.disjoint_left.mpr (fun t ht => hTdisj t ht a)).symm
      | cast b =>
        rw [hQc, hQc]
        exact hdisj a b (fun h => hab (by rw [h]))
  refine ⟨Q, hQd, ?_, ?_, ?_⟩
  · intro p
    induction p using Fin.lastCases with
    | last => rw [hQlast]; omega
    | cast p => rw [hQc]; exact hsize p
  · rw [card_poolBox Q hQd, Fin.prod_univ_castSucc, hQlast]
    simp only [hQc]
    rw [← card_poolBox Pbox hdisj, hbc, hmul]
  · intro v hv
    have hslice : projLast v ∈ sliceAt S (lastSym v) :=
      mem_sliceAt.mpr ⟨v, hv, rfl, rfl⟩
    rw [mem_poolBox]
    intro p
    induction p using Fin.lastCases with
    | last =>
      rw [hQlast]
      have : 0 < f (lastSym v) := Finset.card_pos.mpr ⟨_, hslice⟩
      change lastSym v ∈ T
      simpa [hT] using this
    | cast p =>
      rw [hQc]
      exact mem_poolBox.mp (hsliceP _ hslice) p

/-- **Box rigidity at a semi-cube.** -/
theorem inBox_closed {n : ℕ} : ∀ (k s i : ℕ), 1 ≤ k → 1 ≤ s → i < k →
    ∀ S : Finset (ArrVertex n k), S.card = (s + 1) ^ i * s ^ (k - i) →
      sum_unique_roots S = boxSigma k s i → InBox S s ((s + 1) ^ i * s ^ (k - i)) := by
  intro k s i hk
  induction k, hk using Nat.le_induction generalizing s i with
  | base =>
    intro hs hi S hS _
    obtain rfl : i = 0 := by omega
    simp only [pow_zero, one_mul, Nat.sub_zero, pow_one] at hS ⊢
    set P : Fin 1 → Finset (Fin n) := fun _ => S.image (fun v => v.1 0) with hP
    have hd : ∀ p q : Fin 1, p ≠ q → Disjoint (P p) (P q) :=
      fun p q h => absurd (Subsingleton.elim p q) h
    have hc : (S.image (fun v => v.1 0)).card = s := by
      rw [Finset.card_image_of_injective, hS]
      intro v w h
      exact Subtype.ext (funext fun p => by rw [Subsingleton.elim p 0]; exact h)
    refine ⟨P, hd, fun _ => by simp [hP, hc], by rw [card_poolBox P hd]; simp [hP, hc], ?_⟩
    intro v hv
    rw [mem_poolBox]
    intro p
    rw [Subsingleton.elim p 0]
    exact Finset.mem_image_of_mem _ hv
  | succ k hk ih =>
    intro hs hi S hS hU
    exact inBox_step (d := 0) hk hs hi (by omega) (Or.inl rfl)
      (fun s' i' hs' hi' Q hQ hQU => ih s' i' hs' hi' Q hQ hQU) S (by simpa using hS) hU

/-- **Box containment just below a semi-cube**, `K = k+1 ≥ 3`. -/
theorem inBox_below {n k s i d : ℕ} (hk : 2 ≤ k) (hi : i < k + 1) (hd : d < s)
    (S : Finset (ArrVertex n (k + 1)))
    (hS : S.card = (s + 1) ^ i * s ^ (k + 1 - i) - d)
    (hU : sum_unique_roots S = boxSigma (k + 1) s i) :
    InBox S s ((s + 1) ^ i * s ^ (k + 1 - i)) :=
  inBox_step (by omega) (by omega) hi hd (Or.inr hk)
    (fun s' i' hs' hi' Q hQ hQU => inBox_closed k s' i' (by omega) hs' hi' Q hQ hQU) S hS hU

/-- **The top collision profile is exactly linear below every semi-cube.** -/
theorem collisionMax_semicube {K s i d : ℕ} (hK : 3 ≤ K) (hi : i < K) (hd : d < s) :
    collisionMax K ((s + 1) ^ i * s ^ (K - i) - d)
        (maxRealizedDefect K ((s + 1) ^ i * s ^ (K - i) - d)) = (K - 1) * d := by
  refine le_antisymm ?_ (collisionMax_semicube_lower (by omega) hi hd)
  have hMs : s ≤ (s + 1) ^ i * s ^ (K - i) := by
    have h1 : s ≤ s ^ (K - i) := Nat.le_self_pow (by omega) _
    have h2 : 1 ≤ (s + 1) ^ i := Nat.one_le_pow _ _ (by omega)
    have := Nat.mul_le_mul h2 h1
    omega
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  generalize hR : (s + 1) ^ i * s ^ (k + 1 - i) - d = R
  have hsig : sigma (k + 1) R = boxSigma (k + 1) s i := by
    have h := sigma_semicube_sub k s i d hi hd
    rw [chainSize_eq (by omega) hi, bsig_eq (by omega) hi, hR] at h
    exact h
  unfold collisionMax
  rw [Finset.sup_le_iff]
  intro W hW
  obtain ⟨hWc, hWd⟩ := (Finset.mem_filter.mp hW).2
  have hU : sum_unique_roots W = boxSigma (k + 1) s i := by
    rw [maxRealizedDefect_eq_cube (by omega) (by omega)] at hWd
    unfold DefectVal cube at hWd
    have h1 := sigma_le_sum_unique_roots W
    have h2 := sum_unique_roots_le_card_mul W
    rw [hWc] at h1 h2
    have h3 : sigma (k + 1) R ≤ (k + 1) * R := by
      rw [Nat.mul_comm]; exact le_trans h1 h2
    rw [← hsig]
    have h4 : R * (k + 1) = (k + 1) * R := Nat.mul_comm _ _
    omega
  obtain ⟨P, hdisj, _, hbc, hsub⟩ :=
    inBox_below (k := k) (by omega) hi hd W (by rw [hWc, hR]) hU
  have hW' : W = poolBox P \ (poolBox P \ W) := (Finset.sdiff_sdiff_eq_self hsub).symm
  have hT : (poolBox P \ W).card = d := by
    rw [Finset.card_sdiff_of_subset hsub, hbc, hWc, ← hR]; omega
  have := cross_collisions_erase_poolBox_le P (poolBox P \ W)
  rw [← hW', hT, Nat.mul_comm d] at this
  exact this

end Arrangement

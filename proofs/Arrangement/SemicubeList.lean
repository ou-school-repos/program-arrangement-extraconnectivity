import Arrangement.SemicubePlateau

/-!
# Equality cases of Lev–Rudnev Theorem 2.4 below a semi-cube

Let `M = (s+1)^i s^(K-i)`, `R = M - d`, `d < s`.  If a list `L` of positive parts
with maximum `a` and sum `R` attains `a + Σ σ_{K-1} = σ_K(M)`, then
`a · |L| = M` and `|L| ∈ {s, s+1}`: the parts are slices of the semi-cube.
-/

namespace Arrangement

/-- The claim in slice dimension `e+1` (total dimension `e+2`). -/
def Rigid (e s i d : ℕ) : Prop :=
  ∀ (a : ℕ) (L : List ℕ), a ∈ L → (∀ x ∈ L, 1 ≤ x ∧ x ≤ a) →
    L.sum = (s + 1) ^ i * s ^ (e + 2 - i) - d →
    a + (L.map (sigma (e + 1))).sum = boxSigma (e + 2) s i →
    a * L.length = (s + 1) ^ i * s ^ (e + 2 - i) ∧
      (L.length = s ∨ (L.length = s + 1 ∧ 1 ≤ i))

lemma sum_ge_length_mul (c : ℕ) : ∀ L : List ℕ, (∀ x ∈ L, c ≤ x) → L.length * c ≤ L.sum := by
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    intro h
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h2 := h x (List.mem_cons_self ..)
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, one_mul]; omega

/-- Dimension two: the closed case is AM–GM. -/
lemma rigid_zero {s i : ℕ} (hs : 1 ≤ s) (hi : i < 2) : Rigid 0 s i 0 := by
  intro a L ha hL hsum hval
  have hpos : 0 < L.length := List.length_pos_of_mem ha
  have hmap : (L.map (sigma 1)).sum = L.length := by
    have : L.map (sigma 1) = L.map (fun _ => 1) := by
      apply List.map_congr_left
      intro x hx
      have := (hL x hx).1
      simp [sigma, show x ≠ 0 by omega]
    rw [this]; simp
  have hle : L.sum ≤ L.length * a := list_sum_le a L (fun x hx => (hL x hx).2)
  rw [hmap] at hval
  rw [Nat.sub_zero] at hsum
  rw [hsum] at hle
  generalize L.length = H at hpos hle hval ⊢
  interval_cases i
  · have hb : boxSigma (0 + 2) s 0 = 2 * s := by simp [boxSigma]
    have hM : (s + 1) ^ 0 * s ^ (0 + 2 - 0) = s * s := by simp [pow_two]
    rw [hb] at hval
    rw [hM] at hle ⊢
    have hH : H = s := by
      have : ((H : ℤ) - s) ^ 2 ≤ 0 := by
        have e1 : (a : ℤ) = 2 * s - H := by omega
        have e2 : (s : ℤ) * s ≤ H * a := by exact_mod_cast hle
        rw [e1] at e2; nlinarith
      have h0 : ((H : ℤ) - s) ^ 2 = 0 := le_antisymm this (sq_nonneg _)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
      omega
    have haa : a = s := by omega
    exact ⟨by rw [haa, hH], Or.inl hH⟩
  · have hb : boxSigma (0 + 2) s 1 = 2 * s + 1 := by simp [boxSigma]; ring
    have hM : (s + 1) ^ 1 * s ^ (0 + 2 - 1) = (s + 1) * s := by simp
    rw [hb] at hval
    rw [hM] at hle ⊢
    have e1 : (a : ℤ) = 2 * s + 1 - H := by omega
    have e2 : ((s : ℤ) + 1) * s ≤ H * a := by exact_mod_cast hle
    rw [e1] at e2
    have h1 : (s : ℤ) ≤ H := by
      by_contra h
      have : (H : ℤ) ≤ s - 1 := by omega
      nlinarith
    have h2 : (H : ℤ) ≤ s + 1 := by
      by_contra h
      have : (s : ℤ) + 2 ≤ H := by omega
      nlinarith
    have : H = s ∨ H = s + 1 := by omega
    rcases this with h | h
    · have haa : a = s + 1 := by omega
      exact ⟨by rw [haa, h], Or.inl h⟩
    · have haa : a = s := by omega
      exact ⟨by rw [haa, h, Nat.mul_comm], Or.inr ⟨h, le_refl _⟩⟩

/-- The box `M` splits into `l` faces `F` along its longest direction. -/
lemma semicube_face {k s i : ℕ} (hi : i < k + 1) :
    (s + 1) ^ i * s ^ (k + 1 - i) =
      (if i = 0 then s else s + 1) * ((s + 1) ^ (i - 1) * s ^ (k - (i - 1))) ∧
    boxSigma (k + 1) s i = (s + 1) ^ (i - 1) * s ^ (k - (i - 1)) +
      (if i = 0 then s else s + 1) * boxSigma k s (i - 1) := by
  rcases i with _ | j
  · simp only [ite_true, Nat.zero_sub, pow_zero, one_mul, Nat.sub_zero, boxSigma,
      zero_mul, zero_add, pow_succ]
    refine ⟨by ring, ?_⟩
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; ring
  · obtain ⟨c, rfl⟩ : ∃ c, k = j + c := ⟨k - j, by omega⟩
    have a1 : j + c + 1 - (j + 1) = c := by omega
    have a2 : j + c - (j + 1 - 1) = c := by omega
    have a3 : j + c - j = c := by omega
    simp only [Nat.add_one_ne_zero, ite_false, a1, a2, Nat.add_sub_cancel]
    refine ⟨by rw [a3, pow_succ]; ring, ?_⟩
    unfold boxSigma
    have a4 : j + c + 1 - (j + 1) - 1 = c - 1 := by omega
    try simp only [a1, a3, a4, Nat.add_sub_cancel]
    rcases j with _ | j
    · rcases c with _ | c
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]; ring
    · rcases c with _ | c
      · simp [pow_succ]; ring
      · simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- Shell formula just below a semi-cube. -/
lemma sigma_below_semicube {n s i x : ℕ} (hs : 1 ≤ s) (hi : i < n + 2)
    (ht : n + 3 ≤ (n + 2) * s + i)
    (hx : x ≤ (s + 1) ^ (i - 1) * s ^ (n + 1 - (i - 1))) :
    sigma (n + 2) ((s + 1) ^ i * s ^ (n + 2 - i) - x) +
        boxSigma (n + 1) s (i - 1) =
      boxSigma (n + 2) s i +
        sigma (n + 1) ((s + 1) ^ (i - 1) * s ^ (n + 1 - (i - 1)) - x) := by
  have hN : 0 < n + 2 := by omega
  have hN1 : 0 < n + 1 := by omega
  have hj : i - 1 < n + 1 := by omega
  set t := (n + 2) * s + i with htd
  set t' := (n + 1) * s + (i - 1) with ht'
  have hMc : chainSize (n + 2) t = (s + 1) ^ i * s ^ (n + 2 - i) := chainSize_eq hN hi
  have hFc : chainSize (n + 1) t' = (s + 1) ^ (i - 1) * s ^ (n + 1 - (i - 1)) :=
    chainSize_eq hN1 hj
  have ht'n : n + 1 ≤ t' :=
    le_trans (Nat.le_mul_of_pos_right _ hs) (Nat.le_add_right _ _)
  obtain ⟨t'', ht'', h1, h2⟩ := closed_step (n := n) (t := t) ht
  have hF : chainSize (n + 2) t = chainSize (n + 2) (t - 1) + chainSize (n + 1) t' := by
    rcases i with _ | j
    · obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
      have e : t - 1 = (n + 2) * u + (n + 1) := by
        rw [htd, Nat.mul_add]; omega
      rw [e, htd, ht', chainSize_eq hN hi, chainSize_eq hN (show n + 1 < n + 2 by omega),
        chainSize_eq hN1 (by omega : 0 - 1 < n + 1)]
      have a1 : n + 2 - 0 = n + 2 := rfl
      have a2 : n + 2 - (n + 1) = 1 := by omega
      have a3 : n + 1 - (0 - 1) = n + 1 := by omega
      have a4 : 0 - 1 = 0 := rfl
      rw [a1, a2, a3, a4]; simp only [pow_zero, one_mul, pow_one]
      rw [pow_succ (u + 1) (n + 1)]; ring
    · have e : t - 1 = (n + 2) * s + j := by omega
      have e' : t' = (n + 1) * s + j := by omega
      rw [e, htd, e', chainSize_eq hN hi, chainSize_eq hN (show j < n + 2 by omega),
        chainSize_eq hN1 (show j < n + 1 by omega)]
      obtain ⟨b, hb⟩ : ∃ b, n = j + b := ⟨n - j, by omega⟩
      have a1 : n + 2 - (j + 1) = b + 1 := by omega
      have a2 : n + 2 - j = b + 2 := by omega
      have a3 : n + 1 - j = b + 1 := by omega
      rw [a1, a2, a3]; ring
  have htt : t'' = t' := by
    have hc : chainSize (n + 1) t'' = chainSize (n + 1) t' := by omega
    rcases lt_trichotomy t'' t' with h | h | h
    · exact absurd hc (chainSize_lt_of_lt hN1 ht'' h).ne
    · exact h
    · exact absurd hc (chainSize_lt_of_lt hN1 ht'n h).ne'
  have hsh := sigma_shell (n := n) (t := t - 1) (x := chainSize (n + 2) t - x)
    (by omega) (by rw [hFc] at hF; omega)
    (by rw [show t - 1 + 1 = t by omega]; omega)
  have hd : chainSize (n + 2) t - x - chainSize (n + 2) (t - 1) =
      chainSize (n + 1) t' - x := by rw [hFc] at hF ⊢; omega
  rw [hd, sigma_closed hN (by omega)] at hsh
  have hb : bsig (n + 2) t = boxSigma (n + 2) s i := bsig_eq hN hi
  have hb' : bsig (n + 1) t' = boxSigma (n + 1) s (i - 1) := bsig_eq hN1 hj
  rw [hMc, hFc] at hsh
  rw [htt, hb, hb'] at h2
  omega

/-- Every part is within `d` of the face, so there are at most `l` parts, and `l`
parts force the maximum to be the face. -/
lemma rigid_bounds {e s i d a : ℕ} {L : List ℕ} (hs : 1 ≤ s) (hi : i < e + 3) (hd : d < s)
    (ha : a ∈ L) (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ a)
    (hsum : L.sum = (s + 1) ^ i * s ^ (e + 3 - i) - d)
    (hval : a + (L.map (sigma (e + 2))).sum = boxSigma (e + 3) s i) :
    L.length ≤ (if i = 0 then s else s + 1) ∧
      (L.length = (if i = 0 then s else s + 1) →
        a = (s + 1) ^ (i - 1) * s ^ (e + 2 - (i - 1))) := by
  obtain ⟨hM, hS⟩ := semicube_face (k := e + 2) (s := s) (i := i) hi
  set l := (if i = 0 then s else s + 1) with hl
  set F := (s + 1) ^ (i - 1) * s ^ (e + 2 - (i - 1)) with hF
  have hsl : s ≤ l := by rw [hl]; split_ifs <;> omega
  have hls : l ≤ s + 1 := by rw [hl]; split_ifs <;> omega
  have hFs : s ^ (e + 2) ≤ F := by
    have : s ^ (e + 2) = s ^ (i - 1) * s ^ (e + 2 - (i - 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [this, hF]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have hsF : s ≤ F := le_trans (Nat.le_self_pow (by omega) _) hFs
  have hsig : sigma (e + 2) (F - d) = boxSigma (e + 2) s (i - 1) := by
    have h := sigma_semicube_sub (e + 1) s (i - 1) d (by omega) hd
    rw [chainSize_eq (by omega) (by omega), bsig_eq (by omega) (by omega)] at h
    exact h
  have hsigF : sigma (e + 2) F = boxSigma (e + 2) s (i - 1) := by
    have h := sigma_closed (n := e + 2) (t := (e + 2) * s + (i - 1)) (by omega)
      (le_trans (Nat.le_mul_of_pos_right _ hs) (Nat.le_add_right _ _))
    rw [chainSize_eq (by omega) (by omega), bsig_eq (by omega) (by omega)] at h
    exact h
  -- no part other than the maximum is more than `d` below the face
  have hrem : ∀ b ∈ L.erase a, F - d ≤ b := by
    intro b hb
    by_contra hlt
    have hbL : b ∈ L := List.mem_of_mem_erase hb
    have hb1 := (hL b hbL).1
    have haL' : a ∈ L.erase b := by
      by_cases hab : a = b
      · subst hab; exact hb
      · exact (List.mem_erase_of_ne hab).mpr ha
    have hperm := List.perm_cons_erase hbL
    have hsum' : L.sum = b + (L.erase b).sum := by rw [hperm.sum_eq]; simp
    have hmap' : (L.map (sigma (e + 2))).sum =
        sigma (e + 2) b + ((L.erase b).map (sigma (e + 2))).sum := by
      rw [(hperm.map _).sum_eq]; simp
    have hT := T24_all (e + 3) (by omega) a (L.erase b) haL'
      (fun x hx => (hL x (List.mem_of_mem_erase hx)).2)
    simp only [show e + 3 - 1 = e + 2 from rfl] at hT
    have hF2 : 2 ≤ F := by omega
    have ht : e + 4 ≤ (e + 3) * s + i := by
      rcases Nat.lt_or_ge s 2 with h | h
      · have hs1 : s = 1 := by omega
        have : i ≠ 0 := by
          intro h0
          have : F = 1 := by rw [hF, h0, hs1]; simp
          omega
        rw [hs1]; omega
      · have := Nat.mul_le_mul_left (e + 3) h
        omega
    have hsh := sigma_below_semicube (n := e + 1) (s := s) (i := i) (x := b + d) hs hi ht
      (by show b + d ≤ F; omega)
    have e1 : (L.erase b).sum = (s + 1) ^ i * s ^ (e + 3 - i) - (b + d) := by
      have h0 : b ≤ L.sum := by omega
      omega
    rw [e1] at hT
    change sigma (e + 3) ((s + 1) ^ i * s ^ (e + 3 - i) - (b + d)) + boxSigma (e + 2) s (i - 1) =
      boxSigma (e + 3) s i + sigma (e + 2) (F - (b + d)) at hsh
    have hstrict := (LR_all (e + 2) (by omega)).2 (F - (b + d)) b (by omega) (by omega)
    rw [show F - (b + d) + b = F - d by omega, hsig] at hstrict
    omega
  have hall : ∀ x ∈ L, F - d ≤ x := by
    intro x hx
    rcases List.mem_cons.mp ((List.perm_cons_erase ha).mem_iff.mp hx) with rfl | hx'
    · cases h : L.erase x with
      | nil =>
        have hperm := List.perm_cons_erase hx
        have : L.sum = x := by rw [hperm.sum_eq, h]; simp
        have h1 : F ≤ (s + 1) ^ i * s ^ (e + 3 - i) := by
          rw [hM]; exact Nat.le_mul_of_pos_left _ (by omega)
        omega
      | cons y l' =>
        have hy : y ∈ L.erase x := by rw [h]; exact List.mem_cons_self ..
        exact le_trans (hrem y hy) (hL y (List.mem_of_mem_erase hy)).2
    · exact hrem x hx'
  have hlow := sum_ge_length_mul (F - d) L hall
  have hsum2 : L.sum = l * F - d := by rw [hsum, hM]
  have hdF : d ≤ F := by omega
  have hHl : L.length ≤ l := by
    by_contra hgt
    obtain ⟨m, hm⟩ : ∃ m, L.length = l + 1 + m := ⟨L.length - l - 1, by omega⟩
    have h1 : (l + 1 + m) * (F - d) ≤ l * F - d := by rw [← hm, ← hsum2]; exact hlow
    have h2 : d ≤ l * F := le_trans hdF (Nat.le_mul_of_pos_left _ (by omega))
    obtain ⟨G, hG⟩ : ∃ G, F = G + d := ⟨F - d, by omega⟩
    rw [show F - d = G by omega] at h1
    have h3 : (l + 1 + m) * G + d ≤ l * G + l * d := by
      have : l * F = l * G + l * d := by rw [hG]; ring
      omega
    have h4 : (1 + m) * G + d ≤ l * d := by
      have : (l + 1 + m) * G = l * G + (1 + m) * G := by ring
      omega
    have h5 : G ≤ (1 + m) * G := Nat.le_mul_of_pos_left _ (by omega)
    have h6 : F + 0 ≤ l * d := by omega
    have h7 : s * s ≤ F := by
      refine le_trans ?_ hFs
      rw [← pow_two]; exact Nat.pow_le_pow_right hs (by omega)
    have h8 : l * d ≤ (s + 1) * d := Nat.mul_le_mul_right _ hls
    have h9 : (s + 1) * d + (s + 1) ≤ (s + 1) * s := by
      have := Nat.mul_le_mul_left (s + 1) (show d + 1 ≤ s by omega)
      rwa [Nat.mul_add, Nat.mul_one] at this
    have h10 : (s + 1) * s = s * s + s := by ring
    omega
  refine ⟨hHl, fun heq => ?_⟩
  -- upper bound from the value, lower bound from the sum
  have hmono : L.length * boxSigma (e + 2) s (i - 1) ≤ (L.map (sigma (e + 2))).sum := by
    have := sum_ge_length_mul (boxSigma (e + 2) s (i - 1)) (L.map (sigma (e + 2))) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [← hsig]; exact sigma_mono _ (hall x hx))
    simpa using this
  rw [heq] at hmono
  have haF : a ≤ F := by rw [hS] at hval; omega
  have hFa : F ≤ a := by
    have h1 := list_sum_le a L (fun x hx => (hL x hx).2)
    rw [heq, hsum2] at h1
    by_contra h
    have h2 : l * (a + 1) ≤ l * F := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h2
    have h3 : d ≤ l * F := le_trans hdF (Nat.le_mul_of_pos_left _ (by omega))
    omega
  omega

/-- The transposition step of Theorem 2.4, with its equality information. -/
lemma transpose_step {e a : ℕ} {L : List ℕ} (ha : a ∈ L) (hL : ∀ x ∈ L, x ≤ a)
    (hsig : sigma (e + 3) L.sum = a + (L.map (sigma (e + 2))).sum) :
    let f := fun c => (L.map (alpha (e + 1) c)).sum
    let T := (List.range (kedge (e + 2) a)).map f
    T.sum = L.sum ∧ f 0 ∈ T ∧ (∀ x ∈ T, x ≤ f 0) ∧
      sigma (e + 3) T.sum = f 0 + (T.map (sigma (e + 2))).sum ∧
      sigma (e + 2) (f 0) =
        alpha (e + 1) 0 a + (L.map (fun z => sigma (e + 1) (alpha (e + 1) 0 z))).sum := by
  intro f T
  set K := kedge (e + 2) a with hKd
  have hKpos : 0 < K := by rw [hKd]; unfold kedge; exact Nat.succ_pos _
  have hmem : f 0 ∈ T := List.mem_map.mpr ⟨0, List.mem_range.mpr hKpos, rfl⟩
  have hle : ∀ x ∈ T, x ≤ f 0 := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    exact list_map_sum_le L (fun z _ => alpha_le_zero (e + 1) z c)
  have hsum : T.sum = L.sum := by
    simp only [T]
    rw [range_map_sum, list_sum_swap (fun c z => alpha (e + 1) c z) K L]
    have : L.map (fun z => ∑ c ∈ Finset.range K, alpha (e + 1) c z) = L.map id := by
      apply List.map_congr_left; intro z hz
      exact alpha_sum_kedge (e + 1) z a (hL z hz)
    rw [this, List.map_id]
  set g : ℕ → ℕ := fun c => alpha (e + 1) c a +
    (L.map (fun z => sigma (e + 1) (alpha (e + 1) c z))).sum with hg
  have hcol : ∀ c, sigma (e + 2) (f c) ≤ g c := by
    intro c
    have := T24_all (e + 2) (by omega) (alpha (e + 1) c a) (L.map (alpha (e + 1) c))
      (List.mem_map.mpr ⟨a, ha, rfl⟩)
      (by intro x hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx; exact alpha_mono _ _ (hL z hz))
    rw [List.map_map] at this
    exact this
  have hGsum : ∑ c ∈ Finset.range K, g c =
      a + (L.map (fun z => ∑ c ∈ Finset.range K, sigma (e + 1) (alpha (e + 1) c z))).sum := by
    rw [hg]
    simp only []
    rw [Finset.sum_add_distrib, alpha_sum_kedge (e + 1) a a le_rfl,
      list_sum_swap (fun c z => sigma (e + 1) (alpha (e + 1) c z)) K L]
  have hTsig : (T.map (sigma (e + 2))).sum = ∑ c ∈ Finset.range K, sigma (e + 2) (f c) := by
    simp only [T]; rw [List.map_map, range_map_sum]; rfl
  have hLsig : (L.map (sigma (e + 2))).sum =
      f 0 + (L.map (fun z => ∑ c ∈ Finset.range K, sigma (e + 1) (alpha (e + 1) c z))).sum := by
    have : L.map (sigma (e + 2)) = L.map (fun z => alpha (e + 1) 0 z +
        ∑ c ∈ Finset.range K, sigma (e + 1) (alpha (e + 1) c z)) := by
      apply List.map_congr_left; intro z hz
      exact alpha_sigma_kedge (e + 1) z a (hL z hz)
    rw [this, List.sum_map_add]
  have hT := T24_all (e + 3) (by omega) (f 0) T hmem hle
  simp only [show e + 3 - 1 = e + 2 from rfl] at hT
  have hle2 : ∑ c ∈ Finset.range K, sigma (e + 2) (f c) ≤ ∑ c ∈ Finset.range K, g c :=
    Finset.sum_le_sum (fun c _ => hcol c)
  have htight : ∑ c ∈ Finset.range K, sigma (e + 2) (f c) = ∑ c ∈ Finset.range K, g c := by
    rw [hsum] at hT; omega
  refine ⟨hsum, hmem, hle, by rw [hsum] at hT ⊢; omega, ?_⟩
  exact (Finset.sum_eq_sum_iff_of_le (fun c _ => hcol c)).mp htight 0 (Finset.mem_range.mpr hKpos)

/-- The first `s+1` cube-order slices of a set larger than `s^(e+2)` are nonempty. -/
lemma alpha_pos_of_gt {e s c a : ℕ} (hs : 2 ≤ s) (hc : c ≤ s) (ha : s ^ (e + 2) < a) :
    1 ≤ alpha (e + 1) c a := by
  have hN : 0 < e + 2 := by omega
  have ht : e + 2 ≤ (e + 2) * s + 0 := by
    have := Nat.mul_le_mul_left (e + 2) (show 1 ≤ s by omega)
    omega
  have hc0 : chainSize (e + 2) ((e + 2) * s + 0) = s ^ (e + 2) := by
    rw [chainSize_eq hN hN]; simp
  have hc1 : chainSize (e + 2) ((e + 2) * s + 0 + 1) = (s + 1) * s ^ (e + 1) := by
    rw [show (e + 2) * s + 0 + 1 = (e + 2) * s + 1 from by ring,
      chainSize_eq hN (by omega : 1 < e + 2)]
    simp [show e + 2 - 1 = e + 1 from by omega]
  have h2 : 2 ≤ s ^ (e + 1) := le_trans hs (Nat.le_self_pow (by omega) _)
  have hsplit : (s + 1) * s ^ (e + 1) = s ^ (e + 2) + s ^ (e + 1) := by
    rw [pow_succ s (e + 1)]; ring
  have hidx : chainIdx (e + 2) (s ^ (e + 2) + 1) = (e + 2) * s + 0 :=
    chainIdx_eq hN ht (by rw [hc0]; omega) (by rw [hc1, hsplit]; omega)
  have h1 : 1 ≤ alpha (e + 1) c (s ^ (e + 2) + 1) := by
    rw [alpha_succ_unfold e c _ (by omega) hN hidx]
    simp only [ite_true]
    split_ifs with h h'
    · exact Nat.one_le_pow _ _ (by omega)
    · rw [hc0]; omega
    · omega
  exact le_trans h1 (alpha_mono _ _ (by omega))

/-- **Equality cases of Theorem 2.4 just below a semi-cube.** -/
theorem list_rigidity : ∀ (e s i d : ℕ), 1 ≤ s → i < e + 2 → d < s → (d = 0 ∨ 1 ≤ e) →
    Rigid e s i d := by
  intro e
  induction e with
  | zero =>
    intro s i d hs hi _ hde
    obtain rfl : d = 0 := by omega
    exact rigid_zero hs hi
  | succ e ih =>
    intro s i d hs hi hd _ a L ha hL hsum hval
    change i < e + 3 at hi
    change L.sum = (s + 1) ^ i * s ^ (e + 3 - i) - d at hsum
    change a + (L.map (sigma (e + 2))).sum = boxSigma (e + 3) s i at hval
    change a * L.length = (s + 1) ^ i * s ^ (e + 3 - i) ∧ _
    obtain ⟨hM, hS⟩ := semicube_face (k := e + 2) (s := s) (i := i) hi
    obtain ⟨hHl, hfull⟩ := rigid_bounds hs hi hd ha hL hsum hval
    set l := (if i = 0 then s else s + 1) with hl
    set F := (s + 1) ^ (i - 1) * s ^ (e + 2 - (i - 1)) with hF
    have hsl : s ≤ l := by rw [hl]; split_ifs <;> omega
    have hls : l ≤ s + 1 := by rw [hl]; split_ifs <;> omega
    have hFs : s ^ (e + 2) ≤ F := by
      have : s ^ (e + 2) = s ^ (i - 1) * s ^ (e + 2 - (i - 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [this, hF]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    have hsF : s ≤ F := le_trans (Nat.le_self_pow (by omega) _) hFs
    have hdF : d < F := lt_of_lt_of_le hd hsF
    have hlF : F ≤ l * F := Nat.le_mul_of_pos_left _ (by omega)
    have haSum : a ≤ L.sum := List.le_sum_of_mem ha
    have hsumle := list_sum_le a L (fun x hx => (hL x hx).2)
    rw [hsum, hM] at hsumle haSum
    have hHpos : 0 < L.length := List.length_pos_of_mem ha
    by_cases hfullc : L.length = l
    · have haF := hfull hfullc
      refine ⟨by rw [hM, haF, hfullc, Nat.mul_comm], ?_⟩
      rw [hfullc, hl]
      split_ifs with h0
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, by omega⟩
    have hHs : L.length ≤ s := by omega
    rcases Nat.lt_or_ge s 2 with hs1 | hs2
    · -- `s = 1`
      obtain rfl : s = 1 := by omega
      obtain rfl : d = 0 := by omega
      have hH1 : L.length = 1 := by omega
      have haM : a = (1 + 1) ^ i * 1 ^ (e + 3 - i) := by
        rw [hM]
        rw [hH1] at hsumle
        omega
      exact ⟨by rw [haM, hH1, Nat.mul_one], Or.inl hH1⟩
    have hsig : sigma (e + 3) L.sum = a + (L.map (sigma (e + 2))).sum := by
      have h := sigma_semicube_sub (e + 2) s i d hi hd
      rw [chainSize_eq (by omega) hi, bsig_eq (by omega) hi] at h
      change sigma (e + 3) ((s + 1) ^ i * s ^ (e + 3 - i) - d) = boxSigma (e + 3) s i at h
      rw [hsum, h, hval]
    -- if the maximum exceeds `s^(e+2)`, the transposed list has all `s+1` slices
    have htrans : s ^ (e + 2) < a → i ≠ 0 ∧ kedge (e + 2) a = s + 1 ∧
        (L.map (alpha (e + 1) 0)).sum = F ∧
        sigma (e + 2) F = alpha (e + 1) 0 a +
          (L.map (fun z => sigma (e + 1) (alpha (e + 1) 0 z))).sum := by
      intro hbig
      obtain ⟨hTs, hTm, hTle, hTeq, hcol⟩ := transpose_step ha (fun x hx => (hL x hx).2) hsig
      set f := fun c => (L.map (alpha (e + 1) c)).sum with hf
      set T := (List.range (kedge (e + 2) a)).map f with hT
      have hks : s + 1 ≤ kedge (e + 2) a := by
        have htk : e + 2 ≤ (e + 2) * s := Nat.le_mul_of_pos_right _ (by omega)
        have hck : chainSize (e + 2) ((e + 2) * s) = s ^ (e + 2) := by
          have := chainSize_eq (n := e + 2) (s := s) (i := 0) (by omega) (by omega)
          simpa using this
        have h1 := le_chainIdx (n := e + 2) (t := (e + 2) * s) (x := a - 1) (by omega) htk
          (by have := Nat.one_le_pow (e + 2) s (by omega); omega) (by omega)
        unfold kedge
        have : s ≤ chainIdx (e + 2) (a - 1) / (e + 2) := by
          rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]; exact h1
        omega
      -- every slice index below `kedge` is used
      have hfpos : ∀ c < kedge (e + 2) a, 1 ≤ f c := by
        intro c hc
        rcases Nat.lt_or_ge s c with hcs | hcs
        swap
        · refine le_trans (alpha_pos_of_gt (e := e) hs2 hcs hbig) ?_
          exact List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
        set s' := kedge (e + 2) a - 1 with hs'
        have hbig' : s' ^ (e + 2) < a := by
          have h1 : (e + 2) * s' ≤ chainIdx (e + 2) (a - 1) := by
            rw [hs']; unfold kedge
            rw [Nat.add_sub_cancel]
            exact Nat.mul_div_le _ _
          have ha2 : 1 ≤ a - 1 := by
            have h2 := Nat.le_self_pow (show e + 2 ≠ 0 by omega) s
            omega
          obtain ⟨u1, u2, _⟩ := chainIdx_spec (show 0 < e + 2 by omega) ha2
          have htk : e + 2 ≤ (e + 2) * s' := Nat.le_mul_of_pos_right _ (by omega)
          have hck : chainSize (e + 2) ((e + 2) * s') = s' ^ (e + 2) := by
            have := chainSize_eq (n := e + 2) (s := s') (i := 0) (by omega) (by omega)
            simpa using this
          have hmono : chainSize (e + 2) ((e + 2) * s') ≤
              chainSize (e + 2) (chainIdx (e + 2) (a - 1)) := by
            rcases h1.lt_or_eq with h | h
            · exact (chainSize_lt_of_lt (by omega) htk h).le
            · rw [h]
          omega
        refine le_trans (alpha_pos_of_gt (e := e) (s := s') (by omega) (show c ≤ s' by clear_value s'; omega) hbig') ?_
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
      have hTypos : ∀ x ∈ T, 1 ≤ x := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact hfpos c (List.mem_range.mp hc)
      have hTlen : T.length = kedge (e + 2) a := by simp [hT]
      have hb' : ∀ x ∈ T, 1 ≤ x ∧ x ≤ f 0 := fun x hx => ⟨hTypos x hx, hTle x hx⟩
      have hsum' : T.sum = (s + 1) ^ i * s ^ (e + 3 - i) - d := by rw [hTs, hsum]
      have hval' : f 0 + (T.map (sigma (e + 2))).sum = boxSigma (e + 3) s i := by
        rw [← hTeq, hTs, hsig, hval]
      obtain ⟨hHl', hfull'⟩ := rigid_bounds hs hi hd hTm hb' hsum' hval'
      rw [← hl, hTlen] at hHl'
      rw [← hl, ← hF, hTlen] at hfull'
      have hkl : kedge (e + 2) a = l := by omega
      have hf0 := hfull' hkl
      have hi0 : i ≠ 0 := by
        intro h0
        have : l = s := by rw [hl, ite_eq_left h0]
        omega
      have hl1 : l = s + 1 := by rw [hl, ite_eq_right hi0]
      refine ⟨hi0, by omega, hf0, ?_⟩
      have h := hcol
      change sigma (e + 2) (f 0) = _ at h
      rw [hf0] at h
      exact h
    -- conclude `a * |L| = M`
    have hHeq : L.length = s ∧ i ≠ 0 ∧ a * s = l * F := by
      rcases Nat.lt_or_ge (s ^ (e + 2)) a with hbig | hsmall
      · obtain ⟨hi0, hk, hf0, hcol⟩ := htrans hbig
        have hl1 : l = s + 1 := by rw [hl, ite_eq_right hi0]
        have hi1 : i - 1 < e + 2 := by omega
        have hrec := ih s (i - 1) 0 hs hi1 (by omega) (Or.inl rfl)
          (alpha (e + 1) 0 a) (L.map (alpha (e + 1) 0))
          (List.mem_map.mpr ⟨a, ha, rfl⟩)
          (by
            intro x hx
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
            refine ⟨?_, alpha_mono _ _ (hL z hz).2⟩
            have h1 : alpha (e + 1) 0 1 ≤ alpha (e + 1) 0 z := alpha_mono _ _ (hL z hz).1
            have h2 : alpha (e + 1) 0 1 = 1 := by
              have := alpha_sum_kedge (e + 1) 1 1 le_rfl
              rw [kedge_one (by omega)] at this
              simpa using this
            omega)
          (by rw [hf0, Nat.sub_zero])
          (by
            rw [List.map_map]
            have hsF' : sigma (e + 2) F = boxSigma (e + 2) s (i - 1) := by
              have h := sigma_closed (n := e + 2) (t := (e + 2) * s + (i - 1)) (by omega)
                (le_trans (Nat.le_mul_of_pos_right _ hs) (Nat.le_add_right _ _))
              rw [chainSize_eq (by omega) hi1, bsig_eq (by omega) hi1] at h
              exact h
            rw [← hsF']; exact hcol.symm)
        rw [List.length_map, ← hF] at hrec
        obtain ⟨hmul, hlen⟩ := hrec
        have hHs' : L.length = s := by rcases hlen with h | ⟨h, _⟩ <;> omega
        rw [hHs'] at hmul
        -- `a` is a sum of `s+1` slices, each at most `F / s`
        have haub : a ≤ (s + 1) * alpha (e + 1) 0 a := by
          have h1 := alpha_sum_kedge (e + 1) a a le_rfl
          rw [hk] at h1
          have h2 := Finset.sum_le_card_nsmul (Finset.range (s + 1))
            (fun c => alpha (e + 1) c a) (alpha (e + 1) 0 a)
            (fun c _ => alpha_le_zero (e + 1) a c)
          rw [h1, Finset.card_range, smul_eq_mul] at h2
          exact h2
        have haF : a * s ≤ l * F := by
          rw [hl1, ← hmul]
          have := Nat.mul_le_mul_right s haub
          have e1 : (s + 1) * alpha (e + 1) 0 a * s =
              (s + 1) * (alpha (e + 1) 0 a * s) := by ring
          omega
        have hlow : l * F ≤ a * s := by
          rw [hHs'] at hsumle
          rw [hl1] at hsumle ⊢
          have h1 : (s + 1) * F = s * F + F := by ring
          have h2 : (a + 1) * s = a * s + s := by ring
          have h3 : s * (((s + 1) * F) / s) = (s + 1) * F := by
            apply Nat.mul_div_cancel'
            rw [← hmul]
            exact Dvd.dvd.mul_left (Dvd.intro_left _ rfl) _
          by_contra hcon
          have h4 : a < (s + 1) * F / s := by
            apply Nat.lt_of_mul_lt_mul_left (a := s)
            rw [h3, Nat.mul_comm]; omega
          have h5 := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h4)
          rw [h3, Nat.succ_eq_add_one] at h5
          have h6 : s * (a + 1) = L.length * a + s := by rw [hHs']; ring
          have h7 : s * a = a * s := Nat.mul_comm _ _
          rw [hHs'] at h6
          omega
        exact ⟨hHs', hi0, le_antisymm haF hlow⟩
      · -- `a ≤ s^(e+2)`: too few points
        exfalso
        have h1 : L.length * a ≤ s * F := Nat.mul_le_mul hHs (le_trans hsmall hFs)
        by_cases hi0 : i = 0
        · have hls' : l = s := by rw [hl, ite_eq_left hi0]
          have h2 : L.length ≤ s - 1 := by omega
          have h3 := Nat.mul_le_mul h2 (le_trans hsmall hFs)
          have h4 : (s - 1) * F + F = s * F := by
            rw [← Nat.succ_mul]; congr 1; omega
          rw [hls'] at hsumle
          omega
        · have hl1 : l = s + 1 := by rw [hl, ite_eq_right hi0]
          have h4 : (s + 1) * F = s * F + F := by ring
          rw [hl1] at hsumle
          omega
    obtain ⟨hH, hi0, haF⟩ := hHeq
    exact ⟨by rw [hH, hM, haF], Or.inl hH⟩

end Arrangement

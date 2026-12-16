import Arrangement.LevRudnevThm24
import Arrangement.SliceStacking
import Arrangement.DefectCollisionHull
import Arrangement.StarCut

/-!
# Attainment of the cube-order defect in every dimension

`kedge_le`, the stacking of nested slices indexed by `alpha`, and the nested families.
-/

namespace Arrangement

open Finset Classical

lemma chainSize_ge_s {d s j : ℕ} (hd : 0 < d) (hj : j < d) : s ≤ chainSize d (d * s + j) := by
  rw [chainSize_eq hd hj]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have h1 : s ≤ s ^ (d - j) := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ (d - j) := Nat.pow_le_pow_right hs (by omega)
    have h2 : 1 ≤ (s + 1) ^ j := Nat.one_le_pow _ _ (by omega)
    nlinarith

lemma kedge_le {d a : ℕ} (hd : 0 < d) (ha : 1 ≤ a) : kedge d a ≤ a := by
  unfold kedge
  have hch : chainSize d (chainIdx d (a - 1)) ≤ a - 1 := by
    rcases Nat.eq_zero_or_pos (a - 1) with h0 | hpos
    · rw [h0]
      have hP : chainSize d 0 ≤ 0 := by simp [chainSize, Nat.zero_div, Nat.zero_mod, hd.ne']
      exact Nat.findGreatest_spec (P := fun t => chainSize d t ≤ 0) (m := 0)
        (Nat.zero_le _) hP
    · exact (chainIdx_spec hd hpos).2.1
  obtain ⟨s, j, hj, hu⟩ : ∃ s j, j < d ∧ chainIdx d (a - 1) = d * s + j :=
    ⟨_ / d, _ % d, Nat.mod_lt _ hd, (Nat.div_add_mod _ d).symm⟩
  rw [hu] at hch ⊢
  have := chainSize_ge_s (s := s) hd hj
  rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hj]
  omega

lemma cube_zero_arg (K : ℕ) : cube K 0 = 0 := by simp [cube, sigma_zero]

lemma cube_add_sigma (K x : ℕ) : cube K x + sigma K x = K * x := by
  have := sigma_le_mul K x
  unfold cube; omega

lemma sum_range_ext (g : ℕ → ℕ) {M N : ℕ} (h : M ≤ N) (hz : ∀ c, M ≤ c → g c = 0) :
    ∑ c ∈ Finset.range N, g c = ∑ c ∈ Finset.range M, g c := by
  symm
  apply Finset.sum_subset
  · intro c hc; simp at hc ⊢; omega
  · intro c _ hc; simp at hc; exact hz c hc

/-- Slice decomposition of the cube defect. -/
theorem cube_succ_alpha (K R A : ℕ) (hRA : R ≤ A) (hk : kedge (K + 1) A ≤ A) (_hA : 1 ≤ A) :
    cube (K + 1) R = (R - alpha K 0 R) + ∑ c ∈ Finset.range A, cube K (alpha K c R) := by
  have hsum := alpha_sum_kedge K R A hRA
  have hdec := alpha_sigma_kedge K R A hRA
  have hz : ∀ c, kedge (K + 1) A ≤ c → cube K (alpha K c R) = 0 := by
    intro c hc; rw [alpha_vanish_le K c R A hRA hc, cube_zero_arg]
  rw [sum_range_ext _ hk hz]
  have hpt : ∀ c ∈ Finset.range (kedge (K + 1) A),
      cube K (alpha K c R) + sigma K (alpha K c R) = K * alpha K c R :=
    fun c _ => cube_add_sigma K _
  have hsC := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum] at hsC
  have hpos : 0 < kedge (K + 1) A := Nat.succ_pos _
  have h0R : alpha K 0 R ≤ R := by
    have := Finset.single_le_sum (f := fun c => alpha K c R) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hpos)
    omega
  have e : (K + 1) * R = K * R + R := by ring
  have h1 := sigma_le_mul (K + 1) R
  have hc : cube (K + 1) R = (K + 1) * R - sigma (K + 1) R := rfl
  rw [hc]
  omega

lemma alpha_le_self (K c a : ℕ) : alpha K c a ≤ a := by
  by_cases hc : kedge (K + 1) a ≤ c
  · rw [alpha_vanish K c a hc]; exact Nat.zero_le _
  · have hs := alpha_sum_kedge K a a le_rfl
    have := Finset.single_le_sum (f := fun c => alpha K c a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (not_le.mp hc))
    omega

lemma stackSet_mono {n k : ℕ} (T : Finset (Fin n)) {Q Q' : Fin n → Finset (ArrVertex n k)}
    (h : ∀ s, Q s ⊆ Q' s) : stackSet T Q ⊆ stackSet T Q' := by
  intro v hv
  simp only [stackSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact ⟨hv.1, h _ hv.2⟩

/-- Every two points of `S` are joined by a path inside `S`. -/
def Conn {n k : ℕ} (S : Finset (ArrVertex n k)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, StarCut.ReachIn S x y

lemma adj_of_one_pos {n k : ℕ} {u v : ArrVertex n k} {p : Fin k} (hp : u.1 p ≠ v.1 p)
    (h : ∀ q, q ≠ p → u.1 q = v.1 q) : arr_adjacent u v := by
  unfold arr_adjacent
  rw [Finset.card_eq_one]
  refine ⟨p, ?_⟩
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hq => by_contra (fun hne => hq (h q hne)), fun e => e ▸ hp⟩

lemma adj_appendLast {n k : ℕ} {u v : ArrVertex n k} {s : Fin n} (hu : Avoids s u)
    (hv : Avoids s v) (h : arr_adjacent u v) :
    arr_adjacent (appendLast u s hu) (appendLast v s hv) := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  have hmem : ∀ q, u.1 q ≠ v.1 q ↔ q = p := by
    intro q
    have := Finset.ext_iff.mp hp q
    simpa using this
  refine adj_of_one_pos (p := p.castSucc) ?_ ?_
  · simpa [appendLast] using (hmem p).mpr rfl
  · intro q hq
    induction q using Fin.lastCases with
    | last => simp [appendLast]
    | cast q =>
      have : u.1 q = v.1 q := by
        by_contra hne
        exact hq (by rw [(hmem q).mp hne])
      simpa [appendLast] using this

/-- Stacking a nested family of connected slices over one largest slice stays connected. -/
lemma Conn_stackSet {n k : ℕ} (T : Finset (Fin n)) (Q : Fin n → Finset (ArrVertex n k))
    (hQ : ∀ s ∈ T, ∀ w ∈ Q s, Avoids s w) (t0 : Fin n) (ht0 : t0 ∈ T)
    (hnest : ∀ s ∈ T, Q s ⊆ Q t0) (hconn : Conn (Q t0)) : Conn (stackSet T Q) := by
  have hbase : ∀ w (hw : w ∈ Q t0),
      appendLast w t0 (hQ t0 ht0 w hw) ∈ stackSet T Q := by
    intro w hw; simp [stackSet, ht0, hw]
  have hdown : ∀ x ∈ stackSet T Q, ∃ w, ∃ hw : w ∈ Q t0,
      StarCut.ReachIn (stackSet T Q) x (appendLast w t0 (hQ t0 ht0 w hw)) := by
    intro x hx
    have hx' := hx
    simp only [stackSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    have hw : projLast x ∈ Q t0 := hnest _ hx'.1 hx'.2
    refine ⟨projLast x, hw, ?_⟩
    by_cases hs : lastSym x = t0
    · have : appendLast (projLast x) t0 (hQ t0 ht0 _ hw) = x := by
        conv_rhs => rw [← appendLast_projLast x]
        subst hs; rfl
      rw [this]; exact Relation.ReflTransGen.refl
    · refine StarCut.ReachIn.single hx (hbase _ hw)
        (adj_of_one_pos (p := Fin.last k) ?_ ?_)
      · simpa [appendLast, lastSym] using hs
      · intro q hq
        induction q using Fin.lastCases with
        | last => exact absurd rfl hq
        | cast q => simp [appendLast, projLast]
  have hlift : ∀ a b (ha : a ∈ Q t0), StarCut.ReachIn (Q t0) a b → ∃ hb : b ∈ Q t0,
      StarCut.ReachIn (stackSet T Q) (appendLast a t0 (hQ t0 ht0 a ha))
        (appendLast b t0 (hQ t0 ht0 b hb)) := by
    intro a b ha h
    induction h with
    | refl => exact ⟨ha, Relation.ReflTransGen.refl⟩
    | tail _ hbc ih =>
      obtain ⟨hb, hr⟩ := ih
      obtain ⟨-, hc, hadj⟩ := hbc
      exact ⟨hc, hr.tail ⟨hbase _ hb, hbase _ hc, adj_appendLast _ _ hadj⟩⟩
  intro x hx y hy
  obtain ⟨wx, hwx, rx⟩ := hdown x hx
  obtain ⟨wy, hwy, ry⟩ := hdown y hy
  obtain ⟨_, hmid⟩ := hlift wx wy hwx (hconn _ hwx _ hwy)
  exact (rx.trans hmid).trans (StarCut.ReachIn.symm ry)

/-- A nested family of optimal sets in `A(n,K)` with all symbols below `B`. -/
def Fam (n K A B : ℕ) (Q : ℕ → Finset (ArrVertex n K)) : Prop :=
  (∀ a ≤ A, (Q a).card = a) ∧
  (∀ a ≤ A, Claims.PaperLevel.defect (Q a) = cube K a) ∧
  (∀ a a', a ≤ a' → a' ≤ A → Q a ⊆ Q a') ∧
  (∀ a ≤ A, ∀ w ∈ Q a, ∀ i, (w.1 i).val < B) ∧
  (∀ a ≤ A, Conn (Q a))

theorem Fam_succ {n K A B : ℕ} {Q : ℕ → Finset (ArrVertex n K)} (hQ : Fam n K A B Q)
    (hA : 1 ≤ A) (hk : kedge (K + 1) A ≤ A) (hn : B + A ≤ n) :
    ∃ Q' : ℕ → Finset (ArrVertex n (K + 1)), Fam n (K + 1) A (B + A) Q' := by
  obtain ⟨hcard, hdef, hmono, hbd, hco⟩ := hQ
  have hBn : B < n := by omega
  let T : Finset (Fin n) := Finset.univ.filter (fun s => B ≤ s.val ∧ s.val - B < A)
  have hT : ∀ s ∈ T, B ≤ s.val ∧ s.val - B < A := by
    intro s hs; simpa [T] using hs
  have ht0 : (⟨B, hBn⟩ : Fin n) ∈ T := by simp [T]; omega
  let Qs : ℕ → Fin n → Finset (ArrVertex n K) := fun a s => Q (alpha K (s.val - B) a)
  have hsumA : ∀ a ≤ A, ∑ i ∈ Finset.range A, alpha K i a = a := by
    intro a ha
    rw [sum_range_ext _ hk (fun c hc => alpha_vanish_le K c a A ha hc)]
    exact alpha_sum_kedge K a A ha
  have hreindex : ∀ g : ℕ → ℕ, ∑ s ∈ T, g (s.val - B) = ∑ i ∈ Finset.range A, g i := by
    intro g
    apply Finset.sum_bij (fun s _ => s.val - B)
    · intro s hs'; simpa using (hT s hs').2
    · intro s hs' t ht' h
      have := hT s hs'; have := hT t ht'
      apply Fin.ext; omega
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      refine ⟨⟨B + i, by omega⟩, ?_, by simp⟩
      simp [T]; omega
    · intro s _; rfl
  have hQavoid : ∀ a ≤ A, ∀ s ∈ T, ∀ w ∈ Qs a s, Avoids s w := by
    intro a ha s hs' w hw i hi
    have hb := hbd _ (le_trans (alpha_le_self _ _ _) ha) w hw i
    rw [hi] at hb
    have := hT s hs'
    omega
  have hnest : ∀ a ≤ A, ∀ s ∈ T, Qs a s ⊆ Qs a ⟨B, hBn⟩ := by
    intro a ha s _
    simp only [Qs, Nat.sub_self]
    exact hmono _ _ (alpha_le_zero K a _) (le_trans (alpha_le_self _ _ _) ha)
  have hdS : ∀ a ≤ A, (stackSet T (Qs a)).card = ∑ s ∈ T, (Qs a s).card ∧
      Claims.PaperLevel.defect (stackSet T (Qs a)) =
        (∑ s ∈ T, (Qs a s).card - (Qs a ⟨B, hBn⟩).card) +
          ∑ s ∈ T, Claims.PaperLevel.defect (Qs a s) :=
    fun a ha => defect_stackSet T (Qs a) (hQavoid a ha) ⟨B, hBn⟩ ht0 (hnest a ha)
  have hcardS : ∀ a ≤ A, ∑ s ∈ T, (Qs a s).card = a := by
    intro a ha
    have : ∑ s ∈ T, (Qs a s).card = ∑ s ∈ T, alpha K (s.val - B) a :=
      Finset.sum_congr rfl (fun s _ => hcard _ (le_trans (alpha_le_self _ _ _) ha))
    rw [this, hreindex (fun i => alpha K i a)]
    exact hsumA a ha
  refine ⟨fun a => stackSet T (Qs a), ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [(hdS a ha).1, hcardS a ha]
  · intro a ha
    rw [(hdS a ha).2, hcardS a ha]
    have h2 : (Qs a ⟨B, hBn⟩).card = alpha K 0 a := by
      simp only [Qs, Nat.sub_self]
      exact hcard _ (le_trans (alpha_le_self _ _ _) ha)
    have h3 : ∑ s ∈ T, Claims.PaperLevel.defect (Qs a s) =
        ∑ i ∈ Finset.range A, cube K (alpha K i a) := by
      rw [← hreindex (fun i => cube K (alpha K i a))]
      exact Finset.sum_congr rfl (fun s _ => hdef _ (le_trans (alpha_le_self _ _ _) ha))
    rw [h2, h3, cube_succ_alpha K a A ha hk hA]
  · intro a a' has' ha'
    apply stackSet_mono
    intro s
    exact hmono _ _ (alpha_mono K _ has') (le_trans (alpha_le_self _ _ _) ha')
  · intro a ha w hw i
    simp only [stackSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    induction i using Fin.lastCases with
    | last =>
      have := hT _ hw.1
      show (lastSym w).val < B + A
      omega
    | cast i =>
      have hb := hbd _ (le_trans (alpha_le_self _ _ _) ha) _ hw.2 i
      exact lt_of_lt_of_le hb (Nat.le_add_right _ _)
  · intro a ha
    refine Conn_stackSet T (Qs a) (hQavoid a ha) ⟨B, hBn⟩ ht0 (hnest a ha) ?_
    simp only [Qs, Nat.sub_self]
    exact hco _ (le_trans (alpha_le_self _ _ _) ha)

/-- Single-symbol words. -/
def single1 {n : ℕ} (x : Fin n) : ArrVertex n 1 := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩

lemma single1_inj {n : ℕ} : Function.Injective (single1 (n := n)) := by
  intro x y h
  have := congrArg (fun v : ArrVertex n 1 => v.1 0) h
  simpa [single1] using this

def base1 (n : ℕ) (a : ℕ) : Finset (ArrVertex n 1) :=
  (Finset.univ.filter (fun x : Fin n => x.val < a)).image single1

lemma mem_base1 {n a : ℕ} {v : ArrVertex n 1} : v ∈ base1 n a ↔ (v.1 0).val < a := by
  unfold base1
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa [single1] using hx
  · intro h
    refine ⟨v.1 0, h, ?_⟩
    apply Subtype.ext; funext i
    have : i = 0 := Subsingleton.elim _ _
    subst this; rfl

lemma card_base1 {n a : ℕ} (ha : a ≤ n) : (base1 n a).card = a := by
  unfold base1
  rw [Finset.card_image_of_injective _ single1_inj]
  have : (Finset.univ.filter (fun x : Fin n => x.val < a)) =
      (Finset.range a).attachFin (fun m hm => lt_of_lt_of_le (Finset.mem_range.mp hm) ha) := by
    ext x; simp
  rw [this, Finset.card_attachFin, Finset.card_range]

lemma unique_roots_one {n : ℕ} (S : Finset (ArrVertex n 1)) :
    sum_unique_roots S = if S.Nonempty then 1 else 0 := by
  have hsub : ∀ T : Finset ({x : Fin 1 // x ≠ 0} → Fin n), T.card ≤ 1 := by
    intro T
    have : Subsingleton ({x : Fin 1 // x ≠ 0} → Fin n) :=
      ⟨fun f g => funext fun q => absurd (Subsingleton.elim q.1 0) q.2⟩
    exact Finset.card_le_one_of_subsingleton T
  have h1 : sum_unique_roots S = unique_roots 0 S := by
    simp [sum_unique_roots]
  rw [h1]
  unfold unique_roots
  split_ifs with h
  · have := hsub (S.image (fun v => drop_pos v 0))
    have hpos : 0 < (S.image (fun v => drop_pos v 0)).card :=
      Finset.card_pos.mpr (h.image _)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp

theorem Fam_one (n A : ℕ) (hA : A ≤ n) : Fam n 1 A A (base1 n) := by
  refine ⟨fun a ha => card_base1 (le_trans ha hA), ?_, ?_, ?_, ?_⟩
  · intro a ha
    unfold Claims.PaperLevel.defect
    rw [card_base1 (le_trans ha hA), unique_roots_one]
    have hn : (base1 n a).Nonempty ↔ 1 ≤ a := by
      rw [← Finset.card_pos, card_base1 (le_trans ha hA)]; omega
    unfold cube
    rcases Nat.eq_zero_or_pos a with rfl | hp
    · simp [sigma_zero]
    · rw [ite_eq_left (hn.mpr hp)]
      simp only [sigma, ite_eq_right (show a ≠ 0 by omega)]
      omega
  · intro a a' haa' _ v hv
    rw [mem_base1] at hv ⊢; omega
  · intro a ha w hw i
    rw [mem_base1] at hw
    have : i = 0 := Subsingleton.elim _ _
    subst this; omega
  · intro a _ x hx y hy
    by_cases h : x = y
    · subst h; exact Relation.ReflTransGen.refl
    · refine StarCut.ReachIn.single hx hy (adj_of_one_pos (p := 0) ?_ ?_)
      · intro h0
        apply h
        apply Subtype.ext; funext i
        have : i = 0 := Subsingleton.elim _ _
        subst this; exact h0
      · intro q hq; exact absurd (Subsingleton.elim q 0) hq

/-- Nested optimal families exist in every dimension `K ≥ 1`, using `K·A` symbols. -/
theorem Fam_all {n A : ℕ} (hA : 1 ≤ A) :
    ∀ K : ℕ, 1 ≤ K → K * A ≤ n → ∃ Q : ℕ → Finset (ArrVertex n K), Fam n K A (K * A) Q := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => intro hn; exact ⟨base1 n, by simpa using Fam_one n A (by simpa using hn)⟩
  | succ K hK ih =>
    intro hn
    obtain ⟨Q, hQ⟩ := ih (by nlinarith)
    obtain ⟨Q', hQ'⟩ := Fam_succ hQ hA (kedge_le (Nat.succ_pos _) hA) (by nlinarith)
    exact ⟨Q', by rwa [show (K + 1) * A = K * A + A by ring]⟩

/-- **All-`K` attainment.** In `A(K R, K)` the maximum defect of an `R`-set is `K R - σ_K(R)`. -/
theorem maxRealizedDefect_eq_cube {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    maxRealizedDefect K R = cube K R := by
  apply le_antisymm
  · classical
    unfold maxRealizedDefect
    apply Finset.sup_le
    intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    have h := defect_le_Fk K W
    rw [hW, Fk_eq_cube] at h
    unfold DefectVal
    unfold Claims.PaperLevel.defect at h
    rw [hW] at h
    exact h
  · obtain ⟨Q, hc, hd, -, -, -⟩ := Fam_all (n := K * R) hR K hK le_rfl
    have h1 := maxRealizedDefect_upper (Q R) (hc R le_rfl)
    have h2 := hd R le_rfl
    unfold Claims.PaperLevel.defect at h2
    rw [hc R le_rfl] at h2
    unfold DefectVal at h1
    rw [h2] at h1
    exact h1

end Arrangement

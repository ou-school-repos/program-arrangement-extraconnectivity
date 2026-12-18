import Arrangement.HullSliceRecurrence
import Arrangement.EseqEqualityResearch
import Arrangement.FractureArith
import Arrangement.DefectCollisionHull
import Mathlib.Data.List.Perm.Basic

/-!
# Attainment of the maximal defect `E(R)` in `A(n,k)`

This module proves the structural range for which the universal defect ceiling
`E_seq R` is attained by an `R`-set in `A(k·R, k)`:

* existence for `R ≤ 3 * 2^(k-1)` (binary balls below `2^k`, and a ternary lift
  of two full `(k-1)`-cubes plus a nested binary ball above `2^k`);
* conversely, equality forces `R ≤ 3 * 2^(k-1)`, by induction on the dimension
  using the deficit decomposition and the equality-partition lemmas in
  `EseqEqualityResearch`.
-/

namespace Arrangement
open Finset

noncomputable section
open Classical

variable {n k : ℕ}

/-! ## Fixed-dimension Hamming-ball cardinality -/

lemma hamming_ball_card_fixed_d {R n k d : ℕ}
    (hR : R ≤ 2 ^ d) (hk : d ≤ k) (hnk : k + d ≤ n) :
    (hamming_ball_subset R n k d hk hnk).card = R := by
  unfold hamming_ball_subset
  have hinj := embed_vertex_injective_cube n k d hk hnk
  have h_inj_on : Set.InjOn (fun i => embed_vertex n k d (nat_to_cube d i) hk hnk)
      ↑(Finset.range R) := by
    intro i hi j hj heq
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hi' : i < 2 ^ d := lt_of_lt_of_le hi hR
    have hj' : j < 2 ^ d := lt_of_lt_of_le hj hR
    exact nat_to_cube_injective d i j hi' hj' (hinj heq)
  rw [Finset.card_image_of_injOn h_inj_on, Finset.card_range]

private lemma bit_length_pred_le (R : ℕ) : bit_length (R - 1) ≤ R - 1 := by
  rw [bit_length_eq_size]
  exact Nat.size_le.mpr (Nat.lt_two_pow_self (n := R - 1))

private lemma le_two_pow_bit_length_pred (R : ℕ) : R ≤ 2 ^ bit_length (R - 1) := by
  have h := Nat.lt_size_self (R - 1)
  rw [← bit_length_eq_size] at h
  omega

private lemma dim_add_bit_length_le_mul {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) :
    k + bit_length (R - 1) ≤ k * R := by
  have hd := bit_length_pred_le R
  have hmul : R - 1 ≤ k * (R - 1) := by
    calc R - 1 = 1 * (R - 1) := by simp
      _ ≤ k * (R - 1) := Nat.mul_le_mul_right (R - 1) hk
  have hkR : k ≤ k * R := by
    calc k = k * 1 := by ring
      _ ≤ k * R := Nat.mul_le_mul_left k hR
  have hsub := Nat.mul_sub_left_distrib k R 1
  simp only [mul_one] at hsub
  omega

/-! ## Existence below the binary threshold -/

private lemma exists_maxDefect_le_two_pow (k R : ℕ) (hk : 1 ≤ k) (hR : 1 ≤ R)
    (hpow : R ≤ 2 ^ k) :
    ∃ S : Finset (ArrVertex (k * R) k), S.card = R ∧
      R * k - sum_unique_roots S = E_seq R := by
  classical
  let n := k * R
  let d := bit_length (R - 1)
  have hpowd : R ≤ 2 ^ d := by
    dsimp [d]
    exact le_two_pow_bit_length_pred R
  have hdk : d ≤ k := by
    dsimp [d]
    rw [bit_length_eq_size]
    exact Nat.size_le.mpr (by omega)
  have hnk : k + d ≤ n := by
    dsimp [n, d]
    exact dim_add_bit_length_le_mul hk hR
  let S := hamming_ball_subset R n k d hdk hnk
  have hcard : S.card = R := by
    dsimp [S]
    exact hamming_ball_card_fixed_d (d := d) hpowd hdk hnk
  have hroots : sum_unique_roots S + E_seq R = R * k := by
    dsimp [S]
    exact hb_sum_unique_roots_fixed_d R hpowd hdk hnk
  refine ⟨S, hcard, ?_⟩
  omega

lemma embed_vertex_coord_lt_any {R n k d : ℕ}
    (hk : d ≤ k) (hnk : k + d ≤ n)
    {w : ArrVertex n k} (hw : w ∈ hamming_ball_subset R n k d hk hnk)
    (i : Fin k) : w.1 i < 2 * k := by
  unfold hamming_ball_subset at hw
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
  unfold embed_vertex embed_cube
  by_cases hp : i.val < d
  · simp only [hp, ↓reduceDIte]
    by_cases hbit : (nat_to_cube d j) ⟨i.val, hp⟩ = true
    · simp only [hbit, ↓reduceIte, Fin.val_mk]
      omega
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, Fin.val_mk]
      omega
  · simp only [hp, ↓reduceDIte, Fin.val_mk]
    omega

/-- Structural data of the layered ternary lift
`(Q_k × {s0,s1}) ∪ (HB_b × {s2})` in ambient dimension `n`. -/
structure TernaryLiftData (k b n : ℕ) where
  hnk : k + k ≤ n
  Q : Finset (ArrVertex n k)
  HB : Finset (ArrVertex n k)
  hQeq : Q = hamming_ball_subset (2 ^ k) n k k le_rfl hnk
  hHBeq : HB = hamming_ball_subset b n k k le_rfl hnk
  s0 : Fin n
  s1 : Fin n
  s2 : Fin n
  hs0val : s0.val = 2 * k
  hs1val : s1.val = 2 * k + 1
  hs2val : s2.val = 2 * k + 2
  hs01 : s0 ≠ s1
  hs02 : s0 ≠ s2
  hs12 : s1 ≠ s2
  havoid0 : ∀ {w : ArrVertex n k}, w ∈ Q → Avoids s0 w
  havoid1 : ∀ {w : ArrVertex n k}, w ∈ Q → Avoids s1 w
  havoid2 : ∀ {w : ArrVertex n k}, w ∈ HB → Avoids s2 w
  L0 : Finset (ArrVertex n (k + 1))
  L1 : Finset (ArrVertex n (k + 1))
  L2 : Finset (ArrVertex n (k + 1))
  S : Finset (ArrVertex n (k + 1))
  hSdef : S = L0 ∪ L1 ∪ L2
  hQcard : Q.card = 2 ^ k
  hHBcard : HB.card = b
  hScard : S.card = 2 ^ (k + 1) + b
  hprojS : projectionPool S = Q
  hslice0 : sliceAt S s0 = Q
  hslice1 : sliceAt S s1 = Q
  hslice2 : sliceAt S s2 = HB
  hslice_other : ∀ s : Fin n, s ≠ s0 → s ≠ s1 → s ≠ s2 → sliceAt S s = ∅
  hL0last : ∀ v ∈ L0, lastSym v = s0
  hL1last : ∀ v ∈ L1, lastSym v = s1
  hL2last : ∀ v ∈ L2, lastSym v = s2
  hmemL0 : ∀ w (hw : w ∈ Q), appendLast w s0 (havoid0 hw) ∈ L0
  hmemL1 : ∀ w (hw : w ∈ Q), appendLast w s1 (havoid1 hw) ∈ L1
  hmemL2 : ∀ w (hw : w ∈ HB), appendLast w s2 (havoid2 hw) ∈ L2
  hexL0 : ∀ {x}, x ∈ L0 → ∃ w, ∃ hw : w ∈ Q, appendLast w s0 (havoid0 hw) = x
  hexL1 : ∀ {x}, x ∈ L1 → ∃ w, ∃ hw : w ∈ Q, appendLast w s1 (havoid1 hw) = x
  hexL2 : ∀ {x}, x ∈ L2 → ∃ w, ∃ hw : w ∈ HB, appendLast w s2 (havoid2 hw) = x
  hHBsubsetQ : HB ⊆ Q
  hdefect : (2 ^ (k + 1) + b) * (k + 1) - sum_unique_roots S =
    E_seq (2 ^ (k + 1) + b)

/-- Shared ternary-lift construction: ambient dimension `n`, lower dimension
`k`, and residual binary-ball size `b` with `1 ≤ b ≤ 2^k`. -/
def exists_ternary_lift_data (k b n : ℕ)
    (hb1 : 1 ≤ b) (hb : b ≤ 2 ^ k) (hn : 2 * k + 2 < n) :
    TernaryLiftData k b n := by
  classical
  let t := b
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have htpos : 1 ≤ t := by dsimp [t]; exact hb1
  have htle : t ≤ 2 ^ k := by dsimp [t]; exact hb
  have hnk : k + k ≤ n := by omega
  let s0 : Fin n := ⟨2 * k, by omega⟩
  let s1 : Fin n := ⟨2 * k + 1, by omega⟩
  let s2 : Fin n := ⟨2 * k + 2, by omega⟩
  have hs01 : s0 ≠ s1 := by intro h; have := congrArg Fin.val h; simp [s0, s1] at this
  have hs02 : s0 ≠ s2 := by intro h; have := congrArg Fin.val h; simp [s0, s2] at this
  have hs12 : s1 ≠ s2 := by intro h; have := congrArg Fin.val h; simp [s1, s2] at this
  let Q := hamming_ball_subset (2 ^ k) n k k le_rfl hnk
  let HB := hamming_ball_subset t n k k le_rfl hnk
  have hQcard : Q.card = 2 ^ k := by
    dsimp [Q]
    exact hamming_ball_card_fixed_d (d := k) le_rfl le_rfl hnk
  have hHBcard : HB.card = t := by
    dsimp [HB]
    exact hamming_ball_card_fixed_d (d := k) htle le_rfl hnk
  have havoid : ∀ (s : Fin n), (∀ i : Fin k, s.val = 2 * k ∨ s.val = 2 * k + 1 ∨ s.val = 2 * k + 2) →
      ∀ {w : ArrVertex n k}, w ∈ Q → Avoids s w := by
    intro s hs w hw i
    have hlt := embed_vertex_coord_lt_any (R := 2 ^ k) (d := k) le_rfl hnk hw i
    dsimp [Avoids]
    rcases hs i with h | h | h <;> omega
  have havoid0 : ∀ {w : ArrVertex n k}, w ∈ Q → Avoids s0 w := fun hw =>
    havoid s0 (by intro _; left; rfl) hw
  have havoid1 : ∀ {w : ArrVertex n k}, w ∈ Q → Avoids s1 w := fun hw =>
    havoid s1 (by intro _; right; left; rfl) hw
  have havoid2 : ∀ {w : ArrVertex n k}, w ∈ HB → Avoids s2 w := by
    intro w hw i
    have hlt : w.1 i < 2 * k := by
      dsimp only [HB] at hw
      exact embed_vertex_coord_lt_any (R := t) (d := k) le_rfl hnk hw i
    intro heq
    have hv := congrArg Fin.val heq
    have hs2v : (s2 : Fin n).val = 2 * k + 2 := rfl
    omega
  let L0 : Finset (ArrVertex n (k + 1)) :=
    Q.attach.image (fun w => appendLast w.1 s0 (havoid0 w.2))
  let L1 : Finset (ArrVertex n (k + 1)) :=
    Q.attach.image (fun w => appendLast w.1 s1 (havoid1 w.2))
  let L2 : Finset (ArrVertex n (k + 1)) :=
    HB.attach.image (fun w => appendLast w.1 s2 (havoid2 w.2))
  let S : Finset (ArrVertex n (k + 1)) := L0 ∪ L1 ∪ L2
  have hL0card : L0.card = Q.card := by
    dsimp [L0]
    rw [Finset.card_image_of_injective _ (by
      intro a b hab
      apply Subtype.ext
      have := congrArg projLast hab
      simpa using this)]
    exact Finset.card_attach
  have hL1card : L1.card = Q.card := by
    dsimp [L1]
    rw [Finset.card_image_of_injective _ (by
      intro a b hab
      apply Subtype.ext
      have := congrArg projLast hab
      simpa using this)]
    exact Finset.card_attach
  have hL2card : L2.card = HB.card := by
    dsimp [L2]
    rw [Finset.card_image_of_injective _ (by
      intro a b hab
      apply Subtype.ext
      have := congrArg projLast hab
      simpa using this)]
    exact Finset.card_attach
  have hL0last : ∀ v ∈ L0, lastSym v = s0 := by
    intro v hv
    dsimp [L0] at hv
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv
    simp
  have hL1last : ∀ v ∈ L1, lastSym v = s1 := by
    intro v hv
    dsimp [L1] at hv
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv
    simp
  have hL2last : ∀ v ∈ L2, lastSym v = s2 := by
    intro v hv
    dsimp [L2] at hv
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv
    simp
  have hdisj01 : Disjoint L0 L1 := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    have h0 := hL0last v hv0
    have h1 := hL1last v hv1
    exact hs01 (h0.symm.trans h1)
  have hdisj02 : Disjoint L0 L2 := by
    rw [Finset.disjoint_left]
    intro v hv0 hv2
    exact hs02 ((hL0last v hv0).symm.trans (hL2last v hv2))
  have hdisj12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hs12 ((hL1last v hv1).symm.trans (hL2last v hv2))
  have hdisj012 : Disjoint (L0 ∪ L1) L2 := by
    rw [Finset.disjoint_left]
    intro v hv hv2
    rcases Finset.mem_union.mp hv with h0 | h1
    · exact (Finset.disjoint_left.mp hdisj02) h0 hv2
    · exact (Finset.disjoint_left.mp hdisj12) h1 hv2
  have hScard : S.card = 2 ^ (k + 1) + b := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hdisj012,
      Finset.card_union_of_disjoint hdisj01, hL0card, hL1card, hL2card,
      hQcard, hHBcard]
    omega
  -- projection pool of S is Q
  have hprojS : projectionPool S = Q := by
    ext w
    rw [mem_projectionPool]
    constructor
    · rintro ⟨v, hvS, rfl⟩
      dsimp [S] at hvS
      rcases Finset.mem_union.mp hvS with hv01 | hv2
      · rcases Finset.mem_union.mp hv01 with hv0 | hv1
        · dsimp [L0] at hv0
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv0
          simpa only [projLast_appendLast] using u.2
        · dsimp [L1] at hv1
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv1
          simpa only [projLast_appendLast] using u.2
      · dsimp [L2] at hv2
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv2
        have hsub : HB ⊆ Q := by
          dsimp [HB, Q]
          intro x hx
          unfold hamming_ball_subset at hx ⊢
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_image.mpr ⟨j, by
            rw [Finset.mem_range] at hj ⊢; omega, rfl⟩
        simpa using hsub u.2
    · intro hwQ
      refine ⟨appendLast w s0 (havoid0 hwQ), ?_, by simp⟩
      dsimp [S]
      rw [Finset.mem_union]
      left
      rw [Finset.mem_union]
      left
      dsimp [L0]
      exact Finset.mem_image.mpr ⟨⟨w, hwQ⟩, Finset.mem_attach _ _, rfl⟩
  -- slice characterisations
  have hslice0 : sliceAt S s0 = Q := by
    ext w
    rw [mem_sliceAt]
    constructor
    · rintro ⟨v, hvS, hvlast, hvproj⟩
      dsimp [S] at hvS
      rcases Finset.mem_union.mp hvS with hv01 | hv2
      · rcases Finset.mem_union.mp hv01 with hv0 | hv1
        · dsimp [L0] at hv0
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv0
          simp at hvproj
          subst hvproj
          exact u.2
        · exfalso; exact hs01 (hvlast.symm.trans (hL1last v hv1))
      · exfalso; exact hs02 (hvlast.symm.trans (hL2last v hv2))
    · intro hwQ
      refine ⟨appendLast w s0 (havoid0 hwQ), ?_, by simp, by simp⟩
      dsimp [S]
      rw [Finset.mem_union]
      left
      rw [Finset.mem_union]
      left
      dsimp [L0]
      exact Finset.mem_image.mpr ⟨⟨w, hwQ⟩, Finset.mem_attach _ _, rfl⟩
  have hslice1 : sliceAt S s1 = Q := by
    ext w
    rw [mem_sliceAt]
    constructor
    · rintro ⟨v, hvS, hvlast, hvproj⟩
      dsimp [S] at hvS
      rcases Finset.mem_union.mp hvS with hv01 | hv2
      · rcases Finset.mem_union.mp hv01 with hv0 | hv1
        · exfalso; exact hs01 ((hL0last v hv0).symm.trans hvlast)
        · dsimp [L1] at hv1
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv1
          simp at hvproj
          subst hvproj
          exact u.2
      · exfalso; exact hs12 (hvlast.symm.trans (hL2last v hv2))
    · intro hwQ
      refine ⟨appendLast w s1 (havoid1 hwQ), ?_, by simp, by simp⟩
      dsimp [S]
      rw [Finset.mem_union]
      left
      rw [Finset.mem_union]
      right
      dsimp [L1]
      exact Finset.mem_image.mpr ⟨⟨w, hwQ⟩, Finset.mem_attach _ _, rfl⟩
  have hslice2 : sliceAt S s2 = HB := by
    ext w
    rw [mem_sliceAt]
    constructor
    · rintro ⟨v, hvS, hvlast, hvproj⟩
      dsimp [S] at hvS
      rcases Finset.mem_union.mp hvS with hv01 | hv2
      · rcases Finset.mem_union.mp hv01 with hv0 | hv1
        · exfalso; exact hs02 ((hL0last v hv0).symm.trans hvlast)
        · exfalso; exact hs12 ((hL1last v hv1).symm.trans hvlast)
      · dsimp [L2] at hv2
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv2
        simp at hvproj
        subst hvproj
        exact u.2
    · intro hwHB
      refine ⟨appendLast w s2 (havoid2 hwHB), ?_, by simp, by simp⟩
      dsimp [S]
      rw [Finset.mem_union]
      right
      dsimp [L2]
      exact Finset.mem_image.mpr ⟨⟨w, hwHB⟩, Finset.mem_attach _ _, rfl⟩
  have hslice_other : ∀ s : Fin n, s ≠ s0 → s ≠ s1 → s ≠ s2 →
      sliceAt S s = ∅ := by
    intro s hs0 hs1 hs2
    ext w
    simp only [Finset.notMem_empty, iff_false]
    intro hw
    rw [mem_sliceAt] at hw
    obtain ⟨v, hvS, hvlast, -⟩ := hw
    dsimp [S] at hvS
    rcases Finset.mem_union.mp hvS with hv01 | hv2
    · rcases Finset.mem_union.mp hv01 with hv0 | hv1
      · exact hs0 (hvlast.symm.trans (hL0last v hv0))
      · exact hs1 (hvlast.symm.trans (hL1last v hv1))
    · exact hs2 (hvlast.symm.trans (hL2last v hv2))
  have hsumSlices : ∑ s : Fin n, sum_unique_roots (sliceAt S s) =
      sum_unique_roots Q + sum_unique_roots Q + sum_unique_roots HB := by
    let T : Finset (Fin n) := {s0, s1, s2}
    have hzero : ∀ s ∈ (Finset.univ : Finset (Fin n)), s ∉ T →
        sum_unique_roots (sliceAt S s) = 0 := by
      intro s _ hsnot
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hsnot
      obtain ⟨hs0, hs1, hs2⟩ := hsnot
      rw [hslice_other s hs0 hs1 hs2]
      simp [sum_unique_roots, unique_roots]
    have hsub := Finset.sum_subset (Finset.subset_univ T) hzero
    refine hsub.symm.trans ?_
    have hsumT : ∑ x ∈ T, sum_unique_roots (sliceAt S x) =
        sum_unique_roots Q + sum_unique_roots Q + sum_unique_roots HB := by
      dsimp [T]
      rw [Finset.sum_insert (by simp [hs01, hs02])]
      rw [Finset.sum_insert (by simp [hs12])]
      rw [Finset.sum_singleton, hslice0, hslice1, hslice2]
      omega
    exact hsumT
  have hrootSlice := sum_unique_roots_slice S
  rw [hprojS, hsumSlices] at hrootSlice
  have hrootsQ : sum_unique_roots Q + E_seq (2 ^ k) = (2 ^ k) * k := by
    dsimp [Q]
    exact hb_sum_unique_roots_fixed_d (2 ^ k) le_rfl le_rfl hnk
  have hrootsHB : sum_unique_roots HB + E_seq t = t * k := by
    dsimp [HB]
    exact hb_sum_unique_roots_fixed_d t htle le_rfl hnk
  have hrootsHBb : sum_unique_roots HB + E_seq b = b * k := by
    simpa [t] using hrootsHB
  have hE : E_seq (2 ^ (k + 1) + b) =
      2 * E_seq (2 ^ k) + 2 ^ k + E_seq b + b := by
    have h1 : E_seq (2 ^ (k + 1)) = 2 * E_seq (2 ^ k) + 2 ^ k := by
      have := E_two_pow_succ k
      simpa using this
    have h2 : E_seq (2 ^ (k + 1) + b) =
        E_seq (2 ^ (k + 1)) + E_seq b + b := by
      apply E_two_pow_add' (k + 1) b
      omega
    rw [h2, h1]
  have hdefect : (2 ^ (k + 1) + b) * (k + 1) - sum_unique_roots S =
      E_seq (2 ^ (k + 1) + b) := by
    rw [hE]
    have hRmul : (2 ^ (k + 1) + b) * (k + 1) =
        2 * (2 ^ k * k) + 2 * 2 ^ k + b * k + b := by
      rw [hpow2]
      ring
    rw [hRmul, hrootSlice, hQcard]
    omega
  have hQeq' : Q = hamming_ball_subset (2 ^ k) n k k le_rfl hnk := rfl
  have hHBeq' : HB = hamming_ball_subset b n k k le_rfl hnk := by
    dsimp [HB, t]
  have hHBsubsetQ : HB ⊆ Q := by
    rw [hHBeq', hQeq']
    intro x hx
    unfold hamming_ball_subset at hx ⊢
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨j, by
      rw [Finset.mem_range] at hj ⊢; omega, rfl⟩
  exact {
    hnk := hnk
    Q := Q
    HB := HB
    hQeq := hQeq'
    hHBeq := hHBeq'
    s0 := s0
    s1 := s1
    s2 := s2
    hs0val := rfl
    hs1val := rfl
    hs2val := rfl
    hs01 := hs01
    hs02 := hs02
    hs12 := hs12
    havoid0 := havoid0
    havoid1 := havoid1
    havoid2 := havoid2
    L0 := L0
    L1 := L1
    L2 := L2
    S := S
    hSdef := rfl
    hQcard := hQcard
    hHBcard := by simpa [t] using hHBcard
    hScard := hScard
    hprojS := hprojS
    hslice0 := hslice0
    hslice1 := hslice1
    hslice2 := hslice2
    hslice_other := hslice_other
    hL0last := hL0last
    hL1last := hL1last
    hL2last := hL2last
    hmemL0 := fun w hw => Finset.mem_image.mpr
      ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩
    hmemL1 := fun w hw => Finset.mem_image.mpr
      ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩
    hmemL2 := fun w hw => Finset.mem_image.mpr
      ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩
    hexL0 := by
      intro x hx
      dsimp [L0] at hx
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨u.1, u.2, rfl⟩
    hexL1 := by
      intro x hx
      dsimp [L1] at hx
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨u.1, u.2, rfl⟩
    hexL2 := by
      intro x hx
      dsimp [L2] at hx
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨u.1, u.2, rfl⟩
    hHBsubsetQ := hHBsubsetQ
    hdefect := hdefect
  }

/-! ## Positive slice-size list -/

private def ePosSliceSizes (S : Finset (ArrVertex n (k + 1))) : List ℕ :=
  ((List.finRange n).map (fun s => (sliceAt S s).card)).filter (fun a => 0 < a)

private lemma eList_sum_filter_pos (l : List ℕ) :
    (l.filter (fun a => 0 < a)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : 0 < a
    · simp [h, ih]
    · have : a = 0 := by omega
      subst this; simp [ih]

private lemma eList_foldr_max_filter_pos (l : List ℕ) :
    (l.filter (fun a => 0 < a)).foldr max 0 = l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : 0 < a
    · simp [h, ih]
    · have : a = 0 := by omega
      subst this; simp [ih]

private lemma eList_map_E_sum_filter_pos (l : List ℕ) :
    ((l.filter (fun a => 0 < a)).map E_seq).sum = (l.map E_seq).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : 0 < a
    · simp [h, ih]
    · have : a = 0 := by omega
      subst this; simp [ih, E_seq]

private lemma ePosSliceSizes_pos (S : Finset (ArrVertex n (k + 1))) :
    ∀ a ∈ ePosSliceSizes S, 0 < a := by
  intro a ha
  unfold ePosSliceSizes at ha
  simpa using (List.mem_filter.mp ha).2

private lemma ePosSliceSizes_sum (S : Finset (ArrVertex n (k + 1))) :
    (ePosSliceSizes S).sum = S.card := by
  unfold ePosSliceSizes
  rw [eList_sum_filter_pos, ← Fin.sum_univ_def]
  exact sum_card_sliceAt S

private lemma ePosSliceSizes_max (S : Finset (ArrVertex n (k + 1))) :
    (ePosSliceSizes S).foldr max 0 = maxSliceSize S := by
  unfold ePosSliceSizes maxSliceSize
  rw [eList_foldr_max_filter_pos]

private lemma ePosSliceSizes_mapE (S : Finset (ArrVertex n (k + 1))) :
    ((ePosSliceSizes S).map E_seq).sum =
      ∑ s : Fin n, E_seq (sliceAt S s).card := by
  unfold ePosSliceSizes
  rw [eList_map_E_sum_filter_pos, Fin.sum_univ_def, List.map_map]
  rfl

private lemma ePosSliceSizes_eq_map_filter (S : Finset (ArrVertex n (k + 1))) :
    ePosSliceSizes S =
      ((List.finRange n).filter (fun s => 0 < (sliceAt S s).card)).map
        (fun s => (sliceAt S s).card) := by
  unfold ePosSliceSizes
  exact List.filter_map

private lemma ePosSliceSizes_length (S : Finset (ArrVertex n (k + 1))) :
    (ePosSliceSizes S).length =
      (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)).card := by
  rw [ePosSliceSizes_eq_map_filter, List.length_map]
  have hnodup : ((List.finRange n).filter
      (fun s : Fin n => 0 < (sliceAt S s).card)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext s
  simp

private lemma perm_sum_eq {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    l₁.sum = l₂.sum := by
  have hf := h.foldr_eq (f := fun a b : ℕ => a + b) (b := 0)
  simpa [List.sum] using hf

private lemma perm_foldr_max_eq {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    l₁.foldr max 0 = l₂.foldr max 0 := by
  exact h.foldr_eq (f := max) (b := 0)

/-- Arithmetic equality-partition bound: if a positive list of at least two
slice sizes satisfies equality in the multi-slice estimate and every entry is at
most `3·2^(k−1)`, then its sum is at most `3·2^k`. -/
private lemma partition_size_bound {k : ℕ} (hk : 1 ≤ k) {l : List ℕ}
    (hpos : ∀ a ∈ l, 0 < a) (hlen : 2 ≤ l.length)
    (hbound : ∀ a ∈ l, a ≤ 3 * 2 ^ (k - 1))
    (heq : E_seq l.sum + l.foldr max 0 = (l.map E_seq).sum + l.sum) :
    l.sum ≤ 3 * 2 ^ k := by
  classical
  let le : ℕ → ℕ → Bool := fun a b => decide (a ≤ b)
  let m := l.mergeSort le
  have hperm : m.Perm l := List.mergeSort_perm l le
  have hpw : List.Pairwise (fun a b => le a b = true) m :=
    List.pairwise_mergeSort (le := le)
      (by intro a b c h1 h2; simp [le] at h1 h2 ⊢; omega)
      (by intro a b; simp [le]; omega) l
  have hmlen : m.length = l.length := hperm.length_eq
  have hmpos : ∀ a ∈ m, 0 < a := by
    intro a ha
    exact hpos a ((hperm.mem_iff).mp ha)
  have hmbound : ∀ a ∈ m, a ≤ 3 * 2 ^ (k - 1) := by
    intro a ha
    exact hbound a ((hperm.mem_iff).mp ha)
  have heq_m : E_seq m.sum + m.foldr max 0 = (m.map E_seq).sum + m.sum := by
    have hs : m.sum = l.sum := perm_sum_eq hperm
    have hf : m.foldr max 0 = l.foldr max 0 := perm_foldr_max_eq hperm
    have hm : (m.map E_seq).sum = (l.map E_seq).sum := perm_sum_eq (hperm.map E_seq)
    rw [hs, hf, hm]
    exact heq
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    subst hk'
    rw [show k' + 1 - 1 = k' by omega, pow_succ]
    ring
  rcases m with _ | ⟨a, m₁⟩
  · simp at hmlen; omega
  rcases m₁ with _ | ⟨b, rest⟩
  · simp at hmlen; omega
  have hab : a ≤ b := by
    have := (List.pairwise_cons.mp hpw).1 b (by simp)
    simpa [le] using this
  have hpw_tail := (List.pairwise_cons.mp hpw).2
  have hbrest_all := (List.pairwise_cons.mp hpw_tail).1
  have hb_all : ∀ x ∈ rest, b ≤ x := by
    intro x hx
    have := hbrest_all x (by simp [hx])
    simpa [le] using this
  have ha_all_rest : ∀ x ∈ rest, a ≤ x := by
    intro x hx
    have := (List.pairwise_cons.mp hpw).1 x (by simp [hx])
    simpa [le] using this
  have hrestlen : rest.length + 2 = l.length := by
    rw [← hmlen]; simp
  rcases rest with _ | ⟨c, rest'⟩
  · -- length 2: l.sum = a + b
    have hsum : l.sum = a + b := by
      have hs := perm_sum_eq hperm
      -- m = [a,b]
      simpa using hs.symm
    have ha := hmbound a (by simp)
    have hb := hmbound b (by simp)
    omega
  rcases rest' with _ | ⟨d, rest''⟩
  · -- length 3: l.sum = a + b + c
    have hbc : b ≤ c := hb_all c (by simp)
    have hsum : l.sum = a + b + c := by
      have hs := perm_sum_eq hperm
      simpa [add_assoc] using hs.symm
    have hfold3 : (a :: b :: [c]).foldr max 0 = (b :: [c]).foldr max 0 := by
      simp only [List.foldr]
      exact max_eq_right (le_trans hab (le_max_left _ _))
    have heq3 : E_seq (a + (b :: [c]).sum) + (b :: [c]).foldr max 0 =
        E_seq a + ((b :: [c]).map E_seq).sum + (a + (b :: [c]).sum) := by
      have h' := heq_m
      rw [hfold3] at h'
      simpa using h'
    have hcpos : 0 < c := hmpos c (by simp)
    have habc : a ≤ b := hab
    have hge : ∀ x ∈ (b :: [c]), a ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hab
      · rw [List.mem_singleton.mp hx]
        exact le_trans hab hbc
    obtain ⟨hj, hsum_pow⟩ :=
      (smallest_slice_drop a (b :: [c]) (hmpos a (by simp)) hge (by simp) heq3).1
    have hc_bound := hmbound c (by simp)
    have h2j : 2 ^ hj = b + c := by
      simpa using hsum_pow.symm
    have h2j_le : 2 ^ hj ≤ 3 * 2 ^ k := by
      have hb := hmbound b (by simp)
      have : b + c ≤ 2 * (3 * 2 ^ (k - 1)) := by omega
      rw [← h2j] at this
      omega
    have hjpos : 1 ≤ hj := by
      by_contra hnot
      have h0 : hj = 0 := by omega
      rw [h0] at hsum_pow
      simp at hsum_pow
      have hbpos : 0 < b := hmpos b (by simp)
      have hcpos : 0 < c := hmpos c (by simp)
      omega
    have hjle : hj ≤ k + 1 := by
      by_contra hnot
      have hkg : k + 2 ≤ hj := by omega
      have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hkg
      have hk2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
      rw [hk2] at hp
      omega
    have hsum_le : l.sum ≤ 3 * 2 ^ k := by
      rw [hsum]
      have hle_bc : b ≤ 2 ^ (hj - 1) := by
        have hj_eq : hj = (hj - 1) + 1 := by omega
        have h2eq : 2 ^ hj = 2 * 2 ^ (hj - 1) := by
          conv_lhs => rw [hj_eq, pow_succ]
          ring
        omega
      have hp_le : 2 ^ hj ≤ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hjle
      have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have hale : a ≤ 2 ^ (hj - 1) := le_trans hab hle_bc
      have hsum3 : a + b + c = a + 2 ^ hj := by omega
      rw [hsum3]
      -- a ≤ 2^(hj-1), 2^hj ≤ 2^(k+1)
      have hp1 : 2 ^ (hj - 1) ≤ 2 ^ k := by
        apply Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
        omega
      omega
    exact hsum_le
  · -- length at least 4: m = a :: b :: c :: d :: rest''
    have hrest2 : 2 ≤ (c :: d :: rest'').length := by simp
    have ha_tail : ∀ x ∈ (c :: d :: rest''), a ≤ x := ha_all_rest
    have hb_tail : ∀ x ∈ (c :: d :: rest''), b ≤ x := hb_all
    have hfold4 : (a :: b :: c :: d :: rest'').foldr max 0 =
        (b :: c :: d :: rest'').foldr max 0 := by
      simp only [List.foldr]
      exact max_eq_right (le_trans hab (le_max_left _ _))
    have heq4 : E_seq (a + (b :: c :: d :: rest'').sum) +
        (b :: c :: d :: rest'').foldr max 0 =
        E_seq a + ((b :: c :: d :: rest'').map E_seq).sum +
          (a + (b :: c :: d :: rest'').sum) := by
      have h' := heq_m
      rw [hfold4] at h'
      simpa using h'
    exact False.elim (no_four_slices a b (c :: d :: rest'')
      (hmpos a (by simp)) hab hb_tail hrest2 heq4)

private lemma one_le_popcount_of_pos (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ popcount n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn0 : n ≠ 0 := by omega
    have hp : popcount n = n % 2 + popcount (n / 2) := by
      rw [popcount, dite_eq_right hn0]
    rw [hp]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hn2 : 2 ≤ n := by omega
      have hpos : 1 ≤ n / 2 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have := ih (n / 2) hlt hpos
      omega
    · omega

private lemma E_seq_ge_self_of_four {R : ℕ} (hR : 4 ≤ R) :
    R ≤ E_seq R := by
  induction R, hR using Nat.le_induction with
  | base => norm_num [E_seq, popcount]
  | succ n hn ih =>
    have hp := one_le_popcount_of_pos n (by omega)
    have hE : E_seq (n + 1) = E_seq n + popcount n := rfl
    omega

private lemma sum_unique_roots_dim_one {n : ℕ} (S : Finset (ArrVertex n 1))
    (hne : S.Nonempty) : sum_unique_roots S = 1 := by
  rw [sum_unique_roots_eq_sum, Fin.sum_univ_one]
  unfold unique_roots
  have hconst : ∀ v w : ArrVertex n 1, drop_pos v 0 = drop_pos w 0 := by
    intro v w
    funext x
    have hx0 : x.1 = 0 := Fin.ext (by have := x.1.isLt; omega)
    exact absurd hx0 x.2
  obtain ⟨v, hv⟩ := hne
  have himg : S.image (fun w => drop_pos w 0) = {drop_pos v 0} := by
    apply Finset.ext
    intro r
    rw [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨w, hw, hwr⟩
      rw [← hwr, hconst w v]
    · intro hr
      subst hr
      exact ⟨v, hv, rfl⟩
  rw [himg, Finset.card_singleton]

private theorem maxDefect_bound_aux (k : ℕ) :
    ∀ {n R : ℕ} (S : Finset (ArrVertex n k)),
      1 ≤ k → S.card = R →
      R * k - sum_unique_roots S = E_seq R →
      R ≤ 3 * 2 ^ (k - 1) := by
  induction k with
  | zero =>
    intro n R S hk
    omega
  | succ k ih =>
    intro n R S hk hS hD
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · -- ambient dimension 1
      subst hk0
      simp only [Nat.add_sub_cancel, pow_zero, mul_one] at hD ⊢
      by_cases hR0 : R = 0
      · omega
      · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hroots := sum_unique_roots_dim_one S hne
        rw [hroots] at hD
        by_contra hgt
        have h4 : 4 ≤ R := by omega
        have hE := E_seq_ge_self_of_four h4
        omega
    · -- ambient dimension k+1, child dimension k
      by_cases hR0 : R = 0
      · omega
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let l := ePosSliceSizes S
      by_cases hlen : 2 ≤ l.length
      · -- multi-slice branch
        obtain ⟨hMle, hEle, hdecomp⟩ := deficit_slice_decomposition S
        have hDcard : S.card * (k + 1) - sum_unique_roots S = E_seq S.card := by
          have hD' := hD
          rw [← hS] at hD'
          exact hD'
        have hzero : E_seq S.card - (S.card * (k + 1) - sum_unique_roots S) = 0 := by
          rw [hDcard]
          exact Nat.sub_self _
        rw [hzero] at hdecomp
        have ht1 : (projectionPool S).card - maxSliceSize S = 0 := by omega
        have ht2 : E_seq S.card -
            ((S.card - maxSliceSize S) + ∑ s : Fin n, E_seq (sliceAt S s).card) = 0 := by
          omega
        have ht3 : ∑ s : Fin n, (E_seq (sliceAt S s).card -
            ((sliceAt S s).card * k - sum_unique_roots (sliceAt S s))) = 0 := by
          omega
        have hsliceBound : ∀ s : Fin n, 0 < (sliceAt S s).card →
            (sliceAt S s).card ≤ 3 * 2 ^ (k - 1) := by
          intro s hs
          have hdelta := (Finset.sum_eq_zero_iff.mp ht3) s (Finset.mem_univ s)
          have hDle : (sliceAt S s).card * k - sum_unique_roots (sliceAt S s) ≤
              E_seq (sliceAt S s).card := by
            have := sum_unique_roots_lower_bound (sliceAt S s).card (sliceAt S s) rfl
            omega
          have hdefEq : (sliceAt S s).card * k - sum_unique_roots (sliceAt S s) =
              E_seq (sliceAt S s).card := by omega
          exact ih (sliceAt S s) hkpos rfl hdefEq
        have hpoly0 : E_seq S.card =
            (S.card - maxSliceSize S) + ∑ s : Fin n, E_seq (sliceAt S s).card := by
          omega
        have hpoly_l : E_seq l.sum + l.foldr max 0 =
            (l.map E_seq).sum + l.sum := by
          have hsuml := ePosSliceSizes_sum S
          have hmaxl := ePosSliceSizes_max S
          have hmapl := ePosSliceSizes_mapE S
          have hMleS : maxSliceSize S ≤ S.card :=
            (maxSliceSize_le_pool S).trans (card_pool_le S)
          have h1 : maxSliceSize S = l.foldr max 0 := hmaxl.symm
          have h2 : (∑ s : Fin n, E_seq (sliceAt S s).card) = (l.map E_seq).sum :=
            hmapl.symm
          have h3 : S.card = l.sum := hsuml.symm
          rw [h1, h2, h3] at hpoly0
          have hMle' : l.foldr max 0 ≤ l.sum := by
            rw [← h1, ← h3]
            exact hMleS
          omega
        have hposl := ePosSliceSizes_pos S
        have hboundl : ∀ a ∈ l, a ≤ 3 * 2 ^ (k - 1) := by
          intro a ha
          dsimp only [l] at ha
          unfold ePosSliceSizes at ha
          rw [List.mem_filter] at ha
          obtain ⟨hma, hposp⟩ := ha
          rw [List.mem_map] at hma
          obtain ⟨s, -, rfl⟩ := hma
          exact hsliceBound s (by simpa using hposp)
        have hsumBound := partition_size_bound hkpos hposl hlen hboundl hpoly_l
        rw [ePosSliceSizes_sum, hS] at hsumBound
        exact hsumBound
      · -- single-slice branch
        let A : Finset (Fin n) :=
          Finset.univ.filter (fun s => 0 < (sliceAt S s).card)
        have hAp : ∀ s : Fin n,
            s ∈ A ↔ 0 < (sliceAt S s).card := by
          intro s; simp [A]
        have hAcard_le : A.card ≤ 1 := by
          have hl_len : l.length = A.card := ePosSliceSizes_length S
          omega
        obtain ⟨v, hv⟩ := hSne
        let s0 := lastSym v
        have hs0A : s0 ∈ A := by
          rw [hAp]
          have hmem : projLast v ∈ sliceAt S s0 := by
            rw [mem_sliceAt]
            exact ⟨v, hv, rfl, rfl⟩
          exact Finset.card_pos.mpr ⟨projLast v, hmem⟩
        have hunique : ∀ s ∈ A, s = s0 := by
          intro s hs
          exact Finset.card_le_one.mp hAcard_le s hs s0 hs0A
        have hall_last : ∀ w ∈ S, lastSym w = s0 := by
          intro w hw
          have hwA : lastSym w ∈ A := by
            rw [hAp]
            have hmem : projLast w ∈ sliceAt S (lastSym w) := by
              rw [mem_sliceAt]
              exact ⟨w, hw, rfl, rfl⟩
            exact Finset.card_pos.mpr ⟨projLast w, hmem⟩
          exact hunique _ hwA
        let Q := sliceAt S s0
        have hQcard : Q.card = R := by
          dsimp only [Q]
          rw [card_sliceAt]
          have hfilt : S.filter (fun w => lastSym w = s0) = S := by
            apply Finset.filter_true_of_mem
            intro w hw
            exact hall_last w hw
          rw [hfilt, hS]
        have hQslice_empty : ∀ s : Fin n, s ≠ s0 → sliceAt S s = ∅ := by
          intro s hs
          ext w
          simp only [Finset.notMem_empty, iff_false]
          intro hw
          rw [mem_sliceAt] at hw
          obtain ⟨u, huS, hulast, -⟩ := hw
          exact hs (hulast.symm.trans (hall_last u huS))
        have hprojQ : projectionPool S = Q := by
          ext w
          rw [mem_projectionPool]
          dsimp only [Q]
          rw [mem_sliceAt]
          constructor
          · rintro ⟨u, hu, rfl⟩
            exact ⟨u, hu, hall_last u hu, rfl⟩
          · rintro ⟨u, hu, -, hp⟩
            exact ⟨u, hu, hp⟩
        have hsumOnly : ∑ s : Fin n, sum_unique_roots (sliceAt S s) =
            sum_unique_roots Q := by
          rw [Finset.sum_eq_single s0]
          · intro s _ hs
            rw [hQslice_empty s hs]
            simp [sum_unique_roots, unique_roots]
          · intro hnot
            exact absurd (Finset.mem_univ s0) hnot
        have hrootSlice := sum_unique_roots_slice S
        rw [hprojQ, hsumOnly] at hrootSlice
        have hUS : sum_unique_roots S = R + sum_unique_roots Q := by
          rw [hrootSlice, hQcard]
        have hDQ : R * k - sum_unique_roots Q = E_seq R := by
          have hRk : R * (k + 1) = R * k + R := by ring
          omega
        have hboundQ : R ≤ 3 * 2 ^ (k - 1) := by
          have := ih Q hkpos hQcard hDQ
          simpa [hQcard] using this
        have hpowle : 2 ^ (k - 1) ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)
        have htarget : 3 * 2 ^ (k - 1) ≤ 3 * 2 ^ k :=
          Nat.mul_le_mul_left 3 hpowle
        exact le_trans hboundQ htarget

/-- **Converse range bound.** If an `R`-set in `A(n,k)` attains the universal
defect ceiling `E_seq R`, then `R ≤ 3·2^(k−1)`. -/
theorem defect_eq_E_seq_le_three_two_pow {n k R : ℕ} (hk : 1 ≤ k)
    (S : Finset (ArrVertex n k)) (hS : S.card = R)
    (hD : R * k - sum_unique_roots S = E_seq R) :
    R ≤ 3 * 2 ^ (k - 1) :=
  maxDefect_bound_aux k S hk hS hD

/-- **Existence for `R ≤ 3·2^(k−1)`.** In the frozen universe `A(k·R,k)` the
maximal defect `E_seq R` is attained throughout the binary-and-ternary range. -/
theorem exists_maxDefect_of_le_three_two_pow {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R)
    (hbound : R ≤ 3 * 2 ^ (k - 1)) :
    ∃ S : Finset (ArrVertex (k * R) k), S.card = R ∧
      R * k - sum_unique_roots S = E_seq R := by
  by_cases hpow : R ≤ 2 ^ k
  · exact exists_maxDefect_le_two_pow k R hk hR hpow
  · have hRlo : 2 ^ k < R := lt_of_not_ge hpow
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    subst hk'
    have hbound' : R ≤ 3 * 2 ^ k' := by simpa using hbound
    let n := (k' + 1) * R
    have hb1 : 1 ≤ R - 2 ^ (k' + 1) := by omega
    have hb : R - 2 ^ (k' + 1) ≤ 2 ^ k' := by omega
    have hn : 2 * k' + 2 < n := by
      dsimp [n]
      rcases Nat.eq_zero_or_pos k' with hk0 | hkpos
      · subst hk0
        have hR3 : R = 3 := by omega
        subst hR3
        norm_num
      · have hk1 : 2 ≤ k' + 1 := by omega
        have hRge : k' + 2 ≤ R := by
          have := Nat.lt_two_pow_self (n := k' + 1)
          omega
        have h1 : 2 * (k' + 2) ≤ (k' + 1) * R := by
          calc 2 * (k' + 2) = 2 * (k' + 2) := rfl
            _ ≤ (k' + 1) * (k' + 2) := Nat.mul_le_mul_right (k' + 2) hk1
            _ ≤ (k' + 1) * R := Nat.mul_le_mul_left (k' + 1) hRge
        omega
    let d := exists_ternary_lift_data k' (R - 2 ^ (k' + 1)) n hb1 hb hn
    refine ⟨d.S, ?_, ?_⟩
    · rw [d.hScard]
      omega
    · have hRsplit : R = 2 ^ (k' + 1) + (R - 2 ^ (k' + 1)) := by omega
      have hmul : R * (k' + 1) =
          (2 ^ (k' + 1) + (R - 2 ^ (k' + 1))) * (k' + 1) := by
        conv_lhs => rw [hRsplit]
      have hEeq : E_seq R = E_seq (2 ^ (k' + 1) + (R - 2 ^ (k' + 1))) := by
        conv_lhs => rw [hRsplit]
      calc
        R * (k' + 1) - sum_unique_roots d.S =
            (2 ^ (k' + 1) + (R - 2 ^ (k' + 1))) * (k' + 1) -
              sum_unique_roots d.S := by rw [hmul]
        _ = E_seq (2 ^ (k' + 1) + (R - 2 ^ (k' + 1))) := d.hdefect
        _ = E_seq R := hEeq.symm

/-- **Exact attainment range of `E(R)` in the frozen hull.** For `k ≥ 1` and
`R ≥ 1`, the maximum defect realized in `A(k·R,k)` equals `E_seq R` exactly up
to the ternary threshold `R ≤ 3·2^(k−1)`. -/
theorem maxRealizedDefect_eq_E_seq_iff {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) :
    maxRealizedDefect k R = E_seq R ↔ R ≤ 3 * 2 ^ (k - 1) := by
  constructor
  · intro hmax
    obtain ⟨W, hWcard⟩ := exists_finset_card_kR (by omega : 0 < k) R
    let s := Finset.univ.filter
      (fun W : Finset (ArrVertex (k * R) k) => W.card = R)
    have hne : s.Nonempty := ⟨W, by simp [s, hWcard]⟩
    obtain ⟨H, hHmem, hHsup⟩ := Finset.exists_mem_eq_sup s hne (DefectVal R)
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hHmem
    have hHdef : DefectVal R H = maxRealizedDefect k R := by
      unfold maxRealizedDefect
      exact hHsup.symm
    have hHre : DefectVal R H = E_seq R := hHdef.trans hmax
    exact defect_eq_E_seq_le_three_two_pow hk H hHmem hHre
  · intro hbound
    obtain ⟨S, hScard, hSdef⟩ :=
      exists_maxDefect_of_le_three_two_pow hk hR hbound
    refine le_antisymm ?_ ?_
    · unfold maxRealizedDefect
      rw [Finset.sup_le_iff]
      intro W hW
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
      unfold DefectVal
      have hlow := sum_unique_roots_lower_bound R W hW
      have hspec := hW
      omega
    · have hle : DefectVal R S ≤ maxRealizedDefect k R :=
        maxRealizedDefect_upper S hScard
      unfold DefectVal at hle
      omega


end

end Arrangement

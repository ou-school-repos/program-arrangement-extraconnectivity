import Arrangement.KappaRangeClosed
import Arrangement.HammingKappa
import Arrangement.CrossTop
import Arrangement.FreshSymbolCut
import Arrangement.EseqAttainmentResearch
import Arrangement.StarCut

/-!
# Ternary-band `Φ` and `κ_g`: closure of the lifted band

For ambient dimension `K = k + 1 ≥ 3`, volumes in the ternary band
`2^K < R = 2^K + b ≤ 3·2^(K−1)` are attained by the ternary lift
`T_{K,b} = (Q_k × {s₀,s₁}) ∪ (HB_b × {s₂})`.
This file proves its cardinality, defect, exact collision count `Ξ(K,R)`,
connectedness and symbol support, and closes the `κ_g` theorem throughout the
ternary band.
-/

namespace Arrangement

open Finset
open Arrangement.StarCut

noncomputable section
open Classical


lemma restrictFinset_proof_irrel {m k : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k))
    (hQ1 hQ2 : ∀ q ∈ Q, Avoids s q) :
    restrictFinset s Q hQ1 = restrictFinset s Q hQ2 := by
  unfold restrictFinset
  apply Finset.image_congr
  intro q _
  apply Subtype.ext
  funext i
  apply Fin.ext
  rfl

lemma restrictFinset_congr {m k : ℕ} (s : Fin (m + 1))
    {Q1 Q2 : Finset (ArrVertex (m + 1) k)} (hQ : Q1 = Q2)
    (hQ1 : ∀ q ∈ Q1, Avoids s q) (hQ2 : ∀ q ∈ Q2, Avoids s q) :
    restrictFinset s Q1 hQ1 = restrictFinset s Q2 hQ2 := by
  subst hQ
  exact restrictFinset_proof_irrel s Q1 hQ1 hQ2

/-- Alphabet restriction to the words avoiding a symbol preserves
cross-collisions. -/
lemma cross_collisions_restrictFinset {m k : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k)) (hQ : ∀ q ∈ Q, Avoids s q)
    (hm : k ≤ m) :
    cross_collisions (restrictFinset s Q hQ) = cross_collisions Q := by
  classical
  let V := restrictFinset s Q hQ
  have himg : V.image (addWord s) = Q := by
    ext w
    constructor
    · intro hw
      rw [Finset.mem_image] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      dsimp [V] at hv
      unfold restrictFinset at hv
      rw [Finset.mem_image] at hv
      obtain ⟨q, -, hq⟩ := hv
      have hqavoid : Avoids s q.1 := hQ q.1 q.2
      have hveq : removeWord s q.1 hqavoid = v := hq
      have : addWord s v = q.1 := by rw [← hveq, addWord_removeWord s q.1 hqavoid]
      rw [this]
      exact q.2
    · intro hw
      have havoid : Avoids s w := hQ w hw
      refine Finset.mem_image.mpr ⟨removeWord s w havoid, ?_, addWord_removeWord s w havoid⟩
      dsimp [V]
      unfold restrictFinset
      rw [Finset.mem_image]
      exact ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩
  let f : Fin m → Fin (m + 1) := fun x => addSym s x
  have hf : Set.InjOn f ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
    intro a _ b _ h
    exact addSym_injective s h
  have hkm : k ≤ m + 1 := le_trans hm (Nat.le_succ m)
  have hVU : ∀ v ∈ V, SymbolsIn (Finset.univ : Finset (Fin m)) v :=
    fun v _ r => Finset.mem_univ (v.1 r)
  have hmap : V.image (mapVertex (k := k) f hf hkm) = Q := by
    rw [← himg]
    apply Finset.image_congr
    intro v _
    apply Subtype.ext
    funext r
    rw [mapVertex_apply hf hkm v (fun r => Finset.mem_univ (v.1 r))]
    rfl
  change cross_collisions V = cross_collisions Q
  rw [← hmap]
  exact (cross_collisions_mapVertex hf hkm V hVU).symm

/-- Every symbol used by a binary-cube embedding with dimension `d` is `< 2*k`. -/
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

/-- The part of the slice boundary of a Hamming ball inside the full cube that
lies in the cube is exactly the set of cube vertices of positive ball-degree
from the initial segment. -/
lemma card_sliceBoundary_hamming_ball_cube {m k b : ℕ} {s : Fin (m + 1)}
    (hnk : k + k ≤ m + 1) (hb : b ≤ 2 ^ k)
    (havoidQ : ∀ w ∈ hamming_ball_subset (2 ^ k) (m + 1) k k le_rfl hnk, Avoids s w)
    (_havoidB : ∀ w ∈ hamming_ball_subset b (m + 1) k k le_rfl hnk, Avoids s w) :
    (sliceBoundary s (hamming_ball_subset b (m + 1) k k le_rfl hnk) ∩
        hamming_ball_subset (2 ^ k) (m + 1) k k le_rfl hnk).card =
      ((Finset.Ico b (2 ^ k)).filter (fun j => 1 ≤ ball_deg b k j)).card := by
  classical
  let Q := hamming_ball_subset (2 ^ k) (m + 1) k k le_rfl hnk
  let HB := hamming_ball_subset b (m + 1) k k le_rfl hnk
  let filt := (Finset.Ico b (2 ^ k)).filter (fun j => 1 ≤ ball_deg b k j)
  let emb : ℕ → ArrVertex (m + 1) k :=
    fun j => embed_vertex (m + 1) k k (nat_to_cube k j) le_rfl hnk
  have hset : sliceBoundary s HB ∩ Q = filt.image emb := by
    ext w
    constructor
    · intro hw
      rw [Finset.mem_inter] at hw
      obtain ⟨hwB, hwQ⟩ := hw
      rw [mem_sliceBoundary_iff] at hwB
      obtain ⟨hwAvoid, hwNotHB, q, hqHB, hadj⟩ := hwB
      dsimp [Q] at hwQ
      rw [hamming_ball_subset, Finset.mem_image] at hwQ
      obtain ⟨j, hj, rfl⟩ := hwQ
      rw [Finset.mem_range] at hj
      have hjb : b ≤ j := by
        by_contra hlt
        have hjlt : j < b := by omega
        apply hwNotHB
        dsimp [HB]
        rw [hamming_ball_subset, Finset.mem_image]
        exact ⟨j, Finset.mem_range.mpr hjlt, rfl⟩
      -- adjacency gives one differing coordinate, hence positive ball degree
      obtain ⟨p, hpne, hagree⟩ := ExtraConnectivity.adj_pos hadj
      have hdrop : drop_pos (emb j) p = drop_pos q p := by
        funext r
        exact (hagree r.val r.2).symm
      have hcoord : emb j ∈ coord_boundary HB p := by
        unfold coord_boundary
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hwNotHB, q, hqHB, hdrop⟩
      have hiff := embed_mem_coord_boundary_iff (n := m + 1) (k := k) (d := k)
        (t := b) le_rfl hnk hb hjb hj p
      have hxor : j ^^^ 2 ^ p.val < b := (hiff.mp hcoord).2
      have hpp : p.val < k := (hiff.mp hcoord).1
      have hdeg : 1 ≤ ball_deg b k j := by
        unfold ball_deg
        rw [Nat.succ_le_iff]
        exact Finset.card_pos.mpr ⟨p.val, by simp [Finset.mem_range.mpr hpp, hxor]⟩
      refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hjb, hj⟩, hdeg⟩
    · intro hw
      rw [Finset.mem_image] at hw
      obtain ⟨j, hj, rfl⟩ := hw
      have hj' := Finset.mem_filter.mp hj
      obtain ⟨hjb, hjlt⟩ : b ≤ j ∧ j < 2 ^ k := Finset.mem_Ico.mp hj'.1
      have hdeg : 1 ≤ ball_deg b k j := hj'.2
      have hmemQ : emb j ∈ Q := by
        dsimp [Q]
        rw [hamming_ball_subset, Finset.mem_image]
        exact ⟨j, Finset.mem_range.mpr hjlt, rfl⟩
      have hcoord_exists : ∃ pk : Fin k, emb j ∈ coord_boundary HB pk := by
        unfold ball_deg at hdeg
        rw [Nat.succ_le_iff, Finset.card_pos] at hdeg
        obtain ⟨p, hp⟩ := hdeg
        simp only [Finset.mem_filter, Finset.mem_range] at hp
        let pk : Fin k := ⟨p, hp.1⟩
        refine ⟨pk, ?_⟩
        have hiff := embed_mem_coord_boundary_iff (n := m + 1) (k := k) (d := k)
          (t := b) le_rfl hnk hb (by omega) hjlt pk
        exact hiff.mpr ⟨hp.1, by simpa [pk] using hp.2⟩
      obtain ⟨pk, hcoord⟩ := hcoord_exists
      unfold coord_boundary at hcoord
      rw [Finset.mem_filter] at hcoord
      obtain ⟨-, hnotHB, q, hqHB, hdrop⟩ := hcoord
      have hne : emb j ≠ q := by
        intro heq; apply hnotHB; rwa [heq]
      have hadj := arr_adjacent_of_drop_pos_eq_of_ne' hne hdrop
      rw [Finset.mem_inter]
      refine ⟨?_, hmemQ⟩
      rw [mem_sliceBoundary_iff]
      exact ⟨havoidQ (emb j) hmemQ, hnotHB, q, hqHB, hadj⟩
  rw [hset]
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hxlt : x < 2 ^ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
  have hylt : y < 2 ^ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).2
  exact nat_to_cube_injective k x y hxlt hylt
    (embed_vertex_injective_cube (m + 1) k k le_rfl hnk hxy)

theorem exists_ternary_lift_strong (k b n : ℕ)
    (hk : 2 ≤ k) (hb1 : 1 ≤ b) (hb : b ≤ 2 ^ k) (hn : 2 * k + 2 < n) :
    ∃ S : Finset (ArrVertex n (k + 1)),
      S.card = 2 ^ (k + 1) + b ∧
      (2 ^ (k + 1) + b) * (k + 1) - sum_unique_roots S = E_seq (2 ^ (k + 1) + b) ∧
      cross_collisions S = k * b - 2 * E_seq b ∧
      (ExtraConnectivity.usedSyms S).card ≤ 2 * k + 3 ∧
      (∀ x ∈ S, ∀ y ∈ S, ReachIn S x y) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let R := 2 ^ (k + 1) + b
  let t := b
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have htpos : 1 ≤ t := by dsimp [t]; omega
  have htle : t ≤ 2 ^ k := by dsimp [t]; omega
  have hR_eq : R = 2 ^ (k + 1) + t := by dsimp [t, R]
  have hnsym : 2 * k + 2 < m + 1 := by omega
  have hnk : k + k ≤ m + 1 := by omega
  have hkm : k ≤ m := by omega
  let s0 : Fin (m + 1) := ⟨2 * k, by omega⟩
  let s1 : Fin (m + 1) := ⟨2 * k + 1, by omega⟩
  let s2 : Fin (m + 1) := ⟨2 * k + 2, by omega⟩
  have hs01 : s0 ≠ s1 := by intro h; have := congrArg Fin.val h; simp [s0, s1] at this
  have hs02 : s0 ≠ s2 := by intro h; have := congrArg Fin.val h; simp [s0, s2] at this
  have hs12 : s1 ≠ s2 := by intro h; have := congrArg Fin.val h; simp [s1, s2] at this
  let Q := hamming_ball_subset (2 ^ k) (m + 1) k k le_rfl hnk
  let HB := hamming_ball_subset t (m + 1) k k le_rfl hnk
  have hQcard : Q.card = 2 ^ k := by
    dsimp [Q]
    exact hamming_ball_card_fixed_d (d := k) le_rfl le_rfl hnk
  have hHBcard : HB.card = t := by
    dsimp [HB]
    exact hamming_ball_card_fixed_d (d := k) htle le_rfl hnk
  have havoid : ∀ (s : Fin (m + 1)), (∀ i : Fin k, s.val = 2 * k ∨ s.val = 2 * k + 1 ∨ s.val = 2 * k + 2) →
      ∀ {w : ArrVertex (m + 1) k}, w ∈ Q → Avoids s w := by
    intro s hs w hw i
    have hlt := embed_vertex_coord_lt_any (R := 2 ^ k) (d := k) le_rfl hnk hw i
    dsimp [Avoids]
    rcases hs i with h | h | h <;> omega
  have havoid0 : ∀ {w : ArrVertex (m + 1) k}, w ∈ Q → Avoids s0 w := fun hw =>
    havoid s0 (by intro _; left; rfl) hw
  have havoid1 : ∀ {w : ArrVertex (m + 1) k}, w ∈ Q → Avoids s1 w := fun hw =>
    havoid s1 (by intro _; right; left; rfl) hw
  have havoid2 : ∀ {w : ArrVertex (m + 1) k}, w ∈ HB → Avoids s2 w := by
    intro w hw i
    have hlt : w.1 i < 2 * k := by
      dsimp only [HB] at hw
      exact embed_vertex_coord_lt_any (R := t) (d := k) le_rfl hnk hw i
    intro heq
    have hv := congrArg Fin.val heq
    have hs2v : (s2 : Fin (m + 1)).val = 2 * k + 2 := rfl
    omega
  let L0 : Finset (ArrVertex (m + 1) (k + 1)) :=
    Q.attach.image (fun w => appendLast w.1 s0 (havoid0 w.2))
  let L1 : Finset (ArrVertex (m + 1) (k + 1)) :=
    Q.attach.image (fun w => appendLast w.1 s1 (havoid1 w.2))
  let L2 : Finset (ArrVertex (m + 1) (k + 1)) :=
    HB.attach.image (fun w => appendLast w.1 s2 (havoid2 w.2))
  let S : Finset (ArrVertex (m + 1) (k + 1)) := L0 ∪ L1 ∪ L2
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
  have hScard : S.card = R := by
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
  have hslice_other : ∀ s : Fin (m + 1), s ≠ s0 → s ≠ s1 → s ≠ s2 →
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
  have hsumSlices : ∑ s : Fin (m + 1), sum_unique_roots (sliceAt S s) =
      sum_unique_roots Q + sum_unique_roots Q + sum_unique_roots HB := by
    let T : Finset (Fin (m + 1)) := {s0, s1, s2}
    have hzero : ∀ s ∈ (Finset.univ : Finset (Fin (m + 1))), s ∉ T →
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
  have hE : E_seq R = 2 * E_seq (2 ^ k) + 2 ^ k + E_seq t + t := by
    have h1 : E_seq (2 ^ (k + 1)) = 2 * E_seq (2 ^ k) + 2 ^ k := by
      have := E_two_pow_succ k
      simpa using this
    have h2 : E_seq (2 ^ (k + 1) + t) =
        E_seq (2 ^ (k + 1)) + E_seq t + t := by
      apply E_two_pow_add' (k + 1) t
      omega
    rw [hR_eq, h2, h1]
  have hdefS : R * (k + 1) - sum_unique_roots S = E_seq R := by
    rw [hE]
    have hRmul : R * (k + 1) =
        2 * (2 ^ k * k) + 2 * 2 ^ k + t * k + t := by
      rw [hR_eq, hpow2]
      ring
    rw [hRmul, hrootSlice, hQcard]
    omega
  have hScard' : S.card = 2 ^ (k + 1) + b := by simpa [R] using hScard
  have hdefS' : (2 ^ (k + 1) + b) * (k + 1) - sum_unique_roots S =
      E_seq (2 ^ (k + 1) + b) := by simpa [R] using hdefS
  refine ⟨S, hScard', hdefS', ?_, ?_, ?_⟩

  · -- exact cross-collision count
    have hzero_set : ∀ s : Fin (m + 1), s ∉ ({s0, s1, s2} : Finset (Fin (m + 1))) →
        sliceAt S s = ∅ := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      exact hslice_other s hs.1 hs.2.1 hs.2.2
    have hrec := mdc_slice_recurrence_sum_subset (m := m) (k := k) S
      ({s0, s1, s2} : Finset (Fin (m + 1))) hzero_set
    have hrec' : cross_collisions S =
        (cross_collisions (restrictFinset s0 (sliceAt S s0)
            (fun x hx => sliceAt_avoids S s0 hx)) +
          (cross_collisions (restrictFinset s1 (sliceAt S s1)
            (fun x hx => sliceAt_avoids S s1 hx)) +
          cross_collisions (restrictFinset s2 (sliceAt S s2)
            (fun x hx => sliceAt_avoids S s2 hx)))) +
        (((sliceBoundary s0 (sliceAt S s0) ∩ projectionPool S).card +
          (sliceBoundary s1 (sliceAt S s1) ∩ projectionPool S).card) +
          (sliceBoundary s2 (sliceAt S s2) ∩ projectionPool S).card) := by
      have h := hrec
      rw [Finset.sum_insert (by simp [hs01, hs02]), Finset.sum_pair hs12] at h
      rw [Finset.sum_insert (by simp [hs01, hs02]), Finset.sum_pair hs12] at h
      simpa [add_assoc] using h
    have hD0eq : restrictFinset s0 (sliceAt S s0)
        (fun x hx => sliceAt_avoids S s0 hx) = restrictFinset s0 Q (fun q hq => havoid0 hq) :=
      restrictFinset_congr s0 hslice0 _ _
    have hD1eq : restrictFinset s1 (sliceAt S s1)
        (fun x hx => sliceAt_avoids S s1 hx) = restrictFinset s1 Q (fun q hq => havoid1 hq) :=
      restrictFinset_congr s1 hslice1 _ _
    have hD2eq : restrictFinset s2 (sliceAt S s2)
        (fun x hx => sliceAt_avoids S s2 hx) = restrictFinset s2 HB (fun q hq => havoid2 hq) :=
      restrictFinset_congr s2 hslice2 _ _
    have hXQ : cross_collisions Q = 0 := by
      have hbq := cross_collisions_eq_cube_sum (n := m + 1) (k := k)
        (t := 2 ^ k) (d := k) le_rfl hnk (le_rfl : 2 ^ k ≤ 2 ^ k)
      have h0 : (Finset.Ico (2 ^ k) (2 ^ k)).filter
          (fun j => 1 ≤ ball_deg (2 ^ k) k j) = ∅ := by simp
      have hsum0 : (∑ j ∈ Finset.Ico (2 ^ k) (2 ^ k),
          ball_deg (2 ^ k) k j) = 0 := by simp
      dsimp only [Q]
      rw [h0, hsum0] at hbq
      simpa using hbq
    have hD0X : cross_collisions (restrictFinset s0 (sliceAt S s0)
        (fun x hx => sliceAt_avoids S s0 hx)) = 0 := by
      rw [hD0eq]
      rw [cross_collisions_restrictFinset s0 Q (fun q hq => havoid0 hq) hkm]
      exact hXQ
    have hD1X : cross_collisions (restrictFinset s1 (sliceAt S s1)
        (fun x hx => sliceAt_avoids S s1 hx)) = 0 := by
      rw [hD1eq]
      rw [cross_collisions_restrictFinset s1 Q (fun q hq => havoid1 hq) hkm]
      exact hXQ
    have hD2X : cross_collisions (restrictFinset s2 (sliceAt S s2)
        (fun x hx => sliceAt_avoids S s2 hx)) =
        cross_collisions HB := by
      rw [hD2eq]
      exact cross_collisions_restrictFinset s2 HB (fun q hq => havoid2 hq) hkm
    have hB0 : (sliceBoundary s0 (sliceAt S s0) ∩ projectionPool S).card = 0 := by
      rw [hslice0, hprojS]
      exact mdc_card_sliceBoundary_inter_self_zero s0 Q
    have hB1 : (sliceBoundary s1 (sliceAt S s1) ∩ projectionPool S).card = 0 := by
      rw [hslice1, hprojS]
      exact mdc_card_sliceBoundary_inter_self_zero s1 Q
    have havQ2 : ∀ w ∈ Q, Avoids s2 w := fun w hw =>
      havoid s2 (by intro _; right; right; rfl) hw
    have hB2 : (sliceBoundary s2 (sliceAt S s2) ∩ projectionPool S).card =
        ((Finset.Ico b (2 ^ k)).filter (fun j => 1 ≤ ball_deg b k j)).card := by
      rw [hslice2, hprojS]
      exact card_sliceBoundary_hamming_ball_cube (m := m) (k := k) (b := b)
        (s := s2) hnk hb havQ2 (fun q hq => havoid2 hq)
    have hbridge := cross_collisions_eq_cube_sum (n := m + 1) (k := k)
      (t := b) (d := k) le_rfl hnk hb
    have hsum : (∑ j ∈ Finset.Ico b (2 ^ k), ball_deg b k j) + 2 * E_seq b = b * k :=
      sum_ball_deg k b hb
    have hXHB : cross_collisions HB +
        ((Finset.Ico b (2 ^ k)).filter (fun j => 1 ≤ ball_deg b k j)).card =
        k * b - 2 * E_seq b := by
      have html : cross_collisions HB +
          ((Finset.Ico b (2 ^ k)).filter (fun j => 1 ≤ ball_deg b k j)).card =
          ∑ j ∈ Finset.Ico b (2 ^ k), ball_deg b k j := by
        simpa [HB] using hbridge
      have hsum' : (∑ j ∈ Finset.Ico b (2 ^ k), ball_deg b k j) + 2 * E_seq b =
          k * b := by
        rw [Nat.mul_comm k b]
        exact hsum
      omega
    rw [hrec', hD0X, hD1X, hD2X, hB0, hB1, hB2]
    have hshape : (0 : ℕ) + (0 + cross_collisions HB) +
        (0 + 0 + ((Finset.Ico b (2 ^ k)).filter
          (fun j => 1 ≤ ball_deg b k j)).card) =
        cross_collisions HB +
        ((Finset.Ico b (2 ^ k)).filter (fun j => 1 ≤ ball_deg b k j)).card := by omega
    rw [hshape]
    exact hXHB

  · -- symbol support bound
    have hsym_lt : ∀ v ∈ S, ∀ p : Fin (k + 1), (v.1 p).val < 2 * k + 3 := by
      intro v hv p
      dsimp [S] at hv
      rcases Finset.mem_union.mp hv with hv01 | hv2
      · rcases Finset.mem_union.mp hv01 with hv0 | hv1
        · dsimp [L0] at hv0
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv0
          induction p using Fin.lastCases with
          | last =>
              simp [appendLast, s0]
          | cast i =>
              have hlt := embed_vertex_coord_lt_any (R := 2 ^ k) (d := k)
                le_rfl hnk u.2 i
              simp only [appendLast, Fin.lastCases_castSucc]
              omega
        · dsimp [L1] at hv1
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv1
          induction p using Fin.lastCases with
          | last =>
              simp [appendLast, s1]
          | cast i =>
              have hlt := embed_vertex_coord_lt_any (R := 2 ^ k) (d := k)
                le_rfl hnk u.2 i
              simp only [appendLast, Fin.lastCases_castSucc]
              omega
      · dsimp [L2] at hv2
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv2
        induction p using Fin.lastCases with
        | last =>
            simp [appendLast, s2]
        | cast i =>
            have hlt := embed_vertex_coord_lt_any (R := t) (d := k)
              le_rfl hnk u.2 i
            simp only [appendLast, Fin.lastCases_castSucc]
            omega
    have hsub : ∀ s ∈ ExtraConnectivity.usedSyms S, s.val < 2 * k + 3 := by
      intro s hs
      obtain ⟨v, hvS, hvs⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hvs
      exact hsym_lt v hvS p
    calc (ExtraConnectivity.usedSyms S).card
        ≤ (Finset.range (2 * k + 3)).card := by
          apply Finset.card_le_card_of_injOn (fun s : Fin (m + 1) => s.val)
          · intro s hs
            exact Finset.mem_range.mpr (hsub s hs)
          · intro a _ b _ h
            exact Fin.ext h
      _ = 2 * k + 3 := Finset.card_range _

  · -- connectedness of the ternary lift
    have hHBQ : HB ⊆ Q := by
      dsimp [HB, Q]
      intro x hx
      unfold hamming_ball_subset at hx ⊢
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨j, by
        rw [Finset.mem_range] at hj ⊢; omega, rfl⟩
    have memL0 : ∀ w (hw : w ∈ Q),
        appendLast w s0 (havoid0 hw) ∈ L0 := by
      intro w hw
      dsimp [L0]
      exact Finset.mem_image.mpr
        ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩
    have memL1 : ∀ w (hw : w ∈ Q),
        appendLast w s1 (havoid1 hw) ∈ L1 := by
      intro w hw
      dsimp [L1]
      exact Finset.mem_image.mpr
        ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩
    have memL2 : ∀ w (hw : w ∈ HB),
        appendLast w s2 (havoid2 hw) ∈ L2 := by
      intro w hw
      dsimp [L2]
      exact Finset.mem_image.mpr
        ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩
    have memL0_S : ∀ w (hw : w ∈ Q),
        appendLast w s0 (havoid0 hw) ∈ S := by
      intro w hw
      dsimp [S]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (memL0 w hw))))
    have memL1_S : ∀ w (hw : w ∈ Q),
        appendLast w s1 (havoid1 hw) ∈ S := by
      intro w hw
      dsimp [S]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (memL1 w hw))))
    have memL2_S : ∀ w (hw : w ∈ HB),
        appendLast w s2 (havoid2 hw) ∈ S := by
      intro w hw
      dsimp [S]
      exact Finset.mem_union.mpr (Or.inr (memL2 w hw))
    have exists_mem_L0 : ∀ {x}, x ∈ L0 →
        ∃ w, ∃ hw : w ∈ Q, appendLast w s0 (havoid0 hw) = x := by
      intro x hx
      dsimp [L0] at hx
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨u.1, u.2, rfl⟩
    have exists_mem_L1 : ∀ {x}, x ∈ L1 →
        ∃ w, ∃ hw : w ∈ Q, appendLast w s1 (havoid1 hw) = x := by
      intro x hx
      dsimp [L1] at hx
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨u.1, u.2, rfl⟩
    have exists_mem_L2 : ∀ {x}, x ∈ L2 →
        ∃ w, ∃ hw : w ∈ HB, appendLast w s2 (havoid2 hw) = x := by
      intro x hx
      dsimp [L2] at hx
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨u.1, u.2, rfl⟩
    -- lifting a path in `Q` along a fixed avoided symbol
    have lift_reach : ∀ (s : Fin (m + 1)) (hav : ∀ w ∈ Q, Avoids s w)
        (hS : ∀ w (hw : w ∈ Q), appendLast w s (hav w hw) ∈ S),
        ∀ {u v}, ReachIn Q u v → ∀ (hu : u ∈ Q) (hv : v ∈ Q),
          ReachIn S (appendLast u s (hav u hu)) (appendLast v s (hav v hv)) := by
      intro s hav hS u v h
      induction h with
      | refl =>
          intro hu hv
          exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
          intro hu hv
          obtain ⟨hb, hc, hadj⟩ := hstep
          have hprev := ih hu hb
          have hedge : arr_adjacent (appendLast _ s (hav _ hb))
              (appendLast _ s (hav _ hc)) :=
            arr_adjacent_appendLast (hav _ hb) (hav _ hc) hadj
          have hlast : appendLast _ s (hav _ hc) =
              appendLast _ s (hav _ hv) :=
            appendLast_proof_irrel _ s _ _
          have hstep' : ReachIn S (appendLast _ s (hav _ hb))
              (appendLast _ s (hav _ hv)) := by
            rw [← hlast]
            exact ReachIn.single (hS _ hb) (hS _ hc) hedge
          exact hprev.trans hstep'
    have hQconn : ∀ a ∈ Q, ∀ b ∈ Q, ReachIn Q a b := by
      intro a ha b hb
      exact ExtraConnectivity.hamming_ball_connected (R := 2 ^ k) (d := k)
        le_rfl hnk (by omega) le_rfl a ha b hb
    have hQpos : 0 < Q.card := by rw [hQcard]; positivity
    obtain ⟨wbase, hwbase⟩ := Finset.card_pos.mp hQpos
    let z : ArrVertex (m + 1) (k + 1) := appendLast wbase s0 (havoid0 hwbase)
    have hzS : z ∈ S := memL0_S wbase hwbase
    have to_z : ∀ x ∈ S, ReachIn S x z := by
      intro x hx
      dsimp [S] at hx
      rcases Finset.mem_union.mp hx with hx01 | hx2
      · rcases Finset.mem_union.mp hx01 with hx0 | hx1
        · obtain ⟨a, ha, rfl⟩ := exists_mem_L0 hx0
          have hpath := lift_reach s0 (fun w hw => havoid0 hw) memL0_S
            (hQconn a ha wbase hwbase) ha hwbase
          exact hpath
        · obtain ⟨a, ha, rfl⟩ := exists_mem_L1 hx1
          have hproj : projLast (appendLast a s1 (havoid1 ha)) =
              projLast (appendLast a s0 (havoid0 ha)) := by
            simp
          have hlast : lastSym (appendLast a s1 (havoid1 ha)) ≠
              lastSym (appendLast a s0 (havoid0 ha)) := by
            simp only [lastSym, appendLast, Fin.lastCases_last]
            intro h
            exact hs01 h.symm
          have hedge := arr_adjacent_of_projLast_eq_of_lastSym_ne hproj hlast
          have hstep : ReachIn S (appendLast a s1 (havoid1 ha))
              (appendLast a s0 (havoid0 ha)) :=
            ReachIn.single hx (memL0_S a ha) hedge
          have hpath := lift_reach s0 (fun w hw => havoid0 hw) memL0_S
            (hQconn a ha wbase hwbase) ha hwbase
          exact hstep.trans hpath
      · obtain ⟨a, ha, rfl⟩ := exists_mem_L2 hx2
        have haQ : a ∈ Q := hHBQ ha
        have hproj : projLast (appendLast a s2 (havoid2 ha)) =
            projLast (appendLast a s0 (havoid0 haQ)) := by
          simp
        have hlast : lastSym (appendLast a s2 (havoid2 ha)) ≠
            lastSym (appendLast a s0 (havoid0 haQ)) := by
          simp only [lastSym, appendLast, Fin.lastCases_last]
          intro h
          exact hs02 h.symm
        have hedge := arr_adjacent_of_projLast_eq_of_lastSym_ne hproj hlast
        have hstep : ReachIn S (appendLast a s2 (havoid2 ha))
            (appendLast a s0 (havoid0 haQ)) :=
          ReachIn.single hx (memL0_S a haQ) hedge
        have hpath := lift_reach s0 (fun w hw => havoid0 hw) memL0_S
          (hQconn a haQ wbase hwbase) haQ hwbase
        exact hstep.trans hpath
    intro x hx y hy
    exact (to_z x hx).trans (ReachIn.symm (to_z y hy))



/-! ## Exact ternary-band profiles and large-slack `κ_g` -/

/-- Projection-sum/boundary value of the ternary lift of volume `R`: from the
score identity with defect `E_seq R` and top collisions `Xi k R`. -/
def ternary_profile (R n k : ℕ) : ℕ :=
  R * k * (n - k) - ((n - k + 1) * E_seq R + Xi k R)

/-- In the ternary range, `E_seq R ≤ R*K` for `K ≥ 3`. -/
lemma E_seq_le_mul_ternary {K R : ℕ} (hK : 3 ≤ K)
    (hR : R ≤ 3 * 2 ^ (K - 1)) :
    E_seq R ≤ R * K := by
  have hK1 : 1 ≤ K := by omega
  by_cases hle : R ≤ 2 ^ K
  · exact ExtraConnectivity.E_seq_le_mul K R hle
  · have hRlo : 2 ^ K < R := Nat.lt_of_not_ge hle
    set b := R - 2 ^ K with hb
    have hbpos : 1 ≤ b := by omega
    have hb_le : b ≤ 2 ^ (K - 1) := by
      have hpow : 3 * 2 ^ (K - 1) = 2 ^ K + 2 ^ (K - 1) := by
        have h2 : 2 ^ K = 2 * 2 ^ (K - 1) := by
          have h := pow_succ 2 (K - 1)
          have hK' : (K - 1) + 1 = K := by omega
          rw [hK'] at h
          simpa [mul_comm] using h
        rw [h2]; ring
      omega
    have hbK : b ≤ 2 ^ K := le_trans hb_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hsplit : R = 2 ^ K + b := by omega
    have hEadd := E_two_pow_add' K b hbK
    have hEb : E_seq b ≤ b * K := ExtraConnectivity.E_seq_le_mul K b hbK
    have hpow2 : 2 ^ K = 2 * 2 ^ (K - 1) := by
      have h := pow_succ 2 (K - 1)
      have hK' : (K - 1) + 1 = K := by omega
      rw [hK'] at h
      simpa [mul_comm] using h
    have hEpK : E_seq (2 ^ K) = K * 2 ^ (K - 1) := by
      apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
      calc 2 * E_seq (2 ^ K) = K * 2 ^ K := E_seq_pow K
        _ = K * (2 * 2 ^ (K - 1)) := by rw [hpow2]
        _ = 2 * (K * 2 ^ (K - 1)) := by ring
    have hb_le' : b ≤ (K - 1) * 2 ^ (K - 1) := by
      calc b ≤ 2 ^ (K - 1) := hb_le
        _ ≤ (K - 1) * 2 ^ (K - 1) := by
          simpa using Nat.mul_le_mul_right (2 ^ (K - 1)) (by omega : 1 ≤ K - 1)
    rw [hsplit, hEadd, hEpK]
    have hgoal : (2 ^ K + b) * K =
        K * 2 ^ (K - 1) + K * 2 ^ (K - 1) + b * K := by
      rw [hpow2]; ring
    have hb_le_KP : b ≤ K * 2 ^ (K - 1) := by
      calc b ≤ (K - 1) * 2 ^ (K - 1) := hb_le'
        _ ≤ K * 2 ^ (K - 1) := Nat.mul_le_mul_right _ (by omega)
    rw [hgoal]
    omega

/-- Profile lower bound at an exact ternary volume `R = |V|`. -/
lemma ternary_profile_le_external_of_size {N K R : ℕ} (hK : 3 ≤ K)
    (hRlo : 2 ^ K < R) (_hRhi : R ≤ 3 * 2 ^ (K - 1))
    (hslack : R * R ≤ N - K)
    (V : Finset (ArrVertex N K)) (hV : V.card = R) :
    ternary_profile R N K ≤ external_neighbors V := by
  classical
  set m := N - K with hm
  set E := E_seq R with hE
  set X := cross_collisions V with hX
  set D := R * K - sum_unique_roots V with hD
  have hRpos : 1 ≤ R := by
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    omega
  have hKn : K ≤ N := by
    have : 1 ≤ R * R := by nlinarith
    omega
  have hsc := score_identity V hV hKn
  have hDle : D ≤ E := by
    have := defect_le_E V
    rw [hV] at this
    unfold Claims.PaperLevel.defect at this
    simpa [D, E, hV] using this
  have hXcrude : X ≤ R * R := by
    have := cross_collision_bound_factor_one V
    rw [hV] at this
    simpa [X] using this.trans (Nat.sub_le _ _)
  -- rearrange score identity into the `total - A` form
  have htotal : R * K * m = external_neighbors V + ((m + 1) * D + X) := by
    rw [← hm] at hsc
    dsimp only [D, X]
    omega
  have hA : (m + 1) * D + X ≤ (m + 1) * E + Xi K R := by
    by_cases hDE : D = E
    · have hdef : Claims.PaperLevel.defect V = E_seq R := by
        unfold Claims.PaperLevel.defect
        rw [hV, ← hE, ← hD, hDE]
      have hXiX : X ≤ Xi K R := by
        have := cross_collisions_le_Xi K (by omega) V hV hdef
        simpa [X] using this
      rw [hDE]
      exact Nat.add_le_add_left hXiX _
    · have hDlt : D ≤ E - 1 := by omega
      have hmult : (m + 1) * D ≤ (m + 1) * (E - 1) :=
        Nat.mul_le_mul_left _ hDlt
      have hEm : (m + 1) * E = (m + 1) * (E - 1) + (m + 1) := by
        have hEeq : E = (E - 1) + 1 := by omega
        conv_lhs => rw [hEeq]
        rw [Nat.mul_add, Nat.mul_one]
      have hslack' : R * R ≤ m + 1 + Xi K R := by omega
      have hXle : X ≤ m + 1 + Xi K R := le_trans hXcrude hslack'
      calc (m + 1) * D + X
          ≤ (m + 1) * (E - 1) + X := Nat.add_le_add_right hmult X
        _ ≤ (m + 1) * (E - 1) + (m + 1 + Xi K R) :=
            Nat.add_le_add_left hXle _
        _ = (m + 1) * E + Xi K R := by rw [hEm]; omega
  have hunfold : ternary_profile R N K = R * K * m - ((m + 1) * E + Xi K R) := by
    unfold ternary_profile
    rw [← hm]
  rw [hunfold]
  have hsub := Nat.sub_le_sub_left hA (R * K * m)
  have hext_eq : external_neighbors V = R * K * m - ((m + 1) * D + X) := by
    omega
  rw [← hext_eq] at hsub
  exact hsub

/-- Per-set bound in the ternary range: any set of size `r > R0` has boundary at
least `(R0*K - E_seq R0) * (N-K)`, hence at least the ternary profile at `R0`. -/
lemma ternary_set_bound {N K R0 r : ℕ} (hK : 3 ≤ K)
    (_hRlo : 2 ^ K < R0) (hRhi : R0 ≤ 3 * 2 ^ (K - 1))
    (hp : popcount R0 + 1 ≤ K)
    (hKn : K ≤ N) (V : Finset (ArrVertex N K)) (hV : V.card = r)
    (hr : R0 + 1 ≤ r)
    (hbig : popcount R0 + (r - R0 - 1) * K + E_seq R0 + r * r ≤ N - K) :
    (R0 * K - E_seq R0) * (N - K) ≤ external_neighbors V := by
  obtain ⟨t, rfl⟩ : ∃ t, r = R0 + 1 + t := ⟨r - R0 - 1, by omega⟩
  have hbig' : popcount R0 + t * K + E_seq R0 + (R0 + 1 + t) * (R0 + 1 + t) ≤ N - K := by
    have : R0 + 1 + t - R0 - 1 = t := by omega
    rwa [this] at hbig
  have hscV := score_identity V hV hKn
  obtain ⟨S0, hS0sub, hS0card⟩ := Finset.exists_subset_card_eq
    (show R0 + 1 ≤ V.card by omega)
  have hlow := sum_unique_roots_lower_bound (R0 + 1) S0 hS0card
  have hmono := ExtraConnectivity.sum_unique_roots_mono hS0sub
  have hUle := sum_unique_roots_le_rk (R0 + 1 + t) V hV
  have hXb := cross_collisions_add_two_mul_defect_le V (R0 + 1 + t) hV
  have hXb' : cross_collisions V ≤ (R0 + 1 + t) * (R0 + 1 + t) := by
    have : cross_collisions V ≤ (R0 + 1 + t) * (R0 + 1 + t) - (R0 + 1 + t) := by omega
    omega
  have hE : E_seq R0 ≤ R0 * K := E_seq_le_mul_ternary hK hRhi
  have hES : E_seq (R0 + 1) = E_seq R0 + popcount R0 := rfl
  have h1 : (R0 + 1) * K ≤ sum_unique_roots V + E_seq R0 + popcount R0 := by
    have : (R0 + 1) * K ≤ sum_unique_roots S0 + E_seq (R0 + 1) := by omega
    omega
  have key := ExtraConnectivity.ham_arith R0 (E_seq R0) (popcount R0) K (N - K) t
    (cross_collisions V) (sum_unique_roots V) (external_neighbors V)
    hscV hUle h1 hp hE hXb' hbig'
  exact key



lemma sum_four_le_pow_four {B p t e q : ℕ} (hB : 3 ≤ B) (hp : p ≤ B) (he : e ≤ B)
    (ht : 4 * t ≤ B ^ 3) (hq : 16 * q ≤ B ^ 4) :
    p + t + e + q ≤ B ^ 4 := by
  nlinarith [sq_nonneg (B : ℤ), pow_nonneg (show (0 : ℤ) ≤ B by omega) 3]

/-- Boundary-profile lower bound across the ternary band at large slack. -/
lemma ternary_profile_le_boundary_profile {n' : ℕ} {k R0 r : ℕ} (hK : 3 ≤ k + 1)
    (hRlo : 2 ^ (k + 1) < R0) (hRhi : R0 ≤ 3 * 2 ^ ((k + 1) - 1))
    (hp : popcount R0 + 1 ≤ k + 1)
    (hN : k + 1 ≤ n' + 1) (hr0 : R0 ≤ r)
    (hslack : (R0 * (k + 1)) ^ 4 ≤ n' + 1 - (k + 1))
    (hr4 : 4 * r ≤ (R0 * (k + 1)) ^ 2) :
    ternary_profile R0 (n' + 1) (k + 1) ≤ boundary_profile r (n' + 1) (k + 1) := by
  classical
  set B0 := R0 * (k + 1) with hB0
  set m := (n' + 1) - (k + 1) with hm
  have hRpos : 1 ≤ R0 := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega
  have hKpos : 1 ≤ (k + 1) := by omega
  have hBpos : 1 ≤ B0 := by
    rw [hB0]
    exact Nat.mul_pos (by omega) (by omega)
  have hr_le_m : r ≤ m := by
    have h1 : 4 * r ≤ B0 ^ 4 := by
      refine le_trans hr4 ?_
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 * r ≤ B0 ^ 4 := h1
    rw [hm]; omega
  obtain ⟨V, hVr, hVe⟩ := boundary_profile_attained
    (ExtraConnectivity.exists_card_le_slack (r := r) (n' := n') (k := k) (by omega) (by omega))
  rw [← hVe]
  by_cases hreq : r = R0
  · have hslackR : R0 * R0 ≤ (n' + 1) - (k + 1) := by
      have h1 : R0 ≤ B0 := by
        rw [hB0]
        exact Nat.le_mul_of_pos_right R0 (by omega)
      have h2 : R0 * R0 ≤ B0 * B0 := Nat.mul_le_mul h1 h1
      have h3 : B0 * B0 ≤ B0 ^ 4 := by
        have : B0 ^ 4 = (B0 * B0) * (B0 * B0) := by ring
        rw [this]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      exact le_trans h2 (le_trans h3 hslack)
    have hVrR : V.card = R0 := by omega
    exact ternary_profile_le_external_of_size hK hRlo hRhi hslackR V hVrR
  · have hrgt : R0 + 1 ≤ r := by omega
    have hbig : popcount R0 + (r - R0 - 1) * (k + 1) + E_seq R0 + r * r ≤ (n' + 1) - (k + 1) := by
      have hKB : (k + 1) ≤ B0 := by
        rw [hB0]
        exact Nat.le_mul_of_pos_left (k + 1) (by omega : 0 < R0)
      have hB3 : 3 ≤ B0 := by
        have : 1 ≤ R0 := hRpos
        have : 1 ≤ (k + 1) := hKpos
        rw [hB0]
        nlinarith
      have hB2 : B0 ≤ B0 ^ 2 := by
        have : B0 * 1 ≤ B0 * B0 := Nat.mul_le_mul_left B0 hBpos
        simpa [pow_two] using this
      have hB23 : B0 ^ 2 ≤ B0 ^ 3 := by
        have : B0 ^ 3 = B0 ^ 2 * B0 := by ring
        rw [this]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have h3 : 3 * B0 ^ 3 ≤ B0 ^ 4 := by
        have : B0 ^ 4 = B0 * B0 ^ 3 := by ring
        rw [this]
        exact Nat.mul_le_mul_right _ hB3
      have h16 : 16 * (r * r) ≤ B0 ^ 4 := by
        have := Nat.mul_le_mul hr4 hr4
        calc 16 * (r * r) = 4 * r * (4 * r) := by ring
          _ ≤ B0 ^ 2 * B0 ^ 2 := this
          _ = B0 ^ 4 := by ring
      have hrK4 : 4 * (r * (k + 1)) ≤ B0 ^ 3 := by
        have := Nat.mul_le_mul hr4 hKB
        calc 4 * (r * (k + 1)) = 4 * r * (k + 1) := by ring
          _ ≤ B0 ^ 2 * B0 := this
          _ = B0 ^ 3 := by ring
      have h5 : (r - R0 - 1) * (k + 1) ≤ r * (k + 1) := Nat.mul_le_mul_right _ (by omega)
      have hE : E_seq R0 ≤ B0 := by
        rw [hB0]
        exact E_seq_le_mul_ternary hK hRhi
      have hpop : popcount R0 ≤ (k + 1) := by omega
      -- all four summands are tiny compared with B0^4
      have hpop_le : popcount R0 ≤ B0 := le_trans hpop hKB
      have hsum : popcount R0 + (r - R0 - 1) * (k + 1) + E_seq R0 + r * r ≤ B0 ^ 4 := by
        have htK : 4 * ((r - R0 - 1) * (k + 1)) ≤ B0 ^ 3 :=
          le_trans (Nat.mul_le_mul_left 4 h5) hrK4
        exact sum_four_le_pow_four hB3 hpop_le hE htK h16
      rw [← hm]
      exact le_trans hsum hslack
    have hkey := ternary_set_bound hK hRlo hRhi hp hN V hVr hrgt hbig
    have hprof_le : ternary_profile R0 (n' + 1) (k + 1) ≤ (R0 * (k + 1) - E_seq R0) * ((n' + 1) - (k + 1)) := by
      unfold ternary_profile
      have hsubE : E_seq R0 * ((n' + 1) - (k + 1)) ≤ ((n' + 1) - (k + 1) + 1) * E_seq R0 + Xi (k + 1) R0 := by
        have h1 : E_seq R0 * ((n' + 1) - (k + 1)) ≤ ((n' + 1) - (k + 1) + 1) * E_seq R0 := by
          calc E_seq R0 * ((n' + 1) - (k + 1)) ≤ E_seq R0 * ((n' + 1) - (k + 1) + 1) :=
                Nat.mul_le_mul_left _ (by omega)
            _ = ((n' + 1) - (k + 1) + 1) * E_seq R0 := Nat.mul_comm _ _
        omega
      have h1 := Nat.sub_le_sub_left hsubE (R0 * (k + 1) * ((n' + 1) - (k + 1)))
      have h2 : R0 * (k + 1) * ((n' + 1) - (k + 1)) - E_seq R0 * ((n' + 1) - (k + 1)) =
          (R0 * (k + 1) - E_seq R0) * ((n' + 1) - (k + 1)) := by
        rw [Nat.sub_mul]
      rwa [h2] at h1
    exact le_trans hprof_le hkey



/-- The score identity converts a strong ternary-lift witness into its boundary
profile value. -/
lemma external_eq_ternary_profile_of_strong {N K R : ℕ}
    {S : Finset (ArrVertex N K)} (hN : K ≤ N)
    (hcard : S.card = R)
    (hdef : R * K - sum_unique_roots S = E_seq R)
    (hX : cross_collisions S = Xi K R) :
    external_neighbors S = ternary_profile R N K := by
  have hsc := score_identity S hcard hN
  rw [hdef, hX] at hsc
  unfold ternary_profile
  omega

/-- Upper bound `κ_{R−1}(A(n'+1,k+1)) ≤ ternary_profile R` from a connected
ternary-lift witness with bounded symbol support. -/
lemma kappa_le_ternary_profile {n' k R0 : ℕ} (hk : 2 ≤ k)
    (hRlo : 2 ^ (k + 1) < R0) (hRhi : R0 ≤ 3 * 2 ^ k)
    (hslack : (3 * 2 ^ k * (k + 1)) ^ 4 ≤ n' - k) :
    ExtraConnectivity.kappa (R0 - 1) (n' + 1) (k + 1) ≤
      (ternary_profile R0 (n' + 1) (k + 1) : ℕ∞) := by
  classical
  set K := k + 1 with hKdef
  have hK3 : 3 ≤ K := by omega
  set Rbox := 3 * 2 ^ k with hRbox
  set b := R0 - 2 ^ (k + 1) with hbdef
  have hRlo' : 2 ^ (k + 1) < R0 := by simpa [hKdef] using hRlo
  have hb1 : 1 ≤ b := by omega
  have hb : b ≤ 2 ^ k := by omega
  have hpow : 3 * 2 ^ k = 2 ^ (k + 1) + 2 ^ k := by
    rw [pow_succ]; ring
  have hRbox_eq : Rbox = 2 ^ (k + 1) + 2 ^ k := hpow
  have hslack' : (Rbox * K) ^ 4 ≤ n' - k := by
    simpa [hRbox, hKdef] using hslack
  have hn : 2 * k + 2 < n' + 1 := by
    have hxpos : 0 < Rbox * K := by
      rw [hRbox, hKdef]; positivity
    have hxle : Rbox * K ≤ (Rbox * K) ^ 4 := by
      calc Rbox * K = (Rbox * K) ^ 1 := by ring
        _ ≤ (Rbox * K) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have hbase : k + 2 ≤ Rbox * K := by
      rw [hRbox, hKdef]
      have hp2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      nlinarith
    have hbase4 : k + 2 ≤ (Rbox * K) ^ 4 := le_trans hbase hxle
    have hdpos : 0 < n' - k := lt_of_lt_of_le (by positivity) hslack'
    have hkn : k < n' := Nat.lt_of_sub_pos hdpos
    have hn_eq : n' = k + (n' - k) := (Nat.add_sub_of_le (le_of_lt hkn)).symm
    have hsum : k + (k + 2) ≤ n' := by
      rw [hn_eq]
      exact Nat.add_le_add_left (le_trans hbase4 hslack') k
    omega
  obtain ⟨S, hScard, hSdef, hSX, hSused, hSconn⟩ :=
    exists_ternary_lift_strong k b (n' + 1) hk hb1 hb hn
  have hR0eq : R0 = 2 ^ (k + 1) + b := by omega
  have hScard' : S.card = R0 := by rw [hScard, hR0eq]
  have hSdef' : R0 * K - sum_unique_roots S = E_seq R0 := by
    simpa [hR0eq, hKdef] using hSdef
  have hSX' : cross_collisions S = Xi K R0 := by
    have hXi : Xi K R0 = k * b - 2 * E_seq b := by
      have hgt : 2 ^ K < R0 := by
        rw [hKdef]
        exact hRlo
      rw [Xi_of_gt hgt]
      rw [hKdef, show R0 - 2 ^ (k + 1) = b from rfl]
      rfl
    rw [hXi]
    exact hSX
  have hSext := external_eq_ternary_profile_of_strong (K := K) (R := R0)
    (by omega) hScard' hSdef' hSX'
  have hcut := ExtraConnectivity.boundary_isGExtraCut_of_connected
    (n := n' + 1) (k := K) (g := R0 - 1) (by omega) hSconn
    (by omega) ?_
  · have hle := ExtraConnectivity.kappa_le_of_isGExtraCut hcut
    rw [card_boundary, hSext] at hle
    exact hle
  · -- symbol-support inequality
    have hbig : 3 * (k + 1) + R0 ≤ n' := by
      have hxpos : 0 < Rbox * K := by
        rw [hRbox, hKdef]; positivity
      have hxge4 : 4 ≤ Rbox * K := by
        rw [hRbox, hKdef]
        have hp2 : 4 ≤ 2 ^ (k + 1) := by
          have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          simpa using this
        nlinarith
      have h4x : 4 * (Rbox * K) ≤ (Rbox * K) ^ 4 := by
        have hx : 4 ≤ (Rbox * K) ^ 3 := by
          have : (Rbox * K) ^ 3 = (Rbox * K) * (Rbox * K) * (Rbox * K) := by ring
          nlinarith
        calc 4 * (Rbox * K)
            ≤ (Rbox * K) ^ 3 * (Rbox * K) := Nat.mul_le_mul_right _ hx
          _ = (Rbox * K) ^ 4 := by ring
      have hKle : K ≤ Rbox * K := by
        rw [Nat.mul_comm]
        exact Nat.le_mul_of_pos_right K (by rw [hRbox]; positivity)
      have hRle : R0 ≤ Rbox * K := by
        have h1 : R0 ≤ Rbox := hRhi
        have h2 : Rbox ≤ Rbox * K := by
          have hK1 : 1 ≤ K := by omega
          calc Rbox = Rbox * 1 := by ring
            _ ≤ Rbox * K := Nat.mul_le_mul_left _ hK1
        omega
      have hx4 : 3 * K + R0 ≤ 4 * (Rbox * K) := by omega
      have := le_trans hx4 (le_trans h4x hslack')
      omega
    have husedle : (ExtraConnectivity.usedSyms S).card ≤ 2 * k + 3 := hSused
    have hKval : K = k + 1 := hKdef
    omega



lemma popcount_ternary_range {k R0 : ℕ} (_hk : 2 ≤ k)
    (hlo : 2 ^ (k + 1) < R0) (hhi : R0 ≤ 3 * 2 ^ k - 2) :
    popcount R0 + 1 ≤ k + 1 := by
  set b := R0 - 2 ^ (k + 1) with hbdef
  have hb1 : 1 ≤ b := by omega
  have hb_le : b ≤ 2 ^ k - 2 := by omega
  have hb_lt : b < 2 ^ k := by omega
  have hb_ne : b ≠ 2 ^ k - 1 := by omega
  have hpow : 3 * 2 ^ k = 2 ^ (k + 1) + 2 ^ k := by
    rw [pow_succ]; ring
  have hR0eq : R0 = 2 ^ (k + 1) + b := by omega
  have hpc_lt := ExtraConnectivity.popcount_lt_pow k b hb_lt
  rw [ite_eq_right hb_ne] at hpc_lt
  have hb_big : b < 2 ^ (k + 1) := by
    have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hpc := popcount_two_pow_add (j := k + 1) (m := b) hb_big
  rw [hR0eq, hpc]
  omega

/-- Exact large-slack `κ_g` in the interior ternary band
`2^(k+1) < g+1 ≤ 3·2^k - 2`. -/
theorem kappa_ternary_exact_closed {n' k g : ℕ} (hk : 2 ≤ k)
    (hglo : 2 ^ (k + 1) < g + 1)
    (hghi : g + 1 ≤ 3 * 2 ^ k - 2)
    (hslack : (3 * 2 ^ k * (k + 1)) ^ 4 ≤ n' - k) :
    ExtraConnectivity.kappa g (n' + 1) (k + 1) =
      (ternary_profile (g + 1) (n' + 1) (k + 1) : ℕ∞) := by
  classical
  set R0 := g + 1 with hR0
  set B0 := R0 * (k + 1) with hB0
  have hK3 : 3 ≤ k + 1 := by omega
  have hRhi : R0 ≤ 3 * 2 ^ k := by omega
  have hpop : popcount R0 + 1 ≤ k + 1 := popcount_ternary_range hk hglo hghi
  have hx4pos : 0 < (3 * 2 ^ k * (k + 1)) ^ 4 := by positivity
  have hdpos : 0 < n' - k := lt_of_lt_of_le hx4pos hslack
  have hkn : k < n' := Nat.lt_of_sub_pos hdpos
  have hslackB : B0 ^ 4 ≤ n' - k := by
    rw [hB0]
    have hle : R0 * (k + 1) ≤ 3 * 2 ^ k * (k + 1) :=
      Nat.mul_le_mul_right _ hRhi
    exact le_trans (Nat.pow_le_pow_left hle 4) hslack
  have hslackB' : B0 ^ 4 ≤ n' + 1 - (k + 1) := by omega
  have hN : k + 1 ≤ n' + 1 := by omega
  apply le_antisymm
  · -- upper bound from the ternary-lift witness
    have hup := kappa_le_ternary_profile (n' := n') (k := k) (R0 := R0)
      hk (by simpa [hR0] using hglo) hRhi hslack
    simpa [hR0] using hup
  · -- lower bound from the capped profile bridge
    have hB1 : 1 ≤ B0 := by
      rw [hB0]
      exact Nat.mul_pos (by
        have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega) (by omega)
    have hBsq : B0 ^ 2 ≤ n' - k := by
      refine le_trans ?_ hslackB
      have : B0 ^ 2 ≤ B0 ^ 4 := by
        calc B0 ^ 2 = B0 ^ 2 * 1 := by ring
          _ ≤ B0 ^ 2 * (B0 * B0) := by
              exact Nat.mul_le_mul_left _ (Nat.mul_pos (by omega) (by omega))
          _ = B0 ^ 4 := by ring
      exact this
    have hLB : ternary_profile R0 (n' + 1) (k + 1) ≤ B0 * (n' - k) + 1 := by
      have hle : ternary_profile R0 (n' + 1) (k + 1) ≤
          R0 * (k + 1) * (n' + 1 - (k + 1)) := by
        unfold ternary_profile
        exact Nat.sub_le _ _
      have heq : n' + 1 - (k + 1) = n' - k := by omega
      rw [heq] at hle
      have hB : R0 * (k + 1) = B0 := hB0.symm
      rw [hB] at hle
      exact le_trans hle (Nat.le_add_right _ 1)
    refine ExtraConnectivity.kappa_ge_of_capped_profile (n' := n') (k := k)
      (g := g) (LB := ternary_profile R0 (n' + 1) (k + 1)) hk B0 hB1
      (by simpa [hB0] using hBsq) (by simpa [hB0] using hLB) ?_
    intro r hr1 hr4
    have hr0 : R0 ≤ r := by omega
    have hslackR : (R0 * (k + 1)) ^ 4 ≤ n' + 1 - (k + 1) := by
      simpa [hB0] using hslackB'
    exact ternary_profile_le_boundary_profile (n' := n') (k := k)
      (R0 := R0) (r := r) hK3 (by simpa using hglo) (by simpa using hRhi)
      hpop hN hr0 hslackR (by simpa [hB0] using hr4)



lemma E_seq_two_pow_eq {j : ℕ} (hj : 1 ≤ j) :
    E_seq (2 ^ j) = j * 2 ^ (j - 1) := by
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    have h := pow_succ 2 (j - 1)
    have hj' : (j - 1) + 1 = j := by omega
    rw [hj'] at h
    simpa [mul_comm] using h
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  calc 2 * E_seq (2 ^ j) = j * 2 ^ j := E_seq_pow j
    _ = j * (2 * 2 ^ (j - 1)) := by rw [hpow]
    _ = 2 * (j * 2 ^ (j - 1)) := by ring

lemma E_seq_ternary_box_sub {k : ℕ} (_hk : 2 ≤ k) :
    E_seq (3 * 2 ^ k) = E_seq (3 * 2 ^ k - 1) + (k + 1) := by
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hRpos : 1 ≤ 3 * 2 ^ k := by omega
  have hrec : E_seq (3 * 2 ^ k) =
      E_seq ((3 * 2 ^ k - 1) + 1) := by
    congr 1; omega
  rw [hrec]
  change E_seq (3 * 2 ^ k - 1) + popcount (3 * 2 ^ k - 1) =
    E_seq (3 * 2 ^ k - 1) + (k + 1)
  congr 1
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hsub : 3 * 2 ^ k - 1 = 2 ^ (k + 1) + (2 ^ k - 1) := by omega
  have hb_lt : 2 ^ k - 1 < 2 ^ (k + 1) := by
    have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  rw [hsub, popcount_two_pow_add hb_lt, popcount_two_pow_sub_one k]

lemma Xi_ternary_box {k : ℕ} (hk : 2 ≤ k) :
    Xi (k + 1) (3 * 2 ^ k) = 0 := by
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hgt : 2 ^ (k + 1) < 3 * 2 ^ k := by omega
  rw [Xi_of_gt hgt]
  have hsub : 3 * 2 ^ k - 2 ^ (k + 1) = 2 ^ k := by omega
  rw [hsub]
  have hE := E_seq_pow k
  have hK : k + 1 - 1 = k := by omega
  rw [hK]
  omega

lemma Xi_ternary_box_pred {k : ℕ} (hk : 2 ≤ k) :
    Xi (k + 1) (3 * 2 ^ k - 1) = k := by
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hgt : 2 ^ (k + 1) < 3 * 2 ^ k - 1 := by
    have hpowk : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    omega
  rw [Xi_of_gt hgt]
  have hsub : 3 * 2 ^ k - 1 - 2 ^ (k + 1) = 2 ^ k - 1 := by omega
  rw [hsub, show k + 1 - 1 = k from by omega]
  have hErec : E_seq (2 ^ k) = E_seq (2 ^ k - 1) + k := by
    have h1 : 2 ^ k = (2 ^ k - 1) + 1 := by omega
    conv_lhs => rw [h1]
    change E_seq (2 ^ k - 1) + popcount (2 ^ k - 1) = _
    rw [popcount_two_pow_sub_one k]
  have hE := E_seq_pow k
  have hmul : k * (2 ^ k - 1) = k * 2 ^ k - k := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

lemma E_seq_ternary_box_pred_lt {k : ℕ} (hk : 2 ≤ k) :
    E_seq (3 * 2 ^ k - 1) ≤ (3 * 2 ^ k - 1) * (k + 1) - 1 := by
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hsub : 3 * 2 ^ k - 1 = 2 ^ (k + 1) + (2 ^ k - 1) := by omega
  have hb_le : 2 ^ k - 1 ≤ 2 ^ (k + 1) := by omega
  have hsplit := E_two_pow_add' (k + 1) (2 ^ k - 1) hb_le
  have hEp : E_seq (2 ^ (k + 1)) = (k + 1) * 2 ^ k := by
    have h := E_seq_two_pow_eq (j := k + 1) (by omega)
    simpa [Nat.add_sub_cancel] using h
  have hbK : E_seq (2 ^ k - 1) ≤ (2 ^ k - 1) * (k + 1) :=
    ExtraConnectivity.E_seq_le_mul (k + 1) (2 ^ k - 1) (by omega)
  -- compare both sides using `hpow` and crude `E(b) + b ≤ (k+2)b`
  have hbK2 : E_seq (2 ^ k - 1) + (2 ^ k - 1) ≤
      (k + 2) * (2 ^ k - 1) := by
    have h1 := Nat.add_le_add_right hbK (2 ^ k - 1)
    have h2 : (2 ^ k - 1) * (k + 1) + (2 ^ k - 1) =
        (k + 2) * (2 ^ k - 1) := by ring
    omega
  rw [hsub, hsplit, hEp, hpow]
  -- show `(k+1)*2^k + E(b) + b ≤ (2*2^k + b)*(k+1) - 1`
  have hRHS : (2 * 2 ^ k + (2 ^ k - 1)) * (k + 1) =
      2 * ((k + 1) * 2 ^ k) + (2 ^ k - 1) * (k + 1) := by ring
  rw [hRHS]
  have hmul2 : (k + 2) * (2 ^ k - 1) ≤
      (k + 1) * 2 ^ k + (2 ^ k - 1) * (k + 1) - 1 := by
    have hbpos : 1 ≤ 2 ^ k - 1 := by
      have : 4 ≤ 2 ^ k := by
        have h : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using h
      omega
    have hmono : (k + 2) * (2 ^ k - 1) ≤ (k + 1) * 2 ^ k + (2 ^ k - 1) * (k + 1) := by
      have hk2 : k + 2 ≤ k + 1 + 1 := by omega
      -- compare directly: (k+2)*(2^k-1) ≤ (k+1)*2^k + (2^k-1)*(k+1)
      nlinarith [hbpos, h2k]
    -- the RHS exceeds the LHS by at least one
    have hgap : (k + 2) * (2 ^ k - 1) + 1 ≤
        (k + 1) * 2 ^ k + (2 ^ k - 1) * (k + 1) := by
      nlinarith [hbpos, h2k]
    omega
  omega



lemma plateau_sub_bound {A K m E1 : ℕ} (hK : 2 ≤ K)
    (hE : E1 + 1 ≤ A) (hm : A ≤ m + 2 - K) :
    (m + 1) * E1 + (K - 1) ≤ A * m := by
  have hKA : (K - 1) + A ≤ m + 1 := by omega
  have h2 : (m + 1) * (E1 + 1) = (m + 1) * E1 + (m + 1) := by ring
  have h1 : (m + 1) * (E1 + 1) ≤ (m + 1) * A := Nat.mul_le_mul_left _ hE
  have hcomm : (m + 1) * A = A * (m + 1) := Nat.mul_comm _ _
  have h3 : A * (m + 1) = A * m + A := Nat.mul_succ A m
  have h4 : (m + 1) * E1 + (K - 1) + A ≤ (m + 1) * E1 + (m + 1) := by omega
  omega

lemma plateau_box_bound {B Eb m : ℕ} (hEb : Eb + 1 ≤ B) (hm : B ≤ m + 1) :
    (m + 1) * Eb ≤ B * m := by
  have h1 : (m + 1) * (Eb + 1) ≤ (m + 1) * B := Nat.mul_le_mul_left _ hEb
  have h2 : (m + 1) * (Eb + 1) = (m + 1) * Eb + (m + 1) := by ring
  have h3 : (m + 1) * B = B * (m + 1) := Nat.mul_comm _ _
  have h4 : B * (m + 1) = B * m + B := Nat.mul_succ B m
  omega

/-- Adjacent volumes at the top of the ternary band:
`Φ̃(3·2^k − 1) = Φ̃(3·2^k) + 1`. -/
lemma ternary_profile_plateau_pred {n' k : ℕ} (hk : 2 ≤ k)
    (hmlarge : 3 * 2 ^ k * (k + 1) ≤ (n' + 1 - (k + 1)) + 1) :
    ternary_profile (3 * 2 ^ k - 1) (n' + 1) (k + 1) =
      ternary_profile (3 * 2 ^ k) (n' + 1) (k + 1) + 1 := by
  set R := 3 * 2 ^ k with hR
  set K := k + 1 with hK
  set m := n' + 1 - (k + 1) with hm
  have hK2 : 2 ≤ K := by omega
  have hR2 : 2 ≤ R := by
    have hp : 2 ≤ 2 ^ k := by
      have h : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using h
    rw [hR]; nlinarith
  set E1 := E_seq (R - 1) with hE1
  set Eb := E_seq R with hEb
  have hEbox : Eb = E1 + K := by
    have h := E_seq_ternary_box_sub hk
    rw [← hR, ← hK] at h
    rw [hEb, hE1]
    exact h
  have hXibox : Xi K R = 0 := by
    have h := Xi_ternary_box hk
    rw [← hR, ← hK] at h
    exact h
  have hXipred : Xi K (R - 1) = K - 1 := by
    have h := Xi_ternary_box_pred hk
    rw [← hR, ← hK] at h
    have hKm : K - 1 = k := by omega
    rw [hKm]
    exact h
  have hE1pred : E1 + 1 ≤ (R - 1) * K := by
    have h := E_seq_ternary_box_pred_lt hk
    rw [← hR, ← hK] at h
    rw [hE1]
    have hprod : 1 ≤ (R - 1) * K := Nat.mul_pos (by omega) (by omega)
    omega
  have hE1le : E1 + 1 ≤ R * K := by
    exact le_trans hE1pred (Nat.mul_le_mul_right K (Nat.sub_le R 1))
  have hRmulK : (R - 1) * K + K = R * K := by
    calc (R - 1) * K + K = ((R - 1) + 1) * K := by ring
      _ = R * K := by rw [Nat.sub_add_cancel (by omega : 1 ≤ R)]
  have hEb_le : Eb + 1 ≤ R * K := by
    rw [hEbox]
    omega
  have hRmul : (R - 1) * K ≤ m + 2 - K := by
    have h1 : R * K = (R - 1) * K + K := hRmulK.symm
    have hm' : R * K ≤ m + 1 := by simpa [hR, hK, hm] using hmlarge
    omega
  have hA : (m + 1) * E1 + (K - 1) ≤ (R - 1) * K * m :=
    plateau_sub_bound hK2 hE1pred hRmul
  have hB : (m + 1) * Eb ≤ R * K * m := by
    have hm' : R * K ≤ m + 1 := by simpa [hR, hK, hm] using hmlarge
    exact plateau_box_bound hEb_le hm'
  have hgoal1 : ternary_profile (3 * 2 ^ k - 1) (n' + 1) (k + 1) =
      (R - 1) * K * m - ((m + 1) * E1 + (K - 1)) := by
    unfold ternary_profile
    rw [show 3 * 2 ^ k - 1 = R - 1 by rw [hR],
      show k + 1 = K by rw [hK],
      show n' + 1 - K = m by omega,
      hE1, hXipred]
  have hgoal2 : ternary_profile (3 * 2 ^ k) (n' + 1) (k + 1) =
      R * K * m - ((m + 1) * Eb + 0) := by
    unfold ternary_profile
    rw [show 3 * 2 ^ k = R by rw [hR],
      show k + 1 = K by rw [hK],
      show n' + 1 - K = m by omega,
      hEb, hXibox]
  rw [hgoal1, hgoal2]
  have hlin : (R - 1) * K * m + K * m = R * K * m := by
    calc (R - 1) * K * m + K * m = ((R - 1) + 1) * K * m := by ring
      _ = R * K * m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ R)]
  have hdist : (m + 1) * (E1 + K) = (m + 1) * E1 + (m + 1) * K := Nat.mul_add _ _ _
  have hdiff : (m + 1) * K = m * K + K := by ring
  have hcomm : K * m = m * K := Nat.mul_comm K m
  have hB' : (m + 1) * (E1 + K) ≤ R * K * m := by
    rw [← hEbox]
    exact hB
  have hBeq : (m + 1) * Eb = (m + 1) * (E1 + K) := by rw [hEbox]
  omega



lemma popcount_ternary_peak {k : ℕ} (_hk : 2 ≤ k) :
    popcount (3 * 2 ^ k) = 2 := by
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow : 3 * 2 ^ k = 2 ^ (k + 1) + 2 ^ k := by rw [pow_succ]; ring
  have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hp1 : popcount (2 ^ k) = 1 := by
    have h := popcount_two_pow_add (j := k) (m := 0) (by positivity)
    have h0 : popcount (0 : ℕ) = 0 := by simp [popcount]
    rw [h0] at h
    exact h
  rw [hpow, popcount_two_pow_add hlt, hp1]

/-- **Second plateau of `κ_g`.** At the top of the ternary band,
`κ_{3·2^k−2} = κ_{3·2^k−1} = Φ̃(3·2^k)` at large slack. -/
theorem kappa_ternary_plateau {n' k : ℕ} (hk : 2 ≤ k)
    (hslack : (3 * 2 ^ k * (k + 1)) ^ 4 ≤ n' - k) :
    ExtraConnectivity.kappa (3 * 2 ^ k - 2) (n' + 1) (k + 1) =
        (ternary_profile (3 * 2 ^ k) (n' + 1) (k + 1) : ℕ∞) ∧
      ExtraConnectivity.kappa (3 * 2 ^ k - 1) (n' + 1) (k + 1) =
        (ternary_profile (3 * 2 ^ k) (n' + 1) (k + 1) : ℕ∞) := by
  classical
  set R := 3 * 2 ^ k with hR
  set K := k + 1 with hK
  set m := n' - k with hm
  set B0 := R * K with hB0
  set LB := ternary_profile R (n' + 1) K with hLBdef
  have hK3 : 3 ≤ K := by omega
  have hRlo : 2 ^ K < R := by
    rw [hR, hK]
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    nlinarith
  have hRhi : R ≤ 3 * 2 ^ ((k + 1) - 1) := by
    rw [hR]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
  have hRhi' : R ≤ 3 * 2 ^ k := by rw [hR]
  have hp : popcount R + 1 ≤ K := by
    have h1 : popcount R = 2 := by rw [hR]; exact popcount_ternary_peak hk
    rw [hK, h1]
    omega
  have hRlo_raw : 2 ^ (k + 1) < R := by simpa [hK] using hRlo
  have hBpos : 1 ≤ B0 := by
    rw [hB0]
    exact Nat.mul_pos (by
      rw [hR]; have : 4 ≤ 2 ^ k := by
        have h := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ k)
        simpa using h
      omega) (by omega)
  have hslackB : B0 ^ 4 ≤ n' - k := by
    rw [hB0, hR, hK]
    exact hslack
  have hslackB' : B0 ^ 4 ≤ n' + 1 - K := by
    rw [hK, show n' + 1 - (k + 1) = n' - k by omega]
    exact hslackB
  have hBsq : B0 ^ 2 ≤ n' - k := by
    refine le_trans ?_ hslackB
    calc B0 ^ 2 = B0 ^ 2 * 1 := by ring
      _ ≤ B0 ^ 2 * (B0 * B0) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_pos (by omega) (by omega))
      _ = B0 ^ 4 := by ring
  have hmB1 : R * K ≤ m + 1 := by
    have hxpos : 0 < R * K := by rw [hB0] at hBpos; omega
    have hxle : R * K ≤ (R * K) ^ 4 := by
      calc R * K = (R * K) ^ 1 := by ring
        _ ≤ (R * K) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : R * K ≤ n' - k := by
      rw [hB0] at hslackB
      exact le_trans hxle hslackB
    rw [hm]
    omega
  have hmlarge_pred : 3 * 2 ^ k * (k + 1) ≤ (n' + 1 - (k + 1)) + 1 := by
    rw [← hR, ← hK, hK, show n' + 1 - (k + 1) = n' - k by omega]
    exact hmB1
  have hpred : ternary_profile (R - 1) (n' + 1) K = LB + 1 := by
    rw [hLBdef]
    have h := ternary_profile_plateau_pred (n' := n') (k := k) hk hmlarge_pred
    rw [← hR, ← hK] at h
    exact h
  have hLB_le : LB ≤ B0 * (n' - k) + 1 := by
    have hle : LB ≤ R * K * (n' + 1 - K) := by
      rw [hLBdef]
      unfold ternary_profile
      exact Nat.sub_le _ _
    have heq : n' + 1 - K = n' - k := by rw [hK]; omega
    rw [heq] at hle
    have : R * K = B0 := hB0.symm
    rw [this] at hle
    exact le_trans hle (Nat.le_add_right _ 1)
  have hprof_R : ∀ r : ℕ, R ≤ r → 4 * r ≤ B0 ^ 2 →
      LB ≤ boundary_profile r (n' + 1) K := by
    intro r hr1 hr4
    rw [hLBdef]
    have h := ternary_profile_le_boundary_profile (n' := n') (k := k)
      (R0 := R) (r := r) hK3 hRlo hRhi hp (by omega) hr1 hslackB'
      (by simpa [hB0] using hr4)
    simpa [hK] using h
  have hprof_pred : ∀ r : ℕ, R - 1 ≤ r → 4 * r ≤ B0 ^ 2 →
      LB ≤ boundary_profile r (n' + 1) K := by
    intro r hr1 hr4
    by_cases hreq : r = R - 1
    · have hr_lt : r < R := by omega
      have hrle_m : r ≤ n' - k := by
        have hpos : 0 < B0 := by omega
        have h1 : 4 * r ≤ B0 ^ 4 := by
          refine le_trans hr4 ?_
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 4 * r ≤ n' - k := le_trans h1 hslackB
        have hr4r : r ≤ 4 * r := Nat.le_mul_of_pos_left r (by norm_num)
        omega
      obtain ⟨V, hVr, hVe⟩ := boundary_profile_attained
        (ExtraConnectivity.exists_card_le_slack (r := r) (n' := n') (k := k)
          (by omega) (by simpa [hm] using hrle_m))
      rw [← hVe]
      have hRhi_loc : r ≤ 3 * 2 ^ k := by omega
      have hrlo_pred : 2 ^ (k + 1) < R - 1 := by
        have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        have hp2 : 2 ≤ 2 ^ k := by
          have h : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          simpa using h
        rw [hR, hpow2]
        omega
      have hrlo_loc : 2 ^ (k + 1) < r := by
        rw [hreq]
        exact hrlo_pred
      have hslack_r : r * r ≤ n' + 1 - K := by
        have h1 : r < R := hr_lt
        have hRpos : 1 ≤ R := by
          rw [hR]
          have hp2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
        have hrr : r * r ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
        -- R*R ≤ B0^4? since R ≤ B0 and B0≥1
        have hRB : R ≤ B0 := by
          rw [hB0]
          exact Nat.le_mul_of_pos_right R (by omega)
        have hrrB : R * R ≤ B0 * B0 := Nat.mul_le_mul hRB hRB
        have hB24 : B0 * B0 ≤ B0 ^ 4 := by
          have : B0 ^ 4 = (B0 * B0) * (B0 * B0) := by ring
          rw [this]
          exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
        exact le_trans hrr (le_trans hrrB (le_trans hB24 hslackB'))
      have hlow := ternary_profile_le_external_of_size (N := n' + 1) (K := K)
        (R := r) hK3 (by simpa using hrlo_loc) (by simpa [hK] using hRhi_loc)
        hslack_r V hVr
      have hlow' : ternary_profile (R - 1) (n' + 1) K ≤ external_neighbors V := by
        rw [hreq] at hlow
        exact hlow
      have h := le_trans (le_of_eq hpred.symm) hlow'
      -- h : LB + 1 ≤ external_neighbors V
      omega
    · have hrge : R ≤ r := by omega
      exact hprof_R r hrge hr4
  have lower : ∀ g : ℕ,
      (∀ r : ℕ, g + 1 ≤ r → 4 * r ≤ B0 ^ 2 →
        LB ≤ boundary_profile r (n' + 1) (k + 1)) →
      (LB : ℕ∞) ≤ ExtraConnectivity.kappa g (n' + 1) (k + 1) := by
    intro g hprof
    exact ExtraConnectivity.kappa_ge_of_capped_profile (n' := n') (k := k)
      (g := g) (LB := LB) hk B0 hBpos
      (by simpa [hm] using hBsq) hLB_le hprof
  have hlow_R : (LB : ℕ∞) ≤ ExtraConnectivity.kappa (R - 1) (n' + 1) K := by
    have := lower (R - 1) (by
      intro r hr hr4
      exact hprof_R r (by omega) hr4)
    simpa [hK] using this
  have hlow_pred : (LB : ℕ∞) ≤ ExtraConnectivity.kappa (R - 2) (n' + 1) K := by
    have := lower (R - 2) (by
      intro r hr hr4
      exact hprof_pred r (by omega) hr4)
    simpa [hK] using this
  -- upper bounds
  have hup_R : ExtraConnectivity.kappa (R - 1) (n' + 1) K ≤ (LB : ℕ∞) := by
    have h := kappa_le_ternary_profile (n' := n') (k := k) (R0 := R)
      hk (by simpa [hK] using hRlo_raw) hRhi' hslack
    rw [hLBdef]
    simpa [hR, hK] using h
  have hup_pred : ExtraConnectivity.kappa (R - 2) (n' + 1) K ≤ (LB : ℕ∞) := by
    refine le_trans ?_ hup_R
    exact ExtraConnectivity.kappa_mono (n := n' + 1) (k := K) (by omega : R - 2 ≤ R - 1)
  have h1 : ExtraConnectivity.kappa (R - 2) (n' + 1) K = (LB : ℕ∞) :=
    le_antisymm hup_pred hlow_pred
  have h2 : ExtraConnectivity.kappa (R - 1) (n' + 1) K = (LB : ℕ∞) :=
    le_antisymm hup_R hlow_R
  constructor
  · simpa [hR, hK, hLBdef] using h1
  · simpa [hR, hK, hLBdef] using h2


/-- **Complete ternary-band `κ_g` theorem.** For `K = k+1 ≥ 3`,
`2^K < g+1 ≤ 3·2^{K-1}`, and uniform slack `(3·2^{K-1}·K)^4 ≤ n'−k`, the exact
large-slack value is the ternary profile, except at the two top volumes where
the second plateau makes both equal to the closed-box profile `Φ̃(3·2^{K-1})`. -/
theorem kappa_ternary_range_closed {n' k g : ℕ} (hk : 2 ≤ k)
    (hglo : 2 ^ (k + 1) < g + 1)
    (hghi : g + 1 ≤ 3 * 2 ^ k)
    (hslack : (3 * 2 ^ k * (k + 1)) ^ 4 ≤ n' - k) :
    ExtraConnectivity.kappa g (n' + 1) (k + 1) =
      (if 3 * 2 ^ k - 1 ≤ g + 1
        then ternary_profile (3 * 2 ^ k) (n' + 1) (k + 1)
        else ternary_profile (g + 1) (n' + 1) (k + 1) : ℕ) := by
  by_cases htop : 3 * 2 ^ k - 1 ≤ g + 1
  · rw [ite_eq_left htop]
    have hplat := kappa_ternary_plateau (n' := n') (k := k) hk hslack
    have hgt : 2 ^ (k + 1) ≤ 3 * 2 ^ k - 1 := by
      have hp2 : 2 ≤ 2 ^ k := by
        have h : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using h
      rw [pow_succ]
      omega
    by_cases hcase : g + 1 = 3 * 2 ^ k - 1
    · have hg : g = 3 * 2 ^ k - 2 := by omega
      rw [hg]
      exact hplat.1
    · have hcase2 : g + 1 = 3 * 2 ^ k := by omega
      have hg : g = 3 * 2 ^ k - 1 := by omega
      rw [hg]
      exact hplat.2
  · rw [ite_eq_right htop]
    exact kappa_ternary_exact_closed (n' := n') (k := k) (g := g) hk hglo
      (by omega) hslack
end
end Arrangement

import Arrangement.SliceBoxFiber

/-!
# Exact mixed-box fiber identity

For a full product box `P` with pairwise-disjoint coordinate pools `P_p` in
`A(n,k)` and a subset `Q ⊆ P` avoiding a symbol `s`, the restricted slice
satisfies the exact identity
`X(restrict_s Q) + |∂_s Q ∩ P| = Σ_p (|P_p| · |π_p Q| − |Q|)`.
-/

namespace Arrangement

open Finset Classical

/-- Full product box cut out by coordinate pools `Pbox p`. -/
def poolBox {n k : ℕ} (Pbox : Fin k → Finset (Fin n)) : Finset (ArrVertex n k) :=
  Finset.univ.filter (fun v => ∀ p, v.1 p ∈ Pbox p)

lemma mem_poolBox {n k : ℕ} {Pbox : Fin k → Finset (Fin n)} {v : ArrVertex n k} :
    v ∈ poolBox Pbox ↔ ∀ p, v.1 p ∈ Pbox p := by
  simp [poolBox]

/-- Replace coordinate `p` of a vertex `w` in a pool box by another element of
its pool, keeping all other coordinates. -/
def replaceCoord {n k : ℕ} (Pbox : Fin k → Finset (Fin n))
    (hdisj : ∀ p q : Fin k, p ≠ q → Disjoint (Pbox p) (Pbox q))
    (w : ArrVertex n k) (hw : w ∈ poolBox Pbox)
    (p : Fin k) (x : Fin n) (hx : x ∈ Pbox p) : ArrVertex n k :=
  ⟨fun i => if i = p then x else w.1 i, by
    intro i j hij
    by_cases hip : i = p
    · by_cases hjp : j = p
      · subst hip; subst hjp; rfl
      · exfalso
        have hval : x = w.1 j := by simpa [hip, hjp] using hij
        have hwj : w.1 j ∈ Pbox j := (mem_poolBox.mp hw) j
        have hne : p ≠ j := by intro h; apply hjp; exact h.symm
        have hd := Finset.disjoint_left.mp (hdisj p j hne) hx
        exact hd (hval ▸ hwj)
    · by_cases hjp : j = p
      · exfalso
        have hval : w.1 i = x := by simpa [hip, hjp] using hij
        have hwi : w.1 i ∈ Pbox i := (mem_poolBox.mp hw) i
        have hne : i ≠ p := hip
        have hd := Finset.disjoint_left.mp (hdisj i p hne) hwi
        exact hd (hval ▸ hx)
      · have hiw : w.1 i = w.1 j := by simpa [hip, hjp] using hij
        exact w.2 hiw⟩

@[simp] lemma replaceCoord_apply_self {n k : ℕ} (Pbox : Fin k → Finset (Fin n))
    (hdisj) (w : ArrVertex n k) (hw) (p : Fin k) (x : Fin n) (hx) :
    (replaceCoord Pbox hdisj w hw p x hx).1 p = x := by
  simp [replaceCoord]

lemma replaceCoord_apply_ne {n k : ℕ} (Pbox : Fin k → Finset (Fin n))
    (hdisj) (w : ArrVertex n k) (hw) (p : Fin k) (x : Fin n) (hx)
    {i : Fin k} (hip : i ≠ p) :
    (replaceCoord Pbox hdisj w hw p x hx).1 i = w.1 i := by
  simp [replaceCoord, hip]

lemma drop_pos_replaceCoord {n k : ℕ} (Pbox : Fin k → Finset (Fin n))
    (hdisj) (w : ArrVertex n k) (hw) (p : Fin k) (x : Fin n) (hx) :
    drop_pos (replaceCoord Pbox hdisj w hw p x hx) p = drop_pos w p := by
  funext q
  simp only [drop_pos]
  exact replaceCoord_apply_ne Pbox hdisj w hw p x hx (by exact q.2)

lemma replaceCoord_mem_poolBox {n k : ℕ} (Pbox : Fin k → Finset (Fin n))
    (hdisj) (w : ArrVertex n k) (hw : w ∈ poolBox Pbox)
    (p : Fin k) (x : Fin n) (hx : x ∈ Pbox p) :
    replaceCoord Pbox hdisj w hw p x hx ∈ poolBox Pbox := by
  rw [mem_poolBox]
  intro i
  by_cases hip : i = p
  · subst hip; simpa using hx
  · rw [replaceCoord_apply_ne Pbox hdisj w hw p x hx hip]
    exact (mem_poolBox.mp hw) i

lemma replaceCoord_injective {n k : ℕ} (Pbox : Fin k → Finset (Fin n))
    (hdisj) (w : ArrVertex n k) (hw : w ∈ poolBox Pbox)
    (p : Fin k) :
    ∀ x (hx : x ∈ Pbox p) y (hy : y ∈ Pbox p),
      replaceCoord Pbox hdisj w hw p x hx =
        replaceCoord Pbox hdisj w hw p y hy → x = y := by
  intro x hx y hy h
  have := congrArg (fun v : ArrVertex n k => v.1 p) h
  simpa using this

/-- Every fiber of a full disjoint-pool box along a coordinate has the size of
the corresponding pool. -/
lemma poolBox_fiber_card {n k : ℕ} (Pbox : Fin k → Finset (Fin n))
    (hdisj : ∀ p q : Fin k, p ≠ q → Disjoint (Pbox p) (Pbox q))
    (p : Fin k) (w : ArrVertex n k) (hw : w ∈ poolBox Pbox) :
    ((poolBox Pbox).filter (fun v => drop_pos v p = drop_pos w p)).card =
      (Pbox p).card := by
  set P := poolBox Pbox with hP
  let f : ↥(Pbox p) → ArrVertex n k := fun x =>
    replaceCoord Pbox hdisj w hw p x.1 x.2
  have hset : P.filter (fun v => drop_pos v p = drop_pos w p) = (Pbox p).attach.image f := by
    ext v
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hvP, hdrop⟩
      have hvp : v.1 p ∈ Pbox p := (mem_poolBox.mp hvP) p
      refine ⟨⟨v.1 p, hvp⟩, Finset.mem_attach _ _, ?_⟩
      apply Subtype.ext
      funext i
      by_cases hip : i = p
      · subst hip; simp [f, replaceCoord]
      · have hvi : v.1 i = w.1 i := by
          have := congrFun hdrop ⟨i, hip⟩
          simpa [drop_pos] using this
        simp [f, replaceCoord, hip, hvi]
    · rintro ⟨⟨x, hx⟩, -, rfl⟩
      refine ⟨replaceCoord_mem_poolBox Pbox hdisj w hw p x hx, ?_⟩
      exact drop_pos_replaceCoord Pbox hdisj w hw p x hx
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    apply Subtype.ext
    exact replaceCoord_injective Pbox hdisj w hw p a.1 a.2 b.1 b.2 hab


/-- Exact per-coordinate count of points of `P \ Q` above roots of `Q`:
for a full disjoint-pool box, every root in `π_p Q` has exactly `|P_p|` full
fiber points, so the number outside `Q` is `|P_p|·|π_p Q| − |Q|`. -/
lemma mixed_coord_count {n k : ℕ} (Pbox : Fin k → Finset (Fin n))
    (hdisj : ∀ p q : Fin k, p ≠ q → Disjoint (Pbox p) (Pbox q))
    (p : Fin k) {Q : Finset (ArrVertex n k)} (hQP : Q ⊆ poolBox Pbox) :
    ((poolBox Pbox \ Q).filter
        (fun w => drop_pos w p ∈ Q.image (fun v => drop_pos v p))).card =
      (Pbox p).card * unique_roots p Q - Q.card := by
  set P := poolBox Pbox with hP
  set f : ArrVertex n k → {x : Fin k // x ≠ p} → Fin n := fun v => drop_pos v p with hf
  set R := Q.image f with hR
  set S := (P \ Q).filter (fun w => f w ∈ R) with hS
  have hRcard : R.card = unique_roots p Q := rfl
  have hcardP : ∀ r ∈ R, (P.filter (fun w => f w = r)).card = (Pbox p).card := by
    intro r hr
    obtain ⟨v, hvQ, hvr⟩ := Finset.mem_image.mp hr
    have hvP : v ∈ P := hQP hvQ
    have h := poolBox_fiber_card Pbox hdisj p v hvP
    have hfeq : P.filter (fun w => f w = r) = P.filter (fun w => drop_pos w p = drop_pos v p) := by
      simp only [f, hvr]
    rw [hfeq]; exact h
  have hS_card : S.card =
      ∑ r ∈ R, ((Pbox p).card - (Q.filter (fun v => f v = r)).card) := by
    have hmaps : Set.MapsTo f ↑S ↑R := by
      intro w hw; exact (Finset.mem_filter.mp hw).2
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := R) hmaps]
    apply Finset.sum_congr rfl
    intro r hr
    have hslice : ({w ∈ S | f w = r} : Finset (ArrVertex n k)) =
        (P.filter (fun w => f w = r)) \ (Q.filter (fun v => f v = r)) := by
      ext w
      simp only [S, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨⟨hwP, hwQ⟩, -⟩, hwr⟩
        exact ⟨⟨hwP, hwr⟩, fun h => hwQ h.1⟩
      · rintro ⟨⟨hwP, hwr⟩, hnotQ⟩
        refine ⟨⟨⟨hwP, fun hwQ => hnotQ ⟨hwQ, hwr⟩⟩, ?_⟩, hwr⟩
        rw [hwr]; exact hr
    have hsub : Q.filter (fun v => f v = r) ⊆ P.filter (fun w => f w = r) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hQP hx.1, hx.2⟩
    rw [hslice, Finset.card_sdiff_of_subset hsub, hcardP r hr]
  have hQle : ∀ r ∈ R, (Q.filter (fun v => f v = r)).card ≤ (Pbox p).card := by
    intro r hr
    have hsub : Q.filter (fun v => f v = r) ⊆ P.filter (fun w => f w = r) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hQP hx.1, hx.2⟩
    exact (Finset.card_le_card hsub).trans_eq (hcardP r hr)
  have hQsum : (∑ r ∈ R, (Q.filter (fun v => f v = r)).card) = Q.card := by
    have hmaps : Set.MapsTo f ↑Q ↑R := by
      intro v hv; exact Finset.mem_image_of_mem f hv
    exact (Finset.card_eq_sum_card_fiberwise (f := f) (s := Q) (t := R) hmaps).symm
  rw [hS_card, Finset.sum_tsub_distrib R hQle, hQsum]
  rw [Finset.sum_const, smul_eq_mul, mul_comm, hRcard]


/-- **Exact mixed-box fiber identity.** For a full product box `P` with
pairwise-disjoint coordinate pools `P_p`, any subset `Q ⊆ P` avoiding `s`
satisfies
`X(restrict_s Q) + |∂_s Q ∩ P| = Σ_p (|P_p|·|π_p Q| − |Q|)`. -/
theorem mixed_box_fiber_exact {m k : ℕ} (s : Fin (m + 1))
    (Pbox : Fin k → Finset (Fin (m + 1)))
    (hdisj : ∀ p q : Fin k, p ≠ q → Disjoint (Pbox p) (Pbox q))
    (havoid : ∀ w ∈ poolBox Pbox, Avoids s w)
    {Q : Finset (ArrVertex (m + 1) k)} (hQP : Q ⊆ poolBox Pbox) :
    let hQ : ∀ q ∈ Q, Avoids s q := fun q hq => havoid q (hQP hq)
    cross_collisions (restrictFinset s Q hQ) +
        (sliceBoundary s Q ∩ poolBox Pbox).card =
      ∑ p : Fin k, ((Pbox p).card * unique_roots p Q - Q.card) := by
  classical
  set P := poolBox Pbox with hPdef
  have hmem : ∀ v : ArrVertex (m + 1) k, v ∈ P ↔ ∀ p, v.1 p ∈ Pbox p :=
    fun v => mem_poolBox
  let hQ : ∀ q ∈ Q, Avoids s q := fun q hq => havoid q (hQP hq)
  set Q' := restrictFinset s Q hQ with hQ'def
  let T : Fin k → ArrVertex (m + 1) k → Prop :=
    fun p w => ∃ v ∈ Q, drop_pos w p = drop_pos v p
  let Bp : Fin k → Finset (ArrVertex (m + 1) k) := fun p =>
    (P \ Q).filter (fun w => drop_pos w p ∈ Q.image (fun v => drop_pos v p))
  have hBp : ∀ p w, w ∈ Bp p ↔ w ∈ P ∧ w ∉ Q ∧ T p w := by
    intro p w
    simp only [Bp, T, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨hP, hQ⟩, v, hv, hd⟩
      exact ⟨hP, hQ, v, hv, hd.symm⟩
    · rintro ⟨hP, hQ, v, hv, hd⟩
      exact ⟨⟨hP, hQ⟩, v, hv, hd.symm⟩
  have hSBavoid : ∀ w ∈ sliceBoundary s Q ∩ P, Avoids s w := fun w hw =>
    (mem_sliceBoundary_iff.mp (Finset.mem_inter.mp hw).1).1
  have hbd := sum_indicator_addWord_mem s (sliceBoundary s Q ∩ P) hSBavoid
  have hcc := cross_collisions_eq_sum Q'
  have hpt : ∀ q : ArrVertex m k,
      (mult Q' q - 1) +
          (if addWord s q ∈ sliceBoundary s Q ∩ P then 1 else 0) =
        ∑ p : Fin k, (if addWord s q ∈ Bp p then 1 else 0) := by
    intro q
    set w := addWord s q with hwdef
    by_cases hwQ : w ∈ Q
    · have hq : q ∈ Q' := by
        rw [mem_restrictFinset_iff]
        exact hwQ
      rw [mult_eq_zero_of_mem Q' hq]
      have hnotSB : w ∉ sliceBoundary s Q ∩ P := by
        intro h
        exact (mem_sliceBoundary_iff.mp (Finset.mem_inter.mp h).1).2.1 hwQ
      have hsum0 : (∑ p : Fin k, (if w ∈ Bp p then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        have hnotB : w ∉ Bp p := by
          rw [hBp]; tauto
        simp [hnotB]
      simp [hnotSB, hsum0]
    · have hmult : mult Q' q = (Finset.univ.filter (fun p : Fin k => T p w)).card := by
        unfold mult
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mem_coord_boundary_restrict_iff]
        exact ⟨fun h => h.2, fun h => ⟨hwQ, h⟩⟩
      set c := (Finset.univ.filter (fun p : Fin k => T p w)).card with hcdef
      by_cases hwP : w ∈ P
      · have hsum : (∑ p : Fin k, (if w ∈ Bp p then 1 else 0)) = c := by
          rw [hcdef, Finset.card_filter]
          apply Finset.sum_congr rfl
          intro p _
          by_cases hT : T p w
          · have hmemB : w ∈ Bp p := (hBp p w).mpr ⟨hwP, hwQ, hT⟩
            simp [hmemB, hT]
          · have hnotB : w ∉ Bp p := fun h => hT ((hBp p w).mp h).2.2
            simp [hT, hnotB]
        have hind : (if w ∈ sliceBoundary s Q ∩ P then 1 else 0) =
            if 1 ≤ c then 1 else 0 := by
          by_cases hc : 1 ≤ c
          · have hin : w ∈ sliceBoundary s Q ∩ P := by
              rw [Finset.mem_inter]
              refine ⟨?_, hwP⟩
              rw [mem_sliceBoundary_iff]
              refine ⟨?_, hwQ, ?_⟩
              · exact addWord_avoids s q
              · have hcpos : 0 < (Finset.univ.filter (fun p : Fin k => T p w)).card := by
                  rw [← hcdef]; omega
                obtain ⟨p, hp⟩ := Finset.card_pos.mp hcpos
                have hpT : T p w := (Finset.mem_filter.mp hp).2
                obtain ⟨v, hvQ, hroot⟩ := hpT
                have hne : w ≠ v := by intro h; apply hwQ; rw [h]; exact hvQ
                exact ⟨v, hvQ, arr_adjacent_of_drop_pos_eq_of_ne' hne hroot⟩
            simp [hc, hin]
          · have hc0 : c = 0 := by omega
            have hnotin : w ∉ sliceBoundary s Q ∩ P := by
              intro h
              have hb := mem_sliceBoundary_iff.mp (Finset.mem_inter.mp h).1
              obtain ⟨v, hvQ, hadj⟩ := hb.2.2
              obtain ⟨p, hp⟩ := adj_agree hadj
              have hT : T p w := ⟨v, hvQ, hp⟩
              have hpos : 0 < c := by
                rw [hcdef]; exact Finset.card_pos.mpr ⟨p, by simp [T, hT]⟩
              omega
            simp [hc, hnotin]
        rw [hmult, hsum]
        rw [hind]
        by_cases hc : 1 ≤ c
        · simp [hc]
        · have hc0 : c = 0 := by omega
          simp [hc0]
      · have hsum0 : (∑ p : Fin k, (if w ∈ Bp p then 1 else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro p _
          have hnotB : w ∉ Bp p := by
            rw [hBp]; tauto
          simp [hnotB]
        have hnotin : w ∉ sliceBoundary s Q ∩ P := fun h =>
          hwP (Finset.mem_inter.mp h).2
        have hle : c ≤ 1 := by
          by_contra hlt
          have hge : 2 ≤ c := by omega
          obtain ⟨p, hp, q', hq', hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < c)
          have hpT : T p w := (Finset.mem_filter.mp hp).2
          have hqT : T q' w := (Finset.mem_filter.mp hq').2
          exact hwP (mem_P_of_two_fibers hQP hmem hpq hpT hqT)
        rw [hmult, hsum0]
        simp [hnotin]
        omega
  have hL : cross_collisions Q' + (sliceBoundary s Q ∩ P).card =
      ∑ q : ArrVertex m k, ∑ p : Fin k,
        (if addWord s q ∈ Bp p then 1 else 0) := by
    rw [hcc, ← hbd, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun q _ => hpt q)
  have hswap : (∑ q : ArrVertex m k, ∑ p : Fin k,
      (if addWord s q ∈ Bp p then 1 else 0)) =
      ∑ p : Fin k, (Bp p).card := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    have hBavoid : ∀ w ∈ Bp p, Avoids s w := by
      intro w hw
      have hwP := ((hBp p w).mp hw).1
      exact havoid w hwP
    exact sum_indicator_addWord_mem s (Bp p) hBavoid
  have hcoord : (∑ p : Fin k, (Bp p).card) =
      ∑ p : Fin k, ((Pbox p).card * unique_roots p Q - Q.card) := by
    apply Finset.sum_congr rfl
    intro p _
    exact mixed_coord_count Pbox hdisj p hQP
  calc cross_collisions (restrictFinset s Q hQ) +
        (sliceBoundary s Q ∩ poolBox Pbox).card
      = ∑ q : ArrVertex m k, ∑ p : Fin k,
          (if addWord s q ∈ Bp p then 1 else 0) := hL
    _ = ∑ p : Fin k, (Bp p).card := hswap
    _ = ∑ p : Fin k, ((Pbox p).card * unique_roots p Q - Q.card) := hcoord

end Arrangement

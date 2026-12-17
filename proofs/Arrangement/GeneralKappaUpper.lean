import Arrangement.GeneralKappa
import Arrangement.HammingKappa

/-!
# Upper half of the general `(n, k)` conjecture, for `k ≥ 3`

`κ_g(A(n,k)) ≤ min H(r)` over `g+1 ≤ r ≤ 2^min(k,n-k)`, where `H` is the
Hamming-ball boundary. The cut is the boundary of the Hamming ball `S`. To see
that it is a `g`-extra cut, give coordinate `p` the pool `{p}` (plus `k+p` when
`p < d`); `S` lives inside the pools. The **core** is the set of vertices with at
least two coordinates outside their pool. For `n ≥ k + 2` it avoids `N[S]`, every vertex outside
`N[S]` walks into it, and it is connected. The star graph `n = k + 1` has `|S| ≤ 2`
and is handled directly.
-/

namespace Arrangement.GeneralUpper

open Arrangement Arrangement.StarCut Arrangement.ExtraConnectivity Finset

variable {n k d : ℕ}

/-- Symbol `s` belongs to the pool of coordinate `p`. -/
def InPool (d : ℕ) (p : Fin k) (s : Fin n) : Prop :=
  s.val = p.val ∨ (p.val < d ∧ s.val = k + p.val)

instance (p : Fin k) (s : Fin n) : Decidable (InPool d p s) := by
  unfold InPool; infer_instance

/-- Coordinates of `x` that lie outside their pool. -/
def off (d : ℕ) (x : ArrVertex n k) : Finset (Fin k) :=
  univ.filter (fun p => ¬ InPool d p (x.val p))

/-- Vertices with at least two coordinates outside their pool. -/
def core (n k d : ℕ) : Finset (ArrVertex n k) :=
  univ.filter (fun x => 2 ≤ (off d x).card)

lemma mem_off {x : ArrVertex n k} {p : Fin k} : p ∈ off d x ↔ ¬ InPool d p (x.val p) := by
  simp [off]

lemma mem_core {x : ArrVertex n k} : x ∈ core n k d ↔ 2 ≤ (off d x).card := by
  simp [core]

/-- There are two distinct symbols unused by `x`. -/
lemma two_unused (hn : k + 2 ≤ n) (x : ArrVertex n k) :
    ∃ s t : Fin n, s ≠ t ∧ (∀ p, x.val p ≠ s) ∧ (∀ p, x.val p ≠ t) := by
  have h : 1 < (univ \ univ.image x.val).card := by
    have h1 : (univ.image x.val).card ≤ k := by
      simpa using card_image_le (s := (univ : Finset (Fin k))) (f := x.val)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, hs, t, ht, hst⟩ := one_lt_card.mp h
  refine ⟨s, t, hst, fun p hp => ?_, fun p hp => ?_⟩
  · exact (mem_sdiff.mp hs).2 (mem_image.mpr ⟨p, mem_univ _, hp⟩)
  · exact (mem_sdiff.mp ht).2 (mem_image.mpr ⟨p, mem_univ _, hp⟩)

/-- A coordinate that is in its pool can leave it in one move. -/
lemma exists_leave (hn : k + 2 ≤ n) (x : ArrVertex n k) (q : Fin k)
    (hq : InPool d q (x.val q)) :
    ∃ s : Fin n, (∀ p, x.val p ≠ s) ∧ ¬ InPool d q s := by
  obtain ⟨s, t, hst, hs, ht⟩ := two_unused hn x
  by_cases h1 : InPool d q s
  · refine ⟨t, ht, fun h2 => ?_⟩
    have e1 : (x.val q).val ≠ s.val := fun h => hs q (Fin.ext h)
    have e2 : (x.val q).val ≠ t.val := fun h => ht q (Fin.ext h)
    have e3 : s.val ≠ t.val := fun h => hst (Fin.ext h)
    unfold InPool at hq h1 h2
    omega
  · exact ⟨s, hs, h1⟩

lemma erase_subset_off_setPos (x : ArrVertex n k) (q : Fin k) (s : Fin n)
    (hs : ∀ p, x.val p ≠ s) : (off d x).erase q ⊆ off d (setPos x q s hs) := by
  intro p hp
  obtain ⟨hpq, hp⟩ := mem_erase.mp hp
  rw [mem_off] at hp ⊢
  rwa [setPos_other x q s hs hpq]

lemma off_setPos_leave (x : ArrVertex n k) (q : Fin k) (s : Fin n)
    (hs : ∀ p, x.val p ≠ s) (hout : ¬ InPool d q s) :
    off d (setPos x q s hs) = insert q (off d x) := by
  ext p
  rw [mem_insert, mem_off, mem_off]
  by_cases hp : p = q
  · subst hp; simp [setPos_same, hout]
  · simp [setPos_other x q s hs hp, hp]

/-- Every core vertex reaches a vertex with all coordinates outside their pools. -/
lemma reach_full (hn : k + 2 ≤ n) (x : ArrVertex n k) (hx : x ∈ core n k d) :
    ∃ y, off d y = univ ∧ ReachIn (core n k d) x y := by
  induction hm : k - (off d x).card using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    by_cases hfull : off d x = univ
    · exact ⟨x, hfull, Relation.ReflTransGen.refl⟩
    · obtain ⟨q, hq⟩ : ∃ q, q ∉ off d x := by
        by_contra h
        push Not at h
        exact hfull (eq_univ_iff_forall.mpr h)
      have hin : InPool d q (x.val q) := by rwa [mem_off, not_not] at hq
      obtain ⟨s, hs, hout⟩ := exists_leave hn x q hin
      have hcard : (off d (setPos x q s hs)).card = (off d x).card + 1 := by
        rw [off_setPos_leave x q s hs hout, card_insert_of_notMem hq]
      have h2 := mem_core.mp hx
      have hy : setPos x q s hs ∈ core n k d := mem_core.mpr (by omega)
      have hle : (off d (setPos x q s hs)).card ≤ k := by
        simpa using card_le_univ (off d (setPos x q s hs))
      obtain ⟨z, hz, hr⟩ := ih _ (by omega) _ hy rfl
      exact ⟨z, hz, (ReachIn.single hx hy (adj_setPos x q s hs)).trans hr⟩

/-- The rotation `p ↦ p + 1 (mod k)`. -/
def rot (k : ℕ) (p : Fin k) : Fin k :=
  ⟨(p.val + 1) % k, Nat.mod_lt _ (by have := p.isLt; omega)⟩

lemma rot_val (p : Fin k) :
    (rot k p).val = if p.val + 1 = k then 0 else p.val + 1 := by
  have := p.isLt
  show (p.val + 1) % k = _
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma rot_injective : Function.Injective (rot k) := by
  intro a b h
  have h' := congrArg Fin.val h
  rw [rot_val, rot_val] at h'
  have := a.isLt
  have := b.isLt
  apply Fin.ext
  split_ifs at h' <;> omega

/-- The target vertex: coordinate `p` holds symbol `p + 1 (mod k)`. -/
def target (hkn : k ≤ n) : ArrVertex n k :=
  ⟨fun p => Fin.castLE hkn (rot k p), fun _ _ h =>
    rot_injective (Fin.castLE_injective hkn h)⟩

lemma target_out (hk : 2 ≤ k) (hkn : k ≤ n) (p : Fin k) :
    ¬ InPool d p ((target hkn).val p) := by
  have hv : ((target (n := n) hkn).val p).val = (rot k p).val := rfl
  have hr := rot_val p
  have := p.isLt
  unfold InPool
  rw [hv]
  have := (rot k p).isLt
  split_ifs at hr <;> omega

/-- Every vertex with all coordinates outside their pools reaches the target. -/
lemma reach_target (hk : 3 ≤ k) (hn : k + 2 ≤ n) (x : ArrVertex n k) (hx : off d x = univ) :
    ReachIn (core n k d) x (target (by omega)) := by
  have hkn : k ≤ n := by omega
  -- two or more coordinates stay outside whenever only `e` may have moved in
  have hcore : ∀ (y : ArrVertex n k) (e : Fin k), univ.erase e ⊆ off d y → y ∈ core n k d := by
    intro y e h
    have := card_le_card h
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    exact mem_core.mpr (by omega)
  have hfull : ∀ y : ArrVertex n k, off d y = univ → y ∈ core n k d := fun y h =>
    hcore y ⟨0, by omega⟩ (by rw [h]; exact erase_subset _ _)
  induction hm : (univ.filter (fun p => x.val p ≠ (target hkn).val p)).card
    using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    by_cases hdone : ∀ p, x.val p = (target hkn).val p
    · have : x = target hkn := Subtype.ext (funext hdone)
      rw [this]; exact Relation.ReflTransGen.refl
    · push Not at hdone
      obtain ⟨p, hp⟩ := hdone
      set t := (target hkn).val p with ht
      have htout : ¬ InPool d p t := target_out (by omega) hkn p
      have hpmem : p ∈ univ.filter (fun q => x.val q ≠ (target hkn).val q) := by
        simpa [← ht] using hp
      -- it suffices to reach a full vertex that fixes `p` and breaks nothing
      suffices h : ∃ y, off d y = univ ∧ y.val p = t ∧
          (∀ q, q ≠ p → y.val q ≠ (target hkn).val q → x.val q ≠ (target hkn).val q) ∧
          ReachIn (core n k d) x y by
        obtain ⟨y, hy, hyp, hmono, hr⟩ := h
        have hlt : (univ.filter (fun q => y.val q ≠ (target hkn).val q)).card < m := by
          rw [← hm]
          refine lt_of_le_of_lt (card_le_card ?_) (card_erase_lt_of_mem hpmem)
          intro q hq
          have hq' : y.val q ≠ (target hkn).val q := by simpa using hq
          have hqp : q ≠ p := fun h => hq' (by rw [h, hyp, ht])
          exact mem_erase.mpr ⟨hqp, by simpa using hmono q hqp hq'⟩
        exact hr.trans (ih _ hlt y hy rfl)
      by_cases hfree : ∀ q, x.val q ≠ t
      · refine ⟨setPos x p t hfree, ?_, setPos_same _ _ _ _, ?_, ?_⟩
        · rw [off_setPos_leave x p t hfree htout, hx]; simp
        · intro q hq h; rwa [setPos_other x p t hfree hq] at h
        · exact ReachIn.single (hfull x hx)
            (hfull _ (by rw [off_setPos_leave x p t hfree htout, hx]; simp))
            (adj_setPos x p t hfree)
      · push Not at hfree
        obtain ⟨e, he⟩ := hfree
        have hep : e ≠ p := fun h => hp (h ▸ he)
        -- move `e` out of the way, then put `t` at `p`
        obtain ⟨u, _, _, hu, _⟩ := two_unused hn x
        set y1 := setPos x e u hu with hy1
        have hfree1 : ∀ q, y1.val q ≠ t := by
          intro q h
          by_cases hqe : q = e
          · rw [hqe, hy1, setPos_same] at h
            exact hu e (he.trans h.symm)
          · rw [hy1, setPos_other x e u hu hqe] at h
            exact hqe (x.2 (h.trans he.symm))
        set y2 := setPos y1 p t hfree1 with hy2
        have hsub1 : univ.erase e ⊆ off d y1 := by
          have := erase_subset_off_setPos (d := d) x e u hu
          rwa [hx] at this
        have hoff2 : off d y2 = insert p (off d y1) := off_setPos_leave y1 p t hfree1 htout
        have hsub2 : univ.erase e ⊆ off d y2 := hoff2 ▸ hsub1.trans (subset_insert _ _)
        have hr2 : ReachIn (core n k d) x y2 :=
          (ReachIn.single (hfull x hx) (hcore y1 e hsub1) (adj_setPos x e u hu)).trans
            (ReachIn.single (hcore y1 e hsub1) (hcore y2 e hsub2) (adj_setPos y1 p t hfree1))
        have hy2p : y2.val p = t := setPos_same _ _ _ _
        have hy2q : ∀ q, q ≠ p → q ≠ e → y2.val q = x.val q := fun q hqp hqe => by
          rw [hy2, setPos_other y1 p t hfree1 hqp, hy1, setPos_other x e u hu hqe]
        have hemis : x.val e ≠ (target hkn).val e := by
          rw [he, ht]
          exact fun h => hep ((target hkn).2 h).symm
        -- bring `e` back outside its pool if it fell in
        by_cases hin : InPool d e (y2.val e)
        · obtain ⟨s, hs, hout⟩ := exists_leave hn y2 e hin
          have hoff3 : off d (setPos y2 e s hs) = univ := by
            rw [off_setPos_leave y2 e s hs hout]
            refine eq_univ_iff_forall.mpr fun q => mem_insert.mpr ?_
            by_cases hqe : q = e
            · exact Or.inl hqe
            · exact Or.inr (hsub2 (mem_erase.mpr ⟨hqe, mem_univ _⟩))
          refine ⟨setPos y2 e s hs, hoff3, ?_, ?_, ?_⟩
          · rw [setPos_other y2 e s hs hep.symm, hy2p]
          · intro q hqp h
            by_cases hqe : q = e
            · rw [hqe]; exact hemis
            · rwa [setPos_other y2 e s hs hqe, hy2q q hqp hqe] at h
          · exact hr2.trans (ReachIn.single (hcore y2 e hsub2) (hfull _ hoff3)
              (adj_setPos y2 e s hs))
        · have hoff : off d y2 = univ := by
            refine eq_univ_iff_forall.mpr fun q => ?_
            by_cases hqe : q = e
            · rw [hqe, mem_off]; exact hin
            · exact hsub2 (mem_erase.mpr ⟨hqe, mem_univ _⟩)
          refine ⟨y2, hoff, hy2p, ?_, hr2⟩
          intro q hqp h
          by_cases hqe : q = e
          · rw [hqe]; exact hemis
          · rwa [hy2q q hqp hqe] at h

lemma core_connected (hk : 3 ≤ k) (hn : k + 2 ≤ n) {x y : ArrVertex n k}
    (hx : x ∈ core n k d) (hy : y ∈ core n k d) : ReachIn (core n k d) x y := by
  obtain ⟨x', hx', hrx⟩ := reach_full hn x hx
  obtain ⟨y', hy', hry⟩ := reach_full hn y hy
  exact (hrx.trans (reach_target hk hn x' hx')).trans
    (ReachIn.symm (hry.trans (reach_target hk hn y' hy')))

/-! ## The Hamming ball -/

lemma ball_inPool (hdk : d ≤ k) (hnk : k + d ≤ n) {r : ℕ} {w : ArrVertex n k}
    (hw : w ∈ hamming_ball_subset r n k d hdk hnk) (p : Fin k) : InPool d p (w.val p) := by
  obtain ⟨i, -, rfl⟩ := mem_image.mp hw
  simp only [embed_vertex, embed_cube, InPool]
  split_ifs with h1 <;> simp [h1]

/-- The core has at least `2^d` points: rotate the coordinates of the cube. -/
lemma two_pow_le_core (hk : 2 ≤ k) (hdk : d ≤ k) (hnk : k + d ≤ n) :
    2 ^ d ≤ (core n k d).card := by
  have hinj : ∀ v : Cube d, Function.Injective
      (fun p => (embed_vertex n k d v hdk hnk).val (rot k p)) := fun v a b h =>
    rot_injective ((embed_vertex n k d v hdk hnk).2 h)
  let f : Cube d → ArrVertex n k := fun v => ⟨_, hinj v⟩
  have hf : Function.Injective f := by
    intro a b h
    have hsurj := Finite.injective_iff_surjective.mp (rot_injective (k := k))
    have he : embed_vertex n k d a hdk hnk = embed_vertex n k d b hdk hnk := by
      apply Subtype.ext
      funext q
      obtain ⟨p, rfl⟩ := hsurj q
      exact congrArg (fun z : ArrVertex n k => z.val p) h
    funext i
    have hi : i.val < k := by omega
    have := congrArg (fun z : ArrVertex n k => (z.val ⟨i.val, hi⟩).val) he
    simp only [embed_vertex, embed_cube, i.isLt, dite_true, Fin.eta] at this
    cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at this ⊢ <;> omega
  have hmem : ∀ v, f v ∈ core n k d := by
    intro v
    have hall : off d (f v) = univ := by
      refine eq_univ_iff_forall.mpr fun p => mem_off.mpr ?_
      have hr := rot_val p
      have := p.isLt
      have := (rot k p).isLt
      show ¬ InPool d p ((embed_vertex n k d v hdk hnk).val (rot k p))
      simp only [embed_vertex, embed_cube, InPool]
      split_ifs at hr ⊢ <;> simp <;> omega
    rw [mem_core, hall]
    simpa using hk
  have := card_le_card_of_injOn (s := (univ : Finset (Cube d))) f
    (fun v _ => hmem v) hf.injOn
  simpa using this

/-- The boundary of the Hamming ball of size `r` is an `(r-1)`-extra cut. -/
theorem ball_boundary_isGExtraCut (hk : 3 ≤ k) (hn : k + 2 ≤ n) (hdk : d ≤ k)
    (hnk : k + d ≤ n) {r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ 2 ^ d)
    (hcard : (hamming_ball_subset r n k d hdk hnk).card = r) :
    IsGExtraCut (boundary (hamming_ball_subset r n k d hdk hnk)) (r - 1) := by
  classical
  set H := hamming_ball_subset r n k d hdk hnk with hH
  set T := univ \ boundary H with hT
  have hHT : H ⊆ T := fun x hx =>
    mem_sdiff.mpr ⟨mem_univ _, fun hb => (mem_filter.mp hb).2.1 hx⟩
  -- `x` is far from `H`: it differs from every point of `H` in two coordinates
  let Far : ArrVertex n k → Prop := fun x =>
    ∀ w ∈ H, 2 ≤ (univ.filter (fun p => w.val p ≠ x.val p)).card
  have hfarT : ∀ x, Far x → x ∈ T := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun hb => ?_⟩
    obtain ⟨-, -, w, hw, hadj⟩ := mem_filter.mp hb
    have := hx w hw
    unfold arr_adjacent at hadj
    omega
  have hcorefar : ∀ x ∈ core n k d, Far x := by
    intro x hx w hw
    refine (mem_core.mp hx).trans (card_le_card fun p hp => ?_)
    rw [mem_off] at hp
    exact mem_filter.mpr ⟨mem_univ _, fun h => hp (h ▸ ball_inPool hdk hnk hw p)⟩
  have hcoreT : core n k d ⊆ T := fun x hx => hfarT x (hcorefar x hx)
  have hwalk : ∀ x, Far x → ∃ c ∈ core n k d, ReachIn T x c := by
    intro x
    induction hm : 2 - (off d x).card using Nat.strong_induction_on generalizing x with
    | _ m ih =>
      intro hx
      by_cases hc : 2 ≤ (off d x).card
      · exact ⟨x, mem_core.mpr hc, Relation.ReflTransGen.refl⟩
      · obtain ⟨q, hq⟩ : ∃ q, q ∉ off d x := by
          by_contra h
          push Not at h
          rw [eq_univ_iff_forall.mpr h, card_univ, Fintype.card_fin] at hc
          omega
        have hin : InPool d q (x.val q) := by rwa [mem_off, not_not] at hq
        obtain ⟨s, hs, hout⟩ := exists_leave hn x q hin
        have hfar : Far (setPos x q s hs) := by
          intro w hw
          refine (hx w hw).trans (card_le_card fun p hp => ?_)
          have hp' : w.val p ≠ x.val p := (mem_filter.mp hp).2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_cases hpq : p = q
          · subst hpq
            rw [setPos_same]
            exact fun h => hout (h ▸ ball_inPool hdk hnk hw p)
          · rwa [setPos_other x q s hs hpq]
        have hcd : (off d (setPos x q s hs)).card = (off d x).card + 1 := by
          rw [off_setPos_leave x q s hs hout, card_insert_of_notMem hq]
        obtain ⟨c, hcc, hr⟩ := ih _ (by omega) _ rfl hfar
        exact ⟨c, hcc, (ReachIn.single (hfarT x hx) (hfarT _ hfar)
          (adj_setPos x q s hs)).trans hr⟩
  have hbig : r ≤ (core n k d).card := hrd.trans (two_pow_le_core (by omega) hdk hnk)
  obtain ⟨h0, hh0⟩ : H.Nonempty := card_pos.mp (by omega)
  obtain ⟨c0, hc0⟩ : (core n k d).Nonempty := card_pos.mp (by omega)
  have hc0H : c0 ∉ H := by
    intro h
    have := hcorefar c0 hc0 c0 h
    simp at this
  refine ⟨⟨h0, hHT hh0, c0, hcoreT hc0, fun hr => hc0H (reach_stays_in_H hh0 hr)⟩, ?_⟩
  intro x hxT
  have hsub : ∀ S : Finset (ArrVertex n k), r ≤ S.card →
      (∀ y ∈ S, y ∈ T ∧ ReachIn T x y) → r - 1 + 1 ≤ (componentIn T x).card := by
    intro S hS h
    have : S ⊆ componentIn T x := fun y hy => mem_filter.mpr (h y hy)
    have := card_le_card this
    omega
  by_cases hxH : x ∈ H
  · refine hsub H hcard.ge fun y hy => ⟨hHT hy, reachIn_mono hHT ?_⟩
    exact hamming_ball_connected hdk hnk (by omega) hrd x hxH y hy
  · have hfar : Far x := by
      intro w hw
      have h0' : (univ.filter (fun p => w.val p ≠ x.val p)).card ≠ 0 := by
        intro h
        apply hxH
        have : w = x := by
          apply Subtype.ext
          funext p
          by_contra hne
          have : p ∈ univ.filter (fun p => w.val p ≠ x.val p) := by simpa using hne
          rw [card_eq_zero.mp h] at this
          simp at this
        exact this ▸ hw
      have h1' : (univ.filter (fun p => w.val p ≠ x.val p)).card ≠ 1 := fun h =>
        (mem_sdiff.mp hxT).2 (mem_filter.mpr ⟨mem_univ _, hxH, w, hw, h⟩)
      omega
    obtain ⟨c, hc, hxc⟩ := hwalk x hfar
    refine hsub (core n k d) hbig fun y hy => ⟨hcoreT hy, ?_⟩
    exact hxc.trans (reachIn_mono hcoreT (core_connected hk hn hc hy))

/-- The star-graph case `n = k + 1`, ball of size at most two. Only one symbol
`m` is unused, and each ball point blocks at most one neighbor `x[p := m]`. -/
theorem ball_boundary_isGExtraCut_star (hk : 3 ≤ k) (hn : n = k + 1) (hdk : d ≤ k)
    (hnk : k + d ≤ n) {r : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2) (hrd : r ≤ 2 ^ d)
    (hcard : (hamming_ball_subset r n k d hdk hnk).card = r) :
    IsGExtraCut (boundary (hamming_ball_subset r n k d hdk hnk)) (r - 1) := by
  classical
  set H := hamming_ball_subset r n k d hdk hnk with hH
  set T := univ \ boundary H with hT
  have hHT : H ⊆ T := fun x hx =>
    mem_sdiff.mpr ⟨mem_univ _, fun hb => (mem_filter.mp hb).2.1 hx⟩
  have hbig : r ≤ (core n k d).card := hrd.trans (two_pow_le_core (by omega) hdk hnk)
  obtain ⟨h0, hh0⟩ : H.Nonempty := card_pos.mp (by omega)
  obtain ⟨c0, hc0⟩ : (core n k d).Nonempty := card_pos.mp (by omega)
  have hfar : ∀ w ∈ H, 2 ≤ (univ.filter (fun p => w.val p ≠ c0.val p)).card := by
    intro w hw
    refine (mem_core.mp hc0).trans (card_le_card fun p hp => ?_)
    rw [mem_off] at hp
    exact mem_filter.mpr ⟨mem_univ _, fun h => hp (h ▸ ball_inPool hdk hnk hw p)⟩
  have hc0T : c0 ∈ T := by
    refine mem_sdiff.mpr ⟨mem_univ _, fun hb => ?_⟩
    obtain ⟨-, -, w, hw, hadj⟩ := mem_filter.mp hb
    have := hfar w hw
    unfold arr_adjacent at hadj
    omega
  have hc0H : c0 ∉ H := by
    intro h
    have := hfar c0 h
    simp at this
  refine ⟨⟨h0, hHT hh0, c0, hc0T, fun hr => hc0H (reach_stays_in_H hh0 hr)⟩, ?_⟩
  intro x hxT
  have key : ∀ S : Finset (ArrVertex n k), r ≤ S.card →
      (∀ y ∈ S, y ∈ T ∧ ReachIn T x y) → r - 1 + 1 ≤ (componentIn T x).card := by
    intro S hS h
    have : S ⊆ componentIn T x := fun y hy => mem_filter.mpr (h y hy)
    have := card_le_card this
    omega
  by_cases hxH : x ∈ H
  · exact key H hcard.ge fun y hy =>
      ⟨hHT hy, reachIn_mono hHT (hamming_ball_connected hdk hnk (by omega) hrd x hxH y hy)⟩
  · have hxself : x ∈ T ∧ ReachIn T x x := ⟨hxT, Relation.ReflTransGen.refl⟩
    rcases (show r = 1 ∨ r = 2 by omega) with h1 | h2
    · exact key {x} (by simp [h1]) fun z hz => by
        rw [mem_singleton.mp hz]; exact hxself
    · -- `x` is at distance at least two from every ball point
      have hx2 : ∀ w ∈ H, 2 ≤ (univ.filter (fun p => w.val p ≠ x.val p)).card := by
        intro w hw
        have h0' : (univ.filter (fun p => w.val p ≠ x.val p)).card ≠ 0 := by
          intro h
          apply hxH
          have : w = x := by
            apply Subtype.ext
            funext p
            by_contra hne
            have : p ∈ univ.filter (fun p => w.val p ≠ x.val p) := by simpa using hne
            rw [card_eq_zero.mp h] at this
            simp at this
          exact this ▸ hw
        have h1' : (univ.filter (fun p => w.val p ≠ x.val p)).card ≠ 1 := fun h =>
          (mem_sdiff.mp hxT).2 (mem_filter.mpr ⟨mem_univ _, hxH, w, hw, h⟩)
        omega
      obtain ⟨m, hm⟩ : ∃ m : Fin n, ∀ p, x.val p ≠ m := by
        have : 0 < (univ \ univ.image x.val).card := by
          have h1 : (univ.image x.val).card ≤ k := by
            simpa using card_image_le (s := (univ : Finset (Fin k))) (f := x.val)
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
          omega
        obtain ⟨m, hm⟩ := card_pos.mp this
        exact ⟨m, fun p hp => (mem_sdiff.mp hm).2 (mem_image.mpr ⟨p, mem_univ _, hp⟩)⟩
      -- a coordinate that no ball point fills with `m`
      obtain ⟨p, hp⟩ : ∃ p : Fin k, ∀ w ∈ H, w.val p ≠ m := by
        by_contra h
        push Not at h
        have hsub : (univ : Finset (Fin k)) ⊆
            H.biUnion (fun w => univ.filter (fun p => w.val p = m)) := by
          intro p _
          obtain ⟨w, hw, he⟩ := h p
          exact mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨mem_univ _, he⟩⟩
        have hone : ∀ w ∈ H, (univ.filter (fun p => w.val p = m)).card ≤ 1 :=
          fun w _ => card_le_one.mpr fun a ha b hb =>
            w.2 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
        have := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ 1 hone)
        rw [card_univ, Fintype.card_fin, hcard] at this
        omega
      set y := setPos x p m hm with hy
      have hyT : y ∈ T := by
        refine mem_sdiff.mpr ⟨mem_univ _, fun hb => ?_⟩
        obtain ⟨-, -, w, hw, hadj⟩ := mem_filter.mp hb
        unfold arr_adjacent at hadj
        obtain ⟨j, hj⟩ := card_eq_one.mp hadj
        have hpj : p = j := by
          have : p ∈ univ.filter (fun q => w.val q ≠ y.val q) := by
            simpa [hy, setPos_same] using hp w hw
          rwa [hj, mem_singleton] at this
        have hsub : univ.filter (fun q => w.val q ≠ x.val q) ⊆ {p} := by
          intro q hq
          rw [mem_singleton]
          by_contra hqp
          have : q ∈ univ.filter (fun q => w.val q ≠ y.val q) := by
            simpa [hy, setPos_other x p m hm hqp] using (mem_filter.mp hq).2
          rw [hj, mem_singleton] at this
          exact hqp (this.trans hpj.symm)
        have := (hx2 w hw).trans (card_le_card hsub)
        simp at this
      have hxy : x ≠ y := fun h => by
        have := congrArg (fun v : ArrVertex n k => v.val p) h
        rw [hy] at this
        exact hm p (by simpa [setPos_same] using this)
      refine key {x, y} (by rw [card_pair hxy, h2]) fun z hz => ?_
      rcases mem_insert.mp hz with h | h
      · rw [h]; exact hxself
      · rw [mem_singleton.mp h]
        exact ⟨hyT, ReachIn.single hxT hyT (adj_setPos x p m hm)⟩

/-- `κ_{r-1}(A(n,k)) ≤ H(r)` for every `r` up to the cube size. -/
theorem kappa_le_ball {r : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n) (hr : 1 ≤ r)
    (hrd : r ≤ 2 ^ min k (n - k)) :
    kappa (r - 1) n k ≤ (hamming_profile r n k : ℕ∞) := by
  classical
  set d := bit_length (r - 1) with hd
  have hdm : d ≤ min k (n - k) := by
    show Nat.size (r - 1) ≤ _
    rw [Nat.size_le]; omega
  have hdk : d ≤ k := by omega
  have hnk : k + d ≤ n := by omega
  have hR : r ≤ 2 ^ d := by
    have : r - 1 < 2 ^ d := Nat.lt_size_self (r - 1)
    omega
  have hcard := hamming_ball_card (R := r) hdk hnk rfl
  have hcut : IsGExtraCut (boundary (hamming_ball_subset r n k d hdk hnk)) (r - 1) := by
    by_cases h2 : k + 2 ≤ n
    · exact ball_boundary_isGExtraCut hk h2 hdk hnk hr hR hcard
    · have hmin : min k (n - k) = 1 := by omega
      rw [hmin] at hrd
      exact ball_boundary_isGExtraCut_star hk (by omega) hdk hnk hr (by simpa using hrd)
        hR hcard
  have hext := hamming_ball_eval (R := r) hdk hnk rfl
    (hb_cross_collisions_closed r hr d rfl hdk hnk)
  have := kappa_le_of_isGExtraCut hcut
  rw [card_boundary] at this
  unfold hamming_profile
  rwa [hext] at this

/-- **Upper half of `GeneralKappaConjecture`** for every `k ≥ 3`. -/
theorem kappa_le_general_min {g : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n) :
    kappa g n k ≤
      ⨅ r ∈ Finset.Icc (g + 1) (2 ^ min k (n - k)), (hamming_profile r n k : ℕ∞) := by
  refine le_iInf₂ fun r hr => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
  exact (kappa_mono (by omega : g ≤ r - 1)).trans (kappa_le_ball hk hn (by omega) h2)

end Arrangement.GeneralUpper

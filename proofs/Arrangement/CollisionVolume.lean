import Arrangement.AlphabetLocalization
import Arrangement.ArrangementExtraconnectivity
import Arrangement.HullSliceRecurrence

/-!
# Collision volume in arrangement graphs

The first step is a linewise charging argument: shared external vertices on a
coordinate line inject into members of the set outside that line.
-/

namespace Arrangement

open Finset

variable {n k : ℕ}

/-- The external points on a `p`-line that are also shared with another
coordinate line. -/
def sharedOnLine (V : Finset (ArrVertex n k)) (p : Fin k) :
    Finset (ArrVertex n k) :=
  (coord_boundary V p).filter fun w =>
    ∃ q : Fin k, q ≠ p ∧ w ∈ coord_boundary V q

/-- The roots used by `V` in coordinate `p`. -/
def rootsAt (V : Finset (ArrVertex n k)) (p : Fin k) :
    Finset ({x : Fin k // x ≠ p} → Fin n) :=
  V.image (fun v => drop_pos v p)

private lemma drop_eq_off_local {v w : ArrVertex n k} {p : Fin k}
    (h : drop_pos w p = drop_pos v p) :
    ∀ r : Fin k, r ≠ p → w.val r = v.val r := by
  intro r hr
  exact congrFun h ⟨r, hr⟩

private lemma shared_line_witness (V : Finset (ArrVertex n k)) (p : Fin k)
    {w : ArrVertex n k} (hw : w ∈ sharedOnLine V p) :
    ∃ v ∈ V, v.val p = w.val p ∧ drop_pos v p ≠ drop_pos w p := by
  have hpw := (Finset.mem_filter.mp hw).1
  obtain ⟨q, hqp, hqw⟩ := (Finset.mem_filter.mp hw).2
  obtain ⟨_, v, hv, hdrop⟩ := by
    simpa [coord_boundary] using hqw
  have hval : w.val p = v.val p := drop_eq_off_local hdrop p (Ne.symm hqp)
  have hroot : drop_pos v p ≠ drop_pos w p := by
    intro hroots
    have hpw' : w ∉ V ∧ ∃ v ∈ V, drop_pos w p = drop_pos v p := by
      simpa [coord_boundary] using hpw
    have hnotV : w ∉ V := hpw'.1
    have hwv : w = v := by
      apply Subtype.ext
      funext r
      by_cases hr : r = p
      · subst r
        exact hval
      · exact (drop_eq_off_local hroots r hr).symm
    exact hnotV (hwv ▸ hv)
  exact ⟨v, hv, hval.symm, hroot⟩

/-- Each shared exterior point on a fixed coordinate line is charged to a
member of `V` outside that line, together with its root. -/
theorem sharedOnLine_card_le (V : Finset (ArrVertex n k)) (p : Fin k) :
    (sharedOnLine V p).card ≤
      (V.sigma fun v => (rootsAt V p).erase (drop_pos v p)).card := by
  classical
  let charge : (x : {w // w ∈ sharedOnLine V p}) →
      Σ v : ArrVertex n k, ({x : Fin k // x ≠ p} → Fin n) := by
    intro x
    let v := Classical.choose (shared_line_witness V p x.2)
    exact ⟨v, drop_pos x.1 p⟩
  have hmaps : ∀ x ∈ (sharedOnLine V p).attach,
      charge x ∈ V.sigma (fun v => (rootsAt V p).erase (drop_pos v p)) := by
    intro x hx
    have hchoose := Classical.choose_spec (shared_line_witness V p x.2)
    have hmemroot : drop_pos x.1 p ∈ rootsAt V p := by
      simp [rootsAt]
      obtain ⟨_, u, hu, hdrop⟩ := by
        simpa [coord_boundary] using (Finset.mem_filter.mp x.2).1
      exact ⟨u, hu, hdrop.symm⟩
    change (⟨Classical.choose (shared_line_witness V p x.2), drop_pos x.1 p⟩ :
      (Σ v : ArrVertex n k, ({x : Fin k // x ≠ p} → Fin n))) ∈
      V.sigma (fun v => (rootsAt V p).erase (drop_pos v p))
    rw [Finset.mem_sigma]
    refine ⟨hchoose.1, ?_⟩
    simp only [Finset.mem_erase]
    exact ⟨hchoose.2.2.symm, hmemroot⟩
  have hinj : Set.InjOn charge ↑((sharedOnLine V p).attach) := by
    intro ⟨w, hw⟩ _ ⟨w', hw'⟩ _ h
    have hpair := Sigma.mk.inj h
    have hwit := Classical.choose_spec (shared_line_witness V p hw)
    have hwit' := Classical.choose_spec (shared_line_witness V p hw')
    have hroot : drop_pos w p = drop_pos w' p := eq_of_heq hpair.2
    have hvp : (Classical.choose (shared_line_witness V p hw)).val p =
        (Classical.choose (shared_line_witness V p hw')).val p :=
      congrArg (fun v : ArrVertex n k => v.val p) hpair.1
    apply Subtype.ext
    apply Subtype.ext
    funext r
    by_cases hr : r = p
    · rw [hr]
      exact hwit.2.1.symm.trans (hvp.trans hwit'.2.1)
    · exact drop_eq_off_local hroot r hr
  have hcard := Finset.card_le_card_of_injOn charge hmaps hinj
  simpa [charge] using hcard

/-- The charging target has one point for each vertex and each root other
than that vertex's own root. -/
theorem sharedOnLine_target_card (V : Finset (ArrVertex n k)) (p : Fin k) :
    (V.sigma fun v => (rootsAt V p).erase (drop_pos v p)).card =
      V.card * (unique_roots p V - 1) := by
  classical
  rw [Finset.card_sigma]
  have hsum : ∑ v ∈ V, ((rootsAt V p).erase (drop_pos v p)).card =
      ∑ v ∈ V, ((rootsAt V p).card - 1) := by
    apply Finset.sum_congr rfl
    intro v hv
    have hmem : drop_pos v p ∈ rootsAt V p :=
      Finset.mem_image_of_mem _ hv
    rw [Finset.card_erase_of_mem hmem]
  rw [hsum]
  simp [rootsAt, unique_roots, Finset.sum_const]

/-- Total shared line incidences are bounded by `R(U-k)`. -/
theorem sharedOnLine_sum_card_le (V : Finset (ArrVertex n k))
    (hne : V.Nonempty) :
    (∑ p : Fin k, (sharedOnLine V p).card) ≤
      V.card * (sum_unique_roots V - k) := by
  classical
  have hline : ∀ p : Fin k,
      (sharedOnLine V p).card ≤ V.card * (unique_roots p V - 1) := by
    intro p
    exact (sharedOnLine_card_le V p).trans_eq (sharedOnLine_target_card V p)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
    (fun p _ => hline p)
  have hroot : ∀ p : Fin k, 1 ≤ unique_roots p V := by
    intro p
    unfold unique_roots
    exact Finset.card_pos.mpr (Finset.image_nonempty.mpr hne)
  have hsum_sub : (∑ p : Fin k, (unique_roots p V - 1)) + k =
      sum_unique_roots V := by
    calc
      (∑ p : Fin k, (unique_roots p V - 1)) + k
          = (∑ p : Fin k, (unique_roots p V - 1)) + ∑ p : Fin k, (1 : ℕ) := by simp
      _ = ∑ p : Fin k, ((unique_roots p V - 1) + 1) := by rw [Finset.sum_add_distrib]
      _ = ∑ p : Fin k, unique_roots p V := by
        apply Finset.sum_congr rfl
        intro p _
        exact Nat.sub_add_cancel (hroot p)
      _ = sum_unique_roots V := (sum_unique_roots_eq_sum V).symm
  have hdiff : (∑ p : Fin k, (unique_roots p V - 1)) =
      sum_unique_roots V - k := by omega
  have hmul : (∑ p : Fin k, V.card * (unique_roots p V - 1)) =
      V.card * (∑ p : Fin k, (unique_roots p V - 1)) := by
    rw [Finset.mul_sum]
  rw [hmul] at hsum
  rw [hdiff] at hsum
  omega

private lemma sharedOnLine_iff_mult_ge_two (V : Finset (ArrVertex n k))
    (p : Fin k) (w : ArrVertex n k) :
    w ∈ sharedOnLine V p ↔ w ∈ coord_boundary V p ∧ 2 ≤ mult V w := by
  classical
  rw [sharedOnLine, Finset.mem_filter]
  constructor
  · intro ⟨hp, hq⟩
    refine ⟨hp, ?_⟩
    unfold mult
    have hp' : p ∈ Finset.univ.filter (fun r : Fin k => w ∈ coord_boundary V r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    obtain ⟨q, hqp, hq'⟩ := hq
    have hq'' : q ∈ Finset.univ.filter (fun r : Fin k => w ∈ coord_boundary V r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'⟩
    exact Finset.one_lt_card.mpr ⟨p, hp', q, hq'', hqp.symm⟩
  · rintro ⟨hp, hcard⟩
    have hmem := Finset.one_lt_card.mp hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨p₁, hp₁, q₁, hq₁, hpq⟩
    by_cases h : p₁ = p
    · exact ⟨hp, q₁, by simpa [h] using hpq.symm, hq₁⟩
    · exact ⟨hp, p₁, h, hp₁⟩

/-- The total number of incidences at shared external vertices is the sum of
their multiplicities. -/
private theorem sharedOnLine_sum_eq_sharedMultiplicity (V : Finset (ArrVertex n k)) :
    (∑ p : Fin k, (sharedOnLine V p).card) =
      ∑ w, (if 2 ≤ mult V w then mult V w else 0) := by
  classical
  have hcard (p : Fin k) : (sharedOnLine V p).card =
      ∑ w, (if w ∈ sharedOnLine V p then 1 else 0) := card_eq_sum_ind _
  rw [Finset.sum_congr rfl (fun p _ => hcard p), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  have hpoint (p : Fin k) : w ∈ sharedOnLine V p ↔
      w ∈ coord_boundary V p ∧ 2 ≤ mult V w := sharedOnLine_iff_mult_ge_two V p w
  simp_rw [hpoint]
  by_cases hm : 2 ≤ mult V w
  · simp only [ite_eq_left hm]
    rw [Finset.sum_boole]
    have hfilter : (Finset.univ.filter (fun p : Fin k =>
        w ∈ coord_boundary V p ∧ 2 ≤ (Finset.univ.filter
          (fun q : Fin k => w ∈ coord_boundary V q)).card)) =
        Finset.univ.filter (fun p : Fin k => w ∈ coord_boundary V p) := by
      have hm' : 2 ≤ (Finset.univ.filter
          (fun q : Fin k => w ∈ coord_boundary V q)).card := by
        simpa [mult] using hm
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun hp => hp.1
      · exact fun hp => ⟨hp, hm'⟩
    unfold mult
    rw [hfilter]
    rfl
  · simp [hm]

/-- The cross-collision volume bound. Every collision incidence is supported
on a shared exterior vertex; its multiplicity is at most `k`, so its excess
is at most `(k-1)/k` times its incidence count. -/
theorem collision_volume_bound (V : Finset (ArrVertex n k))
    (hne : V.Nonempty) :
    k * cross_collisions V ≤
      (k - 1) * V.card * (sum_unique_roots V - k) := by
  classical
  have hmult : ∀ w : ArrVertex n k, mult V w ≤ k := by
    intro w
    unfold mult
    calc
      (Finset.univ.filter fun p : Fin k => w ∈ coord_boundary V p).card
          ≤ Finset.univ.card := Finset.card_le_univ _
      _ = k := Finset.card_fin k
  have hpoint : ∀ w : ArrVertex n k,
      k * (mult V w - 1) ≤ (k - 1) *
        (if 2 ≤ mult V w then mult V w else 0) := by
    intro w
    by_cases hm : 2 ≤ mult V w
    · have hbound := hmult w
      simp only [ite_eq_left hm]
      have hleft : k * (mult V w - 1) = k * mult V w - k := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hright : (k - 1) * mult V w = k * mult V w - mult V w := by
        rw [Nat.sub_mul, Nat.one_mul]
      rw [hleft, hright]
      exact Nat.sub_le_sub_left hbound _
    · simp [hm]
      have hsmall : mult V w ≤ 1 := by omega
      have hzero : mult V w - 1 = 0 := by omega
      simp [hzero]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ArrVertex n k)))
    (fun w _ => hpoint w)
  have hright : (∑ w : ArrVertex n k,
      (k - 1) * (if 2 ≤ mult V w then mult V w else 0)) =
      (k - 1) * (∑ w : ArrVertex n k,
        (if 2 ≤ mult V w then mult V w else 0)) := by
    rw [Finset.mul_sum]
  rw [hright, ← sharedOnLine_sum_eq_sharedMultiplicity] at hsum
  have hinc := sharedOnLine_sum_card_le V hne
  have hscale := Nat.mul_le_mul_left (k - 1) hinc
  have hsumX : k * cross_collisions V ≤
      (k - 1) * (∑ p : Fin k, (sharedOnLine V p).card) := by
    calc
      k * cross_collisions V = ∑ w : ArrVertex n k, k * (mult V w - 1) := by
        rw [cross_collisions_eq_sum, Finset.mul_sum]
      _ ≤ (k - 1) * (∑ p : Fin k, (sharedOnLine V p).card) := hsum
  calc
    k * cross_collisions V ≤ (k - 1) * (∑ p : Fin k, (sharedOnLine V p).card) := hsumX
    _ ≤ (k - 1) * (V.card * (sum_unique_roots V - k)) := hscale
    _ = (k - 1) * V.card * (sum_unique_roots V - k) := by simp [Nat.mul_assoc]

end Arrangement

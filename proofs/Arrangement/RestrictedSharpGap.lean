import Arrangement.RestrictedConnectivity
import Arrangement.LinearSlackCap
import Arrangement.LevRudnevSlopeLinear
import Arrangement.AlphabetLocalization

/-!
# The sharp root gap for minimum degree `h`

A set of minimum degree at least `h ≥ 2` in `A(n,k)`, `k ≥ 3`, that is not a
clique has `U ≥ (2k-3)h + 2`; the prism `K_h □ K_2` attains it.  Compared with a
clique, `U = k + (k-1)h`, the gap is `(k-2)(h-1)`, which lowers the slack needed
for `κ^(h)`.
-/

set_option autoImplicit false

namespace Arrangement.LinearSlack

open Arrangement Arrangement.ExtraConnectivity Finset

variable {n k : ℕ}

/-- Coordinates in which `u` and `v` differ. -/
private def diff (u v : ArrVertex n k) : Finset (Fin k) :=
  Finset.univ.filter (fun q => u.val q ≠ v.val q)

private lemma mem_diff {u v : ArrVertex n k} {q : Fin k} :
    q ∈ diff u v ↔ u.val q ≠ v.val q := by
  simp [diff]

/-- A word of the closed star of `x` differs from `x` in at most one place. -/
private lemma agree_of_changed {x z : ArrVertex n k} (hz : (diff x z).card ≤ 1)
    {q r : Fin k} (hq : x.val q ≠ z.val q) (hr : r ≠ q) : z.val r = x.val r := by
  by_contra h
  exact hr (Finset.card_le_one.mp hz r (mem_diff.mpr (Ne.symm h)) q (mem_diff.mpr hq))

/-- The roots at `p` of the closed star `{x} ∪ N`. -/
private def starRoots (x : ArrVertex n k) (N : Finset (ArrVertex n k)) (p : Fin k) :=
  (insert x N).image (fun v => drop_pos v p)

private lemma star_near {x : ArrVertex n k} {N : Finset (ArrVertex n k)}
    (hN : ∀ z ∈ N, arr_adjacent x z) {z : ArrVertex n k} (hz : z ∈ insert x N) :
    (diff x z).card ≤ 1 := by
  rcases Finset.mem_insert.mp hz with rfl | hz
  · simp [diff]
  · exact le_of_eq (hN z hz)

/-- The closed star of `x` with neighbors `N` has `k + (k-1)|N|` roots. -/
private lemma sum_card_starRoots (x : ArrVertex n k) (N : Finset (ArrVertex n k))
    (hN : ∀ z ∈ N, arr_adjacent x z) :
    ∑ p : Fin k, (starRoots x N p).card = k + N.card * (k - 1) := by
  classical
  have hxN : x ∉ N := by
    intro h
    have := hN x h
    simp [arr_adjacent] at this
  have hcard : ∀ p : Fin k,
      (starRoots x N p).card = (N.filter (fun z => z.val p = x.val p)).card + 1 := by
    intro p
    set M := N.filter (fun z => z.val p = x.val p) with hM
    have himg : starRoots x N p = (insert x M).image (fun v => drop_pos v p) := by
      apply Finset.Subset.antisymm
      · intro d hd
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
        rcases Finset.mem_insert.mp hz with rfl | hzN
        · exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
        by_cases hp : z.val p = x.val p
        · exact Finset.mem_image_of_mem _
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzN, hp⟩))
        refine Finset.mem_image.mpr ⟨x, Finset.mem_insert_self _ _, ?_⟩
        funext q
        exact (agree_of_changed (le_of_eq (hN z hzN)) (Ne.symm hp) q.2).symm
      · exact Finset.image_subset_image
          (Finset.insert_subset_insert _ (Finset.filter_subset _ _))
    have hinj : Set.InjOn (fun v : ArrVertex n k => drop_pos v p) ↑(insert x M) := by
      intro a ha b hb hab
      have key : ∀ c ∈ insert x M, c.val p = x.val p := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · rfl
        · exact (Finset.mem_filter.mp hc).2
      apply Subtype.ext
      funext q
      by_cases hq : q = p
      · rw [hq, key a ha, key b hb]
      · exact congrFun hab ⟨q, hq⟩
    rw [himg, Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem]
    exact fun h => hxN (Finset.mem_filter.mp h).1
  have hagree : ∑ p : Fin k, (N.filter (fun z => z.val p = x.val p)).card =
      N.card * (k - 1) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hz : ∀ z ∈ N, (∑ p : Fin k, if z.val p = x.val p then 1 else 0) = k - 1 := by
      intro z hz
      rw [← Finset.card_filter]
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k))) (fun p => z.val p = x.val p)
      have hflip : Finset.univ.filter (fun p : Fin k => ¬ z.val p = x.val p) =
          diff x z := by
        ext p
        simp [diff, eq_comm]
      have h1 : (diff x z).card = 1 := hN z hz
      rw [hflip, h1, Finset.card_univ, Fintype.card_fin] at hsplit
      omega
    rw [Finset.sum_congr rfl hz, Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun p _ => hcard p), Finset.sum_add_distrib, hagree,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.add_comm]

/-- The two closed stars of a non-adjacent pair share few roots. -/
private lemma sum_card_shared (x y : ArrVertex n k) (Nx Ny : Finset (ArrVertex n k))
    (hNx : ∀ z ∈ Nx, arr_adjacent x z) (hNy : ∀ z ∈ Ny, arr_adjacent y z)
    (hxy : x ≠ y) (hna : ¬ arr_adjacent x y) (hk : 3 ≤ k) (h2 : 2 ≤ Nx.card) :
    ∑ p : Fin k, (starRoots x Nx p ∩ starRoots y Ny p).card ≤ Nx.card + 2 * k - 2 := by
  classical
  have hD0 : (diff x y).card ≠ 0 := by
    intro h0
    apply hxy
    apply Subtype.ext
    funext q
    by_contra h
    have : q ∈ diff x y := mem_diff.mpr h
    rw [Finset.card_eq_zero.mp h0] at this
    simp at this
  have hD1 : (diff x y).card ≠ 1 := fun h => hna h
  -- A shared root comes from `z` near `x` and `w` near `y` agreeing off `p`.
  have shared : ∀ p, ∀ d ∈ starRoots x Nx p ∩ starRoots y Ny p,
      ∃ z ∈ insert x Nx, ∃ w ∈ insert y Ny,
        (∀ q, q ≠ p → z.val q = w.val q) ∧ drop_pos z p = d := by
    intro p d hd
    obtain ⟨hdx, hdy⟩ := Finset.mem_inter.mp hd
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hdx
    obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hdy
    exact ⟨z, hz, w, hw, fun q hq => (congrFun hwz ⟨q, hq⟩).symm, rfl⟩
  have changed : ∀ (z w : ArrVertex n k) (q : Fin k), z.val q = w.val q →
      x.val q ≠ y.val q → x.val q ≠ z.val q ∨ y.val q ≠ w.val q := by
    intro z w q hzw hq
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hq (h.1.trans (hzw.trans h.2.symm))
  by_cases hD2 : (diff x y).card = 2
  · obtain ⟨a, b, hab, hD⟩ := Finset.card_eq_two.mp hD2
    have ha : x.val a ≠ y.val a := mem_diff.mp (by rw [hD]; simp)
    have hb : x.val b ≠ y.val b := mem_diff.mp (by rw [hD]; simp)
    have hout : ∀ q, q ≠ a → q ≠ b → x.val q = y.val q := by
      intro q hqa hqb
      by_contra h
      have : q ∈ diff x y := mem_diff.mpr h
      rw [hD, Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim hqa hqb
    -- Off the two differing coordinates there are at most two shared roots.
    have hfar : ∀ p, p ≠ a → p ≠ b → (starRoots x Nx p ∩ starRoots y Ny p).card ≤ 2 := by
      intro p hpa hpb
      let r : Fin k → Fin k → ({q : Fin k // q ≠ p} → Fin n) := fun c _ q =>
        if q.1 = c then y.val c else x.val q.1
      refine le_trans (Finset.card_le_card (t := {r a b, r b a}) ?_) Finset.card_le_two
      intro d hd
      obtain ⟨z, hz, w, hw, hzw, rfl⟩ := shared p d hd
      have hzn := star_near hNx hz
      have hwn := star_near hNy hw
      have key : ∀ c e : Fin k, c ≠ e → c ≠ p → e ≠ p → x.val c ≠ z.val c →
          y.val e ≠ w.val e → x.val c ≠ y.val c → drop_pos z p = r c e := by
        intro c e hce hcp hep hzc hwe hc
        funext q
        change z.val q.1 = if q.1 = c then y.val c else x.val q.1
        split_ifs with hq
        · rw [hq, hzw c hcp]
          exact agree_of_changed hwn hwe hce
        · exact agree_of_changed hzn hzc hq
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases changed z w a (hzw a (Ne.symm hpa)) ha with h1 | h1 <;>
        rcases changed z w b (hzw b (Ne.symm hpb)) hb with h3 | h3
      · exact absurd (agree_of_changed hzn h1 (Ne.symm hab)) (Ne.symm h3)
      · exact Or.inl (key a b hab (Ne.symm hpa) (Ne.symm hpb) h1 h3 ha)
      · exact Or.inr (key b a (Ne.symm hab) (Ne.symm hpb) (Ne.symm hpa) h3 h1 hb)
      · exact absurd (agree_of_changed hwn h1 (Ne.symm hab)) (Ne.symm h3)
    -- At one differing coordinate, the shared roots are indexed by moves of the other.
    have hat : ∀ p o : Fin k, p ≠ o → x.val o ≠ y.val o →
        (∀ q, q ≠ p → q ≠ o → x.val q = y.val q) →
        (starRoots x Nx p ∩ starRoots y Ny p).card ≤
          (Nx.filter (fun z => x.val o ≠ z.val o)).card + 1 := by
      intro p o hpo ho hrest
      let r : Fin n → ({q : Fin k // q ≠ p} → Fin n) := fun s q =>
        if q.1 = o then s else x.val q.1
      set S := insert (x.val o) ((Nx.filter (fun z => x.val o ≠ z.val o)).image
        (fun z => z.val o)) with hS
      have hSc : S.card ≤ (Nx.filter (fun z => x.val o ≠ z.val o)).card + 1 :=
        le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_image_le _)
      refine le_trans (Finset.card_le_card (t := S.image r) ?_)
        (le_trans Finset.card_image_le hSc)
      intro d hd
      obtain ⟨z, hz, w, hw, hzw, rfl⟩ := shared p d hd
      have hzn := star_near hNx hz
      have hwn := star_near hNy hw
      refine Finset.mem_image.mpr ⟨z.val o, ?_, ?_⟩
      · by_cases hzo : x.val o = z.val o
        · rw [← hzo, hS]
          exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨z, Finset.mem_filter.mpr ⟨?_, hzo⟩, rfl⟩)
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact absurd rfl hzo
          · exact hz
      · funext q
        change (if q.1 = o then z.val o else x.val q.1) = z.val q.1
        split_ifs with hq
        · rw [hq]
        · by_cases hzo : x.val o = z.val o
          · have hwo : y.val o ≠ w.val o := by
              intro h
              exact ho (hzo.trans ((hzw o (Ne.symm hpo)).trans h.symm))
            rw [hzw q.1 q.2, agree_of_changed hwn hwo hq]
            exact hrest q.1 q.2 hq
          · exact (agree_of_changed hzn hzo hq).symm
    have hpa := hat a b hab hb (fun q h1 h3 => hout q h1 h3)
    have hpb := hat b a (Ne.symm hab) ha (fun q h1 h3 => hout q h3 h1)
    have hsplit : (Nx.filter (fun z => x.val a ≠ z.val a)).card +
        (Nx.filter (fun z => x.val b ≠ z.val b)).card ≤ Nx.card := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      · rw [Finset.disjoint_filter]
        intro z hz h1 h3
        exact h3 (agree_of_changed (le_of_eq (hNx z hz)) h1 (Ne.symm hab)).symm
    have hbmem : b ∈ Finset.univ.erase a :=
      Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hbmem]
    have hrest : ∑ p ∈ (Finset.univ.erase a).erase b,
        (starRoots x Nx p ∩ starRoots y Ny p).card ≤ (k - 2) * 2 := by
      refine le_trans (Finset.sum_le_card_nsmul _ _ 2 (fun p hp => ?_)) ?_
      · obtain ⟨hpb', hp'⟩ := Finset.mem_erase.mp hp
        exact hfar p (Finset.mem_erase.mp hp').1 hpb'
      · rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
    omega
  · have hD3 : 3 ≤ (diff x y).card := by omega
    -- With three or more differences each shared root moves two of them.
    have two : ∀ p, ∀ d ∈ starRoots x Nx p ∩ starRoots y Ny p,
        (diff x y).card = 3 ∧ p ∈ diff x y ∧ ∃ c ∈ (diff x y).erase p,
          d = fun q => if q.1 = c then y.val c else x.val q.1 := by
      intro p d hd
      obtain ⟨z, hz, w, hw, hzw, rfl⟩ := shared p d hd
      have hzn := star_near hNx hz
      have hwn := star_near hNy hw
      have hsub : (diff x y).erase p ⊆ diff x z ∪ diff y w := by
        intro q hq
        obtain ⟨hqp, hqD⟩ := Finset.mem_erase.mp hq
        rcases changed z w q (hzw q hqp) (mem_diff.mp hqD) with h | h
        · exact Finset.mem_union_left _ (mem_diff.mpr h)
        · exact Finset.mem_union_right _ (mem_diff.mpr h)
      have hle : ((diff x y).erase p).card ≤ 2 :=
        le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_union_le _ _) (by omega))
      have hp : p ∈ diff x y := by
        by_contra hp
        rw [Finset.erase_eq_of_notMem hp] at hle
        omega
      have hcard : ((diff x y).erase p).card = 2 := by
        rw [Finset.card_erase_of_mem hp] at hle ⊢
        omega
      have h3 : (diff x y).card = 3 := by
        rw [Finset.card_erase_of_mem hp] at hcard
        omega
      obtain ⟨c, e, hce, hE⟩ := Finset.card_eq_two.mp hcard
      have hcm : c ∈ (diff x y).erase p := by rw [hE]; simp
      have hem : e ∈ (diff x y).erase p := by rw [hE]; simp
      have hcp := (Finset.mem_erase.mp hcm).1
      have hep := (Finset.mem_erase.mp hem).1
      have hc := mem_diff.mp (Finset.mem_erase.mp hcm).2
      have he := mem_diff.mp (Finset.mem_erase.mp hem).2
      have key : ∀ c e : Fin k, c ≠ e → c ≠ p → x.val c ≠ z.val c → y.val e ≠ w.val e →
          drop_pos z p = fun q => if q.1 = c then y.val c else x.val q.1 := by
        intro c e hce hcp hzc hwe
        funext q
        change z.val q.1 = if q.1 = c then y.val c else x.val q.1
        split_ifs with hq
        · rw [hq, hzw c hcp]
          exact agree_of_changed hwn hwe hce
        · exact agree_of_changed hzn hzc hq
      refine ⟨h3, hp, ?_⟩
      rcases changed z w c (hzw c hcp) hc with h1 | h1 <;>
        rcases changed z w e (hzw e hep) he with h4 | h4
      · exact absurd (agree_of_changed hzn h1 (Ne.symm hce)) (Ne.symm h4)
      · exact ⟨c, hcm, key c e hce hcp h1 h4⟩
      · exact ⟨e, hem, key e c (Ne.symm hce) hep h4 h1⟩
      · exact absurd (agree_of_changed hwn h1 (Ne.symm hce)) (Ne.symm h4)
    have hbound : ∀ p, (starRoots x Nx p ∩ starRoots y Ny p).card ≤
        if p ∈ diff x y then (if (diff x y).card = 3 then 2 else 0) else 0 := by
      intro p
      by_cases hemp : starRoots x Nx p ∩ starRoots y Ny p = ∅
      · simp [hemp]
      obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨h3, hp, -⟩ := two p d hd
      rw [ite_eq_left hp, ite_eq_left h3]
      refine le_trans (Finset.card_le_card
        (t := ((diff x y).erase p).image (fun c =>
          fun q : {q : Fin k // q ≠ p} => if q.1 = c then y.val c else x.val q.1)) ?_)
        (le_trans Finset.card_image_le ?_)
      · intro d hd
        obtain ⟨-, -, c, hc, rfl⟩ := two p d hd
        exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
      · rw [Finset.card_erase_of_mem hp, h3]
    refine le_trans (Finset.sum_le_sum (fun p _ => hbound p)) ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
    split_ifs with h3
    · rw [h3]
      omega
    · omega

/-- **Sharp root gap.** -/
theorem sharp_root_gap (S : Finset (ArrVertex n k)) (x y : ArrVertex n k) (h : ℕ)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hna : ¬ arr_adjacent x y)
    (hk : 3 ≤ k) (h2 : 2 ≤ h)
    (hdx : h ≤ (S.filter (fun z => arr_adjacent x z)).card)
    (hdy : h ≤ (S.filter (fun z => arr_adjacent y z)).card) :
    2 * (k + h * (k - 1)) ≤ sum_unique_roots S + (h + 2 * k - 2) := by
  classical
  obtain ⟨Nx, hNxs, hNx⟩ := Finset.exists_subset_card_eq hdx
  obtain ⟨Ny, hNys, hNy⟩ := Finset.exists_subset_card_eq hdy
  have hex : ∀ z ∈ Nx, arr_adjacent x z := fun z hz => (Finset.mem_filter.mp (hNxs hz)).2
  have hay : ∀ z ∈ Ny, arr_adjacent y z := fun z hz => (Finset.mem_filter.mp (hNys hz)).2
  have hsubx : insert x Nx ⊆ S :=
    Finset.insert_subset hx (fun z hz => (Finset.mem_filter.mp (hNxs hz)).1)
  have hsuby : insert y Ny ⊆ S :=
    Finset.insert_subset hy (fun z hz => (Finset.mem_filter.mp (hNys hz)).1)
  have hcoord : ∀ p : Fin k, (starRoots x Nx p).card + (starRoots y Ny p).card ≤
      unique_roots p S + (starRoots x Nx p ∩ starRoots y Ny p).card := by
    intro p
    rw [← Finset.card_union_add_card_inter]
    refine Nat.add_le_add_right (Finset.card_le_card (Finset.union_subset ?_ ?_)) _
    · exact Finset.image_subset_image hsubx
    · exact Finset.image_subset_image hsuby
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun p _ => hcoord p)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_card_starRoots x Nx hex,
    sum_card_starRoots y Ny hay, ← sum_unique_roots_eq_sum, hNx, hNy] at hsum
  have hsh := sum_card_shared x y Nx Ny hex hay hxy hna hk (by omega)
  rw [hNx] at hsh
  omega

/-- The lower bound for `κ^(h)`, `h ≥ 2`, needing only `m ≳ Q`. -/
theorem restricted_nbr_card_ge_sharp {m : ℕ} (j h Q : ℕ) (h2 : 2 ≤ h)
    (hm : 10 * ((j + 3) + (j + 2) * h) ≤ m)
    (hQ : ∀ q : ℕ, 3 * q ^ (j + 2) ≤ 2 ^ (j + 1) * ((j + 3) + (j + 2) * h) ^ (j + 3) → q ≤ Q)
    (hQm : Q * (4 * j + 9) ≤ m * (j + 1))
    (A : Finset (ArrVertex (m + j + 3) (j + 3)))
    (hne : A.Nonempty)
    (hhalf : 2 * A.card ≤ Fintype.card (ArrVertex (m + j + 3) (j + 3)))
    (hdeg : ∀ x ∈ A, h ≤ (A.filter (fun z => arr_adjacent x z)).card)
    (hnc : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ arr_adjacent x y) :
    (m + 1) * ((j + 3) + (j + 2) * h) ≤ (nbr A).card := by
  classical
  set B := (j + 3) + (j + 2) * h with hBdef
  by_contra hcon
  have hlt : (nbr A).card < (m + 1) * B := by omega
  have hF : 10 * (nbr A).card < (m + 1) * m := by
    calc 10 * (nbr A).card < 10 * ((m + 1) * B) := by omega
      _ = (m + 1) * (10 * B) := by ring
      _ ≤ (m + 1) * m := Nat.mul_le_mul_left _ hm
  have hcap := size_cap (m := m) (j + 1) (nbr A).card hF A hhalf le_rfl
  have hRQ : A.card ≤ Q := by
    apply hQ
    have hpow : (nbr A).card ^ (j + 3) ≤ (m + 1) ^ (j + 3) * B ^ (j + 3) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.le_of_lt hlt) _
    have h' : (m + 1) ^ (j + 3) * (3 * A.card ^ (j + 2)) ≤
        (m + 1) ^ (j + 3) * (2 ^ (j + 1) * B ^ (j + 3)) := by
      calc (m + 1) ^ (j + 3) * (3 * A.card ^ (j + 2))
          = 3 * (m + 1) ^ (j + 3) * A.card ^ (j + 2) := by ring
        _ ≤ 2 ^ (j + 1) * (nbr A).card ^ (j + 3) := hcap
        _ ≤ 2 ^ (j + 1) * ((m + 1) ^ (j + 3) * B ^ (j + 3)) := Nat.mul_le_mul_left _ hpow
        _ = (m + 1) ^ (j + 3) * (2 ^ (j + 1) * B ^ (j + 3)) := by ring
    exact Nat.le_of_mul_le_mul_left h' (by positivity)
  have hQm' : Q ≤ m := by
    have : Q * (j + 1) ≤ m * (j + 1) :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) hQm
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have hRm : A.card ≤ m := le_trans hRQ hQm'
  have hUR := sum_unique_roots_le_rk A.card A rfl
  obtain ⟨x, hx, y, hy, hxy, hna⟩ := hnc
  have hgap := sharp_root_gap A x y h hx hy hxy hna (by omega) h2 (hdeg x hx) (hdeg y hy)
  rw [show j + 3 - 1 = j + 2 by omega] at hgap
  have hkU : j + 3 ≤ sum_unique_roots A :=
    le_trans (Nat.le_add_right _ _) (degree_root_bound A x hx)
  have hid := score_identity A rfl (show j + 3 ≤ m + j + 3 by omega)
  rw [show m + j + 3 - (j + 3) = m by omega, ← card_nbr] at hid
  have hsum : (nbr A).card + cross_collisions A + (j + 3) * A.card =
      (m + 1) * sum_unique_roots A := by
    zify [hUR] at hid ⊢
    linear_combination hid
  have hX := collision_volume_bound A hne
  rw [show j + 3 - 1 = j + 2 by omega] at hX
  have hX' : cross_collisions A ≤ A.card * (sum_unique_roots A - (j + 3)) := by
    refine Nat.le_of_mul_le_mul_left (le_trans hX ?_) (show 0 < j + 3 by omega)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  apply hcon
  -- `U ≥ U₀ = B + g` with `g = (j+1)(h-1)`, and `m g ≥ Q (B + g + 1)`.
  obtain ⟨t, ht⟩ : ∃ t, h = t + 2 := ⟨h - 2, by omega⟩
  have hU : B + (j + 1) * (t + 1) ≤ sum_unique_roots A := by
    have e1 : 2 * ((j + 3) + h * (j + 2)) =
        B + (j + 1) * (t + 1) + (h + 2 * (j + 3) - 2) := by
      rw [hBdef, ht, show t + 2 + 2 * (j + 3) - 2 = t + 2 * j + 6 by omega]
      ring
    omega
  have hgQ : Q * (B + (j + 1) * (t + 1) + 1) ≤ m * ((j + 1) * (t + 1)) := by
    have e2 : B + (j + 1) * (t + 1) + 1 ≤ (4 * j + 9) * (t + 1) := by
      rw [hBdef, ht]
      nlinarith [Nat.zero_le (j * t), Nat.zero_le t]
    calc Q * (B + (j + 1) * (t + 1) + 1) ≤ Q * ((4 * j + 9) * (t + 1)) :=
          Nat.mul_le_mul_left _ e2
      _ = (Q * (4 * j + 9)) * (t + 1) := by ring
      _ ≤ (m * (j + 1)) * (t + 1) := Nat.mul_le_mul_right _ hQm
      _ = m * ((j + 1) * (t + 1)) := by ring
  set g := (j + 1) * (t + 1) with hg
  zify [hkU] at hX' hsum hU hRQ hRm hgQ ⊢
  have h1 := mul_le_mul_of_nonneg_left hU
    (show (0 : ℤ) ≤ (m : ℤ) + 1 - (A.card : ℤ) by omega)
  have h3 := mul_le_mul_of_nonneg_right hRQ
    (show (0 : ℤ) ≤ (B : ℤ) + (g : ℤ) by positivity)
  have h4 : (0 : ℤ) ≤ (g : ℤ) := by positivity
  nlinarith

def Ak (k : ℕ) : ℕ := 2 * k + k * (k - 1) * ((k + 1) ^ 2 + 4)

/-- The linear threshold implies the `10 B` size-cap slack. -/
lemma ten_mul_le_of_linear {m j h : ℕ}
    (hm : (3 * (j + 3) - 2) * Ak (j + 3) * ((j + 3) + (j + 2) * h) ≤
      2 * (j + 1) * m) :
    10 * ((j + 3) + (j + 2) * h) ≤ m := by
  set B := (j + 3) + (j + 2) * h with hBdef
  have hk : 3 * (j + 3) - 2 = 3 * j + 7 := by omega
  rw [hk] at hm
  have hcoef : 20 * (j + 1) ≤ (3 * j + 7) * Ak (j + 3) := by
    have hA : 4 * ((j + 3) * (j + 2)) ≤ Ak (j + 3) := by
      unfold Ak
      rw [show j + 3 - 1 = j + 2 by omega]
      have hle4 : 4 ≤ (j + 3 + 1) ^ 2 + 4 := by
        have : 0 ≤ (j + 3 + 1) ^ 2 := Nat.zero_le _
        omega
      calc 4 * ((j + 3) * (j + 2)) = (j + 3) * (j + 2) * 4 := by ring
        _ ≤ (j + 3) * (j + 2) * ((j + 3 + 1) ^ 2 + 4) :=
              Nat.mul_le_mul_left _ hle4
        _ ≤ 2 * (j + 3) + (j + 3) * (j + 2) * ((j + 3 + 1) ^ 2 + 4) :=
              Nat.le_add_left _ _
    have hle : j + 1 ≤ (j + 3) * (j + 2) := by nlinarith
    calc 20 * (j + 1) = 5 * (4 * (j + 1)) := by ring
      _ ≤ 5 * (4 * ((j + 3) * (j + 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
      _ ≤ 5 * Ak (j + 3) := Nat.mul_le_mul_left _ hA
      _ ≤ (3 * j + 7) * Ak (j + 3) := Nat.mul_le_mul_right _ (by omega)
  have h1 : 20 * (j + 1) * B ≤ 2 * (j + 1) * m := by
    calc 20 * (j + 1) * B = (20 * (j + 1)) * B := by ring
      _ ≤ ((3 * j + 7) * Ak (j + 3)) * B := Nat.mul_le_mul_right _ hcoef
      _ = (3 * j + 7) * Ak (j + 3) * B := by ring
      _ ≤ 2 * (j + 1) * m := hm
  have hj : 0 < j + 1 := by omega
  have h1' : (j + 1) * (20 * B) ≤ (j + 1) * (2 * m) := by
    calc (j + 1) * (20 * B) = 20 * (j + 1) * B := by ring
      _ ≤ 2 * (j + 1) * m := h1
      _ = (j + 1) * (2 * m) := by ring
  have h2 : 20 * B ≤ 2 * m := Nat.le_of_mul_le_mul_left h1' hj
  omega

set_option maxHeartbeats 800000 in
theorem restricted_nbr_card_ge_linear {m : ℕ} (j h : ℕ) (h2 : 2 ≤ h)
    (hm : (3 * (j + 3) - 2) * Ak (j + 3) * ((j + 3) + (j + 2) * h) ≤
      2 * (j + 1) * m)
    (A : Finset (ArrVertex (m + j + 3) (j + 3)))
    (hne : A.Nonempty)
    (hhalf : 2 * A.card ≤ Fintype.card (ArrVertex (m + j + 3) (j + 3)))
    (hdeg : ∀ x ∈ A, h ≤ (A.filter (fun z => arr_adjacent x z)).card)
    (hnc : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ arr_adjacent x y) :
    (m + 1) * ((j + 3) + (j + 2) * h) ≤ (nbr A).card := by
  classical
  set B := (j + 3) + (j + 2) * h with hBdef
  by_contra hcon
  have hlt : (nbr A).card < (m + 1) * B := by omega
  have hm10 : 10 * B ≤ m := by
    rw [hBdef]
    exact ten_mul_le_of_linear hm
  have hk : 3 * (j + 3) - 2 = 3 * j + 7 := by omega
  rw [hk] at hm
  have hF : 10 * (nbr A).card < (m + 1) * m := by
    calc 10 * (nbr A).card < 10 * ((m + 1) * B) := by omega
      _ = (m + 1) * (10 * B) := by ring
      _ ≤ (m + 1) * m := Nat.mul_le_mul_left _ hm10
  have hcap := size_cap (m := m) (j + 1) (nbr A).card hF A hhalf le_rfl
  have hR2 : A.card < B ^ 2 := by
    have hpow : (nbr A).card ^ (j + 3) < ((m + 1) * B) ^ (j + 3) :=
      Nat.pow_lt_pow_left hlt (by omega)
    have hmain : 3 * A.card ^ (j + 2) < 2 ^ (j + 1) * B ^ (j + 3) := by
      have hstrict : (m + 1) ^ (j + 3) * (3 * A.card ^ (j + 2)) <
          (m + 1) ^ (j + 3) * (2 ^ (j + 1) * B ^ (j + 3)) := by
        calc (m + 1) ^ (j + 3) * (3 * A.card ^ (j + 2))
            = 3 * (m + 1) ^ (j + 3) * A.card ^ (j + 2) := by ring
          _ ≤ 2 ^ (j + 1) * (nbr A).card ^ (j + 3) := hcap
          _ < 2 ^ (j + 1) * ((m + 1) * B) ^ (j + 3) :=
                Nat.mul_lt_mul_of_pos_left hpow (by positivity)
          _ = (m + 1) ^ (j + 3) * (2 ^ (j + 1) * B ^ (j + 3)) := by
                rw [mul_pow]; ring
      exact Nat.lt_of_mul_lt_mul_left hstrict
    have hB2 : 2 ^ (j + 1) * B ^ (j + 3) ≤ (B ^ 2) ^ (j + 2) := by
      have hB' : 2 ≤ B := by omega
      calc 2 ^ (j + 1) * B ^ (j + 3) ≤ B ^ (j + 1) * B ^ (j + 3) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB' _)
        _ = B ^ (j + 1 + (j + 3)) := (pow_add _ _ _).symm
        _ = B ^ (2 * (j + 2)) := by ring_nf
        _ = (B ^ 2) ^ (j + 2) := by rw [pow_mul]
    by_contra hge
    have hle : (B ^ 2) ^ (j + 2) ≤ A.card ^ (j + 2) :=
      Nat.pow_le_pow_left (by omega) _
    have hbad : 3 * A.card ^ (j + 2) < A.card ^ (j + 2) :=
      lt_of_lt_of_le (lt_of_lt_of_le hmain hB2) hle
    have hpos : 0 < A.card ^ (j + 2) := by
      have : 0 < A.card := Finset.card_pos.mpr hne
      positivity
    omega
  have hUR := sum_unique_roots_le_rk A.card A rfl
  obtain ⟨x, hx, y, hy, hxy, hna⟩ := hnc
  have hgap :=
    sharp_root_gap A x y h hx hy hxy hna (by omega) h2 (hdeg x hx) (hdeg y hy)
  rw [show j + 3 - 1 = j + 2 by omega] at hgap
  have hkU : j + 3 ≤ sum_unique_roots A :=
    le_trans (Nat.le_add_right _ _) (degree_root_bound A x hx)
  have hid := score_identity A rfl (show j + 3 ≤ m + j + 3 by omega)
  rw [show m + j + 3 - (j + 3) = m by omega, ← card_nbr] at hid
  have hsum : (nbr A).card + cross_collisions A + (j + 3) * A.card =
      (m + 1) * sum_unique_roots A := by
    zify [hUR] at hid ⊢
    linear_combination hid
  have hXE : cross_collisions A ≤ (j + 2) * (nbr A).card := by
    calc cross_collisions A = ∑ w, (mult A w - 1) := cross_collisions_eq_sum A
      _ ≤ ∑ w, (j + 2) * (if 1 ≤ mult A w then 1 else 0) := by
            apply Finset.sum_le_sum
            intro w _
            by_cases hw : 1 ≤ mult A w
            · have := mult_le_coords A w
              simp [hw]
              omega
            · have h0 : mult A w = 0 := by omega
              simp [h0]
      _ = (j + 2) * ∑ w, (if 1 ≤ mult A w then 1 else 0) := by
            rw [Finset.mul_sum]
      _ = (j + 2) * external_neighbors A := by
            rw [external_neighbors_eq_sum_ind]
      _ = (j + 2) * (nbr A).card := by rw [card_nbr]
  obtain ⟨t, ht⟩ : ∃ t, h = t + 2 := ⟨h - 2, by omega⟩
  have hU : B + (j + 1) * (t + 1) ≤ sum_unique_roots A := by
    have e1 : 2 * ((j + 3) + h * (j + 2)) =
        B + (j + 1) * (t + 1) + (h + 2 * (j + 3) - 2) := by
      rw [hBdef, ht, show t + 2 + 2 * (j + 3) - 2 = t + 2 * j + 6 by omega]
      ring
    omega
  have hkB : (j + 3) * B ≤ m := by
    have hcoef2 : 2 * (j + 1) * (j + 3) ≤ (3 * j + 7) * Ak (j + 3) := by
      have hA : 4 * ((j + 3) * (j + 2)) ≤ Ak (j + 3) := by
        unfold Ak
        rw [show j + 3 - 1 = j + 2 by omega]
        have hle4 : 4 ≤ (j + 3 + 1) ^ 2 + 4 := by
          have : 0 ≤ (j + 3 + 1) ^ 2 := Nat.zero_le _
          omega
        calc 4 * ((j + 3) * (j + 2)) = (j + 3) * (j + 2) * 4 := by ring
          _ ≤ (j + 3) * (j + 2) * ((j + 3 + 1) ^ 2 + 4) :=
                Nat.mul_le_mul_left _ hle4
          _ ≤ 2 * (j + 3) + (j + 3) * (j + 2) * ((j + 3 + 1) ^ 2 + 4) :=
                Nat.le_add_left _ _
      have hle2 : (j + 1) * (j + 3) ≤ (j + 3) * (j + 2) := by nlinarith
      calc 2 * (j + 1) * (j + 3) = 2 * ((j + 1) * (j + 3)) := by ring
        _ ≤ 20 * ((j + 1) * (j + 3)) := Nat.mul_le_mul_right _ (by omega)
        _ = 5 * (4 * ((j + 1) * (j + 3))) := by ring
        _ ≤ 5 * (4 * ((j + 3) * (j + 2))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle2)
        _ ≤ 5 * Ak (j + 3) := Nat.mul_le_mul_left _ hA
        _ ≤ (3 * j + 7) * Ak (j + 3) := Nat.mul_le_mul_right _ (by omega)
    have h1 : 2 * (j + 1) * (j + 3) * B ≤ 2 * (j + 1) * m := by
      calc 2 * (j + 1) * (j + 3) * B = (2 * (j + 1) * (j + 3)) * B := by ring
        _ ≤ ((3 * j + 7) * Ak (j + 3)) * B := Nat.mul_le_mul_right _ hcoef2
        _ = (3 * j + 7) * Ak (j + 3) * B := by ring
        _ ≤ 2 * (j + 1) * m := hm
    have hj : 0 < j + 1 := by omega
    have h1' : (j + 1) * (2 * (j + 3) * B) ≤ (j + 1) * (2 * m) := by
      calc (j + 1) * (2 * (j + 3) * B) = 2 * (j + 1) * (j + 3) * B := by ring
        _ ≤ 2 * (j + 1) * m := h1
        _ = (j + 1) * (2 * m) := by ring
    have h2 : 2 * (j + 3) * B ≤ 2 * m := Nat.le_of_mul_le_mul_left h1' hj
    have h3 : 2 * ((j + 3) * B) ≤ 2 * m := by
      rw [show 2 * ((j + 3) * B) = 2 * (j + 3) * B by ring]
      exact h2
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hUle : sum_unique_roots A < (j + 4) * B := by
    have hm1 : 0 < m + 1 := by omega
    have hstep : (nbr A).card + cross_collisions A + (j + 3) * A.card <
        (j + 3) * ((m + 1) * B) + (j + 3) * B ^ 2 := by
      have hEX : (nbr A).card + cross_collisions A ≤ (j + 3) * (nbr A).card := by
        nlinarith [hXE]
      have hE' : (j + 3) * (nbr A).card < (j + 3) * ((m + 1) * B) :=
        Nat.mul_lt_mul_of_pos_left hlt (by omega)
      have hR' : (j + 3) * A.card < (j + 3) * B ^ 2 :=
        Nat.mul_lt_mul_of_pos_left hR2 (by omega)
      calc (nbr A).card + cross_collisions A + (j + 3) * A.card
          ≤ (j + 3) * (nbr A).card + (j + 3) * A.card := by omega
        _ < (j + 3) * ((m + 1) * B) + (j + 3) * B ^ 2 :=
              Nat.add_lt_add hE' hR'
    have hfinal : (j + 3) * ((m + 1) * B) + (j + 3) * B ^ 2 ≤
        (j + 4) * ((m + 1) * B) := by
      have h1 : (j + 3) * B ^ 2 ≤ (m + 1) * B := by
        calc (j + 3) * B ^ 2 = ((j + 3) * B) * B := by ring
          _ ≤ m * B := Nat.mul_le_mul_right B hkB
          _ ≤ (m + 1) * B := Nat.mul_le_mul_right B (by omega)
      calc (j + 3) * ((m + 1) * B) + (j + 3) * B ^ 2
          ≤ (j + 3) * ((m + 1) * B) + (m + 1) * B := Nat.add_le_add_left h1 _
        _ = (j + 4) * ((m + 1) * B) := by ring
    have hchain : (m + 1) * sum_unique_roots A < (m + 1) * ((j + 4) * B) := by
      calc (m + 1) * sum_unique_roots A
          = (nbr A).card + cross_collisions A + (j + 3) * A.card := hsum.symm
        _ < (j + 3) * ((m + 1) * B) + (j + 3) * B ^ 2 := hstep
        _ ≤ (j + 4) * ((m + 1) * B) := hfinal
        _ = (m + 1) * ((j + 4) * B) := by ring
    by_contra hle
    have hle' : (m + 1) * ((j + 4) * B) ≤ (m + 1) * sum_unique_roots A :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hDelta : sum_unique_roots A - sigma (j + 3) A.card < (j + 4) * B :=
    lt_of_le_of_lt (Nat.sub_le _ _) hUle
  have h2X := two_mul_cross_collisions_le_deficit A
  have hcoll : 2 * cross_collisions A + 2 * (j + 3) * A.card <
      Ak (j + 3) * B ^ 2 := by
    have hR4 : 4 * A.card < 4 * B ^ 2 :=
      Nat.mul_lt_mul_of_pos_left hR2 (by omega)
    have hD2 : (sum_unique_roots A - sigma (j + 3) A.card) ^ 2 <
        ((j + 4) * B) ^ 2 :=
      Nat.pow_lt_pow_left hDelta (by omega)
    have h4D : 4 * A.card + (sum_unique_roots A - sigma (j + 3) A.card) ^ 2 <
        4 * B ^ 2 + ((j + 4) * B) ^ 2 := Nat.add_lt_add hR4 hD2
    have h4D' : 4 * B ^ 2 + ((j + 4) * B) ^ 2 = ((j + 4) ^ 2 + 4) * B ^ 2 := by
      ring
    have hsub : (j + 3) * (j + 3) - (j + 3) = (j + 3) * (j + 2) := by
      have h := Nat.mul_sub_left_distrib (j + 3) (j + 3) 1
      rw [Nat.mul_one, show j + 3 - 1 = j + 2 by omega] at h
      exact h.symm
    have h2 : 2 * cross_collisions A <
        (j + 3) * (j + 2) * (((j + 4) ^ 2 + 4) * B ^ 2) := by
      calc 2 * cross_collisions A
          ≤ (j + 3) * (j + 2) *
              (4 * A.card + (sum_unique_roots A - sigma (j + 3) A.card) ^ 2) := by
            rw [hsub] at h2X
            exact h2X
        _ < (j + 3) * (j + 2) * (4 * B ^ 2 + ((j + 4) * B) ^ 2) :=
              Nat.mul_lt_mul_of_pos_left h4D (by positivity)
        _ = (j + 3) * (j + 2) * (((j + 4) ^ 2 + 4) * B ^ 2) := by rw [h4D']
    have h3 : 2 * (j + 3) * A.card < 2 * (j + 3) * B ^ 2 := by
      have := Nat.mul_lt_mul_of_pos_left hR2
        (show 0 < 2 * (j + 3) by omega)
      calc 2 * (j + 3) * A.card = (2 * (j + 3)) * A.card := by ring
        _ < (2 * (j + 3)) * B ^ 2 := this
        _ = 2 * (j + 3) * B ^ 2 := by ring
    calc 2 * cross_collisions A + 2 * (j + 3) * A.card
        < (j + 3) * (j + 2) * (((j + 4) ^ 2 + 4) * B ^ 2) +
            2 * (j + 3) * B ^ 2 := Nat.add_lt_add h2 h3
      _ = Ak (j + 3) * B ^ 2 := by
            unfold Ak
            rw [show j + 3 - 1 = j + 2 by omega]
            ring
  set g := (j + 1) * (t + 1) with hg
  have hAk2 : Ak (j + 3) * B ^ 2 ≤ 2 * (m + 1) * g := by
    have hBle : B ≤ (3 * j + 7) * (t + 1) := by
      have hBval : B = (j + 2) * t + (3 * j + 7) := by rw [hBdef, ht]; ring
      have hRval : (3 * j + 7) * (t + 1) = (3 * j + 7) * t + (3 * j + 7) := by
        ring
      rw [hBval, hRval]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right t (by omega)) _
    calc Ak (j + 3) * B ^ 2 = (Ak (j + 3) * B) * B := by ring
      _ ≤ (Ak (j + 3) * B) * ((3 * j + 7) * (t + 1)) :=
            Nat.mul_le_mul_left _ hBle
      _ = ((3 * j + 7) * Ak (j + 3) * B) * (t + 1) := by ring
      _ ≤ (2 * (j + 1) * m) * (t + 1) := Nat.mul_le_mul_right _ hm
      _ = 2 * m * g := by rw [hg]; ring
      _ ≤ 2 * (m + 1) * g := Nat.mul_le_mul_right g (by omega)
  have hcoll' : 2 * (cross_collisions A + (j + 3) * A.card) <
      2 * ((m + 1) * g) := by
    calc 2 * (cross_collisions A + (j + 3) * A.card)
        = 2 * cross_collisions A + 2 * (j + 3) * A.card := by ring
      _ < Ak (j + 3) * B ^ 2 := hcoll
      _ ≤ 2 * (m + 1) * g := hAk2
      _ = 2 * ((m + 1) * g) := by ring
  have hkrx : (j + 3) * A.card + cross_collisions A < (m + 1) * g := by
    by_contra hle
    have hle' : 2 * ((m + 1) * g) ≤
        2 * ((j + 3) * A.card + cross_collisions A) :=
      Nat.mul_le_mul_left 2 (by omega)
    omega
  have hbig : (m + 1) * (B + g) ≤ (m + 1) * sum_unique_roots A :=
    Nat.mul_le_mul_left _ hU
  have hgb : (m + 1) * g ≤ (m + 1) * (B + g) :=
    Nat.mul_le_mul_left _ (by omega)
  have hsum2 : (nbr A).card =
      (m + 1) * sum_unique_roots A -
        ((j + 3) * A.card + cross_collisions A) := by omega
  have hfin : (m + 1) * B < (nbr A).card := by
    have h1 : (m + 1) * B = (m + 1) * (B + g) - (m + 1) * g := by
      rw [← Nat.mul_sub_left_distrib]
      congr 1
      omega
    omega
  omega

end Arrangement.LinearSlack

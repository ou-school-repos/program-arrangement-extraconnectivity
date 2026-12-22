import Arrangement.KUniformSection4Core

namespace Arrangement

open Finset Classical

noncomputable section

/-- General cardinal comparison for images of two maps that induce the same
equivalence relation on a finite set. -/
lemma card_image_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ] [Nonempty β] [Nonempty γ]
    (S : Finset α) {f : α → β} {g : α → γ}
    (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g x = g y) :
    (S.image f).card = (S.image g).card := by
  classical
  let T : Finset β := S.image f
  let U : Finset γ := S.image g
  let φ : β → γ := fun b =>
    if hb : b ∈ T then
      g (Classical.choose (Finset.mem_image.mp hb))
    else Classical.arbitrary γ
  let ψ : γ → β := fun c =>
    if hc : c ∈ U then
      f (Classical.choose (Finset.mem_image.mp hc))
    else Classical.arbitrary β
  have hmemφ : ∀ b ∈ T, φ b ∈ U := by
    intro b hb
    have hchoose := Classical.choose_spec (Finset.mem_image.mp hb)
    have hb_eq : f (Classical.choose (Finset.mem_image.mp hb)) = b := hchoose.2
    dsimp [φ]
    rw [dite_eq_left hb]
    apply Finset.mem_image.mpr
    refine ⟨Classical.choose (Finset.mem_image.mp hb), hchoose.1, ?_⟩
    rfl
  have hinjφ : Set.InjOn φ (T : Set β) := by
    intro b1 hb1 b2 hb2 heq
    have hc1 := Classical.choose_spec (Finset.mem_image.mp (by simpa using hb1 : b1 ∈ T))
    have hc2 := Classical.choose_spec (Finset.mem_image.mp (by simpa using hb2 : b2 ∈ T))
    have hb1' : b1 ∈ T := by simpa using hb1
    have hb2' : b2 ∈ T := by simpa using hb2
    have h1 : φ b1 = g (Classical.choose (Finset.mem_image.mp hb1')) := by
      dsimp [φ]; rw [dite_eq_left hb1']
    have h2 : φ b2 = g (Classical.choose (Finset.mem_image.mp hb2')) := by
      dsimp [φ]; rw [dite_eq_left hb2']
    have heq' : g (Classical.choose (Finset.mem_image.mp hb1)) =
        g (Classical.choose (Finset.mem_image.mp hb2)) := by
      rw [← h1, ← h2]; exact heq
    have hfpre := (h _ hc1.1 _ hc2.1).mpr heq'
    calc b1 = f (Classical.choose (Finset.mem_image.mp hb1)) := hc1.2.symm
      _ = f (Classical.choose (Finset.mem_image.mp hb2)) := hfpre
      _ = b2 := hc2.2
  have hmemψ : ∀ c ∈ U, ψ c ∈ T := by
    intro c hc
    have hchoose := Classical.choose_spec (Finset.mem_image.mp hc)
    dsimp [ψ]
    rw [dite_eq_left hc]
    exact Finset.mem_image.mpr ⟨Classical.choose (Finset.mem_image.mp hc), hchoose.1, rfl⟩
  have hinjψ : Set.InjOn ψ (U : Set γ) := by
    intro c1 hc1 c2 hc2 heq
    have hc1spec := Classical.choose_spec (Finset.mem_image.mp hc1)
    have hc2spec := Classical.choose_spec (Finset.mem_image.mp hc2)
    have hc1' : c1 ∈ U := by simpa using hc1
    have hc2' : c2 ∈ U := by simpa using hc2
    have h1 : ψ c1 = f (Classical.choose (Finset.mem_image.mp hc1')) := by
      dsimp [ψ]; rw [dite_eq_left hc1']
    have h2 : ψ c2 = f (Classical.choose (Finset.mem_image.mp hc2')) := by
      dsimp [ψ]; rw [dite_eq_left hc2']
    have heq' : f (Classical.choose (Finset.mem_image.mp hc1)) =
        f (Classical.choose (Finset.mem_image.mp hc2)) := by
      rw [← h1, ← h2]; exact heq
    have hgpre := (h _ hc1spec.1 _ hc2spec.1).mp heq'
    calc c1 = g (Classical.choose (Finset.mem_image.mp hc1)) := hc1spec.2.symm
      _ = g (Classical.choose (Finset.mem_image.mp hc2)) := hgpre
      _ = c2 := hc2spec.2
  have hle1 : T.card ≤ U.card :=
    Finset.card_le_card_of_injOn φ
      (fun b hb => hmemφ b hb) (fun b1 hb1 b2 hb2 h => hinjφ hb1 hb2 h)
  have hle2 : U.card ≤ T.card :=
    Finset.card_le_card_of_injOn ψ
      (fun c hc => hmemψ c hc) (fun c1 hc1 c2 hc2 h => hinjψ hc1 hc2 h)
  exact le_antisymm hle1 hle2


/-! ## Shifting one coordinate into a fresh symbol block -/

/-- The underlying coordinate function of a one-coordinate shift. -/
def shiftFn {d B : ℕ} (c : Fin d) (v : ArrVertex (2 * B) d)
    (hv : ∀ i, (v.1 i).val < B) : Fin d → Fin (2 * B) :=
  fun i => if i = c then
      ⟨(v.1 i).val + B, by have := hv i; omega⟩
    else v.1 i

lemma shiftFn_injective {d B : ℕ} (c : Fin d) (v : ArrVertex (2 * B) d)
    (hv : ∀ i, (v.1 i).val < B) : Function.Injective (shiftFn c v hv) := by
  intro i j hij
  by_cases hic : i = c <;> by_cases hjc : j = c
  · subst i; subst j; rfl
  · subst i
    exfalso
    have hltc : (v.1 c).val < B := hv c
    have hltj : (v.1 j).val < B := hv j
    simp only [shiftFn, hjc, ↓reduceIte] at hij
    have hval := congrArg Fin.val hij
    simp only [Fin.val_mk] at hval
    omega
  · subst j
    exfalso
    have hlti : (v.1 i).val < B := hv i
    have hltc : (v.1 c).val < B := hv c
    simp only [shiftFn, hic, ↓reduceIte] at hij
    have hval := congrArg Fin.val hij
    simp only [Fin.val_mk] at hval
    omega
  · simp only [shiftFn, ite_eq_right hic, ite_eq_right hjc] at hij
    exact v.2 hij

/-- Shift the symbol in coordinate `c` into the upper half `[B, 2B)` whenever all
symbols of the word lie in the lower half `[0, B)`. -/
def shiftWord {d B : ℕ} (c : Fin d) (v : ArrVertex (2 * B) d) : ArrVertex (2 * B) d :=
  if hv : ∀ i, (v.1 i).val < B then
    ⟨shiftFn c v hv, shiftFn_injective c v hv⟩
  else v

lemma shiftWord_apply_of_lt {d B : ℕ} (c : Fin d) (v : ArrVertex (2 * B) d)
    (hv : ∀ i, (v.1 i).val < B) (i : Fin d) :
    ((shiftWord c v).1 i).val = if i = c then (v.1 i).val + B else (v.1 i).val := by
  have hword : shiftWord c v = ⟨shiftFn c v hv, shiftFn_injective c v hv⟩ := by
    unfold shiftWord
    exact dite_eq_left hv
  have hfun := congrFun (congrArg Subtype.val hword) i
  rw [hfun]
  unfold shiftFn
  by_cases hic : i = c <;> simp [hic]

lemma shiftWord_injective_on {d B : ℕ} (c : Fin d) (Q : Finset (ArrVertex (2 * B) d))
    (hlt : ∀ v ∈ Q, ∀ i, (v.1 i).val < B) :
    Set.InjOn (fun v => shiftWord c v) (Q : Set (ArrVertex (2 * B) d)) := by
  intro v hv w hw heq
  apply Subtype.ext
  funext i
  have hv' := hlt v hv
  have hw' := hlt w hw
  have hi := congrFun (congrArg Subtype.val heq) i
  have hvval := shiftWord_apply_of_lt c v hv' i
  have hwval := shiftWord_apply_of_lt c w hw' i
  -- compare values at coordinate `i`
  by_cases hic : i = c
  · subst hic
    rw [ite_eq_left rfl] at hvval hwval
    have hvals := congrArg Fin.val hi
    simp only [hvval, hwval] at hvals
    apply Fin.ext
    omega
  · rw [ite_eq_right hic] at hvval hwval
    have hvals := congrArg Fin.val hi
    simp only [hvval, hwval] at hvals
    exact Fin.ext hvals

lemma drop_shift_eq_of_lt {d B : ℕ} (c : Fin d) (v : ArrVertex (2 * B) d)
    (hv : ∀ i, (v.1 i).val < B) (p : Fin d) (hpc : p = c) :
    drop_pos (shiftWord c v) p = drop_pos v p := by
  subst p
  funext i
  apply Fin.ext
  simp only [drop_pos]
  have hne : i.1 ≠ c := i.2
  have := shiftWord_apply_of_lt c v hv i.1
  rw [ite_eq_right hne] at this
  exact this

lemma drop_shift_iff_of_lt {d B : ℕ} (c : Fin d) (v w : ArrVertex (2 * B) d)
    (hv : ∀ i, (v.1 i).val < B) (hw : ∀ i, (w.1 i).val < B) (p : Fin d) :
    drop_pos (shiftWord c v) p = drop_pos (shiftWord c w) p ↔
      drop_pos v p = drop_pos w p := by
  have hv_i := fun i => shiftWord_apply_of_lt c v hv i
  have hw_i := fun i => shiftWord_apply_of_lt c w hw i
  constructor
  · intro h
    funext i
    apply Fin.ext
    change (v.1 i.1).val = (w.1 i.1).val
    have hi_raw : (shiftWord c v).1 i.1 = (shiftWord c w).1 i.1 := by
      simpa [drop_pos] using congrFun h i
    have hi := congrArg Fin.val hi_raw
    rw [hv_i i.1, hw_i i.1] at hi
    by_cases hic : i.1 = c
    · rw [hic] at hi ⊢
      simp at hi
      omega
    · simp [hic] at hi
      omega
  · intro h
    funext i
    apply Fin.ext
    change ((shiftWord c v).1 i.1).val = ((shiftWord c w).1 i.1).val
    have hi := congrArg Fin.val (congrFun h i)
    simp only [drop_pos] at hi
    rw [hv_i i.1, hw_i i.1]
    by_cases hic : i.1 = c
    · simp [hic] at hi ⊢
      omega
    · simp [hic] at hi ⊢
      exact hi

lemma unique_roots_shift_le {d B : ℕ} (c : Fin d) (Q : Finset (ArrVertex (2 * B) d))
    (hB : 0 < B) (hlt : ∀ v ∈ Q, ∀ i, (v.1 i).val < B) (p : Fin d) :
    unique_roots p (Q.image (shiftWord c)) ≤ unique_roots p Q := by
  classical
  haveI : Nonempty (Fin (2 * B)) := ⟨⟨0, by omega⟩⟩
  haveI : Nonempty ({x : Fin d // x ≠ p} → Fin (2 * B)) :=
    ⟨fun _ => ⟨0, by omega⟩⟩
  unfold unique_roots
  rw [Finset.image_image]
  have hcard := card_image_eq_of_iff Q
    (f := fun v => drop_pos (shiftWord c v) p)
    (g := fun v => drop_pos v p)
    (by
      intro v hv w hw
      exact drop_shift_iff_of_lt c v w (hlt v hv) (hlt w hw) p)
  simpa [Function.comp_def] using hcard.le

lemma unique_roots_shift_eq_of_eq {d B : ℕ} (c : Fin d) (Q : Finset (ArrVertex (2 * B) d))
    (hB : 0 < B) (hlt : ∀ v ∈ Q, ∀ i, (v.1 i).val < B) (p : Fin d) (hpc : p = c) :
    unique_roots p (Q.image (shiftWord c)) = unique_roots p Q := by
  classical
  haveI : Nonempty (Fin (2 * B)) := ⟨⟨0, by omega⟩⟩
  haveI : Nonempty ({x : Fin d // x ≠ p} → Fin (2 * B)) :=
    ⟨fun _ => ⟨0, by omega⟩⟩
  unfold unique_roots
  rw [Finset.image_image]
  have hcard := card_image_eq_of_iff Q
    (f := fun v => drop_pos (shiftWord c v) p)
    (g := fun v => drop_pos v p)
    (by
      intro v hv w hw
      have hv' := drop_shift_eq_of_lt c v (hlt v hv) p hpc
      have hw' := drop_shift_eq_of_lt c w (hlt w hw) p hpc
      rw [hv', hw'])
  simpa [Function.comp_def] using hcard

/-- **Lemma 1 (gain) for the true projection sum `σ`.**  For `1 ≤ a' ≤ a` and
`d ≥ 1`,
`σ_d(a) + σ_d(a') - σ_d(a+a') ≥ σ_d(a') / d`. -/
theorem sigma_gain {d a a' : ℕ} (hd : 1 ≤ d) (ha' : 1 ≤ a') (ha : a' ≤ a) :
    sigma d a' + d * sigma d (a + a') ≤ d * (sigma d a + sigma d a') := by
  classical
  have hapos : 1 ≤ a := le_trans ha' ha
  set B : ℕ := d * a with hBdef
  have hB : 0 < B := Nat.mul_pos (by omega) (by omega)
  let n : ℕ := 2 * B
  have hnA : d * a ≤ n := by dsimp [n]; omega
  obtain ⟨Q, hcard, hdef, hmono, hbd, -⟩ :=
    Fam_all (n := n) hapos d hd hnA
  have hsig_eq : ∀ x, x ≤ a → sum_unique_roots (Q x) = sigma d x := by
    intro x hx
    have hdx : Claims.PaperLevel.defect (Q x) = cube d x := hdef x hx
    have hcx : (Q x).card = x := hcard x hx
    unfold Claims.PaperLevel.defect at hdx
    rw [hcx] at hdx
    unfold cube at hdx
    have hle := sigma_le_mul d x
    have hUle := sum_unique_roots_le_card_mul (Q x)
    rw [hcx] at hUle
    have hcomm : x * d = d * x := Nat.mul_comm x d
    omega
  -- choose the coordinate maximizing the projection of `Q a'`
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c, -, hcmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun p => unique_roots p (Q a')) (Finset.univ_nonempty)
  have hcsum : sigma d a' ≤ d * unique_roots c (Q a') := by
    rw [← hsig_eq a' ha]
    calc sum_unique_roots (Q a')
        = ∑ p : Fin d, unique_roots p (Q a') := sum_unique_roots_eq_sum _
      _ ≤ ∑ _p : Fin d, unique_roots c (Q a') :=
          Finset.sum_le_sum (fun p _ => hcmax p (Finset.mem_univ _))
      _ = d * unique_roots c (Q a') := by simp
  -- shifted copy
  let Qs : Finset (ArrVertex n d) := (Q a').image (shiftWord c)
  have hQs_card : Qs.card = a' := by
    dsimp [Qs]
    rw [Finset.card_image_of_injOn
      (shiftWord_injective_on c (Q a') (fun v hv i => hbd a' ha v hv i))]
    exact hcard a' ha
  let Qa : Finset (ArrVertex n d) := Q a
  let U : Finset (ArrVertex n d) := Qa ∪ Qs
  have hdisj : Disjoint Qa Qs := by
    rw [Finset.disjoint_left]
    intro x hxQa hxQs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hxQs
    have hwlt : ∀ i, (w.1 i).val < B := fun i => hbd a' ha w hw i
    have hxlt : ((shiftWord c w).1 c).val < B := hbd a le_rfl (shiftWord c w) hxQa c
    have hsw : ((shiftWord c w).1 c).val = (w.1 c).val + B := by
      have := shiftWord_apply_of_lt c w hwlt c
      rw [ite_eq_left rfl] at this
      exact this
    omega
  have hUcard : U.card = a + a' := by
    dsimp [U, Qa]
    rw [Finset.card_union_of_disjoint hdisj, hcard a le_rfl, hQs_card]
  -- upper bound on the root sum of `U`
  have hUle : sum_unique_roots U ≤ sigma d a + (sigma d a' - unique_roots c (Q a')) := by
    have hterm : ∀ p : Fin d, unique_roots p U ≤
        (if p = c then unique_roots c (Q a)
          else unique_roots p (Q a) + unique_roots p (Q a')) := by
      intro p
      by_cases hpc : p = c
      · rw [ite_eq_left hpc]
        -- projection along `c` is contained in that of `Q a`
        unfold unique_roots
        have hQa_eq : (U.image (fun v => drop_pos v p)) =
            (Q a).image (fun v => drop_pos v p) := by
          dsimp [U]
          rw [Finset.image_union]
          have hQs_sub : (Qs.image (fun v => drop_pos v p)) ⊆
              (Q a).image (fun v => drop_pos v p) := by
            intro r hr
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
            have hdrop := drop_shift_eq_of_lt c w (fun i => hbd a' ha w hw i) p hpc
            rw [hdrop]
            exact Finset.mem_image.mpr ⟨w, hmono a' a ha le_rfl hw, rfl⟩
          rw [Finset.union_eq_left.mpr hQs_sub]
        rw [hQa_eq, hpc]
      · rw [ite_eq_right hpc]
        unfold unique_roots
        dsimp [U, Qs, Qa]
        rw [Finset.image_union]
        have hshiftle := unique_roots_shift_le c (Q a') hB
          (fun v hv i => hbd a' ha v hv i) p
        unfold unique_roots at hshiftle
        calc (((Q a).image (fun v => drop_pos v p)) ∪
              (((Q a').image (shiftWord c)).image (fun v => drop_pos v p))).card
            ≤ ((Q a).image (fun v => drop_pos v p)).card +
                ((((Q a').image (shiftWord c)).image (fun v => drop_pos v p))).card :=
              Finset.card_union_le _ _
          _ ≤ ((Q a).image (fun v => drop_pos v p)).card +
                (((Q a').image (fun v => drop_pos v p))).card := by
              exact Nat.add_le_add_left hshiftle _
    have hsumU := sum_unique_roots_eq_sum U
    calc sum_unique_roots U
        = ∑ p : Fin d, unique_roots p U := hsumU
      _ ≤ ∑ p : Fin d, (if p = c then unique_roots c (Q a)
            else unique_roots p (Q a) + unique_roots p (Q a')) :=
          Finset.sum_le_sum (fun p _ => hterm p)
      _ = unique_roots c (Q a) +
          ∑ p ∈ (Finset.univ.erase c),
            (unique_roots p (Q a) + unique_roots p (Q a')) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
          congr 1
          · simp
          · apply Finset.sum_congr rfl
            intro p hp
            rw [ite_eq_right (Finset.mem_erase.mp hp).1]
      _ = (unique_roots c (Q a) +
              ∑ p ∈ (Finset.univ.erase c), unique_roots p (Q a)) +
            ∑ p ∈ (Finset.univ.erase c), unique_roots p (Q a') := by
          rw [Finset.sum_add_distrib]; ring
      _ = sum_unique_roots (Q a) +
            ∑ p ∈ (Finset.univ.erase c), unique_roots p (Q a') := by
          rw [sum_unique_roots_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      _ = sum_unique_roots (Q a) +
            (sum_unique_roots (Q a') - unique_roots c (Q a')) := by
          congr 1
          rw [sum_unique_roots_eq_sum]
          have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
            (fun p => unique_roots p (Q a')) (Finset.mem_univ c)
          have hle : unique_roots c (Q a') ≤ ∑ p : Fin d, unique_roots p (Q a') :=
            Finset.single_le_sum (s := Finset.univ)
              (f := fun p => unique_roots p (Q a')) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ c)
          omega
      _ = sigma d a + (sigma d a' - unique_roots c (Q a')) := by
          rw [← hsig_eq a le_rfl, hsig_eq a' ha]
  have hsigU : sigma d (a + a') ≤ sum_unique_roots U := by
    have h := sigma_le_sum_unique_roots U
    rw [hUcard] at h
    exact h
  have hleB : unique_roots c (Q a') ≤ sigma d a' := by
    rw [← hsig_eq a' ha]
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun p => unique_roots p (Q a')) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)
  have hsumle : unique_roots c (Q a') + sigma d (a + a') ≤
      sigma d a + sigma d a' := by
    calc unique_roots c (Q a') + sigma d (a + a')
        ≤ unique_roots c (Q a') + sum_unique_roots U :=
          Nat.add_le_add_left hsigU _
      _ ≤ unique_roots c (Q a') + (sigma d a + (sigma d a' - unique_roots c (Q a'))) :=
          Nat.add_le_add_left hUle _
      _ = sigma d a + sigma d a' := by omega
  calc sigma d a' + d * sigma d (a + a')
      ≤ d * unique_roots c (Q a') + d * sigma d (a + a') :=
        Nat.add_le_add_right hcsum _
    _ = d * (unique_roots c (Q a') + sigma d (a + a')) := by ring
    _ ≤ d * (sigma d a + sigma d a') := Nat.mul_le_mul_left d hsumle

end

end Arrangement

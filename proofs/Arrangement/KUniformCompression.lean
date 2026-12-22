import Arrangement.KUniformDeficit

/-!
# Projection compression for the starred deficit

We formalize ingredient `(C)` of `docs/k-uniform-slope.md`:
for every finite `S` in `A(n, K+1)`,
`D*(pi(S)) <= D*(S)` where `pi(S)` is the projection pool.

The hand proof pushes every last-coordinate fibre to an initial segment.
Here the compressed set may contain non-injective words; we encode each word
into an injective arrangement vertex by tagging the coordinate index, which
preserves cardinalities of all coordinate projections.
-/

namespace Arrangement

open Finset Classical

noncomputable section

/-! ## Tagging arbitrary words into injective arrangement vertices -/

/-- Tag each entry of an arbitrary word with its coordinate index. -/
def tagFun (n M k : ℕ) (hk : k ≤ M) (f : Fin k → Fin n) :
    Fin k → Fin (M * n) :=
  fun i => finProdFinEquiv (Fin.castLE hk i, f i)

lemma tagFun_injective (n M k : ℕ) (hk : k ≤ M) :
    Function.Injective (tagFun n M k hk) := by
  intro f g hfg
  funext i
  have h := congrFun hfg i
  have hp : (Fin.castLE hk i, f i) = (Fin.castLE hk i, g i) :=
    finProdFinEquiv.injective h
  simpa using congrArg Prod.snd hp

/-- An arbitrary word as an injective arrangement vertex in a tagged alphabet. -/
def tagWord (n M k : ℕ) (hk : k ≤ M) (f : Fin k → Fin n) :
    ArrVertex (M * n) k :=
  ⟨tagFun n M k hk f, by
    intro i j hij
    have hp : (Fin.castLE hk i, f i) = (Fin.castLE hk j, f j) :=
      finProdFinEquiv.injective hij
    have hfirst : Fin.castLE hk i = Fin.castLE hk j := congrArg Prod.fst hp
    exact Fin.ext (by
      have := congrArg Fin.val hfirst
      simpa using this)⟩

lemma tagWord_injective (n M k : ℕ) (hk : k ≤ M) :
    Function.Injective (tagWord n M k hk) := by
  intro f g hfg
  exact tagFun_injective n M k hk (congrArg Subtype.val hfg)

/-- Tag a set of arbitrary words. -/
def tagSet (n M k : ℕ) (hk : k ≤ M)
    (T : Finset (Fin k → Fin n)) : Finset (ArrVertex (M * n) k) :=
  T.image (tagWord n M k hk)

lemma card_tagSet (n M k : ℕ) (hk : k ≤ M)
    (T : Finset (Fin k → Fin n)) :
    (tagSet n M k hk T).card = T.card :=
  Finset.card_image_of_injective _ (tagWord_injective n M k hk)

/-- Tag an arrangement set by its underlying words. -/
def tagArrSet (n M k : ℕ) (hk : k ≤ M)
    (S : Finset (ArrVertex n k)) : Finset (ArrVertex (M * n) k) :=
  S.image (fun v => tagWord n M k hk v.1)

lemma card_tagArrSet (n M k : ℕ) (hk : k ≤ M)
    (S : Finset (ArrVertex n k)) :
    (tagArrSet n M k hk S).card = S.card := by
  unfold tagArrSet
  have hinj : Function.Injective
      (fun v : ArrVertex n k => tagWord n M k hk v.1) := by
    intro v w hvw
    apply Subtype.ext
    exact tagFun_injective n M k hk (congrArg Subtype.val hvw)
  rw [Finset.card_image_of_injective _ hinj]

/-! ## Roots of tagged word sets -/

/-- Delete coordinate `p` from a word. -/
def wordDrop {n k : ℕ} (p : Fin k) (f : Fin k → Fin n) :
    {i : Fin k // i ≠ p} → Fin n :=
  fun i => f i.1

/-- Lift a word root into the tagged alphabet. -/
def liftTagRoot (n M k : ℕ) (hk : k ≤ M) (p : Fin k)
    (ρ : {i : Fin k // i ≠ p} → Fin n) :
    {i : Fin k // i ≠ p} → Fin (M * n) :=
  fun i => finProdFinEquiv (Fin.castLE hk i.1, ρ i)

lemma liftTagRoot_injective (n M k : ℕ) (hk : k ≤ M) (p : Fin k) :
    Function.Injective (liftTagRoot n M k hk p) := by
  intro ρ σ hρσ
  funext i
  have h := congrFun hρσ i
  have hp : (Fin.castLE hk i.1, ρ i) = (Fin.castLE hk i.1, σ i) :=
    finProdFinEquiv.injective h
  simpa using congrArg Prod.snd hp

lemma drop_tagWord (n M k : ℕ) (hk : k ≤ M) (p : Fin k) (f : Fin k → Fin n) :
    drop_pos (tagWord n M k hk f) p = liftTagRoot n M k hk p (wordDrop p f) := by
  funext i
  rfl

/-- Root cardinalities of a tagged word set are the word-projection
cardinalities. -/
lemma unique_roots_tagSet (n M k : ℕ) (hk : k ≤ M) (p : Fin k)
    (T : Finset (Fin k → Fin n)) :
    unique_roots p (tagSet n M k hk T) =
      ((T.image (wordDrop p)).card) := by
  unfold unique_roots
  have himg : (tagSet n M k hk T).image (fun v => drop_pos v p) =
      ((T.image (wordDrop p)).image (liftTagRoot n M k hk p)) := by
    unfold tagSet
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro f hf
    exact drop_tagWord n M k hk p f
  rw [himg]
  exact Finset.card_image_of_injective _ (liftTagRoot_injective n M k hk p)

/-- Root cardinalities of an arrangement set are word-projection
cardinalities of its underlying words. -/
lemma unique_roots_eq_wordProj (n k : ℕ) (p : Fin k)
    (S : Finset (ArrVertex n k)) :
    unique_roots p S =
      (((S.image (fun v : ArrVertex n k => v.1)).image (wordDrop p)).card) := by
  unfold unique_roots
  congr 1
  rw [Finset.image_image]
  rfl

lemma unique_roots_tagArrSet (n M k : ℕ) (hk : k ≤ M) (p : Fin k)
    (S : Finset (ArrVertex n k)) :
    unique_roots p (tagArrSet n M k hk S) = unique_roots p S := by
  unfold tagArrSet unique_roots
  have himg : (S.image (fun v => tagWord n M k hk v.1)).image (fun v => drop_pos v p) =
      ((S.image (fun v => drop_pos v p)).image (liftTagRoot n M k hk p)) := by
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro v hv
    exact drop_tagWord n M k hk p v.1
  rw [himg]
  rw [Finset.card_image_of_injective _ (liftTagRoot_injective n M k hk p)]

lemma sum_unique_roots_tagArrSet (n M k : ℕ) (hk : k ≤ M)
    (S : Finset (ArrVertex n k)) :
    sum_unique_roots (tagArrSet n M k hk S) = sum_unique_roots S := by
  rw [sum_unique_roots_eq_sum, sum_unique_roots_eq_sum]
  apply Finset.sum_congr rfl
  intro p hp
  exact unique_roots_tagArrSet n M k hk p S

lemma starDefect_tagArrSet (n M k : ℕ) (hk : k ≤ M)
    (S : Finset (ArrVertex n k)) :
    starDefect (tagArrSet n M k hk S) = starDefect S := by
  rw [starDefect_eq, starDefect_eq, card_tagArrSet,
    sum_unique_roots_tagArrSet]
/-! ## Compressing every last-coordinate fibre to an initial segment -/

/-- Last symbols used by `S` on the fibre over `q`. -/
def lineSyms {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (q : ArrVertex n K) : Finset (Fin n) :=
  (S.filter (fun v => projLast v = q)).image lastSym

lemma mem_lineSyms {n K : ℕ} {S : Finset (ArrVertex n (K + 1))}
    {q : ArrVertex n K} {s : Fin n} :
    s ∈ lineSyms S q ↔ ∃ v ∈ S, projLast v = q ∧ lastSym v = s := by
  unfold lineSyms
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, ⟨hvS, hvq⟩, rfl⟩
    exact ⟨v, hvS, hvq, rfl⟩
  · rintro ⟨v, hvS, hvq, rfl⟩
    exact ⟨v, ⟨hvS, hvq⟩, rfl⟩

lemma lineSyms_card_le_n {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (q : ArrVertex n K) : (lineSyms S q).card ≤ n := by
  simpa using Finset.card_le_univ (lineSyms S q)

lemma lineSyms_card_eq_fiber {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (q : ArrVertex n K) :
    (lineSyms S q).card = (S.filter (fun v => projLast v = q)).card := by
  unfold lineSyms
  apply Finset.card_image_of_injOn
  intro u hu v hv huv
  rw [Finset.mem_coe, Finset.mem_filter] at hu hv
  exact eq_of_projLast_eq_of_lastSym_eq (hu.2.trans hv.2.symm) huv

lemma sum_lineSyms_card {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    ∑ q ∈ projectionPool S, (lineSyms S q).card = S.card := by
  rw [Finset.sum_congr rfl (fun q hq => lineSyms_card_eq_fiber S q)]
  rw [← Finset.card_eq_sum_card_fiberwise (f := projLast) (s := S)
    (t := projectionPool S) (fun v hv => Finset.mem_image.mpr ⟨v, hv, rfl⟩)]

/-- The initial segment `{0, ..., a-1}` inside `Fin n`. -/
def initSyms (n a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun s : Fin n => s.val < a)

lemma card_initSyms_of_le {n a : ℕ} (ha : a ≤ n) :
    (initSyms n a).card = a := by
  classical
  let f : Fin a → Fin n := fun j => ⟨j.1, lt_of_lt_of_le j.2 ha⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (by simpa [f] using congrArg Fin.val hij)
  have himg : (Finset.univ : Finset (Fin a)).image f = initSyms n a := by
    ext s
    simp only [initSyms, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.2
    · intro hs
      refine ⟨⟨s.1, hs⟩, ?_⟩
      apply Fin.ext
      rfl
  rw [← himg, Finset.card_image_of_injective _ hf_inj]
  simp

/-- Extend a length-`K` word by a final symbol. -/
def wordAppend {n K : ℕ} (q : ArrVertex n K) (s : Fin n) :
    Fin (K + 1) → Fin n :=
  Fin.lastCases s q.1

lemma wordAppend_inj {n K : ℕ} (q : ArrVertex n K) :
    Function.Injective (wordAppend q : Fin n → Fin (K + 1) → Fin n) := by
  intro s t hst
  have h := congrFun hst (Fin.last K)
  simpa [wordAppend] using h

/-- Push each last-coordinate fibre of `S` to an initial segment. -/
def compressedWords {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    Finset (Fin (K + 1) → Fin n) :=
  (projectionPool S).biUnion (fun q =>
    (initSyms n (lineSyms S q).card).image (wordAppend q))

lemma mem_compressedWords {n K : ℕ} {S : Finset (ArrVertex n (K + 1))}
    {f : Fin (K + 1) → Fin n} :
    f ∈ compressedWords S ↔
      ∃ q ∈ projectionPool S, ∃ s ∈ initSyms n (lineSyms S q).card,
        f = wordAppend q s := by
  unfold compressedWords
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, s, hs, rfl⟩
    exact ⟨q, hq, s, hs, rfl⟩
  · rintro ⟨q, hq, s, hs, rfl⟩
    exact ⟨q, hq, s, hs, rfl⟩

lemma card_compressedWords {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    (compressedWords S).card = S.card := by
  classical
  unfold compressedWords
  rw [Finset.card_biUnion]
  · have hterm : ∀ q ∈ projectionPool S,
        ((initSyms n (lineSyms S q).card).image (wordAppend q)).card =
          (lineSyms S q).card := by
      intro q hq
      rw [Finset.card_image_of_injective _ (wordAppend_inj q)]
      exact card_initSyms_of_le (lineSyms_card_le_n S q)
    rw [Finset.sum_congr rfl hterm]
    exact sum_lineSyms_card S
  · intro q hq r hq' hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hfq hfr
    rw [Finset.mem_image] at hfq hfr
    obtain ⟨s, hs, rfl⟩ := hfq
    obtain ⟨t, ht, hst⟩ := hfr
    apply hne
    apply Subtype.ext
    funext i
    have h := congrFun hst i.castSucc
    simpa [wordAppend] using h.symm

/-- The tagged version of the compressed word set, with ambient tag dimension
`M`. -/
def compressedArr {n K M : ℕ} (hM : K + 1 ≤ M)
    (S : Finset (ArrVertex n (K + 1))) :
    Finset (ArrVertex (M * n) (K + 1)) :=
  tagSet n M (K + 1) hM (compressedWords S)

lemma card_compressedArr {n K M : ℕ} (hM : K + 1 ≤ M)
    (S : Finset (ArrVertex n (K + 1))) :
    (compressedArr hM S).card = S.card := by
  unfold compressedArr
  rw [card_tagSet, card_compressedWords]

lemma unique_roots_compressedArr {n K M : ℕ} (hM : K + 1 ≤ M)
    (p : Fin (K + 1)) (S : Finset (ArrVertex n (K + 1))) :
    unique_roots p (compressedArr hM S) =
      ((compressedWords S).image (wordDrop p)).card := by
  unfold compressedArr
  exact unique_roots_tagSet n M (K + 1) hM p (compressedWords S)
/-! ## Comparing the non-last coordinate projections with those of `S` -/

/-- The coordinate of a root corresponding to the last coordinate of the word. -/
def rootLast {K : ℕ} (c : Fin K) :
    {i : Fin (K + 1) // i ≠ c.castSucc} :=
  ⟨Fin.last K, by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    exact (Nat.ne_of_lt c.isLt) hv.symm⟩

/-- Restrict a root (a function on all coordinates except `c.castSucc`) to the
first `K` coordinates other than `c`. -/
def rootRestr {n K : ℕ} (c : Fin K)
    (r : {i : Fin (K + 1) // i ≠ c.castSucc} → Fin n) :
    {j : Fin K // j ≠ c} → Fin n :=
  fun j => r ⟨j.1.castSucc, by
    intro h
    exact j.2 (Fin.castSucc_injective _ h)⟩

/-- Reassemble a root from its restriction and last symbol. -/
def rootPair {n K : ℕ} (c : Fin K)
    (ρ : {j : Fin K // j ≠ c} → Fin n) (s : Fin n) :
    {i : Fin (K + 1) // i ≠ c.castSucc} → Fin n :=
  fun i =>
    Fin.lastCases
      (motive := fun x => x ≠ c.castSucc → Fin n)
      (fun _ => s)
      (fun j _ =>
        if hc : j = c then s else ρ ⟨j, hc⟩)
      i.1 i.2

lemma rootRestr_rootPair {n K : ℕ} (c : Fin K)
    (ρ : {j : Fin K // j ≠ c} → Fin n) (s : Fin n) :
    rootRestr c (rootPair c ρ s) = ρ := by
  funext j
  have hne : j.1.castSucc ≠ c.castSucc := by
    intro h
    exact j.2 (Fin.castSucc_injective _ h)
  simp [rootRestr, rootPair, Fin.lastCases_castSucc, j.2]

lemma rootPair_rootLast {n K : ℕ} (c : Fin K)
    (ρ : {j : Fin K // j ≠ c} → Fin n) (s : Fin n) :
    rootPair c ρ s (rootLast c) = s := by
  simp [rootPair, rootLast, Fin.lastCases_last]

lemma rootPair_rootRestr {n K : ℕ} (c : Fin K)
    (r : {i : Fin (K + 1) // i ≠ c.castSucc} → Fin n) :
    rootPair c (rootRestr c r) (r (rootLast c)) = r := by
  funext i
  rcases i with ⟨x, hx⟩
  induction x using Fin.lastCases with
  | last =>
      simp [rootPair, Fin.lastCases_last, rootLast]
  | cast j =>
      have hjc : j ≠ c := by
        intro h
        apply hx
        rw [h]
      have hne : j.castSucc ≠ c.castSucc := by
        intro h
        exact hjc (Fin.castSucc_injective _ h)
      simp [rootPair, Fin.lastCases_castSucc, hjc, rootRestr]

lemma rootPair_injective {n K : ℕ} (c : Fin K) :
    Function.Injective
      (fun z : ({j : Fin K // j ≠ c} → Fin n) × Fin n =>
        rootPair c z.1 z.2) := by
  intro x y hxy
  apply Prod.ext
  · have h := congrArg (rootRestr c) hxy
    simpa [rootRestr_rootPair] using h
  · have h := congrFun hxy (rootLast c)
    simpa [rootPair_rootLast] using h

/-- Restriction of an arrangement word deleting coordinate `c`. -/
def wordRestr {n K : ℕ} (c : Fin K) (q : ArrVertex n K) :
    {j : Fin K // j ≠ c} → Fin n :=
  fun j => q.1 j.1

lemma wordDrop_castSucc_wordAppend {n K : ℕ} (c : Fin K)
    (q : ArrVertex n K) (s : Fin n) :
    wordDrop c.castSucc (wordAppend q s) =
      rootPair c (wordRestr c q) s := by
  funext i
  rcases i with ⟨x, hx⟩
  induction x using Fin.lastCases with
  | last =>
      simp [wordDrop, wordAppend, rootPair, Fin.lastCases_last]
  | cast j =>
      have hjc : j ≠ c := by
        intro h
        apply hx
        rw [h]
      have hne : j.castSucc ≠ c.castSucc := by
        intro h
        exact hjc (Fin.castSucc_injective _ h)
      simp [wordDrop, wordAppend, rootPair, Fin.lastCases_castSucc, hjc,
        wordRestr]

/-- Pair set of restrictions and symbols for a mask `B`. -/
def maskPairSet {n K : ℕ} (c : Fin K) (P : Finset (ArrVertex n K))
    (B : ArrVertex n K → Finset (Fin n)) :
    Finset (({j : Fin K // j ≠ c} → Fin n) × Fin n) :=
  P.biUnion (fun q => (B q).image (fun s => (wordRestr c q, s)))

lemma mem_maskPairSet {n K : ℕ} {c : Fin K} {P : Finset (ArrVertex n K)}
    {B : ArrVertex n K → Finset (Fin n)} {z} :
    z ∈ maskPairSet c P B ↔
      ∃ q ∈ P, ∃ s ∈ B q, z = (wordRestr c q, s) := by
  unfold maskPairSet
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, s, hs, hz⟩
    exact ⟨q, hq, s, hs, hz.symm⟩
  · rintro ⟨q, hq, s, hs, hz⟩
    exact ⟨q, hq, s, hs, hz.symm⟩

lemma image_wordDrop_compressed_eq_pair {n K : ℕ} (c : Fin K)
    (S : Finset (ArrVertex n (K + 1))) :
    (compressedWords S).image (wordDrop c.castSucc) =
      (maskPairSet c (projectionPool S) (fun q => initSyms n (lineSyms S q).card)).image
        (fun z => rootPair c z.1 z.2) := by
  ext r
  constructor
  · intro hr
    rw [Finset.mem_image] at hr
    obtain ⟨f, hf, rfl⟩ := hr
    rw [mem_compressedWords] at hf
    obtain ⟨q, hq, s, hs, rfl⟩ := hf
    refine Finset.mem_image.mpr ⟨(wordRestr c q, s), ?_, ?_⟩
    · exact (mem_maskPairSet).mpr ⟨q, hq, s, hs, rfl⟩
    · exact (wordDrop_castSucc_wordAppend c q s).symm
  · intro hr
    rw [Finset.mem_image] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    obtain ⟨q, hq, s, hs, hz⟩ := (mem_maskPairSet).mp hz
    subst hz
    refine Finset.mem_image.mpr ⟨wordAppend q s, ?_, ?_⟩
    · exact (mem_compressedWords).mpr ⟨q, hq, s, hs, rfl⟩
    · exact wordDrop_castSucc_wordAppend c q s

lemma image_wordDrop_arrWords_eq_pair {n K : ℕ} (c : Fin K)
    (S : Finset (ArrVertex n (K + 1))) :
    ((S.image (fun v : ArrVertex n (K + 1) => v.1)).image
        (wordDrop c.castSucc)) =
      (maskPairSet c (projectionPool S) (lineSyms S)).image
        (fun z => rootPair c z.1 z.2) := by
  ext r
  constructor
  · intro hr
    rw [Finset.mem_image] at hr
    obtain ⟨f, hf, rfl⟩ := hr
    rw [Finset.mem_image] at hf
    obtain ⟨v, hv, rfl⟩ := hf
    refine Finset.mem_image.mpr
      ⟨(wordRestr c (projLast v), lastSym v), ?_, ?_⟩
    · apply (mem_maskPairSet).mpr
      refine ⟨projLast v, ?_, lastSym v, ?_, rfl⟩
      · exact (mem_projectionPool).mpr ⟨v, hv, rfl⟩
      · exact (mem_lineSyms).mpr ⟨v, hv, rfl, rfl⟩
    · funext i
      rcases i with ⟨x, hx⟩
      induction x using Fin.lastCases with
      | last =>
          simp [wordDrop, rootPair, lastSym, Fin.lastCases_last]
      | cast j =>
          have hjc : j ≠ c := by
            intro h
            apply hx
            rw [h]
          have hne : j.castSucc ≠ c.castSucc := by
            intro h
            exact hjc (Fin.castSucc_injective _ h)
          simp [wordDrop, rootPair, projLast, Fin.lastCases_castSucc, hjc,
            wordRestr]
  · intro hr
    rw [Finset.mem_image] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    obtain ⟨q, hq, s, hs, hz⟩ := (mem_maskPairSet).mp hz
    subst hz
    obtain ⟨v, hv, hvq⟩ := (mem_projectionPool).mp hq
    obtain ⟨w, hw, hwp, hws⟩ := (mem_lineSyms).mp hs
    -- `q` is `projLast v`, and `s` is realized on the fibre over `q` by `w`
    have hvw : projLast w = projLast v := hwp.trans hvq.symm
    -- Build the word root directly from `w`.
    have hroot : wordDrop c.castSucc w.1 =
        rootPair c (wordRestr c q) s := by
      funext i
      rcases i with ⟨x, hx⟩
      induction x using Fin.lastCases with
      | last =>
          have hws' : w.1 (Fin.last K) = s := hws
          simp [wordDrop, rootPair, Fin.lastCases_last, hws']
      | cast j =>
          have hjc : j ≠ c := by
            intro h
            apply hx
            rw [h]
          have hne : j.castSucc ≠ c.castSucc := by
            intro h
            exact hjc (Fin.castSucc_injective _ h)
          have hproj : (projLast w).1 j = q.1 j := by rw [hwp]
          simp [wordDrop, rootPair, Fin.lastCases_castSucc, hjc, wordRestr,
            projLast] at hproj ⊢
          exact hproj
    rw [← hroot]
    refine Finset.mem_image.mpr ⟨w.1, ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
lemma mem_initSyms {n a : ℕ} {s : Fin n} :
    s ∈ initSyms n a ↔ s.val < a := by
  simp [initSyms]

/-- A representative of maximal fibre height among vertices with a fixed
restriction. -/
lemma exists_max_height {n K : ℕ} (c : Fin K)
    (S : Finset (ArrVertex n (K + 1)))
    (ρ : {j : Fin K // j ≠ c} → Fin n)
    (hρ : ∃ q ∈ projectionPool S, wordRestr c q = ρ) :
    ∃ q0 ∈ projectionPool S, wordRestr c q0 = ρ ∧
      ∀ q ∈ projectionPool S, wordRestr c q = ρ →
        (lineSyms S q).card ≤ (lineSyms S q0).card := by
  let F := (projectionPool S).filter (fun q => wordRestr c q = ρ)
  have hFne : F.Nonempty := by
    obtain ⟨q, hq, hqr⟩ := hρ
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqr⟩⟩
  obtain ⟨q0, hq0F, hmax⟩ :=
    Finset.exists_max_image F (fun q => (lineSyms S q).card) hFne
  have hq0 := Finset.mem_filter.mp hq0F
  refine ⟨q0, hq0.1, hq0.2, ?_⟩
  intro q hq hqr
  exact hmax q (Finset.mem_filter.mpr ⟨hq, hqr⟩)

/-- Symbols allowed on a restriction fibre of the compressed set. -/
def compSymbolFiber {n K : ℕ} (c : Fin K)
    (S : Finset (ArrVertex n (K + 1)))
    (ρ : {j : Fin K // j ≠ c} → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun s =>
    ∃ q ∈ projectionPool S, wordRestr c q = ρ ∧
      s ∈ initSyms n (lineSyms S q).card)

/-- Symbols allowed on a restriction fibre of the original set. -/
def origSymbolFiber {n K : ℕ} (c : Fin K)
    (S : Finset (ArrVertex n (K + 1)))
    (ρ : {j : Fin K // j ≠ c} → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun s =>
    ∃ q ∈ projectionPool S, wordRestr c q = ρ ∧ s ∈ lineSyms S q)

lemma compSymbolFiber_card_le_orig {n K : ℕ} (c : Fin K)
    (S : Finset (ArrVertex n (K + 1)))
    (ρ : {j : Fin K // j ≠ c} → Fin n) :
    (compSymbolFiber c S ρ).card ≤ (origSymbolFiber c S ρ).card := by
  by_cases hρ : ∃ q ∈ projectionPool S, wordRestr c q = ρ
  · obtain ⟨q0, hq0, hqr0, hmax⟩ := exists_max_height c S ρ hρ
    have hcomp_sub : compSymbolFiber c S ρ ⊆
        initSyms n (lineSyms S q0).card := by
      intro s hs
      rw [compSymbolFiber, Finset.mem_filter] at hs
      obtain ⟨_, q, hq, hqr, hsin⟩ := hs
      have hsval := (mem_initSyms).mp hsin
      have hqle := hmax q hq hqr
      rw [mem_initSyms]
      omega
    have hcomp_le : (compSymbolFiber c S ρ).card ≤
        (initSyms n (lineSyms S q0).card).card :=
      Finset.card_le_card hcomp_sub
    have hinit : (initSyms n (lineSyms S q0).card).card =
        (lineSyms S q0).card :=
      card_initSyms_of_le (lineSyms_card_le_n S q0)
    have horig_ge : (lineSyms S q0).card ≤ (origSymbolFiber c S ρ).card := by
      have hsub : lineSyms S q0 ⊆ origSymbolFiber c S ρ := by
        intro s hs
        rw [origSymbolFiber, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, q0, hq0, hqr0, hs⟩
      exact Finset.card_le_card hsub
    omega
  · have hcomp_empty : compSymbolFiber c S ρ = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro s hs
      rw [compSymbolFiber, Finset.mem_filter] at hs
      obtain ⟨_, q, hq, hqr, -⟩ := hs
      exact hρ ⟨q, hq, hqr⟩
    have horig_empty : origSymbolFiber c S ρ = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro s hs
      rw [origSymbolFiber, Finset.mem_filter] at hs
      obtain ⟨_, q, hq, hqr, -⟩ := hs
      exact hρ ⟨q, hq, hqr⟩
    rw [hcomp_empty, horig_empty]

lemma maskPairSet_fiber_card {n K : ℕ} (c : Fin K)
    (P : Finset (ArrVertex n K))
    (B : ArrVertex n K → Finset (Fin n))
    (ρ : {j : Fin K // j ≠ c} → Fin n) :
    ((maskPairSet c P B).filter (fun z => z.1 = ρ)).card =
      (Finset.univ.filter (fun s : Fin n =>
        ∃ q ∈ P, wordRestr c q = ρ ∧ s ∈ B q)).card := by
  classical
  let SF : Finset (Fin n) := Finset.univ.filter (fun s =>
    ∃ q ∈ P, wordRestr c q = ρ ∧ s ∈ B q)
  have hEq : (maskPairSet c P B).filter (fun z => z.1 = ρ) =
      SF.image (fun s => (ρ, s)) := by
    ext z
    constructor
    · intro hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzP, hzfst⟩ := hz
      obtain ⟨q, hq, s, hs, hzq⟩ := (mem_maskPairSet).mp hzP
      subst hzq
      refine Finset.mem_image.mpr ⟨s, ?_, ?_⟩
      · simp only [SF, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨q, hq, hzfst, hs⟩
      · exact Prod.ext hzfst.symm rfl
    · intro hz
      rw [Finset.mem_image] at hz
      obtain ⟨s, hs, hzs⟩ := hz
      subst hzs
      rw [Finset.mem_filter]
      refine ⟨?_, rfl⟩
      have hs' : ∃ q ∈ P, wordRestr c q = ρ ∧ s ∈ B q := by
        simpa [SF] using hs
      obtain ⟨q, hq, hqr, hsB⟩ := hs'
      refine (mem_maskPairSet).mpr ⟨q, hq, s, hsB, ?_⟩
      rw [hqr]
  rw [hEq, Finset.card_image_of_injective]
  intro s t hst
  exact congrArg Prod.snd hst

lemma maskPairSet_card_le {n K : ℕ} (c : Fin K)
    (S : Finset (ArrVertex n (K + 1))) :
    (maskPairSet c (projectionPool S)
      (fun q => initSyms n (lineSyms S q).card)).card ≤
    (maskPairSet c (projectionPool S) (lineSyms S)).card := by
  classical
  have hcomp := Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (s := maskPairSet c (projectionPool S)
      (fun q => initSyms n (lineSyms S q).card))
    (t := Finset.univ) (fun z hz => Finset.mem_univ _)
  have horig := Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (s := maskPairSet c (projectionPool S) (lineSyms S))
    (t := Finset.univ) (fun z hz => Finset.mem_univ _)
  rw [hcomp, horig]
  apply Finset.sum_le_sum
  intro ρ hρ
  rw [maskPairSet_fiber_card, maskPairSet_fiber_card]
  exact compSymbolFiber_card_le_orig c S ρ

lemma unique_roots_castSucc_compressedArr_le {n K M : ℕ} (hM : K + 1 ≤ M)
    (c : Fin K) (S : Finset (ArrVertex n (K + 1))) :
    unique_roots c.castSucc (compressedArr hM S) ≤
      unique_roots c.castSucc S := by
  rw [unique_roots_compressedArr]
  rw [image_wordDrop_compressed_eq_pair c S]
  rw [Finset.card_image_of_injective _ (rootPair_injective c)]
  rw [unique_roots_eq_wordProj]
  rw [image_wordDrop_arrWords_eq_pair c S]
  rw [Finset.card_image_of_injective _ (rootPair_injective c)]
  exact maskPairSet_card_le c S

lemma wordDrop_last_wordAppend {n K : ℕ} (q : ArrVertex n K) (s : Fin n) :
    wordDrop (Fin.last K) (wordAppend q s) = liftRootLast q := by
  funext i
  rcases i with ⟨x, hx⟩
  induction x using Fin.lastCases with
  | last => exact (hx rfl).elim
  | cast j => simp [wordDrop, wordAppend, liftRootLast]

lemma unique_roots_last_compressedArr {n K M : ℕ} (hM : K + 1 ≤ M)
    (S : Finset (ArrVertex n (K + 1))) :
    unique_roots (Fin.last K) (compressedArr hM S) =
      (projectionPool S).card := by
  rw [unique_roots_compressedArr]
  have himg : (compressedWords S).image (wordDrop (Fin.last K)) =
      (projectionPool S).image liftRootLast := by
    ext w
    constructor
    · intro hw
      rw [Finset.mem_image] at hw
      obtain ⟨f, hf, rfl⟩ := hw
      rw [mem_compressedWords] at hf
      obtain ⟨q, hq, s, hs, rfl⟩ := hf
      rw [wordDrop_last_wordAppend]
      exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
    · intro hw
      rw [Finset.mem_image] at hw
      obtain ⟨q, hq, rfl⟩ := hw
      obtain ⟨v, hv, hvq⟩ := (mem_projectionPool).mp hq
      have hmem : lastSym v ∈ lineSyms S q :=
        (mem_lineSyms).mpr ⟨v, hv, hvq, rfl⟩
      have hpos : 0 < (lineSyms S q).card := Finset.card_pos.mpr ⟨_, hmem⟩
      have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (v.1 (Fin.last K)).2
      let s0 : Fin n := ⟨0, hnpos⟩
      have hs0 : s0 ∈ initSyms n (lineSyms S q).card := by
        rw [mem_initSyms]
        exact hpos
      refine Finset.mem_image.mpr ⟨wordAppend q s0, ?_, ?_⟩
      · exact (mem_compressedWords).mpr ⟨q, hq, s0, hs0, rfl⟩
      · exact wordDrop_last_wordAppend q s0
  rw [himg, Finset.card_image_of_injective _ liftRootLast_injective]

lemma sum_unique_roots_compressedArr_le {n K M : ℕ} (hM : K + 1 ≤ M)
    (S : Finset (ArrVertex n (K + 1))) :
    sum_unique_roots (compressedArr hM S) ≤ sum_unique_roots S := by
  rw [sum_unique_roots_eq_sum, sum_unique_roots_eq_sum,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rw [unique_roots_last_compressedArr, unique_roots_last_eq_card_pool]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro c hc
  exact unique_roots_castSucc_compressedArr_le hM c S

lemma starDefect_compressedArr_le {n K M : ℕ} (hM : K + 1 ≤ M)
    (S : Finset (ArrVertex n (K + 1))) :
    starDefect (compressedArr hM S) ≤ starDefect S := by
  rw [starDefect_eq, starDefect_eq, card_compressedArr]
  have hsum := sum_unique_roots_compressedArr_le hM S
  omega
/-- Projection of a tagged word deletes the last coordinate and agrees with
the tagged projection word. -/
lemma projLast_tagWord {n M K : ℕ} (hM : K + 1 ≤ M) (f : Fin (K + 1) → Fin n) :
    projLast (tagWord n M (K + 1) hM f) =
      tagWord n M K (Nat.le_of_succ_le hM) (fun i : Fin K => f i.castSucc) := by
  apply Subtype.ext
  funext i
  change finProdFinEquiv (Fin.castLE hM i.castSucc, f i.castSucc) =
    finProdFinEquiv (Fin.castLE (Nat.le_of_succ_le hM) i, f i.castSucc)
  have hpair : (Fin.castLE hM i.castSucc, f i.castSucc) =
      (Fin.castLE (Nat.le_of_succ_le hM) i, f i.castSucc) := by
    apply Prod.ext
    · apply Fin.ext
      rfl
    · rfl
  rw [hpair]

/-- The last tagged symbol of a tagged word. -/
lemma lastSym_tagWord {n M K : ℕ} (hM : K + 1 ≤ M) (f : Fin (K + 1) → Fin n) :
    lastSym (tagWord n M (K + 1) hM f) =
      finProdFinEquiv (Fin.castLE hM (Fin.last K), f (Fin.last K)) := by
  apply Fin.ext
  simp [lastSym, tagWord, tagFun]

lemma starDefect_slice_le_compression {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (s : Fin n) :
    starDefect (sliceAt S s) ≤ starDefect S := by
  rw [starDefect_last_decomposition S]
  have hle := Finset.single_le_sum
    (f := fun t : Fin n => starDefect (sliceAt S t))
    (fun t _ => Nat.zero_le _) (Finset.mem_univ s)
  omega

lemma sliceAt_compressedArr_zero {n K M : ℕ} (hM : K + 1 ≤ M)
    (S : Finset (ArrVertex n (K + 1)))
    (s0 : Fin n) (hzero : s0.val = 0) :
    sliceAt (compressedArr hM S)
        (finProdFinEquiv (Fin.castLE hM (Fin.last K), s0)) =
      tagArrSet n M K (Nat.le_of_succ_le hM) (projectionPool S) := by
  classical
  ext x
  constructor
  · intro hx
    rw [mem_sliceAt] at hx
    obtain ⟨v, hv, hlast, hproj⟩ := hx
    unfold compressedArr at hv
    rw [tagSet, Finset.mem_image] at hv
    obtain ⟨f, hf, rfl⟩ := hv
    rw [mem_compressedWords] at hf
    obtain ⟨q, hq, s, hs, rfl⟩ := hf
    have hs_eq : s = s0 := by
      have hl := hlast
      rw [lastSym_tagWord] at hl
      have hp := finProdFinEquiv.injective hl
      have hsect := congrArg Prod.snd hp
      simp [wordAppend] at hsect
      exact hsect
    subst hs_eq
    have hproj' : projLast (tagWord n M (K + 1) hM (wordAppend q s)) =
        tagWord n M K (Nat.le_of_succ_le hM) q.1 := by
      rw [projLast_tagWord]
      congr 1
      funext i
      simp [wordAppend]
    rw [hproj'] at hproj
    rw [show x = tagWord n M K (Nat.le_of_succ_le hM) q.1 from hproj.symm]
    unfold tagArrSet
    exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
  · intro hx
    unfold tagArrSet at hx
    rw [Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨v, hv, hvq⟩ := (mem_projectionPool).mp hq
    have hmemline : lastSym v ∈ lineSyms S q :=
      (mem_lineSyms).mpr ⟨v, hv, hvq, rfl⟩
    have hpos : 0 < (lineSyms S q).card := Finset.card_pos.mpr ⟨_, hmemline⟩
    have hs0 : s0 ∈ initSyms n (lineSyms S q).card := by
      rw [mem_initSyms, hzero]
      exact hpos
    apply mem_sliceAt.mpr
    refine ⟨tagWord n M (K + 1) hM (wordAppend q s0), ?_, ?_, ?_⟩
    · unfold compressedArr tagSet
      exact Finset.mem_image.mpr
        ⟨wordAppend q s0, (mem_compressedWords).mpr ⟨q, hq, s0, hs0, rfl⟩, rfl⟩
    · rw [lastSym_tagWord]
      simp [wordAppend]
    · rw [projLast_tagWord]
      congr 1
      funext i
      simp [wordAppend]

theorem starDefect_projectionPool_le {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card) :
    starDefect (projectionPool S) ≤ starDefect S := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp hS
  obtain ⟨v0, hv0⟩ := hSne
  have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (v0.1 (Fin.last K)).2
  let s0 : Fin n := ⟨0, hnpos⟩
  let hM : K + 1 ≤ K + 1 := le_rfl
  let tagZero : Fin ((K + 1) * n) :=
    finProdFinEquiv (Fin.castLE hM (Fin.last K), s0)
  have hslice := sliceAt_compressedArr_zero hM S s0 (by simp [s0])
  have hslice_le : starDefect (sliceAt (compressedArr hM S) tagZero) ≤
      starDefect (compressedArr hM S) :=
    starDefect_slice_le_compression (compressedArr hM S) tagZero
  have hslice_eq : starDefect (sliceAt (compressedArr hM S) tagZero) =
      starDefect (projectionPool S) := by
    rw [hslice]
    exact starDefect_tagArrSet n (K + 1) K (Nat.le_of_succ_le hM)
      (projectionPool S)
  have hcomp := starDefect_compressedArr_le hM S
  calc starDefect (projectionPool S)
      = starDefect (sliceAt (compressedArr hM S) tagZero) := hslice_eq.symm
    _ ≤ starDefect (compressedArr hM S) := hslice_le
    _ ≤ starDefect S := hcomp

end

end Arrangement

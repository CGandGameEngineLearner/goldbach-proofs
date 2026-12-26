import Mathlib
import Conjectures.SierksmaTverberg.FoundationsClosureAndExtremals
import Conjectures.SierksmaTverberg.SignedWeightTransportEngine
import Conjectures.SierksmaTverberg.VucicZivaljevicHellLowerBounds
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.Common
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.DifferenceComplex

/-!
# Double counting and closure reduction (Lemmas 4.3-4.5 and Theorem 1.4)

Reduces Blagojevic Theorem 1.4 to the `k + s >= 2` difference-complex Tverberg face theorem
`HasTverbergDiffFace` (Theorem 1.7), handling `k = 1, s = 0` directly via `VH.main`.
-/

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

/-! ### 1. Interface predicate for Theorem 1.7 -/

/-- Existence of a Tverberg face in the translated difference complex `L_h` for `P` (Theorem 1.7). -/
def HasTverbergDiffFace {d r k p α s : ℕ} [Fact p.Prime]
    (P : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ)
    (h : MatchIdx ((r - 1) * (d + 1) + 1) → ElemAb p α) : Prop :=
  ∃ F : Finset (JoinVertex ((r - 1) * (d + 1) + 1) p α k s),
    (diffComplex (stdGenSet p α) h).IsFace F ∧
    ∃ y : Fin d → ℝ, ∀ c : DiffLabel p α k s,
      y ∈ convexHull ℝ (P '' { j : Fin ((r - 1) * (d + 1) + 1) | (j, c) ∈ F })

/-- Column set assigned to label `c` in a face `F` of the deleted join. -/
def faceBlock {n p α k s : ℕ} (F : Finset (JoinVertex n p α k s))
    (c : DiffLabel p α k s) : Finset (Fin n) :=
  (F.filter fun v => v.2 = c).image Prod.fst

lemma mem_faceBlock {n p α k s : ℕ} (F : Finset (JoinVertex n p α k s))
    (c : DiffLabel p α k s) (j : Fin n) :
    j ∈ faceBlock F c ↔ (j, c) ∈ F := by
  constructor
  · intro hj
    obtain ⟨⟨j', c'⟩, hv, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hvF, hvc⟩ := Finset.mem_filter.mp hv
    simp only at hvc
    rwa [hvc] at hvF
  · intro hj
    exact Finset.mem_image.mpr ⟨(j, c), Finset.mem_filter.mpr ⟨hj, rfl⟩, rfl⟩

lemma coe_faceBlock {n p α k s : ℕ} (F : Finset (JoinVertex n p α k s))
    (c : DiffLabel p α k s) :
    (faceBlock F c : Set (Fin n)) = { j : Fin n | (j, c) ∈ F } := by
  ext j; exact mem_faceBlock F c j

/-! ### 2. Generic configurations via `SignedTV.dense_miss` and Caratheodory -/

/-- Generic configuration: deleting any single label breaks every `r`-colored meeting family. -/
def IsGeneric (d r : ℕ) (hr : 2 ≤ r) (P : Tver.Labels d r → Tver.Pt d) : Prop :=
  ∀ (q : SignedTV.Painting d (r - 1)) (i₀ : SignedTV.Free d (r - 1)),
    ¬ Tver.meets (P ∘ SignedTV.positions d (by omega : 0 < r - 1)) (SignedTV.missing q i₀)

lemma dense_isGeneric (d r : ℕ) (hr : 2 ≤ r) :
    Dense { P : Tver.Labels d r → Tver.Pt d | IsGeneric d r hr P } := by
  let pos := SignedTV.positions d (by omega : 0 < r - 1)
  have hd : Dense (⋂ s : SignedTV.Painting d (r - 1) × SignedTV.Free d (r - 1),
      { Q : SignedTV.Config d (r - 1) | Tver.meets Q (SignedTV.missing s.1 s.2) }ᶜ) :=
    dense_iInter_of_isOpen
      (fun s => (Tver.closed_meet (SignedTV.missing s.1 s.2)).isOpen_compl)
      (fun s => SignedTV.dense_miss s.1 s.2)
  let F : SignedTV.Config d (r - 1) → (Tver.Labels d r → Tver.Pt d) := fun Q => Q ∘ pos.symm
  have hf : Continuous F := continuous_pi fun i => continuous_apply (pos.symm i)
  have hs : Function.Surjective F := fun P => ⟨P ∘ pos, by funext i; simp [F]⟩
  apply (hs.denseRange.dense_image hf hd).mono
  rintro _ ⟨Q, hQ, rfl⟩ q i₀
  have hcomp : F Q ∘ pos = Q := by funext u; simp [F]
  rw [hcomp]
  exact Set.mem_iInter.mp hQ (q, i₀)

lemma generic_no_erase_meet {d r : ℕ} (hr : 2 ≤ r) {P : Tver.Labels d r → Tver.Pt d}
    (hgen : IsGeneric d r hr P) {Q : Fin r → Finset (Tver.Labels d r)}
    (hdisj : ∀ a b, a ≠ b → Disjoint (Q a) (Q b)) (x₀ : Tver.Labels d r) :
    ¬ ∃ y : Tver.Pt d, ∀ a : Fin r,
      y ∈ convexHull ℝ (P '' (((Q a).erase x₀ : Finset (Tver.Labels d r)) : Set (Tver.Labels d r))) := by
  rintro ⟨y, hy⟩
  let pos := SignedTV.positions d (by omega : 0 < r - 1)
  let eCol : Fin r ≃ SignedTV.Col (r - 1) := finCongr (by omega)
  let q : SignedTV.Painting d (r - 1) := fun u =>
    if h : ∃ a : Fin r, pos u ∈ Q a then eCol (Classical.choose h) else 0
  have hmem_part : ∀ (a : Fin r) (x : Tver.Labels d r),
      x ∈ Q a → pos.symm x ∈ SignedTV.part q (eCol a) := by
    intro a x hx
    rw [SignedTV.mem_part]
    have hex : ∃ b : Fin r, pos (pos.symm x) ∈ Q b := ⟨a, by rw [pos.apply_symm_apply]; exact hx⟩
    simp only [q, hex, ↓reduceDIte]
    have hch : x ∈ Q (Classical.choose hex) := by
      convert Classical.choose_spec hex using 1
      exact (pos.apply_symm_apply x).symm
    have heq : Classical.choose hex = a := by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj _ _ hne) hch hx
    rw [heq]
  apply hgen q (pos.symm x₀)
  refine ⟨y, fun B hB => ?_⟩
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hB
  let a : Fin r := eCol.symm c
  refine convexHull_mono ?_ (hy a)
  rintro _ ⟨x, hx, rfl⟩
  have hx' := Finset.mem_erase.mp hx
  refine ⟨pos.symm x, ?_, by simp [Function.comp, pos]⟩
  rw [Finset.mem_coe, Finset.mem_erase]
  refine ⟨fun heq => hx'.1 (pos.symm.injective heq), ?_⟩
  simpa [a] using hmem_part a x hx'.2

lemma exists_caratheodory_sub {ι : Type*} {d : ℕ} (P : ι → Tver.Pt d)
    (B : Finset ι) {y : Tver.Pt d} (hy : y ∈ convexHull ℝ (P '' (B : Set ι))) :
    ∃ S : Finset ι, S ⊆ B ∧ S.card ≤ d + 1 ∧ y ∈ convexHull ℝ (P '' (S : Set ι)) := by
  rw [convexHull_eq_union] at hy
  simp only [Set.mem_iUnion, exists_prop] at hy
  obtain ⟨t, hts, hind, hyt⟩ := hy
  have htcard : t.card ≤ d + 1 := by
    have h1 := hind.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → Tver.Pt d)))) 1)
    simpa [Tver.Pt] using h1
  have hpre : ∀ z : t, ∃ x : ι, x ∈ B ∧ P x = z.val := fun z => hts z.property
  let S : Finset ι := Finset.univ.image fun z : t => Classical.choose (hpre z)
  refine ⟨S, fun x hx => ?_, ?_, convexHull_mono ?_ hyt⟩
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Classical.choose_spec (hpre z)).1
  · exact Finset.card_image_le.trans (by simpa using htcard)
  · intro z hz
    exact ⟨Classical.choose (hpre ⟨z, hz⟩),
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩),
      (Classical.choose_spec (hpre ⟨z, hz⟩)).2⟩

lemma generic_tuple_cover_and_card {d r : ℕ} (hr : 2 ≤ r) {P : Tver.Labels d r → Tver.Pt d}
    (hgen : IsGeneric d r hr P) {Q : Fin r → Finset (Tver.Labels d r)}
    (hdisj : ∀ a b, a ≠ b → Disjoint (Q a) (Q b))
    (hmeet : ∃ y : Tver.Pt d, ∀ a : Fin r, y ∈ convexHull ℝ (P '' (Q a : Set (Tver.Labels d r)))) :
    (∀ a, (Q a).Nonempty) ∧ (∀ x, ∃ a, x ∈ Q a) ∧ (∀ a, (Q a).card ≤ d + 1) := by
  obtain ⟨y, hy⟩ := hmeet
  refine ⟨fun a => Finset.coe_nonempty.mp (Set.image_nonempty.mp
      (convexHull_nonempty_iff.mp ⟨y, hy a⟩)), ?_, ?_⟩
  · intro x₀; by_contra hnone
    have hnot : ∀ a : Fin r, x₀ ∉ Q a := fun a ha => hnone ⟨a, ha⟩
    exact generic_no_erase_meet hr hgen hdisj x₀
      ⟨y, fun a => by simpa [Finset.erase_eq_of_notMem (hnot a)] using hy a⟩
  · intro a₀; by_contra hgt
    obtain ⟨S, hSB, hScard, hyS⟩ := exists_caratheodory_sub P (Q a₀) (hy a₀)
    obtain ⟨x₀, hx₀Q, hx₀S⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt hScard (Nat.lt_of_not_le hgt))
    apply generic_no_erase_meet hr hgen hdisj x₀
    refine ⟨y, fun a => ?_⟩
    by_cases ha : a = a₀
    · subst ha
      refine convexHull_mono (Set.image_mono fun x hx => ?_) hyS
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun heq => hx₀S (heq ▸ hx), hSB hx⟩
    · simpa [Finset.erase_eq_of_notMem (Finset.disjoint_right.mp (hdisj a a₀ ha) hx₀Q)] using hy a

/-! ### 3. Ordered `DiffLabel`-indexed partitions and Lemmas 4.3-4.5 -/

lemma card_diffLabel (p α k s : ℕ) [Fact p.Prime] :
    Fintype.card (DiffLabel p α k s) = k * p ^ α + s := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp [DiffLabel, ElemAb, ZMod.card, mul_comm]

/-- Ordered Tverberg partition indexed by `DiffLabel p α k s`. -/
def OrderedDiff {d r k p α s : ℕ} (P : Tver.Labels d r → Tver.Pt d)
    (Q : DiffLabel p α k s → Finset (Tver.Labels d r)) : Prop :=
  (∀ c, (Q c).Nonempty) ∧
  (∀ c1 c2, c1 ≠ c2 → Disjoint (Q c1) (Q c2)) ∧
  (∀ x, ∃ c, x ∈ Q c) ∧
  (∃ y, ∀ c, y ∈ convexHull ℝ (P '' (Q c : Set (Tver.Labels d r))))

/-- Unique label of vertex `x` in an ordered partition `Q`. -/
def labelOf {d r k p α s : ℕ} {P : Tver.Labels d r → Tver.Pt d}
    {Q : DiffLabel p α k s → Finset (Tver.Labels d r)} (hQ : OrderedDiff P Q)
    (x : Tver.Labels d r) : DiffLabel p α k s :=
  Classical.choose (hQ.2.2.1 x)

lemma mem_labelOf {d r k p α s : ℕ} {P : Tver.Labels d r → Tver.Pt d}
    {Q : DiffLabel p α k s → Finset (Tver.Labels d r)} (hQ : OrderedDiff P Q)
    (x : Tver.Labels d r) : x ∈ Q (labelOf hQ x) :=
  Classical.choose_spec (hQ.2.2.1 x)

lemma labelOf_eq_iff {d r k p α s : ℕ} {P : Tver.Labels d r → Tver.Pt d}
    {Q : DiffLabel p α k s → Finset (Tver.Labels d r)} (hQ : OrderedDiff P Q)
    (x : Tver.Labels d r) (c : DiffLabel p α k s) :
    labelOf hQ x = c ↔ x ∈ Q c :=
  ⟨fun h => h ▸ mem_labelOf hQ x, fun hx => by
    by_contra hne; exact Finset.disjoint_left.mp (hQ.2.1 _ _ hne) (mem_labelOf hQ x) hx⟩

lemma card_orderedDiff {d r k p α s : ℕ} [Fact p.Prime] (hr_eq : r = k * p ^ α + s)
    (P : Tver.Labels d r → Tver.Pt d) :
    (Finset.univ.filter (OrderedDiff (k := k) (p := p) (α := α) (s := s) P)).card =
      r.factorial * Tver.countT r P := by
  let eLab : DiffLabel p α k s ≃ Fin r :=
    Fintype.equivFinOfCardEq ((card_diffLabel p α k s).trans hr_eq.symm)
  let φ : (DiffLabel p α k s → Finset (Tver.Labels d r)) ≃
      (Fin r → Finset (Tver.Labels d r)) :=
    { toFun := fun Q i => Q (eLab.symm i)
      invFun := fun Q' c => Q' (eLab c)
      left_inv := fun Q => by funext c; simp
      right_inv := fun Q' => by funext i; simp }
  have hiff : ∀ Q, OrderedDiff P Q ↔ Tver.ordered P (φ Q) := by
    intro Q
    refine ⟨fun ⟨hne, hdisj, hcov, y, hy⟩ =>
      ⟨fun i => hne _, fun i j hij => hdisj _ _ fun h => hij (eLab.symm.injective h),
        fun x => let ⟨c, hc⟩ := hcov x; ⟨eLab c, by simpa [φ] using hc⟩,
        y, fun i => hy _⟩,
      fun ⟨hne, hdisj, hcov, y, hy⟩ =>
      ⟨fun c => by simpa [φ] using hne (eLab c),
        fun c1 c2 hc => by simpa [φ] using hdisj (eLab c1) (eLab c2) fun h => hc (eLab.injective h),
        fun x => let ⟨i, hi⟩ := hcov x; ⟨eLab.symm i, hi⟩,
        y, fun c => by simpa [φ] using hy (eLab c)⟩⟩
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquiv φ hiff),
    ← Nat.card_eq_fintype_card, ← Set.ncard_ofPred, Tver.count_ordered]

/-- Compatibility of a `DiffLabel`-indexed partition `Q` with shift tuple `h`. -/
def Compat {n p α k s : ℕ} [Fact p.Prime]
    (h : MatchIdx n → ElemAb p α) (Q : DiffLabel p α k s → Finset (Fin n)) : Prop :=
  ∀ (j : MatchIdx n) (c1 c2 : DiffLabel p α k s),
    matchLeft j ∈ Q c1 → matchRight j ∈ Q c2 →
    DiffRel ((stdGenSet p α).image (· + h j)) c1 c2

lemma compat_iff_labelOf {d r k p α s : ℕ} [Fact p.Prime]
    {P : Tver.Labels d r → Tver.Pt d}
    {Q : DiffLabel p α k s → Finset (Tver.Labels d r)} (hQ : OrderedDiff P Q)
    (h : MatchIdx ((r - 1) * (d + 1) + 1) → ElemAb p α) :
    Compat h Q ↔ ∀ j : MatchIdx ((r - 1) * (d + 1) + 1),
      DiffRel ((stdGenSet p α).image (· + h j))
        (labelOf hQ (matchLeft j)) (labelOf hQ (matchRight j)) :=
  ⟨fun hc j => hc j _ _ (mem_labelOf hQ _) (mem_labelOf hQ _),
   fun hc j c1 c2 h1 h2 => by
     rw [← (labelOf_eq_iff hQ _ c1).mpr h1, ← (labelOf_eq_iff hQ _ c2).mpr h2]
     exact hc j⟩

/-- Translation action of `ElemAb p α` on `DiffLabel`-indexed partitions. -/
def shiftQ {n p α k s : ℕ} (g : ElemAb p α)
    (Q : DiffLabel p α k s → Finset (Fin n)) : DiffLabel p α k s → Finset (Fin n) :=
  fun c => Q (g +ᵥ c)

lemma orderedDiff_shiftQ {d r k p α s : ℕ} {P : Tver.Labels d r → Tver.Pt d}
    {Q : DiffLabel p α k s → Finset (Tver.Labels d r)}
    (hQ : OrderedDiff P Q) (g : ElemAb p α) : OrderedDiff P (shiftQ g Q) := by
  obtain ⟨hne, hdisj, hcov, y, hy⟩ := hQ
  refine ⟨fun c => hne _, fun c1 c2 hc => hdisj _ _ fun h => hc ?_, fun x => ?_, y, fun c => hy _⟩
  · have h' := congrArg ((-g) +ᵥ ·) h; simpa [← add_vadd] using h'
  · obtain ⟨c, hc⟩ := hcov x; exact ⟨(-g) +ᵥ c, by simpa [shiftQ, ← add_vadd] using hc⟩

lemma compat_shiftQ {n p α k s : ℕ} [Fact p.Prime]
    {h : MatchIdx n → ElemAb p α} {Q : DiffLabel p α k s → Finset (Fin n)}
    (hC : Compat h Q) (g : ElemAb p α) : Compat h (shiftQ g Q) :=
  fun j c1 c2 h1 h2 => (diffRel_vadd _ g c1 c2).mp (hC j (g +ᵥ c1) (g +ᵥ c2) h1 h2)

lemma shiftQ_injective {d r k p α s : ℕ} (hk : 1 ≤ k) {P : Tver.Labels d r → Tver.Pt d}
    {Q : DiffLabel p α k s → Finset (Tver.Labels d r)} (hQ : OrderedDiff P Q) :
    Function.Injective (fun g : ElemAb p α => shiftQ g Q) := by
  intro g1 g2 heq
  let c₀ : DiffLabel p α k s := Sum.inl (0, ⟨0, hk⟩)
  obtain ⟨x, hx⟩ := hQ.1 (g1 +ᵥ c₀)
  have hQeq : Q (g1 +ᵥ c₀) = Q (g2 +ᵥ c₀) := congrFun heq c₀
  have hx2 : x ∈ Q (g2 +ᵥ c₀) := hQeq ▸ hx
  have hlab : g1 +ᵥ c₀ = g2 +ᵥ c₀ := by
    by_contra hne; exact Finset.disjoint_left.mp (hQ.2.1 _ _ hne) hx hx2
  simp only [c₀, vadd_diffLabel_inl, add_zero, Sum.inl.injEq, Prod.mk.injEq] at hlab
  exact hlab.1

/-- Lemma 4.3: for generic `P`, every shift `h` has at least `p ^ α` compatible partitions. -/
lemma lemma43_shift_fiber_ge {d r k p α s : ℕ} [Fact p.Prime]
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hr_eq : r = k * p ^ α + s)
    {P : Tver.Labels d r → Tver.Pt d} (hgen : IsGeneric d r hr P)
    (h : MatchIdx ((r - 1) * (d + 1) + 1) → ElemAb p α)
    (hface : HasTverbergDiffFace (d := d) (r := r) (k := k) (p := p) (α := α) (s := s) P h) :
    p ^ α ≤ ((Finset.univ.filter (OrderedDiff (k := k) (p := p) (α := α) (s := s) P)).filter
      (Compat h)).card := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨F, hF, y, hy⟩ := hface
  let Q₀ : DiffLabel p α k s → Finset (Tver.Labels d r) := faceBlock F
  have hdisj₀ : ∀ c1 c2, c1 ≠ c2 → Disjoint (Q₀ c1) (Q₀ c2) := by
    intro c1 c2 hne; rw [Finset.disjoint_left]; intro x h1 h2
    exact hne (hF.2.1 (x, c1) ((mem_faceBlock F c1 x).mp h1) (x, c2)
      ((mem_faceBlock F c2 x).mp h2) rfl)
  let eLab : DiffLabel p α k s ≃ Fin r :=
    Fintype.equivFinOfCardEq ((card_diffLabel p α k s).trans hr_eq.symm)
  have hcov := generic_tuple_cover_and_card hr hgen
    (Q := fun i => Q₀ (eLab.symm i))
    (fun a b hab => hdisj₀ _ _ fun hc => hab (eLab.symm.injective hc))
    ⟨y, fun a => by simpa [Q₀, coe_faceBlock] using hy (eLab.symm a)⟩
  have hQ₀ : OrderedDiff P Q₀ :=
    ⟨fun c => by simpa using hcov.1 (eLab c), hdisj₀,
     fun x => let ⟨a, ha⟩ := hcov.2.1 x; ⟨eLab.symm a, ha⟩,
     y, fun c => by simpa [Q₀, coe_faceBlock] using hy c⟩
  have hC₀ : Compat h Q₀ := fun j c1 c2 h1 h2 =>
    hF.2.2 j c1 c2 ((mem_faceBlock F c1 _).mp h1) ((mem_faceBlock F c2 _).mp h2)
  rw [Finset.filter_filter, ← Fintype.card_subtype]
  have hcardG : p ^ α = Fintype.card (ElemAb p α) := by simp [ElemAb, ZMod.card]
  rw [hcardG]
  exact Fintype.card_le_of_injective
    (fun g : ElemAb p α => ⟨shiftQ g Q₀, orderedDiff_shiftQ hQ₀ g, compat_shiftQ hC₀ g⟩)
    (fun g1 g2 heq => shiftQ_injective hk hQ₀ (congrArg Subtype.val heq))

/-- Number of matched pairs with both endpoints in block orbits (`Sum.inl`). -/
def blockPairCount {d r k p α s : ℕ} {P : Tver.Labels d r → Tver.Pt d}
    {Q : DiffLabel p α k s → Finset (Tver.Labels d r)} (hQ : OrderedDiff P Q) : ℕ :=
  (Finset.univ.filter fun j : MatchIdx ((r - 1) * (d + 1) + 1) =>
    (labelOf hQ (matchLeft j)).isLeft ∧ (labelOf hQ (matchRight j)).isLeft).card

/-- Lemma 4.4: upper bound on the number of shifts `h` compatible with an ordered partition `Q`. -/
lemma lemma44_compat_shifts_le {d r k p α s : ℕ} [Fact p.Prime]
    {P : Tver.Labels d r → Tver.Pt d}
    {Q : DiffLabel p α k s → Finset (Tver.Labels d r)} (hQ : OrderedDiff P Q) :
    (Finset.univ.filter fun h : MatchIdx ((r - 1) * (d + 1) + 1) → ElemAb p α =>
      Compat h Q).card ≤
      (α + 1) ^ blockPairCount hQ *
      (p ^ α) ^ (((r - 1) * (d + 1) + 1) / 2 - blockPairCount hQ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let n := (r - 1) * (d + 1) + 1
  let A : MatchIdx n → Finset (ElemAb p α) := fun j =>
    Finset.univ.filter fun t : ElemAb p α =>
      DiffRel ((stdGenSet p α).image (· + t))
        (labelOf hQ (matchLeft j)) (labelOf hQ (matchRight j))
  have hpi : (Finset.univ.filter fun h : MatchIdx n → ElemAb p α => Compat h Q) =
      Fintype.piFinset A := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A,
      compat_iff_labelOf hQ]
    rfl
  rw [hpi, Fintype.card_piFinset]
  let Ppair : MatchIdx n → Prop := fun j =>
    (labelOf hQ (matchLeft j)).isLeft ∧ (labelOf hQ (matchRight j)).isLeft
  let B := Finset.univ.filter Ppair
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ Ppair]
  have hB : ∀ j ∈ B, (A j).card ≤ α + 1 := by
    intro j hj; obtain ⟨hl, hr'⟩ := (Finset.mem_filter.mp hj).2
    cases h1 : labelOf hQ (matchLeft j) with
    | inr _ => simp [h1] at hl
    | inl x1 =>
      cases h2 : labelOf hQ (matchRight j) with
      | inr _ => simp [h2] at hr'
      | inl x2 =>
        rcases x1 with ⟨u1, ι1⟩; rcases x2 with ⟨u2, ι2⟩
        have hc : (A j).card = (stdGenSet p α).card := by
          simp only [A, h1, h2]; exact card_diffRel_translate_inl (stdGenSet p α) u1 u2 ι1 ι2
        exact hc ▸ card_stdGenSet_le p α
  have hNB : ∀ j ∈ Finset.univ.filter (fun j => ¬ Ppair j), (A j).card = p ^ α := by
    intro j hj; have hnot := (Finset.mem_filter.mp hj).2
    have hfix : (∃ ℓ, labelOf hQ (matchLeft j) = Sum.inr ℓ) ∨
        (∃ ℓ, labelOf hQ (matchRight j) = Sum.inr ℓ) := by
      cases h1 : labelOf hQ (matchLeft j) with
      | inr ℓ => exact Or.inl ⟨ℓ, rfl⟩
      | inl _ =>
        cases h2 : labelOf hQ (matchRight j) with
        | inr ℓ => exact Or.inr ⟨ℓ, rfl⟩
        | inl _ => exact absurd ⟨by simp [h1], by simp [h2]⟩ hnot
    simpa [A, ElemAb, ZMod.card] using card_diffRel_translate_fixed (stdGenSet p α)
      (labelOf hQ (matchLeft j)) (labelOf hQ (matchRight j)) hfix
  have hNBcard : (Finset.univ.filter fun j => ¬ Ppair j).card = n / 2 - B.card := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (MatchIdx n))) Ppair
    simp only [Finset.card_univ, Fintype.card_fin] at hadd
    change B.card + _ = n / 2 at hadd; omega
  have hBcard : B.card = blockPairCount hQ := rfl
  rw [Finset.prod_congr rfl hNB, Finset.prod_const, hNBcard, hBcard]
  have hBle : ∏ j ∈ B, (A j).card ≤ (α + 1) ^ blockPairCount hQ := by
    refine (Finset.prod_le_prod hB).trans ?_
    rw [Finset.prod_const, hBcard]
  exact Nat.mul_le_mul_right _ hBle

/-- Lemma 4.5: lower bound on doubly-block-labeled matching pairs when fixed blocks have size
    at most `d + 1`. -/
lemma lemma45_blockPairCount_ge {d r k p α s : ℕ} (hs : 2 * s ≤ r - 1)
    {P : Tver.Labels d r → Tver.Pt d}
    {Q : DiffLabel p α k s → Finset (Tver.Labels d r)} (hQ : OrderedDiff P Q)
    (hcard : ∀ ℓ : Fin s, (Q (Sum.inr ℓ)).card ≤ d + 1) :
    ((r - 1 - 2 * s) * (d + 1) + 1) / 2 ≤ blockPairCount hQ := by
  let n := (r - 1) * (d + 1) + 1
  let FixedV : Finset (Fin n) := Finset.univ.filter fun x => (labelOf hQ x).isRight
  have hFixCard : FixedV.card ≤ s * (d + 1) := by
    have hsub : FixedV ⊆ Finset.univ.biUnion fun ℓ : Fin s => Q (Sum.inr ℓ) := by
      intro x hx; have hR := (Finset.mem_filter.mp hx).2
      cases hlab : labelOf hQ x with
      | inl _ => simp [hlab] at hR
      | inr ℓ =>
        exact Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ _, (labelOf_eq_iff hQ x _).mp hlab⟩
    calc FixedV.card ≤ (Finset.univ.biUnion fun ℓ : Fin s => Q (Sum.inr ℓ)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ ℓ : Fin s, (Q (Sum.inr ℓ)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ℓ : Fin s, (d + 1) := Finset.sum_le_sum fun ℓ _ => hcard ℓ
      _ = s * (d + 1) := by simp
  let LFix : Finset (MatchIdx n) := Finset.univ.filter fun j => matchLeft j ∈ FixedV
  let RFix : Finset (MatchIdx n) := Finset.univ.filter fun j => matchRight j ∈ FixedV
  have hLR : LFix.card + RFix.card ≤ FixedV.card := by
    have hLinj : Function.Injective (matchLeft (n := n)) := fun j1 j2 h => by
      have hv := congrArg Fin.val h; simp only [matchLeft] at hv; exact Fin.ext (by omega)
    have hRinj : Function.Injective (matchRight (n := n)) := fun j1 j2 h => by
      have hv := congrArg Fin.val h; simp only [matchRight] at hv; exact Fin.ext (by omega)
    have hdisj : Disjoint (LFix.image matchLeft) (RFix.image matchRight) := by
      rw [Finset.disjoint_left]; intro x hxL hxR
      obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hxL
      obtain ⟨j2, _, hEq⟩ := Finset.mem_image.mp hxR
      exact matchLeft_ne_matchRight j1 j2 hEq.symm
    have hsub : LFix.image matchLeft ∪ RFix.image matchRight ⊆ FixedV := by
      intro x hx
      rcases Finset.mem_union.mp hx with hL | hR
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hL; exact (Finset.mem_filter.mp hj).2
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hR; exact (Finset.mem_filter.mp hj).2
    rw [← Finset.card_image_of_injective LFix hLinj, ← Finset.card_image_of_injective RFix hRinj,
      ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hpt : ∀ j : MatchIdx n,
      1 ≤ (if (labelOf hQ (matchLeft j)).isLeft ∧ (labelOf hQ (matchRight j)).isLeft then 1 else 0) +
          (if matchLeft j ∈ FixedV then 1 else 0) + (if matchRight j ∈ FixedV then 1 else 0) := by
    intro j
    cases h1 : labelOf hQ (matchLeft j) <;> cases h2 : labelOf hQ (matchRight j) <;>
      simp [FixedV, h1, h2]
  have hsum : n / 2 ≤ blockPairCount hQ + LFix.card + RFix.card := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (MatchIdx n))) => hpt j
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    exact h1
  have hdecomp : n = (r - 1 - 2 * s) * (d + 1) + 1 + 2 * (s * (d + 1)) := by
    have hrsub : r - 1 = (r - 1 - 2 * s) + 2 * s := by omega
    calc n = ((r - 1 - 2 * s) + 2 * s) * (d + 1) + 1 := by rw [← hrsub]
      _ = (r - 1 - 2 * s) * (d + 1) + 1 + 2 * (s * (d + 1)) := by ring
  have hdiv : n / 2 = ((r - 1 - 2 * s) * (d + 1) + 1) / 2 + s * (d + 1) := by
    rw [hdecomp, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  omega

private lemma add_one_le_prime_pow {p α : ℕ} (hp : Nat.Prime p) : α + 1 ≤ p ^ α := by
  have h2 : α + 1 ≤ 2 ^ α := by
    induction α with
    | zero => simp
    | succ m ih =>
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [pow_succ]; omega
  exact h2.trans (Nat.pow_le_pow_left hp.two_le α)

/-! ### 4. Double counting for generic `P` and closure to all `P` -/

lemma blagojevic_generic {d r k p α s : ℕ} [Fact p.Prime]
    (hr : 3 ≤ r) (hk : 1 ≤ k) (hr_eq : r = k * p ^ α + s) (hs : 2 * s ≤ r - 1)
    {P : Tver.Labels d r → Tver.Pt d} (hgen : IsGeneric d r (by omega) P)
    (hface : ∀ h : MatchIdx ((r - 1) * (d + 1) + 1) → ElemAb p α,
      HasTverbergDiffFace (d := d) (r := r) (k := k) (p := p) (α := α) (s := s) P h) :
    p ^ α * (p ^ α) ^ (((r - 1 - 2 * s) * (d + 1) + 1) / 2) ≤
      (α + 1) ^ (((r - 1 - 2 * s) * (d + 1) + 1) / 2) *
      r.factorial * Tver.countT r P := by
  have hp : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let n := (r - 1) * (d + 1) + 1
  let m := n / 2
  let e := ((r - 1 - 2 * s) * (d + 1) + 1) / 2
  let Tord := Finset.univ.filter (OrderedDiff (k := k) (p := p) (α := α) (s := s) P)
  let eLab : DiffLabel p α k s ≃ Fin r :=
    Fintype.equivFinOfCardEq ((card_diffLabel p α k s).trans hr_eq.symm)
  have hlower : p ^ α * (p ^ α) ^ m ≤
      ∑ h : MatchIdx n → ElemAb p α, (Tord.filter (Compat h)).card := by
    have hcardH : Fintype.card (MatchIdx n → ElemAb p α) = (p ^ α) ^ m := by
      simp [ElemAb, ZMod.card, m]
    calc p ^ α * (p ^ α) ^ m = ∑ _h : MatchIdx n → ElemAb p α, p ^ α := by
          rw [Finset.sum_const, Finset.card_univ, hcardH, smul_eq_mul, mul_comm]
      _ ≤ ∑ h : MatchIdx n → ElemAb p α, (Tord.filter (Compat h)).card :=
          Finset.sum_le_sum fun h _ => lemma43_shift_fiber_ge (by omega) hk hr_eq hgen h (hface h)
  have hswap : (∑ h : MatchIdx n → ElemAb p α, (Tord.filter (Compat h)).card) =
      ∑ Q ∈ Tord, (Finset.univ.filter fun h : MatchIdx n → ElemAb p α => Compat h Q).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hterm : ∀ Q ∈ Tord,
      (Finset.univ.filter fun h : MatchIdx n → ElemAb p α => Compat h Q).card * (p ^ α) ^ e ≤
        (α + 1) ^ e * (p ^ α) ^ m := by
    intro Q hQmem
    have hQ : OrderedDiff P Q := (Finset.mem_filter.mp hQmem).2
    have hcards := (generic_tuple_cover_and_card (by omega) hgen
      (Q := fun i => Q (eLab.symm i))
      (fun a b hab => hQ.2.1 _ _ fun hc => hab (eLab.symm.injective hc))
      (let ⟨y, hy⟩ := hQ.2.2.2; ⟨y, fun a => hy (eLab.symm a)⟩)).2.2
    let X := blockPairCount hQ
    have heX : e ≤ X := lemma45_blockPairCount_ge hs hQ fun ℓ => by simpa using hcards (eLab (Sum.inr ℓ))
    have hXm : X ≤ m := (Finset.card_filter_le _ _).trans (by simp [m, n])
    have hpow : (α + 1) ^ X = (α + 1) ^ e * (α + 1) ^ (X - e) := by
      rw [← pow_add, Nat.add_sub_of_le heX]
    have hexp : (X - e) + (m - X) + e = m := by omega
    calc (Finset.univ.filter fun h : MatchIdx n → ElemAb p α => Compat h Q).card * (p ^ α) ^ e
        ≤ ((α + 1) ^ X * (p ^ α) ^ (m - X)) * (p ^ α) ^ e :=
          Nat.mul_le_mul_right _ (lemma44_compat_shifts_le hQ)
      _ = (α + 1) ^ e * ((α + 1) ^ (X - e) * ((p ^ α) ^ (m - X) * (p ^ α) ^ e)) := by
          rw [hpow]; ring
      _ ≤ (α + 1) ^ e * ((p ^ α) ^ (X - e) * ((p ^ α) ^ (m - X) * (p ^ α) ^ e)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left (add_one_le_prime_pow hp) _))
      _ = (α + 1) ^ e * (p ^ α) ^ m := by rw [← pow_add, ← pow_add, ← add_assoc, hexp]
  have hmul : (p ^ α * (p ^ α) ^ e) * (p ^ α) ^ m ≤ ((α + 1) ^ e * Tord.card) * (p ^ α) ^ m := by
    calc (p ^ α * (p ^ α) ^ e) * (p ^ α) ^ m = (p ^ α * (p ^ α) ^ m) * (p ^ α) ^ e := by ring
      _ ≤ (∑ h : MatchIdx n → ElemAb p α, (Tord.filter (Compat h)).card) * (p ^ α) ^ e :=
          Nat.mul_le_mul_right _ hlower
      _ = ∑ Q ∈ Tord, (Finset.univ.filter fun h : MatchIdx n → ElemAb p α => Compat h Q).card *
            (p ^ α) ^ e := by rw [hswap, Finset.sum_mul]
      _ ≤ ∑ _Q ∈ Tord, (α + 1) ^ e * (p ^ α) ^ m := Finset.sum_le_sum hterm
      _ = ((α + 1) ^ e * Tord.card) * (p ^ α) ^ m := by simp; ring
  have hclean := Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (Nat.pow_pos hp.pos))
  rw [card_orderedDiff hr_eq P] at hclean
  simpa [e, mul_assoc] using hclean

/-- Complete reduction of Blagojevic Theorem 1.4 to the `k + s >= 2` translated difference-complex
    existence theorem (`HasTverbergDiffFace`). -/
theorem blagojevic_of_gbox
    (d r k p α s : ℕ) (hd : 1 ≤ d) (hr : 3 ≤ r) (hp : Nat.Prime p)
    (hα : 1 ≤ α) (hk : 1 ≤ k) (hr_eq : r = k * p ^ α + s) (hs : 2 * s ≤ r - 1)
    (hgbox : 2 ≤ k + s → ∀ [Fact p.Prime]
      (P : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ)
      (h : MatchIdx ((r - 1) * (d + 1) + 1) → ElemAb p α),
      HasTverbergDiffFace (d := d) (r := r) (k := k) (p := p) (α := α) (s := s) P h)
    (P : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ) :
    p ^ α * (p ^ α) ^ (((r - 1 - 2 * s) * (d + 1) + 1) / 2) ≤
      (α + 1) ^ (((r - 1 - 2 * s) * (d + 1) + 1) / 2) *
      r.factorial * Tver.countT r P := by
  by_cases hks : 2 ≤ k + s
  · have : Fact p.Prime := ⟨hp⟩
    by_contra hnot
    let m := Tver.countT r P + 1
    have hm : { Q : Tver.Labels d r → Tver.Pt d | IsGeneric d r (by omega) Q } ⊆
        { Q : Tver.Labels d r → Tver.Pt d | m ≤ Tver.countT r Q } := by
      intro Q hQ; by_contra hQlt
      have hQle : Tver.countT r Q ≤ Tver.countT r P := Nat.le_of_lt_succ (Nat.lt_of_not_ge hQlt)
      exact hnot ((blagojevic_generic hr hk hr_eq hs hQ (hgbox hks Q)).trans
        (Nat.mul_le_mul_left _ hQle))
    have hmem : P ∈ { Q : Tver.Labels d r → Tver.Pt d | m ≤ Tver.countT r Q } :=
      (Tver.closed_count (ι := Tver.Labels d r) d r m).closure_subset
        (closure_mono hm (dense_isGeneric d r (by omega) P))
    exact Nat.not_succ_le_self (Tver.countT r P) hmem
  · have hk1 : k = 1 := by omega
    have hs0 : s = 0 := by omega
    have hrpa : r = p ^ α := by simpa [hk1, hs0] using hr_eq
    subst hs0; subst hrpa
    have hvh := VH.main d p α hd hp hα P
    have hfac : p ^ α * (p ^ α - 1).factorial = (p ^ α).factorial := by
      cases hpa : p ^ α with
      | zero => exact absurd hpa (pow_ne_zero α hp.ne_zero)
      | succ t => simp [Nat.factorial_succ]
    have hexp : ((p ^ α - 1 - 2 * 0) * (d + 1) + 1) / 2 = VH.exponent d (p ^ α) := by
      simp [VH.exponent]
    rw [hexp]
    calc p ^ α * (p ^ α) ^ VH.exponent d (p ^ α)
        ≤ p ^ α * ((α + 1) ^ VH.exponent d (p ^ α) * (p ^ α - 1).factorial *
            Tver.countT (p ^ α) P) := Nat.mul_le_mul_left _ hvh
      _ = (α + 1) ^ VH.exponent d (p ^ α) * (p ^ α * (p ^ α - 1).factorial) *
            Tver.countT (p ^ α) P := by ring
      _ = (α + 1) ^ VH.exponent d (p ^ α) * (p ^ α).factorial *
            Tver.countT (p ^ α) P := by rw [hfac]

/-- Exact frozen target statement deduced from `HasTverbergDiffFace` for `2 ≤ k + s`. -/
theorem blagojevic_target_of_gbox
    (hgbox : ∀ (d r k p α s : ℕ) [Fact p.Prime],
      1 ≤ d → 3 ≤ r → 1 ≤ α → 1 ≤ k → r = k * p ^ α + s → 2 ≤ k + s →
      ∀ (P : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ)
        (h : MatchIdx ((r - 1) * (d + 1) + 1) → ElemAb p α),
        HasTverbergDiffFace (d := d) (r := r) (k := k) (p := p) (α := α) (s := s) P h) :
    (by
      let TverbergValid :
          (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
            Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
        fun d r P F =>
          F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
          (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
          ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
      let TverbergCount :
          (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
        fun d r P =>
          Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
      exact
        ∀ (d r k p α s : ℕ), 1 ≤ d → 3 ≤ r → Nat.Prime p → 1 ≤ α → 1 ≤ k →
          r = k * p ^ α + s → 2 * s ≤ r - 1 →
          ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
            p ^ α * (p ^ α) ^ (((r - 1 - 2 * s) * (d + 1) + 1) / 2) ≤
              (α + 1) ^ (((r - 1 - 2 * s) * (d + 1) + 1) / 2) *
              r.factorial * TverbergCount d r P) := by
  exact fun d r k p α s hd hr hp hα hk hr_eq hs P =>
    blagojevic_of_gbox d r k p α s hd hr hp hα hk hr_eq hs
      (fun hks hfp => @hgbox d r k p α s hfp hd hr hα hk hr_eq hks) P

end BlagojevicTverberg

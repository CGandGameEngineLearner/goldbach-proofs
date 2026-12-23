import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RegularLocalRing.Defs
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book000
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book007
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book008
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book009
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book011
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book013
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book014
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book015
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book017
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book018
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book019
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book027
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book028
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book029

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.Orthogonality
section
/-!
# Finite detection of orthogonal frames

An induction on rational rank reduces a single valuation to the approximation
theorem at one Archimedean scale. Passing to an ultralimit then gives the finite
families in `exists_finite_orthogonality_test`.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

section

open Set Filter
universe u

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion

open FormalMotion CartierFrame
open ValueField

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (A : Subalgebra k K)
  [Fact (ringChar k).Prime] [PerfectField k]
  [Algebra.FiniteType k A] [IsFractionRing A K]

omit [Fact (ringChar k).Prime] [PerfectField k]
  [Algebra.FiniteType k A] [IsFractionRing A K] in
private lemma contract_caps_map {M : Set K} {v : LogValuation K ValueField}
    (h : ∀ c : CappedMotion A M, c.letter.Contracts v (c.cost v)) (g : ValueField →+o ValueField)
    (c : CappedMotion A M) : c.letter.Contracts (v.map g) (c.cost (v.map g)) := by
  rw [c.cost_map]
  exact (h c).map g

section
variable [CharP K (ringChar k)] [Algebra.EssFiniteType k K]

/-- Contraction of all capped motions forces Abhyankar equality by induction on rational rank. -/
private theorem abhyankar_of_contract_caps
    {M : Set K} (hM : M.Finite) (v : LogValuation K ValueField) :
    ∀ [v.Trivial k], (∀ c : CappedMotion A M, c.letter.Contracts v (c.cost v)) →
    v.IsAbhyankar k := by
  refine LogValuation.isAbhyankar_last_induction
    (fun w => ∀ c : CappedMotion A M, c.letter.Contracts w (c.cost w))
    (enatTrdeg_lt_top k K) (fun _ h g => contract_caps_map A h g) ?_ v
  intro w _ hw R hR hfix hab
  exact isAbhyankar_of_coarsening A hM w hw R hR hfix hab

private lemma exists_eventually_orthogonal_frame
    {M : Set K} (hM : M.Finite) {I : Type u} (v : I → LogValuation K ValueField)
    (ht : ∀ i, (v i).Trivial k) (l : Ultrafilter I)
    (hc : ∀ c : CappedMotion A M, ∀ᶠ i in (l : Filter I), c.letter.Contracts (v i) (c.cost (v i))) :
    ∃ F : CartierFrame A, ∀ᶠ i in (l : Filter I), F.Orthogonal (v i) := by
  obtain ⟨w, hwt, hw⟩ := exists_ultralimit v ht l
  -- All caps contract at the ultralimit, giving Abhyankar.
  have ha : w.IsAbhyankar k := by
    apply abhyankar_of_contract_caps A hM w
    intro c j f
    by_cases hj : c.letter.taylor j f = 0
    · simp [hj]
    have hf : f ≠ 0 := mt (by rintro rfl; exact map_zero _) hj
    rw [w.eq_value hj, w.eq_value hf, ← WithBot.coe_add, WithBot.coe_le_coe]
    exact (hw _ _ ((piecewiseLinear_value _).add (c.piecewiseLinear.nsmul j)) (piecewiseLinear_value f)).mpr
      ((hc c).mono fun _ h => h.value_le hj)
  obtain ⟨x, hx, horth, hxA⟩ := ha.exists_orthogonal_pBasis (ringChar k) A
  obtain ⟨g, hg, hg0, hg'⟩ := exists_denominator A hx
  refine ⟨⟨x, g, hxA, hg, hg0, hx, hg'⟩, ?_⟩
  -- Get shift caps priced at least at full cost. These inequalities,
  -- and these contractions, hold a.e., yielding orthogonality a.e.
  choose c d hd hs hprice using exists_shift_of_orthogonal A hM w hx horth
  have prices : ∀ᶠ i in (l : Filter I), ∀ j,
      (v i).value (x j) - (v i).value (d j) ≤ (c j).cost (v i) :=
    eventually_all.mpr fun j =>
      (hw _ _ ((piecewiseLinear_value _).sub (piecewiseLinear_value _)) (c j).piecewiseLinear).mp (hprice j)
  filter_upwards [prices, eventually_all.mpr (fun j => hc (c j))] with i hi hi'
  apply (logVolumeBound_zero_iff hx).mp
  rw [← smul_zero (Fintype.card (Fin (enatTrdeg k K).toNat))]
  apply logVolumeBound_of_shift hx hs hi'
  intro j
  rw [add_zero, (v i).eq_value (hd j), ← WithBot.coe_add]
  exact ((v i).le_value _).trans (WithBot.coe_le_coe.mpr (sub_le_iff_le_add'.mp (hi j)))

end

/-- Given finite marks, one can select finite sets of capped motions and Cartier frames
uniformly in the valuation. If every selected motion contracts at its cap, a selected
frame is orthogonal. -/
theorem exists_finite_orthogonality_test (M : Set K) (hM : M.Finite) :
    ∃ S : Set (CappedMotion A M), ∃ Z : Set (CartierFrame A),
      S.Finite ∧ Z.Finite ∧ ∀ v : LogValuation K ValueField, v.Trivial k →
        (∀ c ∈ S, c.letter.Contracts v (c.cost v)) →
        ∃ F ∈ Z, F.Orthogonal v := by
  have := charP_of_injective_algebraMap (algebraMap k K).injective (ringChar k)
  have := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  have := Algebra.EssFiniteType.comp k A K
  classical
  by_contra! bad
  let I := Finset (CappedMotion A M) × Finset (CartierFrame A)
  choose v ht hc hfail using fun i : I => bad i.1 i.2 i.1.finite_toSet i.2.finite_toSet
  let l := Ultrafilter.of (atTop (α := I))
  have tails (i : I) : ∀ᶠ j in (l : Filter I), i ≤ j :=
    (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  obtain ⟨F, orthogonal⟩ := exists_eventually_orthogonal_frame A hM v ht l
    (fun c => (tails ({c}, ∅)).mono fun i hi => hc i c (hi.1 (Finset.mem_singleton_self _)))
  obtain ⟨i, hg, hi⟩ := (orthogonal.and (tails (∅, {F}))).exists
  exact hfail i F (hi.2 (Finset.mem_singleton_self _)) hg

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.Orthogonality


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.Extension
section
/-!
# Simultaneous extension by iteration

`exists_refinement` obtains compatible refinements from local approximation.
In each round we adjoin finitely many motions, adjust their costs and pass to the
orbit valuation. Additional marks record the costs and the growth of symbol height.

Every refinement after the round is still a refinement of the original family.
Where no adapted Cartier frame has been found, the new marks strictly increase
the symbol height. This height is bounded by the transcendence degree of the
function field. Transferring the resulting frames back along the successive orbits
ensures that each denominator has the same value before and after refinement.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

universe u
namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

/-! ## Refinements with common maximum formulas

The marks and the contraction inequalities are preserved. Each refined value
has a common maximum formula in the valuation entries with motion costs as
parameters.
-/

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Initial valuations with marked elements and contracting motions carrying
valuation-dependent costs. The refinement theorem assumes that the motion index
type `ι` is finite. -/
structure ExtensionData (A : Subalgebra k K) (ι X : Type u) where
  valuation : X → LogValuation K ValueField
  marks : Set K
  letters : ι → FormalMotion A
  cost : X → ι → ValueField
  trivial : ∀ x, (valuation x).Trivial k
  marks_finite : marks.Finite
  marks_sub : marks ⊆ (A : Set K)
  contracts : ∀ x i, (letters i).Contracts (valuation x) (cost x i)
  algebraic : ∀ i, (letters i).IsAlgebraic
  cutoff : ∀ i, (letters i).HasCutoff Set.univ valuation (fun x => cost x i) marks

namespace ExtensionData

variable {A : Subalgebra k K} {ι X : Type u}

/-- Allowed parameters for common-max formulas. -/
def costParameters (b : ExtensionData A ι X) : Set (X → ValueField) :=
  Set.range (fun i x => b.cost x i)

/-- The output family refines the input, with a formula for each entry. -/
structure Refines (b : ExtensionData A ι X) (g : X → LogValuation K ValueField) : Prop where
  leOn : ∀ x, (b.valuation x).LeOn A (g x)
  eqOn_marks : ∀ x, Set.EqOn (b.valuation x) (g x) b.marks
  contracts : ∀ x i, (b.letters i).Contracts (g x) (b.cost x i)
  commonMax : ∀ f, CommonMax Set.univ b.costParameters (entries A b.valuation) (entries A g) (entries A g f)

theorem refines_self (b : ExtensionData A ι X) : b.Refines b.valuation where
  leOn _ := .refl
  eqOn_marks _ := Set.eqOn_refl ..
  contracts := b.contracts
  commonMax := TropicalBounds.entry

theorem Refines.trivial {b : ExtensionData A ι X} {g} (h : b.Refines g) (x) : (g x).Trivial k :=
  (h.leOn x).trivial (b.trivial x)

end ExtensionData

end

open Set FormalMotion

variable {k K ι X : Type u} [Field k] [Field K] [Algebra k K]
  {A : Subalgebra k K}

/-! ## Tracking caps

Each cost depends on finitely many coordinate ring values. Adding these
elements to the marks preserves the costs under further refinements.
-/

/-- The cap is a piecewise linear expression in the values of elements of `L`. -/
private def DeterminedByMarks (L : Set K) (c : LogValuation K ValueField → ValueField) : Prop :=
  PiecewiseLinear univ ((fun f (v : LogValuation K ValueField) => v.value f) '' L) c

private lemma DeterminedByMarks.agree {L : Set K} {c} (h : DeterminedByMarks L c)
    {v w : LogValuation K ValueField}
    (he : EqOn v w L) : c v = c w := by
  induction h with
  | zero => rfl
  | param hp =>
    obtain ⟨f, hf, rfl⟩ := hp
    simp only [LogValuation.value, he hf]
  | add _ _ ha hb => exact congrArg₂ _ ha hb
  | max _ _ ha hb => exact congrArg₂ _ ha hb
  | smul _ q ha => exact congrArg (q • ·) ha
  | congr _ eq ha => exact (eq trivial).symm.trans (ha.trans (eq trivial))

private lemma exists_marks_determining_costs [IsFractionRing A K]
    {M : Set K} {S : Set (CappedMotion A M)} (hS : S.Finite)
    {H : Set K} (hH : H.Finite) (hA : H ⊆ (A : Set K)) :
    ∃ L : Set K, H ⊆ L ∧ L.Finite ∧ L ⊆ (A : Set K) ∧
      ∀ p ∈ S, DeterminedByMarks L p.cost := by
  let z := fun f (v : LogValuation K ValueField) => v.value f
  have hv (f : K) : PiecewiseLinear univ (∅ ∪ z '' (A : Set K)) (z f) :=
    piecewiseLinear_of_valueOn A (v := id) (fun _ hf => .param (Or.inr ⟨_, hf, rfl⟩)) f
  have hall : ∀ c ∈ CappedMotion.cost '' S, PiecewiseLinear univ (∅ ∪ z '' (A : Set K)) c := by
    rintro _ ⟨p, -, rfl⟩
    apply p.piecewiseLinear.rebase
    rintro _ ⟨f, rfl⟩
    exact hv f
  obtain ⟨N, hNA, hN, h⟩ := PiecewiseLinear.finiteDepend (hS.image _) hall
  rw [empty_union] at h
  exact ⟨H ∪ N, subset_union_left, hH.union hN, union_subset hA hNA, fun p hp =>
    (h _ ⟨p, hp, rfl⟩).mono_params (image_mono subset_union_right)⟩

private lemma DeterminedByMarks.cutoff {b : ExtensionData A ι X} {p : CappedMotion A b.marks} {L : Set K}
    (h : DeterminedByMarks L p.cost) :
    p.letter.HasCutoff univ b.valuation (fun x => p.cost (b.valuation x)) L := by
  intro n f hf
  obtain ⟨N, hN⟩ := p.cutoff f hf
  refine ⟨N, fun x _ v hle he j hj => ?_⟩
  simp only [h.agree he]
  exact hN v (hle.trivial (b.trivial x)) v .refl (fun _ _ => rfl) j hj

private lemma DeterminedByMarks.commonMax {L : Set K} {c} (h : DeterminedByMarks L c)
    (b : ExtensionData A ι X) (hA : L ⊆ (A : Set K)) {g : X → LogValuation K ValueField}
    (he : ∀ x, EqOn (b.valuation x) (g x) L) :
    CommonMax univ b.costParameters (entries A b.valuation) (entries A g) (fun x => c (b.valuation x)) := by
  apply PiecewiseLinear.pullback_commonMax (r := b.valuation) h (fun _ _ => trivial)
  rintro _ ⟨f, hf, rfl⟩
  refine (TropicalBounds.entry (⟨f, hA hf⟩ : A)).weaken_right fun x _ => ?_
  change (g x).value f ≤ (b.valuation x).value f
  simp only [LogValuation.value, he x hf, le_refl]

/-! ## A round of the algorithm -/

variable [IsFractionRing A K] [Algebra.FiniteType k A] [PerfectField k] [Fact (ringChar k).Prime]

/-- Assemble a new problem, preserving solvability and enabling progress. -/
private lemma refinement_step
    [Finite ι] (b : ExtensionData A ι X) :
    ∃ (κ : Type u) (_ : Finite κ) (q : ExtensionData A κ X) (Z : Set (CartierFrame A)),
      Z.Finite ∧ OrbitOn univ q.letters b.valuation q.cost q.valuation ∧
      ∀ g (hg : q.Refines g), b.Refines g ∧ ∀ x,
        symbolHeight k (g x) (hg.trivial x) b.marks + 1 ≤ symbolHeight k (g x) (hg.trivial x) q.marks ∨
        ∃ F ∈ Z, F.IsAdaptedPair (q.valuation x) (g x) := by
  -- Choose candidates, and mark for their costs as well as denominators.
  obtain ⟨S, Z, hS, hZ, detect⟩ :=
    CappedMotion.exists_finite_orthogonality_test A b.marks b.marks_finite
  obtain ⟨L, hsub, hL, hA, hr⟩ :=
    exists_marks_determining_costs hS (b.marks_finite.union (hZ.image CartierFrame.denominator))
      (union_subset b.marks_sub (image_subset_iff.mpr fun F _ => F.denominator_mem))
  have hM : b.marks ⊆ L := subset_union_left.trans hsub
  -- Keep the original costs and insert the maximal admissible new costs.
  let σ : ι ⊕ S → FormalMotion A := Sum.elim b.letters (fun p => p.val.letter)
  let c : X → ι ⊕ S → ValueField :=
    fun x => Sum.elim (b.cost x) (fun p => p.val.cost (b.valuation x))
  have hp : ∀ i, (σ i).IsAlgebraic
    | .inl i => b.algebraic i
    | .inr p => p.val.algebraic
  have hc : ∀ i, (σ i).HasCutoff univ b.valuation (fun x => c x i) L
    | .inl i => FormalMotion.HasCutoff.mono (b.cutoff i) (fun _ _ => .refl)
        (fun _ _ _ _ => rfl) (fun _ _ => le_rfl) hM
    | .inr p => (hr _ p.prop).cutoff
  let new : ι ⊕ S → Prop := Sum.elim (fun _ => False) (fun _ => True)
  have hold (x) : ∀ i, ¬ new i → (σ i).Contracts (b.valuation x) (c x i)
    | .inl i, _ => b.contracts x i
    | .inr _, h => (h trivial).elim
  have : Finite S := hS
  obtain ⟨d, μ, N, h⟩ := exists_adjustedCosts new σ b.valuation c L hL hA hold hp hc
  -- Our new problem.
  have hle (x) : (b.valuation x).LeOn A (μ x) := h.orbit.leOn trivial
  let q : ExtensionData A (ι ⊕ S) X :=
    { valuation := μ
      marks := N
      letters := σ
      cost := d
      trivial := fun x => (hle x).trivial (b.trivial x)
      marks_finite := h.marks_finite
      marks_sub := h.marks_subset
      contracts := fun x => (h.orbit.isOrbit (mem_univ x)).contracts
      algebraic := hp
      cutoff := fun i => FormalMotion.HasCutoff.mono (hc i) (fun x _ => hle x) (fun x _ => h.eqOn_marks x)
        (fun x _ => h.cost_le x i) h.marks_mono }
  refine ⟨_, inferInstance, q, Z, hZ, h.orbit, fun g hg => ?_⟩
  have eq (x) : EqOn (b.valuation x) (g x) L :=
    (h.eqOn_marks x).trans ((hg.eqOn_marks x).mono h.marks_mono)
  have con (x i) : (σ i).Contracts (g x) (d x i) := hg.contracts x i
  constructor
  · -- We still have a refinement. Rebase the common-max formulas.
    refine ⟨fun x => (hle x).trans (hg.leOn x), fun x => (eq x).mono hM, ?_, ?_⟩
    · intro x i
      have t : d x (.inl i) = b.cost x i := h.cost_eq x _ id
      exact t ▸ con x (.inl i)
    · intro f
      have commonMax (i) :
          CommonMax univ b.costParameters (entries A b.valuation) (entries A g) (fun x => c x i) := by
        cases i with
        | inl i => exact .param ⟨i, rfl⟩
        | inr p => exact (hr _ p.prop).commonMax b hA eq
      have cm' := h.commonMax g hg.eqOn_marks con _ commonMax
      refine (hg.commonMax f).rebase ?_ (h.orbit.tropicalBounds cm' fun _ _ => con _)
      rintro _ ⟨i, rfl⟩
      exact cm' i
  · intro x
    have locked (p : S) : c x (.inr p) = p.val.cost (g x) := (hr _ p.prop).agree (eq x)
    rcases h.progress x _ (hg.leOn x) (hg.eqOn_marks x) (con x) with heq | ⟨i, hi, lt, moves⟩
    · -- All candidates contract at cap, so we get a frame.
      have candCon (p) (hp : p ∈ S) : p.letter.Contracts (g x) (p.cost (g x)) := by
        have t := con x (.inr ⟨p, hp⟩)
        rw [heq, locked] at t
        exact t
      obtain ⟨F, hf, orthogonal⟩ := detect _ (hg.trivial x) candCon
      have hd : F.denominator ∈ L := hsub (.inr ⟨F, hf, rfl⟩)
      exact .inr ⟨F, hf, orthogonal, hg.eqOn_marks x (h.marks_mono hd)⟩
    · -- Height gain. At cap, the candidate stays bounded on the old marks;
      -- at the adjusted cost, it still acts on the new marks.
      cases i with
      | inl i => exact (show False from hi).elim
      | inr p =>
        refine .inl (symbolHeight_add_one_le _ (hM.trans h.marks_mono) (con _ _) lt ?_ moves)
        rw [locked]
        exact p.val.bound _ (hg.trivial x)

/-! ## Iteration -/

variable [CharP K (ringChar k)]

/-- After n rounds we either have a frame or there is room above the
original marks for n more dimensions, in symbols at the final valuation. -/
private lemma exists_refinement_or_height_gain
    (n : ℕ) [Finite ι] (b : ExtensionData A ι X) :
    ∃ g, ∃ h : b.Refines g, ∃ Z : Set (CartierFrame A), Z.Finite ∧ ∀ x,
      symbolHeight k (g x) (h.trivial x) b.marks + n ≤ enatTrdeg k K ∨
      ∃ F ∈ Z, F.IsAdaptedPair (b.valuation x) (g x) := by
  induction n generalizing ι with
  | zero =>
    refine ⟨_, b.refines_self, ∅, finite_empty, fun x => .inl ?_⟩
    rw [Nat.cast_zero, add_zero]
    exact symbolHeight_le ..
  | succ n ih =>
    obtain ⟨κ, _, q, Z, hZ, orb, gain⟩ := refinement_step b
    obtain ⟨g, hg, W, hW, res⟩ := ih q
    obtain ⟨h, inc⟩ := gain g hg
    let t := {x | ∃ F ∈ Z ∪ W, F.IsAdaptedPair (q.valuation x) (g x)}
    -- Transfer the adapted frames to the original pair of valuations.
    obtain ⟨U, hU, works⟩ :=
      CartierFrame.exists_finite_adaptedPairs_of_orbitOn (orb.mono (subset_univ t))
        (fun x _ => hg.leOn x) (fun x _ => hg.contracts x) ⟨_, hZ.union hW, fun _ hx => hx⟩
    refine ⟨g, h, U, hU, fun x => ?_⟩
    rcases res x with hb | ⟨F, hF, hFg⟩
    · rcases inc x with hi | ⟨F, hF, hFg⟩
      · left
        rw [Nat.cast_succ, add_comm _ 1, ← add_assoc]
        exact (add_le_add hi le_rfl).trans hb
      · exact .inr (works x ⟨F, .inl hF, hFg⟩)
    · exact .inr (works x ⟨F, .inr hF, hFg⟩)

/-- Simultaneously refine the valuations of `b`. Over a finite family of Cartier frames
each refined valuation has an orthogonal frame whose denominator retains its original
value. The refinement respects the marked elements, the motion costs and the
common maximum formulas. -/
theorem exists_refinement [Algebra.EssFiniteType k K] [Finite ι]
    (b : ExtensionData A ι X) :
    ∃ g, b.Refines g ∧
      ∃ Z : Set (CartierFrame A), Z.Finite ∧ ∀ x, ∃ F ∈ Z, F.IsAdaptedPair (b.valuation x) (g x) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (enatTrdeg_lt_top k K).ne
  obtain ⟨g, h, Z, hZ, res⟩ := exists_refinement_or_height_gain (n + 1) b
  refine ⟨g, h, Z, hZ, fun x => (res x).resolve_left (not_le.mpr ?_)⟩
  rw [← hn]
  exact (Nat.cast_lt.mpr (Nat.lt_succ_self n)).trans_le le_add_self

end OAI.AlgebraicGeometry.Resolution.Simultaneous
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.Extension


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Orbit
section
/-!
# A finite cover by frames of the refined valuations

For each centered valuation, subtract its depth in the boundary from the degrees of the
shifts attached to the finite cover. The resulting orbit stays at least this far below
the grading valuation on the boundary generators.

At depth zero the denominator of one frame already attains its degree. Contraction
of every shift in that frame forces the orbit valuation to equal the grading valuation.
Applying simultaneous refinement to these orbits and marking the algebra generators
preserves the grading bounds. We transfer the common maximum formulas and the finite
cover by adapted pairs back to the tilted valuations.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

noncomputable section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra

open Simultaneous Simultaneous.FormalMotion Simultaneous.CartierFrame

section InitialOrbit

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (s : MarkedAlgebra k K)

private lemma tilt_leOn (x : s.CenteredValuation) : (s.tilt x).LeOn s.A s.weight.valuation :=
  fun _ hf => s.tilt_le x hf

-- Gap with respect to grading on boundary marks.
private lemma mark_gap {ι : Type u} {σ : ι → FormalMotion s.A} {c : ι → ValueField}
    (hc : ∀ i, (σ i).Contracts s.weight.valuation (c i))
    {x : s.CenteredValuation} {m : LogValuation K ValueField}
    (ho : IsOrbit σ (s.tilt x) (fun i => c i - x.depth) m)
    (f : K) (hf : f ∈ s.mark) :
    m.value f - s.weight.valuation.value f ≤ -x.depth := by
  have hf0 := s.mark_ne_zero hf
  rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le,
    ← WithBot.coe_le_coe, WithBot.coe_add, ← m.eq_value hf0, ← s.weight.valuation.eq_value hf0]
  obtain ⟨w, hw⟩ := (ho (s.mark_mem hf)).exists_eq
  rw [← hw]
  by_cases h : w = .nil
  · rw [h, Word.weightedValue_nil, s.tilt_apply, (s.mark_homogeneous hf).lead_eq,
      x.valuation.eq_value hf0, add_assoc, ← WithBot.coe_add]
    exact add_le_of_nonpos_right (WithBot.coe_le_coe.mpr
      (le_neg_iff_add_nonpos_right.mp (x.le_neg_depth hf)))
  · have hd : x.depth ≤ w.degree • x.depth := by
      simpa only [one_smul] using nsmul_le_nsmul_left x.depth_nonneg
        (show 1 ≤ w.degree from w.degree_pos.mpr h)
    refine (add_le_add le_rfl (WithBot.coe_le_coe.mpr hd)).trans ?_
    rw [Word.weightedValue_sub_const_add]
    exact (w.weightedValue_mono_valuation σ c (s.tilt_leOn x) (s.mark_mem hf)).trans
      (w.weightedValue_le_of_contracts hc f)

/-! ## Shift degree and rigidity -/


private def shiftDegree (F : CartierFrame s.A) (i : Fin (enatTrdeg k K).toNat) : ValueField :=
  s.weight.valuation.value (F.coord i) - s.weight.valuation.value (F.denominator ^ (2 * ringChar k))

variable [Fact (ringChar k).Prime]

private lemma shiftDegree_eq (F : CartierFrame s.A) (i : Fin (enatTrdeg k K).toNat) :
    s.weight.valuation (F.denominator ^ (2 * ringChar k)) + ↑(s.shiftDegree F i) =
      s.weight.valuation (F.coord i) := by
  rw [shiftDegree, s.weight.valuation.eq_value (pow_ne_zero _ F.denominator_ne_zero),
    s.weight.valuation.eq_value (F.coord_ne_zero i),
    ← WithBot.coe_add, add_sub_cancel]

variable [CharP K (ringChar k)] [PerfectField k] [Algebra.EssFiniteType k K]

private lemma rigid (F : CartierFrame s.A)
    {m : LogValuation K ValueField} (hm : m.LeOn s.A s.weight.valuation)
    (hd : m F.denominator = s.weight.valuation F.denominator)
    (hc : ∀ i, (F.shift i).Contracts m (s.shiftDegree F i)) :
    m = s.weight.valuation := by
  -- All coordinates are pinched. Since m contracts the shifts
  -- at the full shift degrees, the frame is orthogonal for m.
  have he (i) : m (F.denominator ^ (2 * ringChar k)) + ↑(s.shiftDegree F i) = s.weight.valuation (F.coord i) := by
    rw [m.map_pow, hd, ← s.weight.valuation.map_pow, s.shiftDegree_eq]
  have hx (i) : m (F.coord i) = s.weight.valuation (F.coord i) :=
    (hm (F.coord_mem i)).antisymm ((he i).ge.trans ((hc i).shift_le (F.isShift i)))
  have hg : m.OrthogonalPMonomials (ringChar k) F.coord := by
    apply (logVolumeBound_zero_iff F.basis).mp
    have hb (i) : m (F.coord i) ≤ m (F.denominator ^ (2 * ringChar k)) + ↑(s.shiftDegree F i + 0) := by
      rw [add_zero, he, hx]
    simpa using logVolumeBound_of_shift F.basis F.isShift hc hb
  -- Thus the pinched symbols capture the dimension.
  have := hm.trivial_iff.mpr inferInstance
  refine m.eq_of_independent_symbols_on s.A s.weight.valuation (fun _ hf => hm hf) F.coord_mem hx
    (hg.algebraicIndependent k F.coord_ne_zero) ?_
  simpa [ENat.natCast_toNat (enatTrdeg_lt_top k K).ne] using s.weight.valuation.enatTrdeg_graded_le k

/-! ## Alphabet and orbit -/

/-- Shifts in a homogeneous Cartier frame define a finite orbit between the tilted
and grading valuations. Away from the boundary this orbit equals the grading valuation. -/
private theorem exists_graded_orbit :
    ∃ (ι : Type u) (_ : Finite ι) (σ : ι → FormalMotion s.A) (c : ι → ValueField)
      (m : s.CenteredValuation → LogValuation K ValueField),
      (∀ i, ∃ f, c i = s.weight.valuation.value f) ∧
      (∀ i, (σ i).IsAlgebraic) ∧
      (∀ i, s.weight.GradedMotion (σ i) (c i)) ∧
      OrbitOn Set.univ σ s.tilt (fun x i => c i - x.depth) m ∧
      (∀ x, (m x).LeOn s.A s.weight.valuation) ∧
      (∀ x : s.CenteredValuation, x.depth = 0 → m x = s.weight.valuation) ∧
      ∀ x, ∀ f ∈ s.mark, (m x).value f - s.weight.valuation.value f ≤ -x.depth := by
  obtain ⟨S, hS, hcover⟩ := s.exists_frame_cover_off_boundary
  let ι := S × Fin (enatTrdeg k K).toNat
  let σ (i : ι) := i.1.val.shift i.2
  let c (i : ι) := s.shiftDegree i.1.val i.2
  have hg (i) : s.weight.GradedMotion (σ i) (c i) :=
    s.weight.gradedMotion_of_shift i.1.val.basis (hS _ i.1.prop).1
      ((hS _ i.1.prop).2.1.pow _) (i.1.val.isShift i.2)
  have hc (i) : (σ i).Contracts s.weight.valuation (c i) :=
    contracts_shift_of_orthogonalPMonomials i.1.val.basis (hS _ i.1.prop).2.2
      (i.1.val.isShift i.2) (s.shiftDegree_eq _ _).le

  -- Graded cutoff supplies the uniform orbit.
  let cost (x : s.CenteredValuation) i := c i - x.depth
  let m x := orbit σ (s.tilt x) (cost x)
  have hm : OrbitOn Set.univ σ s.tilt cost m := by
    apply orbitOn_of_cutoff
    intro f hf
    obtain ⟨d, hd⟩ := s.weight.word_cutoff hg f hf
    exact ⟨d, fun x _ => hd _ (s.tilt_leOn x) x.depth x.depth_nonneg⟩
  have ho (x) := hm.isOrbit (Set.mem_univ x)
  have hle (x) : (m x).LeOn s.A s.weight.valuation :=
    (ho x).least (s.tilt_leOn x) (fun i => (hc i).mono (sub_le_self _ x.depth_nonneg))

  have hp (i) : (σ i).IsAlgebraic :=
    (σ i).isAlgebraic_of_cutoff i.1.val.basis (i.1.val.isShift i.2).taylor_eq_zero_of_one_lt
  refine ⟨ι, inferInstance, σ, c, m, ?_, hp, hg, hm,
    hle, ?_, fun x => s.mark_gap hc (ho x)⟩
  · rintro ⟨⟨F, _⟩, i⟩
    exact ⟨F.coord i / (F.denominator ^ (2 * ringChar k)),
      (s.weight.valuation.value_div (F.coord_ne_zero i) (pow_ne_zero _ F.denominator_ne_zero)).symm⟩
  · intro x hx
    obtain ⟨F, hF, hd⟩ := hcover x hx
    apply s.rigid F (hle x) ((ho x).leOn.sandwich (hle x) F.denominator_mem hd).2
    intro i
    simpa only [cost, hx, sub_zero] using (ho x).contracts (⟨F, hF⟩, i)

end InitialOrbit

/-! ## Simultaneous refinement of the tilted valuations -/

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  [PerfectField k] [Fact (ringChar k).Prime] [CharP K (ringChar k)]
  [Algebra.EssFiniteType k K]

/-- The grading-compatible valuation family with common-max formulas and frames. -/
theorem exists_finite_frame_cover (s : MarkedAlgebra k K) :
    ∃ c : ValuationFamily s, c.HasFiniteCover := by
  obtain ⟨ι, hfin, σ, shiftDegree, m, degrees, poly, graded, orb, upper, zero, mark⟩ :=
    s.exists_graded_orbit
  have triv (x) := (upper x).trivial_iff.mpr inferInstance
  -- Marking the homogeneous generators preserves the bound by degree.
  have pin (x) (v) (hv : (m x).LeOn s.A v)
      (he : Set.EqOn (m x) v s.generators) : v.LeOn s.A s.weight.valuation := by
    intro f hf
    apply s.le_weight _ (hv.trivial (triv x)) _ hf
    intro t ht
    rw [← he ht]
    exact upper x (s.generator_mem ht)
  let b : Simultaneous.ExtensionData s.A ι s.CenteredValuation :=
    { valuation := m
      marks := s.generators
      letters := σ
      cost := fun x i => shiftDegree i - x.depth
      trivial := triv
      marks_finite := s.generators.finite_toSet
      marks_sub := fun _ h => s.generator_mem h
      contracts := fun x => (orb.isOrbit (Set.mem_univ x)).contracts
      algebraic := poly
      cutoff := by
        intro i n f hf
        obtain ⟨N, hN⟩ := (graded i).coefficient_cutoff f hf
        exact ⟨N, fun x _ v hv he j _ => hN v (pin x v hv he) x.depth x.depth_nonneg j⟩ }

  obtain ⟨g, sol, Z, finite, frames⟩ := Simultaneous.exists_refinement b
  have le (x) : (m x).LeOn s.A (g x) := sol.leOn x
  have exact_gen (x) : Set.EqOn (m x) (g x) s.generators := sol.eqOn_marks x
  have upper' (x) := pin x _ (le x) (exact_gen x)
  let c : ValuationFamily s :=
    { valuation := g
      trivial := sol.trivial
      tilt_le := by
        intro x f hf
        exact ((orb.leOn (Set.mem_univ x)).value_le hf).trans ((le x).value_le hf)
      le_weight := fun x {_} hf => (upper' x).value_le hf
      eq_weight_of_depth_zero := by
        intro x hx f hf
        apply ((upper' x).value_le hf).antisymm
        rw [← zero x hx]
        exact (le x).value_le hf
      mark_gap := by
        intro x f hf
        have he := exact_gen x (s.mark_subset hf)
        rw [(m x).eq_value (s.mark_ne_zero hf), (g x).eq_value (s.mark_ne_zero hf),
          WithBot.coe_eq_coe] at he
        rw [← he]
        exact mark x f hf }

  refine ⟨c, ?_, ?_⟩
  · intro f hf
    -- The common maximum formula uses orbits in its entries and costs as parameters.
    -- Re-express using tilted entries and the original parameters.
    have cost (i) : CommonMax Set.univ s.parameters (entries s.A s.tilt) (entries s.A g)
        (fun x => shiftDegree i - x.depth) := by
      obtain ⟨a, ha⟩ := degrees i
      rw [ha]
      exact (TropicalBounds.param (s.weight_mem_parameters a)).sub
        (TropicalBounds.param s.depth_mem_parameters)
    apply (sol.commonMax ⟨f, hf⟩).rebase
    · rintro p ⟨i, rfl⟩
      exact cost i
    · exact orb.tropicalBounds cost (fun x _ => sol.contracts x)
  · obtain ⟨Z', hZ', hall⟩ := CartierFrame.exists_finite_adaptedPairs_of_orbitOn orb
      (fun x _ => le x) (fun x _ => sol.contracts x)
      ⟨Z, finite, fun x _ => frames x⟩
    exact ⟨Z', hZ', fun x => hall x (Set.mem_univ _)⟩

end OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Orbit


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.AffineResolution
section
open OAI.RingTheory

universe u
namespace OAI.AlgebraicGeometry.Resolution.Graded

open OAI.RingTheory.CommonField

/-- Every finitely generated multigraded domain over a perfect field of prime
characteristic admits a homogeneous resolving center for a homogeneous boundary
ideal when the algebra is smooth away from the boundary. -/
theorem affine_resolution (k : Type u) [Field k] [PerfectField k]
    [Fact (ringChar k).Prime] {K : Type u} [Field K] [Algebra k K] {J : Type u} [Fintype J]
    (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
    (P : (J → ℕ) → Submodule k K) (a : Submodule k K)
    (hP : IsGrading A P) (ha : FiniteHomogeneousSpan A P a) (ha_ne : a ≠ 0)
    (hsmooth : SmoothOff A a) :
    ∃ I : Submodule k K, FiniteHomogeneousSpan A P I ∧ I ≠ 0 ∧ Resolves A a I := by
  classical
  -- Replace the multigrading with a real weight.
  obtain ⟨weight, hwt⟩ := Weight.exists_of_multigrading hP
  -- Remove zero entries from the marking.
  obtain ⟨S, hS, haS⟩ := ha
  let m := S.erase 0
  have hm : a = ringSpan A m := by
    simp only [m, haS, ringSpan, Finset.coe_erase, Submodule.span_sdiff_singleton_zero]
  have hne : m.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e =>
    ha_ne (by rw [hm, e, Finset.coe_empty, ringSpan_empty])
  -- Include the marks among algebra generators.
  have hg : ∀ f ∈ m, f ∈ A ∧ f ≠ 0 ∧ weight.Homogeneous f := by
    intro f hf
    obtain ⟨hne', hf'⟩ := Finset.mem_erase.mp hf
    obtain ⟨hfA, hfH⟩ := (hwt f).mp (hS f hf')
    exact ⟨hfA, hne', hfH⟩
  obtain ⟨gen, hmgen, hone, hgen, hadj⟩ := weight.exists_homogeneous_generators m hg
  let s : MarkedAlgebra k K :=
    { A := A
      weight := weight
      generators := gen
      one_mem_generators := hone
      generator_ne_zero := fun hf => (hgen _ hf).1
      generator_homogeneous := fun hf => (hgen _ hf).2
      adjoin_generators := hadj
      mark := m
      mark_subset := hmgen
      mark_nonempty := hne
      smoothOff := hm ▸ hsmooth }
  have : Algebra.EssFiniteType k K := by
    have := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors s.A)
    exact Algebra.EssFiniteType.comp k s.A K
  have := charP_of_injective_algebraMap (algebraMap k K).injective (ringChar k)
  obtain ⟨v, hv⟩ := s.exists_finite_frame_cover
  obtain ⟨Q, hQ⟩ := v.exists_anchored_presentation hv
  obtain ⟨ample, hb⟩ := Center.AmplePresentation.exists_of_anchored hQ
  obtain ⟨T, hT, hneT, hres⟩ := ample.resolves_boundary hb
  rw [hm]
  exact ⟨ringSpan A T, ⟨T, fun f hf => (hwt f).mpr (hT f hf), rfl⟩, hneT, hres⟩

end OAI.AlgebraicGeometry.Resolution.Graded
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.AffineResolution


-- >>> OAI.AlgebraicGeometry.Resolution.Atlas.ResolvingCenter
section
open OAI.RingTheory.CommonField

universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

open Graded

/-- A finite birational atlas has compatible centers resolving each marked affine chart.
The proof applies graded resolution to the total-coordinate algebra. -/
theorem exists_resolving_center
    {k K ι : Type u} [Field k] [PerfectField k] [Fact (ringChar k).Prime]
    [Field K] [Algebra k K] [Finite ι] [Nonempty ι]
    (A : ι → Subalgebra k K) (a : ι → Submodule k K)
    (hA : IsBirational A) (ha : IsMarking A a) (hs : ∀ i, SmoothOff (A i) (a i)) :
    ∃ I, IsMarking A I ∧ ∀ i, Resolves (A i) (a i) (I i) := by
  let := Fintype.ofFinite ι
  obtain ⟨J, _, M, δ, hM⟩ := exists_coxSystem hA ha hs
  obtain ⟨L, _, _, ⟨β⟩⟩ := RationalExtension.exists_extension k K J
  obtain ⟨B, b, hB⟩ := exists_coxEnvelope hA ha hs hM β
  have := hB.finiteType
  have := hB.fractionRing
  obtain ⟨H, hH, hH0, hres⟩ :=
    Graded.affine_resolution k B (β.homogeneousPart B) b hB.grading hB.isHomogeneous hB.ne_zero hB.smooth
  obtain ⟨I, hI⟩ := exists_coxCenter ha hM hB hH hH0
  exact ⟨I, hI.mark, hI.resolves hA ha hM hB hH hH0 hres⟩

end OAI.AlgebraicGeometry.Resolution.Atlas
end
-- <<< OAI.AlgebraicGeometry.Resolution.Atlas.ResolvingCenter


-- >>> OAI.AlgebraicGeometry.Resolution.Atlas.NormalCenter
section
/-!
# Integrally closed powers

The output ideal from atlas resolution can be replaced by a sufficiently high power,
whose every power is then integrally closed. Indeed, an element integral over a power
belongs to its extension on the blowup (the extension ideal is invertible and the
blowup is normal). This suffices for high powers by the saturation criterion.
-/

open OAI.RingTheory OAI.RingTheory.CommonField OAI.RingTheory.LocalAlgebra
open OAI.AlgebraicGeometry.Blowup

universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

open Graded
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {A : Subalgebra k K} {M : Submodule k K}

/-- An element integral over the d-th power belongs on each blowup chart. -/
private lemma mem_extended_pow
    (hle : M ≤ A.toSubmodule)
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], IsPoint A M R → IsIntegrallyClosed R)
    {d : ℕ} {x g : A} (hx : IntegralOverIdeal (ideal A M ^ d) x)
    (hg : g ∈ ideal A M) (hg0 : (g : K) ≠ 0) :
    (x : K) / (g : K) ^ d ∈ chart A M g := by
  apply mem_of_mem_localizationOf
  intro R _ hR
  have hg' := mem_ideal.mp hg
  have := h R (IsPoint.of_localization_of_mem_extendSpan hR hg' hg0)
  obtain ⟨hAR, he⟩ := (chart_le_iff_generator hg' hg0).mp hR.le
  let f := Subalgebra.inclusion hAR
  have he' : ideal R M = Ideal.span {f g} :=
    (ideal_eq_span_singleton_iff (fun _ hz => hAR (hle hz)) (f g)).mpr he
  have fg0 : f g ≠ 0 := fun e => hg0 (congrArg Subtype.val e)
  have hx' : f x ∈ Ideal.span {f g ^ d} := by
    apply integrallyClosed_principal (pow_ne_zero d fg0)
    apply hx.map_le f.toRingHom
    change (ideal A M ^ d).map (Subalgebra.inclusion hAR) ≤ _
    rw [Ideal.map_pow, map_ideal hAR hle, he', Ideal.span_singleton_pow]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx'
  have : (x : K) = (g : K) ^ d * y := congrArg Subtype.val hy
  rw [this, mul_div_cancel_left₀ _ (pow_ne_zero _ hg0)]
  exact y.prop

private lemma integrallyClosed_large_pow [IsNoetherianRing A] (hle : M ≤ A.toSubmodule) (hs : Stable A M)
    (hne : M ≠ 0)
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], IsPoint A M R → IsIntegrallyClosed R) :
    ∃ N, ∀ d ≥ N, IsIntegrallyClosedIdeal (ideal A M ^ d) := by
  obtain ⟨N, hN⟩ := eventually_mem_pow_of_generators _ ((ideal_ne_bot hle).mpr hne)
  refine ⟨N, fun d hd x hx => hN _ (Ideal.span_eq _) d hd x ?_⟩
  intro g hg
  by_cases h0 : g = 0
  · exact ⟨1, by simp [h0]⟩
  have hg0 : (g : K) ≠ 0 := fun e => h0 (Subtype.ext e)
  have hg' : (g : K) ∈ M := hs.eq ▸ mem_ideal.mp hg
  obtain ⟨m, hm, he⟩ := (mem_chart hs hg' hg0).mp (mem_extended_pow hle h hx hg hg0)
  refine ⟨m, (hs.mem_ideal_pow hle (by omega)).mpr ?_⟩
  rw [pow_add]
  have ht := Submodule.mul_mem_mul (M.pow_mem_pow hg' d) he
  rw [mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ hg0)] at ht
  exact ht

/-- Each chart of a finite birational atlas can be resolved by a compatible ideal
whose positive powers are integrally closed. -/
theorem exists_normal_center
    {k K ι : Type u} [Field k] [PerfectField k] [Fact (ringChar k).Prime]
    [Field K] [Algebra k K] [Finite ι] [Nonempty ι]
    (A : ι → Subalgebra k K) (a : ι → Submodule k K)
    (hA : IsBirational A) (ha : IsMarking A a) (hs : ∀ i, SmoothOff (A i) (a i)) :
    ∃ I, IsMarking A I ∧ (∀ i, Resolves (A i) (a i) (I i)) ∧
      ∀ i (n : ℕ), 0 < n → IsIntegrallyClosedIdeal (ideal (A i) (I i) ^ n) := by
  obtain ⟨I, hI, hres⟩ := exists_resolving_center A a hA ha hs
  have (i : ι) : ∃ N, ∀ d ≥ N, IsIntegrallyClosedIdeal (ideal (A i) (I i) ^ d) := by
    have := hA.finiteType i
    have := Algebra.FiniteType.isNoetherianRing k (A i)
    apply integrallyClosed_large_pow (hI.le i) (hI.stable i) (hI.ne_zero i)
    intro R _ hR
    have := hR.essFiniteType (finitelyGenerated_of_le (hI.le i))
    have := factorial_of_formallySmooth k R ((hres i).smooth_monomial R hR).1
    infer_instance
  choose N hN using this
  obtain ⟨m, hm⟩ := (Set.finite_range N).bddAbove
  let d := m + 1
  have hd : d ≠ 0 := Nat.succ_ne_zero m
  refine ⟨fun i => I i ^ d, ?_, ?_, ?_⟩
  · exact {
      toCompatible := hI.toCompatible.pow d
      ne_zero i := pow_ne_zero _ (hI.ne_zero i)
      stable i := (hI.stable i).pow hd
      le i := pow_le_toSubmodule (hI.le i) d
    }
  · intro i
    constructor
    · intro R _ hR
      exact ((hres i).support R hR).trans (unitSpan_pow_iff (fun _ hx => hR (hI.le i hx)) hd).symm
    · exact fun R _ hR => (hres i).smooth_monomial R (hR.of_pow hd)
  · intro i n hn
    rw [ideal_pow (hI.le i), ← pow_mul]
    exact hN i _ (calc
      N i ≤ m := hm (Set.mem_range_self i)
      _ ≤ d := Nat.le_succ _
      _ ≤ d * n := Nat.le_mul_of_pos_right _ hn)

end OAI.AlgebraicGeometry.Resolution.Atlas
end
-- <<< OAI.AlgebraicGeometry.Resolution.Atlas.NormalCenter


-- >>> OAI.AlgebraicGeometry.Resolution.Principalization
section
open AlgebraicGeometry CategoryTheory
/-!
# Principalization on integral schemes

The affine charts and stalks of a separated integral variety embed in its
function field. An ideal sheaf gives a compatible marking on these rings.
Resolve this marking by an atlas of normal centers and glue the centers
to an ideal sheaf. The stalks of its blowup are precisely the minimal
local rings principalizing the center, as in `Blowup.IsPoint`.
Thus the atlas result gives regularity of the blowup and monomiality
of the boundary. Integral closedness of the powers localizes to the stalks.
-/

open OAI.RingTheory OAI.RingTheory.CommonField OAI.RingTheory.LocalAlgebra

universe u

open OAI.AlgebraicGeometry.IdealSheaf

namespace OAI.AlgebraicGeometry.Resolution

open Atlas Blowup


namespace Atlas.Realization

variable {X Y : Scheme.{u}} {k K ι : Type u} [Field k] [Field K] [Algebra k K]

/-- A sheaf ideal and its realization on an atlas. -/
private structure Marks (D : Realization X k K ι) (I : X.IdealSheafData)
    (m : ι → Submodule k K) : Prop extends IsMarking D.coordRing m where
  eq (i) : (I.ideal (D.chart i)).map (D.coordEquiv i) = ideal (D.coordRing i) (m i)

variable {D : Realization X k K ι} {I : X.IdealSheafData} {m : ι → Submodule k K}

/-- Extension out of a stalk. -/
private lemma Marks.map_stalk (hm : Marks D I m) {x : X} {i} (hx : x ∈ (D.chart i).1)
    {R : Subalgebra k K} (h : D.coordRing i ≤ R) (g : X.presheaf.stalk x →+* R)
    (comm : ∀ f, (g (X.presheaf.germ _ _ hx f) : K) = D.coordEquiv i f) :
    (stalk I x).map g = ideal R (m i) := by
  have heq : (I.ideal (D.chart i)).map (D.coordEquiv i).toRingHom = ideal (D.coordRing i) (m i) := hm.eq i
  have he : g.comp (X.presheaf.germ _ _ hx).hom =
      (Subalgebra.inclusion h).toRingHom.comp (D.coordEquiv i).toRingHom :=
    RingHom.ext fun f => Subtype.ext (comm f)
  rw [stalk_eq I hx, Ideal.map_map, he, ← Ideal.map_map, heq]
  exact map_ideal h (hm.le i)

private lemma Marks.unit (hm : Marks D I m) {x : X} {i} (hx : x ∈ (D.chart i).1) :
    UnitSpan (D.localRing x) (m i) ↔ x ∉ I.support := by
  have hle : m i ≤ (D.localRing x).toSubmodule :=
    fun _ h => (D.localization hx).le (hm.le i h)
  rw [← ideal_eq_top hle,
    ← hm.map_stalk hx (D.localization hx).le (D.stalkEquiv x : _ →+* _) (D.map_germ hx),
    Ideal.map_comap_of_equiv, Ideal.comap_eq_top_iff, stalk_eq_top_iff I]

private lemma Marks.smoothOff (hm : Marks D I m) [PerfectField k]
    (h : ∀ x : X, x ∉ I.support → IsRegularLocalRing (X.presheaf.stalk x)) (i) :
    Graded.SmoothOff (D.coordRing i) (m i) := by
  intro R _ hr hu
  obtain ⟨x, hx, rfl⟩ := D.exists_point hr
  have := h x ((hm.unit hx).mp hu)
  have := D.finiteType i
  have := hr.essFiniteType
  exact (regular_iff_formallySmooth k (D.localRing x)).mp (.of_ringEquiv (D.stalkEquiv x))

private lemma Marks.integrallyClosed_pow [IsIntegral X] (hm : Marks D I m)
    (x : X) {n : ℕ} (h : ∀ i, IsIntegrallyClosedIdeal (ideal (D.coordRing i) (m i) ^ n)) :
    IsIntegrallyClosedIdeal (stalk I x ^ n) := by
  obtain ⟨i, hx⟩ := D.cover x
  let U := D.chart i
  have hU : IsIntegrallyClosedIdeal (I.ideal U ^ n) := by
    rw [← Ideal.map_of_equiv (I := I.ideal U ^ n) (D.coordEquiv i), Ideal.map_pow]
    refine IsIntegrallyClosedIdeal.map_equiv ?_ (D.coordEquiv i).symm
    change IsIntegrallyClosedIdeal ((I.ideal (D.chart i)).map (D.coordEquiv i) ^ n)
    rw [hm.eq]
    exact h i
  have : Nonempty U.1 := D.nonempty i
  let S := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  let : Algebra Γ(X, U.1) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  have : IsLocalization S (X.presheaf.stalk x) := U.2.isLocalization_stalk ⟨x, hx⟩
  rw [stalk_eq I hx, ← Ideal.map_pow]
  exact hU.localization S

private lemma Marks.regular_monomial {a : X.IdealSheafData} {b : ι → Submodule k K}
    (hm : Marks D I m) (hb : Marks D a b) [PerfectField k]
    (h : ∀ i, Graded.Resolves (D.coordRing i) (b i) (m i))
    {f : Y ⟶ X} (hf : IsProperModel I f) (y : Y) :
    IsRegularLocalRing (Y.presheaf.stalk y) ∧
      IsMonomial ((stalk a (f y)).map (f.stalkMap y).hom) := by
  obtain ⟨i, hy⟩ := D.cover (f y)
  obtain ⟨R, _, e, pt, comm⟩ :=
    D.exists_stalkEquiv_of_blowup hf y hy (hm.ne_zero i) (hm.le i) (hm.eq i)
  obtain ⟨hr, ha⟩ := (h i).smooth_monomial R pt
  constructor
  · have := D.finiteType i
    have := Algebra.FiniteType.isNoetherianRing k (D.coordRing i)
    have := pt.essFiniteType (finitelyGenerated_of_le (hm.le i))
    have := (regular_iff_formallySmooth k R).mpr hr
    exact .of_ringEquiv e.symm
  · apply (IsMonomial.map_equiv_iff e).mp
    change IsMonomial (((stalk a _).map _).map e.toRingHom)
    rw [Ideal.map_map, hb.map_stalk hy pt.le (e.toRingHom.comp (f.stalkMap y).hom) comm]
    exact ha

end Atlas.Realization

/-- A nonzero ideal supported on a closed set containing the nonregular locus
becomes a parameter monomial on a regular blowup. The center has the same
support and every positive power is integrally closed on the stalks. -/
theorem exists_principalizing_blowup
    {k : Type u} [Field k] [PerfectField k] [Fact (ringChar k).Prime]
    {X : Scheme.{u}} [IsIntegral X] (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π]
    (a : X.IdealSheafData) (ha : a ≠ ⊥)
    (hsmooth : ∀ x : X, x ∉ a.support → IsRegularLocalRing (X.presheaf.stalk x)) :
    ∃ (I : X.IdealSheafData) (Y : Scheme.{u}) (f : Y ⟶ X),
      I ≠ ⊥ ∧ I.support = a.support ∧ IsProperModel I f ∧
      (∀ (x : X) (n : ℕ), 0 < n → IsIntegrallyClosedIdeal (stalk I x ^ n)) ∧
      (∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) ∧
      ∀ y : Y, IsMonomial ((stalk a (f y)).map (f.stalkMap y).hom) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  -- From scheme to algebra, apply algebraic resolution, and return.
  obtain ⟨K, ι, _, _, _, _, ⟨D⟩⟩ := Realization.exists_of_separated π
  obtain ⟨b, hmk, heq⟩ := D.exists_marking a ha
  have hb' : D.Marks a b := ⟨hmk, heq⟩
  obtain ⟨m, hmk', hr, hic⟩ :=
    exists_normal_center D.coordRing b ⟨D.finiteType, D.fractionRing, D.overlap⟩ hmk (hb'.smoothOff hsmooth)
  obtain ⟨I, hI, heq'⟩ := D.exists_idealSheaf hmk'
  have hm : D.Marks I m := ⟨hmk', heq'⟩
  obtain ⟨Y, f, hf⟩ := exists_blowup I hI
  -- Verify support, integral closedness of powers, and resolution conclusions on stalks.
  refine ⟨I, Y, f, hI, ?_, hf, ?_, ?_, ?_⟩
  · ext x
    obtain ⟨i, hx⟩ := D.cover x
    change x ∈ I.support ↔ x ∈ a.support
    rw [← not_iff_not, ← hm.unit hx, ← hb'.unit hx]
    exact ((hr i).support _ (D.localization hx).le).symm
  · exact fun x n hn => hm.integrallyClosed_pow x fun i => hic i n hn
  · exact fun y => (hm.regular_monomial hb' hr hf y).1
  · exact fun y => (hm.regular_monomial hb' hr hf y).2

end OAI.AlgebraicGeometry.Resolution
end
-- <<< OAI.AlgebraicGeometry.Resolution.Principalization

-- >>> OAI.AlgebraicGeometry.Resolution.Supported
section
open AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData
universe u

open OAI.RingTheory OAI.AlgebraicGeometry.IdealSheaf

namespace OAI.AlgebraicGeometry.Resolution
open CategoryTheory

variable {X : Scheme.{u}}

private theorem integrallyClosed_of_stalk {I : X.IdealSheafData}
    (hic : ∀ x, IsIntegrallyClosedIdeal (stalk I x)) :
    IntegrallyClosed I := by
  intro U
  constructor
  swap
  · intro x hx
    rw [← stalk_eq I hx]
    exact hic _
  intro a ha
  rw [← Ideal.span_singleton_le_iff_mem, ← sup_eq_right, U.property.ideal_ext_iff]
  intro x hx
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_eq_right,
    Ideal.span_singleton_le_iff_mem, ← stalk_eq I hx]
  exact hic _ _ (ha.map_le _ (stalk_eq I hx).ge)

private theorem combine_marks (a : X.IdealSheafData)
    {B : Set X.IdealSheafData} (hB : B.Finite) (hs : ∀ b ∈ B, b.support ≤ a.support) :
    ∃ c : X.IdealSheafData, c.support = a.support ∧ ∀ b ∈ insert a B, b ∣ c := by
  classical
  induction B, hB using Set.Finite.induction_on with
  | empty => exact ⟨a, rfl, by simp⟩
  | @insert b B _ _ ih =>
    obtain ⟨c, hc, hd⟩ := ih (fun d h => hs _ (.inr h))
    rw [Set.insert_comm]
    refine ⟨b * c, ?_, ?_⟩
    · rw [support_mul, hc, sup_eq_right.mpr (hs b (.inl rfl))]
    · rintro d (rfl | h)
      · exact dvd_mul_right _ _
      · exact (hd d h).trans (dvd_mul_left _ _)

theorem supported_log_resolution : SupportedLogResolution.{u} := by
  intro k _ _ hp X _ π _ _ _ a ha hr B hB hs
  have : Fact (ringChar k).Prime := ⟨CharP.char_prime_of_ne_zero k hp.ne'⟩
  obtain ⟨c, hc, hd⟩ := combine_marks a hB hs
  have hne : c ≠ ⊥ := by
    rwa [Ne, ← support_eq_top_iff, hc, support_eq_top_iff]
  obtain ⟨I, Y, f, -, hI, hf, hic, hY, hmono⟩ := exists_principalizing_blowup π c hne (hc.symm ▸ hr)

  have := hf.proper
  have := hf.integral
  have hn := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have hsmooth : Smooth (f ≫ π) :=
    OAI.AlgebraicGeometry.Smooth.smooth_of_regular _ hY

  have hS := hI.trans hc
  refine ⟨I, Y, f, hS, hf.isBlowup, ?_, fun n hn => integrallyClosed_of_stalk
    (fun x => by rw [stalk_pow]; exact hic x n hn)⟩
  rw [← hS]
  refine ⟨hf.dense, ?_, hf.proper, hf.integral, hf.dense_preimage, hf.iso,
    inferInstance, inferInstance, hsmooth, ?_⟩
  · have := hf.iso
    rw [← IsIso.inv_hom_id_assoc (f ∣_ I.support.compl) (Scheme.Opens.ι I.support.compl ≫ π),
      morphismRestrict_ι_assoc]
    infer_instance
  · have hb : (f ⁻¹ᵁ I.support.compl).compl = (c.comap f).support := by
      rw [support_comap, hI]
      ext y
      exact not_not
    rw [hb]
    apply SimpleNormalCrossingsWithMonomials.of_monomial_stalks ⟨hn, hY⟩ _ ((hB.insert a).image _)
    · rintro y _ ⟨b, hby, rfl⟩
      obtain ⟨b', hb'⟩ := hd b hby
      rw [hb', stalk_comap, stalk_comap, stalk_mul, Ideal.map_mul]
      exact dvd_mul_right _ _
    · intro y
      rw [stalk_comap]
      exact hmono y

end OAI.AlgebraicGeometry.Resolution
end
-- <<< OAI.AlgebraicGeometry.Resolution.Supported

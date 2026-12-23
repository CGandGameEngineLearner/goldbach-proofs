import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Topology.Algebra.Field
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book000
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book001
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book002
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book003
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book004
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book005
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book006
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book007

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.RingTheory.CommonField.Principal
section
/-!
# Principal spans over local subalgebras

For a local coefficient ring, every generating set of a nonzero principal span
contains a generator (`Principal.exists_mem_of_ringSpan`). In particular, a nonzero
product is principal exactly when every factor is principal (`principal_prod_iff`).
-/

section

open scoped Pointwise

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

variable {ι : Type*} {u : Finset ι} {F : ι → Submodule k K} {n : ℕ}

/-! ### Basic operations -/

lemma principal_congr (h : extendSpan A M = extendSpan A N) : Principal A M ↔ Principal A N := by
  rw [Principal, Principal, h]

lemma Principal.extend (h : Principal A M) (hle : A ≤ B) : Principal B M := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, extendSpan_eq_principalSpan_of_le hle hx⟩

lemma principal_extendSpan (h : A ≤ B) : Principal B (extendSpan A M) ↔ Principal B M :=
  principal_congr (extendSpan_trans h _)

lemma UnitSpan.principal (h : UnitSpan A M) : Principal A M :=
  ⟨1, h.eq.trans (principalSpan_one A).symm⟩

lemma principal_zero (A : Subalgebra k K) : Principal A 0 :=
  ⟨0, (extendSpan_zero A).trans (principalSpan_zero A).symm⟩

lemma principal_one (A : Subalgebra k K) : Principal A 1 :=
  (unitSpan_one A).principal

lemma principal_span_singleton (A : Subalgebra k K) (x : K) : Principal A (k ∙ x) :=
  ⟨x, rfl⟩

lemma principal_principalSpan (A : Subalgebra k K) (x : K) : Principal A (principalSpan A x) :=
  ⟨x, (stable_principalSpan A x).eq⟩

lemma Principal.mul (h : Principal A M) (h' : Principal A N) : Principal A (M * N) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  exact ⟨x * y, mul_principalSpan hx hy⟩

lemma Principal.pow (h : Principal A M) (n : ℕ) : Principal A (M ^ n) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x ^ n, pow_principalSpan hx n⟩

lemma Principal.prod (h : ∀ i ∈ u, Principal A (F i)) :
    Principal A (∏ i ∈ u, F i) :=
  Finset.prod_induction F (Principal A) (fun _ _ => Principal.mul) (principal_one _) h

lemma Principal.finitelyGenerated (h : Principal A M) : FinitelyGenerated A M := by
  obtain ⟨x, hx⟩ := h
  exact ⟨{x}, Set.finite_singleton x, hx⟩

/-! ### Cancellation and duals -/

lemma principalSpan_mul_inv (A : Subalgebra k K) (hx : x ≠ 0) :
    principalSpan A x * principalSpan A x⁻¹ = A.toSubmodule := by
  rw [← principalSpan_mul, mul_inv_cancel₀ hx, principalSpan_one]

lemma Principal.mul_iff (h : Principal A M) (hne : M ≠ 0) :
    Principal A (M * N) ↔ Principal A N := by
  refine ⟨?_, h.mul⟩
  intro h'
  obtain ⟨x, hx⟩ := h
  have hu : UnitSpan A (M * (k ∙ x⁻¹)) := by
    rw [UnitSpan, extendSpan_mul, hx, extendSpan_span_singleton,
      principalSpan_mul_inv _ (generator_ne_zero hx hne)]
  rw [← principal_congr (hu.extendSpan_mul_cancel_left N), mul_right_comm]
  exact h'.mul (principal_span_singleton _ _)

lemma div_eq_principalSpan (h : extendSpan A M = principalSpan A x) (hx : x ≠ 0) :
    A.toSubmodule / M = principalSpan A x⁻¹ := by
  rw [← (stable_self A).div_extendSpan M, h]
  apply le_antisymm
  · intro y hy
    rw [mem_principalSpan_iff_div_mem (inv_ne_zero hx), div_inv_eq_mul]
    exact Submodule.mem_div_iff_forall_mul_mem.mp hy _ (mem_principalSpan_self _ _)
  · rw [Submodule.le_div_iff_mul_le, mul_comm, principalSpan_mul_inv A hx]

lemma Principal.mul_div (h : Principal A M) (hne : M ≠ 0) :
    M * (A.toSubmodule / M) = A.toSubmodule := by
  rw [← (((stable_self A).div M).mul_right M).eq]
  obtain ⟨x, hx⟩ := h
  have h0 := generator_ne_zero hx hne
  rw [extendSpan_mul_left, hx, div_eq_principalSpan hx h0, principalSpan_mul_inv A h0]

lemma Principal.div (h : Principal A M) (hne : M ≠ 0) :
    Principal A (A.toSubmodule / M) := by
  obtain ⟨x, hx⟩ := h
  rw [div_eq_principalSpan hx (generator_ne_zero hx hne)]
  exact principal_principalSpan _ _

lemma Principal.extendSpan_mul_cancel (h : Principal A M) (hne : M ≠ 0)
    {P : Submodule k K} :
    extendSpan A (M * N) ≤ extendSpan A (M * P) ↔ extendSpan A N ≤ extendSpan A P := by
  obtain ⟨x, hx⟩ := h
  rw [extendSpan_mul_left, extendSpan_mul_left, hx]
  constructor
  · intro h' y hy
    rw [← mul_mem_principalSpan_mul_iff (generator_ne_zero hx hne)] at hy ⊢
    exact h' hy
  · intro h' y hy
    obtain ⟨z, hz, rfl⟩ := mem_principalSpan_mul.mp hy
    exact mem_principalSpan_mul.mpr ⟨z, h' hz, rfl⟩

/-! ### Local case -/

lemma principalSpan_unit_mul (x : K) {r : A} (hr : IsUnit r) :
    principalSpan A ((r : K) * x) = principalSpan A x := by
  obtain ⟨r', hr'⟩ := hr.exists_left_inv
  have e : (r' : K) * r = 1 := congrArg (fun a : A => (a : K)) hr'
  apply le_antisymm
  · exact (stable_principalSpan ..).principalSpan_le.mpr (mem_principalSpan.mpr ⟨_, r.prop, rfl⟩)
  · exact (stable_principalSpan ..).principalSpan_le.mpr
      (mem_principalSpan.mpr ⟨_, r'.prop, by rw [← mul_assoc, e, one_mul]⟩)

section Local

variable [IsLocalRing A]

/-- A nonzero principal span has a generator in any generating set. -/
lemma Principal.exists_mem_of_ringSpan (h : Principal A M)
    (hs : extendSpan A M = ringSpan A s) (hne : M ≠ 0) :
    ∃ y ∈ s, extendSpan A M = principalSpan A y := by
  obtain ⟨x, hx⟩ := h
  let I := IsLocalRing.maximalIdeal A
  by_contra hn
  -- Each proposed generator must lie in the maximal ideal times `x`.
  have hle : ringSpan A s ≤ ofIdeal I * (k ∙ x) := by
    rw [((stable_ofIdeal I).mul_left _).ringSpan_le]
    intro y hy
    have hy' : y ∈ principalSpan A x := by
      rw [← hx, hs]
      exact mem_ringSpan A hy
    obtain ⟨r, hr, rfl⟩ := mem_principalSpan.mp hy'
    have hi : (⟨r, hr⟩ : A) ∈ I := by
      intro hu
      exact hn ⟨_, hy, hx.trans (principalSpan_unit_mul x hu).symm⟩
    exact Submodule.mul_mem_mul (coe_mem_ofIdeal.mpr hi) (Submodule.mem_span_singleton_self _)
  rw [← hs, hx] at hle
  -- Applying this to `x` and cancelling gives a contradiction.
  obtain ⟨r, hr, he⟩ := Submodule.mem_mul_span_singleton.mp (hle (mem_principalSpan_self A x))
  have : r = 1 := mul_right_cancel₀ (generator_ne_zero hx hne) (he.trans (one_mul x).symm)
  rw [this] at hr
  have hi : (1 : A) ∈ I := coe_mem_ofIdeal.mp hr
  exact hi isUnit_one

lemma Principal.exists_mem (h : Principal A M) :
    ∃ x ∈ M, extendSpan A M = principalSpan A x := by
  rcases eq_or_ne M 0 with rfl | hne
  · exact ⟨0, zero_mem _, (extendSpan_zero A).trans (principalSpan_zero A).symm⟩
  · exact h.exists_mem_of_ringSpan (ringSpan_coe A M).symm hne

lemma Principal.exists_mem_ne_zero (h : Principal A M) (hne : M ≠ 0) :
    ∃ x ∈ M, x ≠ 0 ∧ extendSpan A M = principalSpan A x := by
  obtain ⟨x, hx, hx'⟩ := h.exists_mem
  exact ⟨x, hx, generator_ne_zero hx' hne, hx'⟩

/-- Principal product implies principal factors over a local ring. -/
lemma Principal.of_mul_left (h : Principal A (M * N)) (hne : M ≠ 0) :
    Principal A N := by
  rcases eq_or_ne N 0 with rfl | hn
  · exact principal_zero A
  have hs : extendSpan A (M * N) = ringSpan A ((M : Set K) * (N : Set K)) := by
    rw [ringSpan, ← Submodule.mul_def]
  have h0 := mul_ne_zero hne hn
  -- Choose a generator which is itself a product.
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hxy⟩ := h.exists_mem_of_ringSpan hs h0
  have hx0 := left_ne_zero_of_mul (generator_ne_zero hxy h0)
  refine ⟨y, extendSpan_eq_principalSpan.mpr ⟨mem_extendSpan A hy, ?_⟩⟩
  intro z hz
  have hz' := mem_extendSpan A (Submodule.mul_mem_mul (show x ∈ M from hx) hz)
  rw [hxy] at hz'
  obtain ⟨r, hr, he⟩ := mem_principalSpan.mp hz'
  rw [mul_left_comm r x] at he
  exact mem_principalSpan.mpr ⟨r, hr, mul_left_cancel₀ hx0 he⟩

lemma Principal.of_mul_right (h : Principal A (M * N)) (hne : N ≠ 0) :
    Principal A M := by
  rw [mul_comm] at h
  exact h.of_mul_left hne

lemma Principal.of_dvd (h : Principal A M) (hd : N ∣ M) (hne : M ≠ 0) :
    Principal A N := by
  obtain ⟨_, rfl⟩ := hd
  exact h.of_mul_right (right_ne_zero_of_mul hne)

lemma principal_mul_iff (h : M ≠ 0) (h' : N ≠ 0) :
    Principal A (M * N) ↔ Principal A M ∧ Principal A N :=
  ⟨fun hp => ⟨hp.of_mul_right h', hp.of_mul_left h⟩, fun hp => hp.1.mul hp.2⟩

lemma principal_prod_iff (h : ∀ i ∈ u, F i ≠ 0) :
    Principal A (∏ i ∈ u, F i) ↔ ∀ i ∈ u, Principal A (F i) :=
  ⟨fun hp _ hi => hp.of_dvd (Finset.dvd_prod_of_mem F hi) (Finset.prod_ne_zero_iff.mpr h),
    Principal.prod⟩

lemma Principal.of_pow (h : Principal A (M ^ n)) (hn : n ≠ 0) :
    Principal A M := by
  rcases eq_or_ne M 0 with rfl | hne
  · exact principal_zero A
  · exact h.of_dvd (dvd_pow_self M hn) (pow_ne_zero n hne)

lemma principal_pow_iff (hn : n ≠ 0) :
    Principal A (M ^ n) ↔ Principal A M :=
  ⟨fun h => h.of_pow hn, fun h => h.pow n⟩

lemma Principal.exists_of_iSup {α : Sort*} {F : α → Submodule k K}
    (h : Principal A (⨆ i, F i)) (hne : (⨆ i, F i) ≠ 0) :
    ∃ i, extendSpan A (⨆ j, F j) = extendSpan A (F i) := by
  have hs : extendSpan A (⨆ i, F i) = ringSpan A (⋃ i, (F i : Set K)) := by
    simp only [extendSpan_iSup, ringSpan_iUnion, ringSpan_coe]
  obtain ⟨x, hx, hx'⟩ := h.exists_mem_of_ringSpan hs hne
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  refine ⟨i, le_antisymm ?_ (extendSpan_mono A (le_iSup F i))⟩
  rw [hx', (stable_extendSpan ..).principalSpan_le]
  exact mem_extendSpan A hi

end Local

end OAI.RingTheory.CommonField
end
-- <<< OAI.RingTheory.CommonField.Principal


-- >>> OAI.AlgebraicGeometry.Blowup.LocalRings
section
/-!
# Blowup points and affine charts

A local overring represents a point of the blowup if it is minimal under
domination among the local rings principalizing the center. We identify these
rings with localizations of the standard affine charts and show that they
are unchanged when the center is replaced by a positive power.
-/

open OAI.RingTheory.CommonField

section

namespace OAI.AlgebraicGeometry.Blowup

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Algebraic criterion for a local ring `R` in a common field to be a local
ring on the blowup of `M` over `A`. -/
structure IsPoint (A : Subalgebra k K) (M : Submodule k K) (R : Subalgebra k K) : Prop where
  le : A ≤ R
  ne_zero : M ≠ 0
  principal : Principal R M
  minimal : ∀ (S : Subalgebra k K) [IsLocalRing S], A ≤ S → Principal S M → DominatedBy S R → R ≤ S

/-- Standard chart of a blowup in a common field, for denominator `g`.
For applications, `g` should be a nonzero element of `M`. -/
def chart (A : Subalgebra k K) (M : Submodule k K) (g : K) : Subalgebra k K :=
  A ⊔ Algebra.adjoin k ((· / g) '' M)

variable {A B R S : Subalgebra k K} {M N : Submodule k K} {g x : K}

/-! ### Chart algebra -/

lemma le_chart (A : Subalgebra k K) (M : Submodule k K) (g : K) :
    A ≤ chart A M g :=
  le_sup_left

lemma chart_le_iff :
    chart A M g ≤ B ↔ A ≤ B ∧ ∀ x ∈ M, x / g ∈ B := by
  rw [chart, sup_le_iff, Algebra.adjoin_le_iff, Set.image_subset_iff]
  exact Iff.rfl

lemma div_mem_chart (A : Subalgebra k K) (g : K) (hx : x ∈ M) :
    x / g ∈ chart A M g :=
  (chart_le_iff.mp le_rfl).2 x hx

lemma chart_le_iff_generator (hg : g ∈ extendSpan A M) (hg0 : g ≠ 0) :
    chart A M g ≤ B ↔ A ≤ B ∧ extendSpan B M = principalSpan B g := by
  rw [chart_le_iff]
  refine and_congr_right fun h ↦ ?_
  rw [extendSpan_eq_principalSpan, and_iff_right (extendSpan_mono₂ h le_rfl hg)]
  exact ⟨fun H x hx ↦ (mem_principalSpan_iff_div_mem hg0).mpr (H x hx),
    fun H _ hx ↦ (mem_principalSpan_iff_div_mem hg0).mp (H hx)⟩

lemma chart_le_iff_span {s : Set K} (hM : extendSpan A M = ringSpan A s) (hg0 : g ≠ 0) :
    chart A M g ≤ B ↔ A ≤ B ∧ ∀ x ∈ s, x / g ∈ B := by
  rw [chart_le_iff]
  refine and_congr_right fun h ↦ ?_
  simp_rw [← mem_principalSpan_iff_div_mem hg0]
  change M ≤ principalSpan B g ↔ s ⊆ principalSpan B g
  have hstable := (stable_principalSpan B g).of_le h
  rw [← hstable.extendSpan_le, hM, hstable.ringSpan_le]

lemma finiteType_chart [Algebra.FiniteType k A] (hm : FinitelyGenerated A M) (hg0 : g ≠ 0) :
    Algebra.FiniteType k (chart A M g) := by
  obtain ⟨s, hs, hM⟩ := hm
  have e : chart A M g = A ⊔ Algebra.adjoin k ((· / g) '' s) := by
    apply eq_of_forall_ge_iff
    intro B
    rw [chart_le_iff_span hM hg0, sup_le_iff, Algebra.adjoin_le_iff,
      Set.image_subset_iff]
    exact Iff.rfl
  rw [← Subalgebra.fg_iff_finiteType, e]
  refine Subalgebra.FG.sup ((Subalgebra.fg_iff_finiteType A).mpr inferInstance) ?_
  exact ⟨(hs.image _).toFinset, by rw [Set.Finite.coe_toFinset]⟩

/-- Denominator description when `M` itself is stable under `A`. -/
lemma mem_chart (hM : Stable A M) (hg : g ∈ M) (hg0 : g ≠ 0) :
    x ∈ chart A M g ↔ ∃ n : ℕ, 0 < n ∧ g ^ n * x ∈ M ^ n := by
  constructor
  · have base (x : K) (hx : x ∈ A) : ∃ n : ℕ, 0 < n ∧ g ^ n * x ∈ M ^ n :=
      ⟨1, Nat.zero_lt_one, by rw [pow_one, pow_one]; exact hM.mul_mem_right hg hx⟩
    rw [chart, ← Algebra.adjoin_eq A, ← Algebra.adjoin_union]
    intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨x, hx, rfl⟩
      · exact base _ hx
      · exact ⟨1, Nat.zero_lt_one, by rw [pow_one, pow_one, mul_div_cancel₀ _ hg0]; exact hx⟩
    | algebraMap r => exact base _ (A.algebraMap_mem _)
    | add x y _ _ ih jh =>
      obtain ⟨m, hm, hmx⟩ := ih
      obtain ⟨n, hn, hny⟩ := jh
      refine ⟨m+n, Nat.add_pos_left hm _, ?_⟩
      rw [mul_add]
      apply add_mem
      · rw [add_comm m, pow_add, pow_add, mul_assoc]
        exact Submodule.mul_mem_mul (M.pow_mem_pow hg _) hmx
      · rw [pow_add, pow_add, mul_assoc]
        exact Submodule.mul_mem_mul (M.pow_mem_pow hg _) hny
    | mul x y _ _ ih jh =>
      obtain ⟨m, hm, hmx⟩ := ih
      obtain ⟨n, hn, hny⟩ := jh
      refine ⟨m+n, Nat.add_pos_left hm _, ?_⟩
      rw [pow_add, pow_add, mul_mul_mul_comm]
      exact Submodule.mul_mem_mul hmx hny
  · rintro ⟨n, -, hx⟩
    let B := chart A M g
    have he : extendSpan B M = principalSpan B g :=
      ((chart_le_iff_generator (mem_extendSpan A hg) hg0).mp le_rfl).2
    have hw := mem_extendSpan B hx
    rw [pow_principalSpan he, mem_principalSpan_iff_div_mem (pow_ne_zero _ hg0),
      mul_div_cancel_left₀ _ (pow_ne_zero _ hg0)] at hw
    exact hw

/-! ### Points -/

lemma IsPoint.of_localization_of_mem_extendSpan (h : LocalizationOf (chart A M g) R)
    (hg : g ∈ extendSpan A M) (hg0 : g ≠ 0) : IsPoint A M R := by
  obtain ⟨hAR, he⟩ := (chart_le_iff_generator hg hg0).mp h.le
  refine ⟨hAR, ?_, ⟨g, he⟩, fun S _ hAS hp hd ↦ h.minimal ?_ hd⟩
  · rw [← extendSpan_ne_zero (A := R), he]
    exact principalSpan_eq_zero.not.mpr hg0
  · exact (chart_le_iff_generator hg hg0).mpr
      ⟨hAS, hd.generator_descends hp (extendSpan_mono₂ hAS le_rfl hg) he hg0⟩

lemma IsPoint.of_localization (h : LocalizationOf (chart A M g) R) (hg : g ∈ M) (hg0 : g ≠ 0) :
    IsPoint A M R :=
  IsPoint.of_localization_of_mem_extendSpan h (mem_extendSpan A hg) hg0

lemma IsPoint.localizationOf_chart [IsLocalRing R] (h : IsPoint A M R)
    (hg : g ∈ extendSpan A M) (he : extendSpan R M = principalSpan R g) :
    LocalizationOf (chart A M g) R := by
  have hg0 := generator_ne_zero he h.ne_zero
  refine LocalizationOf.of_minimal ((chart_le_iff_generator hg hg0).mpr ⟨h.le, he⟩) ?_
  intro S _ hS
  obtain ⟨hAS, heS⟩ := (chart_le_iff_generator hg hg0).mp hS
  exact h.minimal S hAS ⟨g, heS⟩

lemma IsPoint.of_equiv (h : IsPoint A M R) (hne : N ≠ 0)
    (he : ∀ (S : Subalgebra k K) [IsLocalRing S], A ≤ S → (Principal S M ↔ Principal S N))
    [IsLocalRing R] :
    IsPoint A N R :=
  ⟨h.le, hne, (he _ h.le).mp h.principal, fun S _ hS hp ↦
    h.minimal S hS ((he S hS).mpr hp)⟩

lemma IsPoint.congr [IsLocalRing R] (h : IsPoint A M R) (he : extendSpan A M = extendSpan A N) :
    IsPoint A N R := by
  refine h.of_equiv ?_ ?_
  · rw [← extendSpan_ne_zero (A := A), ← he, extendSpan_ne_zero]
    exact h.ne_zero
  · intro S _ hS
    rw [Principal, Principal, extendSpan_eq_of_le hS he]

lemma IsPoint.mono_left (h : IsPoint A M R) (hAB : A ≤ B) (hBR : B ≤ R) :
    IsPoint B M R :=
  ⟨hBR, h.ne_zero, h.principal, fun S _ hS ↦ h.minimal S (hAB.trans hS)⟩

lemma IsPoint.restrict [IsLocalRing R] (h : IsPoint B M R) (hAB : PreservesLocalizations A B) :
    IsPoint A M R :=
  ⟨hAB.le.trans h.le, h.ne_zero, h.principal, fun S _ hAS hp hd ↦
    h.minimal S (hAB.le_of_dominatedBy h.le hAS hd) hp hd⟩

lemma IsPoint.localizationOf_of_unit [IsLocalRing R] (h : IsPoint A M R) (hle : M ≤ A.toSubmodule)
    (hu : UnitSpan R M) :
    LocalizationOf A R := by
  refine LocalizationOf.of_minimal h.le ?_
  intro S _ hS hd
  have huS := hd.of_unitSpan (fun _ hx ↦ hS (hle hx)) hu
  exact h.minimal S hS ⟨1, by rw [principalSpan_one]; exact huS.eq⟩ hd

lemma IsPoint.of_localization_of_principal (h : LocalizationOf A R) (hne : M ≠ 0) (hp : Principal R M) :
    IsPoint A M R :=
  ⟨h.le, hne, hp, fun _ _ hS _ ↦ h.minimal hS⟩

variable [IsLocalRing R]

lemma IsPoint.exists_localizationOf_chart (h : IsPoint A M R) :
    ∃ g ∈ M, g ≠ 0 ∧ LocalizationOf (chart A M g) R := by
  obtain ⟨g, hg, hg0, he⟩ := h.principal.exists_mem_ne_zero h.ne_zero
  exact ⟨_, hg, hg0, h.localizationOf_chart (mem_extendSpan A hg) he⟩

lemma IsPoint.essFiniteType [Algebra.FiniteType k A] (h : IsPoint A M R) (hm : FinitelyGenerated A M) :
    Algebra.EssFiniteType k R := by
  obtain ⟨g, -, hg0, hloc⟩ := h.exists_localizationOf_chart
  have := finiteType_chart hm hg0
  exact hloc.essFiniteType

lemma IsPoint.pow (h : IsPoint A M R) {n : ℕ} (hn : n ≠ 0) : IsPoint A (M ^ n) R :=
  h.of_equiv (pow_ne_zero _ h.ne_zero) fun _ _ _ ↦ (principal_pow_iff hn).symm

lemma IsPoint.of_pow {n : ℕ} (h : IsPoint A (M ^ n) R) (hn : n ≠ 0) : IsPoint A M R := by
  refine h.of_equiv ?_ fun _ _ _ ↦ principal_pow_iff hn
  rintro rfl
  exact h.ne_zero (zero_pow hn)

lemma exists_point_dominatedBy (h : A ≤ R) (hne : M ≠ 0) (hp : Principal R M) :
    ∃ S : Subalgebra k K, IsLocalRing S ∧ IsPoint A M S ∧ DominatedBy S R := by
  obtain ⟨g, hg, hg0, he⟩ := hp.exists_mem_ne_zero hne
  obtain ⟨_, _, hloc, hd⟩ :=
    exists_localizationOf_dominatedBy ((chart_le_iff_generator (mem_extendSpan A hg) hg0).mpr ⟨h, he⟩)
  exact ⟨_, ‹_›, IsPoint.of_localization hloc hg hg0, hd⟩

end OAI.AlgebraicGeometry.Blowup
end
-- <<< OAI.AlgebraicGeometry.Blowup.LocalRings


-- >>> OAI.AlgebraicGeometry.Resolution.Atlas.BlowupStalk
section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
/-!
# Points of a global blowup lead to algebraic blowup points

First use the isomorphism off the center to embed each stalk in the common field.
Then we have principality by the universal property, and minimality since a local
ring dominated by the stalk and also principalizing the ideal factors through this
very stalk.
-/

open OAI.RingTheory.CommonField OAI.AlgebraicGeometry.Blowup

universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

variable {X Y : Scheme.{u}} {I : X.IdealSheafData} {f : Y ⟶ X}
  {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Embed a blowup stalk back into a stalk over the generic point. -/
private lemma exists_embedding (h : IsProperModel I f) (y : Y)
    {U : X.Opens} (hy : f y ∈ U) :
    ∃ (x : X) (hx : x ∈ U) (b : Y.presheaf.stalk y →+* X.presheaf.stalk x),
      Function.Injective b ∧
      ∀ a, b (f.stalkMap y (X.presheaf.germ _ _ hy a)) = X.presheaf.germ _ _ hx a := by
  have := h.integral
  have := h.iso
  let η := genericPoint Y
  have hx : f η ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff (f ⁻¹ᵁ U).isOpen).mpr ⟨y, trivial, hy⟩
  obtain ⟨z, hz⟩ := h.dense_preimage.nonempty
  have ho : η ∈ f ⁻¹ᵁ I.support.compl :=
    ((genericPoint_spec Y).mem_open_set_iff (f ⁻¹ᵁ I.support.compl).isOpen).mpr ⟨z, trivial, hz⟩
  have : IsIso (f.stalkMap η) :=
    (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictStalkMap f _ ⟨η, ho⟩).hom).mp
      ((isIso_iff_isIso_stalkMap _).mp h.iso |>.2 ⟨η, ho⟩)
  let e := (asIso (f.stalkMap η)).commRingCatIsoToRingEquiv
  refine ⟨_, hx, e.symm.toRingHom.comp (algebraMap _ Y.functionField),
    e.symm.injective.comp (IsFractionRing.injective _ Y.functionField), fun a => ?_⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨y, hy⟩⟩
  erw [RingHom.comp_apply, f.germ_stalkMap_apply, Y.algebraMap_germ_eq_germToFunctionField]
  exact e.symm_apply_eq.mpr (f.germ_stalkMap_apply _ η hx a).symm

/-- A local ring dominated by a stalk and admitting a compatible map to the
scheme is no smaller than the stalk. -/
private lemma surjective_of_factor {R S : CommRingCat.{u}} [IsLocalRing R] [IsLocalRing S]
    (y : Y) (e : Y.presheaf.stalk y ⟶ R) [IsLocalHom e.hom] (he : Function.Surjective e)
    (i : S ⟶ R) [IsLocalHom i.hom] (g : Spec S ⟶ Y)
    (comm : Spec.map i ≫ g = Spec.map e ≫ Y.fromSpecStalk y) :
    Function.Surjective i := by
  have h : g (closedPoint S) = y := by
    erw [← Spec_closedPoint (f := i), ← Scheme.Hom.comp_apply, comm, Scheme.Hom.comp_apply,
      Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  subst y
  have eq : Scheme.stalkClosedPointTo g ≫ i = e := by
    rw [← Spec.map_inj, ← cancel_mono (Y.fromSpecStalk _), Spec.map_comp, Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk, comm]
  intro r
  obtain ⟨a, rfl⟩ := he r
  rw [← eq]
  exact ⟨_, rfl⟩

private lemma principal_minimal (h : IsProperModel I f) (y : Y)
    {U : X.affineOpens} (hy : f y ∈ U.1)
    {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] (e : Y.presheaf.stalk y ≃+* R)
    (a : Γ(X, U) →+* R) (inj : Function.Injective a)
    (comm : ∀ t, e (f.stalkMap y (X.presheaf.germ _ _ hy t)) = a t) :
    ((I.ideal U).map a).IsPrincipal ∧
    ∀ (S : Type u) [CommRing S] [IsDomain S] [IsLocalRing S] (b : Γ(X, U) →+* S)
      (i : S →+* R), IsLocalHom i → i.comp b = a →
        ((I.ideal U).map b).IsPrincipal → Function.Surjective i := by
  let e' := CommRingCat.ofHom e.toRingHom
  have he : (Spec.map e' ≫ Y.fromSpecStalk y) ≫ f =
      Spec.map (CommRingCat.ofHom a) ≫ U.property.fromSpec := by
    have eq : X.presheaf.germ _ _ hy ≫ f.stalkMap y ≫ e' = CommRingCat.ofHom a := by
      ext t
      exact comm t
    erw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← U.property.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← eq]
    simp only [Spec.map_comp, Category.assoc]
  have hp := h.localLiftCriterion U ⟨_, hy⟩ a inj
  refine ⟨hp.exists_iff.mp ⟨_, he⟩, ?_⟩
  intro S _ _ _ b i hi eq principal
  subst a
  obtain ⟨g, hg⟩ := (h.localLiftCriterion U ⟨_, hy⟩ b (Function.Injective.of_comp inj)).exists_iff.mpr principal
  have : IsLocalHom e'.hom := ⟨fun x h => (isUnit_map_iff e x).mp h⟩
  have : IsLocalHom (CommRingCat.ofHom i).hom := hi
  refine surjective_of_factor y e' e.surjective (CommRingCat.ofHom i) g (hp.unique ?_ he)
  rw [Category.assoc, hg, ← Spec.map_comp_assoc]
  rfl

private lemma range_algebra {T : Type u} [CommRing T] (b : T →+* K)
    (inj : Function.Injective b) {A : Subalgebra k K} (hle : A.toSubring ≤ b.range) :
    ∃ (R : Subalgebra k K) (e : T ≃+* R), A ≤ R ∧ ∀ t, (e t : K) = b t := by
  let R : Subalgebra k K :=
    { b.range with algebraMap_mem' := fun x => hle (A.algebraMap_mem x) }
  have bij : Function.Bijective b.rangeRestrict :=
    ⟨fun _ _ h => inj (congrArg Subtype.val h), b.rangeRestrict_surjective⟩
  exact ⟨R, RingEquiv.ofBijective _ bij, hle, fun _ => rfl⟩

/-- In our common-field coordinates, the local ring at a point of a blowup is an
algebraic blowup point. -/
lemma Realization.exists_stalkEquiv_of_blowup {ι : Type u} (D : Realization X k K ι)
    (h : IsProperModel I f) (y : Y) {i : ι} (hy : f y ∈ (D.chart i).1)
    {M : Submodule k K} (hne : M ≠ 0) (hle : M ≤ (D.coordRing i).toSubmodule)
    (heq : (I.ideal (D.chart i)).map (D.coordEquiv i) = ideal (D.coordRing i) M) :
    ∃ (R : Subalgebra k K) (_ : IsLocalRing R) (e : Y.presheaf.stalk y ≃+* R),
      IsPoint (D.coordRing i) M R ∧
      ∀ a, (e (f.stalkMap y (X.presheaf.germ _ _ hy a)) : K) = D.coordEquiv i a := by
  -- Take the image in K.
  obtain ⟨x, hx, b, hb, hb'⟩ := exists_embedding h y hy
  let g := (D.localRing x).val.toRingHom.comp ((D.stalkEquiv x).toRingHom.comp b)
  have hg : Function.Injective g := Subtype.val_injective.comp ((D.stalkEquiv x).injective.comp hb)
  have hgc (a) : g (f.stalkMap y (X.presheaf.germ _ _ hy a)) = D.coordEquiv i a := by
    simp only [g, RingHom.comp_apply, hb']
    exact D.map_germ hx a
  have hga : (D.coordRing i).toSubring ≤ g.range := by
    rintro a ha
    obtain ⟨t, ht⟩ := (D.coordEquiv i).surjective ⟨a, ha⟩
    exact ⟨_, (hgc t).trans (congrArg Subtype.val ht)⟩
  obtain ⟨R, e, hR, he⟩ := range_algebra g hg hga
  have : IsLocalRing R := IsLocalRing.of_surjective' e.toRingHom e.surjective
  refine ⟨R, this, e, ?_, fun a => (he _).trans (hgc a)⟩
  -- Apply the abstract principality/minimality argument.
  let φ {S : Subalgebra k K} (hS : D.coordRing i ≤ S) :=
    (Subalgebra.inclusion hS).toRingHom.comp (D.coordEquiv i).toRingHom
  have hp {S : Subalgebra k K} (hS : D.coordRing i ≤ S) :
      ((I.ideal (D.chart i)).map (φ hS)).IsPrincipal ↔ Principal S M := by
    rw [← Ideal.map_map]
    change (((I.ideal (D.chart i)).map (D.coordEquiv i)).map (Subalgebra.inclusion hS)).IsPrincipal ↔ _
    rw [heq, map_ideal hS hle]
    exact ideal_isPrincipal_iff (fun _ ha => hS (hle ha))
  obtain ⟨hp₁, hp₂⟩ := principal_minimal h y hy e (φ hR)
    ((Subalgebra.inclusion_injective hR).comp (D.coordEquiv i).injective)
    (fun a => Subtype.ext ((he _).trans (hgc a)))
  refine ⟨hR, hne, (hp hR).mp hp₁, ?_⟩
  intro S _ hS hpS hs a ha
  obtain ⟨s, hs'⟩ := hp₂ S (φ hS) (Subalgebra.inclusion hs.le).toRingHom
    ⟨hs.isLocalHom.1⟩ (by ext; rfl) ((hp hS).mpr hpS) ⟨a, ha⟩
  rw [← show (s : K) = a from congrArg Subtype.val hs']
  exact s.2

end OAI.AlgebraicGeometry.Resolution.Atlas
end
-- <<< OAI.AlgebraicGeometry.Resolution.Atlas.BlowupStalk

-- >>> OAI.RingTheory.CommonField.FiniteGeneration
section
/-!
# Finite generation over a subalgebra

`FinitelyGenerated A M` means that the span of `M` over `A` is finitely generated.
We identify this condition with `Submodule.FG` and deduce that finite generators
can always be chosen in `M`. Over a Noetherian coefficient ring, the condition
passes to subspaces.
-/

section

open scoped Pointwise

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

variable {ι : Type*} {u : Finset ι} {F : ι → Submodule k K}

/-! ### Basic operations -/

lemma finitelyGenerated_congr (h : extendSpan A M = extendSpan A N) :
    FinitelyGenerated A M ↔ FinitelyGenerated A N := by
  rw [FinitelyGenerated, FinitelyGenerated, h]

lemma FinitelyGenerated.extend (h : FinitelyGenerated A M) (hle : A ≤ B) :
    FinitelyGenerated B M := by
  obtain ⟨s, hs, hs'⟩ := h
  exact ⟨s, hs, by rw [← extendSpan_trans hle, hs', extendSpan_ringSpan hle]⟩

lemma finitelyGenerated_extendSpan (h : A ≤ B) :
    FinitelyGenerated B (extendSpan A M) ↔ FinitelyGenerated B M :=
  finitelyGenerated_congr (extendSpan_trans h _)

lemma finitelyGenerated_span (A : Subalgebra k K) (hs : s.Finite) :
    FinitelyGenerated A (Submodule.span k s) :=
  ⟨s, hs, rfl⟩

lemma finitelyGenerated_ringSpan (A : Subalgebra k K) (hs : s.Finite) :
    FinitelyGenerated A (ringSpan A s) :=
  ⟨s, hs, (stable_ringSpan A s).eq⟩

lemma finitelyGenerated_zero (A : Subalgebra k K) : FinitelyGenerated A 0 :=
  (principal_zero A).finitelyGenerated

lemma finitelyGenerated_one (A : Subalgebra k K) : FinitelyGenerated A 1 :=
  (principal_one A).finitelyGenerated

lemma finitelyGenerated_self (A : Subalgebra k K) : FinitelyGenerated A A.toSubmodule :=
  (unitSpan_self A).principal.finitelyGenerated

lemma finitelyGenerated_principalSpan (A : Subalgebra k K) (x : K) :
    FinitelyGenerated A (principalSpan A x) :=
  (principal_principalSpan A x).finitelyGenerated

lemma FinitelyGenerated.mul (h : FinitelyGenerated A M) (h' : FinitelyGenerated A N) :
    FinitelyGenerated A (M * N) := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨t, ht, ht'⟩ := h'
  exact ⟨s * t, hs.mul ht, by rw [extendSpan_mul, hs', ht', ringSpan_mul]⟩

lemma FinitelyGenerated.pow (h : FinitelyGenerated A M) (n : ℕ) : FinitelyGenerated A (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact finitelyGenerated_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma FinitelyGenerated.prod (h : ∀ i ∈ u, FinitelyGenerated A (F i)) :
    FinitelyGenerated A (∏ i ∈ u, F i) :=
  Finset.prod_induction F (FinitelyGenerated A) (fun _ _ => FinitelyGenerated.mul)
    (finitelyGenerated_one _) h

lemma FinitelyGenerated.sup (h : FinitelyGenerated A M) (h' : FinitelyGenerated A N) :
    FinitelyGenerated A (M ⊔ N) := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨t, ht, ht'⟩ := h'
  exact ⟨s ∪ t, hs.union ht, by rw [extendSpan_sup, hs', ht', ringSpan_union]⟩

lemma FinitelyGenerated.iSup {α : Sort*} [Finite α] {F : α → Submodule k K}
    (h : ∀ i, FinitelyGenerated A (F i)) : FinitelyGenerated A (⨆ i, F i) := by
  choose s hs hs' using h
  exact ⟨⋃ i, s i, Set.finite_iUnion hs, by rw [extendSpan_iSup, ringSpan_iUnion]; exact iSup_congr hs'⟩

lemma FinitelyGenerated.add (h : FinitelyGenerated A M) (h' : FinitelyGenerated A N) :
    FinitelyGenerated A (M + N) := h.sup h'

lemma FinitelyGenerated.sum (h : ∀ i ∈ u, FinitelyGenerated A (F i)) :
    FinitelyGenerated A (∑ i ∈ u, F i) :=
  Finset.sum_induction F (FinitelyGenerated A) (fun _ _ => FinitelyGenerated.add)
    (finitelyGenerated_zero _) h

/-! ### Generators and compactness -/

lemma finitelyGenerated_iff_fg : FinitelyGenerated A M ↔ (Submodule.span A (M : Set K)).FG := by
  rw [FinitelyGenerated, Submodule.fg_def]
  simp only [extendSpan_eq, ringSpan_eq, Submodule.restrictScalars_inj]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

lemma FinitelyGenerated.fg (h : FinitelyGenerated A M) : (Submodule.span A (M : Set K)).FG :=
  finitelyGenerated_iff_fg.mp h

/-- Any generating set for a finitely generated span contains a finite generating subset. -/
lemma FinitelyGenerated.exists_subset (h : FinitelyGenerated A M)
    (hs : extendSpan A M = ringSpan A s) :
    ∃ t ⊆ s, t.Finite ∧ extendSpan A M = ringSpan A t := by
  have hfg := h.fg
  rw [extendSpan_eq, ringSpan_eq, Submodule.restrictScalars_inj] at hs
  rw [hs, Submodule.fg_span_iff_fg_span_finset_subset] at hfg
  obtain ⟨t, ht, ht'⟩ := hfg
  exact ⟨t, ht, t.finite_toSet, by rw [extendSpan_eq, ringSpan_eq, hs, ht']⟩

lemma FinitelyGenerated.exists_generators (h : FinitelyGenerated A M) :
    ∃ s ⊆ (M : Set K), s.Finite ∧ extendSpan A M = ringSpan A s :=
  h.exists_subset (ringSpan_coe A M).symm

/-- A finitely generated span contained in a sum of spans lies in a finite subsum. -/
lemma FinitelyGenerated.exists_finset_of_le_iSup (h : FinitelyGenerated A M)
    (hle : extendSpan A M ≤ ⨆ i, extendSpan A (F i)) :
    ∃ s : Finset ι, extendSpan A M ≤ ⨆ i ∈ s, extendSpan A (F i) := by
  simp only [extendSpan_eq, ← Submodule.restrictScalars_iSup,
    Submodule.restrictScalars_le] at hle ⊢
  exact ((Submodule.fg_iff_compact _).mp h.fg).exists_finset_of_le_iSup _ hle

lemma mem_ringSpan_finite (hx : x ∈ ringSpan A s) :
    ∃ t ⊆ s, t.Finite ∧ x ∈ ringSpan A t := by
  obtain ⟨t, ht, ht'⟩ := Submodule.mem_span_finite_of_mem_span (mem_ringSpan_iff.mp hx)
  exact ⟨t, ht, t.finite_toSet, mem_ringSpan_iff.mpr ht'⟩

lemma ideal_fg_iff (h : M ≤ A.toSubmodule) : (ideal A M).FG ↔ FinitelyGenerated A M := by
  change Submodule.FG (ideal A M) ↔ _
  rw [Submodule.fg_def]
  constructor
  · rintro ⟨s, hs, hs'⟩
    exact ⟨_, hs.image _, (ideal_eq_span_iff h s).mp hs'.symm⟩
  · rintro ⟨s, hs, hs'⟩
    have hsub : s ⊆ A := (stable_self A).ringSpan_le.mp (hs' ▸ extendSpan_le_self.mpr h)
    refine ⟨_, hs.preimage Subtype.val_injective.injOn, ?_⟩
    rw [← ideal_extendSpan (le_refl A), hs', ideal_ringSpan hsub]

lemma finitelyGenerated_ofIdeal {I : Ideal A} : FinitelyGenerated A (ofIdeal I) ↔ I.FG := by
  rw [← ideal_fg_iff (ofIdeal_le I), ideal_ofIdeal]

/-! ### Noetherian rings -/

section

variable [IsNoetherianRing A]

lemma FinitelyGenerated.of_le_extendSpan (h : FinitelyGenerated A M) (hle : N ≤ extendSpan A M) :
    FinitelyGenerated A N := by
  rw [← extendSpan_le_extendSpan, extendSpan_eq, extendSpan_eq, Submodule.restrictScalars_le] at hle
  exact finitelyGenerated_iff_fg.mpr (h.fg.of_le hle)

lemma FinitelyGenerated.of_le (h : FinitelyGenerated A M) (hle : N ≤ M) : FinitelyGenerated A N :=
  h.of_le_extendSpan (hle.trans (le_extendSpan A M))

lemma finitelyGenerated_of_le (h : M ≤ A.toSubmodule) : FinitelyGenerated A M :=
  (finitelyGenerated_self A).of_le h

lemma FinitelyGenerated.div (h : FinitelyGenerated A M) (hne : N ≠ 0) :
    FinitelyGenerated A (M / N) := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  apply (h.mul (principal_span_singleton A x⁻¹).finitelyGenerated).of_le
  intro y hy
  exact Submodule.mem_mul_span_singleton.mpr
    ⟨_, Submodule.mem_div_iff_forall_mul_mem.mp hy x hx, mul_inv_cancel_right₀ hx0 y⟩

end

end OAI.RingTheory.CommonField
end
-- <<< OAI.RingTheory.CommonField.FiniteGeneration


-- >>> OAI.RingTheory.CommonField.Map
section
/-!
# Extension of spans along field embeddings

A field embedding `f` sends the span over `A` to the span of the image over
`A.map f`. For a local coefficient ring `B` in the target field, principality
descends to `B.comap f` because a generator can be chosen in the image of the
original subspace. The generation condition then reduces to membership of ratios.
-/

section

namespace OAI.RingTheory.CommonField

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {A : Subalgebra k K} {B : Subalgebra k L} {M N : Submodule k K} {f : K →ₐ[k] L} {x y : K}

/-! ### Transport -/

lemma mem_imageSubmodule (f : K →ₐ[k] L) (hx : x ∈ M) : f x ∈ M.map f.toLinearMap :=
  Submodule.mem_map.mpr ⟨x, hx, rfl⟩

lemma map_prodSubmodule {ι : Type*} (f : K →ₐ[k] L) (u : Finset ι) (F : ι → Submodule k K) :
    (∏ i ∈ u, F i).map f.toLinearMap = ∏ i ∈ u, (F i).map f.toLinearMap :=
  map_prod (Submodule.mapHom f) F u

lemma map_extendSpan (f : K →ₐ[k] L) (A : Subalgebra k K) (M : Submodule k K) :
    (extendSpan A M).map f.toLinearMap = extendSpan (A.map f) (M.map f.toLinearMap) := by
  rw [extendSpan, extendSpan, Subalgebra.map_toSubmodule, Submodule.map_mul]

lemma map_ringSpan (f : K →ₐ[k] L) (A : Subalgebra k K) (s : Set K) :
    (ringSpan A s).map f.toLinearMap = ringSpan (A.map f) (f '' s) := by
  rw [ringSpan, ringSpan, map_extendSpan, Submodule.map_span, AlgHom.coe_toLinearMap]

lemma map_principalSpan (f : K →ₐ[k] L) (A : Subalgebra k K) (x : K) :
    (principalSpan A x).map f.toLinearMap = principalSpan (A.map f) (f x) := by
  rw [principalSpan, principalSpan, map_ringSpan, Set.image_singleton]

lemma Stable.map (h : Stable A M) (f : K →ₐ[k] L) :
    Stable (A.map f) (M.map f.toLinearMap) := by
  rw [Stable, ← map_extendSpan, h.eq]

lemma UnitSpan.map (h : UnitSpan A M) (f : K →ₐ[k] L) :
    UnitSpan (A.map f) (M.map f.toLinearMap) := by
  rw [UnitSpan, ← map_extendSpan, h.eq, Subalgebra.map_toSubmodule]

lemma Principal.map (h : Principal A M) (f : K →ₐ[k] L) :
    Principal (A.map f) (M.map f.toLinearMap) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨f x, by rw [← map_extendSpan, hx, map_principalSpan]⟩

lemma FinitelyGenerated.map (h : FinitelyGenerated A M) (f : K →ₐ[k] L) :
    FinitelyGenerated (A.map f) (M.map f.toLinearMap) := by
  obtain ⟨s, hs, hs'⟩ := h
  exact ⟨f '' s, hs.image _, by rw [← map_extendSpan, hs', map_ringSpan]⟩

lemma map_ne_zeroSubmodule : M.map f.toLinearMap ≠ 0 ↔ M ≠ 0 := by
  rw [Ne, Ne, show (0 : Submodule k L) = Submodule.map f.toLinearMap 0
      from (Submodule.map_bot _).symm,
    (Submodule.map_injective_of_injective (f := f.toLinearMap) f.injective).eq_iff]

/-! ### Extension after transport -/

lemma extendSpan_map_extendSpan (h : A.map f ≤ B) (M : Submodule k K) :
    extendSpan B ((extendSpan A M).map f.toLinearMap) = extendSpan B (M.map f.toLinearMap) := by
  rw [map_extendSpan, extendSpan_trans h]

lemma map_mem_extendSpan (h : A.map f ≤ B) (hx : x ∈ extendSpan A M) :
    f x ∈ extendSpan B (M.map f.toLinearMap) := by
  rw [← extendSpan_map_extendSpan h]
  exact mem_extendSpan _ (mem_imageSubmodule f hx)

lemma extendSpan_map_le (h : A.map f ≤ B) (h' : extendSpan A M ≤ extendSpan A N) :
    extendSpan B (M.map f.toLinearMap) ≤ extendSpan B (N.map f.toLinearMap) := by
  rw [← extendSpan_map_extendSpan h M, ← extendSpan_map_extendSpan h N]
  exact extendSpan_mono B (Submodule.map_mono h')

lemma extendSpan_map_eq (h : A.map f ≤ B) (h' : extendSpan A M = extendSpan A N) :
    extendSpan B (M.map f.toLinearMap) = extendSpan B (N.map f.toLinearMap) := by
  rw [← extendSpan_map_extendSpan h, h', extendSpan_map_extendSpan h]

lemma extendSpan_map_eq_principalSpan (h : A.map f ≤ B) (h' : extendSpan A M = principalSpan A x) :
    extendSpan B (M.map f.toLinearMap) = principalSpan B (f x) := by
  rw [← extendSpan_map_extendSpan h, h', map_principalSpan, extendSpan_principalSpan h]

lemma extendSpan_map_eq_ringSpan {s : Set K} (h : A.map f ≤ B)
    (h' : extendSpan A M = ringSpan A s) :
    extendSpan B (M.map f.toLinearMap) = ringSpan B (f '' s) := by
  rw [← extendSpan_map_extendSpan h, h', map_ringSpan, extendSpan_ringSpan h]

lemma map_le_preimageSubmodule :
    M.map f.toLinearMap ≤ B.toSubmodule ↔ M ≤ (B.comap f).toSubmodule :=
  Submodule.map_le_iff_le_comap

lemma map_le_toSubmodule (h : A.map f ≤ B) (h' : M ≤ A.toSubmodule) :
    M.map f.toLinearMap ≤ B.toSubmodule :=
  map_le_preimageSubmodule.mpr fun _ hx => (Subalgebra.map_le.mp h) (h' hx)

/-! ### Descent -/

lemma map_mem_principalSpan_iff :
    f x ∈ principalSpan B (f y) ↔ x ∈ principalSpan (B.comap f) y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [principalSpan_zero]
  · rw [mem_principalSpan_iff_div_mem ((map_ne_zero f).mpr hy), mem_principalSpan_iff_div_mem hy,
      Subalgebra.mem_comap, map_div₀]

lemma Principal.map_mem_extendSpan_iff (h : Principal (B.comap f) M) :
    f x ∈ extendSpan B (M.map f.toLinearMap) ↔ x ∈ extendSpan (B.comap f) M := by
  obtain ⟨y, hy⟩ := h
  rw [hy, extendSpan_map_eq_principalSpan (Subalgebra.map_le.mpr le_rfl) hy, map_mem_principalSpan_iff]

lemma Principal.extendSpan_map_le_iff (h : Principal (B.comap f) M) :
    extendSpan B (N.map f.toLinearMap) ≤ extendSpan B (M.map f.toLinearMap) ↔
      extendSpan (B.comap f) N ≤ extendSpan (B.comap f) M := by
  constructor
  · intro hle x hx
    exact h.map_mem_extendSpan_iff.mp (hle (map_mem_extendSpan (Subalgebra.map_le.mpr le_rfl) hx))
  · exact extendSpan_map_le (Subalgebra.map_le.mpr le_rfl)

lemma extendSpan_comap_eq_principalSpan_of_mem (hx : x ∈ M) :
    extendSpan (B.comap f) M = principalSpan (B.comap f) x ↔
      extendSpan B (M.map f.toLinearMap) = principalSpan B (f x) := by
  constructor
  · exact extendSpan_map_eq_principalSpan (Subalgebra.map_le.mpr le_rfl)
  · intro h
    refine extendSpan_eq_principalSpan.mpr ⟨mem_extendSpan _ hx, ?_⟩
    intro y hy
    rw [← map_mem_principalSpan_iff, ← h]
    exact mem_extendSpan _ (mem_imageSubmodule f hy)

/-- Descent of principality to the comap of a local ring. -/
lemma principal_comap_iff (f : K →ₐ[k] L) (B : Subalgebra k L) [IsLocalRing B]
    (M : Submodule k K) :
    Principal (B.comap f) M ↔ Principal B (M.map f.toLinearMap) := by
  constructor
  · intro h
    exact (h.map f).extend (Subalgebra.map_le.mpr le_rfl)
  · intro h
    obtain ⟨y, hy, hy'⟩ := h.exists_mem
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨x, (extendSpan_comap_eq_principalSpan_of_mem hx).mpr hy'⟩

lemma extendSpan_comap_eq_principalSpan_iff [IsLocalRing B] :
    extendSpan (B.comap f) M = principalSpan (B.comap f) x ↔
      extendSpan B (M.map f.toLinearMap) = principalSpan B (f x) := by
  constructor
  · exact extendSpan_map_eq_principalSpan (Subalgebra.map_le.mpr le_rfl)
  · intro h
    have hp := (principal_comap_iff f B M).mpr ⟨_, h⟩
    ext y
    rw [← hp.map_mem_extendSpan_iff, h, map_mem_principalSpan_iff]

lemma unitSpan_comap_iff (f : K →ₐ[k] L) (B : Subalgebra k L) [IsLocalRing B]
    (M : Submodule k K) :
    UnitSpan (B.comap f) M ↔ UnitSpan B (M.map f.toLinearMap) := by
  rw [UnitSpan, UnitSpan, ← principalSpan_one, extendSpan_comap_eq_principalSpan_iff,
    map_one, principalSpan_one]

/-! ### Ideals -/

section

variable {F : Type*} [FunLike F A B] [RingHomClass F A B]
  (g : F) (f : K →ₐ[k] L) (hg : ∀ x : A, (g x : L) = f x)
include hg

lemma ofIdeal_map_of_embedding (I : Ideal A) :
    ofIdeal (I.map g) = extendSpan B ((ofIdeal I).map f.toLinearMap) := by
  rw [ofIdeal_map_eq, ← ringSpan_coe, Submodule.map_coe, AlgHom.coe_toLinearMap, coe_ofIdeal,
    Set.image_image, funext hg]

/-- Mapping an ideal along a restriction of the field embedding amounts to
extending the image of its generating subspace. -/
lemma map_ideal_of_embedding (h : M ≤ A.toSubmodule) :
    (ideal A M).map g = ideal B (M.map f.toLinearMap) := by
  have hle : A.map f ≤ B := Subalgebra.map_le.mpr fun x hx => by
    simpa only [Subalgebra.mem_comap, ← hg ⟨x, hx⟩] using (g ⟨x, hx⟩).prop
  rw [← ofIdeal_inj, ofIdeal_map_of_embedding g f hg, ofIdeal_ideal h,
    extendSpan_map_extendSpan hle, ofIdeal_ideal (map_le_toSubmodule hle h)]

end

end OAI.RingTheory.CommonField
end
-- <<< OAI.RingTheory.CommonField.Map


-- >>> OAI.RingTheory.CompletedClosure
section
/-!
# Algebraic extension norms and completed algebraic closures

A complete ultrametric field has a unique extension of its norm to an
algebraic extension. This norm is the spectral norm, including when the
base field is trivially valued. Finite extensions are again complete.

`exists_dense_isAlgClosed` constructs a complete algebraically closed
extension in which the elements algebraic over the original field are dense.
The argument approximates roots to arbitrary accuracy, so it also applies
to inseparable polynomials.

`mem_closure_of_isSeparable` treats relative algebraic closure in a
complete, nontrivially normed field. The completion of a relatively
algebraically closed subfield is relatively separably closed.
-/

section

namespace OAI.RingTheory.CompletedClosure
noncomputable section

open UniformSpace

universe u

section Extension

/-- Every normed field extension of a nonarchimedean field is nonarchimedean. -/
theorem isUltrametricDist (K L : Type*) [NormedField K] [IsUltrametricDist K]
    [NormedField L] [NormedAlgebra K L] : IsUltrametricDist L := by
  rw [isUltrametricDist_iff_forall_norm_natCast_le_one]
  intro n
  rw [← map_natCast (algebraMap K L), norm_algebraMap']
  exact IsUltrametricDist.norm_natCast_le_one K n

variable {K L M : Type*} [NormedField K] [IsUltrametricDist K]

section Trivial

/-- Spectral norm of an algebraic element for a trivially normed base. -/
theorem spectralNorm_eq_one [Field L] [Algebra K L] (h : ∀ a : K, ‖a‖ ≤ 1)
    {x : L} (hx : IsAlgebraic K x) (hx0 : x ≠ 0) : spectralNorm K L x = 1 := by
  have H {y : L} (hy : IsAlgebraic K y) : spectralNorm K L y ≤ 1 :=
    (spectralValue_le_one_iff (minpoly.monic hy.isIntegral)).2 fun _ => h _
  refine le_antisymm (H hx) ?_
  calc
    1 = spectralNorm K L (x * x⁻¹) := by rw [mul_inv_cancel₀ hx0, spectralNorm_one]
    _ ≤ spectralNorm K L x * spectralNorm K L x⁻¹ := spectralNorm_mul hx hx.inv
    _ ≤ spectralNorm K L x := mul_le_of_le_one_right (spectralNorm_nonneg _) (H hx.inv)

/-- Norm of a nonzero algebraic element for a trivially normed base. -/
theorem norm_eq_one [NormedField L] [NormedAlgebra K L] (h : ∀ a : K, ‖a‖ ≤ 1)
    {x : L} (hx : IsAlgebraic K x) (hx0 : x ≠ 0) : ‖x‖ = 1 := by
  have := isUltrametricDist K L
  have H {y : L} (hy : IsAlgebraic K y) (hy0 : y ≠ 0) : ‖y‖ ≤ 1 := by
    rw [← spectralNorm_eq_one h hy hy0]
    exact norm_le_spectralNorm
      (f := (NormedAlgebra.toMulAlgebraNorm K L).toAlgebraNorm)
      (MulRingNorm.isPowMul (NormedAlgebra.toMulAlgebraNorm K L).toMulRingNorm)
      (IsUltrametricDist.isNonarchimedean_norm (R := L)) hy
  refine le_antisymm (H hx hx0) ?_
  calc
    1 = ‖x‖ * ‖x⁻¹‖ := by rw [← norm_mul, mul_inv_cancel₀ hx0, norm_one]
    _ ≤ ‖x‖ := mul_le_of_le_one_right (norm_nonneg _) (H hx.inv (inv_ne_zero hx0))

end Trivial

variable [CompleteSpace K]

section Existence

variable [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- Multiplicativity of spectral norm, including trivially valued base. -/
theorem spectralNorm_mul_eq (x y : L) :
    spectralNorm K L (x * y) = spectralNorm K L x * spectralNorm K L y := by
  by_cases h : ∃ a : K, 1 < ‖a‖
  · let : NontriviallyNormedField K := ⟨h⟩
    exact spectralAlgNorm_mul (K := K) x y
  · push Not at h
    have H {z : L} (hz : z ≠ 0) : spectralNorm K L z = 1 :=
      spectralNorm_eq_one h (Algebra.IsAlgebraic.isAlgebraic _) hz
    obtain rfl | hx := eq_or_ne x 0
    · rw [zero_mul, spectralNorm_zero, zero_mul]
    obtain rfl | hy := eq_or_ne y 0
    · rw [mul_zero, spectralNorm_zero, mul_zero]
    rw [H (mul_ne_zero hx hy), H hx, H hy, one_mul]

variable (K L)

/-- Extending the norm of the complete base field along an algebraic extension. -/

abbrev normedField : NormedField L :=
  let N : MulRingNorm L := { spectralAlgNorm K L with
    map_one' := spectralNorm_one (K := K)
    map_mul' := spectralNorm_mul_eq (K := K) }
  (MulRingNorm.mulRingNormEquivAbsoluteValue N).toNormedField

/-- Compatibility of `CompletedClosure.normedField` with the base. -/

abbrev normedAlgebra :
    letI := normedField K L
    NormedAlgebra K L :=
  letI := normedField K L
  ⟨fun a x => by
    rw [Algebra.smul_def, norm_mul]
    change spectralNorm K L (algebraMap K L a) * ‖x‖ ≤ ‖a‖ * ‖x‖
    rw [spectralNorm_extends]⟩

end Existence

section Uniqueness

variable [NormedField L] [NormedField M] [NormedAlgebra K L] [NormedAlgebra K M]

open IntermediateField in
/-- On any algebraic element, the norm coincides with spectral norm. -/
theorem norm_eq_spectralNorm {x : L} (hx : IsAlgebraic K x) :
    ‖x‖ = spectralNorm K L x := by
  by_cases h : ∃ a : K, 1 < ‖a‖
  · let : NontriviallyNormedField K := ⟨h⟩
    have := adjoin.finiteDimensional hx.isIntegral
    exact (NormedAlgebra.norm_eq_spectralNorm K (AdjoinSimple.gen K x)).trans
      (spectralNorm.eq_of_tower (L := L) _)
  · push Not at h
    obtain rfl | hx0 := eq_or_ne x 0
    · rw [norm_zero, spectralNorm_zero]
    rw [norm_eq_one h hx hx0, spectralNorm_eq_one h hx hx0]

/-- Norms agree for elements with the same nonzero minimal polynomial. -/
theorem norm_eq_of_minpoly_eq {x : L} {y : M} (hx : IsAlgebraic K x)
    (h : minpoly K x = minpoly K y) : ‖x‖ = ‖y‖ := by
  have hy : IsAlgebraic K y := by
    apply IsIntegral.isAlgebraic
    rw [← minpoly.ne_zero_iff, ← h, minpoly.ne_zero_iff]
    exact hx.isIntegral
  rw [norm_eq_spectralNorm hx, norm_eq_spectralNorm hy, spectralNorm, spectralNorm, h]

/-- An algebra map preserves the norm of any algebraic element. -/
theorem norm_map (f : L →ₐ[K] M) {x : L} (hx : IsAlgebraic K x) : ‖f x‖ = ‖x‖ :=
  (norm_eq_of_minpoly_eq hx (minpoly.algHom_eq f f.injective x).symm).symm

/-- An algebra map out of an algebraic extension is an isometry. -/
theorem isometry [Algebra.IsAlgebraic K L] (f : L →ₐ[K] M) : Isometry f :=
  AddMonoidHomClass.isometry_of_norm f fun x =>
    norm_map f (Algebra.IsAlgebraic.isAlgebraic x)

end Uniqueness

variable (K L)

/-- A finite extension of a complete nonarchimedean field is complete. -/
theorem completeSpace_of_finiteDimensional [NormedField L] [NormedAlgebra K L] [FiniteDimensional K L] :
    CompleteSpace L := by
  by_cases h : ∃ a : K, 1 < ‖a‖
  · let : NontriviallyNormedField K := ⟨h⟩
    exact FiniteDimensional.complete K L
  · push Not at h
    have : DiscreteUniformity L := by
      rw [discreteUniformity_iff_setRelId_mem_uniformity, Metric.mem_uniformity_dist]
      refine ⟨1, zero_lt_one, ?_⟩
      intro x y hxy
      change x = y
      by_contra hne
      rw [dist_eq_norm_sub, norm_eq_one h (Algebra.IsAlgebraic.isAlgebraic _)
        (sub_ne_zero.mpr hne)] at hxy
      exact lt_irrefl _ hxy
    infer_instance

end Extension

section Approximation

variable {k K Ω : Type*} [Field k] [NormedField K] [Algebra k K]

open Polynomial in
/-- If `k` is dense in `K`, then in an algebraically closed field `Ω/K`, every
`K`-algebraic element is in the closure of the `k`-algebraic elements. -/
theorem mem_closure_of_isAlgebraic [NormedField Ω] [NormedAlgebra K Ω] [IsAlgClosed Ω]
    [Algebra k Ω] [IsScalarTower k K Ω]
    (hd : DenseRange (algebraMap k K)) {x : Ω} (hx : IsAlgebraic K x) :
    x ∈ closure {y : Ω | IsAlgebraic k y} := by
  -- Approximate the minimal polynomial, then use continuity of roots.
  rw [Metric.mem_closure_iff]
  intro ε hε
  let f : K[X] := minpoly K x
  have hf : f.Monic := minpoly.monic hx.isIntegral
  have hdg : 0 < f.natDegree := minpoly.natDegree_pos hx.isIntegral
  let M := max ‖x‖ 1
  have hM : 0 < M := by unfold M; positivity
  have hδ : 0 < (ε / M) ^ f.natDegree / ((f.natDegree : ℝ) + 1) := by positivity
  obtain ⟨g, hg, hdeg, hc⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd hf hδ
  have hdeg' : (g.map (algebraMap k K)).natDegree = f.natDegree := by
    rw [natDegree_map, hdeg]
  obtain ⟨y, hy, hxy⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hδ
    (show aeval x f = 0 from minpoly.aeval K x) hf (hg.map _) hdeg' hc (IsAlgClosed.splits _)
  have hy' := (mem_aroots'.1 hy).2
  rw [aeval_map_algebraMap] at hy'
  refine ⟨y, show IsAlgebraic k y from ⟨g, hg.ne_zero, hy'⟩, ?_⟩
  rw [dist_eq_norm_sub]
  refine hxy.trans_eq ?_
  rw [mul_div_cancel₀ _ (by positivity),
      Real.pow_rpow_inv_natCast (by positivity) hdg.ne']
  exact div_mul_cancel₀ _ hM.ne'

open IntermediateField in
/-- The completion of an algebraically closed nonarchimedean field stays algebraically
closed, including in positive characteristic. -/
theorem isAlgClosed_of_dense [IsAlgClosed k] [IsUltrametricDist K] [CompleteSpace K]
    (hd : DenseRange (algebraMap k K)) : IsAlgClosed K := by
  let Ω := AlgebraicClosure K
  let := normedField K Ω
  let := normedAlgebra K Ω
  -- `K` is closed in `Ω`, so approximation of algebraic elements gives `Ω = K`.
  have hclosed : IsClosed (Set.range (algebraMap K Ω)) :=
    (AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap' Ω)).isClosedEmbedding.isClosed_range
  have hsurj : Function.Surjective (algebraMap K Ω) := by
    intro x
    refine closure_minimal ?_ hclosed
      (mem_closure_of_isAlgebraic hd (Algebra.IsAlgebraic.isAlgebraic x))
    intro y hy
    change IsAlgebraic k y at hy
    have := adjoin.finiteDimensional hy.isIntegral
    have hbot : y ∈ (⊥ : IntermediateField k Ω) := adjoin_simple_eq_bot_iff.mp
      (eq_bot_of_isAlgClosed_of_isAlgebraic _)
    obtain ⟨a, rfl⟩ := mem_bot.mp hbot
    exact ⟨_, (IsScalarTower.algebraMap_apply k K Ω a).symm⟩
  exact IsAlgClosed.of_ringEquiv Ω K
    (RingEquiv.ofBijective _ ⟨(algebraMap K Ω).injective, hsurj⟩).symm

end Approximation

private theorem exists_dense_complete (K : Type u)
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (_ : NormedAlgebra K Ω),
      Dense {x : Ω | IsAlgebraic K x} := by
  let L := AlgebraicClosure K
  let := normedField K L
  let := normedAlgebra K L
  have := isUltrametricDist K (Completion L)
  have hd : DenseRange (algebraMap L (Completion L)) := Completion.denseRange_coe
  refine ⟨Completion L, inferInstance, inferInstance, inferInstance,
    isAlgClosed_of_dense hd, inferInstance, Dense.mono ?_ hd⟩
  rintro _ ⟨x, rfl⟩
  exact IsAlgebraic.algHom (IsScalarTower.toAlgHom K L (Completion L))
    (Algebra.IsAlgebraic.isAlgebraic x)

/-- A completed algebraic closure as existential data. -/
theorem exists_dense_isAlgClosed (K : Type u) [NormedField K] [IsUltrametricDist K] :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (_ : NormedAlgebra K Ω),
      Dense {x : Ω | IsAlgebraic K x} := by
  have := isUltrametricDist K (Completion K)
  obtain ⟨Ω, _, _, _, _, _, hd⟩ := exists_dense_complete (Completion K)
  let := NormedAlgebra.restrictScalars K (Completion K) Ω
  have : IsScalarTower K (Completion K) Ω := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro x
  refine closure_minimal ?_ isClosed_closure (hd x)
  exact fun _ hy => mem_closure_of_isAlgebraic (K := Completion K) Completion.denseRange_coe hy

end

/-! ## Relative algebraic closure and completion

The inverse function theorem allows us to perturb one polynomial coefficient
at a time while retaining a simple root.
-/

noncomputable section
open Polynomial Set Filter Topology

private theorem simple_root_mem {M : Type*} [NontriviallyNormedField M] [CompleteSpace M]
    (K : Subfield M) (hK : ∀ y : M, IsAlgebraic K y → y ∈ K)
    (s : Finset ℕ) (f : M[X]) (hf : ∀ i, f.coeff i ∈ K.topologicalClosure)
    (hs : ∀ i ∉ s, f.coeff i ∈ K) (x : M) (hx : f.eval x = 0)
    (hd : (derivative f).eval x ≠ 0) :
    x ∈ K.topologicalClosure := by
  induction s using Finset.induction_on generalizing f x with
  | empty =>
    obtain ⟨g, he⟩ : f ∈ lifts (algebraMap K M) :=
      (lifts_iff_coeff_lifts f).mpr fun i => ⟨⟨_, hs i (by simp)⟩, rfl⟩
    change g.map (algebraMap K M) = f at he
    refine K.le_topologicalClosure (hK x ⟨g, ?_, ?_⟩)
    · rintro rfl; exact hd (by simp [← he])
    · rw [← eval_map_algebraMap, he]; exact hx
  | @insert i s _ ih =>
    by_contra hn
    have h0 : x ≠ 0 := fun he => hn (he ▸ zero_mem _)
    -- c(y) is the coefficient at i that would make y a root.
    let v y := f.eval y / y ^ i
    let c y := f.coeff i - v y
    let g y := f - C (v y) * X ^ i
    have dv := (f.hasStrictDerivAt x).div (hasStrictDerivAt_pow i x) (pow_ne_zero _ h0)
    have hv : v x = 0 := by simp [v, hx]
    have ev : ∀ᶠ y in 𝓝 x, (derivative (g y)).eval y ≠ 0 := by
      have cont (p : M[X]) := (p.hasStrictDerivAt x).hasDerivAt.continuousAt
      have cv : ContinuousAt v x := dv.hasDerivAt.continuousAt
      have cd : ContinuousAt (fun y => (derivative (g y)).eval y) x := by
        simp only [g, map_sub, derivative_C_mul, eval_sub, eval_mul, eval_C]
        exact (cont _).sub (cv.mul (cont _))
      exact cd.eventually_ne (by simpa [g, hv])
    have im := Filter.image_mem_map (m := c)
      (inter_mem (K.isClosed_topologicalClosure.isOpen_compl.mem_nhds hn) ev)
    have hmap : Filter.map c (𝓝 x) = 𝓝 (c x) :=
      (dv.const_sub _).map_nhds_eq (by simp [hx, hd, pow_ne_zero _ h0])
    rw [hmap, show c x = f.coeff i by simp [c, hv]] at im
    -- Pick y sufficiently near x, with c(y) in K.
    obtain ⟨_, ⟨y, ⟨hy, hdy⟩, rfl⟩, hc⟩ :=
      (mem_closure_iff_nhds (s := (K : Set M))).mp (hf i) _ im
    change y ∉ K.topologicalClosure at hy
    refine hy (ih (g y) ?_ ?_ y ?_ hdy)
    · intro j
      dsimp [g]
      rw [coeff_C_mul_X_pow]
      split
      · subst j; exact K.le_topologicalClosure hc
      · rw [sub_zero]; exact hf j
    · intro j hj
      dsimp [g]
      rw [coeff_C_mul_X_pow]
      split
      · subst j; exact hc
      · rw [sub_zero]
        exact hs j (by simpa [hj])
    · have h0y : y ≠ 0 := fun he => hy (he ▸ zero_mem _)
      simp [g, v, pow_ne_zero _ h0y]

/-- Every element separable over the completion of a relatively algebraically
closed subfield already belongs to that completion. -/
theorem mem_closure_of_isSeparable {M : Type*} [NormedField M] [CompleteSpace M]
    (hnt : ∃ x : M, 1 < ‖x‖) (K : Subfield M)
    (hK : ∀ y : M, IsAlgebraic K y → y ∈ K)
    (x : M) (hx : IsSeparable K.topologicalClosure x) :
    x ∈ K.topologicalClosure := by
  let : NontriviallyNormedField M := .mk hnt
  let f := (minpoly K.topologicalClosure x).map (algebraMap _ M)
  refine simple_root_mem K hK f.support f ?_ ?_ x ?_ ?_
  · intro i
    simp only [f, coeff_map]
    exact Subtype.property _
  · intro i hi
    rw [show f.coeff i = 0 by simpa [mem_support_iff] using hi]
    exact K.zero_mem
  · exact (eval_map_algebraMap ..).trans (minpoly.aeval ..)
  · simp only [f, derivative_map, eval_map_algebraMap]
    exact Polynomial.Separable.aeval_derivative_ne_zero hx (minpoly.aeval ..)

end
end OAI.RingTheory.CompletedClosure
end
-- <<< OAI.RingTheory.CompletedClosure


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.BranchDistance
section
/-!
# Distance between branches of a finite separable extension

Let `D / C` be a finite separable extension of a complete nonarchimedean
field. A contractive embedding of `C` into an algebraically closed valued
field has finitely many extensions to `D`. These lifts are the branches.
We measure the distance between unitriangular frames by the norm of
their ratio, which is always at least one.

* `SeparatedBranches.exists_lift` descends a minimizing branch to a complete
  field when its distance from a given frame is less than the separation
  between distinct branches.
* `exists_continuous_minRatioNorm` shows that the minimum at Gauss points
  varies continuously over the Berkovich spectrum of the coefficient ring.
* `exists_separable_tests` treats the spectrum of a completed tensor product
  in positive characteristic. Agreement on finitely many separable elements
  puts a pair of embeddings in a given clopen neighborhood of the diagonal.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.BranchDistance

open OAI.RingTheory OAI.LinearAlgebra OAI.Analysis.Nonarchimedean
open scoped NNReal Topology

universe u

variable {n : ℕ}

section

/-! ## Lifts and separation -/

section Lifts

variable {C D M N : Type u} [NormedField C] [NormedField D] [NormedAlgebra C D]
  [NormedField M] [NormedField N]

/-- Frame functoriality for contractive ring homomorphisms. -/
abbrev mapFrame {R S : Type u} [NormedCommRing R] [NormedCommRing S]
    (f :ContractiveHom R S) : Unitriangular n R →* Unitriangular n S :=
  Unitriangular.map f.toRingHom

theorem mapFrame_comp {R S T : Type u} [NormedCommRing R] [NormedCommRing S] [NormedCommRing T]
    (f :ContractiveHom S T) (j :ContractiveHom R S) (z : Unitriangular n R) :
    mapFrame (f.comp j) z = mapFrame f (mapFrame j z) := rfl

theorem norm_mapFrame_div (f :ContractiveHom M N) (x y : Unitriangular n M) :
    ‖mapFrame f x / mapFrame f y‖ = ‖x / y‖ := by
  rw [← map_div]
  exact Unitriangular.norm_map f f.isometry _

/-- Amalgamation into an algebraically closed complete field. -/
theorem amalgamate [IsUltrametricDist M] [IsUltrametricDist N] (i :ContractiveHom C M) (j :ContractiveHom C N) :
    ∃ (P : Type u) (_ : NormedField P) (_ : IsUltrametricDist P) (_ : CompleteSpace P)
      (_ : IsAlgClosed P) (s :ContractiveHom M P) (t :ContractiveHom N P), s.comp i = t.comp j := by
  let := i.toNormedAlgebra
  let := j.toNormedAlgebra
  obtain ⟨F, _, _, _, _, _, _, _, _⟩ := exists_common_extension C M N
  obtain ⟨P, _, _, _, _, _, -⟩ := CompletedClosure.exists_dense_isAlgClosed F
  let f := ContractiveHom.algebraMap F P
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    f.comp (.algebraMap M F), f.comp (.algebraMap N F),
    ContractiveHom.ext fun x => congrArg f ?_⟩
  exact (IsScalarTower.algebraMap_apply C M F x).symm.trans
    (IsScalarTower.algebraMap_apply C N F x)

open IntermediateField in
/-- A separable element whose value in an algebraically closed field is independent
of choice of embedding is in the base field. -/
private theorem mem_range [Algebra.IsAlgebraic C D] [Algebra C M] [IsAlgClosed M]
    {x : D} (hx : IsSeparable C x) (h : ∀ σ τ : D →ₐ[C] M, σ x = τ x) :
    x ∈ Set.range (algebraMap C D) := by
  have : Subsingleton (C⟮x⟯ →ₐ[C] M) := by
    refine ⟨fun σ τ => ?_⟩
    obtain ⟨σ, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := D) σ
    obtain ⟨τ, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := D) τ
    apply adjoin_algHom_ext
    rintro _ (rfl : _ = x)
    exact h σ τ
  have : Nonempty (C⟮x⟯ →ₐ[C] M) := ⟨IsAlgClosed.lift⟩
  apply mem_bot.mp
  rw [← adjoin_simple_eq_bot_iff, ← IntermediateField.finrank_eq_one_iff,
    adjoin.finrank hx.isIntegral,
    ← card_algHom_adjoin_integral C (K := M) hx.isIntegral hx (IsAlgClosed.splits _)]
  exact Nat.card_unique

variable (D) in
/-- A contractive field embedding `D → M` restricting to the given embedding
`β : C → M`. These lifts are the branches of `D / C` over `β`. -/

structure Lift (β :ContractiveHom C M) where
  hom :ContractiveHom D M
  commutes : ∀ c, hom (algebraMap C D c) = β c

namespace Lift

variable {β :ContractiveHom C M}

theorem ext {l₁ l₂ : Lift D β} (h : l₁.hom = l₂.hom) : l₁ = l₂ := by
  cases l₁; cases l₂; congr

instance [FiniteDimensional C D] : Finite (Lift D β) := by
  let := β.toNormedAlgebra
  let f (l : Lift D β) : D →ₐ[C] M := ⟨l.hom.toRingHom, l.commutes⟩
  refine Finite.of_injective f (fun _ _ h => Lift.ext (ContractiveHom.ext ?_))
  exact DFunLike.congr_fun (F := D →ₐ[C] M) h

instance [IsUltrametricDist C] [CompleteSpace C] [Algebra.IsAlgebraic C D]
    [IsAlgClosed M] : Nonempty (Lift D β) := by
  let := β.toNormedAlgebra
  let f : D →ₐ[C] M := IsAlgClosed.lift
  exact ⟨.mk (.ofIsometry f.toRingHom (CompletedClosure.isometry f)) f.commutes⟩

/-- If all lifts agree at x, x is in the base field. -/
theorem mem_range_of_agree [IsUltrametricDist C] [CompleteSpace C]
    [Algebra.IsSeparable C D] [IsAlgClosed M] {x : D}
    (h : ∀ l l' : Lift D β, l.hom x = l'.hom x) :
    x ∈ Set.range (algebraMap C D) := by
  let := β.toNormedAlgebra
  let l (f : D →ₐ[C] M) : Lift D β :=
    .mk (.ofIsometry f.toRingHom (CompletedClosure.isometry f)) f.commutes
  exact mem_range (Algebra.IsSeparable.isSeparable C x) (fun f f' => h (l f) (l f'))

/-- Postcompose a lift with a contractive embedding of the target. -/
def postcomp (f :ContractiveHom M N) (l : Lift D β) : Lift D (f.comp β) :=
  ⟨f.comp l.hom, fun c => congrArg f (l.commutes c)⟩

private theorem mem_range_postcomp {f :ContractiveHom M N} (l : Lift D (f.comp β))
    (h : ∀ x, l.hom x ∈ Set.range f) : l ∈ Set.range (postcomp f) := by
  choose g hg using h
  let H :ContractiveHom D M := {
    toFun := g
    map_one' := f.injective (by rw [hg, map_one, map_one])
    map_zero' := f.injective (by rw [hg, map_zero, map_zero])
    map_mul' _ _ := f.injective (by rw [map_mul, hg, hg, hg, map_mul])
    map_add' _ _ := f.injective (by rw [map_add, hg, hg, hg, map_add])
    norm_le' x := by
      change ‖g x‖ ≤ _
      rw [← f.norm_map, hg, l.hom.norm_map] }
  exact ⟨⟨H, fun c => f.injective ((hg _).trans (l.commutes c))⟩, Lift.ext (ContractiveHom.ext hg)⟩

private theorem sep [Algebra.IsSeparable C D] [NormedAlgebra M N]
    (l : Lift D ((ContractiveHom.algebraMap M N).comp β)) (x : D) : IsSeparable M (l.hom x) := by
  let := β.toNormedAlgebra
  let := ((ContractiveHom.algebraMap M N).comp β).toNormedAlgebra
  have : IsScalarTower C M N := IsScalarTower.of_algebraMap_eq' rfl
  let f : D →ₐ[C] N := ⟨l.hom.toRingHom, l.commutes⟩
  exact ((Algebra.IsSeparable.isSeparable C x).map f f.injective).tower_top M

open IntermediateField in
/-- A lift out of a separable extension into a larger field already takes
values in the original target if the latter is algebraically closed. -/
theorem postcomp_surjective [Algebra.IsSeparable C D] [IsAlgClosed M] (f :ContractiveHom M N) :
    Function.Surjective (postcomp (D := D) (β := β) f) := by
  let := f.toNormedAlgebra
  intro l
  apply mem_range_postcomp
  intro x
  have := adjoin.finiteDimensional (sep (M := M) (β := β) l x).isIntegral
  change l.hom x ∈ Set.range (algebraMap M N)
  exact mem_bot.mp (adjoin_simple_eq_bot_iff.mp (eq_bot_of_isAlgClosed_of_isAlgebraic _))

end Lift

/-- The infimum of the norms of the ratios of images of `g` to `z` over
lifts of `β`. It is a minimum for a nonempty finite set of lifts. -/
def minRatioNorm (g : Unitriangular n D) (β :ContractiveHom C M) (z : Unitriangular n M) : ℝ :=
  ⨅ l : Lift D β, ‖mapFrame l.hom g / z‖

theorem minRatioNorm_le (g : Unitriangular n D) {β :ContractiveHom C M}
    (z : Unitriangular n M) (l : Lift D β) :
    minRatioNorm g β z ≤ ‖mapFrame l.hom g / z‖ := by
  unfold minRatioNorm
  refine ciInf_le ⟨1, ?_⟩ l
  rintro _ ⟨_, rfl⟩
  exact Unitriangular.one_le_norm _

variable (C) in
/-- For distinct contractive embeddings of `D` agreeing over `C`, the ratio
of their images of `g` has norm at least `Δ`. -/
def SeparatedBranches (g : Unitriangular n D) (Δ : ℝ) : Prop :=
  ∀ {T : Type u} [NormedField T] [IsUltrametricDist T] {σ τ :ContractiveHom D T},
    (∀ c : C, σ (algebraMap C D c) = τ (algebraMap C D c)) → ‖mapFrame σ g / mapFrame τ g‖ < Δ → σ = τ

variable [Algebra.IsSeparable C D]

theorem minRatioNorm_postcomp [IsAlgClosed M] (g : Unitriangular n D) (β :ContractiveHom C M)
    (z : Unitriangular n M)
    (f :ContractiveHom M N) :
    minRatioNorm g (f.comp β) (mapFrame f z) = minRatioNorm g β z := by
  unfold minRatioNorm
  rw [← (Lift.postcomp_surjective f).iInf_comp]
  refine iInf_congr fun l => ?_
  exact norm_mapFrame_div f (mapFrame l.hom g) z

variable [IsUltrametricDist M] {g : Unitriangular n D} {Δ : ℝ}

variable [CompleteSpace M] [NormedAlgebra M N] [Algebra.IsAlgebraic M N] [IsAlgClosed N]

/-- A branch at distance less than the separation threshold descends. -/
private theorem SeparatedBranches.descend (h : SeparatedBranches C g Δ) (β :ContractiveHom C M)
    (z : Unitriangular n M)
    (l : Lift D ((ContractiveHom.algebraMap M N).comp β))
    (hd : ‖mapFrame l.hom g / mapFrame (ContractiveHom.algebraMap M N) z‖ < Δ) :
    l ∈ Set.range (Lift.postcomp (ContractiveHom.algebraMap M N)) := by
  have := CompletedClosure.isUltrametricDist M N
  have fixed (σ : N →ₐ[M] N) (x : D) : σ (l.hom x) = l.hom x := by
    let f := ContractiveHom.ofIsometry σ.toRingHom (CompletedClosure.isometry σ)
    change (f.comp l.hom) x = _
    refine DFunLike.congr_fun (h (σ := f.comp l.hom) (τ := l.hom) ?_ ?_) x
    · intro c
      rw [ContractiveHom.comp_apply, l.commutes]
      exact σ.commutes _
    · apply (Unitriangular.norm_div_trans _ (mapFrame (ContractiveHom.algebraMap M N) z) _).trans_lt
      rw [max_lt_iff, Unitriangular.norm_div_symm _ (mapFrame l.hom g)]
      refine ⟨?_, hd⟩
      have e : mapFrame f (mapFrame (ContractiveHom.algebraMap M N) z) =
          mapFrame (ContractiveHom.algebraMap M N) z := by
        apply Unitriangular.ext; intro i j
        exact σ.commutes _
      rwa [mapFrame_comp, ← e, norm_mapFrame_div]
  apply Lift.mem_range_postcomp
  intro x
  exact mem_range (l.sep x) (fun σ τ => (fixed σ x).trans (fixed τ x).symm)

variable [FiniteDimensional C D] [IsUltrametricDist C] [CompleteSpace C]

/-- If the minimum distance taken in an algebraic closure is below the gap,
a minimizing lift exists in the field itself. -/
theorem SeparatedBranches.exists_lift (h : SeparatedBranches C g Δ)
    (β :ContractiveHom C M) (z : Unitriangular n M) {d : ℝ}
    (e : minRatioNorm g ((ContractiveHom.algebraMap M N).comp β)
      (mapFrame (ContractiveHom.algebraMap M N) z) = d)
    (hd : d < Δ) :
    ∃ l : Lift D β, ‖mapFrame l.hom g / z‖ = d := by
  let i := ContractiveHom.algebraMap M N
  obtain ⟨l, hl⟩ : ∃ l : Lift D (i.comp β), ‖mapFrame l.hom g / mapFrame i z‖ =
      minRatioNorm g (i.comp β) (mapFrame i z) := exists_eq_ciInf_of_finite
  obtain ⟨l, rfl⟩ := h.descend β z l ((hl.trans e).trans_lt hd)
  exact ⟨l, (norm_mapFrame_div i _ _).symm.trans (hl.trans e)⟩

end Lifts

/-! ## The frame norm on the Berkovich spectrum -/

/-- Function calculating frame norm from a matrix of absolute values. -/
def height (w : Fin n → Fin n → ℝ) : ℝ :=
  ⨆ ij : Option { ij : Fin n × Fin n // ij.1 < ij.2 }, ij.elim 1 (fun ⟨(i, j), _⟩ =>
    w i j ^ ((↑(j.val - i.val) : ℝ)⁻¹))

theorem continuous_height : Continuous (height (n := n)) := by
  classical
  unfold height
  simp only [← Finset.sup'_univ_eq_ciSup]
  apply Continuous.finset_sup'_apply
  rintro (_|⟨⟨i, j⟩, h⟩) -
  · exact continuous_const
  · exact ((continuous_apply j).comp (continuous_apply i)).rpow_const
      (fun _ => .inr (inv_nonneg.mpr (Nat.cast_nonneg _)))

theorem norm_eq_height {R : Type u} [NormedCommRing R] (g : Unitriangular n R) :
    ‖g‖ = height (fun i j => ‖g i j‖) := by
  refine eq_of_forall_ge_iff (fun r => ?_)
  rw [Unitriangular.norm_le_iff_upper, height, ciSup_le_iff (Set.finite_range _).bddAbove]
  have aux (hr : 1 ≤ r) (i j : Fin n) (hij : i < j) :
      ‖g i j‖ ^ ((↑(j.val - i.val) : ℝ)⁻¹) ≤ r ↔ ‖g i j‖ ≤ r ^ (j.val - i.val) := by
    rw [Real.rpow_inv_le_iff_of_pos (norm_nonneg _) (zero_le_one.trans hr)
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)), Real.rpow_natCast]
  constructor
  · rintro ⟨hr, h⟩ (_|⟨⟨i, j⟩, hij⟩)
    · exact hr
    · exact (aux hr i j hij).mpr (h i j hij)
  · intro h
    exact ⟨h none, fun i j hij => (aux (h none) i j hij).mp (h (some ⟨(i, j), hij⟩))⟩

/-- Unit-radius Tate algebra. -/
abbrev UnitPolydisc (σ : Type) (R : Type u) [NormedCommRing R] [IsUltrametricDist R] :=
  MvTate R (1 : σ → Radius)

end

variable {R S : Type u} [NormedCommRing R] [NormedCommRing S]

/-- Spectral point associated to a contractive homomorphism to a ring
with multiplicative norm (typically a field). -/
def spectrumPoint [IsUltrametricDist S] [NormOneClass S] [NormMulClass S]
    (f :ContractiveHom R S) : BerkovichSpectrum R where
  val :=
    { toFun := fun x => ‖f x‖₊
      map_zero' := by simp
      map_one' := by simp
      map_mul' := by simp
      map_add_le_max' := fun x y => by rw [map_add]; exact IsUltrametricDist.nnnorm_add_le_max .. }
  apply_le_nnnorm := f.norm_le

variable {M N : Type u} [NormedField M] [IsUltrametricDist M]
  [NormedField N] [IsUltrametricDist N]

private theorem spectrumPoint_comp (f :ContractiveHom R M) (i :ContractiveHom M N) :
    spectrumPoint (i.comp f) = spectrumPoint f :=
  BerkovichSpectrum.isEmbedding_eval.injective (funext fun _ => NNReal.eq (i.norm_map _))

private def comap (f :ContractiveHom R S) (x : BerkovichSpectrum S) : BerkovichSpectrum R :=
  ⟨x.val.comap f.toRingHom, fun a => (x.apply_le_nnnorm _).trans (NNReal.coe_le_coe.mp (f.norm_le a))⟩

private theorem comap_spectrumPoint (f :ContractiveHom R S) (i :ContractiveHom S M) :
    comap f (spectrumPoint i) = spectrumPoint (i.comp f) := rfl

/-- Realize a spectral point over a complete algebraically closed valued field. -/
theorem exists_hom_of_spectrumPoint (x : BerkovichSpectrum R) :
    ∃ (M : Type u) (_ : NormedField M) (_ : IsUltrametricDist M)
      (_ : CompleteSpace M) (_ : IsAlgClosed M) (f :ContractiveHom R M), spectrumPoint f = x := by
  obtain ⟨K, _, _, f, hf, -⟩ := x.exists_residueField
  obtain ⟨M, _, _, _, _, _, -⟩ := CompletedClosure.exists_dense_isAlgClosed K
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    (ContractiveHom.algebraMap K M).comp f,
    (spectrumPoint_comp ..).trans (BerkovichSpectrum.isEmbedding_eval.injective (funext hf))⟩

private theorem match_spectrumPoint
    (f :ContractiveHom R M) (g :ContractiveHom R N) (e : spectrumPoint f = spectrumPoint g) :
    ∃ (L : Type u) (_ : NormedField L) (i :ContractiveHom M L) (j :ContractiveHom N L), i.comp f = j.comp g := by
  obtain ⟨K, _, _, k, -, lift⟩ := (spectrumPoint f).exists_residueField
  obtain ⟨s, es⟩ := lift M f (fun _ => rfl)
  obtain ⟨t, et⟩ := lift N g (by rw [e]; intros; rfl)
  obtain ⟨L, _, _, _, _, i, j, h⟩ := amalgamate s t
  exact ⟨L, inferInstance, i, j, by rw [← es, ← et]; exact congrArg (·.comp k) h⟩

variable {C D : Type u} [NormedField C] [NormedField D]

private theorem quotient_comap [NormOneLeOne R] [IsUltrametricDist S] [CompleteSpace S]
    {a :ContractiveHom C R} {b :ContractiveHom C N} {s :ContractiveHom R S} {t :ContractiveHom N S}
    (po : Tensor.IsPushout a b s t) : Topology.IsQuotientMap (comap s) := by
  have cont : Continuous (comap s) :=
    (BerkovichSpectrum.continuous_iff _).mpr (fun r => BerkovichSpectrum.continuous_eval (s r))
  apply cont.isClosedMap.isQuotientMap cont
  intro x
  obtain ⟨M, _, _, _, _, f, rfl⟩ := exists_hom_of_spectrumPoint x
  obtain ⟨L, _, _, _, _, i, j, e⟩ := amalgamate (f.comp a) b
  obtain ⟨k, ek, -⟩ := po.exists_lift (i.comp f) j e
  exact ⟨spectrumPoint k, by rw [comap_spectrumPoint, ek, spectrumPoint_comp]⟩

variable [NormedAlgebra C D]

/-!
## Continuity of the minimum

After extending scalars to an algebraically closed field, the minimum is
taken over a fixed finite set of lifts. Continuity descends along the
quotient map of spectra.
-/

section Distance

private def evalHeight (g : Unitriangular n S) (x : BerkovichSpectrum S) : ℝ :=
  height (fun i j => x.val (g i j))

private theorem evalHeight_spectrumPoint (g : Unitriangular n S) (f :ContractiveHom S M) :
    evalHeight g (spectrumPoint f) = ‖mapFrame f g‖ :=
  (norm_eq_height (mapFrame f g)).symm

private theorem continuous_evalHeight (g : Unitriangular n S) :
    Continuous (evalHeight g) :=
  continuous_height.comp (continuous_pi (fun i => continuous_pi (fun j =>
    NNReal.continuous_coe.comp (BerkovichSpectrum.continuous_eval (g i j)))))

private def ComputesDistance (g : Unitriangular n D) (a :ContractiveHom C R) (z : Unitriangular n R)
    (d : BerkovichSpectrum R → ℝ) : Prop :=
  ∀ {M : Type u} [NormedField M] [IsUltrametricDist M] [IsAlgClosed M] (f :ContractiveHom R M),
    d (spectrumPoint f) = minRatioNorm g (f.comp a) (mapFrame f z)

variable [Algebra.IsSeparable C D]
  (g : Unitriangular n D) (a :ContractiveHom C R) (z : Unitriangular n R)

private theorem exists_computesDistance : ∃ d, ComputesDistance g a z d := by
  -- The distance does not depend on the realization: compare in a common overfield.
  choose K _ _ _ _ k hk using fun x : BerkovichSpectrum R => exists_hom_of_spectrumPoint x
  refine ⟨fun x => minRatioNorm g ((k x).comp a) (mapFrame (k x) z), ?_⟩
  intro M _ _ _ f
  obtain ⟨L, _, i, j, e⟩ := match_spectrumPoint f (k _) (hk (spectrumPoint f)).symm
  dsimp only
  rw [← minRatioNorm_postcomp _ _ _ j, ← minRatioNorm_postcomp _ (f.comp a) _ i,
    ← mapFrame_comp, ← mapFrame_comp, ← ContractiveHom.comp_assoc j, ← e, ContractiveHom.comp_assoc]

variable [FiniteDimensional C D] [IsUltrametricDist C] [CompleteSpace C]

private theorem computesDistance_continuous [NormOneLeOne R]
    {d : BerkovichSpectrum R → ℝ} (hd : ComputesDistance g a z d) : Continuous d := by
  obtain ⟨K, _, _, _, _, _, -⟩ := CompletedClosure.exists_dense_isAlgClosed C
  let b := ContractiveHom.algebraMap C K
  obtain ⟨P, s, t, po⟩ := Tensor.IsPushout.exists_pushout a b
  apply (quotient_comap po).continuous_iff.mpr
  -- After base change all branches are defined over K.
  have eqn : d ∘ comap s = fun x =>
      ⨅ l : Lift D b, evalHeight (mapFrame t (mapFrame l.hom g) / mapFrame s z) x := by
    funext x
    obtain ⟨M, _, _, _, _, f, rfl⟩ := exists_hom_of_spectrumPoint x
    have e : (f.comp s).comp a = (f.comp t).comp b :=
      congrArg (f.comp ·) po.comm
    rw [Function.comp_apply, comap_spectrumPoint, hd, e, minRatioNorm,
      ← (Lift.postcomp_surjective (f.comp t)).iInf_comp]
    refine iInf_congr fun l => ?_
    rw [evalHeight_spectrumPoint, map_div]
    rfl
  let := Fintype.ofFinite (Lift D b)
  rw [eqn]
  simp only [← Finset.inf'_univ_eq_ciInf]
  exact Continuous.finset_inf'_apply _ (fun _ _ => continuous_evalHeight _)

end Distance

/-! ## Restriction along the Gauss section -/

section Gauss
open MvTate Filter

variable {σ : Type} [IsUltrametricDist R]

/-- Gauss point: maximum of coefficient values. -/
private def Gauss (x : BerkovichSpectrum R) (y : BerkovichSpectrum (UnitPolydisc σ R)) : Prop :=
  ∀ h, (∀ d, x.val (coeff d h) ≤ y.val h) ∧ ∃ d, x.val (coeff d h) = y.val h

private theorem gauss_spectrumPoint (f :ContractiveHom R M) :
    Gauss (spectrumPoint f)
      (spectrumPoint (MvTate.map f :ContractiveHom (UnitPolydisc σ R) (UnitPolydisc σ M))) := by
  intro h
  obtain ⟨d, ed⟩ := exists_norm_coeff_mul_weight_eq (MvTate.map f h)
  refine ⟨fun i => ?_, d, ?_⟩
  · have hle := norm_coeff_le (MvTate.map f h) i
    rw [weight_one, mul_one, coeff_map] at hle
    exact NNReal.coe_le_coe.mp hle
  · rw [weight_one, mul_one, coeff_map] at ed
    exact NNReal.eq ed

private theorem Gauss.unique {x : BerkovichSpectrum R} {y z : BerkovichSpectrum (UnitPolydisc σ R)}
    (hy : Gauss x y) (hz : Gauss x z) : y = z := by
  refine BerkovichSpectrum.isEmbedding_eval.injective (funext fun h => ?_)
  obtain ⟨d, ed⟩ := (hy h).2
  obtain ⟨c, ec⟩ := (hz h).2
  exact le_antisymm (ed.symm.trans_le ((hz h).1 d)) (ec.symm.trans_le ((hy h).1 c))

private theorem gauss_continuous {G : BerkovichSpectrum R → BerkovichSpectrum (UnitPolydisc σ R)}
    (hG : ∀ x, Gauss x (G x)) : Continuous G := by
  refine (BerkovichSpectrum.continuous_iff _).mpr (fun h => continuous_iff_continuousAt.mpr fun x =>
    tendsto_order.mpr ⟨?_, ?_⟩)
  · intro r hr
    obtain ⟨d, ed⟩ := (hG x h).2
    have hr : r < x.val (coeff d h) := lt_of_lt_of_eq hr ed.symm
    exact (((BerkovichSpectrum.continuous_eval _).tendsto x).eventually (lt_mem_nhds hr)).mono
      (fun y hy => hy.trans_le ((hG y h).1 d))
  · intro r hr
    have rpos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (zero_le.trans_lt hr)
    let A := {d | ¬ ‖coeff d h‖ < r}
    have fin : A.Finite := eventually_cofinite.mp (by
      simpa only [weight_one, mul_one] using
        h.tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds rpos))
    have ev : ∀ᶠ y in 𝓝 x, ∀ d ∈ A, y.val (coeff d h) < r :=
      (eventually_all_finite fin).mpr fun d _ =>
        ((BerkovichSpectrum.continuous_eval _).tendsto x).eventually
          (gt_mem_nhds (((hG x h).1 d).trans_lt hr))
    filter_upwards [ev] with y hy
    obtain ⟨d, ed⟩ := (hG y h).2
    rw [← ed]
    by_cases hd : ‖coeff d h‖ < r
    · exact (y.apply_le_nnnorm _).trans_lt (NNReal.coe_lt_coe.mp hd)
    · exact hy d hd

section

/-- The Gauss norm of a series over a point of the coefficient spectrum. -/
noncomputable def gaussNorm (g : UnitPolydisc σ R) (x : BerkovichSpectrum R) : ℝ :=
  ⨆ d, (x.val (coeff d g) : ℝ)

private theorem Gauss.norm_eq {x : BerkovichSpectrum R} {y : BerkovichSpectrum (UnitPolydisc σ R)}
    (h : Gauss x y) (g : UnitPolydisc σ R) : gaussNorm g x = (y.val g : ℝ) := by
  obtain ⟨hle, d, hd⟩ := h g
  have hm : IsGreatest (Set.range (fun i => (x.val (coeff i g) : ℝ))) (y.val g : ℝ) :=
    ⟨⟨d, congrArg (fun z : NNReal => (z : ℝ)) hd⟩, by
      rintro _ ⟨i, rfl⟩
      exact NNReal.coe_le_coe.mpr (hle i)⟩
  exact hm.csSup_eq

theorem gaussNorm_apply (g : UnitPolydisc σ R) (k :ContractiveHom R M) :
    gaussNorm g (spectrumPoint k) = ‖MvTate.map k g‖ :=
  (gauss_spectrumPoint k).norm_eq g

theorem continuous_gaussNorm (g : UnitPolydisc σ R) : Continuous (gaussNorm g) := by
  choose G hG using (show ∀ x, ∃ y : BerkovichSpectrum (UnitPolydisc σ R), Gauss x y by
    intro x
    obtain ⟨_, _, _, _, _, f, rfl⟩ := exists_hom_of_spectrumPoint x
    exact ⟨_, gauss_spectrumPoint f⟩)
  have eq : gaussNorm g = fun x => ((G x).val g : ℝ) := funext fun x => (hG x).norm_eq g
  rw [eq]
  exact (BerkovichSpectrum.continuous_eval g).subtype_val.comp (gauss_continuous hG)

/-- Minimum frame ratio norm characterized on algebraically closed overfields. -/
def IsMinRatioNorm (g : Unitriangular n D) (α :ContractiveHom D N) (β :ContractiveHom C N) (d : ℝ) : Prop :=
  ∀ {L : Type u} [NormedField L] [IsUltrametricDist L] [IsAlgClosed L] (f :ContractiveHom N L),
    minRatioNorm g (f.comp β) (mapFrame (f.comp α) g) = d

theorem IsMinRatioNorm.le_one {g : Unitriangular n D} {α :ContractiveHom D N} {β :ContractiveHom C N} {d : ℝ}
    (hd : IsMinRatioNorm g α β d) (e : ∀ c, α (algebraMap C D c) = β c) :
    d ≤ 1 := by
  obtain ⟨L, _, _, _, _, _, -⟩ := CompletedClosure.exists_dense_isAlgClosed N
  let f := ContractiveHom.algebraMap N L
  rw [← hd f]
  refine (minRatioNorm_le (β := f.comp β) _ _ ⟨f.comp α, fun c => congrArg f (e c)⟩).trans ?_
  simp only [div_self', Unitriangular.norm_one, le_refl]

variable [Algebra.IsSeparable C D] [FiniteDimensional C D]
  [IsUltrametricDist C] [CompleteSpace C]

theorem IsMinRatioNorm.exists_lift [CompleteSpace N] {g : Unitriangular n D}
    {α :ContractiveHom D N} {β :ContractiveHom C N} {d Δ : ℝ}
    (hd : IsMinRatioNorm g α β d) (gap : SeparatedBranches C g Δ) (h : d < Δ) :
    ∃ l : Lift D β, ‖mapFrame l.hom g / mapFrame α g‖ = d := by
  let L := AlgebraicClosure N
  let := CompletedClosure.normedField N L
  let := CompletedClosure.normedAlgebra N L
  have := CompletedClosure.isUltrametricDist N L
  exact gap.exists_lift (N := L) β _ (hd _) h

/-- Continuous measure of branch distance at Gauss points. -/
theorem exists_continuous_minRatioNorm [NormOneLeOne R] (g : Unitriangular n D)
    (α :ContractiveHom D (UnitPolydisc σ R)) (β :ContractiveHom C (UnitPolydisc σ R)) :
    ∃ d : BerkovichSpectrum R → ℝ, Continuous d ∧
    ∀ {M N : Type u} [NormedField M] [IsUltrametricDist M] [NormedField N]
      (f :ContractiveHom R M) (i :ContractiveHom (UnitPolydisc σ M) N), Isometry i →
      IsMinRatioNorm g (i.comp ((MvTate.map f).comp α))
        (i.comp ((MvTate.map f).comp β)) (d (spectrumPoint f)) := by
  obtain ⟨d, hd⟩ := exists_computesDistance g β (mapFrame α g)
  choose G hG using (show ∀ x, ∃ y : BerkovichSpectrum (UnitPolydisc σ R), Gauss x y by
    intro x
    obtain ⟨_, _, _, _, _, f, rfl⟩ := exists_hom_of_spectrumPoint x
    exact ⟨_, gauss_spectrumPoint f⟩)
  refine ⟨d ∘ G, (computesDistance_continuous _ _ _ hd).comp (gauss_continuous hG), ?_⟩
  intro M N _ _ _ f i hi L _ _ _ j
  have e : G (spectrumPoint f) = spectrumPoint ((j.comp i).comp (MvTate.map f)) := by
    refine ((hG _).unique (gauss_spectrumPoint f)).trans ?_
    have hiso : Isometry (j.comp i) := j.isometry.comp hi
    exact BerkovichSpectrum.isEmbedding_eval.injective (funext fun h =>
      NNReal.eq (hiso.norm_map_of_map_zero (map_zero _) _).symm)
  rw [Function.comp_apply, e, hd]
  rfl

end
end Gauss

/-! ## Separable tests from clopen sets -/

variable {H : Type u} [NormedField H] [NormedAlgebra H C] [NormedAlgebra H D]
  [IsScalarTower H C D] [IsUltrametricDist H] [IsUltrametricDist C] [IsUltrametricDist D]
  [CompleteSpace H] [CompleteSpace C] [CompleteSpace D]
  [IsUltrametricDist R] [CompleteSpace R] [NormOneLeOne R]

open scoped Tensor

/-- Suppose a continuous function on the spectrum of the pushout of `C`
and `D` over `H` avoids `δ` and is less than `δ` on the diagonal. Then it
is less than `δ` whenever the two embeddings agree on a certain finite
family of elements of `C` separable over `H`. -/
theorem exists_separable_tests (p : ℕ) [Fact p.Prime] [CharP H p]
    {i :ContractiveHom C R} {j :ContractiveHom D R}
    (po : Tensor.IsPushout (.algebraMap H C) (.algebraMap H D) i j)
    {d : BerkovichSpectrum R → ℝ} (hd : Continuous d)
    {δ : ℝ} (avoid : ∀ x, d x ≠ δ)
    (diag : ∀ {M : Type u} [NormedField M] [IsUltrametricDist M]
      [CompleteSpace M] [IsAlgClosed M] (f :ContractiveHom R M),
      (∀ c, f (j (algebraMap C D c)) = f (i c)) → d (spectrumPoint f) < δ) :
    ∃ (m : ℕ) (t : Fin m → C), (∀ k, IsSeparable H (t k)) ∧
      ∀ {M : Type u} [NormedField M] [IsUltrametricDist M]
        [CompleteSpace M] [IsAlgClosed M] (f :ContractiveHom R M),
        (∀ k, f (j (algebraMap C D (t k))) = f (i (t k))) → d (spectrumPoint f) < δ := by
  classical
  let U := {x | d x < δ}
  have cl : IsClopen U := by
    refine ⟨?_, isOpen_lt hd continuous_const⟩
    have : U = {x | d x ≤ δ} :=
      Set.ext fun x => show d x < δ ↔ d x ≤ δ from ⟨le_of_lt, fun h => lt_of_le_of_ne h (avoid x)⟩
    rw [this]
    exact isClosed_le hd continuous_const
  have hp : (p : R) = 0 := by
    rw [← map_natCast (i.comp (.algebraMap H C)), CharP.cast_eq_zero H p, map_zero]
  obtain ⟨e, he, cut⟩ := BerkovichSpectrum.exists_idempotent norm_one_le hp cl
  -- Descend idempotent, then choose decomposition with separable support on the left.
  obtain ⟨l, hi, dense, hl⟩ := po.exists_dense_isometry rfl rfl
  obtain ⟨z, hz, ze⟩ := Tensor.idempotent_descends p l.toRingHom hi dense e he
  obtain ⟨t, b, eqn, sep⟩ := Tensor.exists_separable_decomposition p z hz
  have formula : e = ∑ k, i (t k) * j (b k) := by
    change l z = e at ze
    rw [← ze, congrArg l eqn, map_sum]
    simp only [hl]
  refine ⟨_, t, sep, ?_⟩
  intro M _ _ _ _ f hf
  -- Compare to diagonal.
  let s := f.comp j
  obtain ⟨g, hg, hg'⟩ := po.exists_lift (s.comp (.algebraMap C D)) s
    (ContractiveHom.ext fun x => congrArg s (IsScalarTower.algebraMap_apply H C D x).symm)
  have left (c : C) : g (i c) = f (j (algebraMap C D c)) := DFunLike.congr_fun hg c
  have right (a : D) : g (j a) = f (j a) := DFunLike.congr_fun hg' a
  have agree : g e = f e := by simp only [formula, map_sum, map_mul, left, right, hf]
  have gu : spectrumPoint g ∈ U := diag g (by simp only [left, right, implies_true])
  change spectrumPoint f ∈ U
  by_contra fu
  have a := cut (spectrumPoint g)
  have b := cut (spectrumPoint f)
  rw [ite_eq_left gu] at a
  rw [ite_eq_right fu, sub_zero] at b
  change ‖g (e - 1)‖₊ < 1 at a
  rw [map_sub, map_one, agree, ← map_one f, ← map_sub] at a
  have := (spectrumPoint f).val.map_sub_lt b a
  simp at this

end OAI.AlgebraicGeometry.Resolution.Arcs.BranchDistance
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.BranchDistance


-- >>> OAI.Analysis.Nonarchimedean.Unramified.Extension
section
/-!
# Finite unramified levels in one ambient field

`transport_pair` moves two embeddings into a common algebraically closed field.
`exists_level_of_separation` produces a level via separation on residues. A flexible
version `InLevel.extend` handles separation relative to another field,
also giving enlargement and base change (`IsLevel.enlarge`).
`exists_level_split` produces a level from a separable polynomial with
integral roots that are distinct after reduction.
-/

open OAI.RingTheory

section

namespace OAI.Analysis.Nonarchimedean.Unramified

section Transport
variable {D W Z : Type*} [NormedField D] [NormedField W] [NormedField Z]

theorem isometry_of_isometry_comp
    (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra K D] [Algebra.IsAlgebraic K D] (f : D →+* W)
    (h : Isometry (f.comp (algebraMap K D))) : Isometry f := by
  let := (ContractiveHom.ofIsometry _ h).toNormedAlgebra
  exact CompletedClosure.isometry (K := K) ⟨f, fun _ => rfl⟩

/-- Transport two embeddings agreeing over C back to the standard ambient
field, normalizing the first one. -/
theorem transport_pair (C : Type*) [Field C] [Algebra C D] [Algebra.IsAlgebraic C D]
    [IsUltrametricDist D] [CompleteSpace D] [IsAlgClosed Z]
    (u v : D →+* W) (i : D →+* Z) (hu : Isometry u) (hi : Isometry i)
    (h : ∀ x, u (algebraMap C D x) = v (algebraMap C D x)) :
    ∃ M : Subfield W, ∃ a b : D →+* M, ∃ r : M →+* Z,
      Isometry r ∧ (∀ x, ↑(a x) = u x) ∧ (∀ x, ↑(b x) = v x) ∧ (∀ x, r (a x) = i x) := by
  let := (ContractiveHom.ofIsometry _ hu).toNormedAlgebra
  let := (ContractiveHom.ofIsometry _ hi).toNormedAlgebra
  let := (u.comp (algebraMap C D)).toAlgebra
  have : IsScalarTower C D W := .of_algebraMap_eq fun _ => rfl
  let v' : D →ₐ[C] W := ⟨v, fun x => (h x).symm⟩
  let M := algebraicClosure D W
  have hv (x : D) : v x ∈ M := mem_algebraicClosure_iff.mpr
    ((IsAlgebraic.algHom v' (Algebra.IsAlgebraic.isAlgebraic x)).tower_top D)
  let r : M →ₐ[D] Z := IsAlgClosed.lift
  have hr := @CompletedClosure.isometry D M Z _ _ _ _ _ _ _
    (inferInstanceAs (Algebra.IsAlgebraic D M)) r
  exact ⟨M.toSubfield, algebraMap D M, v.codRestrict M hv, r.toRingHom,
    hr, fun _ => rfl, fun _ => rfl, fun x => r.commutes x⟩

end Transport

open IntermediateField

section Normal
variable {K L Z : Type*} [Field K] [Field L] [Field Z] [Algebra K L] [Algebra K Z]

private def equalizer (f g : L →ₐ[K] Z) : IntermediateField K L :=
  (f.equalizer g).toIntermediateField fun _ h =>
    (map_inv₀ _ _).trans ((congrArg Inv.inv h).trans (map_inv₀ _ _).symm)

private theorem normal_ext [Algebra.IsAlgebraic K L] [h : IsNormalClosure K L Z]
    (σ : Gal(Z/K)) (hσ : ∀ (f : L →ₐ[K] Z) (x), σ (f x) = f x) : σ = 1 := by
  have hfix : ⊤ ≤ equalizer σ.toAlgHom (.id K Z) := by
    rw [← (Algebra.IsAlgebraic.isNormalClosure_iff.mp h).2, normalClosure_le_iff]
    rintro f _ ⟨x, rfl⟩
    exact hσ f x
  exact AlgEquiv.ext fun _ => hfix trivial

private theorem normalClosure_separable [Algebra.IsSeparable K L] :
    Algebra.IsSeparable K (normalClosure K L Z) :=
  (le_separableClosure_iff _ _ _).mp (normalClosure_le_iff.mpr (by
    rintro f _ ⟨x, rfl⟩
    apply mem_separableClosure_iff.mpr
    change (minpoly K (f x)).Separable
    rw [minpoly.algHom_eq f f.injective]
    exact Algebra.IsSeparable.isSeparable K x))

end Normal

variable {Z : Type*} [NormedField Z]
variable {D L M : Subfield Z}

private theorem separates_pair [IsUltrametricDist Z] [IsAlgClosed Z]
    [CompleteSpace D] [Fact (D ≤ L)] [FiniteDimensional D L]
    (h : ∀ f : L →ₐ[D] Z, (∀ x, ‖x‖ ≤ 1 → ‖f x - x‖ ≠ 1) → ∀ x, f x = x)
    {W : Type*} [NormedField W] [NormedAlgebra D W]
    (f g : L →ₐ[D] W) (he : ∀ x, ‖x‖ ≤ 1 → ‖g x - f x‖ ≠ 1) (x) : g x = f x := by
  have := CompletedClosure.completeSpace_of_finiteDimensional D L
  obtain ⟨M, a, b, r, hir, ha, hb, hr⟩ :=
    transport_pair D f.toRingHom g.toRingHom L.subtype (CompletedClosure.isometry f)
      isometry_subtype_coe (fun _ => (f.commutes _).trans (g.commutes _).symm)
  change ∀ x, (a x : W) = f x at ha
  change ∀ x, (b x : W) = g x at hb
  let j : L →ₐ[D] Z := ⟨r.comp b, fun y => by
    have e : b (algebraMap D L y) = a (algebraMap D L y) :=
      Subtype.ext (by rw [hb, ha, g.commutes, f.commutes])
    exact (congrArg r e).trans (hr _)⟩
  rw [← hb, ← ha]
  apply congrArg Subtype.val
  apply r.injective
  rw [hr]
  refine h j (fun y hy => ?_) x
  change ‖r (b y) - L.subtype y‖ ≠ 1
  rw [← hr, ← dist_eq_norm_sub, hir.dist_eq, Subtype.dist_eq, ha, hb, dist_eq_norm_sub]
  exact he y hy

/-- Enlarge to unramified level, given separation on residues for conjugate
embeddings. We pass to the normal closure; separation holds among all
pairs of embeddings, forcing inertia there to be trivial too. -/
theorem exists_level_of_separation [IsUltrametricDist Z] [IsAlgClosed Z]
    [CompleteSpace D] [Fact (D ≤ L)] [FiniteDimensional D L]
    [Algebra.IsSeparable D L]
    (h : ∀ f : L →ₐ[D] Z, (∀ x, ‖x‖ ≤ 1 → ‖f x - x‖ ≠ 1) → ∀ x, f x = x) :
    ∃ N : Subfield Z, ∃ _ : Fact (D ≤ N), IsLevel D N ∧ L ≤ N := by
  let P := normalClosure D L Z
  let N := P.toSubfield
  have : Fact (D ≤ N) := ⟨fun _ hx => P.algebraMap_mem ⟨_, hx⟩⟩
  have hn : L ≤ N := fun _ hx =>
    (IsScalarTower.toAlgHom D L Z).fieldRange_le_normalClosure ⟨⟨_, hx⟩, rfl⟩
  have hnorm : IsNormalClosure D L N :=
    show IsNormalClosure D L P from
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have hs : Algebra.IsSeparable D N := show Algebra.IsSeparable D P from normalClosure_separable
  refine ⟨N, inferInstance,
    ⟨inferInstanceAs (FiniteDimensional D P), @IsGalois.mk _ _ _ _ _ hs hnorm.normal,
      fun σ hσ => ?_⟩, hn⟩
  by_contra! he
  apply hσ
  refine normal_ext (L := L) σ (fun f x => ?_)
  apply separates_pair h f (σ.toAlgHom.comp f) _ x
  intro y hy
  exact he (f y) (le_trans (CompletedClosure.norm_map f (Algebra.IsAlgebraic.isAlgebraic y)).le hy)

theorem IsLevel.separates_embedding [Fact (D ≤ M)]
    (hM : IsLevel D M) (f : M →ₐ[D] Z)
    (hne : f.toRingHom ≠ M.subtype) : ∃ x, ‖x‖ ≤ 1 ∧ ‖f x - x‖ = 1 := by
  have := hM.galois
  let σ := f.restrictNormal' M
  have hσ (x : M) : f x = σ x := (f.restrictNormal_commutes M x).symm
  have hne' : σ ≠ 1 := fun h => hne (RingHom.ext fun x => (hσ x).trans (by rw [h]; rfl))
  obtain ⟨x, hx, hx'⟩ := hM.faithful_on_residue σ hne'
  exact ⟨x, hx, by rw [hσ]; exact hx'⟩

variable {C E : Type*} [Field C] [Field E]

private theorem adjoin_image [Algebra C E] [FiniteDimensional C E] [Algebra.IsSeparable C E]
    {σ : C →+* Z} (hm : ∀ x, σ x ∈ M)
    {τ : E →+* Z} (hτ : ∀ x, τ (algebraMap C E x) = σ x) :
    FiniteDimensional M (adjoin M (Set.range τ)) ∧
    Algebra.IsSeparable M (adjoin M (Set.range τ)) := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element C E
  let := σ.toAlgebra
  let := (σ.codRestrict M hm).toAlgebra
  have : IsScalarTower C M Z := .of_algebraMap_eq fun _ => rfl
  let τ' : E →ₐ[C] Z := ⟨τ, hτ⟩
  have eq : adjoin M (Set.range τ) = M⟮τ a⟯ := by
    refine le_antisymm (adjoin_le_iff.mpr ?_)
      (adjoin_simple_le_iff.mpr (subset_adjoin _ _ ⟨a, rfl⟩))
    have h : ⊤ ≤ comap τ' (M⟮τ a⟯.restrictScalars C) := by
      rw [← ha, adjoin_simple_le_iff]
      exact mem_adjoin_simple_self _ _
    rintro _ ⟨x, rfl⟩
    exact h (show x ∈ (⊤ : IntermediateField C E) from trivial)
  have hs : IsSeparable M (τ a) :=
    ((Algebra.IsSeparable.isSeparable C a).map τ' τ'.injective).tower_top M
  rw [eq]
  exact ⟨adjoin.finiteDimensional hs.isIntegral,
    (isSeparable_adjoin_simple_iff_isSeparable _ _).mpr hs⟩

variable [IsUltrametricDist Z] [IsAlgClosed Z]

section Lift
variable [CompleteSpace D] [Algebra C E] [FiniteDimensional C E] [Algebra.IsSeparable C E]
  {σ : C →+* Z} {τ : E →+* Z}

/--
Separation criterion: conjugates of τ extending σ stay a unit apart on
at least one coordinate τx that is integral after recentering over D.
-/
def HasSeparatedLifts (D : Subfield Z) (σ : C →+* Z) (τ : E →+* Z) : Prop :=
  ∀ u : E →+* Z, (∀ x, u (algebraMap C E x) = σ x) →
    (∃ M : Subfield Z, ∃ _ : Fact (D ≤ M), ∃ t : E →+* M, ∃ f : M →ₐ[D] Z,
      Isometry f ∧ (∀ x, ↑(t x) = τ x) ∧ (∀ x, f (t x) = u x)) →
    u ≠ τ → ∃ x, ∃ d : D, ‖u x - τ x‖ = 1 ∧ ‖τ x - d‖ ≤ 1

private theorem advance [Fact (D ≤ M)] (hM : IsLevel D M) (hm : ∀ x, σ x ∈ M)
    (hτ : ∀ x, τ (algebraMap C E x) = σ x) (h : HasSeparatedLifts D σ τ) :
    ∃ N : Subfield Z, ∃ _ : Fact (D ≤ N), IsLevel D N ∧ M ≤ N ∧ ∀ x, τ x ∈ N := by
  have := hM.finite
  have := hM.galois
  let A := adjoin M (Set.range τ)
  let L := A.toSubfield
  have ml : M ≤ L := fun _ hy => A.algebraMap_mem ⟨_, hy⟩
  have : Fact (M ≤ L) := ⟨ml⟩
  have : Fact (D ≤ L) := ⟨le_trans Fact.out ml⟩
  have : FiniteDimensional M L := (adjoin_image hm hτ).1
  have : Algebra.IsSeparable M L := (adjoin_image hm hτ).2
  have : FiniteDimensional D L := FiniteDimensional.trans D M L
  have : Algebra.IsSeparable D L := Algebra.IsSeparable.trans D M L
  have ht (x) : τ x ∈ L := subset_adjoin _ _ ⟨x, rfl⟩
  suffices ∃ N : Subfield Z, ∃ _ : Fact (D ≤ N), IsLevel D N ∧ L ≤ N by
    obtain ⟨N, _, hN, hn⟩ := this
    exact ⟨N, inferInstance, hN, ml.trans hn, fun x => hn (ht x)⟩
  apply exists_level_of_separation
  intro f hf
  -- First, f fixes M.
  have hsub : (f.comp (IsScalarTower.toAlgHom D M L)).toRingHom = M.subtype := by
    by_contra hn
    obtain ⟨x, hx, he⟩ := hM.separates_embedding _ hn
    exact hf (algebraMap M L x) hx he
  have hsub' (x) : f (algebraMap M L x) = x := DFunLike.congr_fun hsub x
  -- Then f fixes τ E, by the separation test.
  let t := τ.codRestrict L ht
  have fix : f.toRingHom.comp t = τ := by
    have hm' (x : C) : f (t (algebraMap C E x)) = σ x := by
      rw [show t (algebraMap C E x) = algebraMap M L ⟨σ x, hm x⟩ from
           Subtype.ext (hτ x), hsub']
    by_contra hn
    obtain ⟨x, d, hx, hd⟩ := h _ hm'
      ⟨L, inferInstance, t, f, CompletedClosure.isometry f, fun _ => rfl, fun _ => rfl⟩ hn
    apply hf (t x - algebraMap D L d) hd
    rw [map_sub, f.commutes]
    change ‖f (t x) - d - (τ x - d)‖ = 1
    rw [sub_sub_sub_cancel_right]
    exact hx
  have ext : (⟨f.toRingHom, hsub'⟩ : A →ₐ[M] Z) = A.val :=
    algHom_ext_of_eq_adjoin M rfl (by
      rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun fix x)
  exact fun x => DFunLike.congr_fun ext x

/-- Lift level membership along a finite separable extension, if embeddings
are distinguished by residue contrasts as in `HasSeparatedLifts`. -/
theorem InLevel.extend (hσ : InLevel D σ) (hτ : ∀ x, τ (algebraMap C E x) = σ x)
    (h : HasSeparatedLifts D σ τ) : InLevel D τ := by
  obtain ⟨M, _, hM, hm⟩ := hσ
  obtain ⟨N, _, hN, -, hn⟩ := advance hM hm hτ h
  exact ⟨N, inferInstance, hN, hn⟩

end Lift

omit [IsUltrametricDist Z] [IsAlgClosed Z] in
theorem IsLevel.refl (D : Subfield Z) [Fact (D ≤ D)] : IsLevel D D := by
  refine ⟨FiniteDimensional.finiteDimensional_self D, IsGalois.self D, fun σ h => ?_⟩
  exact (h (AlgEquiv.ext fun x => σ.commutes x)).elim

omit [IsUltrametricDist Z] [IsAlgClosed Z] in
theorem InLevel.of_mem {σ : C →+* Z} (h : ∀ x, σ x ∈ D) : InLevel D σ := by
  have : Fact (D ≤ D) := ⟨le_rfl⟩
  exact ⟨D, inferInstance, IsLevel.refl D, h⟩

/-- Enlarge to a common level, allowing extension of the base. -/
theorem IsLevel.enlarge {H : Subfield Z} [Fact (D ≤ M)] [Fact (H ≤ L)]
    [CompleteSpace D] (hm : IsLevel D M) (hl : IsLevel H L) (h : H ≤ D) :
    ∃ N : Subfield Z, ∃ _ : Fact (D ≤ N), IsLevel D N ∧ M ≤ N ∧ L ≤ N := by
  have := hl.finite
  have := hl.galois
  have sep : HasSeparatedLifts D H.subtype L.subtype := by
    intro u hu _ hn
    obtain ⟨x, hx, he⟩ := hl.separates_embedding ⟨u, hu⟩ hn
    exact ⟨x, 0, he, by simpa using hx⟩
  obtain ⟨N, _, hN, mn, ln⟩ := advance (σ := H.subtype) (τ := L.subtype) hm
    (fun x => (h.trans Fact.out) x.prop) (fun _ => rfl) sep
  exact ⟨N, inferInstance, hN, mn, fun _ hy => ln ⟨_, hy⟩⟩

theorem IsLevel.common [Fact (D ≤ M)] [Fact (D ≤ L)] [CompleteSpace D]
    (hm : IsLevel D M) (hl : IsLevel D L) :
    ∃ N : Subfield Z, ∃ _ : Fact (D ≤ N), IsLevel D N ∧ M ≤ N ∧ L ≤ N :=
  hm.enlarge hl le_rfl

theorem InLevel.mono [CompleteSpace M] {σ : C →+* Z}
    (hσ : InLevel D σ) (h : D ≤ M) : InLevel M σ := by
  have : Fact (M ≤ M) := ⟨le_rfl⟩
  obtain ⟨L, _, hl, hu⟩ := hσ
  obtain ⟨N, _, hN, -, ln⟩ := (IsLevel.refl M).enlarge hl h
  exact ⟨N, inferInstance, hN, fun x => ln (hu x)⟩

omit [IsUltrametricDist Z] in
open Polynomial in
/-- Adjoin all roots of a separable polynomial, when integral with
pairwise distinct residues. -/
theorem exists_level_split {f : Polynomial D} (hf : f.Separable)
    (hb : ∀ x ∈ f.rootSet Z, ‖x‖ ≤ 1)
    (hd : ∀ x ∈ f.rootSet Z, ∀ y ∈ f.rootSet Z, x ≠ y → ‖x - y‖ = 1) :
    ∃ M : Subfield Z, ∃ _ : Fact (D ≤ M), IsLevel D M ∧
      f.rootSet Z ⊆ M ∧ (f.map (algebraMap D M)).Splits := by
  let A := adjoin D (f.rootSet Z)
  let M := A.toSubfield
  have : Fact (D ≤ M) := ⟨fun _ hx => A.algebraMap_mem ⟨_, hx⟩⟩
  have : Polynomial.IsSplittingField D M f :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  refine ⟨M, inferInstance, ⟨Polynomial.IsSplittingField.finiteDimensional M f,
    IsGalois.of_separable_splitting_field hf, ?_⟩,
    subset_adjoin _ _, Polynomial.IsSplittingField.splits M f⟩
  intro σ hσ
  by_contra! he
  have hid : σ.toAlgHom = AlgHom.id D M := by
    apply algHom_ext_of_eq_adjoin (S := A) D rfl
    intro x hx
    let y : M := ⟨x, subset_adjoin _ _ hx⟩
    let i := IsScalarTower.toAlgHom D M Z
    have hy : aeval y f = 0 := by
      suffices i (aeval y f) = i 0 from i.injective this
      rw [← aeval_algHom_apply, map_zero]
      exact (mem_rootSet.mp hx).2
    have hσy : i (σ y) ∈ f.rootSet Z := by
      apply mem_rootSet.mpr
      rw [aeval_algHom_apply, aeval_algHom_apply, hy, map_zero, map_zero]
      exact ⟨(mem_rootSet.mp hx).1, rfl⟩
    change σ y = y
    refine i.injective (by_contra fun hn => ?_)
    exact he y (hb x hx) (hd _ hσy x hx hn)
  exact hσ (AlgEquiv.ext (show ∀ x, σ.toAlgHom x = AlgHom.id D M x from DFunLike.congr_fun hid))

namespace IsLevel
omit [IsAlgClosed Z]
variable [Fact (D ≤ M)] [CompleteSpace D] (hm : IsLevel D M)

include hm

theorem complete : CompleteSpace M := by
  have := hm.finite
  exact CompletedClosure.completeSpace_of_finiteDimensional D M

theorem isometry (σ : Gal(M/D)) : Isometry σ := by
  have := hm.finite
  exact CompletedClosure.isometry σ.toAlgHom

theorem norm_map (σ : Gal(M/D)) (x : M) : ‖σ x‖ = ‖x‖ := by
  simpa using (hm.isometry σ).dist_eq x 0

end IsLevel

end OAI.Analysis.Nonarchimedean.Unramified
end
-- <<< OAI.Analysis.Nonarchimedean.Unramified.Extension


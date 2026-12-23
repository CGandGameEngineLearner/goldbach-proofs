import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Linarith
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book007
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book008
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book009
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book010
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book011
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book014
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book015
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book016
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book017
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book018
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book019
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book027

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Center.Resolution
section
/-!
# Regular parameters on the blowup

At each blowup point the ring of invariant monomials satisfies the saturation condition.
Apply the componentwise degree bounds to find generators over its `p`-th powers, including
all nonunit auxiliary coordinates. There are at most as many generators as the transcendence
degree. They form a `p`-basis, giving smoothness. The boundary ideal is a monomial in the
nonunit auxiliary coordinates, which extend to a regular system of parameters.
-/

open OAI.RingTheory
open OAI.RingTheory.Frobenius OAI.RingTheory.Dimension OAI.RingTheory.LocalAlgebra

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded.Center

open OAI.RingTheory.CommonField

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K}

namespace Coordinates.CharacterLift

variable {J T : Type u} [Fintype J] [Fintype T] {F : Coordinates K J T} {s : Set J}
  (g : F.CharacterLift s)

/-- Normalized coordinates, as elements of the ring. -/
def coord (h : F.Saturated s R) (i : J) : R := ⟨g.invariant i, g.invariant_mem h i⟩

variable (h : F.Saturated s R)

lemma unit_iff (i : J) : IsUnit (g.coord h i) ↔ i ∈ s := by
  rw [← UnitIn.coe_iff, ← g.inv_invariant_mem_iff h]
  exact ⟨fun hi => hi.inv_mem, fun hi => ⟨g.invariant_mem h _, hi, g.invariant_ne_zero _⟩⟩

lemma isPSpanning {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k] [CharP R p]
    {Q : Set J} (hgen : g.Generates p R Q) :
    IsPSpanning p (fun i : Q => g.coord h i) := by
  let x (i : Q) := g.coord h i
  -- Take as test algebra the p-span itself, via the inclusion.
  let S := (pSpan p x).map R.val.toRingHom
  have hpow : ∀ y ∈ R, y ^ p ∈ S :=
    fun y hy => Subring.mem_map.mpr ⟨_, pow_mem_pSpan p x ⟨y, hy⟩, rfl⟩
  have halg (a : k) : algebraMap k K a ∈ S := by
    obtain ⟨b, rfl⟩ := surjective_frobenius k p a
    rw [frobenius_def, map_pow]
    exact hpow _ (R.algebraMap_mem b)
  let U : Subalgebra k K := { S with algebraMap_mem' := halg }
  have hle : U ≤ R := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Subring.mem_map.mp (show y ∈ S from hy)
    exact a.prop
  have hcoord : ∀ i ∈ Q, g.invariant i ∈ U :=
    fun i hi => Subring.mem_map.mpr ⟨_, mem_pSpan_self p x ⟨i, hi⟩, rfl⟩
  intro y
  obtain ⟨a, ha, he⟩ := Subring.mem_map.mp
    (show (y : K) ∈ S from hgen U hle hpow hcoord y.prop)
  rw [← show a = y from Subtype.ext he]
  exact mem_pSpan.mp ha

end Coordinates.CharacterLift

namespace AmplePresentation

open Blowup Cox

variable {s : MarkedAlgebra k K} (c : AmplePresentation s) {x : s.CenteredValuation}

/-- Factor a marked coordinate. -/
lemma factor_marked_coordinate (g : c.coordinates.CharacterLift (c.active x))
    {j : c.presentation.Index}
    {b : c.Axis → ℤ}
    (hb : b ≤ 0) (hj : c.frame.degree j = b) :
    c.presentation.coord j = g.invariant (.inl j) * ∏ t, g.invariant (.inr t) ^ (-b t).toNat := by
  have hw : c.coordinates.weight (Sum.elim (unit j) (-b)) = 0 := by
    rw [weight_elim, unit_dot, hj, add_neg_cancel]
  rw [← laurentMonomial_unit c.presentation.coord j, ← c.monomial_elim _ (-b),
    g.monomial_eq_prod hw, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (laurentMonomial_unit (fun i => g.invariant (.inl i)) j) ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr (hb t))]
  rfl

lemma boundary_eq_monomial_ideal (hAR : s.A ≤ R) (g : c.coordinates.CharacterLift (c.active x))
    (h : c.coordinates.Saturated (c.active x) R) :
    ∃ e : c.Axis → ℕ, ideal R s.boundary =
      Ideal.span {∏ t, g.coord h (.inr t) ^ e t} := by
  obtain ⟨b, hb, hmark⟩ := c.compatible.marked
  refine ⟨fun t => (-b t).toNat, ?_⟩
  rw [← ideal_principalSpan]
  apply ideal_congr
  change extendSpan R (ringSpan s.A s.mark) = _
  rw [extendSpan_principalSpan le_rfl, extendSpan_ringSpan hAR,
    ← c.presentation.image_mark]
  change _ = principalSpan R (R.val _)
  simp only [map_prod, map_pow]
  change _ = principalSpan R (∏ t, g.invariant (.inr t) ^ (-b t).toNat)
  apply le_antisymm
  · refine (stable_principalSpan ..).ringSpan_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact mem_principalSpan.mpr
      ⟨_, g.invariant_mem h _, (c.factor_marked_coordinate g hb (hmark j hj)).symm⟩
  · refine (stable_ringSpan ..).principalSpan_le.mpr ?_
    obtain ⟨j, hj, hjact⟩ := c.compatible.exists_active x
    rw [← inv_mul_cancel_left₀ (g.invariant_ne_zero (.inl j)) (∏ t, _),
      ← c.factor_marked_coordinate g hb (hmark j hj)]
    exact (stable_ringSpan ..).mul_mem ((g.inv_invariant_mem_iff h _).mpr hjact)
      (mem_ringSpan R ⟨j, hj, rfl⟩)

variable [PerfectField k] [Fact (ringChar k).Prime]

theorem formallySmooth_and_isMonomial [IsLocalRing R] [Algebra.EssFiniteType k R]
    (hb : c.presentation.VectorBounds c.frame) (hAR : s.A ≤ R)
    (h : c.coordinates.Saturated (c.active x) R) :
    Algebra.FormallySmooth k R ∧ IsMonomial (ideal R s.boundary) := by
  classical
  have : CharP R (ringChar k) := charP_of_injective_algebraMap' k _
  obtain ⟨P, hT, hP, hcert⟩ := c.exists_cartierExpansion hb x
  obtain ⟨g, Q, hPQ, hQ, hgen⟩ :=
    Coordinates.exists_frobenius_generators (c.characterLift x) h hcert
  have hcard : (Nat.card Q : ℕ∞) ≤ enatTrdeg k R := calc
    _ ≤ ((enatTrdeg k K).toNat : ℕ∞) := by
      exact_mod_cast (show Nat.card Q ≤ _ from
        Nat.le_of_add_le_add_right (hQ.trans hP))
    _ ≤ enatTrdeg k K := ENat.natCast_toNat_le_self _
    _ = enatTrdeg k s.A := enatTrdeg_of_isFractionRing k s.A K
    _ ≤ _ := enatTrdeg_le_of_injective (Subalgebra.inclusion hAR)
      (Subalgebra.inclusion_injective hAR)
  have hbasis := OAI.RingTheory.Frobenius.isPBasis_of_isPSpanning k (g.isPSpanning h hgen) hcard
  refine ⟨hbasis.formallySmooth k, ?_⟩

  -- Discard the active (unit) auxiliary coordinates from the boundary monomial.
  let act (t : c.Axis) := Sum.inr t ∈ c.active x
  obtain ⟨e, he⟩ := c.boundary_eq_monomial_ideal hAR g h
  have hunit : IsUnit (∏ t : { t // act t }, g.coord h (.inr t) ^ e t) :=
    IsUnit.prod_univ_iff.mpr fun t => IsUnit.pow _ ((g.unit_iff h _).mpr t.prop)
  rw [he, ← Fintype.prod_subtype_mul_prod_subtype act, Ideal.span_singleton_mul_left_unit hunit]

  -- The other auxiliary coordinates are parameters since they are in the p-basis.
  let σ (t : { t // ¬ act t }) : Q := ⟨.inr t, hPQ ⟨hT _, t.prop⟩⟩
  have hσ : Function.Injective σ :=
    fun _ _ h' => Subtype.ext (Sum.inr.inj (congrArg Subtype.val h'))
  have hparams : PartialParameters (fun t : { t // ¬ act t } => g.coord h (.inr t)) :=
    hbasis.partialParameters σ hσ fun t => (g.unit_iff h _).not.mpr t.prop
  exact IsMonomial.of_params hparams _

/-- The ample character cuts out a homogeneous center with the prescribed support.
At each local ring of its blowup, saturation gives smoothness and monomiality. -/
theorem resolves_boundary [Algebra.EssFiniteType k K] (c : AmplePresentation s)
    (hb : c.presentation.VectorBounds c.frame) :
    s.HasResolvingCenter := by
  obtain ⟨S, hS, hne, hsupp, hbl⟩ := c.exists_saturated_blowup
  refine ⟨S, hS, hne, ⟨hsupp, ?_⟩⟩
  intro R _ hpt
  have : Algebra.EssFiniteType k R := hpt.essFiniteType
    (finitelyGenerated_ringSpan _ S.finite_toSet)
  obtain ⟨x, hsat⟩ := hbl R hpt
  exact c.formallySmooth_and_isMonomial hb hpt.le hsat

end AmplePresentation

end

end OAI.AlgebraicGeometry.Resolution.Graded.Center
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Center.Resolution


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.Basic
section
/-!
# Families of valuations over a marked algebra

A refined valuation is bounded below by the tilt of a centered valuation and above by the
grading valuation. Their difference, `residualValue`, bounds the centered valuation of the
leading term. On homogeneous generators we compare the maximum of these residual values
with the value of the ideal.

Common maximum formulas and a finite cover by Cartier frames give the degree
bounds for a scalar presentation.
-/

open OAI.RingTheory

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Graded

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : MarkedAlgebra k K}

/-- A family of valuations bounded below by the tilted valuations and above by
the grading. Each marked element retains a gap of at least the boundary depth. -/
structure ValuationFamily (s : MarkedAlgebra k K) where
  valuation : s.CenteredValuation → LogValuation K ValueField
  trivial : ∀ x, (valuation x).Trivial k
  tilt_le : ∀ x {f}, f ∈ s.A → (s.tilt x).value f ≤ (valuation x).value f
  le_weight : ∀ x {f}, f ∈ s.A → (valuation x).value f ≤ s.weight.valuation.value f
  eq_weight_of_depth_zero : ∀ x : s.CenteredValuation, x.depth = 0 → ∀ {f}, f ∈ s.A →
    (valuation x).value f = s.weight.valuation.value f
  mark_gap : ∀ x {f}, f ∈ s.mark → (valuation x).value f - s.weight.valuation.value f ≤ -x.depth

namespace ValuationFamily

variable (c : ValuationFamily s) (x : s.CenteredValuation) {f h : K}

/-- Difference between the refined and grading valuations. -/
def residualValue (f : K) : ValueField :=
  (c.valuation x).value f - s.weight.valuation.value f

lemma residualValue_nonpos (hf : f ∈ s.A) : c.residualValue x f ≤ 0 :=
  sub_nonpos.mpr (c.le_weight x hf)

lemma residualValue_eq_zero (hx : x.depth = 0) (hf : f ∈ s.A) : c.residualValue x f = 0 :=
  sub_eq_zero.mpr (c.eq_weight_of_depth_zero x hx hf)

lemma lead_le_residualValue (hf : f ∈ s.A) :
    x.valuation.value (s.weight.lead f) ≤ c.residualValue x f := by
  rw [residualValue, le_sub_iff_add_le', ← s.tilt_value]
  exact c.tilt_le x hf

lemma le_residualValue (hf : f ∈ s.A) (hh : s.weight.Homogeneous f) :
    x.valuation.value f ≤ c.residualValue x f := by
  have H := c.lead_le_residualValue x hf
  rw [hh.lead_eq] at H
  exact H

lemma residualValue_zero : c.residualValue x 0 = 0 := by simp [residualValue]

lemma residualValue_one : c.residualValue x 1 = 0 := by simp [residualValue]

lemma residualValue_mul (hf : f ≠ 0) (hh : h ≠ 0) :
    c.residualValue x (f * h) = c.residualValue x f + c.residualValue x h := by
  rw [residualValue, residualValue, residualValue, (c.valuation x).value_mul hf hh,
    s.weight.valuation.value_mul hf hh]
  exact add_sub_add_comm _ _ _ _

lemma residualValue_pow (f : K) (n : ℕ) : c.residualValue x (f ^ n) = n • c.residualValue x f := by
  simp [residualValue, smul_sub]

lemma residualValue_div (hf : f ≠ 0) (hh : h ≠ 0) :
    c.residualValue x (f / h) = c.residualValue x f - c.residualValue x h := by
  rw [residualValue, residualValue, residualValue, (c.valuation x).value_div hf hh,
    s.weight.valuation.value_div hf hh]
  exact sub_sub_sub_comm _ _ _ _

lemma residualValue_laurentMonomial {J : Type u} [Fintype J] {z : J → K}
    (hz : ∀ j, z j ≠ 0) (a : J → ℤ) :
    c.residualValue x (laurentMonomial z a) = Cox.dot a (fun j => c.residualValue x (z j)) := by
  rw [residualValue, value_laurentMonomial _ hz,
    value_laurentMonomial _ hz, ← Cox.dot_sub]
  rfl

/-- The residual value is infinitesimal, even on arbitrary rational functions. -/
lemma residualValue_small (f : K) (a : ℝ) (ha : 0 < a) :
    |c.residualValue x f| < algebraMap ℝ ValueField a := by
  by_cases hf : f = 0
  · rw [hf, residualValue_zero, abs_zero]
    exact algebraMap_pos _ ha
  obtain ⟨p, q, _, hpq⟩ := IsFractionRing.div_surjective s.A f
  change (p : K) / (q : K) = f at hpq
  rw [← hpq] at hf ⊢
  have hp : (p : K) ≠ 0 := fun h => hf (by rw [h, zero_div])
  have hq : (q : K) ≠ 0 := fun h => hf (by rw [h, div_zero])
  have bd (y : s.A) : -algebraMap ℝ ValueField a < c.residualValue x y :=
    lt_of_lt_of_le (abs_lt.mp (x.infinitesimal _ a ha)).1 (c.lead_le_residualValue x y.property)
  rw [residualValue_div _ _ hp hq, abs_lt]
  constructor
  · apply (bd p).trans_le
    rw [le_sub_iff_add_le]
    exact add_le_of_nonpos_right (c.residualValue_nonpos x q.property)
  · apply (sub_le_sub_right (c.residualValue_nonpos x p.property) (c.residualValue x q)).trans_lt
    rw [zero_sub]
    exact neg_lt.mp (bd q)

lemma value_lt_of_lt (hlt : s.weight.valuation.value f < s.weight.valuation.value h) :
    (c.valuation x).value f < (c.valuation x).value h := by
  obtain ⟨a, ha⟩ := s.weight.value_real f
  obtain ⟨b, hb⟩ := s.weight.value_real h
  rw [← ha, ← hb] at hlt
  have he : 0 < (b - a) / 2 := half_pos (sub_pos.mpr ((algebraMap_strictMono _).lt_iff_lt.mp hlt))
  have hf := (abs_lt.mp (c.residualValue_small x f _ he)).2
  have hh := (abs_lt.mp (c.residualValue_small x h _ he)).1
  rw [residualValue, map_div₀, map_sub, map_ofNat, ha, hb] at hf hh
  linarith only [hf, hh]

lemma valuation_lt_of_lt (hlt : s.weight.valuation f < s.weight.valuation h) :
    (c.valuation x) f < (c.valuation x) h := by
  have hh : h ≠ 0 := s.weight.valuation.ne_bot_iff.mp (bot_lt_of_lt hlt).ne'
  by_cases hf : f = 0
  · rw [hf, (c.valuation x).map_zero]
    exact bot_lt_iff_ne_bot.mpr ((c.valuation x).ne_bot hh)
  rw [s.weight.valuation.eq_value hf, s.weight.valuation.eq_value hh, WithBot.coe_lt_coe] at hlt
  rw [(c.valuation x).eq_value hf, (c.valuation x).eq_value hh, WithBot.coe_lt_coe]
  exact c.value_lt_of_lt x hlt

lemma valuation_lead (f : K) : (c.valuation x) (s.weight.lead f) = (c.valuation x) f := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
  apply (c.valuation x).map_eq_of_sub_lt
  rw [(c.valuation x).map_sub_swap]
  exact c.valuation_lt_of_lt x (s.weight.sub_lead hf)

lemma value_lead (f : K) : (c.valuation x).value (s.weight.lead f) = (c.valuation x).value f := by
  rw [LogValuation.value, LogValuation.value, c.valuation_lead]

lemma residualValue_lead (f : K) : c.residualValue x (s.weight.lead f) = c.residualValue x f := by
  rw [residualValue, residualValue, value_lead, s.weight.value_lead]

/-- Taking leading parts preserves the value bound on the contributing terms.
On terms of top degree the grading offsets cancel. -/
lemma lead_mem_span {S : Set K} (hf : f ∈ Submodule.span k S)
    (hb : ∀ t ∈ S, c.valuation x t ≤ c.valuation x f) :
    s.weight.lead f ∈ Submodule.span k
      (s.weight.lead '' {t ∈ S | c.residualValue x t ≤ c.residualValue x f}) := by
  have hb' : ∀ t ∈ S, s.weight.valuation t ≤ s.weight.valuation f := by
    intro t ht
    exact le_of_not_gt fun h => (hb t ht).not_gt (c.valuation_lt_of_lt x h)
  apply Submodule.span_mono _ (s.weight.lead_mem_span_tight hf hb')
  apply Set.image_mono
  rintro t ⟨ht, he⟩
  refine ⟨ht, ?_⟩
  by_cases hf0 : f = 0
  · rw [hf0, s.weight.valuation.map_zero, s.weight.valuation.eq_bot_iff] at he
    rw [hf0, he]
  have ht0 : t ≠ 0 := s.weight.valuation.ne_bot_iff.mp (he.symm ▸ s.weight.valuation.ne_bot hf0)
  rw [s.weight.valuation.eq_value ht0, s.weight.valuation.eq_value hf0, WithBot.coe_eq_coe] at he
  have H := hb t ht
  rw [(c.valuation x).eq_value ht0, (c.valuation x).eq_value hf0, WithBot.coe_le_coe] at H
  rw [residualValue, residualValue, he, sub_le_sub_iff_right]
  exact H

end ValuationFamily

namespace ValuationFamily

variable (c : ValuationFamily s)

/-- The original centered valuation and the residual value attain the same
maximum on this generating set. -/
def HasSharedMaximum (b : HomogeneousGenerators s) : Prop :=
  ∀ x, b.max (c.residualValue x) = b.value x

lemma value_le (b : HomogeneousGenerators s) (x : s.CenteredValuation) :
    b.value x ≤ b.max (c.residualValue x) :=
  b.max_le _ fun _ hf =>
    (c.le_residualValue x (b.mem hf) (b.homogeneous hf)).trans (b.le_max _ hf)

lemma mark_shared : c.HasSharedMaximum (HomogeneousGenerators.boundary s) := by
  intro x
  refine le_antisymm ?_ (c.value_le _ _)
  rw [HomogeneousGenerators.value_boundary]
  exact (HomogeneousGenerators.boundary s).max_le _ fun _ hf => c.mark_gap x hf

lemma HasSharedMaximum.value_eq_zero {c : ValuationFamily s} {b : HomogeneousGenerators s}
    (h : c.HasSharedMaximum b)
    (x : s.CenteredValuation) (hx : x.depth = 0) : b.value x = 0 := by
  rw [← h x]
  exact b.max_const _ fun _ hf => c.residualValue_eq_zero x hx (b.mem hf)

/-- Every residual value is expressed as a rational difference of shared maxima. -/
def HasIdealValues (c : ValuationFamily s) : Prop :=
  ∀ f ∈ s.A, ∃ M : ℤ, 0 < M ∧ ∃ b b', c.HasSharedMaximum b ∧ c.HasSharedMaximum b' ∧ ∀ x,
    M • c.residualValue x f = b.value x - b'.value x

/-- A presentation which records the residual values of the given generators exactly. -/
structure CoversGenerators (c : ValuationFamily s) (Z : HomogeneousGenerators s) (P : Presentation s)
    {T : Type u} [Fintype T] (F : P.Frame T) : Prop where
  le_weight : ∀ x j, c.residualValue x (P.coord j) ≤ F.weight x j
  covers : ∀ f ∈ Z.elems, ∃ j, P.coord j = f ∧ ∀ x, c.residualValue x f = F.weight x j

/-- Some finite set of generators forces uniform scalar bounds for all presentations covering it. -/
def AdmitsScalarBounds (c : ValuationFamily s) : Prop :=
  ∃ Z : HomogeneousGenerators s, ∀ (P : Presentation s) {T : Type u} [Fintype T] (F : P.Frame T),
    c.CoversGenerators Z P F → P.ScalarBounds F

end ValuationFamily

/-- A simultaneous extension has common maximum formulas and a finite cover by Cartier frames. -/
structure ValuationFamily.HasFiniteCover (c : ValuationFamily s) : Prop where
  commonMax : ∀ {f}, f ∈ s.A → Simultaneous.CommonMax Set.univ s.parameters
    (fun (h : s.A) (x : s.CenteredValuation) => (s.tilt x).value (h : K))
    (fun (h : s.A) (x : s.CenteredValuation) => (c.valuation x).value (h : K))
    (fun x => (c.valuation x).value f)
  frames : ∃ Z : Set (Simultaneous.CartierFrame s.A), Z.Finite ∧
    ∀ x, ∃ F ∈ Z, F.IsAdaptedPair (s.tilt x) (c.valuation x)

end OAI.AlgebraicGeometry.Resolution.Graded
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.Basic


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.CartierExpansion
section
/-!
# Laurent certificates from a finite frame cover

Apply `Simultaneous.CartierFrame.exists_monomial_expansion` to each frame in the cover.
Each expansion term is a monomial of the form

`(y / d^3)^q ∏ x_i^e_i`

where `x_i` are frame coordinates, `d` is the frame denominator, `q` is divisible by
the characteristic, and `y` comes from a fixed finite set. All these variables are in
the affine algebra but need not be homogeneous.

Choose the leading parts of these variables as distinguished generators.
Assume a presentation records their residual values exactly. At each centered
valuation, choose an adapted frame. Expand every entry of the presentation and take leading parts
(`ValuationFamily.lead_mem_span`). These terms are Laurent monomials in the distinguished
generators and satisfy `Presentation.ScalarBounds`.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily

universe u

section Exponents

open Cox

variable {I J : Type*} [Fintype I]
variable (ξ : I → J) (d y : J) (q : ℕ) (e : I → ℕ)

/-- Exponent vector of an expansion term, using variable indices `ξ`, `d`, `y`. -/
private def exponent : J → ℤ :=
  (q : ℤ) • (unit y - (3 : ℤ) • unit d) +
    dot (fun i => (e i : ℤ)) (fun i => unit (ξ i))

private lemma exponent_nonneg (j : J) (hj : j ≠ d) :
    0 ≤ exponent ξ d y q e j := by
  rw [exponent, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply,
    unit_of_ne hj, smul_zero, sub_zero, dot_apply]
  exact add_nonneg
    (mul_nonneg (Int.natCast_nonneg q) (unit_nonneg y j))
    (dot_nonneg (fun _ => Int.natCast_nonneg _) (fun _ => unit_nonneg _ _))

private lemma dvd_exponent {p : ℕ} (hp : p ∣ q)
    (j : J) (hj : j ∉ Set.range ξ) :
    (p : ℤ) ∣ exponent ξ d y q e j := by
  have hz : (fun i => unit (ξ i) j) = 0 :=
    funext fun i => unit_of_ne fun h => hj ⟨i, h.symm⟩
  rw [exponent, Pi.add_apply, dot_apply, hz, dot_zero, add_zero,
    Pi.smul_apply, smul_eq_mul]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp) _

variable [Fintype J]

private lemma laurentMonomial_exponent {K : Type*} [Field K] (z : J → K) (hz : ∀ j, z j ≠ 0) :
    laurentMonomial z (exponent ξ d y q e) =
      (z y / z d ^ 3) ^ q * ∏ i, z (ξ i) ^ e i := by
  simp only [exponent, laurentMonomial_add hz, laurentMonomial_smul,
    laurentMonomial_sub hz, laurentMonomial_dot hz, laurentMonomial_unit,
    zpow_natCast, zpow_ofNat]
  rw [laurentMonomial]
  simp only [zpow_natCast]

private lemma exponent_dot_congr {G : Type*} [AddCommGroup G] {w w' : J → G}
    (hx : ∀ i, w (ξ i) = w' (ξ i)) (hd : w d = w' d) (hy : w y = w' y) :
    dot (exponent ξ d y q e) w = dot (exponent ξ d y q e) w' := by
  simp only [exponent, add_dot, smul_dot, sub_dot, unit_dot, dot_assoc, hx, hd, hy]

/-- A finite set of candidate exponents, given a power bound. -/
private lemma finite_candidates (I J : Type*) [Fintype I] [Fintype J] (N : ℕ) :
    ∃ D : Set (J → ℤ), D.Finite ∧
      ∀ (ξ : I → J) d y q e, q ≤ N → (∀ i, e i < q) → exponent ξ d y q e ∈ D := by
  let f : ((I → J) × J × J × Fin (N + 1) × (I → Fin N)) → (J → ℤ) :=
    fun (ξ, d, y, q, e) => exponent ξ d y q (fun i => e i)
  refine ⟨_, Set.finite_range f, ?_⟩
  intro ξ d y q e hq he
  exact ⟨(ξ, d, y, ⟨q, Nat.lt_succ_of_le hq⟩, fun i => ⟨_, (he i).trans_le hq⟩), rfl⟩

end Exponents

open Simultaneous

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : MarkedAlgebra k K}

/-- Put leading parts of finitely many candidates into one generating set. -/
private lemma exists_generators (s : MarkedAlgebra k K) (S : Set K) (hS : S.Finite) :
    ∃ Z : HomogeneousGenerators s, ∀ f ∈ S, f ∈ s.A → f ≠ 0 → s.weight.lead f ∈ Z.elems := by
  let Z := {z ∈ s.weight.lead '' insert 1 S | z ∈ s.A ∧ z ≠ 0 ∧ s.weight.Homogeneous z}
  have hZ : Z.Finite := ((hS.insert 1).image _).subset fun _ h => h.1
  have h1 : (1 : K) ∈ hZ.toFinset := hZ.mem_toFinset.mpr
    ⟨⟨1, Set.mem_insert _ _, map_one _⟩, s.A.one_mem, one_ne_zero, s.weight.homogeneous_one⟩
  refine ⟨{
    elems := hZ.toFinset
    nonempty := ⟨_, h1⟩
    mem := fun h => (hZ.mem_toFinset.mp h).2.1
    ne_zero := fun h => (hZ.mem_toFinset.mp h).2.2.1
    homogeneous := fun h => (hZ.mem_toFinset.mp h).2.2.2
  }, ?_⟩
  intro f hf hm hne
  exact hZ.mem_toFinset.mpr ⟨⟨f, Or.inr hf, rfl⟩, s.weight.lead_mem hm,
    s.weight.lead_ne_zero hne, s.weight.homogeneous_lead f⟩

/-- A finite cover by adapted frames gives uniform scalar bounds for Laurent expansions. -/
theorem admitsScalarBounds_of_frames [PerfectField k] [Fact (ringChar k).Prime]
    (c : ValuationFamily s)
    (atlas : ∃ A : Set (CartierFrame s.A), A.Finite ∧
      ∀ x, ∃ F ∈ A, F.IsAdaptedPair (s.tilt x) (c.valuation x)) :
    c.AdmitsScalarBounds := by
  obtain ⟨A, hA, hwork⟩ := atlas
  obtain ⟨G⟩ : Nonempty (Generators s.A) := inferInstance
  have := charP_of_injective_algebraMap (algebraMap k K).injective (ringChar k)
  choose Y hYfin hY h_expand using fun F : CartierFrame s.A =>
    CartierFrame.exists_monomial_expansion ValueField F G
  -- Collect leading parts of all variables for the expansions.
  let seeds (F : CartierFrame s.A) := insert F.denominator (Set.range F.coord ∪ Y F)
  have hfin : (⋃ F ∈ A, seeds F).Finite :=
    hA.biUnion fun F _ => ((Set.finite_range _).union (hYfin F)).insert _
  obtain ⟨Z, hZ⟩ := exists_generators s _ hfin
  refine ⟨Z, ?_⟩

  intro P T _ W hC
  -- One power bound for expansions of all entries.
  obtain ⟨n, hn⟩ := G.exists_level_subset (Set.finite_range P.coord)
    (Set.range_subset_iff.mpr P.coord_mem)
  obtain ⟨D, hDfin, hD⟩ :=
    finite_candidates (Fin (enatTrdeg k K).toNat) P.Index (ringChar k * (n + 1))
  refine ⟨D, hDfin, fun x => ?_⟩
  obtain ⟨F, hF, hw⟩ := hwork x
  obtain ⟨t, -, ht, hspan⟩ := h_expand F n

  -- Represent each variable's leading part by an entry whose weight is exactly the residual value.
  have cover (f : K) (hf : f ∈ seeds F) (hm : f ∈ s.A) (hne : f ≠ 0) :
      ∃ i, P.coord i = s.weight.lead f ∧ W.weight x i = c.residualValue x (P.coord i) := by
    obtain ⟨i, hi, he⟩ := hC.covers _ (hZ f (Set.mem_biUnion hF hf) hm hne)
    exact ⟨i, hi, by rw [hi, he]⟩
  choose ξ hξ hξwt using fun i => cover (F.coord i) (Or.inr (Or.inl ⟨i, rfl⟩))
    (F.coord_mem i) (F.coord_ne_zero i)
  obtain ⟨d, hd, hdwt⟩ := cover F.denominator (Or.inl rfl) F.denominator_mem F.denominator_ne_zero
  have active : P.value x d = W.weight x d := by
    change x.valuation.value (P.coord d) = _
    rw [hdwt, hd, c.residualValue_lead, residualValue,
      eq_sub_iff_add_eq', ← s.tilt_value]
    unfold LogValuation.value
    rw [hw.denominator_eq]
  refine ⟨Set.range ξ, ?_, fun j => ?_⟩
  · simpa only [Set.image_univ, Set.ncard_univ, Nat.card_fin] using
      Set.ncard_image_le (f := ξ) Set.finite_univ

  -- Expand entry j and take leading parts.
  have hj := c.lead_mem_span x
    (hspan (P.coord j) (hn ⟨j, rfl⟩) (c.valuation x) (c.trivial x) hw.orthogonal)
    (fun _ hm => hm.2)
  rw [(P.coord_homogeneous j).lead_eq] at hj
  refine Submodule.span_mono ?_ hj
  rintro _ ⟨m, ⟨⟨hm, -⟩, hcost⟩, rfl⟩

  -- Certify each surviving monomial.
  obtain ⟨b, hb, q, e, hp, hq, he, heq⟩ := ht m hm
  obtain ⟨y, hy, hywt⟩ := cover b (Or.inr (Or.inr hb)) (hY F b hb).1 (hY F b hb).2
  let a := exponent ξ d y q e
  have hlaur : laurentMonomial P.coord a = s.weight.lead m := by
    simp only [a, laurentMonomial_exponent _ _ _ _ _ _ P.coord_ne_zero, heq, hξ, hd, hy, map_mul,
      map_div₀, map_pow, map_prod]
  refine ⟨a, ⟨?_, dvd_exponent _ _ _ _ _ hp, hD _ _ _ _ _ hq he, ?_⟩, hlaur⟩
  · intro i hi
    exact exponent_nonneg _ _ _ _ _ _ fun h => hi (h.symm ▸ active)
  · calc
      Cox.dot a (W.weight x) = Cox.dot a (fun i => c.residualValue x (P.coord i)) :=
        exponent_dot_congr _ _ _ _ _ hξwt hdwt hywt
      _ = c.residualValue x m := by
        rw [← c.residualValue_laurentMonomial x P.coord_ne_zero, hlaur, c.residualValue_lead]
      _ ≤ c.residualValue x (P.coord j) := hcost
      _ ≤ W.weight x j := hC.le_weight x j

end OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.CartierExpansion


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.IdealValues
section
open OAI.RingTheory

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Graded

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : MarkedAlgebra k K}

namespace ValuationFamily

/-! ## Bounds from list maxima -/

/-- Bounds given by a single generating set and real offset. The two shifted list
values are ordered (`ValuationFamily.value_le`) and both lie between `f` and `f'`. -/
def HasGeneratorBounds (c : ValuationFamily s) (f f' : s.CenteredValuation → ValueField) : Prop :=
  ∃ (a : ℝ) (b : HomogeneousGenerators s),
    (∀ x, f x ≤ algebraMap ℝ ValueField a + b.value x) ∧
    (∀ x, algebraMap ℝ ValueField a + b.max (c.residualValue x) ≤ f' x)

variable {c : ValuationFamily s} {f f' h h' : s.CenteredValuation → ValueField}

namespace HasGeneratorBounds

lemma const (a : ℝ) :
    c.HasGeneratorBounds (fun _ => algebraMap ℝ ValueField a)
      (fun _ => algebraMap ℝ ValueField a) := by
  refine ⟨a, HomogeneousGenerators.single 1 one_ne_zero s.A.one_mem s.weight.homogeneous_one,
    fun x => ?_, fun x => ?_⟩
  · rw [HomogeneousGenerators.value, HomogeneousGenerators.max_single,
      x.valuation.value_one, add_zero]
  · rw [HomogeneousGenerators.max_single, residualValue_one, add_zero]

lemma zero : c.HasGeneratorBounds 0 0 := by
  simpa only [map_zero] using! const (c := c) 0

lemma neg_depth :
    c.HasGeneratorBounds (-MarkedAlgebra.CenteredValuation.depth)
      (-MarkedAlgebra.CenteredValuation.depth) := by
  refine ⟨0, HomogeneousGenerators.boundary s, fun x => ?_, fun x => ?_⟩
  · rw [Pi.neg_apply, map_zero, zero_add, HomogeneousGenerators.value_boundary]
  · rw [map_zero, zero_add, c.mark_shared x, HomogeneousGenerators.value_boundary, Pi.neg_apply]

lemma entry {t : K} (ht : t ∈ s.A) :
    c.HasGeneratorBounds (fun x => (s.tilt x).value t) (fun x => (c.valuation x).value t) := by
  by_cases ht0 : t = 0
  · simp only [ht0, LogValuation.value_zero]
    exact zero
  obtain ⟨a, ha⟩ := s.weight.value_real t
  refine ⟨a, HomogeneousGenerators.single (s.weight.lead t) (s.weight.lead_ne_zero ht0)
    (s.weight.lead_mem ht) (s.weight.homogeneous_lead t), fun x => ?_, fun x => ?_⟩
  · rw [ha, HomogeneousGenerators.value, HomogeneousGenerators.max_single, ← s.tilt_value]
  · rw [ha, HomogeneousGenerators.max_single, residualValue_lead, residualValue, add_sub_cancel]

lemma weaken (hf : c.HasGeneratorBounds f f') (h₁ : h ≤ f) (h₂ : f' ≤ h') :
    c.HasGeneratorBounds h h' := by
  obtain ⟨a, b, l, u⟩ := hf
  exact ⟨a, b, fun x => (h₁ x).trans (l x), fun x => (u x).trans (h₂ x)⟩

lemma add (hf : c.HasGeneratorBounds f f') (hh : c.HasGeneratorBounds h h') :
    c.HasGeneratorBounds (f + h) (f' + h') := by
  obtain ⟨a, b, l, u⟩ := hf
  obtain ⟨e, d, l', u'⟩ := hh
  refine ⟨a + e, b.product d, fun x => ?_, fun x => ?_⟩
  · rw [map_add, HomogeneousGenerators.value,
      HomogeneousGenerators.max_product _ _ x.valuation.value_mul, add_add_add_comm]
    exact add_le_add (l x) (l' x)
  · rw [map_add, HomogeneousGenerators.max_product _ _ (c.residualValue_mul x), add_add_add_comm]
    exact add_le_add (u x) (u' x)

lemma nsmul (hf : c.HasGeneratorBounds f f') (n : ℕ) : c.HasGeneratorBounds (n • f) (n • f') := by
  induction n with
  | zero =>
    rw [zero_smul, zero_smul]
    exact zero
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact ih.add hf

lemma sup (hf : c.HasGeneratorBounds f f') (hh : c.HasGeneratorBounds h h') :
    c.HasGeneratorBounds (f ⊔ h) (f' ⊔ h') := by
  obtain ⟨a, b, l, u⟩ := hf
  obtain ⟨e, d, l', u'⟩ := hh
  rcases lt_trichotomy a e with hae | rfl | hea
  · exact ⟨e, d,
      fun x => sup_le ((l x).trans (b.offset_le d hae x)) (l' x),
      fun x => le_sup_of_le_right (u' x)⟩
  · refine ⟨a, b.union d, fun x => ?_, fun x => ?_⟩
    · rw [HomogeneousGenerators.value, HomogeneousGenerators.max_union, add_sup]
      exact sup_le_sup (l x) (l' x)
    · rw [HomogeneousGenerators.max_union, add_sup]
      exact sup_le_sup (u x) (u' x)
  · exact ⟨a, b,
      fun x => sup_le (l x) ((l' x).trans (d.offset_le b hea x)),
      fun x => le_sup_of_le_left (u x)⟩

/-- If both bounds coincide then the list value is shared. The list has value
zero at any basepoint away from the boundary, so this coincident function
minus its value at such a point is *exactly* the list value. -/
lemma exists_sharedMaximum (hf : c.HasGeneratorBounds f f) {x₀ : s.CenteredValuation}
    (hx₀ : x₀.depth = 0) :
    ∃ b, c.HasSharedMaximum b ∧ ∀ x, f x - f x₀ = b.value x := by
  obtain ⟨a, b, l, u⟩ := hf
  have shared : c.HasSharedMaximum b := fun x =>
    le_antisymm ((add_le_add_iff_left _).mp ((u x).trans (l x))) (c.value_le b x)
  refine ⟨b, shared, ?_⟩
  have eqn (x : s.CenteredValuation) : f x = algebraMap ℝ ValueField a + b.value x := by
    refine le_antisymm (l x) ?_
    rw [← shared x]
    exact u x
  intro x
  rw [eqn x, eqn x₀, shared.value_eq_zero x₀ hx₀, add_zero, add_sub_cancel_left]

end HasGeneratorBounds

/-! ## Clearing denominators -/

/-- Clear denominators: bounds bounded after integer scaling and adding
a bounded *diagonal* offset function (itself from a shared list). -/
def HasScaledBounds (c : ValuationFamily s) (f f' : s.CenteredValuation → ValueField) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ d, c.HasGeneratorBounds d d ∧ c.HasGeneratorBounds (n • f + d) (n • f' + d)

lemma HasGeneratorBounds.hasScaledBounds (hf : c.HasGeneratorBounds f f') :
    c.HasScaledBounds f f' :=
  ⟨1, Nat.zero_lt_one, 0, HasGeneratorBounds.zero, by rwa [one_smul, one_smul, add_zero, add_zero]⟩

namespace HasScaledBounds

lemma weaken (hf : c.HasScaledBounds f f') (h₁ : h ≤ f) (h₂ : f' ≤ h') :
    c.HasScaledBounds h h' := by
  obtain ⟨n, hn, d, hd, hf⟩ := hf
  exact ⟨n, hn, d, hd, hf.weaken
    (add_le_add_left (nsmul_le_nsmul_right h₁ n) d)
    (add_le_add_left (nsmul_le_nsmul_right h₂ n) d)⟩

lemma neg (hf : c.HasScaledBounds f f) : c.HasScaledBounds (-f) (-f) := by
  obtain ⟨n, hn, d, hd, hf⟩ := hf
  refine ⟨n, hn, n • f + d, hf, ?_⟩
  rwa [smul_neg, neg_add_cancel_left]

/-- Two pairs of scaled bounds possess common denominators (scale and function). -/
lemma exists_common_scale (hf : c.HasScaledBounds f f') (hh : c.HasScaledBounds h h') :
    ∃ n : ℕ, 0 < n ∧ ∃ d, c.HasGeneratorBounds d d ∧ c.HasGeneratorBounds (n • f + d) (n • f' + d) ∧
      c.HasGeneratorBounds (n • h + d) (n • h' + d) := by
  obtain ⟨n, hn, d, hd, hf⟩ := hf
  obtain ⟨m, hm, e, he, hh⟩ := hh
  refine ⟨m * n, Nat.mul_pos hm hn, m • d + n • e, (hd.nsmul m).add (he.nsmul n), ?_, ?_⟩
  · simpa only [smul_add, add_assoc, mul_smul] using (hf.nsmul m).add (he.nsmul n)
  · rw [Nat.mul_comm, add_comm (m • d)]
    simpa only [smul_add, add_assoc, mul_smul] using (hh.nsmul n).add (hd.nsmul m)

lemma add (hf : c.HasScaledBounds f f') (hh : c.HasScaledBounds h h') :
    c.HasScaledBounds (f + h) (f' + h') := by
  obtain ⟨n, hn, d, hd, hf, hh⟩ := hf.exists_common_scale hh
  refine ⟨n, hn, d + d, hd.add hd, ?_⟩
  rw [smul_add, smul_add, add_add_add_comm (n • f), add_add_add_comm (n • f')]
  exact hf.add hh

lemma sup (hf : c.HasScaledBounds f f') (hh : c.HasScaledBounds h h') :
    c.HasScaledBounds (f ⊔ h) (f' ⊔ h') := by
  obtain ⟨n, hn, d, hd, hf, hh⟩ := hf.exists_common_scale hh
  refine ⟨n, hn, d, hd, ?_⟩
  have hm : Monotone (fun x : ValueField => n • x) := fun _ _ le => nsmul_le_nsmul_right le n
  have dist (u v : s.CenteredValuation → ValueField) : n • (u ⊔ v) = n • u ⊔ n • v :=
    funext fun x => hm.map_sup (u x) (v x)
  rw [dist, dist, sup_add, sup_add]
  exact hf.sup hh

lemma smul (hf : c.HasScaledBounds f f') {q : ℚ} (hq : 0 ≤ q) :
    c.HasScaledBounds (q • f) (q • f') := by
  obtain ⟨n, hn, d, hd, hf⟩ := hf
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (q.den : ℚ) * q = m := by
    refine ⟨q.num.toNat, ?_⟩
    rw [q.den_mul_eq_num]
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
  refine ⟨n * q.den, Nat.mul_pos hn q.den_pos, m • d, hd.nsmul m, ?_⟩
  have scale (u : s.CenteredValuation → ValueField) :
      (n * q.den) • (q • u) + m • d = m • (n • u + d) := by
    rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ q.den, ← mul_smul (q.den : ℚ), hm,
      Nat.cast_smul_eq_nsmul, smul_comm n m, smul_add]
  rw [scale, scale]
  exact hf.nsmul m

/-! ## Bounds for tropical expressions -/

lemma param {p : s.CenteredValuation → ValueField} (hp : p ∈ s.parameters) :
    c.HasScaledBounds p p := by
  rcases hp with rfl | ⟨t, rfl⟩
  · simpa only [neg_neg] using (HasGeneratorBounds.neg_depth (c := c)).hasScaledBounds.neg
  · obtain ⟨a, ha⟩ := s.weight.value_real t
    simpa only [ha] using (HasGeneratorBounds.const (c := c) a).hasScaledBounds

lemma of_tropicalBounds (hf : Simultaneous.TropicalBounds Set.univ s.parameters
    (fun (t : s.A) (x : s.CenteredValuation) => (s.tilt x).value (t : K))
    (fun (t : s.A) (x : s.CenteredValuation) => (c.valuation x).value (t : K))
    f f') :
    c.HasScaledBounds f f' := by
  induction hf with
  | zero => exact HasGeneratorBounds.zero.hasScaledBounds
  | param hp => exact param hp
  | entry t => exact (HasGeneratorBounds.entry t.property).hasScaledBounds
  | add _ _ ih jh => exact ih.add jh
  | max _ _ ih jh => exact ih.sup jh
  | smul_of_nonneg _ hq ih => exact ih.smul hq
  | neg _ ih => exact ih.neg
  | weaken _ l u ih =>
    exact ih.weaken (fun x => l x (Set.mem_univ x)) (fun x => u x (Set.mem_univ x))

end HasScaledBounds

/-- From common-maxima formulas to actual shared lists. -/
theorem hasIdealValues_of_commonMax (c : ValuationFamily s)
    (hc : ∀ {t}, t ∈ s.A →
      Simultaneous.CommonMax Set.univ s.parameters
        (fun (r : s.A) (x : s.CenteredValuation) => (s.tilt x).value (r : K))
        (fun (r : s.A) (x : s.CenteredValuation) => (c.valuation x).value (r : K))
        (fun x => (c.valuation x).value t)) :
    c.HasIdealValues := by
  intro t ht
  obtain ⟨n, hn, d, hd, h⟩ := HasScaledBounds.of_tropicalBounds (hc ht)
  obtain ⟨x₀, hx₀⟩ := s.exists_depth_eq_zero
  obtain ⟨b, shared, hb⟩ := h.exists_sharedMaximum hx₀
  obtain ⟨b', shared', hb'⟩ := hd.exists_sharedMaximum hx₀
  refine ⟨n, by exact_mod_cast hn, b, b', shared, shared', fun x => ?_⟩
  rw [residualValue, ← c.eq_weight_of_depth_zero x₀ hx₀ ht, natCast_zsmul, ← hb x, ← hb' x]
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [add_sub_add_comm, add_sub_cancel_right, smul_sub]

end ValuationFamily

end OAI.AlgebraicGeometry.Resolution.Graded
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.IdealValues


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.ScalarPresentation
section
/-!
# A scalar presentation from shared maxima

Express the residual values of finitely many chosen elements as rational differences
of shared maxima. Clear denominators to obtain integral characters. Use three kinds of
coordinates in the presentation.

* Algebra generators have weight zero.
* The chosen elements have weight equal to their residual value.
* Auxiliary ideal generators have weight equal to the maximum on their list.

Each list attains its maximum at every centered valuation, providing the anchors for the
Cox frame. The finite frame cover supplies Cartier expansions for the resulting tuple.
-/

open OAI.RingTheory

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily

open Cox

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : MarkedAlgebra k K}
  (c : ValuationFamily s)

/-- Clear denominators in the expressions for the chosen residual values. -/
private lemma exists_common_denominator (hb : c.HasIdealValues) (Z : HomogeneousGenerators s) :
    ∃ (T : Type u) (_ : Fintype T) (t₀ : T) (b : T → HomogeneousGenerators s)
      (N : ℤ) (d : Z.elems → T → ℤ),
      b t₀ = HomogeneousGenerators.boundary s ∧ (∀ t, c.HasSharedMaximum (b t)) ∧ 0 < N ∧
        ∀ x z, dot (d z) (fun t => -(b t).value x) = N • c.residualValue x z := by
  choose M hM ideals using fun z : Z.elems => hb z (Z.mem z.property)
  choose bp bm hp hm eq using ideals
  let T := Option (Z.elems ⊕ Z.elems)
  let b (t : T) := t.elim (HomogeneousGenerators.boundary s) (Sum.elim bp bm)
  let N := ∏ z, M z
  have dvd (z : Z.elems) : M z ∣ N := Finset.dvd_prod_of_mem M (Finset.mem_univ z)
  choose a ha using dvd
  let d (z : Z.elems) : T → ℤ :=
    a z • (unit (some (.inr z)) - unit (some (.inl z)))
  refine ⟨T, inferInstance, none, b, N, d, rfl, ?_, Finset.prod_pos (fun z _ => hM z), ?_⟩
  · rintro (_ | z | z)
    · exact c.mark_shared
    · exact hp z
    · exact hm z
  · intro x z
    unfold d
    rw [smul_dot, sub_dot, unit_dot, unit_dot, neg_sub_neg]
    rw [ha z, mul_comm, mul_smul, eq]
    rfl

/-- Residual values written as differences of ideal values give radii and integral
degrees. The homogeneous generators of the ideals provide anchors. -/
theorem exists_anchored_presentation_of_idealValues (hb : c.HasIdealValues)
    (hl : c.AdmitsScalarBounds) :
    ∃ P : Presentation s, P.AdmitsAnchoredFrame := by
  obtain ⟨Z, hZ⟩ := hl
  obtain ⟨T, _, t₀, b, N, d, mark, shared, hN, hd⟩ := exists_common_denominator c hb Z
  -- Radii and weights.
  let radius (x : s.CenteredValuation) (t : T) := -(b t).value x / (N : ValueField)
  let e (t : T) := (-N) • unit t
  have hN' : 0 < (N : ValueField) := Int.cast_pos.mpr hN
  have scale (x : s.CenteredValuation) : N • radius x = fun t => -(b t).value x := by
    funext t
    rw [Pi.smul_apply, zsmul_eq_mul]
    exact mul_div_cancel₀ _ hN'.ne'
  have eq_weight (x : s.CenteredValuation) (z : Z.elems) : c.residualValue x z = dot (d z) (radius x) := by
    rw [← zsmul_right_inj hN.ne', ← dot_smul, scale, hd]
  have weight (x : s.CenteredValuation) (t : T) : (b t).value x = dot (e t) (radius x) := by
    unfold e
    rw [smul_dot, neg_smul, ← dot_smul, scale, unit_dot, neg_neg]
  -- Slots and their degrees.
  let J := s.generators ⊕ Z.elems ⊕ (Σ t, (b t).elems)
  let slot (t : T) (f : (b t).elems) : J := .inr (.inr ⟨t, f⟩)
  let coord : J → K := Sum.elim Subtype.val (Sum.elim Subtype.val (fun p => p.2))
  let degree : J → T → ℤ := Sum.elim 0 (Sum.elim d (fun p => e p.1))
  have hcoord : ∀ j, coord j ≠ 0 ∧ coord j ∈ s.A ∧ s.weight.Homogeneous (coord j) ∧
      ∀ x, c.residualValue x (coord j) ≤ dot (degree j) (radius x) := by
    rintro (⟨g, hg⟩ | z | ⟨t, f, hf⟩)
    · exact ⟨s.generator_ne_zero hg, s.generator_mem hg, s.generator_homogeneous hg, fun x =>
        (c.residualValue_nonpos x (s.generator_mem hg)).trans_eq (zero_dot (radius x)).symm⟩
    · exact ⟨Z.ne_zero z.property, Z.mem z.property, Z.homogeneous z.property, fun x => (eq_weight x z).le⟩
    · exact ⟨(b t).ne_zero hf, (b t).mem hf, (b t).homogeneous hf, fun x =>
        ((b t).le_max (c.residualValue x) hf).trans_eq ((shared t x).trans (weight x t))⟩
  -- Presentation.
  let P : Presentation s :=
    { Index := J
      coord := coord
      coord_ne_zero := fun j => (hcoord j).1
      coord_mem := fun j => (hcoord j).2.1
      coord_homogeneous := fun j => (hcoord j).2.2.1
      base := Set.range Sum.inl
      mark := Set.range (slot t₀)
      image_base := by rw [← Set.range_comp]; exact Subtype.range_val
      image_mark := by
        rw [← Set.range_comp]
        refine Eq.trans (b := ((b t₀).elems : Set K)) Subtype.range_val ?_
        rw [mark]
        rfl }
  let F : P.Frame T := ⟨degree, radius⟩
  have complete : c.CoversGenerators Z P F :=
    { le_weight := fun x j => (hcoord j).2.2.2 x
      covers := fun f hf => ⟨.inr (.inl ⟨f, hf⟩), rfl, fun x => eq_weight x ⟨f, hf⟩⟩ }
  have active (x : s.CenteredValuation) (t : T) :
      ∃ j ∈ Set.range (slot t), P.value x j = F.weight x j := by
    obtain ⟨f, hf, eq⟩ := (b t).exists_eq_max x.valuation.value
    exact ⟨_, ⟨⟨f, hf⟩, rfl⟩, eq.trans (weight x t)⟩
  refine ⟨P, T, inferInstance, F, ?_, hZ P F complete, ?_⟩
  · have he : e t₀ ≤ 0 := by
      unfold e
      rw [neg_smul, neg_nonpos]
      exact zsmul_nonneg (unit_nonneg t₀) hN.le
    refine {
      bounds := {
        radius_nonneg := fun x t => div_nonneg (neg_nonneg.mpr ((b t).value_nonpos x)) hN'.le
        le_weight := fun x j =>
          (c.le_residualValue x (P.coord_mem j) (P.coord_homogeneous j)).trans
            (complete.le_weight x j)
      }
      base_zero := by rintro _ ⟨g, rfl⟩; rfl
      marked := ⟨e t₀, he, by rintro _ ⟨f, rfl⟩; rfl⟩
      exists_active := fun x => active x t₀
      outside := ?_
    }
    intro x hx
    funext t
    change -(b t).value x / (N : ValueField) = 0
    rw [(shared t).value_eq_zero x hx, neg_zero, zero_div]
  · refine ⟨N, hN, fun x t => ?_⟩
    obtain ⟨_, ⟨f, rfl⟩, eq⟩ := active x t
    exact ⟨slot t f, rfl, eq⟩

/-- A finite frame cover yields a presentation with scalar bounds. -/
theorem exists_anchored_presentation [PerfectField k] [Fact (ringChar k).Prime]
    (hc : c.HasFiniteCover) : ∃ P : Presentation s, P.AdmitsAnchoredFrame :=
  c.exists_anchored_presentation_of_idealValues (c.hasIdealValues_of_commonMax hc.commonMax)
    (c.admitsScalarBounds_of_frames hc.frames)

end OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.ScalarPresentation


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.FieldValues
section
/-!
# Piecewise linear comparisons and ultralimits of field valuations

It suffices to check piecewise linear dependence on the coordinate ring:
the value of a nonzero quotient is the difference of the values of its
numerator and denominator. Over a finitely generated field, `exists_ultralimit`
realizes the eventual comparisons between piecewise linear expressions in these
values by a single valuation.
-/

open OAI.RingTheory

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

/-- Piecewise linear dependence on the coordinate ring extends to the fraction field. -/
theorem piecewiseLinear_of_valueOn {k K X : Type*} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) [IsFractionRing A K] {s : Set X} {D} {v : X → LogValuation K ValueField}
    (h : ∀ f ∈ A, PiecewiseLinear s D (fun x => (v x).value f)) (f : K) :
    PiecewiseLinear s D (fun x => (v x).value f) := by
  by_cases hf : f = 0
  · exact h f (hf ▸ A.zero_mem)
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A f
  change (a : K) / b ≠ 0 at hf
  obtain ⟨ha, hb⟩ := div_ne_zero_iff.mp hf
  exact ((h a a.property).sub (h b b.property)).congr fun x _ => ((v x).value_div ha hb).symm

/-- Numerical entries for piecewise linear and common-max formulas (default zero on zero). -/
noncomputable abbrev entries {k K Γ X : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (A : Subalgebra k K) (m : X → LogValuation K Γ) (f : A) (x : X) : Γ :=
  (m x).value f

noncomputable section

/-- All evaluation maps on the space of field valuations. -/
def valuationFunctions (K : Type*) [Field K] : Set (LogValuation K ValueField → ValueField) :=
  Set.range (fun f : K => fun v => v.value f)

lemma piecewiseLinear_value {K : Type*} [Field K] (f : K) {s} :
    PiecewiseLinear s (valuationFunctions K) (fun v => v.value f) :=
  .param ⟨f, rfl⟩

lemma PiecewiseLinear.valuationFunctions_map {K : Type*} [Field K] {e}
    (h : PiecewiseLinear Set.univ (valuationFunctions K) e)
    (v : LogValuation K ValueField)
    (g : ValueField →+o ValueField) :
    e (v.map g) = g (e v) := by
  induction h with
  | zero => rw [map_zero]
  | param h =>
    obtain ⟨f, rfl⟩ := h
    exact LogValuation.map_value ..
  | add _ _ ih ih' => simp only [ih, ih', map_add]
  | max _ _ ih ih' => simp only [ih, ih', (OrderHomClass.monotone g).map_max]
  | smul _ _ ih => simp only [ih, map_rat_smul]
  | congr _ h ih =>
    rw [← h (Set.mem_univ (v.map g)), ← h (Set.mem_univ v)]
    exact ih

end

/-!
## Ultralimits of valuations for piecewise linear comparisons

Take the ultralimit of the valuation rings and realize it by a valuation into
`ValueField`. Membership tests determine all comparisons. Indeed, locally in the
filter, a positive integer multiple of each expression is the value of a single
nonzero field element.
-/

open OAI.RingTheory.Dimension Filter

variable {k K I : Type*} [Field K]

section

variable {F : Filter (LogValuation K ValueField)}
  {a b : LogValuation K ValueField → ValueField}

/-- Represented by one field element after clearing denominators. -/
private def LocallyRepresented (F : Filter (LogValuation K ValueField))
    (a : LogValuation K ValueField → ValueField) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ x : K, x ≠ 0 ∧ ∀ᶠ v in F, n • a v = v.value x

private lemma LocallyRepresented.zero : LocallyRepresented F (fun _ => 0) :=
  ⟨1, one_pos, 1, one_ne_zero, Eventually.of_forall fun _ => by simp⟩

private lemma LocallyRepresented.congr (ha : LocallyRepresented F a) (h : ∀ᶠ v in F, a v = b v) :
    LocallyRepresented F b := by
  obtain ⟨n, hn, x, hx, he⟩ := ha
  exact ⟨n, hn, x, hx, (he.and h).mono fun v ⟨hv, hv'⟩ => by rwa [← hv']⟩

private lemma LocallyRepresented.add (ha : LocallyRepresented F a) (hb : LocallyRepresented F b) :
    LocallyRepresented F (fun v => a v + b v) := by
  obtain ⟨m, hm, x, hx, ha⟩ := ha
  obtain ⟨n, hn, y, hy, hb⟩ := hb
  refine ⟨m * n, mul_pos hm hn, x ^ n * y ^ m,
    mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy), ?_⟩
  filter_upwards [ha, hb] with v hv hv'
  rw [mul_smul, smul_add, smul_add, smul_comm m n, hv, hv',
    v.value_mul (pow_ne_zero _ hx) (pow_ne_zero _ hy), v.value_pow, v.value_pow]

private lemma LocallyRepresented.smul (ha : LocallyRepresented F a) (q : ℚ) :
    LocallyRepresented F (fun v => q • a v) := by
  obtain ⟨n, hn, x, hx, ha⟩ := ha
  refine ⟨q.den * n, mul_pos q.den_pos hn, x ^ q.num, zpow_ne_zero _ hx, ?_⟩
  filter_upwards [ha] with v hv
  rw [mul_smul, smul_comm n q, hv, ← smul_assoc, nsmul_eq_mul, Rat.den_mul_eq_num,
    Int.cast_smul_eq_zsmul, v.value_zpow]

-- Suppose the filter decides ring membership pointwise.
variable (hF : ∀ x : K, (∀ᶠ v in F, x ∈ v.ring) ∨ (∀ᶠ v in F, x ∉ v.ring))
include hF

private lemma eventually_comparable (ha : LocallyRepresented F a) (hb : LocallyRepresented F b) :
    (∀ᶠ v in F, a v ≤ b v) ∨ (∀ᶠ v in F, ¬ a v ≤ b v) := by
  have hs : LocallyRepresented F (fun v => a v - b v) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using ha.add (hb.smul (-1))
  obtain ⟨n, hn, x, hx, he⟩ := hs
  have hh : ∀ᶠ v in F, x ∈ v.ring ↔ a v ≤ b v := by
    filter_upwards [he] with v hv
    rw [v.mem_ring, v.eq_value hx, ← WithBot.coe_zero, WithBot.coe_le_coe, ← hv,
      ← not_lt, nsmul_pos_iff hn.ne', not_lt, sub_nonpos]
  exact (hF x).imp (fun h => h.congr hh) (fun h => h.congr (hh.mono fun _ h => h.not))

private lemma locallyRepresented_of_piecewiseLinear
    (ha : PiecewiseLinear Set.univ (valuationFunctions K) a) :
    LocallyRepresented F a := by
  induction ha with
  | zero => exact LocallyRepresented.zero
  | param h =>
    obtain ⟨x, rfl⟩ := h
    by_cases hx : x = 0
    · simp only [hx, LogValuation.value_zero]; exact LocallyRepresented.zero
    · exact ⟨1, one_pos, x, hx, Eventually.of_forall fun _ => one_smul ..⟩
  | add _ _ ih ih' => exact ih.add ih'
  | max _ _ ih ih' =>
    rcases eventually_comparable hF ih ih' with h | h
    · exact ih'.congr (h.mono fun _ hv => (max_eq_right hv).symm)
    · exact ih.congr (h.mono fun _ hv => (max_eq_left (le_of_not_ge hv)).symm)
  | smul _ q ih => exact ih.smul q
  | congr _ h ih => exact ih.congr (Eventually.of_forall fun _ => h (Set.mem_univ _))

end

/-- Realization of an ultralimit, with simultaneous transfer for all piecewise linear comparisons. -/
lemma exists_ultralimit [Field k] [Algebra k K] [Algebra.EssFiniteType k K]
    (v : I → LogValuation K ValueField) (ht : ∀ i, (v i).Trivial k) (l : Ultrafilter I) :
    ∃ w : LogValuation K ValueField, w.Trivial k ∧
      ∀ a b, PiecewiseLinear Set.univ (valuationFunctions K) a →
        PiecewiseLinear Set.univ (valuationFunctions K) b →
        (a w ≤ b w ↔ ∀ᶠ i in l, a (v i) ≤ b (v i)) := by
  -- Form and realize the ultralimit valuation ring.
  let R : ValuationSubring K := {
    carrier := {x | ∀ᶠ i in l, x ∈ (v i).ring}
    zero_mem' := Eventually.of_forall fun i => zero_mem _
    one_mem' := Eventually.of_forall fun i => one_mem _
  , add_mem' hx hy := Eventually.mono (eventually_and.mpr ⟨hx, hy⟩)
      (fun _ h => add_mem h.1 h.2)
    neg_mem' hx := Eventually.mono hx (fun _ h => neg_mem h)
    mul_mem' hx hy := Eventually.mono (eventually_and.mpr ⟨hx, hy⟩)
      (fun _ h => mul_mem h.1 h.2)
    mem_or_inv_mem' x := Ultrafilter.eventually_or.mp
      (Eventually.of_forall fun i => (v i).ring.mem_or_inv_mem x) }
  have hr (x : k) : algebraMap k K x ∈ R :=
    Eventually.of_forall fun i => (v i).trivial_le x
  obtain ⟨w, hw, he⟩ := LogValuation.exists_of_subring R k hr (enatTrdeg_lt_top k K)
  -- This filter sees both the limit and the approximants.
  let F : Filter (LogValuation K ValueField) := pure w ⊔ map v l
  have hF (x : K) : (∀ᶠ u in F, x ∈ u.ring) ∨ (∀ᶠ u in F, x ∉ u.ring) := by
    simp only [F, eventually_sup, eventually_pure, eventually_map, he]
    by_cases hx : x ∈ R
    · exact .inl ⟨hx, hx⟩
    · exact .inr ⟨hx, Ultrafilter.eventually_not.mpr hx⟩
  refine ⟨w, hw, fun a b ha hb => ?_⟩
  have h := eventually_comparable hF
    (locallyRepresented_of_piecewiseLinear hF ha) (locallyRepresented_of_piecewiseLinear hF hb)
  simp only [F, eventually_sup, eventually_pure, eventually_map, Ultrafilter.eventually_not] at h
  exact h.elim (fun h => iff_of_true h.1 h.2) (fun h => iff_of_false h.1 h.2)

end OAI.AlgebraicGeometry.Resolution.Simultaneous
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.FieldValues


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.Basic
section
/-!
# Formal motions with a piecewise linear cost

A `CappedMotion` has a uniform coefficient cutoff and satisfies the
contraction inequalities on a prescribed set of marks. Its cost depends
piecewise linearly on the valuation.

`CappedMotion.exists_finite_orthogonality_test` says that, for every finite set of marks, finitely many
such motions detect orthogonality. If they all contract at their prescribed
costs, some frame from a fixed finite family is orthogonal.
-/

open OAI.RingTheory

section
noncomputable section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A candidate letter, equipped with a piecewise linear cost. -/
structure CappedMotion (A : Subalgebra k K) (M : Set K) where
  letter : FormalMotion A
  cost : LogValuation K ValueField → ValueField
  piecewiseLinear : PiecewiseLinear Set.univ (valuationFunctions K) cost
  algebraic : letter.IsAlgebraic
  cutoff : letter.HasCutoff {v | v.Trivial k} id cost Set.univ
  bound : ∀ v : LogValuation K ValueField, v.Trivial k →
    ∀ f ∈ M, ∀ j, letter.weight v (cost v) j f ≤ v f

lemma CappedMotion.cost_map {A : Subalgebra k K} {M} (c : CappedMotion A M)
    (v : LogValuation K ValueField) (g : ValueField →+o ValueField) :
    c.cost (v.map g) = g (c.cost v) :=
  c.piecewiseLinear.valuationFunctions_map ..

end OAI.AlgebraicGeometry.Resolution.Simultaneous
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.Basic


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.FiniteTests
section
/-!
# Uniform coefficient cutoffs from Cartier recurrences

For a motion with degree at most `d` on a p-basis, finitely many Taylor coefficients
suffice to test contractivity at a proposed cost. The test depends on the valuation,
the bound on loss in the Cartier expansion and the marked elements.

The proof constructs a finitely generated subalgebra of `K[X]` containing the
normalized Taylor terms `(σ.taylor j f / f) X^j` on a generating set. The maximum
weight of `X` for which the Gauss valuation is nonpositive on this algebra is piecewise
linear in the valuation. Noetherianity gives a uniform cutoff at this weight.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

universe u

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion

open FormalMotion CartierFrame

open Set Polynomial

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {A : Subalgebra k K}

section Certificate

variable (σ : FormalMotion A) (R : Subalgebra k K[X])

/-- For each input, its polynomialized Taylor coefficients lie in a finite module. -/
private lemma fg_carrier {H : Set K}
    (h : ∀ f ∈ H, ∀ j, monomial j (σ.taylor j f / f) ∈ R)
    {f : K} (hf : f ∈ Algebra.adjoin k H) :
    ∃ V : Submodule R K[X], V.FG ∧ ∀ j, monomial j (σ.taylor j f) ∈ V := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    refine ⟨_, Submodule.fg_span_singleton (C f), fun j => Submodule.mem_span_singleton.mpr ?_⟩
    refine ⟨⟨_, h f hf j⟩, ?_⟩
    change monomial j _ * C f = _
    by_cases he : f = 0
    · simp [he]
    · rw [monomial_mul_C, div_mul_cancel₀ _ he]
  | algebraMap x =>
    refine ⟨_, Submodule.fg_span_singleton (C (algebraMap k K x)), fun j => ?_⟩
    rw [σ.taylor_algebraMap]
    split
    · subst j
      exact Submodule.mem_span_singleton_self _
    · rw [map_zero]
      exact zero_mem _
  | add _ _ _ _ ha hb =>
    obtain ⟨_, hf, ha⟩ := ha
    obtain ⟨_, hg, hb⟩ := hb
    refine ⟨_, hf.sup hg, fun j => ?_⟩
    rw [map_add, map_add]
    exact Submodule.add_mem_sup (ha j) (hb j)
  | mul _ _ _ _ ha hb =>
    obtain ⟨_, hf, ha⟩ := ha
    obtain ⟨_, hg, hb⟩ := hb
    refine ⟨_, hf.mul hg, fun j => ?_⟩
    rw [σ.taylor_mul, map_sum]
    refine sum_mem fun r hr => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hr, ← monomial_mul_monomial]
    exact Submodule.mul_mem_mul (ha _) (hb _)

/-- Noetherian cutoff. -/
private lemma exists_cutoff_of_noetherian {R M : Type*} [Ring R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    (a : ℕ → M) {V : Submodule R M} (hf : V.FG) (ha : ∀ j, a j ∈ V) :
    ∃ N : ℕ, ∀ j, ∃ b : Fin (N + 1) → R, ∑ i, b i • a i.val = a j := by
  have hg : (Submodule.span R (range a)).FG :=
    hf.of_le (Submodule.span_le.mpr (range_subset_iff.mpr ha))
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hg
  choose n hn using (fun x : s => hs x.prop)
  let N := Finset.univ.sup n
  have hsub : (s : Set M) ⊆ range (fun i : Fin (N + 1) => a i.val) := by
    intro x hx
    refine ⟨⟨_, ?_⟩, hn ⟨x, hx⟩⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ _))
  have hle := he.le.trans (Submodule.span_mono hsub)
  exact ⟨N, fun j => (Submodule.mem_span_range_iff_exists_fun R).mp
    (hle (Submodule.subset_span (mem_range_self j)))⟩

/-- Polynomial ring criterion for certification: a single finite type ring of
'effective' polynomials, containing normalized coefficients on a generating set. -/
private lemma hasCutoff_of_fg {H : Set K}
    (c : LogValuation K ValueField → ValueField)
    (gen : A ≤ Algebra.adjoin k H) (fg : R.FG)
    (h : ∀ f ∈ H, ∀ j, monomial j (σ.taylor j f / f) ∈ R)
    (hv : ∀ v : LogValuation K ValueField, v.Trivial k → ∀ P ∈ R, v.gauss (c v) P ≤ 0) :
    σ.HasCutoff {v | v.Trivial k} id c univ := by
  have := R.fg_iff_finiteType.mp fg
  have := Algebra.FiniteType.isNoetherianRing k R
  intro n f hf
  choose V fgV hV using fun i => fg_carrier σ R h (gen (hf i))
  let a (j : ℕ) (i : Fin n) := monomial j (σ.taylor j (f i))
  -- Vector of order-j terms over all inputs: these vectors live in a finite module,
  -- so their span is generated up to some cutoff N.
  obtain ⟨N, hN⟩ := exists_cutoff_of_noetherian a (Submodule.fg_pi fgV) (fun j i _ => hV i j)
  refine ⟨N, fun v ht v' _ he j hj => ?_⟩
  obtain rfl : v = v' := LogValuation.ext fun x => he (mem_univ x)
  obtain ⟨b, hb⟩ := hN j
  -- Project the relation to homogeneous degree j.
  refine ⟨fun i => (b i).val.coeff (j - i.val), fun i => ?_, fun i => ?_⟩
  · have hle := (v.le_gauss (c v) _ (j - i.val)).trans (hv v ht _ (b i).prop)
    rw [show j • c v = (j - i.val) • c v + i.val • c v from
      by rw [← add_smul, Nat.sub_add_cancel (by omega)], WithBot.coe_add, ← add_assoc]
    exact add_le_of_nonpos_left hle
  · have hp := congrFun hb i
    rw [Finset.sum_apply] at hp
    change ∑ r, (b r).val * monomial r.val (σ.taylor r.val (f i)) = monomial j (σ.taylor j (f i)) at hp
    rw [← coeff_monomial_same j (σ.taylor j (f i)), ← hp, finsetSum_coeff]
    refine Finset.sum_congr rfl fun r _ => ?_
    simpa only [Nat.sub_add_cancel (show r.val ≤ j by omega)] using
      coeff_mul_monomial (b r).val r.val (j - r.val) (σ.taylor r.val (f i))

end Certificate

section CostAdjustment

/-- Price of a ring generated by positive-degree monomials. -/
private lemma exists_price (k : Type*) [Field k] [Algebra k K]
    {s : Set (ℕ × K)} (hs : s.Finite)
    (hne : s.Nonempty) (pos : ∀ i ∈ s, 0 < i.1 ∧ i.2 ≠ 0) :
    ∃ c : LogValuation K ValueField → ValueField, PiecewiseLinear univ (valuationFunctions K) c ∧
      (∀ (v : LogValuation K ValueField) (r : ValueField), (∀ i ∈ s, v i.2 + ↑(i.1 • r) ≤ 0) → r ≤ c v) ∧
      ∀ v : LogValuation K ValueField, v.Trivial k →
        ∀ P ∈ Algebra.adjoin k ((fun i => monomial i.1 i.2) '' s), v.gauss (c v) P ≤ 0 := by
  let price (i : ℕ × K) (v : LogValuation K ValueField) := -v.value i.2 / (i.1 : ValueField)
  have cond (i : ℕ × K) (hi : i ∈ s) (v : LogValuation K ValueField) (r : ValueField) :
      r ≤ price i v ↔ v i.2 + ↑(i.1 • r) ≤ 0 := by
    have hpos : 0 < (i.1 : ValueField) := Nat.cast_pos.mpr (pos i hi).1
    rw [v.eq_value (pos i hi).2, ← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe]
    simp only [price, le_div_iff₀' hpos, nsmul_eq_mul, le_neg_iff_add_nonpos_left]
  let := hs.fintype
  have := hne.coe_sort
  let c v := Finset.univ.inf' Finset.univ_nonempty fun i : s => price i v
  refine ⟨c, PiecewiseLinear.inf' _ (fun i _ => (piecewiseLinear_value _).neg.div_natCast _), ?_, ?_⟩
  · intro v r h
    exact Finset.le_inf' _ _ fun i _ => (cond _ i.prop v r).mpr (h _ i.prop)
  intro v ht P hP
  induction hP using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, hi, rfl⟩ := h
    rw [v.gauss_monomial]
    exact (cond i hi v _).mp (Finset.inf'_le _ (Finset.mem_univ (⟨i, hi⟩ : s)))
  | algebraMap x => exact LogValuation.trivial_le _ _
  | add _ _ _ _ ha hb => exact LogValuation.map_add_le _ ha hb
  | mul _ _ _ _ ha hb => rw [LogValuation.map_mul]; exact add_nonpos ha hb

end CostAdjustment

section Seed

private lemma adapt_once (V : Submodule k K) [Module.Finite k V]
    (v : LogValuation K ValueField) [v.Trivial k] :
    ∃ s ⊆ (V : Set K), s.Finite ∧
      ∀ f ∈ V, f ∈ Submodule.span k {g ∈ s | v g ≤ v f} := by
  obtain ⟨b, hb⟩ := v.exists_adapted_basis V
  let g := V.subtype ∘ b
  refine ⟨range g, range_subset_iff.mpr (fun i => (b i).prop), finite_range _, fun f hf => ?_⟩
  let c := b.repr ⟨f, hf⟩
  have he : ∑ i, c i • g i = f := by
    simpa only [g, Function.comp_apply, c, map_sum, map_smul, Submodule.subtype_apply] using
      congrArg V.subtype (b.sum_repr ⟨f, hf⟩)
  rw [← he]
  refine Submodule.sum_mem _ (fun i hi => ?_)
  by_cases h : c i = 0
  · rw [h, zero_smul]
    exact zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨mem_range_self i, ?_⟩)
  rw [v.map_sum_eq_sup (x := g) hb]
  exact le_trans (v.map_smul h _).symm.le (Finset.le_sup (f := fun i => v (c i • g i)) hi)

variable [Fact (ringChar k).Prime] [PerfectField k] [CharP K (ringChar k)]
variable (A) [Algebra.FiniteType k A] [IsFractionRing A K]
variable {ι : Type*} [Fintype ι] {y : ι → K}

include A in
/-- A stable subspace (seed) containing any finite set. -/
private lemma exists_stable (hy : IsPBasis (ringChar k) y) {s : Set K} (hs : s.Finite) :
    ∃ V : Submodule k K, Module.Finite k V ∧ s ⊆ V ∧ ∀ f ∈ V, ∀ i, hy.coeff f i ∈ V := by
  obtain ⟨d, hd, hne, hc⟩ := exists_denominator A hy
  obtain ⟨a, ha, hn, hm⟩ := exists_common_denominator A hs
  obtain ⟨G⟩ : Nonempty (Generators A) := inferInstance
  obtain ⟨S, hS⟩ := (hc.mul ha).exists_filtration (mul_mem hd ha) (mul_ne_zero hne hn) G hs
    (fun f hf => by
      rw [pow_two, mul_assoc, mul_assoc d a f]
      exact mul_mem (mul_mem hd ha) (mul_mem hd (hm _ hf)))
  exact ⟨S.space 0, S.finite 0, hS, fun _ hf => S.coeff_mem (S.mono (Nat.zero_le _) hf)⟩

/-- An algebra-generating set H (the seed) admitting Cartier recurrences, with the
loss bounded as at v. -/
private lemma make_seed (hy : IsPBasis (ringChar k) y) (v : LogValuation K ValueField) [v.Trivial k] (B : ValueField)
    (loss : ∀ f e, v (hy.coeff f e ^ (ringChar k) * pMonomial y e) ≤ v f + ↑B)
    (M : Set K) (hM : M.Finite) :
    ∃ H ⊇ M, H.Finite ∧ A ≤ Algebra.adjoin k H ∧
      ∀ f ∈ H, f ∈ Submodule.span k
        {x | (∃ g ∈ H, ∃ e : ι → Fin (ringChar k), x = g ^ (ringChar k) * pMonomial y e) ∧ v x ≤ v f + ↑B} := by
  classical
  obtain ⟨S, hS, he⟩ := Subalgebra.fg_def.mp (A.fg_iff_finiteType.mpr inferInstance)
  obtain ⟨V, _, hV, hC⟩ := exists_stable A hy (hM.union hS)
  obtain ⟨t, ht, hft, had⟩ := adapt_once V v
  let H := (M ∪ S) ∪ t
  refine ⟨H, subset_union_left.trans subset_union_left, (hM.union hS).union hft,
    he.ge.trans (Algebra.adjoin_mono (subset_union_right.trans subset_union_left)), ?_⟩
  intro f hf
  set W : Submodule k K := Submodule.span k _
  rw [← hy.pSum_coeff f, pSum_eq]
  refine W.sum_mem fun e _ => ?_
  have hv : f ∈ V := union_subset hV ht hf
  refine Submodule.span_induction (p := fun g _ => g ^ (ringChar k) * pMonomial y e ∈ W)
    ?_ ?_ ?_ ?_ (had _ (hC _ hv e))
  · rintro g ⟨hg, hle⟩
    refine Submodule.subset_span ⟨⟨g, Or.inr hg, e, rfl⟩, le_trans ?_ (loss f e)⟩
    simp only [v.map_mul, v.map_pow]
    exact add_le_add_left (nsmul_le_nsmul_right hle _) _
  · rw [zero_pow (NeZero.ne _), zero_mul]
    exact W.zero_mem
  · intro g g' _ _ h h'
    rw [add_pow_char, add_mul]
    exact W.add_mem h h'
  · intro a g _ h
    rw [smul_pow, smul_mul_assoc]
    exact W.smul_mem _ h

end Seed

section Recursion

variable (σ : FormalMotion A)

private lemma denormalize (f : K) (j : ℕ) : f * (σ.taylor j f / f) = σ.taylor j f := by
  by_cases h : f = 0
  · simp [h]
  exact mul_div_cancel₀ _ h

/-- Absorb two scalars in a power of exponent at least two. -/
private lemma absorb {R : Subalgebra k K[X]} {r : ℕ} {m a b : K}
    (h : monomial r m ∈ R) (ha : monomial r (a * m) ∈ R) (hb : monomial r (b * m) ∈ R)
    (hp : 2 ≤ (ringChar k)) :
    monomial ((ringChar k) * r) (a * b * m ^ (ringChar k)) ∈ R := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hp
  have hmul := mul_mem (mul_mem ha hb) (pow_mem h n)
  rw [monomial_mul_monomial, monomial_pow, monomial_mul_monomial,
    mul_mul_mul_comm a m b m, mul_assoc] at hmul
  rw [hn, add_mul, two_mul, mul_comm n r, pow_add, pow_two]
  exact hmul

/-- Certify all Taylor coefficients on a recursive seed by a finite check.
The check includes extras from a ratio set `L`, to absorb recurrence costs. -/
private lemma propagate {p : ℕ} [hp : Fact (ringChar k).Prime] [CharP K (ringChar k)]
    {H L : Set K} (hL : 1 ∈ L) (d D : ℕ)
    (seed : ∀ f ∈ H, f ∈ Submodule.span k
      {x | x / f ∈ L ∧ ∃ g ∈ H, ∃ h ∈ H, x = g ^ (ringChar k) * h ∧ ∀ j, D < j → σ.taylor j h = 0})
    {R : Subalgebra k K[X]}
    (base : ∀ j ≤ (ringChar k) * d + D, ∀ f ∈ H, ∀ b ∈ L, (b = 1 ∨ d < j) →
      monomial j (b * (σ.taylor j f / f)) ∈ R) :
    ∀ j, ∀ f ∈ H, ∀ b ∈ L, (b = 1 ∨ d < j) → monomial j (b * (σ.taylor j f / f)) ∈ R := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j ≤ (ringChar k) * d + D
    · exact base j hj
    intro f hf b hb _
    -- Expand f in the argument of D only (it also appears as normalizing denominator).
    refine Submodule.span_induction (p := fun x _ => monomial j (b * (σ.taylor j x / f)) ∈ R)
      ?_ ?_ ?_ ?_ (seed f hf)
    · rintro _ ⟨ha, g, hg, h, hh, rfl, cut⟩
      rw [σ.taylor_mul, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, map_sum]
      refine sum_mem ?_
      rintro ⟨l, s⟩ hls
      have hls : l + s = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hls
      dsimp only
      rw [← div_eq_mul_inv]
      rcases lt_or_ge D s with hgt | hs
      · rw [cut _ hgt]
        simp
      by_cases hp' : (ringChar k) ∣ l
      · obtain ⟨r, rfl⟩ := hp'
        rw [σ.taylor_char_pow_mul]
        -- In high order j, this summand is zero unless it comes from
        -- order r again high (> d), but strictly less than j.
        have hdr : d < r := lt_of_not_ge fun he =>
          hj (hls ▸ Nat.add_le_add (Nat.mul_le_mul_left (ringChar k) he) hs)
        have hr : r < j := by
          have := Nat.mul_le_mul_right r hp.out.two_le
          omega
        let a := g ^ (ringChar k) * h / f
        let m := σ.taylor r g / g
        have hm : monomial r m ∈ R := by
          simpa only [one_mul] using ih r hr g hg 1 hL (Or.inl rfl)
        -- Pay both existing charge b and new charge a using high-order control.
        have hpow := absorb hm (ih r hr g hg a ha (Or.inr hdr))
          (ih r hr g hg b hb (Or.inr hdr)) hp.out.two_le
        have hcoeff : monomial s (σ.taylor s h / h) ∈ R := by
          simpa only [one_mul] using ih s (by omega) h hh 1 hL (Or.inl rfl)
        have eq : b * ((σ.taylor r g) ^ (ringChar k) * σ.taylor s h / f) = a * b * m ^ (ringChar k) * (σ.taylor s h / h) := by
          have hg' : g * m = σ.taylor r g := denormalize σ g r
          calc
            _ = b * ((g * m) ^ (ringChar k) * (h * (σ.taylor s h / h)) / f) := by rw [hg', denormalize]
            _ = _ := by unfold a; rw [mul_pow]; ring
        rw [eq, ← hls, ← monomial_mul_monomial]
        exact mul_mem hpow hcoeff
      · rw [σ.taylor_char_pow, ite_eq_right hp']
        simp
    · simp
    · intro _ _ _ _ ha hb
      rw [map_add, add_div, mul_add, map_add]
      exact add_mem ha hb
    · intro a _ _ h
      rw [map_smul, smul_div_assoc, mul_smul_comm, LinearMap.map_smul_of_tower]
      exact R.smul_mem h _

end Recursion

section FiniteTests

private lemma ratio_iff (v : LogValuation K ValueField) (x f : K) (C T : WithBot ValueField)
    (hne : f = 0 → x = 0) :
    v (x / f) + C ≤ T ↔ v x + C ≤ v f + T := by
  by_cases h : f = 0
  · simp [h, hne h]
  rw [← WithBot.add_le_add_iff_left (v.ne_bot h), ← add_assoc, ← v.map_mul, mul_div_cancel₀ _ h]

variable [Fact (ringChar k).Prime] [PerfectField k] [CharP K (ringChar k)]
variable (A) [Algebra.FiniteType k A] [IsFractionRing A K]

/-- Fix a finite set of marks and a (ringChar k)-basis with Cartier loss at most `B` for `v`.
There are a finite test set `H` and a cutoff function `J` independent of the motion.
Suppose a nontrivial motion of degree at most `d` on the basis contracts on `H`
through order `J d`, with additional margin `B` above order `d`. Then it admits a cap
whose cost at `v` is at least the tested cost. -/
theorem exists_of_finite_tests {ι : Type*} [Fintype ι] {y : ι → K} (hy : IsPBasis (ringChar k) y)
    (M : Set K) (hM : M.Finite) (v : LogValuation K ValueField) [v.Trivial k] (B : ValueField) (hB : 0 ≤ B)
    (loss : ∀ f e, v (hy.coeff f e ^ (ringChar k) * pMonomial y e) ≤ v f + ↑B) :
    ∃ H : Set K, ∃ J : ℕ → ℕ, H.Finite ∧
      ∀ σ : FormalMotion A, (∃ j, 0 < j ∧ ∃ f, σ.taylor j f ≠ 0) →
      ∀ d c, (∀ i j, d < j → σ.taylor j (y i) = 0) →
        (∀ f ∈ H, ∀ j ≤ J d, σ.weight v c j f ≤ v f ∧
          (d < j → σ.weight v c j f + ↑B ≤ v f)) →
        ∃ cap : CappedMotion A M, cap.letter = σ ∧ c ≤ cap.cost v := by
  let mon : (ι → Fin (ringChar k)) → K := pMonomial y
  obtain ⟨H, sub, fin, gen, seed⟩ := make_seed A hy v B loss _
    ((hM.union (finite_range y)).union (finite_range mon))
  let D (d : ℕ) := d * (Fintype.card ι * ((ringChar k) - 1))
  refine ⟨H, fun d => (ringChar k) * d + D d, fin, ?_⟩
  intro σ nontriv d c cut test
  let L₀ := image2 (· / ·) (image2 (fun g h => g ^ (ringChar k) * h) H H) H
  let L := {a ∈ insert 1 L₀ | v a ≤ ↑B}
  have one : 1 ∈ L := ⟨mem_insert _ _, by rw [v.map_one]; exact WithBot.coe_le_coe.mpr hB⟩
  have finiteL : L.Finite :=
    (((fin.image2 _ fin).image2 _ fin).insert _).subset fun _ ha => ha.1

  -- Finite constraints: normalized coefficients and copies charged for seed transitions.
  let s := {i : ℕ × K | 0 < i.1 ∧ i.2 ≠ 0 ∧ i.1 ≤ (ringChar k) * d + D d ∧
    ∃ f ∈ H, ∃ b ∈ L, (b = 1 ∨ d < i.1) ∧ i.2 = b * (σ.taylor i.1 f / f)}
  have fs : s.Finite := by
    apply (((finite_Iic ((ringChar k) * d + D d)).prod (fin.prod finiteL)).image
      (fun t => (t.1, t.2.2 * (σ.taylor t.1 t.2.1 / t.2.1)))).subset
    rintro ⟨j, x⟩ ⟨-, -, hj, f, hf, b, hb, -, e⟩
    exact ⟨(j, f, b), ⟨hj, hf, hb⟩, Prod.ext rfl e.symm⟩
  have ne : s.Nonempty := by
    obtain ⟨i, j, jpos, h⟩ := σ.exists_nonzero_taylor_on_basis hy nontriv
    have hj : j ≤ d := le_of_not_gt (fun he => h (cut i j he))
    have yi : y i ∈ H := sub (Or.inl (Or.inr ⟨i, rfl⟩))
    refine ⟨(j, σ.taylor j (y i) / y i), jpos, div_ne_zero h ?_,
      hj.trans (le_trans (Nat.le_mul_of_pos_left _ (NeZero.pos (ringChar k))) (Nat.le_add_right _ _)),
      y i, yi, 1, one, Or.inl rfl, (one_mul _).symm⟩
    intro e
    exact h (by rw [e, map_zero])

  let R := Algebra.adjoin k ((fun i => monomial i.1 i.2) '' s)
  -- Normalized coefficients on H lie in R by Cartier recurrence.
  have effective : ∀ f ∈ H, ∀ j, monomial j (σ.taylor j f / f) ∈ R := by
    intro f hf j
    rw [← one_mul (σ.taylor j f / f)]
    refine propagate σ (p := (ringChar k)) one d (D d) ?_ ?_ j f hf 1 one (Or.inl rfl)
    · intro f hf
      refine Submodule.span_mono ?_ (seed f hf)
      rintro _ ⟨⟨g, hg, e, rfl⟩, hle⟩
      have hm : mon e ∈ H := sub (Or.inr ⟨e, rfl⟩)
      refine ⟨?_, g, hg, mon e, hm, rfl, σ.taylor_pMonomial_eq_zero cut e⟩
      refine ⟨Or.inr ⟨_, ⟨g, hg, mon e, hm, rfl⟩, f, hf, rfl⟩, ?_⟩
      by_cases h : f = 0
      · simp [h]
      rw [← WithBot.add_le_add_iff_left (v.ne_bot h), ← v.map_mul, mul_div_cancel₀ _ h]
      exact hle
    · intro j hj f hf b hb hi
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · obtain rfl := hi.resolve_right (Nat.not_lt_zero d)
        rw [one_mul, σ.taylor_zero]
        by_cases h : f = 0
        · simp [h]
        · rw [div_self h, monomial_zero_left, map_one]
          exact one_mem _
      by_cases h : b * (σ.taylor j f / f) = 0
      · rw [h, map_zero]
        exact zero_mem _
      exact Algebra.subset_adjoin ⟨(j, _), ⟨hpos, h, hj, f, hf, b, hb, hi, rfl⟩, rfl⟩

  -- Price by R. The cap protects the marks (they are in H); at v,
  -- all constraints already hold at c by the finite tests.
  obtain ⟨price, piecewiseLinear, high, bound⟩ := exists_price k fs ne (fun _ hi => ⟨hi.1, hi.2.1⟩)
  have fg : R.FG := Subalgebra.fg_def.mpr ⟨_, fs.image _, rfl⟩
  refine ⟨{
    letter := σ
    cost := price
    piecewiseLinear := piecewiseLinear
    algebraic := σ.isAlgebraic_of_cutoff hy cut
    cutoff := hasCutoff_of_fg σ R price gen fg effective bound
    bound := ?_
  }, rfl, high v c ?_⟩
  · intro u ht f hf j
    have h := bound u ht _ (effective f (sub (Or.inl (Or.inl hf))) j)
    rw [u.gauss_monomial, ratio_iff, add_zero] at h
    · exact h
    · rintro rfl
      exact map_zero _
  · rintro ⟨j, x⟩ ⟨-, -, hj, f, hf, b, hb, hi, he⟩
    dsimp at he hi ⊢
    obtain ⟨lo, hi'⟩ := test f hf j hj
    rw [he, v.map_mul, add_assoc, add_comm, add_assoc, ratio_iff, add_zero, ← add_assoc]
    · rcases hi with rfl | h
      · rwa [v.map_one, add_zero]
      exact (add_le_add_right hb.2 _).trans (hi' h)
    · rintro rfl
      exact map_zero _

end FiniteTests
end OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.FiniteTests


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.OrbitFamily
section
/-!
# Uniform attainment and tropical formulas for orbit valuations

For a log valuation `v` of `K`, the orbit-value on `f ∈ A` means the maximum of
all word terms
`v (w.taylor σ f) + w.cost c`.
Here the letters `σ` are fixed, while the costs and starting valuations may
vary over `s`. In `OrbitOn` we require uniform attainment over this family.

* `OrbitOn.le`: upper bound
* `OrbitOn.attains`: uniform attainment
* `OrbitOn.value_le`, `OrbitOn.attains_value`: same in finite-log-value style
* `OrbitOn.leOn`: domination on `A`
-/

open OAI.RingTheory

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

section

variable {k K Γ X ι : Type*} [Field k] [Field K] [Algebra k K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {A : Subalgebra k K}

/-- Family of orbits on `A`, with attaining terms of uniformly bounded degree
(bound may depend on `f`). For finite `ι`, this gives finite maximum formulas. -/
structure OrbitOn (s : Set X) (σ : ι → FormalMotion A) (m : X → LogValuation K Γ)
    (c : X → ι → Γ) (μ : X → LogValuation K Γ) : Prop where
  le : ∀ ⦃x⦄, x ∈ s → ∀ ⦃f⦄, f ∈ A → ∀ w : Word ι,
    w.weightedValue σ (m x) (c x) f ≤ μ x f
  attains : ∀ ⦃f⦄, f ∈ A → ∃ N : ℕ, ∀ x ∈ s, ∃ w : Word ι,
    w.degree ≤ N ∧ w.weightedValue σ (m x) (c x) f = μ x f

namespace OrbitOn

variable {s : Set X} {σ : ι → FormalMotion A} {m μ : X → LogValuation K Γ} {c : X → ι → Γ}
variable {x : X} {f : K}

lemma pullback (h : OrbitOn s σ m c μ)
    {Y : Type*} {t : Set Y} {g : Y → X} (hg : Set.MapsTo g t s) :
    OrbitOn t σ (fun y => m (g y)) (fun y => c (g y)) (fun y => μ (g y)) where
  le _ hy _ hf := h.le (hg hy) hf
  attains _ hf := by
    obtain ⟨N, hN⟩ := h.attains hf
    exact ⟨N, fun y hy => hN _ (hg hy)⟩

lemma mono (h : OrbitOn s σ m c μ) {t : Set X} (ht : t ⊆ s) : OrbitOn t σ m c μ :=
  h.pullback (g := id) ht

lemma leOn (h : OrbitOn s σ m c μ) (hx : x ∈ s) : (m x).LeOn A (μ x) := by
  intro f hf
  simpa only [Word.weightedValue_nil] using h.le hx hf .nil

lemma value_le (h : OrbitOn s σ m c μ) (hx : x ∈ s) (hf : f ∈ A)
    {w : Word ι} (hw : w.taylor σ f ≠ 0) :
    (m x).value (w.taylor σ f) + w.cost (c x) ≤ (μ x).value f := by
  apply WithBot.coe_le_coe.mp
  rw [← w.weightedValue_eq_value σ _ _ hw]
  exact (h.le hx hf w).trans ((μ x).le_value f)

lemma attains_value (h : OrbitOn s σ m c μ) (hf : f ∈ A) (hf0 : f ≠ 0) :
    ∃ N : ℕ, ∀ x ∈ s, ∃ w : Word ι, w.degree ≤ N ∧ w.taylor σ f ≠ 0 ∧
      (m x).value (w.taylor σ f) + w.cost (c x) = (μ x).value f := by
  obtain ⟨N, hN⟩ := h.attains hf
  refine ⟨N, ?_⟩
  intro x hx
  obtain ⟨w, hwn, hw⟩ := hN x hx
  have hw0 : w.taylor σ f ≠ 0 := fun he =>
    (μ x).ne_bot hf0 (hw.symm.trans ((w.weightedValue_eq_bot_iff ..).mpr he))
  refine ⟨w, hwn, hw0, ?_⟩
  rwa [w.weightedValue_eq_value σ _ _ hw0, (μ x).eq_value hf0, WithBot.coe_eq_coe] at hw

end OrbitOn
end

/-!
## Fiberwise and uniform orbits

* `OrbitOn.isOrbit`: omit uniformity
* `orbitOn_of_cutoff`: to produce a uniform orbit, show low-degree terms
  dominate the others; then attain the maximum over a finite set.
-/

section

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable {Γ X ι : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : Set X} {σ : ι → FormalMotion A} {m μ : X → LogValuation K Γ} {c : X → ι → Γ}

lemma OrbitOn.isOrbit (h : OrbitOn s σ m c μ) {x : X} (hx : x ∈ s) :
    IsOrbit σ (m x) (c x) (μ x) := by
  intro f hf
  obtain ⟨_, hN⟩ := h.attains hf
  obtain ⟨w, -, hw⟩ := hN x hx
  exact ⟨h.le hx hf, w, hw⟩

lemma orbitOn_of_cutoff [Finite ι] [IsFractionRing A K]
    (h : ∀ f ∈ A, ∃ N : ℕ, ∀ x ∈ s, ∀ w : Word ι, ∃ w' : Word ι,
      w'.degree ≤ N ∧ w.weightedValue σ (m x) (c x) f ≤ w'.weightedValue σ (m x) (c x) f) :
    OrbitOn s σ m c (fun x => orbit σ (m x) (c x)) := by
  -- First forget uniformity.
  have ho (x) (hx : x ∈ s) : IsOrbit σ (m x) (c x) (orbit σ (m x) (c x)) := by
    apply isOrbit_orbit
    intro f hf
    obtain ⟨N, hN⟩ := h f hf
    obtain ⟨w₀, -, hmax⟩ := Set.exists_max_image _
      (fun w : Word ι => w.weightedValue σ (m x) (c x) f)
      (Word.finite_degree_le N) ⟨.nil, Nat.zero_le N⟩
    refine ⟨w₀.weightedValue σ (m x) (c x) f, ?_, w₀, rfl⟩
    intro w
    obtain ⟨w', hw', hw⟩ := hN x hx w
    exact hw.trans (hmax w' hw')
  -- Then use the cutoff to recover uniformity over x.
  refine ⟨fun x hx _ hf => (ho x hx hf).le, ?_⟩
  intro f hf
  obtain ⟨N, hN⟩ := h f hf
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨hl, w, hw⟩ := ho x hx hf
  obtain ⟨w', hw', hle⟩ := hN x hx w
  exact ⟨w', hw', (hl w').antisymm (hw.ge.trans hle)⟩

end

/-!
## Tropical formulas for uniform orbits

For a finite collection of motions, uniform attainment of an orbit valuation
gives a finite maximum formula on each element. In particular, piecewise
linear dependence on the parameters passes to the orbit.

If a second valuation contracts all the motions, replacing the starting
valuation by the second one in this formula bounds each term by the value
of the element. `OrbitOn.tropicalBounds` uses this observation to transport
common maxima along an orbit.
-/

section

variable {ι X : Type*} {s : Set X} {D P : Set (X → ValueField)} {c : X → ι → ValueField}

lemma Word.piecewiseLinear_cost (w : Word ι)
    (hc : ∀ i, PiecewiseLinear s D (fun x => c x i)) :
    PiecewiseLinear s D (fun x => w.cost (c x)) := by
  induction w using Word.recPre with
  | nil => exact .zero
  | pre i j w _ ih =>
    simp only [Word.cost_pre]
    exact ((hc i).nsmul j).add ih

lemma Word.commonMax_cost (w : Word ι) {κ : Type*} {M G : κ → X → ValueField}
    (hc : ∀ i, CommonMax s P M G (fun x => c x i)) :
    CommonMax s P M G (fun x => w.cost (c x)) := by
  induction w using Word.recPre with
  | nil => exact TropicalBounds.zero
  | pre i j w _ ih =>
    simp only [Word.cost_pre]
    exact ((hc i).nsmul j).add ih

namespace OrbitOn

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable [Finite ι] {σ : ι → FormalMotion A} {m μ g : X → LogValuation K ValueField}

private lemma cover (h : OrbitOn s σ m c μ) {f} (hf : f ∈ A) (hf0 : f ≠ 0) :
    ∃ S : Set (Word ι), S.Finite ∧ (∀ w ∈ S, w.taylor σ f ≠ 0) ∧
      ∀ x ∈ s, ∃ w ∈ S, (μ x).value f ≤ (m x).value (w.taylor σ f) + w.cost (c x) := by
  obtain ⟨N, hN⟩ := h.attains_value hf hf0
  refine ⟨_, (Word.finite_degree_le N).sep (fun w => w.taylor σ f ≠ 0), fun _ hw => hw.2,
    fun x hx => ?_⟩
  obtain ⟨w, hw, hw0, he⟩ := hN x hx
  exact ⟨w, ⟨hw, hw0⟩, he.ge⟩

lemma piecewiseLinear [IsFractionRing A K] (h : OrbitOn s σ m c μ)
    (hm : ∀ f, PiecewiseLinear s D (fun x => (m x).value f)) (hc : ∀ i, PiecewiseLinear s D (fun x => c x i))
    (f : K) : PiecewiseLinear s D (fun x => (μ x).value f) := by
  refine piecewiseLinear_of_valueOn A ?_ f
  intro a ha
  by_cases ha0 : a = 0
  · simp only [ha0, LogValuation.value_zero]
    exact .zero
  obtain ⟨S, hS, hne, hatt⟩ := h.cover ha ha0
  exact PiecewiseLinear.of_maximum_mem (F := fun w x => (m x).value (w.taylor σ a) + w.cost (c x)) hS
    (fun w _ => (hm _).add (w.piecewiseLinear_cost hc))
    (fun w hw _ hx => h.value_le hx ha (hne w hw)) hatt

lemma tropicalBounds (h : OrbitOn s σ m c μ)
    (hc : ∀ i, CommonMax s P (entries A m) (entries A g) (fun x => c x i))
    (hg : ∀ ⦃x⦄, x ∈ s → ∀ i, (σ i).Contracts (g x) (c x i)) (f : A) :
    TropicalBounds s P (entries A m) (entries A g) (entries A μ f) (entries A g f) := by
  by_cases hf0 : (f : K) = 0
  · have he : entries A μ f = entries A m f := by ext x; simp [entries, hf0]
    rw [he]
    exact .entry f
  obtain ⟨S, hS, hne, hatt⟩ := h.cover f.2 hf0
  refine TropicalBounds.of_cover_mem (F := fun w x => (m x).value (w.taylor σ f) + w.cost (c x)) hS ?_ hatt
  intro w hw
  let j : A := ⟨w.taylor σ f, w.taylor_mem σ f.2⟩
  refine ((TropicalBounds.entry j).add (w.commonMax_cost hc)).weaken_right ?_
  intro x hx
  change (g x).value (w.taylor σ f) + _ ≤ (g x).value f
  apply WithBot.coe_le_coe.mp
  rw [← w.weightedValue_eq_value σ _ _ (hne w hw)]
  exact (w.weightedValue_le_of_contracts (hg hx) f).trans ((g x).le_value f)

end OrbitOn
end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.OrbitFamily


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Weight.Motion
section
/-!
# Cutoffs from homogeneous motions

Consider a finite alphabet of motions such that their coefficients are
homogeneous of the expected shifted degree. For a comparison valuation
bounded above by the grading, and uniformly reduced costs, we show:

* graded-orbit maxima on each input need only finitely many words;
* a motion's coefficient vectors are generated by finitely many, with
  valuation control on the multipliers.

Both by the same graded module argument.
-/

open OAI.RingTheory

universe u v
namespace OAI.AlgebraicGeometry.Resolution.Graded.Weight

open Simultaneous Simultaneous.FormalMotion

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {A : Subalgebra k K} (W : Weight A)

/-- Homogeneous motion: the order-`n` coefficient of a degree-`d`
element has degree `d - n • c` if nonzero. -/
def GradedMotion (σ : FormalMotion A) (c : ValueField) : Prop :=
  ∀ (n : ℕ) (f : K), W.Homogeneous f → σ.taylor n f ≠ 0 →
    W.Homogeneous (σ.taylor n f) ∧ W.valuation.value (σ.taylor n f) = W.valuation.value f - n • c

variable [Algebra.FiniteType k A]

/-- A cutoff for bounded linear combinations of a family of coefficient
vectors.

Here `B i` is an operator indexed e.g. by a word, of order `order i`,
with cost `c i`. After getting the cutoff `N` we allow arbitrary finite
indexing of the low orders (to specialize easily). -/
private theorem cutoff
    {I : Type v} (B : I → K →ₗ[k] K) (order : I → ℕ) (c : I → ValueField)
    (mem : ∀ i f, f ∈ A → B i f ∈ A)
    (graded : ∀ i f, W.Homogeneous f → B i f ≠ 0 →
       W.Homogeneous (B i f) ∧ W.valuation.value (B i f) = W.valuation.value f - c i)
    {T : Type*} [Finite T] (f : T → K) (hf : ∀ t, f t ∈ A) :
    ∃ N : ℕ, ∀ {J : Type v} [Fintype J] (lo : J → I),
      (Set.range lo = {i | order i ≤ N}) →
      ∀ m : LogValuation K ValueField, m.LeOn A W.valuation →
      ∀ R : ValueField, 0 ≤ R →
      ∀ i, ∃ b : J → K,
        (∀ j, m (b j) + ↑(c i - order i • R) ≤
          ↑(c (lo j) - order (lo j) • R)) ∧
        ∀ t, B i (f t) = ∑ j, b j * B (lo j) (f t) := by
  classical
  choose s hs using fun t => W.exists_sum_coeff (hf t)
  -- Work with a longer vector: all the homogeneous components.
  let E := Σ t, s t
  let g (e : E) := W.coeff e.2 (f e.1)
  have hg (e : E) : W.Homogeneous (g e) := W.homogeneous_coeff (hf _)
  let vec (i : I) (e : E) : A := ⟨B i (g e), mem _ _ (W.coeff_mem (hf _))⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let := Fintype.ofFinite T
  let chain : ℕ →o Submodule A (E → A) :=
    ⟨fun n ↦ Submodule.span A (vec '' {i | order i ≤ n}),
      fun _ _ h ↦ Submodule.span_mono <| Set.image_mono (fun _ hi ↦ le_trans hi h)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance chain
  refine ⟨N, ?_⟩
  intro J _ lo hlo m hm R hR i
  rcases le_total (order i) N with hi | hi
  · obtain ⟨k, rfl⟩ := hlo.ge hi
    refine ⟨fun j ↦ if j = k then 1 else 0, ?_, ?_⟩
    · intro j
      by_cases hj : j = k <;> simp [hj]
    · intro t; simp
  have h : vec i ∈ Submodule.span A (Set.range (vec ∘ lo)) := by
    rw [Set.range_comp, hlo]
    change _ ∈ chain N
    rw [hN (order i) hi]
    exact Submodule.subset_span ⟨i, le_refl (order i), rfl⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp h
  -- Project to the right degree.
  let b (j : J) := W.coeff (c (lo j) - c i) (a j)
  refine ⟨b, ?_, ?_⟩
  · intro j
    have hw : m (b j) ≤ ↑(c (lo j) - c i) := by
      refine (hm (W.coeff_mem (a j).prop)).trans ?_
      change W.valuation (b j) ≤ _
      by_cases h : b j = 0
      · simp [h]
      exact (W.valuation_coeff (a j).prop h).le
    refine (add_le_add hw le_rfl).trans ?_
    rw [← WithBot.coe_add, WithBot.coe_le_coe, ← add_sub_assoc, sub_add_cancel]
    exact sub_le_sub_left (nsmul_le_nsmul_left hR
      (le_trans (show order (lo j) ≤ N from hlo.le ⟨j, rfl⟩) hi)) _
  · have hpiece (e : E) : B i (g e) = ∑ j, b j * B (lo j) (g e) := by
      let d := W.valuation.value (g e) - c i
      calc
        B i (g e) = W.coeff d (B i (g e)) := by
          by_cases h : B i (g e) = 0
          · simp [h]
          obtain ⟨h₁, h₂⟩ := graded _ _ (hg e) h
          rw [show d = _ from h₂.symm, W.coeff_value, h₁.lead_eq]
        _ = W.coeff d (∑ j, (a j : K) * B (lo j) (g e)) := by
          apply congrArg (W.coeff d)
          simpa [Finset.sum_apply, smul_eq_mul, vec] using
            congrArg Subtype.val (congrFun ha.symm e)
        _ = _ := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : B (lo j) (g e) = 0
          · simp [h]
          obtain ⟨h₁, h₂⟩ := graded _ _ (hg e) h
          rw [mul_comm, h₁.coeff_mul, h₂, sub_sub_sub_cancel_left, mul_comm]
    intro t
    rw [← hs t, map_sum]
    simp_rw [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d hd ↦ hpiece ⟨t, ⟨d, hd⟩⟩

/-- Taking an orbit for graded letters only needs a uniform cutoff. -/
theorem word_cutoff
    {I : Type*} [Finite I]
    {σ : I → FormalMotion A} {c : I → ValueField}
    (hg : ∀ i, W.GradedMotion (σ i) (c i))
    (f : K) (hf : f ∈ A) :
    ∃ N : ℕ, ∀ m : LogValuation K ValueField, m.LeOn A W.valuation →
      ∀ R : ValueField, 0 ≤ R → ∀ w : Word I, ∃ w' : Word I,
        w'.degree ≤ N ∧
        w.weightedValue σ m (fun i ↦ c i - R) f ≤ w'.weightedValue σ m (fun i ↦ c i - R) f := by
  have graded (w : Word I) (y : K) (hy : W.Homogeneous y) (hne : w.taylor σ y ≠ 0) :
      W.Homogeneous (w.taylor σ y) ∧
        W.valuation.value (w.taylor σ y) = W.valuation.value y - w.cost c := by
    induction w using Word.recPre with
    | nil => simpa
    | pre i n w _ ih =>
      rw [Word.taylor_pre] at hne ⊢
      obtain ⟨hy', hy''⟩ := ih (fun h ↦ hne (by rw [h, map_zero]))
      obtain ⟨h₁, h₂⟩ := hg i n _ hy' hne
      rw [h₂, hy'', Word.cost_pre, add_comm, ← sub_sub]
      exact ⟨h₁, rfl⟩
  obtain ⟨N, hN⟩ := W.cutoff (fun w :
    Word I ↦ w.taylor σ) Word.degree (fun w ↦ w.cost c)
    (fun w _ ↦ w.taylor_mem σ) graded (fun _ : Unit ↦ f) (fun _ ↦ hf)
  refine ⟨N, ?_⟩
  intro m hm R hR w
  let s := {w : Word I | w.degree ≤ N}
  let : Fintype s := (Word.finite_degree_le N).fintype
  have : Nonempty s := ⟨⟨.nil, Nat.zero_le N⟩⟩
  obtain ⟨b, hb, he⟩ := hN (Subtype.val : s → Word I) Subtype.range_val
    m hm R hR w
  obtain ⟨j, hj⟩ := Finite.exists_max (fun j : s ↦ m (b j * j.val.taylor σ f))
  refine ⟨j, j.prop, ?_⟩
  rw [Word.weightedValue, Word.weightedValue, Word.cost_sub_const, Word.cost_sub_const, he ()]
  refine (add_le_add (m.map_sum_le fun l _ ↦ hj l) le_rfl).trans ?_
  rw [m.map_mul, add_comm (m (b j)), add_assoc]
  exact add_le_add le_rfl (hb j)

/-- A graded motion has a cutoff for its coefficient vectors. -/
theorem GradedMotion.coefficient_cutoff
    {W : Weight A} {σ : FormalMotion A} {c : ValueField} (hg : W.GradedMotion σ c)
    {T : Type*} [Finite T] (f : T → K) (hf : ∀ t, f t ∈ A) :
    ∃ N : ℕ, ∀ m : LogValuation K ValueField, m.LeOn A W.valuation →
      ∀ R : ValueField, 0 ≤ R →
      ∀ i, ∃ b : Fin (N + 1) → K,
        (∀ j, m (b j) + ↑(i • (c - R)) ≤ ↑(j.val • (c - R))) ∧
        ∀ t, σ.taylor i (f t) = ∑ j, b j * σ.taylor j.val (f t) := by
  obtain ⟨N, hN⟩ := W.cutoff σ.taylor id (fun i ↦ i • c)
    (fun i _ ↦ σ.taylor_mem i) hg f hf
  have hlo : Set.range (Fin.val : Fin (N + 1) → ℕ) = {i | i ≤ N} := by
    ext i; simp
  exact ⟨N, by simpa only [id_eq, smul_sub] using hN Fin.val hlo⟩

end OAI.AlgebraicGeometry.Resolution.Graded.Weight
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Weight.Motion


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Weight.BasisShift
section
/-!
# Homogeneous p-bases and graded shifts

A p-independent homogeneous tuple is orthogonal for the degree valuation. Its Cartier
coefficients preserve homogeneity, so regular denominators can be chosen homogeneous.

An elementary shift in a homogeneous p-basis (translate one
coordinate by a homogeneous multiple of T) is itself graded: applied
to a homogeneous f, the coefficients of its action are homogeneous of
the expected weight unless zero.

For the proof, through orders below P (a power of p), we check this for
the leading forms of P-th powers and of coordinate monomials. By
orthogonality this suffices.
-/

open OAI.RingTheory
open OAI.RingTheory.Frobenius

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded.Weight

section HomogeneousBasis

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {A : Subalgebra k K} (W : Weight A)
  {ι : Type*} [Finite ι] {p : ℕ} [NeZero p] {y : ι → K}

-- At a degree bounding the p-monomial terms, weight coefficient extraction
-- retains exactly those terms meeting the bound, and takes leading terms.
private theorem coeff_pSum (hy : ∀ i, W.Homogeneous (y i))
    {c : (ι → Fin p) → K} {d : ValueField}
    (hc : ∀ e, W.valuation (c e ^ p * pMonomial y e) ≤ ↑d) :
    W.coeff d (pSum p y c) =
      pSum p y (fun e ↦ if W.valuation (c e ^ p * pMonomial y e) =
        ↑d then W.lead (c e) else 0) := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_eq, map_sum, pSum_eq]
  apply Finset.sum_congr rfl
  intro e _
  rw [W.coeff_of_le (hc e)]
  split
  · rw [map_mul, map_pow, map_pMonomial, funext (fun i ↦ (hy i).lead_eq)]
  · rw [zero_pow (NeZero.ne p), zero_mul]

/-- A p-independent tuple of homogeneous elements is p-orthogonal at
the degree valuation. -/
theorem orthogonalPMonomials_of_homogeneous (hy : ∀ i, W.Homogeneous (y i))
    (hi : IsPIndependent p y) :
    W.valuation.OrthogonalPMonomials p y := by
  intro c e
  by_contra! lt
  obtain ⟨e', hmax⟩ := Finite.exists_max (fun e ↦ W.valuation (c e ^ p * pMonomial y e))
  have lt' := lt.trans_le (hmax e)
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (bot_lt_of_lt lt').ne'
  symm at hd
  rw [hd] at lt'
  have bound (i) : W.valuation (c i ^ p * pMonomial y i) ≤ ↑d := (hmax i).trans hd.le
  have h := W.coeff_of_lt lt'
  rw [W.coeff_pSum hy bound] at h
  have he := congrFun (hi.injective_pSum (h.trans (pSum_zero p y).symm)) e'
  rw [ite_eq_left hd, Pi.zero_apply, W.lead_eq_zero] at he
  simp [he, NeZero.ne p] at hd

/-- Cartier coefficients of homogeneous elements are homogeneous. -/
theorem homogeneous_cartier (hy : ∀ i, W.Homogeneous (y i)) (hb : IsPBasis p y)
    {f : K} (hf : W.Homogeneous f) (e) :
    W.Homogeneous (hb.coeff f e) := by
  have orth := W.orthogonalPMonomials_of_homogeneous hy hb.independent
  have h := W.coeff_pSum hy fun i ↦ (orth.coeff hb f i).trans (W.valuation.le_value f)
  rw [hb.pSum_coeff, W.coeff_value, hf.lead_eq] at h
  have he := congrFun ((hb.coeff_eq_iff _ _).mpr h) e
  rw [he]
  split
  · exact W.homogeneous_lead _
  · exact W.homogeneous_zero

/-- Every component of a denominator-clearing element still clears. -/
theorem isDenominator_coeff [IsFrobeniusExponent K p] (hy : ∀ i, W.Homogeneous (y i))
    {hb : IsPBasis p y} {a : K} (ha : Simultaneous.CartierFrame.IsDenominator A hb a) (d : ValueField) :
    Simultaneous.CartierFrame.IsDenominator A hb (W.coeff d a) := by
  intro f hf e
  obtain ⟨s, hs⟩ := W.exists_sum_coeff hf
  rw [← hs, hb.coeff_sum, Finset.sum_apply, Finset.mul_sum]
  refine sum_mem fun i _ ↦ ?_
  let c := hb.coeff (W.coeff i f) e
  change W.coeff d a * c ∈ A
  have h : c * a ∈ A := mul_comm a c ▸ ha (W.coeff_mem hf) e
  have hc : W.Homogeneous c := W.homogeneous_cartier hy hb (W.homogeneous_coeff hf) e
  have h' := W.coeff_mem (d := d + W.valuation.value c) h
  rwa [hc.coeff_mul, add_sub_cancel_right, mul_comm] at h'

/-- A denominator avoiding an ideal can be chosen homogeneous. -/
theorem exists_homogeneous_denominator [IsFrobeniusExponent K p] (hy : ∀ i, W.Homogeneous (y i))
    {hb : IsPBasis p y} {a : A} (ha : Simultaneous.CartierFrame.IsDenominator A hb a)
    {q : Ideal A} (hq : a ∉ q) :
    ∃ a : A, W.Homogeneous a ∧ Simultaneous.CartierFrame.IsDenominator A hb a ∧ a ∉ q := by
  obtain ⟨s, hs⟩ := W.exists_sum_coeff a.prop
  let v (d : ValueField) : A := ⟨W.coeff d a, W.coeff_mem a.prop⟩
  have ha' : ∑ d ∈ s, v d = a := by
    apply Subtype.ext
    simpa [v] using hs
  by_contra! h
  apply hq
  rw [← ha']
  exact sum_mem fun d _ ↦ h (v d) (W.homogeneous_coeff a.prop) (W.isDenominator_coeff hy ha d)

end HomogeneousBasis

open Simultaneous Simultaneous.FormalMotion

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable {W : Weight A} {d e : ValueField} {f g : K}

-- Pure weight d, or zero.
private def HasWeight (W : Weight A) (d : ValueField) (f : K) :=
  f ≠ 0 → W.Homogeneous f ∧ W.valuation.value f = d

@[simp]
private theorem pure_zero : W.HasWeight d 0 := by simp [HasWeight]

private theorem HasWeight.mul (hf : W.HasWeight d f) (hg : W.HasWeight e g) :
    W.HasWeight (d + e) (f * g) := by
  intro h
  obtain ⟨hf', hg'⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hf₁, rfl⟩ := hf hf'
  obtain ⟨hg₁, rfl⟩ := hg hg'
  exact ⟨hf₁.mul hg₁, W.valuation.value_mul hf' hg'⟩

private theorem pure_sum {ι : Type*} {s : Finset ι} {t : ι → K}
    (h : ∀ i ∈ s, W.HasWeight d (t i)) : W.HasWeight d (∑ i ∈ s, t i) := by
  have hc (e) :
      W.coeff e (∑ i ∈ s, t i) = if (d : WithBot ValueField) = ↑e then ∑ i ∈ s, t i else 0 := by
    rw [map_sum, Finset.ite_sum_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases h0 : t i = 0
    · simp [h0]
    rw [(h i hi h0).1.coeff, W.valuation.eq_value h0, (h i hi h0).2]
  obtain ⟨h₁, h₂⟩ := W.of_coeff_single hc
  exact fun h => ⟨h₁, W.valuation.value_eq (h₂ h)⟩

variable {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*} [Finite ι]

/-- An elementary shift in homogeneous coordinates is graded at its natural degree. -/
theorem gradedMotion_of_shift (W : Weight A)
    {σ : FormalMotion A} {x : ι → K} {i : ι} {q : K}
    (hb : IsPBasis p x) (hx : ∀ i, W.Homogeneous (x i))
    (hq : W.Homogeneous q) (shift : σ.IsShift x i q) :
    W.GradedMotion σ (W.valuation.value (x i) - W.valuation.value q) := by
  let c := W.valuation.value (x i) - W.valuation.value q
  intro n f hf
  change W.HasWeight (W.valuation.value f - n • c) (σ.taylor n f)

  -- Work through orders < P
  let P := p ^ n
  have hn : n < P := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  let OK (y) := ∀ j < P, W.HasWeight (W.valuation.value y - j • c) (σ.taylor j (W.lead y))

  -- P-th powers trivially OK
  have powers (y) : OK (y ^ P) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [σ.taylor_zero, zero_smul, sub_zero]
      exact fun _ => ⟨W.homogeneous_lead _, W.value_lead _⟩
    rw [map_pow, σ.taylor_char_pow_iterate, ite_eq_right (Nat.not_dvd_of_pos_of_lt h hj)]
    exact pure_zero

  -- OK is closed under multiplication by the Taylor product rule
  let S : Submonoid K := {
    carrier := {y | OK y}
    one_mem' := show OK 1 by simpa using powers 1
    mul_mem' := by
      intro y z hy hz j hj
      by_cases h : y * z = 0
      · simp [h]
      obtain ⟨hy', hz'⟩ := mul_ne_zero_iff.mp h
      rw [W.valuation.value_mul hy' hz', map_mul, σ.taylor_mul]
      apply pure_sum
      rintro ⟨a, b⟩ hab
      obtain rfl : a + b = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [add_smul, add_sub_add_comm]
      exact (hy a (by omega)).mul (hz b (by omega)) }

  -- Coordinates OK explicitly
  have coords (k) : x k ∈ S := by
    intro j _
    rw [(hx k).lead_eq]
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [σ.taylor_zero, zero_smul, sub_zero]
      exact fun _ => ⟨hx _, rfl⟩
    obtain rfl | hk := eq_or_ne k i
    · rw [shift.taylor_move h]
      split
      · rintro -
        exact ⟨hq, by subst j; simp [c]⟩
      · exact pure_zero
    rw [shift.taylor_fix hk h]
    exact pure_zero

  -- Expand f via P-basis and take leading terms
  have basis : IsPBasis P x := hb.pow n
  have : NeZero P := ⟨by omega⟩
  have orth := W.orthogonalPMonomials_of_homogeneous hx basis.independent
  let t e := basis.coeff f e ^ P * pMonomial x e
  classical
  let := Fintype.ofFinite ι
  have expand : ∑ e, t e = f := by simpa only [t, pSum_eq] using basis.pSum_coeff f
  have lead := W.lead_sum Finset.univ t fun e _ => by
    rw [expand]
    exact orth.coeff basis f e
  rw [expand, hf.lead_eq] at lead
  conv => rhs; rw [lead]
  rw [map_sum]
  refine pure_sum fun e _ => ?_
  split
  next he =>
    have hval : W.valuation.value (t e) =
      W.valuation.value f := by simp only [LogValuation.value, he]
    have ht : OK (t e) := S.mul_mem (powers _) (by
      rw [pMonomial_eq]
      exact prod_mem (fun k _ => pow_mem (coords k) _))
    rw [← hval]
    exact ht n hn
  next => simp

end OAI.AlgebraicGeometry.Resolution.Graded.Weight
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Weight.BasisShift


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.FrameCover
section
/-!
# Initial p-basis frames covering the boundary complement

This file proves `MarkedAlgebra.exists_frame_cover_off_boundary`. At each prime avoiding some mark,
use smoothness to choose a p-basis among the homogeneous generators,
on the local ring. Clearing denominators for the Cartier operations
gives a frame; it can also be done homogeneously. The resulting frames
are orthogonal at the weight. For every valuation centered off the boundary, one
such frame in a fixed finite list has denominator of tilted value
equal to its weight.
-/

open OAI.RingTheory
open OAI.RingTheory.Frobenius OAI.RingTheory.Dimension OAI.RingTheory.LocalAlgebra

namespace OAI.AlgebraicGeometry.Resolution.Graded

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

-- Any union of principal opens admits a finite subcover.
private theorem thin {R ι : Type*} [CommRing R] [IsNoetherianRing R]
    (s : Set ι) (d : ι → R) :
    ∃ t : Finset ι, (t : Set ι) ⊆ s ∧ ∀ q : Ideal R,
      (∃ i ∈ s, d i ∉ q) → ∃ i ∈ t, d i ∉ q := by
  obtain ⟨r, hr, heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (IsNoetherian.noetherian (Ideal.span (d '' s)))
  obtain ⟨t, ht, hfin, him⟩ := r.finite_toSet.exists_subset_finite_image_eq hr
  refine ⟨hfin.toFinset, by simpa using ht, ?_⟩
  rw [← him] at heq
  intro q
  simpa [Submodule.span_le, Set.not_subset] using (congrArg (¬· ≤ q) heq).mp

variable [PerfectField k] [Fact (ringChar k).Prime]

namespace MarkedAlgebra

variable (s : MarkedAlgebra k K)

private def HomogeneousFrame (f : Simultaneous.CartierFrame s.A) : Prop :=
  (∀ i, s.weight.Homogeneous (f.coord i)) ∧ s.weight.Homogeneous f.denominator ∧
    f.Orthogonal s.weight.valuation

private def frameDenominator (f : Simultaneous.CartierFrame s.A) :
    s.A := ⟨f.denominator, f.denominator_mem⟩

open OAI.RingTheory.CommonField

-- A homogeneous frame regular (denominator invertible) at one point.
private theorem frame_at
    (q : Ideal s.A) [q.IsPrime] (z : s.A) (hz : (z : K) ∈ s.mark) (hq : z ∉ q) :
    ∃ f : Simultaneous.CartierFrame s.A, s.HomogeneousFrame f ∧ s.frameDenominator f ∉ q := by
  let R := primeLocalization s.A q
  have loc := localizationOf_primeLocalization q
  let : Algebra s.A R := inclusionAlgebra loc.le
  have := inclusionAlgebra_tower_right loc.le
  have := loc.essFiniteType
  have := isLocalization_primeLocalization q
  have : IsFractionRing R K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl R K
  have : Algebra.EssFiniteType k K := by
    have := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors s.A)
    exact Algebra.EssFiniteType.comp k s.A K
  have : Algebra.FormallySmooth k R := by
    apply s.smoothOff R loc
    apply unitSpan_of_mem_unitIn ?_ (mem_ringSpan s.A hz) ((unitIn_primeLocalization q z).mpr hq)
    exact fun _ h ↦ loc.le ((stable_self s.A).ringSpan_le.mpr (fun _ h ↦ s.mark_mem h) h)

  let p := ringChar k
  have := charP_of_injective_algebraMap (algebraMap k s.A).injective p
  have := charP_of_injective_algebraMap (algebraMap k K).injective p

  -- Choose generator-subtuple giving a p-basis on R, hence on K.
  let gen (z : s.generators) : s.A := ⟨z, s.generator_mem z.prop⟩
  have span : IsPSpanning p gen :=
    Simultaneous.CartierFrame.isPSpanning_of_adjoin (R := k) _ (by
      apply Subalgebra.map_injective (f := s.A.val) Subtype.val_injective
      rw [← Algebra.adjoin_image, ← Set.range_comp]
      simpa [gen, Function.comp_def, Subalgebra.range_val] using s.adjoin_generators)
  obtain ⟨n, σ, hb⟩ := OAI.RingTheory.Frobenius.exists_isPBasis_of_formallySmooth k
    (span.localization q.primeCompl R)
  let y (i : Fin n) := gen (σ i)
  have basis : IsPBasis p (fun i ↦ (y i : K)) :=
    hb.localization (nonZeroDivisors R) K
  have hn : n = (enatTrdeg k K).toNat := by
    simp [enatTrdeg_eq_card (basis.isTranscendenceBasis k)]
  subst n
  have homogeneous (i) : s.weight.Homogeneous (y i) := s.generator_homogeneous (σ i).prop

  -- Clear finitely many Cartier coefficients, those of the generator
  -- p-monomials; this suffices. Then pick a homogeneous component.
  let c := fun j ↦ basis.coeff (pMonomial (p := p) gen (Prod.fst j) : s.A) j.2
  have coeff_mem (f : s.A) (e) : basis.coeff f e ∈ R :=
    hb.map_coeff R.val basis ⟨f, loc.le f.prop⟩ e ▸ (hb.coeff _ _).prop
  obtain ⟨a, ha, ua, ca⟩ := loc.exists_common_denominator (Set.finite_range c)
    (Set.range_subset_iff.mpr fun _ ↦ coeff_mem _ _)
  have clear : Simultaneous.CartierFrame.IsDenominator s.A basis a :=
    Simultaneous.CartierFrame.isDenominator_of_isPSpanning span (fun e i ↦ ca _ ⟨(e, i), rfl⟩)
  obtain ⟨d, hd, hd', hq'⟩ :=
    s.weight.exists_homogeneous_denominator homogeneous clear
      ((unitIn_primeLocalization q ⟨a, ha⟩).mp ua)
  have dne : d ≠ 0 := fun h ↦ hq' (h ▸ q.zero_mem)
  let f : Simultaneous.CartierFrame s.A := {
    coord := fun i ↦ y i
    denominator := d
    coord_mem := fun i ↦ (y i).prop
    denominator_mem := d.prop
    denominator_ne_zero := fun h ↦ dne (Subtype.ext h)
    basis := basis
    isDenominator := hd'
  }
  have horth := s.weight.orthogonalPMonomials_of_homogeneous homogeneous basis.independent
  exact ⟨f, ⟨homogeneous, hd, horth⟩, hq'⟩

/-- Finite homogeneous frame cover: over each point of depth zero some
frame denominator has tilted value equal to its weight. -/
theorem exists_frame_cover_off_boundary :
    ∃ m : Finset (Simultaneous.CartierFrame s.A),
      (∀ f ∈ m, (∀ i, s.weight.Homogeneous (f.coord i)) ∧
        s.weight.Homogeneous f.denominator ∧ f.Orthogonal s.weight.valuation) ∧
      ∀ x : s.CenteredValuation, x.depth = 0 → ∃ f ∈ m, s.tilt x f.denominator =
        s.weight.valuation f.denominator := by
  have := Algebra.FiniteType.isNoetherianRing k s.A
  obtain ⟨m, hm, cov⟩ := thin {f | s.HomogeneousFrame f} s.frameDenominator
  refine ⟨m, fun _ h ↦ hm h, fun x hx ↦ ?_⟩

  -- The center q of x is outside the boundary.
  let V := x.valuation.toValuation.valuationSubring
  let ι := (algebraMap s.A K).codRestrict V (fun a ↦ x.map_nonpos a.prop)
  let q := (IsLocalRing.maximalIdeal V).comap ι
  have mem (a : s.A) : a ∉ q ↔ x.valuation a = 0 := by
    rw [show a ∈ q ↔ x.valuation a < 0 from Valuation.mem_maximalIdeal_iff K _ (a := ι a)]
    rw [not_lt, ← (x.map_nonpos a.prop).ge_iff_eq]
  obtain ⟨z, hz, he⟩ := x.exists_eq_neg_depth
  have hv : x.valuation z = 0 := by
    rw [x.valuation.eq_value (s.mark_ne_zero hz), he, hx, neg_zero, WithBot.coe_zero]
  obtain ⟨f, hf, hd⟩ := cov q (s.frame_at q ⟨z, s.mark_mem hz⟩ hz ((mem _).mpr hv))
  refine ⟨f, hf, ?_⟩
  have : x.valuation f.denominator = 0 := (mem _).mp hd
  rw [s.tilt_apply, (hm hf).2.1.lead_eq, this, add_zero]

end MarkedAlgebra

end OAI.AlgebraicGeometry.Resolution.Graded
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.FrameCover


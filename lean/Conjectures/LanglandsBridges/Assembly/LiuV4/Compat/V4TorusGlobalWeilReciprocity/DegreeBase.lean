-- Adapted from the community proof Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.DegreeBase in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 0df3bb9a284d60096a5c01cb2be1f33fdcec6ba2.
-- Import paths point to the compatible assembly copies. Liuxiv is named LB4Liuxiv to keep the two degree constructions distinct.
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.NumberTheory.FunctionField
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.Topology.Algebra.Valued.WithVal
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.ValuativeRel.Completion
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Finite.Valuation
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Algebra.RestrictedProduct.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units

-- Adapted from Conjectures.Liuxiv.GlobalFunctionField
section
namespace LB4Liuxiv

variable (k F : Type*) [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

/-- A finite extension of `k(t)` with finite full constant field `k`. -/
def IsGlobalFunctionField : Prop :=
  Finite k ∧ IsScalarTower k (RatFunc k) F ∧ FunctionField k F ∧
    ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x

/-- The elements algebraic over `k` are precisely the images of constants. -/
theorem constants_eq_range (h : IsGlobalFunctionField k F) :
    {x : F | IsAlgebraic k x} = Set.range (algebraMap k F) := by
  ext x
  constructor
  · exact h.2.2.2 x
  · rintro ⟨a, rfl⟩
    exact isAlgebraic_algebraMap a

/-- The chosen parameter remains transcendental in `F`. -/
theorem parameter_transcendental (h : IsGlobalFunctionField k F) :
    Transcendental k (algebraMap (RatFunc k) F RatFunc.X) := by
  have hTower : IsScalarTower k (RatFunc k) F := h.2.1
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).2
    RatFunc.transcendental_X

/-- The rational function field over a finite field has that field as its full constants. -/
theorem ratFunc_isGlobalFunctionField (h : Finite k) :
    IsGlobalFunctionField k (RatFunc k) := by
  refine ⟨h, inferInstance, inferInstance, ?_⟩
  intro x hx
  by_contra hn
  apply x.transcendental_of_ne_C _ hx
  rintro ⟨c, rfl⟩
  exact hn ⟨c, rfl⟩

end LB4Liuxiv
end

-- Adapted from Conjectures.Liuxiv.GlobalFunctionFieldPlace
section
noncomputable section

namespace LB4Liuxiv

/-- A nontrivial place of `F` trivial on `k`, represented by its valuation subring. -/
structure GlobalFunctionFieldPlace (k F : Type*) [Field k] [Field F] [Algebra k F] where
  valSubring : ValuationSubring F
  ne_top : valSubring ≠ ⊤
  isTrivialOn : valSubring.valuation.IsTrivialOn k

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace GlobalFunctionFieldPlace

variable (v : GlobalFunctionFieldPlace k F)

instance instIsTrivialOn : v.valSubring.valuation.IsTrivialOn k := v.isTrivialOn

/-- The local ring inside the function field, before completion. -/
abbrev ringOfIntegers := v.valSubring

/-- The residue field of the local ring. -/
abbrev residueField := IsLocalRing.ResidueField v.valSubring

/-- Degree of a closed place over the full constant field. -/
def degree : ℕ := Module.finrank k v.residueField

end GlobalFunctionFieldPlace

open Polynomial IntermediateField Module
open scoped IntermediateField.algebraAdjoinAdjoin

/-- Reduction of a polynomial relation kills all its constant coefficients.
Dividing the relation by the nonzero parameter gives the same assertion at
each successive coefficient. -/
private theorem relation_coeff_zero {R : Type*} [CommRing R] [IsDomain R] [Algebra k R]
    {I : Ideal R} {t : R} (ht : t ∈ I) (ht0 : t ≠ 0)
    {ι : Type*} {x : ι → R} (hx : LinearIndependent k (fun i => Ideal.Quotient.mkₐ k I (x i)))
    (s : Finset ι) (p : ι → k[X]) (hp : ∑ i ∈ s, aeval t (p i) * x i = 0)
    (n : ℕ) (j : ι) (hj : j ∈ s) : (p j).coeff n = 0 := by
  have constant (q : ι → k[X]) (hq : ∑ i ∈ s, aeval t (q i) * x i = 0) :
      ∀ i ∈ s, (q i).coeff 0 = 0 := by
    let f := Ideal.Quotient.mkₐ k I
    have hft : f t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
    have hred (a : k[X]) : f (aeval t a) = algebraMap k (R ⧸ I) (a.coeff 0) := by
      have h := congrArg (fun b => f (aeval t b)) (X_mul_divX_add a)
      simpa only [map_add, map_mul, aeval_X, aeval_C, hft, zero_mul, zero_add,
        AlgHom.commutes] using h.symm
    apply linearIndependent_iff'.mp hx s (fun i => (q i).coeff 0)
    simpa only [map_sum, map_mul, hred, map_zero, Algebra.smul_def] using congrArg f hq
  induction n generalizing p with
  | zero => exact constant p hp j hj
  | succ n ih =>
    rw [← coeff_divX]
    apply ih (fun i => (p i).divX)
    apply mul_left_cancel₀ ht0
    rw [mul_zero, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hp
    have he : X * (p i).divX = p i := by
      simpa only [constant p hp i hi, map_zero, add_zero] using X_mul_divX_add (p i)
    rw [← mul_assoc]
    exact congrArg (· * x i) (by simpa only [map_mul, aeval_X] using congrArg (aeval t) he)

/-- A family independent modulo `I` lifts to an independent family over `k(t)`.
Here `t` may be any nonzero member of `I`. -/
private theorem independent_lifts (v : GlobalFunctionFieldPlace k F)
    {I : Ideal v.valSubring} {t : v.valSubring} (ht : t ∈ I) (ht0 : t ≠ 0)
    {ι : Type*} {x : ι → v.valSubring}
    (hx : LinearIndependent k (fun i => Ideal.Quotient.mkₐ k I (x i))) :
    LinearIndependent k⟮(t : F)⟯ (fun i => (x i : F)) := by
  apply (LinearIndependent.iff_fractionRing (Algebra.adjoin k {(t : F)}) k⟮(t : F)⟯).mp
  rw [linearIndependent_iff']
  intro s g hg j hj
  have hex (i : ι) : ∃ p : k[X], aeval (t : F) p = (g i : F) := by
    have h : (g i : F) ∈ (aeval (R := k) (t : F)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact (g i).property
    exact h
  choose p hp using hex
  have hrel : ∑ i ∈ s, aeval t (p i) * x i = 0 := by
    apply (IsFractionRing.injective v.valSubring F)
    rw [map_zero, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hg
    rw [map_mul, ← aeval_algebraMap_apply, ValuationSubring.algebraMap_apply, hp]
    rfl
  have hzero : p j = 0 := by
    ext n
    exact (relation_coeff_zero ht ht0 hx s p hrel n j hj).trans (coeff_zero n).symm
  apply Subtype.ext
  rw [← hp, hzero, map_zero]
  rfl

/-- The residue dimension bound also holds for nonmaximal ideals. -/
private theorem quotient_bound (v : GlobalFunctionFieldPlace k F)
    {I : Ideal v.valSubring} {t : v.valSubring} (ht : t ∈ I) (ht0 : t ≠ 0)
    [FiniteDimensional k⟮(t : F)⟯ F] :
    FiniteDimensional k (v.valSubring ⧸ I) ∧
      finrank k (v.valSubring ⧸ I) ≤ finrank k⟮(t : F)⟯ F := by
  let b := Basis.ofVectorSpace k (v.valSubring ⧸ I)
  choose x hx using fun i => Ideal.Quotient.mkₐ_surjective k I (b i)
  have hlin : LinearIndependent k (fun i => Ideal.Quotient.mkₐ k I (x i)) := by
    simp_rw [hx]
    exact b.linearIndependent
  have h := independent_lifts v ht ht0 hlin
  have := h.finite
  let := Fintype.ofFinite (Basis.ofVectorSpaceIndex k (v.valSubring ⧸ I))
  exact ⟨b.finiteDimensional_of_finite, (finrank_eq_card_basis b).trans_le
    h.fintype_card_le_finrank⟩

private theorem maximalIdeal_ne_bot (v : GlobalFunctionFieldPlace k F) :
    IsLocalRing.maximalIdeal v.valSubring ≠ ⊥ := by
  have hn : v.valSubring.valuation.IsNontrivial :=
    not_not.mp (v.valSubring.eq_top_iff.not.mp v.ne_top)
  obtain ⟨x, hx, hxv⟩ := Valuation.isNontrivial_iff_exists_lt_one _ |>.mp hn
  let t : v.valSubring := ⟨x, v.valSubring.mem_of_valuation_le_one x hxv.le⟩
  have ht := (v.valSubring.valuation_lt_one_iff t).mpr hxv
  intro he
  rw [he, Submodule.mem_bot] at ht
  exact hx (congrArg Subtype.val ht)

section FunctionField

variable [Algebra (RatFunc k) F] (v : GlobalFunctionFieldPlace k F)

/-- All elements algebraic over the constants belong to the local ring. -/
theorem isAlgebraic_mem_valSubring (h : IsGlobalFunctionField k F) (x : F)
    (hx : IsAlgebraic k x) : x ∈ v.valSubring := by
  obtain ⟨a, rfl⟩ := h.2.2.2 x hx
  exact v.valSubring.algebraMap_mem_of_isTrivialOn a

/-- Every nonzero proper ideal contains a transcendental parameter. -/
private theorem quotient_finiteDimensional (h : IsGlobalFunctionField k F)
    {I : Ideal v.valSubring} (hI : I ≠ ⊥) (hproper : I ≠ ⊤) :
    FiniteDimensional k (v.valSubring ⧸ I) := by
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hlt := (v.valSubring.valuation_lt_one_iff t).mp (IsLocalRing.le_maximalIdeal hproper ht)
  have hne : (t : F) ≠ 0 := fun he => ht0 (Subtype.ext he)
  have htr := Valuation.transcendental_of_ne_one k (t : F) hne hlt.ne
  have : FunctionField k F := h.2.2.1
  have : IsScalarTower k (RatFunc k) F := h.2.1
  have := FunctionField.finiteDimensional_of_adjoin_transcendental htr
  exact (quotient_bound v ht ht0).1

/-- Finiteness of the constants makes every nonzero quotient finite.
The valuation ring is therefore Noetherian, hence a local PID. -/
theorem isDiscreteValuationRing (h : IsGlobalFunctionField k F) :
    IsDiscreteValuationRing v.valSubring := by
  have : Finite k := h.1
  have : Ring.HasFiniteQuotients v.valSubring := by
    constructor
    intro I hI
    by_cases htop : I = ⊤
    · subst I
      infer_instance
    have := quotient_finiteDimensional v h hI htop
    exact Module.finite_of_finite k
  exact ⟨maximalIdeal_ne_bot v⟩

/-- The residue field is finite-dimensional over the full constant field. -/
theorem finiteDimensional_residueField (h : IsGlobalFunctionField k F) :
    FiniteDimensional k v.residueField :=
  quotient_finiteDimensional v h (maximalIdeal_ne_bot v) (IsLocalRing.maximalIdeal.isMaximal _).ne_top

/-- The degree of a closed place is positive. -/
theorem degree_pos (h : IsGlobalFunctionField k F) : 0 < v.degree := by
  have := finiteDimensional_residueField v h
  exact Module.finrank_pos

end FunctionField

/-- The place at infinity, over an arbitrary constant field. -/
def ratFuncInftyPlace (k : Type*) [Field k] : GlobalFunctionFieldPlace k (RatFunc k) := by
  classical
  exact {
    valSubring := (RatFunc.inftyValuation k).valuationSubring
    ne_top := by
      rw [Ne, Valuation.valuationSubring_eq_top_iff, not_not]
      infer_instance
    isTrivialOn := by infer_instance }

/-- At infinity the parameter `X⁻¹` already generates the rational function field.
The quotient bound thus gives degree one without assuming that `k` is finite. -/
theorem ratFuncInftyPlace_degree (k : Type*) [Field k] : (ratFuncInftyPlace k).degree = 1 := by
  classical
  let v := ratFuncInftyPlace k
  let y := (RatFunc.X : RatFunc k)⁻¹
  have hy : v.valSubring.valuation y < 1 := by
    apply (RatFunc.inftyValuation k).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.mp
    rw [show y = 1 / RatFunc.X from (one_div _).symm, RatFunc.inftyValuation.X_inv]
    simp
  let t : v.valSubring := ⟨y, v.valSubring.mem_of_valuation_le_one y hy.le⟩
  have ht := (v.valSubring.valuation_lt_one_iff t).mpr hy
  have ht0 : t ≠ 0 := fun e => inv_ne_zero RatFunc.X_ne_zero (congrArg Subtype.val e)
  have hgen : k⟮(t : RatFunc k)⟯ = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X, adjoin_simple_le_iff]
    simpa only [t, y, inv_inv] using inv_mem (mem_adjoin_simple_self k (t : RatFunc k))
  have hf : finrank k⟮(t : RatFunc k)⟯ (RatFunc k) = 1 :=
    IntermediateField.finrank_eq_one_iff_eq_top.mpr hgen
  have := Module.finite_of_finrank_pos (show 0 < finrank k⟮(t : RatFunc k)⟯ (RatFunc k) by
    rw [hf]
    exact Nat.zero_lt_one)
  obtain ⟨hd, hle⟩ := quotient_bound v ht ht0
  have : FiniteDimensional k v.residueField := hd
  exact le_antisymm (hle.trans_eq hf) (Nat.succ_le_of_lt (Module.finrank_pos (R := k)
    (M := v.residueField)))

end LB4Liuxiv

end
end

-- Adapted from Conjectures.Liuxiv.UnitAtAlmostAllPlaces
section
noncomputable section
namespace LB4Liuxiv

open Polynomial IntermediateField Module
open scoped IntermediateField.algebraAdjoinAdjoin NNReal

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem GlobalFunctionFieldPlace.ext_valSubring {v w : GlobalFunctionFieldPlace k F}
    (h : v.valSubring = w.valSubring) : v = w := by
  cases v
  cases w
  cases h
  rfl

theorem valuation_algebraMap_eq_one (v : GlobalFunctionFieldPlace k F) (a : k) (ha : a ≠ 0) :
    v.valSubring.valuation (algebraMap k F a) = 1 :=
  Valuation.IsTrivialOn.eq_one a ha

private theorem abs_le_one_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) [v.RankLeOne] (a : F) : v.absoluteValue a ≤ 1 ↔ v a ≤ 1 := by
  simpa [Valuation.absoluteValue_apply, Valuation.norm_def] using
    (Valuation.RankLeOne.strictMono' (v := v)).le_iff_le (a := v.restrict a) (b := 1)

private theorem abs_lt_one_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) [v.RankLeOne] (a : F) : v.absoluteValue a < 1 ↔ v a < 1 := by
  simpa [Valuation.absoluteValue_apply, Valuation.norm_def] using
    (Valuation.RankLeOne.strictMono' (v := v)).lt_iff_lt (a := v.restrict a) (b := 1)

variable {ι : Type*} {P : ι → GlobalFunctionFieldPlace k F}

/-- Weak approximation used only for a finite list of distinct places. -/
private theorem separate_places [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
    [Finite ι] (hP : Function.Injective P) (i : ι) :
    ∃ u : F, (P i).valSubring.valuation u = 1 ∧
      ∀ j ≠ i, (P j).valSubring.valuation u < 1 := by
  have hd (j : ι) : IsDiscreteValuationRing (P j).valSubring :=
    isDiscreteValuationRing (P j) h
  let rank (j : ι) : (P j).valSubring.valuation.RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (show (1 : ℝ≥0) < 2 from one_lt_two)
  let A (j : ι) := (P j).valSubring.valuation.absoluteValue
  have le (j : ι) (a : F) : A j a ≤ 1 ↔ a ∈ (P j).valSubring :=
    (abs_le_one_iff _ a).trans ((P j).valSubring.valuation_le_one_iff a)
  have hn (j : ι) : (A j).IsNontrivial := by
    by_contra hc
    apply (P j).ne_top
    apply top_unique
    intro a _
    by_cases ha : a = 0
    · exact ha ▸ (P j).valSubring.zero_mem
    have he : A j a = 1 := by_contra fun hh => hc ⟨a, ha, hh⟩
    exact (le j a).mp he.le
  have hp : Pairwise fun i j => ¬(A i).IsEquiv (A j) := by
    intro a b hab he
    apply hab
    apply hP
    apply GlobalFunctionFieldPlace.ext_valSubring
    ext x
    rw [← le a, ← le b]
    exact he.le_one_iff
  obtain ⟨z, hz, hrest⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv hn hp i
  refine ⟨z / (z + 1), ?_, ?_⟩
  · let v := (P i).valSubring.valuation
    have hzi : 1 < v z := lt_of_not_ge fun hle => hz.not_ge ((abs_le_one_iff v z).2 hle)
    change v (z / (z + 1)) = 1
    rw [map_div₀, v.map_add_eq_of_lt_left (by rwa [map_one]), div_self (zero_lt_one.trans hzi).ne']
  · intro j hj
    let v := (P j).valSubring.valuation
    have hzj : v z < 1 := (abs_lt_one_iff v z).1 (hrest j hj)
    change v (z / (z + 1)) < 1
    rw [map_div₀, v.map_add_eq_of_lt_right (by rwa [map_one]), map_one, div_one]
    exact hzj

/-- At a pole, the evaluation of a nonzero polynomial has size determined
by its degree. For a coefficient of largest degree, its own place then
separates that summand from every other summand of the relation. -/
private theorem independent_at_poles {t : F} (ht : ∀ i, 1 < (P i).valSubring.valuation t)
    (u : ι → F) (hu : ∀ i, (P i).valSubring.valuation (u i) = 1)
    (hu' : ∀ i j, j ≠ i → (P j).valSubring.valuation (u i) < 1) :
    LinearIndependent k⟮t⟯ u := by
  classical
  apply (LinearIndependent.iff_fractionRing (Algebra.adjoin k {t}) k⟮t⟯).mp
  rw [linearIndependent_iff']
  intro s g hg l hl
  have hex (i : ι) : ∃ p : k[X], aeval t p = (g i : F) := by
    have hm : (g i : F) ∈ (aeval (R := k) t).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact (g i).property
    exact hm
  choose p hp using hex
  by_contra hn
  let a := s.filter fun i => p i ≠ 0
  have ha : a.Nonempty := by
    refine ⟨l, Finset.mem_filter.mpr ⟨hl, fun h => hn ?_⟩⟩
    apply Subtype.ext
    rw [← hp, h, map_zero]
    rfl
  obtain ⟨j, hj, hmax⟩ := a.exists_max_image (fun i => (p i).natDegree) ha
  obtain ⟨hjs, hpj⟩ := Finset.mem_filter.mp hj
  let v := (P j).valSubring.valuation
  have he (i : ι) (hi : p i ≠ 0) : v (g i • u i) = v t ^ (p i).natDegree * v (u i) := by
    change v ((g i : F) * u i) = _
    rw [map_mul, ← hp,
      valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X t (ht j) hi]
  have hjv : v (g j • u j) = v t ^ (p j).natDegree := by
    rw [he j hpj, show v (u j) = 1 from hu j, mul_one]
  have hvt : 0 < v t := zero_lt_one.trans (ht j)
  have hsum : v (∑ i ∈ s, g i • u i) = v (g j • u j) := by
    apply v.map_sum_eq_of_lt hjs
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hi
    rw [hjv]
    by_cases hpi : p i = 0
    · change v ((g i : F) * u i) < _
      rw [← hp, hpi, map_zero, zero_mul, map_zero]
      exact pow_pos hvt _
    rw [he i hpi]
    have hd := hmax i (Finset.mem_filter.mpr ⟨hi.1, hpi⟩)
    exact lt_of_lt_of_le ((mul_lt_mul_of_pos_left (hu' i j (Ne.symm hi.2))
      (pow_pos hvt (p i).natDegree)).trans_eq (mul_one _))
      (pow_le_pow_right₀ (ht j).le hd)
  rw [hg, map_zero, hjv] at hsum
  exact (pow_pos hvt (p j).natDegree).ne hsum

variable [Algebra (RatFunc k) F]

/-- Any finite list of distinct poles of a nonzero function has length at most
the degree of F over the subfield generated by the function. -/
theorem card_poles_le_finrank (h : IsGlobalFunctionField k F) (t : F) (ht : t ≠ 0)
    (s : Finset (GlobalFunctionFieldPlace k F))
    (hs : ∀ v ∈ s, 1 < v.valSubring.valuation t) :
    s.card ≤ finrank k⟮t⟯ F := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  have htr := Valuation.transcendental_of_ne_one k t ht (hs v hv).ne'
  have : FunctionField k F := h.2.2.1
  have : IsScalarTower k (RatFunc k) F := h.2.1
  have := FunctionField.finiteDimensional_of_adjoin_transcendental htr
  let P : ↥s → GlobalFunctionFieldPlace k F := Subtype.val
  choose u hu hu' using separate_places h (P := P) Subtype.val_injective
  have hind := independent_at_poles (P := P) (t := t) (fun i => hs i.val i.property) u hu hu'
  simpa only [Fintype.card_coe] using hind.fintype_card_le_finrank

private theorem finite_poles (h : IsGlobalFunctionField k F) (t : F) (ht : t ≠ 0) :
    {v : GlobalFunctionFieldPlace k F | 1 < v.valSubring.valuation t}.Finite := by
  by_contra hn
  obtain ⟨s, hs, he⟩ := Set.Infinite.exists_subset_card_eq hn (finrank k⟮t⟯ F + 1)
  have hle := card_poles_le_finrank h t ht s fun v hv => hs hv
  rw [he] at hle
  exact Nat.not_succ_le_self _ hle

/-- A nonzero element is a unit at all but finitely many places. -/
theorem finite_valuation_ne_one (h : IsGlobalFunctionField k F) (x : F) (hx : x ≠ 0) :
    {v : GlobalFunctionFieldPlace k F | v.valSubring.valuation x ≠ 1}.Finite := by
  apply ((finite_poles h x hx).union (finite_poles h x⁻¹ (inv_ne_zero hx))).subset
  intro v hv
  rcases lt_or_gt_of_ne hv with hl | hg
  · exact Or.inr ((v.valSubring.valuation.val_lt_one_iff hx).mp hl)
  · exact Or.inl hg

/-- Only finitely many places fail to contain the given element. -/
theorem finite_not_mem_valSubring (h : IsGlobalFunctionField k F) (x : F) (hx : x ≠ 0) :
    {v : GlobalFunctionFieldPlace k F | x ∉ v.valSubring}.Finite := by
  apply (finite_poles h x hx).subset
  intro v hv
  exact lt_of_not_ge fun hle => hv (v.valSubring.mem_of_valuation_le_one x hle)

/-- The exceptional set need not be empty. -/
theorem ratFuncInftyPlace_valuation_X_ne_one (k : Type*) [Field k] :
    (ratFuncInftyPlace k).valSubring.valuation (RatFunc.X : RatFunc k) ≠ 1 := by
  classical
  apply ne_of_gt
  apply (RatFunc.inftyValuation k).isEquiv_valuation_valuationSubring.one_lt_iff_one_lt.mp
  rw [RatFunc.inftyValuation.X]
  simp

end LB4Liuxiv

end
end

-- Adapted from Conjectures.Liuxiv.FunctionFieldLocalFields
section
noncomputable section
namespace LB4Liuxiv.GlobalFunctionFieldPlace

open UniformSpace IsLocalRing
open scoped Valued NNReal

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (p : GlobalFunctionFieldPlace k F)

abbrev localField := p.valSubring.valuation.Completion
abbrev localIntegers := 𝒪[p.localField]
abbrev localResidueField := 𝓀[p.localField]

/-- The diagonal coordinate, first retyping the field and then completing. -/
def toLocal : F →+* p.localField :=
  Completion.coeRingHom.comp (WithVal.equiv p.valSubring.valuation).symm.toRingHom

instance algebraLocalField : Algebra F p.localField := p.toLocal.toAlgebra

theorem toLocal_apply (x : F) : p.toLocal x = algebraMap F p.localField x := rfl

theorem algebraMap_injective : Function.Injective (algebraMap F p.localField) :=
  (algebraMap F p.localField).injective

theorem algebraMap_denseRange : DenseRange (algebraMap F p.localField) := by
  intro y
  apply closure_mono _ (Completion.denseRange_coe (α := WithVal p.valSubring.valuation) y)
  rintro _ ⟨x, rfl⟩
  exact ⟨WithVal.ofVal x, rfl⟩

@[simp] theorem valuation_algebraMap (x : F) :
    Valued.v (algebraMap F p.localField x) = p.valSubring.valuation x :=
  Valued.valuedCompletion_apply (WithVal.toVal p.valSubring.valuation x)

theorem localField_complete : CompleteSpace p.localField := inferInstance

theorem mem_localIntegers_iff (x : F) :
    algebraMap F p.localField x ∈ p.localIntegers ↔ x ∈ p.valSubring := by
  change Valued.v (algebraMap F p.localField x) ≤ 1 ↔ _
  rw [valuation_algebraMap, p.valSubring.valuation_le_one_iff]

def integerMap : p.valSubring →+* p.localIntegers :=
  ((algebraMap F p.localField).comp p.valSubring.subtype).codRestrict p.localIntegers
    fun x => (p.mem_localIntegers_iff x).2 x.property

@[simp] theorem coe_integerMap (x : p.valSubring) :
    (p.integerMap x : p.localField) = algebraMap F p.localField (x : F) := rfl

instance algebraLocalIntegers : Algebra k p.localIntegers :=
  (p.integerMap.comp (algebraMap k p.valSubring)).toAlgebra

def integerAlgHom : p.valSubring →ₐ[k] p.localIntegers where
  __ := p.integerMap
  commutes' _ := rfl

@[simp] theorem coe_integerAlgHom (x : p.valSubring) :
    (p.integerAlgHom x : p.localField) = algebraMap F p.localField (x : F) := rfl

instance integerAlgHom_local : IsLocalHom p.integerAlgHom := by
  constructor
  intro x hx
  by_contra hn
  have hv : p.valSubring.valuation (x : F) < 1 :=
    (p.valSubring.valuation_lt_one_iff x).1 hn
  apply (Valuation.Integer.not_isUnit_iff_valuation_lt_one).2 _ hx
  rw [coe_integerAlgHom, valuation_algebraMap]
  exact hv

def residueHom : p.residueField →ₐ[k] p.localResidueField :=
  ResidueField.mapAlgHom p.integerAlgHom

@[simp] theorem residueHom_residue (x : p.valSubring) :
    p.residueHom (residue p.valSubring x) = residue p.localIntegers (p.integerAlgHom x) := rfl

theorem localIntegers_open : IsOpen (p.localIntegers : Set p.localField) :=
  Valued.isOpen_integer p.localField

private theorem approximation (x : p.localField) :
    ∃ a : F, Valued.v (algebraMap F p.localField a - x) < 1 := by
  have ho : IsOpen {z : p.localField | Valued.v (z - x) < 1} := by
    simpa only [Set.preimage_ofPred_eq, Pi.sub_apply, id_eq, Valuation.restrict_lt_one_iff] using
      (Valued.isOpen_ball p.localField 1).preimage (continuous_id.sub (continuous_const (y := x)))
  exact p.algebraMap_denseRange.exists_mem_open ho ⟨x, by simp⟩

theorem residueHom_surjective : Function.Surjective p.residueHom := by
  intro y
  obtain ⟨x, rfl⟩ := residue_surjective y
  obtain ⟨a, ha⟩ := p.approximation (x : p.localField)
  have hmem : algebraMap F p.localField a ∈ p.localIntegers := by
    have hh : algebraMap F p.localField a - (x : p.localField) ∈ p.localIntegers := ha.le
    simpa only [sub_add_cancel] using p.localIntegers.add_mem hh x.property
  let b : p.valSubring := ⟨a, (p.mem_localIntegers_iff a).1 hmem⟩
  refine ⟨residue p.valSubring b, ?_⟩
  have hm : p.integerAlgHom b - x ∈ maximalIdeal p.localIntegers :=
    (Valuation.mem_maximalIdeal_iff p.localField Valued.v).2 ha
  exact Ideal.Quotient.eq.mpr hm

/-- Reduction identifies the residue fields over the original constants. -/
def localResidueEquiv : p.localResidueField ≃ₐ[k] p.residueField :=
  (AlgEquiv.ofBijective p.residueHom ⟨p.residueHom.injective, p.residueHom_surjective⟩).symm

@[simp] theorem localResidueEquiv_residue (x : p.valSubring) :
    p.localResidueEquiv (residue p.localIntegers (p.integerAlgHom x)) = residue p.valSubring x :=
  p.localResidueEquiv.apply_symm_apply (residue p.valSubring x)

theorem localResidueField_finrank : Module.finrank k p.localResidueField = p.degree :=
  p.localResidueEquiv.toLinearEquiv.finrank_eq

theorem localValuation_surjective :
    Function.Surjective (Valued.v : p.localField → p.valSubring.ValueGroup) := by
  intro γ
  obtain ⟨a, rfl⟩ := p.valSubring.valuation_surjective γ
  exact ⟨algebraMap F p.localField a, p.valuation_algebraMap a⟩

open WithZeroTopology in
/-- The two constructions of the completed valuation agree by density. -/
theorem localValuation_eq_extension :
    (Valued.v : Valuation p.localField p.valSubring.ValueGroup) =
      (WithVal.valuation p.valSubring.valuation).extension := by
  let w := WithVal.valuation p.valSubring.valuation
  have hs : Function.Surjective w.extension := by
    apply (Valuation.extension_surjective_iff w).2
    intro γ
    obtain ⟨a, rfl⟩ := p.valSubring.valuation_surjective γ
    exact ⟨WithVal.toVal p.valSubring.valuation a, rfl⟩
  have hc := Valued.continuous_valuation_of_surjective p.localValuation_surjective
  have hc' := IsValuativeTopology.continuous_valuation_of_surjective w.extension hs
  apply Valuation.ext
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq hc hc'
  | ih a => exact (Valued.valuedCompletion_apply a).trans (w.extension_apply_coe a).symm

theorem localValuation_compatible :
    (Valued.v : Valuation p.localField p.valSubring.ValueGroup).Compatible := by
  rw [p.localValuation_eq_extension]
  infer_instance

private theorem valueGroup_top {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (hv : Function.Surjective v) : v.valueGroup = ⊤ := by
  apply top_unique
  intro g _
  exact MonoidWithZeroHom.mem_valueGroup _ (hv g.val)

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
include h

theorem localValuation_discrete :
    (Valued.v : Valuation p.localField p.valSubring.ValueGroup).IsRankOneDiscrete := by
  have := isDiscreteValuationRing p h
  obtain ⟨g, hg, hlt⟩ :=
    Valuation.IsRankOneDiscrete.exists_generator_lt_one p.valSubring.valuation
  rw [valueGroup_top _ p.valSubring.valuation_surjective] at hg
  exact ⟨g, hg.trans (valueGroup_top _ p.localValuation_surjective).symm, hlt⟩

theorem localIntegers_dvr : IsDiscreteValuationRing p.localIntegers := by
  have := p.localValuation_discrete h
  exact (Valued.v : Valuation p.localField
    p.valSubring.ValueGroup).valuationSubring_isDiscreteValuationRing

theorem localResidueField_finite : Finite p.localResidueField := by
  have : Finite k := h.1
  have := finiteDimensional_residueField p h
  have : Finite p.residueField := Module.finite_of_finite k
  exact Finite.of_injective p.localResidueEquiv p.localResidueEquiv.injective

/-- Completion preserves the residue cardinality qᵥ = q ^ dᵥ. -/
theorem localResidueField_card :
    Nat.card p.localResidueField = Nat.card k ^ p.degree := by
  have : Finite k := h.1
  have := finiteDimensional_residueField p h
  rw [Nat.card_congr p.localResidueEquiv.toEquiv]
  exact Module.natCard_eq_pow_finrank (K := k)

theorem localValuation_nontrivial :
    (Valued.v : Valuation p.localField p.valSubring.ValueGroup).IsNontrivial := by
  have := p.localIntegers_dvr h
  exact (Valuation.isNontrivial_iff_not_a_field _).2
    (IsDiscreteValuationRing.not_a_field p.localIntegers)

open Valued.integer in
theorem localIntegers_compactSpace : CompactSpace p.localIntegers := by
  have := p.localValuation_discrete h
  let : (Valued.v : Valuation p.localField p.valSubring.ValueGroup).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (show (1 : ℝ≥0) < 2 from one_lt_two)
  have hc : CompleteSpace p.localIntegers :=
    (Valued.isClosed_integer p.localField).isComplete.completeSpace_coe
  exact compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mpr
    ⟨hc, p.localIntegers_dvr h, p.localResidueField_finite h⟩

theorem localIntegers_compact : IsCompact (p.localIntegers : Set p.localField) :=
  isCompact_iff_compactSpace.mpr (p.localIntegers_compactSpace h)

theorem localField_isNonarchimedeanLocalField : IsNonarchimedeanLocalField p.localField := by
  have : LocallyCompactSpace p.localField :=
    (p.localIntegers_compact h).locallyCompactSpace_of_mem_nhds_of_addGroup
      (p.localIntegers_open.mem_nhds p.localIntegers.zero_mem)
  have := p.localValuation_compatible
  have : ValuativeRel.IsNontrivial p.localField :=
    (ValuativeRel.isNontrivial_iff_isNontrivial (Valued.v : Valuation p.localField
      p.valSubring.ValueGroup)).2 (p.localValuation_nontrivial h)
  exact IsNonarchimedeanLocalField.mk

theorem exists_uniformizer : ∃ ϖ : p.localIntegers,
    Irreducible ϖ ∧ IsLocalRing.maximalIdeal p.localIntegers = Ideal.span {ϖ} := by
  have := p.localIntegers_dvr h
  obtain ⟨x, hx⟩ := IsDiscreteValuationRing.exists_irreducible p.localIntegers
  exact ⟨x, hx, hx.maximalIdeal_eq⟩

end LB4Liuxiv.GlobalFunctionFieldPlace

namespace LB4Liuxiv

/-- The completion at infinity is a local field with residue degree one. -/
theorem ratFuncInftyPlace_local (k : Type*) [Field k] [Finite k] :
    IsNonarchimedeanLocalField (ratFuncInftyPlace k).localField ∧
    Finite (ratFuncInftyPlace k).localResidueField ∧
    Module.finrank k (ratFuncInftyPlace k).localResidueField = 1 ∧
    (ratFuncInftyPlace k).degree = 1 := by
  have h := ratFunc_isGlobalFunctionField k inferInstance
  exact ⟨(ratFuncInftyPlace k).localField_isNonarchimedeanLocalField h,
    (ratFuncInftyPlace k).localResidueField_finite h,
    (ratFuncInftyPlace k).localResidueField_finrank.trans (ratFuncInftyPlace_degree k),
    ratFuncInftyPlace_degree k⟩

/-- The finite chart at the height-one prime (X), over any base field. -/
def ratFuncZeroPlace (k : Type*) [Field k] : GlobalFunctionFieldPlace k (RatFunc k) := by
  classical
  let w := (Polynomial.idealX k).valuation (RatFunc k)
  have : w.IsTrivialOn k := by
    constructor
    intro a ha
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
    exact ((Polynomial.idealX k).valuation_eq_one_iff_notMem).2
      (Ideal.notMem_of_isUnit _ ((isUnit_iff_ne_zero.mpr ha).map Polynomial.C))
  exact {
    valSubring := w.valuationSubring
    ne_top := by
      rw [Ne, Valuation.valuationSubring_eq_top_iff, not_not]
      exact inferInstanceAs ((Polynomial.idealX k).valuation (RatFunc k)).IsNontrivial
    isTrivialOn := by infer_instance }

theorem ratFuncZeroPlace_valuation_X_lt_one (k : Type*) [Field k] :
    (ratFuncZeroPlace k).valSubring.valuation (RatFunc.X : RatFunc k) < 1 := by
  classical
  let w := (Polynomial.idealX k).valuation (RatFunc k)
  apply w.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.mp
  unfold w
  rw [Polynomial.valuation_X_eq_neg_one]
  simp

theorem ratFuncZeroPlace_local (k : Type*) [Field k] [Finite k] :
    IsNonarchimedeanLocalField (ratFuncZeroPlace k).localField ∧
    Finite (ratFuncZeroPlace k).localResidueField := by
  have h := ratFunc_isGlobalFunctionField k inferInstance
  exact ⟨(ratFuncZeroPlace k).localField_isNonarchimedeanLocalField h,
    (ratFuncZeroPlace k).localResidueField_finite h⟩

end LB4Liuxiv

end
end

-- Adapted from Conjectures.Liuxiv.FunctionFieldWeakApproximation
section
noncomputable section
namespace LB4Liuxiv.FunctionFieldWeakApproximation

open scoped NNReal
open UniformSpace
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem continuous_toVal {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) [hv : v.RankOne] :
    Continuous (fun x : WithAbs v.absoluteValue => WithVal.toVal v (WithAbs.equiv _ x)) := by
  let : Valued F Γ := Valued.mk' v
  let := Valued.toNormedField F Γ
  have hc : Isometry (WithAbs.equiv v.absoluteValue) := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    rfl
  have hu := Valuation.IsEquiv.uniformContinuous_equiv_symm
    (hval := Valued.mk' v) rfl (show v.IsEquiv v from fun _ _ => Iff.rfl)
  exact hu.continuous.comp hc.continuous

variable {ι : Type*} (P : ι → GlobalFunctionFieldPlace k F)
variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)

def realValue (v : GlobalFunctionFieldPlace k F) : AbsoluteValue F ℝ :=
  let : IsDiscreteValuationRing v.valSubring := isDiscreteValuationRing v h
  let : v.valSubring.valuation.RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (show (1 : ℝ≥0) < 2 from one_lt_two)
  v.valSubring.valuation.absoluteValue

theorem continuous_toLocal (v : GlobalFunctionFieldPlace k F) :
    Continuous (fun a : WithAbs (realValue h v) =>
      algebraMap F v.localField (WithAbs.equiv _ a)) := by
  let : IsDiscreteValuationRing v.valSubring := isDiscreteValuationRing v h
  let : v.valSubring.valuation.RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (show (1 : ℝ≥0) < 2 from one_lt_two)
  exact (Completion.continuous_coe _).comp (continuous_toVal v.valSubring.valuation)


theorem realValue_le_one_iff (v : GlobalFunctionFieldPlace k F) (a : F) :
    realValue h v a ≤ 1 ↔ a ∈ v.valSubring := by
  let : IsDiscreteValuationRing v.valSubring := isDiscreteValuationRing v h
  let : v.valSubring.valuation.RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (show (1 : ℝ≥0) < 2 from one_lt_two)
  rw [← v.valSubring.valuation_le_one_iff]
  change v.valSubring.valuation.absoluteValue a ≤ 1 ↔ _
  simpa [Valuation.absoluteValue_apply, Valuation.norm_def] using
    (Valuation.RankLeOne.strictMono' (v := v.valSubring.valuation)).le_iff_le
      (a := v.valSubring.valuation.restrict a) (b := 1)

theorem realValue_nontrivial (v : GlobalFunctionFieldPlace k F) :
    (realValue h v).IsNontrivial := by
  by_contra hc
  apply v.ne_top
  apply top_unique
  intro a _
  by_cases ha : a = 0
  · exact ha ▸ v.valSubring.zero_mem
  have he : realValue h v a = 1 := by_contra fun hh => hc ⟨a, ha, hh⟩
  exact (realValue_le_one_iff h v a).mp he.le

theorem realValue_equiv_iff (v w : GlobalFunctionFieldPlace k F) :
    (realValue h v).IsEquiv (realValue h w) ↔ v = w := by
  constructor
  · intro he
    apply GlobalFunctionFieldPlace.ext_valSubring
    ext x
    rw [← realValue_le_one_iff h, ← realValue_le_one_iff h]
    exact he.le_one_iff
  · rintro rfl
    exact fun _ _ => Iff.rfl

include h in
/-- Density of the diagonal in the product of any finite family of
distinct completions, including the empty family. -/
theorem dense_diagonal [Finite ι] (hp : Function.Injective P) :
    DenseRange (fun x : F => fun i => algebraMap F (P i).localField x) := by
  let A := fun i => realValue h (P i)
  let f := fun i => fun a : WithAbs (A i) => algebraMap F (P i).localField (WithAbs.equiv _ a)
  have pair : Pairwise fun i j => ¬ (A i).IsEquiv (A j) :=
    fun i j hij he => hij (hp ((realValue_equiv_iff h _ _).mp he))
  have hd := AbsoluteValue.denseRange_algebraMap_pi
    (v := A) (fun i => realValue_nontrivial h (P i)) pair
  have hd' (i : ι) : DenseRange (f i) := by
    intro x
    apply closure_mono _ ((P i).algebraMap_denseRange x)
    rintro _ ⟨y, rfl⟩
    exact ⟨(WithAbs.equiv (A i)).symm y, rfl⟩
  have hc : Continuous (Pi.map f) :=
    continuous_pi (fun i => (continuous_toLocal h (P i)).comp (continuous_apply i))
  exact (DenseRange.piMap hd').comp hd hc


include h in
theorem simultaneous [Finite ι] (hp : Function.Injective P)
    (U : ∀ i, Set (P i).localField)
    (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ x : F, ∀ i, algebraMap F (P i).localField x ∈ U i := by
  choose y hy using hne
  have hu := isOpen_set_pi (i := Set.univ) (s := U) Set.finite_univ (fun i _ => ho i)
  obtain ⟨x, hx⟩ := (dense_diagonal P h hp).exists_mem_open hu ⟨y, fun i _ => hy i⟩
  exact ⟨x, fun i => hx i (Set.mem_univ i)⟩

/-- Elements of F integral at the indicated family of places. -/
def integral : Subalgebra k F where
  __ := (⨅ i, (P i).valSubring.toSubring).toSubsemiring
  algebraMap_mem' a := Subring.mem_iInf.mpr
    (fun i => (P i).valSubring.algebraMap_mem_of_isTrivialOn a)

omit [Algebra (RatFunc k) F] in
theorem mem_integral (x : F) : x ∈ integral P ↔ ∀ i, x ∈ (P i).valSubring :=
  Subring.mem_iInf (S := fun i => (P i).valSubring.toSubring)

def coord (i : ι) : integral P →ₐ[k] (P i).localIntegers :=
  (P i).integerAlgHom.comp
    { toFun := fun x => ⟨x.val, (mem_integral P _).mp x.property i⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

omit [Algebra (RatFunc k) F] in
theorem coord_apply (i : ι) (x : integral P) :
    (coord P i x : (P i).localField) = algebraMap F (P i).localField x.val := rfl

include h in
theorem simultaneous_integral [Finite ι] (hp : Function.Injective P)
    (U : ∀ i, Set (P i).localIntegers)
    (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ x : integral P, ∀ i, coord P i x ∈ U i := by
  obtain ⟨a, ha⟩ := simultaneous P h hp (fun i => Subtype.val '' U i)
    (fun i => (P i).localIntegers_open.isOpenMap_subtype_val _ (ho i))
    (fun i => (hne i).image _)
  choose b hb he using ha
  have hi : a ∈ integral P := by
    apply (mem_integral P _).mpr
    intro i
    apply ((P i).mem_localIntegers_iff a).mp
    rw [← he]
    exact (b i).property
  refine ⟨⟨a, hi⟩, fun i => ?_⟩
  have eq : coord P i ⟨a, hi⟩ = b i := Subtype.ext (he i).symm
  rw [eq]
  exact hb i


omit [Algebra (RatFunc k) F] in
theorem ideal_open (v : GlobalFunctionFieldPlace k F) (I : Ideal v.localIntegers)
    (hi : I ≠ ⊥) : IsOpen (I : Set v.localIntegers) := by
  obtain ⟨b, hb, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  have hb' : (b : v.localField) ≠ 0 := fun e => hne (Subtype.ext e)
  let m := Homeomorph.mulLeft₀ (b : v.localField) hb'
  let U : Set v.localIntegers := Subtype.val ⁻¹' (m '' (v.localIntegers : Set v.localField))
  have ho : IsOpen U :=
    (m.isOpenMap _ v.localIntegers_open).preimage continuous_subtype_val
  have hz : (0 : v.localIntegers) ∈ U := ⟨0, v.localIntegers.zero_mem, mul_zero _⟩
  apply I.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
  apply Filter.mem_of_superset (ho.mem_nhds hz)
  rintro a ⟨c, hc, he⟩
  have eq : a = b * (⟨c, hc⟩ : v.localIntegers) := Subtype.ext he.symm
  rw [eq]
  exact Ideal.mul_mem_right _ _ hb

variable (I : ∀ i, Ideal (P i).localIntegers)

def reduction : integral P →ₐ[k] (∀ i, (P i).localIntegers ⧸ I i) :=
  AlgHom.pi (fun i => (Ideal.Quotient.mkₐ k (I i)).comp (coord P i))

omit [Algebra (RatFunc k) F] in
theorem reduction_apply (x : integral P) (i : ι) :
    reduction P I x i = Ideal.Quotient.mk (I i) (coord P i x) := rfl

include h in
theorem reduction_surjective [Finite ι] (hp : Function.Injective P)
    (hi : ∀ i, I i ≠ ⊥) : Function.Surjective (reduction P I) := by
  intro y
  have hex (i : ι) : ∃ a, Ideal.Quotient.mk (I i) a = y i :=
    Ideal.Quotient.mk_surjective (y i)
  choose a ha using hex
  let U := fun i => {b : (P i).localIntegers | b - a i ∈ I i}
  have ho (i : ι) : IsOpen (U i) :=
    (ideal_open (P i) (I i) (hi i)).preimage (continuous_id.sub (continuous_const (y := a i)))
  have hn (i : ι) : (U i).Nonempty := ⟨a i, by simp [U]⟩
  obtain ⟨x, hx⟩ := simultaneous_integral P h hp U ho hn
  refine ⟨x, funext fun i => ?_⟩
  rw [reduction_apply, ← ha, Ideal.Quotient.eq]
  exact hx i


include h in
theorem simultaneous_powers [Finite ι] (hp : Function.Injective P)
    (a : ∀ i, (P i).localIntegers) (n : ι → ℕ) :
    ∃ x : integral P, ∀ i, coord P i x - a i ∈
      IsLocalRing.maximalIdeal (P i).localIntegers ^ n i := by
  let J := fun i => IsLocalRing.maximalIdeal (P i).localIntegers ^ n i
  have hj (i : ι) : J i ≠ ⊥ := by
    obtain ⟨π, hπ, he⟩ := (P i).exists_uniformizer h
    unfold J
    rw [he, Ideal.span_singleton_pow, Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ hπ.ne_zero
  obtain ⟨x, hx⟩ := reduction_surjective P h J hp hj
    (fun i => Ideal.Quotient.mk (J i) (a i))
  refine ⟨x, fun i => ?_⟩
  exact Ideal.Quotient.eq.mp (congrFun hx i)

include h in
theorem simultaneous_residues [Finite ι] (hp : Function.Injective P)
    (a : ∀ i, (P i).localResidueField) :
    ∃ x : integral P, ∀ i, IsLocalRing.residue (P i).localIntegers (coord P i x) = a i := by
  choose u hu using fun i => IsLocalRing.residue_surjective (a i)
  obtain ⟨x, hx⟩ := simultaneous_powers P h hp u (fun _ => 1)
  refine ⟨x, fun i => ?_⟩
  have e := hx i
  rw [pow_one] at e
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero, hu] at e
  exact e


def diagonalUnits : Fˣ →* ∀ i, (P i).localFieldˣ :=
  MonoidHom.pi (fun i => Units.map (algebraMap F (P i).localField).toMonoidHom)

omit [Algebra (RatFunc k) F] in
theorem diagonalUnits_apply (x : Fˣ) (i : ι) :
    (diagonalUnits P x i).val = algebraMap F (P i).localField x.val := rfl

omit [Algebra (RatFunc k) F] in
theorem open_units (v : GlobalFunctionFieldPlace k F) :
    Topology.IsOpenEmbedding (Units.val : v.localFieldˣ → v.localField) := by
  refine ⟨Units.isEmbedding_val₀, ?_⟩
  convert! (isClosed_singleton (X := v.localField) (x := 0)).isOpen_compl
  ext
  exact isUnit_iff_ne_zero

include h in
theorem dense_diagonalUnits [Finite ι] (hp : Function.Injective P) :
    DenseRange (diagonalUnits P) := by
  let f := fun i => (Units.val : (P i).localFieldˣ → (P i).localField)
  have ho : Topology.IsOpenEmbedding (Pi.map f) :=
    Topology.IsOpenEmbedding.piMap (fun i => open_units (P i))
  intro x
  rw [mem_closure_iff]
  intro U hu hx
  obtain ⟨a, y, hy, he⟩ := (dense_diagonal P h hp).exists_mem_open
    (ho.isOpenMap _ hu) ⟨_, x, hx, rfl⟩
  refine ⟨y, hy, ?_⟩
  by_cases ha : a = 0
  · have hempty : IsEmpty ι := ⟨fun i => (y i).ne_zero (by
      exact (congrFun he i).trans (by rw [ha, map_zero]))⟩
    exact ⟨1, Subsingleton.elim _ _⟩
  · exact ⟨Units.mk0 a ha, ho.injective he.symm⟩


include h in
theorem character_trivial [Finite ι] (hp : Function.Injective P)
    {C : Type*} [Group C] (χ : (∀ i, (P i).localFieldˣ) →* C)
    (hc : IsOpen (χ.ker : Set (∀ i, (P i).localFieldˣ)))
    (hd : ∀ x : Fˣ, χ (diagonalUnits P x) = 1) : χ = 1 := by
  apply MonoidHom.ext
  intro x
  have ho := hc.preimage (continuous_id.mul (continuous_const (y := x⁻¹)))
  obtain ⟨a, ha⟩ := (dense_diagonalUnits P h hp).exists_mem_open ho
    ⟨x, by change x * x⁻¹ ∈ χ.ker; rw [mul_inv_cancel]; exact χ.ker.one_mem⟩
  change χ (diagonalUnits P a * x⁻¹) = 1 at ha
  rw [map_mul, hd, one_mul, map_inv, inv_eq_one] at ha
  exact ha

end LB4Liuxiv.FunctionFieldWeakApproximation
end
end

-- Adapted from Conjectures.Liuxiv.FunctionFieldAdeleRing
section
noncomputable section
namespace LB4Liuxiv

open Filter
open scoped RestrictedProduct

/-- The ring of adeles, with no distinguished place omitted. -/
abbrev FunctionFieldAdeleRing (k F : Type*) [Field k] [Field F] [Algebra k F] :=
  Πʳ v : GlobalFunctionFieldPlace k F, [v.localField, v.localIntegers]

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

instance localIntegers_open_fact :
    Fact (∀ v : GlobalFunctionFieldPlace k F, IsOpen (v.localIntegers : Set v.localField)) :=
  ⟨fun v => v.localIntegers_open⟩

/-- Extend a valuation subring along a field embedding by dominating its image.
Locality ensures that an inverse of a nonunit cannot enter the contraction. -/
private theorem extendValuationSubring {K : Type*} [Field K] (A : ValuationSubring K)
    (f : K →+* F) : ∃ B : ValuationSubring F, B.comap f = A := by
  let g := f.comp A.subtype
  obtain ⟨B, hm, hl⟩ := IsLocalRing.exists_factor_valuationRing g
  refine ⟨B, le_antisymm ?_ (fun x hx => hm ⟨x, hx⟩)⟩
  intro x hx
  by_contra hn
  have h0 : x ≠ 0 := fun he => hn (he.symm ▸ A.zero_mem)
  let y : A := ⟨x⁻¹, (A.mem_or_inv_mem x).resolve_left hn⟩
  have hlt : A.valuation (y : K) < 1 :=
    A.mem_nonunits_iff.mp ((A.inv_mem_nonunits_iff).2 (.inr hn))
  apply (show ¬ IsUnit y from (A.valuation_lt_one_iff y).2 hlt)
  apply isUnit_of_map_unit (g.codRestrict B.toSubring hm) y
  refine .of_mul_eq_one (⟨f x, hx⟩ : B.toSubring) ?_
  apply Subtype.ext
  change f x⁻¹ * f x = 1
  rw [← map_mul, inv_mul_cancel₀ h0, map_one]

section Principal
variable [Algebra (RatFunc k) F]

/-- There is always a place of F lying over the pole of the chosen parameter. -/
theorem exists_place_above_infty (h : IsGlobalFunctionField k F) :
    ∃ v : GlobalFunctionFieldPlace k F,
      v.valSubring.comap (algebraMap (RatFunc k) F) = (ratFuncInftyPlace k).valSubring := by
  have : Finite k := h.1
  obtain ⟨B, e⟩ := extendValuationSubring (ratFuncInftyPlace k).valSubring
    (algebraMap (RatFunc k) F)
  have hB : B ≠ ⊤ := by
    intro he
    apply (ratFuncInftyPlace k).ne_top
    rw [← e, he]
    rfl
  exact ⟨⟨B, hB, by infer_instance⟩, e⟩

theorem nonempty_place (h : IsGlobalFunctionField k F) :
    Nonempty (GlobalFunctionFieldPlace k F) :=
  (exists_place_above_infty h).nonempty

theorem nontrivial_adeleRing (h : IsGlobalFunctionField k F) :
    Nontrivial (FunctionFieldAdeleRing k F) := by
  obtain ⟨v⟩ := nonempty_place h
  refine ⟨0, 1, fun e => ?_⟩
  exact zero_ne_one (congrArg (fun x : FunctionFieldAdeleRing k F => x v) e :
    (0 : v.localField) = 1)

theorem locallyCompactSpace_adeleRing (h : IsGlobalFunctionField k F) :
    LocallyCompactSpace (FunctionFieldAdeleRing k F) := by
  have : ∀ v : GlobalFunctionFieldPlace k F, CompactSpace v.localIntegers :=
    fun v => v.localIntegers_compactSpace h
  infer_instance

instance adeleRing_locallyCompact [h : Fact (IsGlobalFunctionField k F)] :
    LocallyCompactSpace (FunctionFieldAdeleRing k F) :=
  locallyCompactSpace_adeleRing h.out

theorem eventually_integral (h : IsGlobalFunctionField k F) (x : F) :
    ∀ᶠ v : GlobalFunctionFieldPlace k F in cofinite,
      algebraMap F v.localField x ∈ v.localIntegers := by
  by_cases hx : x = 0
  · exact .of_forall fun v => by rw [hx, map_zero]; exact v.localIntegers.zero_mem
  have he : ∀ᶠ v : GlobalFunctionFieldPlace k F in cofinite, x ∈ v.valSubring :=
    finite_not_mem_valSubring h x hx
  exact he.mono fun v hv => (v.mem_localIntegers_iff x).mpr hv

/-- The principal adele of a global element. -/
def diagonalEmbedding (h : IsGlobalFunctionField k F) : F →+* FunctionFieldAdeleRing k F where
  toFun x := ⟨fun v => algebraMap F v.localField x, eventually_integral h x⟩
  map_zero' := RestrictedProduct.ext _ _ fun v => map_zero (algebraMap F v.localField)
  map_one' := RestrictedProduct.ext _ _ fun v => map_one (algebraMap F v.localField)
  map_add' x y := RestrictedProduct.ext _ _ fun v => map_add (algebraMap F v.localField) x y
  map_mul' x y := RestrictedProduct.ext _ _ fun v => map_mul (algebraMap F v.localField) x y

@[simp] theorem diagonalEmbedding_apply (h : IsGlobalFunctionField k F) (x : F)
    (v : GlobalFunctionFieldPlace k F) :
    diagonalEmbedding h x v = algebraMap F v.localField x := rfl

theorem diagonalEmbedding_injective (h : IsGlobalFunctionField k F) :
    Function.Injective (diagonalEmbedding h) := by
  have := nontrivial_adeleRing h
  exact (diagonalEmbedding h).injective

end Principal

section Integral

variable (k F)

/-- The product of the local integer rings as a subring of the adeles. -/
def integralAdelesHom :
    (∀ v : GlobalFunctionFieldPlace k F, v.localIntegers) →+* FunctionFieldAdeleRing k F where
  toFun := RestrictedProduct.structureMap
    (fun v : GlobalFunctionFieldPlace k F => v.localField)
    (fun v => (v.localIntegers : Set v.localField)) cofinite
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem integralAdelesHom_apply (x : ∀ v : GlobalFunctionFieldPlace k F, v.localIntegers)
    (v : GlobalFunctionFieldPlace k F) : integralAdelesHom k F x v = x v := rfl

theorem integralAdelesHom_isOpenEmbedding :
    Topology.IsOpenEmbedding (integralAdelesHom k F) :=
  RestrictedProduct.isOpenEmbedding_structureMap
    (fun v : GlobalFunctionFieldPlace k F => v.localIntegers_open)

theorem integralAdelesHom_injective : Function.Injective (integralAdelesHom k F) :=
  (integralAdelesHom_isOpenEmbedding k F).injective

theorem isOpen_range_integralAdelesHom : IsOpen (Set.range (integralAdelesHom k F)) :=
  (integralAdelesHom_isOpenEmbedding k F).isOpen_range

theorem mem_range_integralAdelesHom (x : FunctionFieldAdeleRing k F) :
    x ∈ Set.range (integralAdelesHom k F) ↔ ∀ v, x v ∈ v.localIntegers := by
  constructor
  · rintro ⟨y, rfl⟩ v
    exact (y v).property
  · intro hx
    exact ⟨fun v => ⟨x v, hx v⟩, rfl⟩

end Integral

theorem isCompact_range_integralAdelesHom [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) :
    IsCompact (Set.range (integralAdelesHom k F)) := by
  have : ∀ v : GlobalFunctionFieldPlace k F, CompactSpace v.localIntegers :=
    fun v => v.localIntegers_compactSpace h
  exact isCompact_range (integralAdelesHom_isOpenEmbedding k F).continuous

/-- Ideles as a restricted product of multiplicative groups. -/
def ideleGroupEquiv (k F : Type*) [Field k] [Field F] [Algebra k F] :
    (FunctionFieldAdeleRing k F)ˣ ≃*
      Πʳ v : GlobalFunctionFieldPlace k F, [v.localFieldˣ, v.localIntegers.toSubmonoid.units] :=
  RestrictedProduct.unitsEquiv (fun v : GlobalFunctionFieldPlace k F => v.localField)

@[simp] theorem ideleGroupEquiv_apply (x : (FunctionFieldAdeleRing k F)ˣ)
    (v : GlobalFunctionFieldPlace k F) :
    (ideleGroupEquiv k F x v : v.localField) = (x.val v : v.localField) := rfl

section PrincipalUnits
variable [Algebra (RatFunc k) F]

theorem diagonal_mem_range_iff (h : IsGlobalFunctionField k F) (x : F) :
    diagonalEmbedding h x ∈ Set.range (integralAdelesHom k F) ↔
      ∀ v : GlobalFunctionFieldPlace k F, x ∈ v.valSubring := by
  rw [mem_range_integralAdelesHom]
  exact forall_congr' fun v => v.mem_localIntegers_iff x

def diagonalUnitsEmbedding (h : IsGlobalFunctionField k F) : Fˣ →* (FunctionFieldAdeleRing k F)ˣ :=
  Units.map (diagonalEmbedding h).toMonoidHom

@[simp] theorem diagonalUnitsEmbedding_apply (h : IsGlobalFunctionField k F) (x : Fˣ)
    (v : GlobalFunctionFieldPlace k F) :
    (diagonalUnitsEmbedding h x).val v = algebraMap F v.localField x.val := rfl

theorem diagonalUnitsEmbedding_injective (h : IsGlobalFunctionField k F) :
    Function.Injective (diagonalUnitsEmbedding h) := by
  intro x y hxy
  exact Units.ext (diagonalEmbedding_injective h (congrArg Units.val hxy))

end PrincipalUnits

section Example
variable (k : Type*) [Field k] [Finite k]

theorem ratFunc_adeleRing :
    Nontrivial (FunctionFieldAdeleRing k (RatFunc k)) ∧
    IsTopologicalRing (FunctionFieldAdeleRing k (RatFunc k)) ∧
    LocallyCompactSpace (FunctionFieldAdeleRing k (RatFunc k)) := by
  have h := ratFunc_isGlobalFunctionField k inferInstance
  exact ⟨nontrivial_adeleRing h, inferInstance, locallyCompactSpace_adeleRing h⟩

theorem ratFunc_diagonal_X_infty_not_integral :
    diagonalEmbedding (ratFunc_isGlobalFunctionField k inferInstance) RatFunc.X
      (ratFuncInftyPlace k) ∉ (ratFuncInftyPlace k).localIntegers := by
  classical
  rw [diagonalEmbedding_apply, (ratFuncInftyPlace k).mem_localIntegers_iff,
    ← (ratFuncInftyPlace k).valSubring.valuation_le_one_iff, not_le]
  apply (RatFunc.inftyValuation k).isEquiv_valuation_valuationSubring.one_lt_iff_one_lt.mp
  rw [RatFunc.inftyValuation.X]
  simp

theorem ratFunc_diagonal_X_not_integral :
    diagonalEmbedding (ratFunc_isGlobalFunctionField k inferInstance) RatFunc.X ∉
      Set.range (integralAdelesHom k (RatFunc k)) := by
  rw [mem_range_integralAdelesHom]
  exact fun he => ratFunc_diagonal_X_infty_not_integral k (he (ratFuncInftyPlace k))

end Example
end LB4Liuxiv

end
end

-- Adapted from Conjectures.Liuxiv.RestrictedProductLevelSplit
section
open Filter RestrictedProduct
open scoped RestrictedProduct

universe u v

namespace LB4Liuxiv.RestrictedProductLevelSplit

variable {ι : Type u} {G : ι → Type v} [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))

/-- Projection to the places outside a set. -/
private def outside (S : Set ι) (x : Πʳ i, [G i, K i]) :
    Πʳ i : {i : ι // i ∉ S}, [G i.val, K i.val] :=
  ⟨fun i => x i.val, Subtype.val_injective.tendsto_cofinite.eventually x.property⟩

/-- A bound off a finite set in the complement gives a bound off a finite set
in the entire index type. -/
private theorem extend_eventually (S : Set ι) (hS : S.Finite) (p : ι → Prop)
    (h : ∀ᶠ i : {i // i ∉ S} in cofinite, p i.val) : ∀ᶠ i in cofinite, p i := by
  rw [eventually_cofinite] at h ⊢
  refine (hS.union (h.image Subtype.val)).subset ?_
  intro i hi
  by_cases hs : i ∈ S
  · exact Or.inl hs
  · exact Or.inr ⟨⟨i,hs⟩,hi,rfl⟩

/-- Join a tuple at finitely many places to a restricted tuple away from them. -/
private def joinPlaces (S : Set ι) [DecidablePred (· ∈ S)] (hS : S.Finite)
    (x : (∀ i : S, G i.val) × Πʳ i : {i : ι // i ∉ S}, [G i.val, K i.val]) :
    Πʳ i, [G i, K i] :=
  ⟨fun i => if h : i ∈ S then x.1 ⟨i,h⟩ else x.2 ⟨i,h⟩, by
    apply extend_eventually S hS
    filter_upwards [x.2.property] with i hi
    rw [dite_eq_right i.property]
    exact hi⟩

/-- Split off the unrestricted factors indexed by a finset. -/
noncomputable def splitFinsetMulEquiv (S : Finset ι) :
    (Πʳ i, [G i, K i]) ≃* ((∀ i : S, G i.val) ×
      Πʳ i : {i : ι // i ∉ S}, [G i.val, K i.val]) := by
  classical
  exact
    { toFun := fun x => (fun i => x i.val, outside K S x)
      invFun := joinPlaces K S S.finite_toSet
      left_inv := by
        intro x
        apply RestrictedProduct.ext
        intro i
        change (if _h : i ∈ (S : Set ι) then x i else x i) = x i
        split <;> rfl
      right_inv := by
        intro x
        refine Prod.ext (funext fun i => ?_) (RestrictedProduct.ext _ _ fun i => ?_)
        · exact dite_eq_left i.property
        · exact dite_eq_right i.property
      map_mul' := fun _ _ => rfl }

@[simp] theorem splitFinsetMulEquiv_fst_apply (S : Finset ι)
    (x : Πʳ i, [G i, K i]) (i : S) :
    (splitFinsetMulEquiv K S x).1 i = x i.val := rfl

@[simp] theorem splitFinsetMulEquiv_snd_apply (S : Finset ι)
    (x : Πʳ i, [G i, K i]) (i : {i : ι // i ∉ S}) :
    (splitFinsetMulEquiv K S x).2 i = x i.val := rfl

theorem splitFinsetMulEquiv_symm_apply_of_mem (S : Finset ι)
    (z : (∀ i : S, G i.val) × Πʳ i : {i : ι // i ∉ S}, [G i.val, K i.val])
    {i : ι} (hi : i ∈ S) : (splitFinsetMulEquiv K S).symm z i = z.1 ⟨i,hi⟩ := by
  have e := (splitFinsetMulEquiv K S).apply_symm_apply z
  exact congrArg (fun a => a.1 ⟨i,hi⟩) e

theorem splitFinsetMulEquiv_symm_apply_of_notMem (S : Finset ι)
    (z : (∀ i : S, G i.val) × Πʳ i : {i : ι // i ∉ S}, [G i.val, K i.val])
    {i : ι} (hi : i ∉ S) : (splitFinsetMulEquiv K S).symm z i = z.2 ⟨i,hi⟩ := by
  have e := (splitFinsetMulEquiv K S).apply_symm_apply z
  exact congrArg (fun a => a.2 ⟨i,hi⟩) e

section Place
variable [DecidableEq ι]

/-- Separate the factor at a single place. -/
def splitPlaceMulEquiv (u : ι) :
    (Πʳ i, [G i, K i]) ≃* (G u × Πʳ i : {i : ι // i ≠ u}, [G i.val, K i.val]) where
  toFun x := (x u, outside K {u} x)
  invFun z := joinPlaces K {u} (Set.finite_singleton u)
    (fun i => Pi.mulSingle u z.1 i.val, z.2)
  left_inv := by
    intro x
    apply RestrictedProduct.ext
    intro i
    by_cases e : i = u
    · subst i
      exact (dite_eq_left (Set.mem_singleton u)).trans (Pi.mulSingle_eq_same u _)
    · exact dite_eq_right (show i ∉ ({u} : Set ι) from e)
  right_inv := by
    intro z
    refine Prod.ext ?_ (RestrictedProduct.ext _ _ fun i => ?_)
    · exact (dite_eq_left (Set.mem_singleton u)).trans (Pi.mulSingle_eq_same u _)
    · exact dite_eq_right (show i.val ∉ ({u} : Set ι) from i.property)
  map_mul' _ _ := rfl

@[simp] theorem splitPlaceMulEquiv_fst_apply (u : ι) (x : Πʳ i, [G i, K i]) :
    (splitPlaceMulEquiv K u x).1 = x u := rfl

@[simp] theorem splitPlaceMulEquiv_snd_apply (u : ι) (x : Πʳ i, [G i, K i])
    (i : {i : ι // i ≠ u}) : (splitPlaceMulEquiv K u x).2 i = x i.val := rfl

@[simp] theorem splitPlaceMulEquiv_symm_apply_same (u : ι)
    (z : G u × Πʳ i : {i : ι // i ≠ u}, [G i.val, K i.val]) :
    (splitPlaceMulEquiv K u).symm z u = z.1 :=
  congrArg Prod.fst ((splitPlaceMulEquiv K u).apply_symm_apply z)

theorem splitPlaceMulEquiv_symm_apply_of_ne (u : ι)
    (z : G u × Πʳ i : {i : ι // i ≠ u}, [G i.val, K i.val])
    {i : ι} (hi : i ≠ u) : (splitPlaceMulEquiv K u).symm z i = z.2 ⟨i,hi⟩ := by
  have e := (splitPlaceMulEquiv K u).apply_symm_apply z
  exact congrArg (fun a => a.2 ⟨i,hi⟩) e

/-- Insert the identity at the omitted coordinate. -/
def awayPlaceHom (u : ι) :
    (Πʳ i : {i : ι // i ≠ u}, [G i.val, K i.val]) →* (Πʳ i, [G i, K i]) :=
  (splitPlaceMulEquiv K u).symm.toMonoidHom.comp (MonoidHom.inr _ _)

theorem eq_mulSingle_mul_awayPlace (u : ι) (x : Πʳ i, [G i, K i]) :
    x = mulSingleMonoidHom K u (splitPlaceMulEquiv K u x).1 *
      awayPlaceHom K u (splitPlaceMulEquiv K u x).2 := by
  apply RestrictedProduct.ext
  intro i
  change x i = mulSingle K u (x u) i * (splitPlaceMulEquiv K u).symm
    (1,(splitPlaceMulEquiv K u x).2) i
  by_cases h : i = u
  · subst i
    rw [mulSingle_eq_same, splitPlaceMulEquiv_symm_apply_same, mul_one]
  · rw [mulSingle_eq_of_ne K _ h, splitPlaceMulEquiv_symm_apply_of_ne K u _ h,one_mul]
    rfl

theorem commute_mulSingle_of_ne {u v : ι} (huv : u ≠ v) (g : G u) (h : G v) :
    Commute (mulSingleMonoidHom K u g) (mulSingleMonoidHom K v h) := by
  apply RestrictedProduct.ext
  intro i
  change mulSingle K u g i * mulSingle K v h i = mulSingle K v h i * mulSingle K u g i
  by_cases e : i = u
  · subst i
    simp only [mulSingle_eq_of_ne K h huv,mul_one,one_mul]
  · simp only [mulSingle_eq_of_ne K g e,mul_one,one_mul]

end Place

section Topology

variable [∀ i, TopologicalSpace (G i)]

private theorem continuous_outside (S : Set ι) : Continuous (outside K S) :=
  RestrictedProduct.mapAlong_continuous G (fun i : {i // i ∉ S} => G i.val)
    (𝓕₁ := cofinite) (𝓕₂ := cofinite) (A₁ := fun i => K i) (A₂ := fun i => K i.val)
    Subtype.val Subtype.val_injective.tendsto_cofinite (fun _ => id)
    (.of_forall fun _ => Set.mapsTo_id _) (fun _ => continuous_id)

/-- A uniform finite exceptional set lets us use a single principal stage. -/
private theorem continuous_of_uniform {X : Type*} [TopologicalSpace X]
    (f : X → Πʳ i, [G i, K i]) (hf : ∀ i, Continuous fun x => f x i)
    (hu : ∀ᶠ i in cofinite, ∀ x, f x i ∈ K i) : Continuous f := by
  let T := {i | ∀ x, f x i ∈ K i}
  have hT : cofinite ≤ 𝓟 T := le_principal_iff.mpr hu
  let g : X → Πʳ i, [G i, K i]_[𝓟 T] :=
    fun x => ⟨fun i => f x i, eventually_principal.mpr fun _ hi => hi x⟩
  have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal.mpr (continuous_pi hf)
  exact (RestrictedProduct.continuous_inclusion hT).comp hg

/-- The inverse of a splitting is continuous on each principal stage,
uniformly in the unrestricted coordinates. -/
private theorem continuous_assembly (S : Set ι) (hS : S.Finite)
    (ho : ∀ i, IsOpen (K i : Set (G i)))
    {Y : Type*} [TopologicalSpace Y]
    (f : Y × (Πʳ i : {i // i ∉ S}, [G i.val, K i.val]) → Πʳ i, [G i, K i])
    (hin : ∀ i ∈ S, Continuous fun x => f x i)
    (hout : ∀ x, ∀ (i : {i // i ∉ S}), f x i.val = x.2 i) : Continuous f := by
  apply (RestrictedProduct.continuous_dom_prod_left (fun i => ho i.val)).mpr
  intro T hT
  apply continuous_of_uniform
  · intro i
    by_cases hi : i ∈ S
    · exact (hin i hi).comp (continuous_id.prodMap (RestrictedProduct.continuous_inclusion hT))
    · simp_rw [Function.comp_apply,show ∀ x, f x i = x.2 ⟨i,hi⟩ from fun x => hout x ⟨i,hi⟩]
      exact (RestrictedProduct.continuous_eval (⟨i,hi⟩ : {i // i ∉ S})).comp
        ((RestrictedProduct.continuous_inclusion hT).comp continuous_snd)
  · apply extend_eventually S hS
    filter_upwards [le_principal_iff.mp hT] with i hi
    intro x
    rw [Function.comp_apply,hout]
    exact eventually_principal.mp x.2.property i hi

variable [hKopen : Fact (∀ i, IsOpen (K i : Set (G i)))]

/-- The finite-place equivalence is a homeomorphism for open reference groups. -/
noncomputable def splitFinsetHomeomorph (S : Finset ι) :
    (Πʳ i, [G i, K i]) ≃ₜ ((∀ i : S, G i.val) ×
      Πʳ i : {i : ι // i ∉ S}, [G i.val, K i.val]) where
  toEquiv := (splitFinsetMulEquiv K S).toEquiv
  continuous_toFun := (continuous_pi fun i => RestrictedProduct.continuous_eval i.val).prodMk
    (continuous_outside K S)
  continuous_invFun := by
    apply continuous_assembly K S S.finite_toSet hKopen.out (splitFinsetMulEquiv K S).symm
    · intro i hi
      simp_rw [splitFinsetMulEquiv_symm_apply_of_mem K S _ hi]
      exact (continuous_apply (⟨i,hi⟩ : S)).comp continuous_fst
    · exact fun z i => splitFinsetMulEquiv_symm_apply_of_notMem K S z i.property

variable [DecidableEq ι]

/-- Topological splitting at one specified place. -/
def splitPlaceHomeomorph (u : ι) :
    (Πʳ i, [G i, K i]) ≃ₜ (G u × Πʳ i : {i : ι // i ≠ u}, [G i.val, K i.val]) where
  toEquiv := (splitPlaceMulEquiv K u).toEquiv
  continuous_toFun := (RestrictedProduct.continuous_eval u).prodMk (continuous_outside K {u})
  continuous_invFun := by
    apply continuous_assembly K {u} (Set.finite_singleton _) hKopen.out (splitPlaceMulEquiv K u).symm
    · intro i hi
      obtain rfl : i = u := hi
      refine continuous_fst.congr ?_
      intro z
      exact (splitPlaceMulEquiv_symm_apply_same K i z).symm
    · exact fun z i => splitPlaceMulEquiv_symm_apply_of_ne K u z i.property

omit hKopen in
/-- Local factors carry their original topology even without an openness assumption. -/
theorem isEmbedding_mulSingle_of_topology (u : ι) :
    Topology.IsEmbedding (mulSingleMonoidHom K u) := by
  have cont : Continuous (mulSingleMonoidHom K u) := by
    apply continuous_of_uniform
    · intro i
      change Continuous fun g => mulSingle K u g i
      by_cases e : i = u
      · subst i
        simp_rw [mulSingle_eq_same]
        exact continuous_id
      · simp_rw [fun g => mulSingle_eq_of_ne K g e]
        exact continuous_const
    · filter_upwards [eventually_cofinite_ne u] with i hi
      intro g
      change mulSingle K u g i ∈ K i
      rw [mulSingle_eq_of_ne K _ hi]
      exact (K i).one_mem
  refine Topology.IsEmbedding.of_comp cont (RestrictedProduct.continuous_eval u) ?_
  change Topology.IsEmbedding (fun g => mulSingle K u g u)
  simp_rw [mulSingle_eq_same]
  exact .id

/-- A local factor is embedded in the split topological product. -/
theorem isEmbedding_mulSingle (u : ι) :
    Topology.IsEmbedding (mulSingleMonoidHom K u) := by
  let e := splitPlaceHomeomorph K u
  have c := (isEmbedding_mulSingle_of_topology K u).continuous
  refine Topology.IsEmbedding.of_comp c (e.continuous.fst) ?_
  change Topology.IsEmbedding (fun g => mulSingle K u g u)
  simp_rw [mulSingle_eq_same]
  exact .id

end Topology

/-- Impose a joint subgroup condition on the finite block and the standard
reference group at each remaining place. -/
def productLevel (S : Finset ι) (J : Subgroup (∀ i : S, G i.val)) :
    Subgroup (Πʳ i, [G i, K i]) where
  carrier := {x | (fun i : S => x i.val) ∈ J ∧ ∀ i, i ∉ S → x i ∈ K i}
  one_mem' := ⟨J.one_mem, fun i _ => (K i).one_mem⟩
  mul_mem' := fun ha hb => ⟨J.mul_mem ha.1 hb.1,
    fun i hi => (K i).mul_mem (ha.2 i hi) (hb.2 i hi)⟩
  inv_mem' := fun ha => ⟨J.inv_mem ha.1, fun i hi => (K i).inv_mem (ha.2 i hi)⟩

theorem mem_productLevel {S : Finset ι} {J : Subgroup (∀ i : S, G i.val)}
    {x : Πʳ i, [G i, K i]} : x ∈ productLevel K S J ↔
    (fun i : S => x i.val) ∈ J ∧ ∀ i, i ∉ S → x i ∈ K i := Iff.rfl

/-- The standard product, with value one prescribed throughout the finite block. -/
def tailLevel (S : Finset ι) : Subgroup (Πʳ i, [G i, K i]) :=
  productLevel K S ⊥

/-- The product of all the reference subgroups. -/
def fullLevel : Subgroup (Πʳ i, [G i, K i]) :=
  productLevel K ∅ ⊤

theorem mem_fullLevel {x : Πʳ i, [G i, K i]} :
    x ∈ fullLevel K ↔ ∀ i, x i ∈ K i :=
  ⟨fun hx i => hx.2 i (Finset.notMem_empty i), fun h => ⟨Subgroup.mem_top _,fun i _ => h i⟩⟩

/-- The tuples representing members of a product level. -/
noncomputable def productLevelMulEquiv (S : Finset ι) (J : Subgroup (∀ i : S, G i.val)) :
    productLevel K S J ≃* (J × (∀ i : {i : ι // i ∉ S}, K i.val)) where
  toFun x := (⟨fun i => x.val i.val,x.property.1⟩,
    fun i => ⟨x.val i.val,x.property.2 i.val i.property⟩)
  invFun y :=
    ⟨(splitFinsetMulEquiv K S).symm (y.1.val, RestrictedProduct.structureMap
        (fun i : {i : ι // i ∉ S} => G i.val) (fun i => K i.val) cofinite y.2), by
      rw [mem_productLevel]
      constructor
      · change (splitFinsetMulEquiv K S ((splitFinsetMulEquiv K S).symm _)).1 ∈ J
        rw [MulEquiv.apply_symm_apply]
        exact y.1.property
      · intro i hi
        rw [splitFinsetMulEquiv_symm_apply_of_notMem K S _ hi]
        exact (y.2 ⟨i,hi⟩).property⟩
  left_inv := by
    intro x
    apply Subtype.ext
    exact (splitFinsetMulEquiv K S).symm_apply_apply x.val
  right_inv := by
    intro y
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((splitFinsetMulEquiv K S).apply_symm_apply
        (y.1.val, RestrictedProduct.structureMap
          (fun i : {i : ι // i ∉ S} => G i.val) (fun i => K i.val) cofinite y.2))
    · funext i
      apply Subtype.ext
      exact splitFinsetMulEquiv_symm_apply_of_notMem K S
        (y.1.val, RestrictedProduct.structureMap
          (fun i : {i : ι // i ∉ S} => G i.val) (fun i => K i.val) cofinite y.2) i.property
  map_mul' _ _ := rfl

section LevelTopology

variable [∀ i, TopologicalSpace (G i)]

/-- Only the topology on the product of reference groups is needed here. -/
theorem exists_tailLevel_le_of_isOpen (L : Subgroup (Πʳ i, [G i, K i]))
    (hL : IsOpen (L : Set (Πʳ i, [G i, K i]))) : ∃ S : Finset ι, tailLevel K S ≤ L := by
  let e := RestrictedProduct.structureMap G (fun i => K i) cofinite
  have ce : Continuous e := RestrictedProduct.isEmbedding_structureMap.continuous
  have one : (1 : ∀ i, K i) ∈ e ⁻¹' (L : Set _) := L.one_mem
  obtain ⟨S,u,atOne,sub⟩ := isOpen_pi_iff.mp (hL.preimage ce) _ one
  refine ⟨S,?_⟩
  intro x hx
  have fixed : (fun i : S => x i.val) = 1 := (Subgroup.mem_bot.mp hx.1)
  have mid (i : ι) (hi : i ∈ S) : x i = 1 := congrFun fixed ⟨i,hi⟩
  have hxK (i) : x i ∈ K i := by
    by_cases h : i ∈ S
    · rw [mid i h]
      exact (K i).one_mem
    exact hx.2 i h
  let y : ∀ i, K i := fun i => ⟨x i,hxK i⟩
  have hy : y ∈ (S : Set ι).pi u := by
    intro i hi
    have h : y i = 1 := Subtype.ext (mid i hi)
    rw [h]
    exact (atOne i hi).2
  exact sub hy

variable [hKopen : Fact (∀ i, IsOpen (K i : Set (G i)))]

/-- Product topology on a level, allowing a non-product subgroup on its finite block. -/
noncomputable def productLevelHomeomorph (S : Finset ι) (J : Subgroup (∀ i : S, G i.val)) :
    productLevel K S J ≃ₜ (J × (∀ i : {i : ι // i ∉ S}, K i.val)) where
  toEquiv := (productLevelMulEquiv K S J).toEquiv
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (splitFinsetHomeomorph K S).continuous.comp continuous_subtype_val |>.fst
    · apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      exact (RestrictedProduct.continuous_eval i.val).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (splitFinsetHomeomorph K S).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (RestrictedProduct.isEmbedding_structureMap.continuous.comp continuous_snd))

theorem isOpen_productLevel (S : Finset ι) (J : Subgroup (∀ i : S, G i.val))
    (hJ : IsOpen (J : Set (∀ i : S, G i.val))) :
    IsOpen (productLevel K S J : Set (Πʳ i, [G i, K i])) := by
  have c : Continuous (fun x : Πʳ i, [G i, K i] => fun i : S => x i.val) :=
    continuous_pi fun i => RestrictedProduct.continuous_eval i.val
  exact (hJ.preimage c).inter
    (RestrictedProduct.isOpen_forall_imp_mem (p := fun i => i ∉ S) hKopen.out)

theorem isCompact_productLevel (S : Finset ι) (J : Subgroup (∀ i : S, G i.val))
    (hJ : IsCompact (J : Set (∀ i : S, G i.val)))
    (hKcomp : ∀ i, i ∉ S → IsCompact (K i : Set (G i))) :
    IsCompact (productLevel K S J : Set (Πʳ i, [G i, K i])) := by
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have : ∀ i : {i : ι // i ∉ S}, CompactSpace (K i.val) :=
    fun i => isCompact_iff_compactSpace.mp (hKcomp i.val i.property)
  exact isCompact_iff_compactSpace.mpr (productLevelHomeomorph K S J).symm.compactSpace

end LevelTopology

/-- The intersection has finite index on the compact side. -/
theorem finite_index_inf_of_isCompact_of_isOpen {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (L₁ L₂ : Subgroup H)
    (hL₁ : IsCompact (L₁ : Set H)) (hL₂ : IsOpen (L₂ : Set H)) :
    (L₂.subgroupOf L₁).FiniteIndex := by
  have : CompactSpace L₁ := isCompact_iff_compactSpace.mp hL₁
  have ho : IsOpen (L₂.subgroupOf L₁ : Set L₁) := hL₂.preimage continuous_subtype_val
  have : DiscreteTopology (L₁ ⧸ L₂.subgroupOf L₁) := QuotientGroup.discreteTopology ho
  have : Finite (L₁ ⧸ L₂.subgroupOf L₁) := finite_of_compact_of_discrete
  exact Subgroup.finiteIndex_of_finite_quotient

/-- On enlarging a finite block, impose the reference groups on the new places. -/
private def enlargeBlock {S T : Finset ι} (h : S ⊆ T) (J : Subgroup (∀ i : S, G i.val)) :
    Subgroup (∀ i : T, G i.val) where
  carrier := {x | (fun i : S => x ⟨i.val,h i.property⟩) ∈ J ∧
    ∀ i : T, i.val ∉ S → x i ∈ K i.val}
  one_mem' := ⟨J.one_mem, fun i _ => (K i.val).one_mem⟩
  mul_mem' := fun ha hb => ⟨J.mul_mem ha.1 hb.1,
    fun i hi => (K i.val).mul_mem (ha.2 i hi) (hb.2 i hi)⟩
  inv_mem' := fun ha => ⟨J.inv_mem ha.1, fun i hi => (K i.val).inv_mem (ha.2 i hi)⟩

private theorem change_block {S T : Finset ι} (h : S ⊆ T) (J : Subgroup (∀ i : S, G i.val)) :
    productLevel K S J = productLevel K T (enlargeBlock K h J) := by
  apply SetLike.ext
  intro x
  constructor
  · intro hx
    exact ⟨⟨hx.1,fun i hi => hx.2 i.val hi⟩, fun i hi => hx.2 i (mt (@h i) hi)⟩
  · intro hx
    refine ⟨hx.1.1,?_⟩
    intro i hi
    by_cases h' : i ∈ T
    · exact hx.1.2 ⟨i,h'⟩ hi
    exact hx.2 i h'

section Intersection

variable [DecidableEq ι] (S₁ S₂ : Finset ι)
    (J₁ : Subgroup (∀ i : S₁, G i.val)) (J₂ : Subgroup (∀ i : S₂, G i.val))

/-- Local conditions on the union of the two exceptional sets. -/
def productLevelInfFactor : Subgroup (∀ i : (S₁ ∪ S₂ : Finset ι), G i.val) :=
  enlargeBlock K Finset.subset_union_left J₁ ⊓ enlargeBlock K Finset.subset_union_right J₂

theorem productLevel_inf_eq :
    productLevel K S₁ J₁ ⊓ productLevel K S₂ J₂ =
      productLevel K (S₁ ∪ S₂) (productLevelInfFactor K S₁ S₂ J₁ J₂) := by
  rw [change_block K (show S₁ ⊆ S₁ ∪ S₂ from Finset.subset_union_left) J₁,
      change_block K (show S₂ ⊆ S₁ ∪ S₂ from Finset.subset_union_right) J₂]
  apply SetLike.ext
  intro x
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩⟩

theorem mulSingle_mem_productLevel {S : Finset ι} (J : Subgroup (∀ i : S, G i.val))
    {u : ι} (hu : u ∉ S) {g : G u} (hg : g ∈ K u) :
    mulSingleMonoidHom K u g ∈ productLevel K S J := by
  change mulSingle K u g ∈ productLevel K S J
  rw [mem_productLevel]
  constructor
  · have h : (fun i : S => mulSingle K u g i.val) = 1 := by
      funext i
      exact mulSingle_eq_of_ne K g (fun e => hu (e ▸ i.property))
    rw [h]
    exact J.one_mem
  · intro i _
    by_cases e : i = u
    · subst i
      rwa [mulSingle_eq_same]
    rw [mulSingle_eq_of_ne K _ e]
    exact (K i).one_mem

theorem mulSingle_mem_productLevel_inf {u : ι} (hu : u ∉ S₁ ∪ S₂) {g : G u}
    (hg : g ∈ K u) :
    mulSingleMonoidHom K u g ∈ productLevel K S₁ J₁ ⊓ productLevel K S₂ J₂ := by
  rw [productLevel_inf_eq]
  exact mulSingle_mem_productLevel K _ hu hg

end Intersection

section Example

/-- An infinite discrete local group with a nontrivial finite subgroup. -/
abbrev ExGroup (_ : ℕ) := Multiplicative ℤ × Multiplicative (ZMod 2)

/-- Use the discrete topology only within this example. -/
local instance exTopology : TopologicalSpace (Multiplicative ℤ × Multiplicative (ZMod 2)) := ⊥


local instance exDiscrete : DiscreteTopology (Multiplicative ℤ × Multiplicative (ZMod 2)) :=
  ⟨rfl⟩

/-- The two-element factor at each place. -/
def exCompactSubgroup (n : ℕ) : Subgroup (ExGroup n) :=
  (⊥ : Subgroup (Multiplicative ℤ)).prod ⊤

theorem exCompactSubgroup_isCompact (n : ℕ) : IsCompact (exCompactSubgroup n : Set (ExGroup n)) := by
  have sub : (exCompactSubgroup n : Set (ExGroup n)) ⊆
      Set.range (fun k : Multiplicative (ZMod 2) => ((1 : Multiplicative ℤ), k)) := by
    intro p hp
    exact ⟨p.2,Prod.ext (Subgroup.mem_bot.mp hp.1).symm rfl⟩
  exact ((Set.finite_range _).subset sub).isCompact

theorem exCompactSubgroup_isOpen (n : ℕ) : IsOpen (exCompactSubgroup n : Set (ExGroup n)) :=
  isOpen_discrete _

theorem exGroup_not_compact (n : ℕ) : ¬CompactSpace (ExGroup n) := by
  intro h
  have f : Finite (ExGroup n) := finite_of_compact_of_discrete
  have : Finite ℤ := Finite.of_injective
    (fun z : ℤ => ((Multiplicative.ofAdd z,1) : ExGroup n))
    (fun _ _ eq => congrArg (fun p : ExGroup n => p.1.toAdd) eq)
  exact not_finite ℤ

theorem exFullLevel_nontrivial_and_proper :
    fullLevel exCompactSubgroup ≠ ⊥ ∧ fullLevel exCompactSubgroup ≠ ⊤ := by
  let a : ExGroup 0 := (1,Multiplicative.ofAdd 1)
  let b : ExGroup 0 := (Multiplicative.ofAdd 1,1)
  have ha : a ∈ exCompactSubgroup 0 := ⟨Subgroup.mem_bot.mpr rfl,Subgroup.mem_top _⟩
  have na : a ≠ 1 := by decide
  have nb : b ∉ exCompactSubgroup 0 := fun m =>
    (show (1 : ℤ) ≠ 0 by decide) (congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp m.1))
  constructor
  · intro h
    have hm : mulSingle exCompactSubgroup 0 a ∈ fullLevel exCompactSubgroup :=
      mulSingle_mem_productLevel exCompactSubgroup ⊤ (Finset.notMem_empty 0) ha
    rw [h,Subgroup.mem_bot] at hm
    have eq := DFunLike.congr_fun hm 0
    rw [mulSingle_eq_same] at eq
    exact na eq
  · intro h
    have hm : mulSingle exCompactSubgroup 0 b ∈ fullLevel exCompactSubgroup := by
      rw [h]
      exact Subgroup.mem_top _
    have atZero := (mem_fullLevel exCompactSubgroup).mp hm 0
    rw [mulSingle_eq_same] at atZero
    exact nb atZero

end Example
end LB4Liuxiv.RestrictedProductLevelSplit
end

-- Adapted from Conjectures.Liuxiv.FunctionFieldIdeleTopology
section
noncomputable section

open Filter Topology
open scoped RestrictedProduct

namespace LB4Liuxiv.RestrictedProductUnitsTopology

universe u v w
variable {ι : Type u} {R : ι → Type v} [∀ i, TopologicalSpace (R i)]

/-- A single principal piece suffices if a common cofinite set works on the domain. -/
theorem continuous_of_fixed_tail {X : Type w} [TopologicalSpace X]
    {A : ∀ i, Set (R i)} {f : X → Πʳ i, [R i, A i]} (S : Set ι) (hS : cofinite ≤ 𝓟 S)
    (hc : ∀ i, Continuous fun x => f x i) (hm : ∀ x, ∀ i ∈ S, f x i ∈ A i) :
    Continuous f := by
  let g : X → Πʳ i, [R i, A i]_[𝓟 S] :=
    fun x => ⟨fun i => f x i, eventually_principal.mpr (hm x)⟩
  have hg : Continuous g :=
    RestrictedProduct.continuous_rng_of_principal.mpr (continuous_pi hc)
  exact (RestrictedProduct.continuous_inclusion hS).comp hg

/-- It is enough to bound the exceptional indices locally on the source. -/
theorem continuous_of_local_tail {X : Type w} [TopologicalSpace X]
    {A : ∀ i, Set (R i)} {f : X → Πʳ i, [R i, A i]}
    (hc : ∀ i, Continuous fun x => f x i)
    (ht : ∀ x, ∃ S : Set ι, cofinite ≤ 𝓟 S ∧ ∀ᶠ y in 𝓝 x, ∀ i ∈ S, f y i ∈ A i) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨S, hS, h⟩ := ht x
  let U := {y | ∀ i ∈ S, f y i ∈ A i}
  have hu : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_fixed_tail S hS (fun i => (hc i).comp continuous_subtype_val)
      (fun y => y.property)
  exact hu.continuousAt h

/-- For open distinguished sets, coordinate continuity and a local uniform
    cofinite bound together characterize continuity. -/
theorem continuous_iff_local_tail {X : Type w} [TopologicalSpace X]
    {A : ∀ i, Set (R i)} (hA : ∀ i, IsOpen (A i)) (f : X → Πʳ i, [R i, A i]) :
    Continuous f ↔ (∀ i, Continuous fun x => f x i) ∧
      ∀ x, ∃ S : Set ι, cofinite ≤ 𝓟 S ∧ ∀ᶠ y in 𝓝 x, ∀ i ∈ S, f y i ∈ A i := by
  constructor
  · intro hc
    refine ⟨fun i => (RestrictedProduct.continuous_eval i).comp hc, fun x => ?_⟩
    let S := {i | f x i ∈ A i}
    refine ⟨S, le_principal_iff.mpr (f x).2, ?_⟩
    have ho := RestrictedProduct.isOpen_forall_imp_mem hA (p := fun i => i ∈ S)
    exact (ho.preimage hc).mem_nhds fun _ h => h
  · exact fun h => continuous_of_local_tail h.1 h.2

/-- A moving exceptional coordinate shows why the cofinite bound is needed.
    Coordinatewise convergence does not imply restricted-product convergence. -/
theorem moving_exception [Infinite ι] {X : Type w} [TopologicalSpace X] (x y : X)
    (hx : IsOpen ({x} : Set X)) (hne : y ≠ x) :
    ∃ (a : ι → Πʳ _ : ι, [X, ({x} : Set X)]) (b : Πʳ _ : ι, [X, ({x} : Set X)]),
      (∀ j, Tendsto (fun i => a i j) cofinite (𝓝 (b j))) ∧
        ¬ Tendsto a cofinite (𝓝 b) := by
  classical
  let a : ι → Πʳ _ : ι, [X, ({x} : Set X)] := fun i =>
    ⟨fun j => if j = i then y else x,
      (eventually_cofinite_ne i).mono fun _ h => by simp [h]⟩
  let b : Πʳ _ : ι, [X, ({x} : Set X)] :=
    ⟨fun _ => x, Eventually.of_forall fun _ => rfl⟩
  refine ⟨a, b, fun j => ?_, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cofinite_ne j] with i hi
    change x = if j = i then y else x
    rw [ite_eq_right (Ne.symm hi)]
  · intro h
    have ho : IsOpen {f : Πʳ _ : ι, [X, ({x} : Set X)] | ∀ j, f j ∈ ({x} : Set X)} :=
      RestrictedProduct.isOpen_forall_mem (fun _ => hx)
    obtain ⟨i, hi⟩ := (h.eventually (ho.eventually_mem (x := b) (fun _ => rfl))).exists
    have hb : (if i = i then y else x) = x := hi i
    exact hne (by simpa using hb)

variable [∀ i, Monoid (R i)] (K : ∀ i, Submonoid (R i))

abbrev unitsOfProduct := (Πʳ i, [R i, K i])ˣ
abbrev productOfUnits := Πʳ i, [(R i)ˣ, (K i).units]

/-- The forward map uses openness to control both tails on one neighborhood. -/
theorem continuous_unitsEquiv (hK : ∀ i, IsOpen (K i : Set (R i))) :
    Continuous (RestrictedProduct.unitsEquiv R : unitsOfProduct K → productOfUnits K) := by
  apply continuous_of_local_tail
  · intro i
    apply Units.continuous_iff.mpr
    exact ⟨(RestrictedProduct.continuous_eval i).comp Units.continuous_val,
      (RestrictedProduct.continuous_eval i).comp Units.continuous_coe_inv⟩
  · intro x
    let S := {i | x.val i ∈ K i ∧ x.inv i ∈ K i}
    have hs : cofinite ≤ 𝓟 S := le_principal_iff.mpr (x.val.2.and x.inv.2)
    let U := {f : Πʳ i, [R i, K i] | ∀ i, i ∈ S → f i ∈ K i}
    have ho : IsOpen U := RestrictedProduct.isOpen_forall_imp_mem (p := fun i => i ∈ S) hK
    have hv : ∀ᶠ y : unitsOfProduct K in 𝓝 x, y.val ∈ U :=
      (ho.preimage Units.continuous_val).mem_nhds fun _ hi => hi.1
    have hi : ∀ᶠ y : unitsOfProduct K in 𝓝 x, y.inv ∈ U :=
      (ho.preimage Units.continuous_coe_inv).mem_nhds fun _ hj => hj.2
    refine ⟨S, hs, ?_⟩
    filter_upwards [hv, hi] with y hy hy' i h
    exact ⟨hy i h, hy' i h⟩

/-- In the reverse direction every principal piece controls both maps. -/
theorem continuous_unitsEquiv_symm :
    Continuous (RestrictedProduct.unitsEquiv R :
      unitsOfProduct K ≃* productOfUnits K).symm := by
  apply Units.continuous_iff.mpr
  constructor
  · rw [RestrictedProduct.continuous_dom]
    intro S hs
    apply continuous_of_fixed_tail S hs
    · exact fun i => Units.continuous_val.comp (RestrictedProduct.continuous_eval i)
    · exact fun y i hi => (eventually_principal.mp y.2 i hi).1
  · rw [RestrictedProduct.continuous_dom]
    intro S hs
    apply continuous_of_fixed_tail S hs
    · exact fun i => Units.continuous_coe_inv.comp (RestrictedProduct.continuous_eval i)
    · exact fun y i hi => (eventually_principal.mp y.2 i hi).2

def unitsEquivTop (hK : ∀ i, IsOpen (K i : Set (R i))) :
    unitsOfProduct K ≃ₜ* productOfUnits K where
  toMulEquiv := RestrictedProduct.unitsEquiv R
  continuous_toFun := continuous_unitsEquiv K hK
  continuous_invFun := continuous_unitsEquiv_symm K

theorem unitsEquivTop_toMulEquiv (hK : ∀ i, IsOpen (K i : Set (R i))) :
    (unitsEquivTop K hK).toMulEquiv = RestrictedProduct.unitsEquiv R := by
  unfold unitsEquivTop
  rfl

end LB4Liuxiv.RestrictedProductUnitsTopology
end

noncomputable section

namespace LB4Liuxiv.FunctionFieldIdeleTopology
open RestrictedProductLevelSplit RestrictedProductUnitsTopology
open scoped RestrictedProduct

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

abbrev localUnits (v : GlobalFunctionFieldPlace k F) : Subgroup v.localFieldˣ :=
  v.localIntegers.toSubmonoid.units

theorem localUnits_open (v : GlobalFunctionFieldPlace k F) :
    IsOpen (localUnits v : Set v.localFieldˣ) :=
  Submonoid.isOpen_units (U := v.localIntegers.toSubmonoid) v.localIntegers_open

theorem localUnits_compact [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
    (v : GlobalFunctionFieldPlace k F) : IsCompact (localUnits v : Set v.localFieldˣ) :=
  Submonoid.units_isCompact (S := v.localIntegers.toSubmonoid) (v.localIntegers_compact h)

instance localUnitsOpenFact :
    Fact (∀ v : GlobalFunctionFieldPlace k F, IsOpen (localUnits v : Set v.localFieldˣ)) :=
  ⟨localUnits_open⟩

section Coordinates
variable (k F)

abbrev restrictedIdeles :=
  Πʳ v : GlobalFunctionFieldPlace k F, [v.localFieldˣ, localUnits v]

def ideleEquiv : (FunctionFieldAdeleRing k F)ˣ ≃ₜ* restrictedIdeles k F :=
  unitsEquivTop (fun v : GlobalFunctionFieldPlace k F => v.localIntegers.toSubmonoid)
    (fun v => v.localIntegers_open)

theorem ideleEquiv_toMulEquiv : (ideleEquiv k F).toMulEquiv = ideleGroupEquiv k F :=
  unitsEquivTop_toMulEquiv (fun v : GlobalFunctionFieldPlace k F => v.localIntegers.toSubmonoid)
    (fun v => v.localIntegers_open)

theorem ideleGroupEquiv_continuous : Continuous (ideleGroupEquiv k F) := by
  rw [← ideleEquiv_toMulEquiv]
  exact (ideleEquiv k F).continuous

theorem ideleGroupEquiv_symm_continuous : Continuous (ideleGroupEquiv k F).symm := by
  rw [← ideleEquiv_toMulEquiv]
  exact (ideleEquiv k F).symm.continuous

def integralUnits : Subgroup (FunctionFieldAdeleRing k F)ˣ :=
  (fullLevel localUnits).comap (ideleGroupEquiv k F).toMonoidHom

theorem mem_integralUnits (x : (FunctionFieldAdeleRing k F)ˣ) :
    x ∈ integralUnits k F ↔ x.val ∈ Set.range (integralAdelesHom k F) ∧
      x.inv ∈ Set.range (integralAdelesHom k F) := by
  change ideleGroupEquiv k F x ∈ fullLevel localUnits ↔ _
  rw [mem_fullLevel, mem_range_integralAdelesHom, mem_range_integralAdelesHom]
  exact forall_and

theorem integralUnits_eq :
    integralUnits k F = (integralAdelesHom k F).range.toSubmonoid.units := by
  ext x
  exact mem_integralUnits k F x

theorem integralUnits_open : IsOpen (integralUnits k F : Set (FunctionFieldAdeleRing k F)ˣ) := by
  rw [integralUnits_eq]
  exact Submonoid.isOpen_units (isOpen_range_integralAdelesHom k F)

theorem integralUnits_compact [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F) :
    IsCompact (integralUnits k F : Set (FunctionFieldAdeleRing k F)ˣ) := by
  rw [integralUnits_eq]
  exact Submonoid.units_isCompact (isCompact_range_integralAdelesHom h)

theorem locallyCompact_ideles [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F) :
    LocallyCompactSpace (FunctionFieldAdeleRing k F)ˣ := by
  have := locallyCompactSpace_adeleRing h
  infer_instance

end Coordinates

section Levels
variable (S : Finset (GlobalFunctionFieldPlace k F)) (J : Subgroup (∀ v : S, v.1.localFieldˣ))

def level : Subgroup (FunctionFieldAdeleRing k F)ˣ :=
  (productLevel localUnits S J).comap (ideleGroupEquiv k F).toMonoidHom

theorem mem_level (x : (FunctionFieldAdeleRing k F)ˣ) :
    x ∈ level S J ↔ (fun v : S => ideleGroupEquiv k F x v.1) ∈ J ∧
      ∀ v, v ∉ S → ideleGroupEquiv k F x v ∈ localUnits v :=
  mem_productLevel localUnits (S := S) (J := J) (x := ideleGroupEquiv k F x)

theorem level_open (hJ : IsOpen (J : Set (∀ v : S, v.1.localFieldˣ))) :
    IsOpen (level S J : Set (FunctionFieldAdeleRing k F)ˣ) :=
  (isOpen_productLevel localUnits S J hJ).preimage (ideleGroupEquiv_continuous k F)

theorem level_compact [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
    (hJ : IsCompact (J : Set (∀ v : S, v.1.localFieldˣ))) :
    IsCompact (level S J : Set (FunctionFieldAdeleRing k F)ˣ) := by
  have hi := isCompact_productLevel localUnits S J hJ (fun i _ => localUnits_compact h i)
  change IsCompact ((ideleGroupEquiv k F) ⁻¹'
    (productLevel localUnits S J : Set (restrictedIdeles k F)))
  rw [← ideleEquiv_toMulEquiv]
  exact (ideleEquiv k F).toHomeomorph.isCompact_preimage.mpr hi

theorem exists_tail_in_open (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hL : IsOpen (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    ∃ T : Finset (GlobalFunctionFieldPlace k F), level T ⊥ ≤ L := by
  let L' := L.comap (ideleGroupEquiv k F).symm.toMonoidHom
  have ho : IsOpen (L' : Set (restrictedIdeles k F)) :=
    hL.preimage (ideleGroupEquiv_symm_continuous k F)
  obtain ⟨T, hT⟩ := exists_tailLevel_le_of_isOpen localUnits L' ho
  refine ⟨T, fun x hx => ?_⟩
  have hm : (ideleGroupEquiv k F).symm (ideleGroupEquiv k F x) ∈ L := hT hx
  rwa [MulEquiv.symm_apply_apply] at hm

theorem finite_index_in_level [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
    (hJ : IsCompact (J : Set (∀ v : S, v.1.localFieldˣ)))
    (L : Subgroup (FunctionFieldAdeleRing k F)ˣ) (hL : IsOpen (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    (L.subgroupOf (level S J)).FiniteIndex :=
  finite_index_inf_of_isCompact_of_isOpen _ _ (level_compact S J h hJ) hL

end Levels

section Classification

/-- The joint projection on a finite block. Its image need not be a
product of subgroups of the individual factors. -/
def block (S : Finset (GlobalFunctionFieldPlace k F)) :
    (FunctionFieldAdeleRing k F)ˣ →* (∀ v : S, v.1.localFieldˣ) where
  toFun x v := ideleGroupEquiv k F x v.1
  map_one' := by
    funext v
    rw [map_one]
    rfl
  map_mul' x y := by
    funext v
    rw [map_mul]
    rfl

theorem block_continuous (S : Finset (GlobalFunctionFieldPlace k F)) :
    Continuous (block S) :=
  continuous_pi fun v => (RestrictedProduct.continuous_eval v.1).comp
    (ideleGroupEquiv_continuous k F)

theorem block_isOpenMap (S : Finset (GlobalFunctionFieldPlace k F)) :
    IsOpenMap (block S) := by
  have ho := isOpenMap_fst.comp ((splitFinsetHomeomorph localUnits S).isOpenMap.comp
    (ideleEquiv k F).toHomeomorph.isOpenMap)
  exact ho

/-- Compactness gives a common finite exceptional set, an assertion
stronger than separate restrictedness for each point. -/
theorem compact_uniform_tail (C : Set (FunctionFieldAdeleRing k F)ˣ)
    (hC : IsCompact C) :
    ∃ S : Finset (GlobalFunctionFieldPlace k F),
      ∀ x ∈ C, ∀ v, v ∉ S → ideleGroupEquiv k F x v ∈ localUnits v := by
  classical
  let U := fun S : Finset (GlobalFunctionFieldPlace k F) =>
    {x : (FunctionFieldAdeleRing k F)ˣ | ∀ v, v ∉ S → ideleGroupEquiv k F x v ∈ localUnits v}
  have ho (S) : IsOpen (U S) :=
    (RestrictedProduct.isOpen_forall_imp_mem (p := fun v => v ∉ S) localUnits_open).preimage
      (ideleGroupEquiv_continuous k F)
  have hcov : C ⊆ ⋃ S, U S := by
    intro x _
    have hf := Filter.eventually_cofinite.mp (ideleGroupEquiv k F x).2
    refine Set.mem_iUnion.mpr ⟨hf.toFinset, fun v hv => ?_⟩
    exact Classical.byContradiction fun he => hv (hf.mem_toFinset.mpr he)
  have hm : Monotone U := by
    intro S T h x hx v hv
    exact hx v (fun hs => hv (h hs))
  obtain ⟨S, hs⟩ := hC.elim_directed_cover U ho hcov hm.directed_le
  exact ⟨S, fun _ hx => hs hx⟩

/-- Every compact open subgroup is *exactly* a level with a possibly
correlated compact open subgroup in the exceptional block. -/
theorem compact_open_eq_level (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hc : IsCompact (L : Set (FunctionFieldAdeleRing k F)ˣ))
    (ho : IsOpen (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    ∃ S : Finset (GlobalFunctionFieldPlace k F),
      IsCompact (L.map (block S) : Set (∀ v : S, v.1.localFieldˣ)) ∧
      IsOpen (L.map (block S) : Set (∀ v : S, v.1.localFieldˣ)) ∧
      L = level S (L.map (block S)) := by
  classical
  obtain ⟨A, hA⟩ := compact_uniform_tail (k := k) (F := F) (L : Set (FunctionFieldAdeleRing k F)ˣ) hc
  obtain ⟨B, hB⟩ := exists_tail_in_open L ho
  let S := A ∪ B
  have hAS : A ⊆ S := Finset.subset_union_left
  have hBS : B ⊆ S := Finset.subset_union_right
  refine ⟨S, hc.image (block_continuous S), block_isOpenMap S _ ho, le_antisymm ?_ ?_⟩
  · intro x hx
    exact (mem_level S _ x).mpr ⟨⟨x, hx, rfl⟩,
      fun v hv => hA x hx v fun ha => hv (hAS ha)⟩
  · intro x hx
    obtain ⟨⟨y, hy, he⟩, ht⟩ := (mem_level S _ x).mp hx
    have h1 (v) (hv : v ∈ S) : ideleGroupEquiv k F (y⁻¹ * x) v = 1 := by
      have heq : ideleGroupEquiv k F y v = ideleGroupEquiv k F x v := congrFun he ⟨v, hv⟩
      rw [map_mul, map_inv]
      change (ideleGroupEquiv k F y v)⁻¹ * ideleGroupEquiv k F x v = 1
      rw [heq, inv_mul_cancel]
    have hd : y⁻¹ * x ∈ level B ⊥ := by
      refine (mem_level B ⊥ _).mpr ⟨Subgroup.mem_bot.mpr (funext fun v => h1 v.1 (hBS v.2)), ?_⟩
      intro v _
      by_cases hv : v ∈ S
      · rw [h1 v hv]
        exact (localUnits v).one_mem
      · rw [map_mul, map_inv]
        exact (localUnits v).mul_mem ((localUnits v).inv_mem
          (hA y hy v fun ha => hv (hAS ha))) (ht v hv)
    simpa only [mul_inv_cancel_left] using L.mul_mem hy (hB hd)

end Classification

section Intersections
variable [DecidableEq (GlobalFunctionFieldPlace k F)]
  (S T : Finset (GlobalFunctionFieldPlace k F))
  (J : Subgroup (∀ v : S, v.1.localFieldˣ)) (L : Subgroup (∀ v : T, v.1.localFieldˣ))

theorem level_inf :
    level S J ⊓ level T L = level (S ∪ T) (productLevelInfFactor localUnits S T J L) := by
  unfold level
  rw [← Subgroup.comap_inf, productLevel_inf_eq]

theorem single_in_both {v : GlobalFunctionFieldPlace k F} (hv : v ∉ S ∪ T)
    {a : v.localFieldˣ} (ha : a ∈ localUnits v) :
    (ideleGroupEquiv k F).symm (RestrictedProduct.mulSingleMonoidHom localUnits v a) ∈
      level S J ⊓ level T L := by
  change ideleGroupEquiv k F ((ideleGroupEquiv k F).symm _) ∈
    productLevel localUnits S J ⊓ productLevel localUnits T L
  rw [MulEquiv.apply_symm_apply]
  exact mulSingle_mem_productLevel_inf localUnits S T J L hv ha

end Intersections

theorem ratFunc_X_not_mem (k : Type*) [Field k] [Finite k] :
    diagonalUnitsEmbedding (ratFunc_isGlobalFunctionField k inferInstance)
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero) ∉ integralUnits k (RatFunc k) := by
  intro h
  exact ratFunc_diagonal_X_not_integral k ((mem_integralUnits k _ _).mp h).1

end LB4Liuxiv.FunctionFieldIdeleTopology
end
end

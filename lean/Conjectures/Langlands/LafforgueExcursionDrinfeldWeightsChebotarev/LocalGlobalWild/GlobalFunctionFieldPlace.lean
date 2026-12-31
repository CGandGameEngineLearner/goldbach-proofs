
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.GlobalFunctionField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Closed places of a global function field
-/



noncomputable section

namespace LFInfra.LocalGlobalWild

/-- A nontrivial place of `F` trivial on `k`, represented by its valuation subring. -/
structure GlobalFunctionFieldPlace (k F : Type*) [Field k] [Field F] [Algebra k F] where
  valSubring : ValuationSubring F
  ne_top : valSubring ≠ ⊤
  isTrivialOn : valSubring.valuation.IsTrivialOn k

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace GlobalFunctionFieldPlace

variable (v : GlobalFunctionFieldPlace k F)

scoped instance instIsTrivialOn {k F : Type*} [Field k] [Field F] [Algebra k F] (v : GlobalFunctionFieldPlace k F) : v.valSubring.valuation.IsTrivialOn k := v.isTrivialOn

/-- The local ring inside the function field, before completion. -/
abbrev ringOfIntegers := v.valSubring

/-- The residue field of the local ring. -/
abbrev residueField := IsLocalRing.ResidueField v.valSubring

/-- Degree of a closed place over the full constant field. -/
def degree : ℕ := Module.finrank k v.residueField

end GlobalFunctionFieldPlace

open scoped LFInfra.LocalGlobalWild.GlobalFunctionFieldPlace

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

end LFInfra.LocalGlobalWild

namespace LFInfra.LocalGlobalWild.GlobalFunctionFieldPlace

open scoped LFInfra.LocalGlobalWild.GlobalFunctionFieldPlace

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable {Γ : Type*} [Group Γ]

theorem residueField_card (v : GlobalFunctionFieldPlace k F) (h : IsGlobalFunctionField k F) :
    Nat.card v.residueField = Nat.card k ^ v.degree := by
  have := finiteDimensional_residueField v h
  exact Module.natCard_eq_pow_finrank (K := k) (V := v.residueField)

end LFInfra.LocalGlobalWild.GlobalFunctionFieldPlace


import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.BaseChange
import Mathlib.FieldTheory.RatFunc.IntermediateField


open scoped LFInfra.LocalGlobalWild.GlobalFunctionFieldPlace



noncomputable section
namespace LFInfra.LocalGlobalWild

namespace Covers
open Polynomial IntermediateField LFInfra.LocalGlobalWild
open scoped IntermediateField.algebraAdjoinAdjoin Classical
variable {k : Type} [Field k] (f : k[X])

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def z := algebraMap k[X] (RatFunc k) f
set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
abbrev base := k⟮z f⟯

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem nonconstant (pos : 0 < f.natDegree) : ¬∃ a, z f = RatFunc.C a := by
  rintro ⟨a,h⟩
  have := congrArg RatFunc.intDegree h
  rw [z,RatFunc.intDegree_polynomial,RatFunc.intDegree_C] at this
  omega

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem size : Module.finrank (base f) (RatFunc k) = f.natDegree := by
  rw [base,RatFunc.finrank_eq_max_natDegree,z,RatFunc.num_algebraMap,RatFunc.denom_algebraMap]
  simp

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem separable (pos : 0 < f.natDegree) (der : derivative f ≠ 0) :
    Algebra.IsSeparable (base f) (RatFunc k) := by
  rw [← isSeparable_top,← RatFunc.IntermediateField.adjoin_X,isSeparable_adjoin_iff_isSeparable]
  rintro x (rfl : x = RatFunc.X)
  have irr := (z f).irreducible_minpolyX (nonconstant f pos)
  have sep : ((z f).minpolyX (base f)).Separable := by
    rw [separable_iff_derivative_ne_zero irr]
    have num : (z f).num = f := RatFunc.num_algebraMap f
    have den : (z f).denom = 1 := RatFunc.denom_algebraMap f
    unfold RatFunc.minpolyX
    rw [num,den,Polynomial.map_one,mul_one,derivative_sub,derivative_C,sub_zero,derivative_map]
    exact Polynomial.map_ne_zero der
  exact sep.of_dvd (minpoly.dvd _ _ ((z f).minpolyX_aeval_X))

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def equiv (pos : 0 < f.natDegree) : RatFunc k ≃ₐ[k] base f :=
  RatFunc.algEquivOfTranscendental (z f) ((z f).transcendental_of_ne_C (nonconstant f pos))

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- The order of every downstairs rational function scales by the same
factor. In particular the ramification index equals the extension degree. -/
theorem pole (pos : 0 < f.natDegree) (x : RatFunc k) :
    ((equiv f pos x).val).intDegree = x.intDegree * f.natDegree := by
  by_cases hx : x = 0
  · simp [hx]
  have eval (g : k[X]) : aeval (z f) g = z (g.comp f) := by
    unfold z
    rw [← RatFunc.aeval_X_left_eq_algebraMap,← RatFunc.aeval_X_left_eq_algebraMap,aeval_comp]
  have nz (g : k[X]) (hg : g ≠ 0) : aeval (z f) g ≠ 0 :=
    fun h => hg ((transcendental_iff_injective.mp
      ((z f).transcendental_of_ne_C (nonconstant f pos))) (h.trans (map_zero _).symm))
  change (RatFunc.algEquivOfTranscendental (z f) _ x : RatFunc k).intDegree = _
  rw [RatFunc.algEquivOfTranscendental_apply,RatFunc.intDegree_div
    (nz _ (RatFunc.num_ne_zero hx)) (nz _ x.denom_ne_zero),eval,eval]
  simp only [z,RatFunc.intDegree_polynomial,natDegree_comp,Nat.cast_mul]
  rw [RatFunc.intDegree,sub_mul]

variable [Finite k]

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem globalField (pos : 0 < f.natDegree) :
    letI : Algebra (RatFunc k) (base f) := (equiv f pos).toRingEquiv.toRingHom.toAlgebra
    IsGlobalFunctionField k (base f) := by
  let a := equiv f pos
  let : Algebra (RatFunc k) (base f) := a.toRingEquiv.toRingHom.toAlgebra
  have tower : IsScalarTower k (RatFunc k) (base f) :=
    IsScalarTower.of_algebraMap_eq fun x => (a.commutes x).symm
  have fin : FiniteDimensional (RatFunc k) (base f) :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) (base f)) a.surjective
  refine ⟨inferInstance,tower,fin,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := (ratFunc_isGlobalFunctionField k inferInstance).2.2.2 _
    (hx.algHom a.symm.toAlgHom)
  exact ⟨y,a.symm.injective ((a.symm.commutes y).trans hy)⟩

omit [Finite k] in
set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem place (pos : 0 < f.natDegree) :
    ∃ v : GlobalFunctionFieldPlace k (base f), Lies v (ratFuncInftyPlace k) := by
  let w := ratFuncInftyPlace k
  let A := w.valSubring.comap (algebraMap (base f) (RatFunc k))
  have ne : A ≠ ⊤ := by
    intro h
    have bad : AdjoinSimple.gen k (z f) ∈ A := h.symm ▸ ValuationSubring.mem_top _
    change (RatFunc.inftyValuation k) (z f) ≤ 1 at bad
    rw [RatFunc.inftyValuation_apply,z,
      RatFunc.inftyValuation.polynomial k (ne_zero_of_natDegree_gt pos)] at bad
    exact (not_lt.mpr bad) (by simpa using pos)
  have tr : A.valuation.IsTrivialOn k := by
    constructor
    intro a ha
    have mem (b : k) (hb : b ≠ 0) : algebraMap k (base f) b ∈ A := by
      change algebraMap (base f) (RatFunc k) (algebraMap k (base f) b) ∈ w.valSubring
      rw [← IsScalarTower.algebraMap_apply]
      exact (w.valSubring.valuation_le_one_iff _).mp (Valuation.IsTrivialOn.eq_one _ hb).le
    apply (A.valuation_eq_one_iff ⟨_,mem a ha⟩).mp
    exact isUnit_iff_exists_inv.mpr ⟨⟨_,mem _ (inv_ne_zero ha)⟩,Subtype.ext
      ((map_mul (algebraMap k (base f)) a a⁻¹).symm.trans (by rw [mul_inv_cancel₀ ha,map_one]; rfl))⟩
  exact ⟨⟨A,ne,tr⟩,fun _ => Iff.rfl⟩

end Covers

end LFInfra.LocalGlobalWild
end

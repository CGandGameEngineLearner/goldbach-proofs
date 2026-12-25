import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U06SmoothCoreA
import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/{Basic,Arc,ParamsLinear}.lean -/
section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.AV

variable (X : AV)

@[simp] theorem coord_zero_den : X.coord 0 X.den = 1 :=
  (X.toPV.normalized 0).choose_spec.1

/-- Linear parameters at the identity. -/
structure Params where
  mat : Fin X.g → X.ι → ℂ
  center : ∀ a, ∑ j, mat a j * X.coord 0 j = 0
  sep : ∀ v ∈ X.toPV.tangent 0 X.den, (∀ a, ∑ j, mat a j * v j = 0) → v = 0

namespace Params

variable {X} (p : X.Params)

/-- Parameter values. Used where denominator coordinate is nonzero. -/
def eval (x : X) (a : Fin X.g) : ℂ :=
  ∑ j, p.mat a j * (X.coord x j / X.coord x X.den)

@[simp] theorem eval_zero : p.eval 0 = 0 := by
  funext a
  simp [eval, p.center]

/-- Parameters regular at a center: denominator nonzero and parameters
separate tangent vectors. -/
def Reg (x : X) : Prop :=
  X.coord x X.den ≠ 0 ∧
    ∀ v ∈ X.toPV.tangent x X.den, (∀ a, ∑ j, p.mat a j * v j = 0) → v = 0

theorem reg_zero : p.Reg 0 :=
  ⟨by simp, p.sep⟩

/-- Coefficients defined over a subfield. -/
def Defined (F : IntermediateField ℚ ℂ) : Prop :=
  ∀ a j, p.mat a j ∈ F

theorem Defined.mono {p : X.Params} {F K : IntermediateField ℚ ℂ} (h : p.Defined F)
    (hle : F ≤ K) : p.Defined K :=
  fun a j => hle (h a j)

/-- Parameter values on infinitesimal points (in the identity chart). -/
def evalInf {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    (ξ : X.toPV.Inf R) (a : Fin X.g) : R :=
  ∑ j, algebraMap ℂ R (p.mat a j) * ξ.aff X.den j

/-- An arc centered at `x` parametrized by the coordinates `p`. -/
def IsArc (x : X) (ξ : X.toPV.Arc (Fin X.g)) : Prop :=
  ξ.base = x ∧ ∀ a, p.evalInf ξ a = MvPowerSeries.X a + MvPowerSeries.C (p.eval x a)

open Classical in
/-- Formal inverse arc at `x`. Used when the parameters are regular there. -/
def arc (x : X) : X.toPV.Arc (Fin X.g) :=
  if h : ∃ ξ, p.IsArc x ξ then h.choose else X.toPV.lift x

@[simp] theorem arc_base (x : X) : (p.arc x).base = x := by
  unfold arc
  split
  · rename_i h
    exact h.choose_spec.1
  · rfl

end Params
end AV

/-- Smoothness theorems for abelian varieties. -/
class SmoothKit : Prop where
  dim (X : AV) (x : X) (i : X.ι) : X.coord x i ≠ 0 →
    Module.finrank ℂ (X.toPV.tangent x i) = X.g
  exists_arc {X : AV} (p : X.Params) (x : X) : p.Reg x → ∃ ξ, p.IsArc x ξ

namespace AV

variable [SmoothKit]

theorem finrank_tangent (X : AV) {x : X} {i : X.ι} (hne : X.coord x i ≠ 0) :
    Module.finrank ℂ (X.toPV.tangent x i) = X.g :=
  SmoothKit.dim X x i hne

namespace Params

variable {X : AV} (p : X.Params)

theorem evalInf_arc {x : X} (hx : p.Reg x) (a : Fin X.g) :
    p.evalInf (p.arc x) a = MvPowerSeries.X a + MvPowerSeries.C (p.eval x a) := by
  have h := SmoothKit.exists_arc p x hx
  rw [arc, dite_eq_left h]
  exact h.choose_spec.2 a

theorem evalInf_arc_zero (a : Fin X.g) :
    p.evalInf (p.arc 0) a = MvPowerSeries.X a := by
  rw [p.evalInf_arc p.reg_zero, p.eval_zero]
  simp

end Params
end AV

namespace AV

instance params_nonempty (X : AV) : Nonempty X.Params := by
  let e : (X.toPV.tangent 0 X.den) ≃ₗ[ℂ] (Fin X.g → ℂ) := (Module.finBasis ℂ _).equivFun
  obtain ⟨g, hg⟩ := e.toLinearMap.exists_extend
  let f := g - (LinearMap.proj X.den).smulRight (g (X.coord 0))
  have hf (v : X.ι → ℂ) : f v = g v - v X.den • g (X.coord 0) := rfl
  refine ⟨⟨LinearMap.toMatrix' f, ?_, ?_⟩⟩
  · intro a
    change (LinearMap.toMatrix' f).mulVec (X.coord 0) a = 0
    rw [LinearMap.toMatrix'_mulVec, hf, X.coord_zero_den, one_smul, sub_self]
    rfl
  · intro v hv h
    have h' : (LinearMap.toMatrix' f).mulVec v = 0 := funext h
    rw [LinearMap.toMatrix'_mulVec, hf, (X.toPV.mem_tangent.mp hv).1, zero_smul, sub_zero] at h'
    have he : (⟨v, hv⟩ : X.toPV.tangent 0 X.den) = 0 := by
      apply e.injective
      rw [map_zero]
      change e.toLinearMap _ = 0
      rw [← hg]
      exact h'
    exact congrArg Subtype.val he

namespace Params

variable {X : AV} (p : X.Params)

/-- The linear map defined by the parameter matrix. -/
def lin : (X.ι → ℂ) →ₗ[ℂ] (Fin X.g → ℂ) :=
  Matrix.toLin' p.mat

lemma lin_apply (v : X.ι → ℂ) (a : Fin X.g) :
    p.lin v a = ∑ j, p.mat a j * v j := rfl

lemma reg_iff_injective {x : X} (hx : X.coord x X.den ≠ 0) :
    p.Reg x ↔ Function.Injective (p.lin.comp (X.toPV.tangent x X.den).subtype) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h v hv
    exact Subtype.ext (h.2 _ v.property (congrFun hv))
  · intro h
    exact ⟨hx, fun v hv he => congrArg Subtype.val (h ⟨v,hv⟩ (funext he))⟩

lemma reg_iff_surjective {x : X} (hx : X.coord x X.den ≠ 0)
    (hdim : Module.finrank ℂ (X.toPV.tangent x X.den) = X.g) :
    p.Reg x ↔ Function.Surjective (p.lin.comp (X.toPV.tangent x X.den).subtype) := by
  rw [p.reg_iff_injective hx,
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])]

lemma reg_iff_exists {x : X} (hx : X.coord x X.den ≠ 0)
    (hdim : Module.finrank ℂ (X.toPV.tangent x X.den) = X.g) :
    p.Reg x ↔ ∀ z, ∃ v ∈ X.toPV.tangent x X.den, p.lin v = z := by
  rw [p.reg_iff_surjective hx hdim]
  simp only [Function.Surjective, Subtype.exists, LinearMap.comp_apply, Submodule.coe_subtype, exists_prop]

end Params
end AV
end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

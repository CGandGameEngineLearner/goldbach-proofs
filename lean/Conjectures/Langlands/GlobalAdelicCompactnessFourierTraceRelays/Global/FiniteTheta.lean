import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.BigTheta
import Mathlib.RepresentationTheory.Maschke

namespace LanglandsBCKit.GlobalInterfaces

/-! A finite-group occurrence test. A nonzero irreducible summand
of a given weight survives passage to the big theta quotient. -/

noncomputable section
namespace LanglandsBCGlobal.Theta

open Representation
open scoped TensorProduct
universe u v w
variable {G : Type u} {H : Type v} [Group G] [Group H]
  {V X : Type w} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {Ω : Representation ℂ (G × H) V} {π : Representation ℂ G X}

def evaluate (p : (left Ω).IntertwiningMap π) : Space Ω π.dual →ₗ[ℂ] ℂ :=
  Coinvariants.lift _ (TensorProduct.lift ((Module.Dual.eval ℂ X).comp p.toLinearMap)) (by
    intro g
    apply TensorProduct.ext'
    intro v x
    change TensorProduct.lift ((Module.Dual.eval ℂ X).comp p.toLinearMap)
      (TensorProduct.map (left Ω g) (π.dual g) (v ⊗ₜ[ℂ] x)) = _
    rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    change x (π g⁻¹ (p (left Ω g v))) = x (p v)
    rw [p.isIntertwining, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl)

theorem evaluatePair (p : (left Ω).IntertwiningMap π) (v : V) (x : Module.Dual ℂ X) :
    evaluate p (pair Ω π.dual v x) = x (p v) :=
  TensorProduct.lift.tmul (f' := (Module.Dual.eval ℂ X).comp p.toLinearMap) v x

variable [Finite G] [π.IsIrreducible] (f : π.IntertwiningMap (left Ω))

theorem retract (hf : f ≠ 0) :
    ∃ p : (left Ω).IntertwiningMap π, ∀ x, p (f x) = x := by
  have inj := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  obtain ⟨r, hr⟩ := MonoidAlgebra.exists_leftInverse_of_injective
    (IntertwiningMap.equivLinearMapAsModule _ _ f) (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨(IntertwiningMap.equivLinearMapAsModule _ _).symm r, fun x =>
    congrArg π.asModuleEquiv (LinearMap.congr_fun hr (π.asModuleEquiv.symm x))⟩

theorem nonzeroPair (hf : f ≠ 0) : ∃ y x, pair Ω π.dual (f y) x ≠ 0 := by
  obtain ⟨p, hp⟩ := retract f hf
  have hn : ∃ y, y ≠ (0 : X) := by
    by_contra! h
    apply hf
    exact IntertwiningMap.ext (LinearMap.ext fun y => by rw [h y, map_zero]; rfl)
  obtain ⟨y, hy⟩ := hn
  obtain ⟨x, hx⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  refine ⟨y, x, fun he => ?_⟩
  have h := evaluatePair p (f y) x
  rw [he, map_zero, hp, hx] at h
  exact zero_ne_one h

theorem weightSurvives {T : Type*} (i : T → H) (χ : T → ℂ)
    (hf : f ≠ 0) (hw : ∀ y t, right Ω (i t) (f y) = χ t • f y) :
    ∃ z : Space Ω π.dual, z ≠ 0 ∧ ∀ t, big Ω π.dual (i t) z = χ t • z := by
  obtain ⟨y, x, hx⟩ := nonzeroPair f hf
  refine ⟨_, hx, fun t => ?_⟩
  rw [bigPair, hw, pair, pair, ← TensorProduct.smul_tmul', map_smul]

end LanglandsBCGlobal.Theta
end

end LanglandsBCKit.GlobalInterfaces

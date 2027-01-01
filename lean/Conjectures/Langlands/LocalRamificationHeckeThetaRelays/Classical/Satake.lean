import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.Frobenius
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.Split
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Determinant

namespace LanglandsBCKit.LocalInterfaces

/-! Trace and determinant of a split target descend through vertical
isomorphisms. Rank two only needs these two observables at good places. -/

noncomputable section
namespace LanglandsBCLocal.Parameters

variable {Γ W L V : Type*} [Group Γ] [Group W] [Group L] [AddCommGroup V] [Module ℂ V]
  {b : Γ →* W} {p : L →* W}

def matrix (A : Lifts (splitProjection V W) b) (γ : Γ) : Module.End ℂ V :=
  (read A γ).1.val

theorem conjugateMatrix {A B : Lifts (splitProjection V W) b} (e : label A = label B)
    (γ : Γ) : ∃ u : (Module.End ℂ V)ˣ, u.val * matrix A γ * u⁻¹.val = matrix B γ := by
  obtain ⟨x, hx⟩ := (labelEq A B).mp e
  refine ⟨x.val.1, ?_⟩
  have h : x.val.1.val * matrix A γ = matrix B γ * x.val.1.val :=
    congrArg Units.val (congrArg Prod.fst (hx γ))
  rw [h, mul_assoc, Units.mul_inv, mul_one]

def invariants (γ : Γ) : Classes (splitProjection V W) b → ℂ × ℂ :=
  Quotient.lift (fun A => (LinearMap.trace ℂ V (matrix A γ), LinearMap.det (matrix A γ)))
    (fun A B h => by
      obtain ⟨u, hu⟩ := conjugateMatrix (A := A) (B := B) (Quotient.sound h) γ
      rw [← hu, LinearMap.trace_conj]
      exact Prod.ext rfl (LinearMap.det_conj _ (LinearMap.GeneralLinearGroup.toLinearEquiv u)).symm)

abbrev Plane := ℂ × ℂ

def transfer (f : L →* (Module.End ℂ Plane)ˣ × W)
    (hf : (splitProjection Plane W).comp f = p) {w : W}
    (x : Classes p (zpowersHom W w)) :=
  invariants (Multiplicative.ofAdd 1) (onClasses (push _ f hf) x)

theorem transferWith {f g : L →* (Module.End ℂ Plane)ˣ × W}
    (hf : (splitProjection Plane W).comp f = p) (hg : (splitProjection Plane W).comp g = p)
    (u : (splitProjection Plane W).ker) (hu : ∀ x, u.val * f x = g x * u.val)
    {w : W} (x : Classes p (zpowersHom W w)) :
    transfer f hf x = transfer g hg x := by
  rw [transfer, transfer, transferIndependent hf hg u hu]

theorem transferFrobenius {G : Type*} [Group G] (φ : W →* MulAut G)
    (f : G ⋊[φ] W →* (Module.End ℂ Plane)ˣ × W)
    (hf : (splitProjection Plane W).comp f = SemidirectProduct.rightHom)
    (w : W) (t : G) :
    transfer f hf (label (frobenius φ w t)) =
      (LinearMap.trace ℂ Plane (f ⟨t,w⟩).1.val, LinearMap.det (f ⟨t,w⟩).1.val) := by
  change (LinearMap.trace ℂ Plane (matrix ((push _ f hf).obj (frobenius φ w t))
    (Multiplicative.ofAdd 1)), LinearMap.det (matrix ((push _ f hf).obj
      (frobenius φ w t)) (Multiplicative.ofAdd 1))) = _
  rw [matrix, readPush, MonoidHom.comp_apply, generator]

end LanglandsBCLocal.Parameters
end

end LanglandsBCKit.LocalInterfaces

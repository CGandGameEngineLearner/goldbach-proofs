import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.FiniteDescent
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.LatticeCharacter

namespace LanglandsBCKit.GlobalInterfaces

/-! An everywhere integral finite component contributes the trivial factor.
There is no choice of a preferred generator of the inverse different here. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain HeightOneSpectrum Topology
open scoped NumberField.AdeleRing RestrictedProduct
variable (K : Type*) [Field K] [NumberField K]

variable (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K))

def circlePhase : AdditiveSpace K →+ Phase :=
  descend K (phase K i) (phaseIntegral K i)

theorem circlePhaseContinuous : Continuous (circlePhase K i) :=
  descendContinuous K _ _ (continuousPhase K i)

theorem circlePhaseOnto : Function.Surjective (circlePhase K i) :=
  descendOnto K _ _ (phaseOnto K i)

def character : AddChar (AdditiveSpace K) ℂ where
  toFun x := (AddCircle.toCircle (circlePhase K i x) : ℂ)
  map_zero_eq_one' := by rw [map_zero,AddCircle.toCircle_zero,Circle.coe_one]
  map_add_eq_mul' x y := by rw [map_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem characterContinuous : Continuous (character K i) :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (circlePhaseContinuous K i))

theorem characterOnto (u : Circle) : ∃ x, character K i x = (u : ℂ) := by
  obtain ⟨y,hy⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).surjective u
  obtain ⟨x,hx⟩ := circlePhaseOnto K i y
  refine ⟨x,?_⟩
  change (AddCircle.toCircle (circlePhase K i x) : ℂ) = _
  rw [hx, ← AddCircle.homeomorphCircle_apply one_ne_zero,hy]

theorem characterNontrivial : character K i ≠ 0 := by
  intro h
  obtain ⟨x,hx⟩ := characterOnto K i (-1)
  rw [h,AddChar.zero_apply,Circle.coe_neg,Circle.coe_one] at hx
  norm_num at hx

theorem characterExists :
    ∃ ψ : AddChar (AdditiveSpace K) ℂ, Continuous ψ ∧ ψ ≠ 0 ∧ ∀ u : Circle, ∃ x, ψ x = (u : ℂ) := by
  let i : Module.Free.ChooseBasisIndex ℤ (𝓞 K) := Classical.choice inferInstance
  exact ⟨character K i,characterContinuous K i,characterNontrivial K i,characterOnto K i⟩

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces

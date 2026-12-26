import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Place

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open scoped NNReal Pointwise
namespace Places
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H J : IntermediateField K (L K)} [NumberField M] [NumberField H] [NumberField J]
  [Normal K H] [Normal K J] {m q D : ℕ} {β : H}
variable {v : Place K}

variable {F : Type} [Field F] [NumberField F] [Algebra K F]
abbrev S (F : Type) [Field F] [NumberField F] (D : ℕ) :=
  {w : Place F // (D:𝓞 F) ∈ w.asIdeal}

lemma finiteS (F : Type) [Field F] [NumberField F] (hD : D ≠ 0) : Finite (S F D) := by
  have h := Ideal.finite_factors (R:=𝓞 F)
    (mt Ideal.span_singleton_eq_bot.mp (show (D : 𝓞 F) ≠ 0 by exact_mod_cast hD))
  simp_rw [Ideal.dvd_span_singleton] at h
  exact h.to_subtype

def push (γ : GalH K F) (w : S F D) : S F D := by
  refine ⟨⟨γ • w.val.asIdeal, inferInstance, ?_⟩, ?_⟩
  · intro h
    have t := congrArg (γ⁻¹ • ·) h
    rw [inv_smul_smul,smul_bot] at t
    exact w.val.ne_bot t
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : γ⁻¹ • (D:𝓞 F) = (D:𝓞 F) := map_natCast (MulSemiringAction.toRingHom _ _ γ⁻¹) D
  rw [e]
  exact w.property

lemma push_ideal (γ : GalH K F) (w : S F D) :
    (push γ w).val.asIdeal = γ • w.val.asIdeal := rfl

lemma push_mul (σ τ : GalH K F) (w : S F D) : push (σ*τ) w = push σ (push τ w) :=
  Subtype.ext (HeightOneSpectrum.ext (mul_smul ..))

lemma push_one (w : S F D) : push (1 : GalH K F) w = w :=
  Subtype.ext (HeightOneSpectrum.ext (one_smul _ _))
end Places

end
end SelOrder

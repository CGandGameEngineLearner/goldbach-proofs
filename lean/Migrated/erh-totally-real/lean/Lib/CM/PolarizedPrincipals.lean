import Lib.CM.ReflexPolarization
import Lib.ClassField.Places.Ideles
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-! # Polarized principal finite ideles

The global CM scalars with rational similitude factor meet the integral
finite ideles in a finite set. Their image is discrete and closed, as in
Milne, Complex Multiplication, Lemma 9.13. -/

noncomputable section
open NumberField Set
open scoped Classical

namespace New.CMType
variable (E : Type) [Field E] [CMType E]

/-- Global CM scalars whose product with their conjugate is rational. -/
def polarizedScalars : Subgroup Eˣ :=
  ((Units.map (algebraMap ℚ E).toMonoidHom).range).comap
    ((MonoidHom.id Eˣ) * Units.map (starRingEnd E).toMonoidHom)

def polarizedPrincipals : Subgroup (𝔸f E)ˣ := (polarizedScalars E).map principalIdele

theorem reflexNorm_mem_polarizedScalars (baseEmb : E →ₐ[ℚ] galoisClosureC E) (x : (reflexField E)ˣ) :
    x.map (reflexNorm E baseEmb) ∈ polarizedScalars E :=
  ⟨x.map (Algebra.norm ℚ),Units.ext (reflexNorm_mul_star E baseEmb x.val).symm⟩

theorem finite_integral_polarizedPrincipals :
    ((idelesUnitOff (K := E) ∅ : Set (𝔸f E)ˣ) ∩ (polarizedPrincipals E : Set (𝔸f E)ˣ)).Finite := by
  apply Set.Finite.of_finite_image (f := Units.val) _ Units.val_injective.injOn
  apply ((Embeddings.finite_of_norm_le E ℂ 1).image (algebraMap E (𝔸f E))).subset
  rintro _ ⟨_,⟨hu,x,⟨r,hr⟩,rfl⟩,rfl⟩
  rw [idelesUnitOff_empty] at hu
  let u : (𝓞 E)ˣ := {
    val := ⟨x.val,algebraMap_mem_Ô.mp hu.1⟩
    inv := ⟨(x⁻¹).val,algebraMap_mem_Ô.mp hu.2⟩
    val_inv := Subtype.ext x.val_inv
    inv_val := Subtype.ext x.inv_val }
  have hm : algebraMap ℚ E r.val = x.val * star x.val := congrArg Units.val hr
  have hnorm := NumberField.Units.norm E (u * star u)
  change |Algebra.norm ℚ (x.val * star x.val)| = 1 at hnorm
  rw [← hm, Algebra.norm_algebraMap, abs_pow_eq_one _ Module.finrank_pos.ne'] at hnorm
  refine ⟨x.val,⟨u.val.property,fun φ ↦ ?_⟩,rfl⟩
  have hv := congrArg (fun z : E ↦ ‖φ z‖) hm
  simp only [RingHom.map_rat_algebraMap, map_mul, norm_mul, map_star_complex, norm_star] at hv
  change ‖(r.val : ℂ)‖ = ‖φ x.val‖ * ‖φ x.val‖ at hv
  rw [Complex.norm_ratCast, show |(r.val : ℝ)| = 1 by exact_mod_cast hnorm] at hv
  nlinarith [norm_nonneg (φ x.val)]

/-- Rational polarized scalars are discrete even in the full finite idele group. -/
instance : DiscreteTopology (polarizedPrincipals E) := by
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  let U := idelesUnitOff (K := E) ∅
  let V := ((↑) : polarizedPrincipals E → (𝔸f E)ˣ) ⁻¹' U
  have ho : IsOpen V := (isOpen_idelesUnitOff ∅).preimage continuous_subtype_val
  apply isOpen_singleton_of_finite_mem_nhds 1 (ho.mem_nhds (one_mem U))
  apply Set.Finite.of_finite_image (f := ((↑) : polarizedPrincipals E → (𝔸f E)ˣ)) _
    Subtype.val_injective.injOn
  exact (finite_integral_polarizedPrincipals E).subset fun _ ⟨y,hy,h⟩ ↦ h ▸ ⟨hy,y.property⟩

theorem isClosed_polarizedPrincipals : IsClosed (polarizedPrincipals E : Set (𝔸f E)ˣ) :=
  Subgroup.isClosed_of_discreteTopology

end New.CMType

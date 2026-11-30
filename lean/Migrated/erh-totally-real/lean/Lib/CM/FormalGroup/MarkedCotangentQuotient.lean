import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The marked cotangent quotient of an integral CM action

For a cotangent lattice `Ω`, a CM action `ρ`, and a mark `χ`, impose
`ρ(b)ω = χ(b)ω`, then divide out torsion over the coefficient domain.
The dual of the resulting surjection identifies exactly the integral CM
eigentangents. Over a PID, a finite lattice with generic multiplicity one
admits a primitive tangent pairing to one with an integral differential.
-/

noncomputable section

namespace New.MarkedCotangent

variable {R S Ω : Type*} [CommRing R] [AddCommGroup Ω] [Module R Ω]
    (ρ : S → Module.End R Ω) (χ : S → R)

/-- The differences imposing the full CM character on cotangent vectors. -/
def relations : Submodule R Ω :=
  Submodule.span R (Set.range fun bw : S × Ω ↦ ρ bw.1 bw.2 - χ bw.1 • bw.2)

/-- The character quotient before discarding torsion. -/
abbrev Raw := Ω ⧸ relations ρ χ

/-- The integral marked cotangent line when the generic multiplicity is one. -/
abbrev Quotient := Raw ρ χ ⧸ Submodule.torsion R (Raw ρ χ)

/-- The natural surjection from the original cotangent lattice. -/
def quotientMap : Ω →ₗ[R] Quotient ρ χ :=
  (Submodule.torsion R (Raw ρ χ)).mkQ.comp (relations ρ χ).mkQ

theorem quotientMap_surjective : Function.Surjective (quotientMap ρ χ) :=
  (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)

theorem quotientMap_action (b : S) (ω : Ω) :
    quotientMap ρ χ (ρ b ω) = χ b • quotientMap ρ χ ω := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  have h : ρ b ω - χ b • ω ∈ relations ρ χ := Submodule.subset_span ⟨(b, ω), rfl⟩
  change (Submodule.torsion R _).mkQ ((relations ρ χ).mkQ _) = 0
  have hz : (relations ρ χ).mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h
  rw [hz, map_zero]

/-- Tangents factor through the dual of the torsion-free quotient exactly when
they satisfy the CM equations on the whole integral cotangent lattice. -/
theorem mem_dual_range_iff [IsDomain R] (D : Module.Dual R Ω) :
    D ∈ (quotientMap ρ χ).dualMap.range ↔ ∀ b ω, D (ρ b ω) = χ b * D ω := by
  constructor
  · rintro ⟨d, rfl⟩ b ω
    change d (quotientMap ρ χ (ρ b ω)) = _
    rw [quotientMap_action, map_smul]
    rfl
  · intro h
    have hrel : relations ρ χ ≤ LinearMap.ker D := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨b, ω⟩, rfl⟩
      change D (ρ b ω - χ b • ω) = 0
      rw [map_sub, map_smul, smul_eq_mul, h, sub_self]
    let d := (relations ρ χ).liftQ D hrel
    refine ⟨(Submodule.torsion R _).liftQ d ?_, rfl⟩
    rintro x ⟨r, hr⟩
    have hzero : (r : R) * d x = 0 := by
      simpa using congrArg d (show (r : R) • x = 0 from hr)
    exact (mul_eq_zero.mp hzero).resolve_left (nonZeroDivisors.coe_ne_zero r)

open scoped TensorProduct nonZeroDivisors

/-- The rank input is the multiplicity after passage to the fraction field,
even when the raw integral character quotient has torsion. -/
theorem genericMultiplicity (K : Type*) [Field K] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] :
    Module.finrank K (K ⊗[R] Raw ρ χ) = Module.finrank R (Raw ρ χ) :=
  (IsLocalization.finrank_eq K R⁰ le_rfl).trans
    (IsLocalizedModule.finrank_eq R⁰ (TensorProduct.mk R K (Raw ρ χ) 1) le_rfl)

/-- Over a PID the generic multiplicity of the character determines the
integral rank after torsion removal. -/
def lineCoordinate [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R Ω]
    (h : Module.finrank R (Raw ρ χ) = 1) : Quotient ρ χ ≃ₗ[R] R :=
  (Module.nonempty_linearEquiv_of_finrank_eq_one <|
    (finrank_quotient_eq_of_le_torsion (le_refl (Submodule.torsion R (Raw ρ χ)))).trans h).some.symm

/-- The chosen generator of the quotient dual is primitive in the *ambient*
integral tangent lattice. Every CM eigentangent is a scalar multiple of it. -/
theorem exists_primitive_tangent [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R Ω]
    (h : Module.finrank R (Raw ρ χ) = 1) :
    ∃ (D : Module.Dual R Ω) (ω : Ω), D ω = 1 ∧
      (∀ b x, D (ρ b x) = χ b * D x) ∧
      ∀ F : Module.Dual R Ω, (∀ b x, F (ρ b x) = χ b * F x) ↔ F = F ω • D := by
  let e := lineCoordinate ρ χ h
  let D := (quotientMap ρ χ).dualMap e.toLinearMap
  obtain ⟨ω, hω⟩ := quotientMap_surjective ρ χ (e.symm 1)
  have hone : D ω = 1 := by change e (quotientMap ρ χ ω) = 1; simp [hω]
  have heig := (mem_dual_range_iff ρ χ D).mp ⟨_, rfl⟩
  refine ⟨D, ω, hone, heig, fun F ↦ ⟨fun hF ↦ ?_, fun hF b x ↦ ?_⟩⟩
  · obtain ⟨f, rfl⟩ := (mem_dual_range_iff ρ χ F).mpr hF
    ext x
    have hx : quotientMap ρ χ x = D x • quotientMap ρ χ ω := by
      apply e.injective
      rw [map_smul, hω, e.apply_symm_apply, smul_eq_mul, mul_one]
      rfl
    change f (quotientMap ρ χ x) = f (quotientMap ρ χ ω) * D x
    rw [hx, map_smul, smul_eq_mul, mul_comm]
  · conv_lhs => rw [hF]
    conv_rhs => arg 2; rw [hF]
    simp only [LinearMap.smul_apply, smul_eq_mul, heig]
    exact mul_left_comm _ _ _

end New.MarkedCotangent

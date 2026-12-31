
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! Character projectors and the multiplicity-one coefficient. Only the subgroup
needs to be finite. No choice of invariant Hermitian form enters the construction. -/


noncomputable section
namespace LFInfra.WhittakerBessel

open Module LinearMap

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) {U : Subgroup G} (ψ : U →* ℂˣ) [Fintype U]

/-- Normalized character average. -/
def projection : Module.End ℂ V :=
  (Fintype.card U : ℂ)⁻¹ • ∑ u : U, (ψ u : ℂ)⁻¹ • ρ u

lemma projection_left (u : U) :
    ρ u * projection ρ ψ = (ψ u : ℂ) • projection ρ ψ := by
  unfold projection
  rw [mul_smul_comm, smul_comm (ψ u : ℂ), Finset.mul_sum, Finset.smul_sum (r := (ψ u : ℂ))]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun t => ?_
  rw [mul_smul_comm, ← map_mul, show Equiv.mulLeft u t = u * t from rfl, Subgroup.coe_mul,
    map_mul ψ, Units.val_mul, smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (ψ u).ne_zero,
    one_mul]

lemma projection_right (u : U) :
    projection ρ ψ * ρ u = (ψ u : ℂ) • projection ρ ψ := by
  unfold projection
  rw [smul_mul_assoc, smul_comm (ψ u : ℂ), Finset.sum_mul, Finset.smul_sum (r := (ψ u : ℂ))]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun t => ?_
  rw [smul_mul_assoc, ← map_mul, show Equiv.mulRight u t = t * u from rfl, Subgroup.coe_mul,
    map_mul ψ, Units.val_mul, mul_comm (ψ t : ℂ), smul_smul, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ (ψ u).ne_zero, one_mul]

lemma projection_fixes (v : V) (hv : ∀ u : U, ρ u v = (ψ u : ℂ) • v) :
    projection ρ ψ v = v := by
  simp only [projection, LinearMap.smul_apply, LinearMap.sum_apply, hv,
    inv_smul_smul₀ (Units.ne_zero _), Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _

theorem mem_range_projection (v : V) :
    v ∈ range (projection ρ ψ) ↔ ∀ u : U, ρ u v = (ψ u : ℂ) • v := by
  constructor
  · rintro ⟨w, rfl⟩ u
    exact LinearMap.congr_fun (projection_left ρ ψ u) w
  · exact fun h => ⟨v, projection_fixes ρ ψ v h⟩

theorem isProj_projection : IsProj (range (projection ρ ψ)) (projection ρ ψ) :=
  ⟨fun v => ⟨v, rfl⟩, fun v hv => projection_fixes ρ ψ v
    ((mem_range_projection ρ ψ v).mp hv)⟩

theorem projection_idempotent : projection ρ ψ * projection ρ ψ = projection ρ ψ :=
  LinearMap.ext fun v => (isProj_projection ρ ψ).2 _ ⟨v, rfl⟩

/-- Multiplicity of the prescribed weight in the restriction is exactly one. -/
def MultiplicityOne : Prop := finrank ℂ (range (projection ρ ψ)) = 1

variable [FiniteDimensional ℂ V]

def bessel (g : G) : ℂ := trace ℂ V (ρ g * projection ρ ψ)

theorem bessel_one (m : MultiplicityOne ρ ψ) : bessel ρ ψ 1 = 1 := by
  rw [bessel, map_one, one_mul, (isProj_projection ρ ψ).trace, show finrank ℂ _ = 1 from m,
    Nat.cast_one]

omit [FiniteDimensional ℂ V] in
theorem bessel_equivariant (u v : U) (g : G) :
    bessel ρ ψ (u * g * v) = (ψ u : ℂ) * (ψ v : ℂ) * bessel ρ ψ g := by
  unfold bessel
  rw [map_mul ρ, map_mul ρ, mul_assoc, projection_left, mul_smul_comm, map_smul,
    trace_mul_cycle ℂ, projection_right, smul_mul_assoc, map_smul, trace_mul_comm ℂ,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm (ψ v : ℂ)]

omit [FiniteDimensional ℂ V] in
/-- Factor a rank-one map through its range. -/
lemma rank_one_factor (P : Module.End ℂ V) (h : finrank ℂ (range P) = 1) :
    ∃ (f : V →ₗ[ℂ] ℂ) (v : V), P = f.smulRight v := by
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one h
  refine ⟨e.symm.toLinearMap.comp P.rangeRestrict, (e 1).val, ?_⟩
  ext w
  change (P.rangeRestrict w).val = (e.symm (P.rangeRestrict w) • e 1).val
  rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]

lemma trace_mul_rank_one (A : Module.End ℂ V) (f : V →ₗ[ℂ] ℂ) (v : V) :
    trace ℂ V (A * f.smulRight v) = f (A v) := by
  rw [show A * f.smulRight v = f.smulRight (A v) from
    LinearMap.ext fun w => map_smul A (f w) v, trace_smulRight]

theorem projection_sandwich (m : MultiplicityOne ρ ψ) (g : G) :
    projection ρ ψ * ρ g * projection ρ ψ = bessel ρ ψ g • projection ρ ψ := by
  obtain ⟨f, v, h⟩ := rank_one_factor (projection ρ ψ) m
  rw [bessel, h, trace_mul_rank_one]
  ext w
  simp only [mul_apply_eq_comp, smulRight_apply, map_smul, LinearMap.smul_apply,
    smul_smul, mul_comm (f w)]

end LFInfra.WhittakerBessel

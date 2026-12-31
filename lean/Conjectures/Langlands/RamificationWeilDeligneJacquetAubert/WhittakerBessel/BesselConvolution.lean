
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.WhittakerBessel.WhittakerBessel
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Counting convolution. The unnormalized sum on Hom gives the dimension factor
by taking a trace, and gives zero between inequivalent irreducibles. -/


noncomputable section
namespace LFInfra.WhittakerBessel
open LinearMap Module Representation

variable {G V W : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

/-- Sum over the conjugation action on Hom, with the target action on the left. -/
def intertwinerSum (A : W →ₗ[ℂ] V) : IntertwiningMap σ ρ where
  toLinearMap := ∑ x : G, ρ x⁻¹ ∘ₗ A ∘ₗ σ x
  isIntertwining' g := by
    ext w
    simp only [comp_apply, LinearMap.sum_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun x => ?_
    rw [show Equiv.mulRight g x = x * g from rfl, map_mul σ, mul_apply_eq_comp,
      mul_inv_rev, map_mul ρ, mul_apply_eq_comp, ← mul_apply_eq_comp (ρ g),
      ← map_mul ρ, mul_inv_cancel, map_one, one_apply_eq_self]

lemma coefficient_sum (f : V →ₗ[ℂ] ℂ) (v : V) (k : W →ₗ[ℂ] ℂ) (w : W) (g h : G) :
    (∑ x : G, f (ρ (g * x⁻¹) v) * k (σ (x * h) w)) =
      f (ρ g ((intertwinerSum ρ σ (k.smulRight v)).toLinearMap (σ h w))) := by
  simp only [intertwinerSum, IntertwiningMap.toLinearMap_mk, LinearMap.sum_apply,
    comp_apply, map_sum, smulRight_apply, map_smul, smul_eq_mul, map_mul ρ, map_mul σ,
    mul_apply_eq_comp]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma trace_intertwinerSum (A : Module.End ℂ V) :
    trace ℂ V (intertwinerSum ρ ρ A).toLinearMap = Fintype.card G * trace ℂ V A := by
  change trace ℂ V (∑ x : G, ρ x⁻¹ * (A * ρ x)) = _
  rw [map_sum]
  have each (x : G) : trace ℂ V (ρ x⁻¹ * (A * ρ x)) = trace ℂ V A := by
    rw [trace_mul_cycle' ℂ, ← mul_assoc, ← map_mul ρ, mul_inv_cancel, map_one, one_mul]
  simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma trace_coefficients {ι : Type*} [Fintype ι] (b : Basis ι ℂ V)
    (T A : Module.End ℂ V) :
    trace ℂ V (T * A) = ∑ i, b.coord i (T (A (b i))) := by
  classical
  rw [trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, toMatrix_apply, Basis.coord_apply,
    mul_apply_eq_comp]

variable [IsIrreducible ρ] [FiniteDimensional ℂ V]

lemma schur_sum (A : Module.End ℂ V) :
    (intertwinerSum ρ ρ A).toLinearMap =
      ((Fintype.card G : ℂ) * trace ℂ V A / finrank ℂ V) • (1 : Module.End ℂ V) := by
  obtain ⟨c, hc⟩ :=
    IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 (intertwinerSum ρ ρ A)
  have eq : (intertwinerSum ρ ρ A).toLinearMap = c • (1 : Module.End ℂ V) := by
    rw [← hc]
    rfl
  have ht := trace_intertwinerSum ρ A
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have hd : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [eq, map_smul, trace_one, smul_eq_mul] at ht
  rw [eq, ← ht, mul_div_cancel_right₀ _ hd]

/-- Schur orthogonality for two arbitrary test endomorphisms. The second
endomorphism acts after the first in the resulting trace. -/
theorem trace_convolution (A B : Module.End ℂ V) (g h : G) :
    (∑ x : G, trace ℂ V (ρ (g * x⁻¹) * A) * trace ℂ V (ρ (x * h) * B)) =
      (Fintype.card G : ℂ) / finrank ℂ V * trace ℂ V (ρ (g * h) * (B * A)) := by
  let b := finBasis ℂ V
  simp only [trace_coefficients b, Fintype.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  let L := b.coord i ∘ₗ ρ (g * h) ∘ₗ B
  calc
    _ = ∑ j, (Fintype.card G : ℂ) / finrank ℂ V * (b.coord j (A (b i)) * L (b j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [L, comp_apply]
      rw [coefficient_sum, schur_sum, trace_smulRight, LinearMap.smul_apply,
        one_apply_eq_self, map_smul, map_smul, smul_eq_mul, map_mul ρ, mul_apply_eq_comp,
        ← mul_assoc, ← div_mul_eq_mul_div (Fintype.card G : ℂ)]
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      change _ = L (A (b i))
      simpa only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply] using
        congrArg L (b.sum_repr (A (b i)))

variable {U : Subgroup G} (ψ : U →* ℂˣ) [Fintype U]

/-- Idempotence suffices. The identity holds in every multiplicity. -/
theorem bessel_convolution (g h : G) :
    (∑ x : G, bessel ρ ψ (g * x⁻¹) * bessel ρ ψ (x * h)) =
      (Fintype.card G : ℂ) / finrank ℂ V * bessel ρ ψ (g * h) := by
  unfold bessel
  rw [trace_convolution, projection_idempotent]

variable [IsIrreducible σ] [FiniteDimensional ℂ W] {J : Subgroup G} (η : J →* ℂˣ) [Fintype J]

theorem trace_cross (hne : IsEmpty (Representation.Equiv ρ σ))
    (A : Module.End ℂ V) (B : Module.End ℂ W) (g h : G) :
    (∑ x : G, trace ℂ V (ρ (g * x⁻¹) * A) * trace ℂ W (σ (x * h) * B)) = 0 := by
  have : IsEmpty (Representation.Equiv σ ρ) := ⟨fun e => hne.false e.symm⟩
  have hz (T : W →ₗ[ℂ] V) : intertwinerSum ρ σ T = 0 := Subsingleton.elim _ _
  simp only [trace_coefficients (finBasis ℂ V), trace_coefficients (finBasis ℂ W),
    Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coefficient_sum, hz, IntertwiningMap.zero_toLinearMap, LinearMap.zero_apply,
    map_zero, map_zero]

/-- Different subgroups and arbitrary multiplicities are allowed. -/
theorem bessel_cross (hne : IsEmpty (Representation.Equiv ρ σ)) (g h : G) :
    (∑ x : G, bessel ρ ψ (g * x⁻¹) * bessel σ η (x * h)) = 0 :=
  trace_cross ρ σ hne _ _ g h

end LFInfra.WhittakerBessel

import Compact182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open scoped NormedField
open Valued.integer IsLocalRing
variable {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]

variable {T : Type} [NontriviallyNormedField T] [IsUltrametricDist T]
  [NormedAlgebra L T] [Algebra.IsAlgebraic L T]
  [Algebra (Valued.integer L) T] [IsScalarTower (Valued.integer L) L T]

omit [IsUltrametricDist T] in
theorem bounded_integral (x : T) (hx : ‖x‖ ≤ 1) : IsIntegral (Valued.integer L) x := by
  let P := minpoly L x
  have hm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have h : spectralValue P ≤ 1 := by
    rw [NormedAlgebra.norm_eq_spectralNorm L] at hx
    exact hx
  let i := algebraMap (Valued.integer L) L
  have hp : P ∈ Polynomial.lifts i := by
    apply (Polynomial.lifts_iff_coeff_lifts P).mpr
    intro n
    exact ⟨⟨P.coeff n,mem_iff.mpr ((spectralValue_le_one_iff hm).mp h n)⟩,rfl⟩
  obtain ⟨Q,hQ⟩ := (Polynomial.mem_lifts P).mp hp
  have hmon : Q.Monic := Polynomial.monic_of_injective (IsFractionRing.injective _ L)
    (hQ.symm ▸ hm)
  refine ⟨Q,hmon,?_⟩
  rw [IsScalarTower.algebraMap_eq (Valued.integer L) L T,← Polynomial.eval₂_map,hQ]
  exact minpoly.aeval L x

theorem integral_disc :
    (integralClosure (Valued.integer L) T).toSubring = Valued.integer T := by
  ext x
  rw [mem_iff]
  constructor
  · intro hx
    apply integral_bound (i := algebraMap (Valued.integer L) T) (RingHom.id T) _ hx
    intro a
    rw [RingHom.id_apply,IsScalarTower.algebraMap_apply (Valued.integer L) L T,
      norm_algebraMap']
    exact mem_iff.mp a.property
  exact bounded_integral _
#print axioms integral_disc

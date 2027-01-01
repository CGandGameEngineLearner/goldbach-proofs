import Model182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open IsLocalRing
variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime]
namespace LocalModel
attribute [local instance] ring domain dvr char finite complete field algebra frac
variable (M N : LocalModel p E)

structure Extension where
  i : M.R →+* N.R
  integral : i.IsIntegral
  f : M.L →+* N.L
  comm : ∀ a, f (algebraMap M.R M.L a) = algebraMap N.R N.L (i a)
  factor : N.emb.comp f = M.emb

namespace Extension
variable {M N} (A : M.Extension N)

def ψ := N.series.symm.toRingHom.comp (A.i.comp M.series.toRingHom)
def φ := N.laurent.symm.toRingHom.comp (A.f.comp M.laurent.toRingHom)

theorem ψ_integral : A.ψ.IsIntegral := by
  apply RingHom.IsIntegral.trans
  · exact RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ M.series.surjective) A.integral
  exact RingHom.isIntegral_of_surjective _ N.series.symm.surjective

theorem compat (x : PowerSeries M.k) : inc N.k (A.ψ x) = A.φ (inc M.k x) := by
  apply N.laurent.injective
  change N.laurent (inc N.k (N.series.symm (A.i (M.series x)))) =
    N.laurent (N.laurent.symm (A.f (M.laurent (inc M.k x))))
  rw [laurent_inc,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,laurent_inc,A.comm]

theorem nonunit : ¬ IsUnit (A.ψ PowerSeries.X) := by
  have h := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ A.ψ_integral
    (maximalIdeal (PowerSeries N.k))
  change PowerSeries.X ∈ (maximalIdeal (PowerSeries N.k)).comap A.ψ
  rw [eq_maximalIdeal h]
  change ¬ IsUnit (PowerSeries.X : PowerSeries M.k)
  simp [PowerSeries.isUnit_iff_constantCoeff]
#print axioms compat
#print axioms nonunit

import Conjectures.GeneralizedRamanujan.PureZeroTransport

namespace ResearchSupport.Defs.Ramanujan.C3
open Module Polynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem spectral_witness (A : End ℂ V) (z : ℂ) (hz : A.HasEigenvalue z) :
    ∃ X : End ℂ V, X ≠ 0 ∧ A * X = z • X ∧
      ∀ T : End ℂ V, Commute A T → Commute X T := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (Module.End.isRoot_of_hasEigenvalue hz)
  refine ⟨q.aeval A,?_,?_,?_⟩
  · intro h
    have hm := minpoly.min ℂ A
      ((monic_X_sub_C z).of_mul_monic_left (hq ▸ minpoly.monic (Algebra.IsIntegral.isIntegral A))) h
    rw [hq, degree_mul, degree_X_sub_C, degree_eq_natDegree] at hm
    · norm_cast at hm; grind
    · rintro rfl
      exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral A) (mul_zero (Polynomial.X - C z) ▸ hq)
  · have h := minpoly.aeval ℂ A
    rw [hq,map_mul,map_sub,aeval_X,aeval_C,sub_mul,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] at h
    exact sub_eq_zero.mp h
  · intro T hT
    clear hq
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_left hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
      exact Commute.mul_left (Algebra.commutes c T) (hT.pow_left n)

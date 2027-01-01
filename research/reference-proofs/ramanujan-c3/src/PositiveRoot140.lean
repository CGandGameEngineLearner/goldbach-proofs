import SpectralSample140
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


open scoped NNReal ComplexOrder
theorem positive_fourth (U : (Matrix (Fin d) (Fin d) ℂ)) :
    ∃ X : (Matrix (Fin d) (Fin d) ℂ), Xᴴ = X ∧ U * Uᴴ = X^4 ∧
      ∀ p : probe d, (∀ n : ℕ, readPoly p ((U*Uᴴ)^n) = 0) → readPoly p X = 0 := by
  have hp := posSemidef_self_mul_conjTranspose U
  let F := Unitary.conjStarAlgAut ℂ _ hp.1.eigenvectorUnitary
  let a : Fin d → ℝ≥0 := fun i =>
    ⟨Real.sqrt (Real.sqrt (hp.1.eigenvalues i)),Real.sqrt_nonneg _⟩
  have h (i : Fin d) : geom (a i) 4 = (hp.1.eigenvalues i : ℂ) := by
    have e : (a i : ℝ)^4 = hp.1.eigenvalues i := by
      change (Real.sqrt (Real.sqrt (hp.1.eigenvalues i)))^4 = _
      rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (hp.eigenvalues_nonneg _)]
    unfold geom
    exact_mod_cast e
  have he : U * Uᴴ = specMat F a ^ 4 := by
    rw [spec_power]
    simp_rw [h]
    exact hp.1.spectral_theorem
  refine ⟨_,spec_star F a,he,fun p ht => ?_⟩
  have e := sample_four (exp_poly p (fun n => specMat F a ^ n) (spec_exp F a)) (by
    intro n
    rw [pow_mul,← he]
    exact ht n)
  simpa only [pow_one,Pi.zero_apply] using congrFun e 1

#print axioms positive_fourth

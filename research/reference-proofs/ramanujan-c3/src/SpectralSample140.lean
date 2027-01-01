import TestSample140
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


open scoped NNReal
variable (F : (Matrix (Fin d) (Fin d) ℂ) ≃⋆ₐ[ℂ] (Matrix (Fin d) (Fin d) ℂ)) (a : Fin d → ℝ≥0)
def specMat : (Matrix (Fin d) (Fin d) ℂ) := F (Matrix.diagonal fun i => (a i : ℂ))

theorem spec_power (n : ℕ) :
    specMat F a ^ n = F (Matrix.diagonal fun i => geom (a i) n) := by
  rw [specMat,← map_pow,Matrix.diagonal_pow]
  rfl

theorem spec_star : (specMat F a)ᴴ = specMat F a := by
  change star (F _) = _
  rw [← map_star,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
  unfold specMat
  congr 2

theorem spec_exp (l : Dual ℂ (Matrix (Fin d) (Fin d) ℂ)) :
    (fun n : ℕ => l (specMat F a ^ n)) ∈ expSpace := by
  let D : (Fin d → ℂ) →ₗ[ℂ] (Matrix (Fin d) (Fin d) ℂ) := Matrix.diagonalLinearMap _ _ _
  let L := l.comp (F.toAlgEquiv.toLinearMap.comp D)
  let b := Pi.basisFun ℂ (Fin d)
  have e : (fun n : ℕ => l (specMat F a ^ n)) =
      ∑ i, (L (b i)) • geom (a i) := by
    funext n
    rw [spec_power,Finset.sum_apply]
    change L (fun i => geom (a i) n) = _
    conv => lhs;rw [← b.sum_repr (fun i => geom (a i) n)]
    simp only [map_sum,map_smul,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [e]
  exact Submodule.sum_mem _ fun i _ =>
    expSpace.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))

#print axioms spec_exp
#print axioms spec_star

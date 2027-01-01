import PinningConsequence140
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


open scoped NNReal ComplexOrder
theorem gram_factor (H : (Matrix (Fin d) (Fin d) ℂ)) (h : H.PosDef) :
    ∃ P : (Matrix (Fin d) (Fin d) ℂ)ˣ, P.valᴴ * P.val = H := by
  let F := Unitary.conjStarAlgAut ℂ _ h.1.eigenvectorUnitary
  let a : Fin d → ℝ≥0 := fun i => ⟨Real.sqrt (h.1.eigenvalues i),Real.sqrt_nonneg _⟩
  have hs (i : Fin d) : geom (a i) 2 = (h.1.eigenvalues i : ℂ) := by
    have e : (a i : ℝ)^2 = h.1.eigenvalues i := Real.sq_sqrt (h.eigenvalues_pos i).le
    unfold geom
    exact_mod_cast e
  have he : H = specMat F a ^ 2 := by
    rw [spec_power]
    simp_rw [hs]
    exact h.1.spectral_theorem
  have hu : IsUnit (specMat F a) :=
    (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (he ▸ h.isUnit)
  exact ⟨hu.unit,by rw [hu.unit_spec,spec_star,← pow_two,← he]⟩

def coordChange (P : (Matrix (Fin d) (Fin d) ℂ)ˣ) : (Matrix (Fin d) (Fin d) ℂ) ≃ₐ[ℂ] (Matrix (Fin d) (Fin d) ℂ) where
  toFun X := P.val * X * P.inv
  invFun X := P.inv * X * P.val
  left_inv X := by simp [mul_assoc]
  right_inv X := by simp [mul_assoc]
  map_mul' X Y := by simp [mul_assoc]
  map_add' X Y := by simp [mul_add,add_mul]
  commutes' z := by simp [Algebra.algebraMap_eq_smul_one]

#print axioms gram_factor
#print axioms coordChange

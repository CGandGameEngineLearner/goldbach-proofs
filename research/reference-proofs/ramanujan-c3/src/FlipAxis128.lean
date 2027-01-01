import KillTriple128
namespace ResearchSupport.Defs.Ramanujan.C3.SplitSatake
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V} (Q : LocalWD D B)
variable (φ : SL →* B.G) (u : B.G)

open Matrix.SpecialLinearGroup

theorem flip_axis (z : ℂˣ) :
    reflectRoot * diagonal z * reflectRoot⁻¹ = diagonal z⁻¹ := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Subtype.ext
  change (↑(reflectRoot * diag2 (z : ℂ) z.ne_zero) : Matrix (Fin 2) (Fin 2) ℂ) =
    ↑(diag2 ((z⁻¹ : ℂˣ) : ℂ) (Units.ne_zero _) * reflectRoot)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflectRoot,upper,lower,coe_mul,diag2_coe,transvection_coe,
      Matrix.mul_apply,Fin.sum_univ_two]

omit [FiniteDimensional ℂ V] in
theorem conjugate_alg (g : B.G) (ha : AlgebraicSL φ) :
    AlgebraicSL ((MulAut.conj g).toMonoidHom.comp φ) := by
  intro l
  exact ha (l.comp (conjMap g.val))

#print axioms flip_axis
#print axioms conjugate_alg

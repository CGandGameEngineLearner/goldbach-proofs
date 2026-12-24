import Conjectures.Bsd.ClosureDotPort02.SPDChord

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   Keelson/Helm 618d18d1bd86661ce92e8caa4674cc3304a04697, lines 16–38.
   Determinant-one simultaneous chart for the actual rank-two SPD factor. -/
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix

theorem pair_chart (p q : SPD (Fin 2)) :
    ∃ (g : GL (Fin 2) ℝ) (a b : (Fin 2) → ℝ), g.val.det = 1 ∧ p = flat g a ∧ q = flat g b ∧ a 1 = 0 := by
  obtain ⟨g,v,rfl,rfl⟩ := exists_flat_zero p q
  let d := g.val.det
  have hd : d ≠ 0 := GeneralLinearGroup.det_ne_zero g
  let m := diagonal ![d,1]
  have det : m.det = d := by simp [m,det_diagonal,Fin.prod_univ_two]
  let D : GL (Fin 2) ℝ := GeneralLinearGroup.mk'' m (by rw [det]; exact isUnit_iff_ne_zero.mpr hd)
  let a : (Fin 2) → ℝ := ![Real.log (d^2),0]
  have t (b : (Fin 2) → ℝ) : flat g b = flat (D⁻¹*g) (a+b) := by
    have e : diagE (a+b) = (diagE b).pull D := by
      apply SPD.ext
      rw [mat_diagE,mat_pull,mat_diagE]
      change _ = m.transpose * _ * m
      simp only [m,diagonal_transpose,diagonal_mul_diagonal]
      apply congrArg
      funext i
      fin_cases i <;> simp [-Real.log_pow,a,Real.exp_add,Real.exp_log (sq_pos_of_ne_zero hd)] <;> ring
    rw [flat,flat,e,pull_pull,mul_inv_cancel_left]
  refine ⟨_,_,_,?_,t 0,t v, by simp [a]⟩
  have : D.val.det = d := det
  simp [this,d,GeneralLinearGroup.det_ne_zero]

end OAI.NumberTheory.RankCircuits.SPD

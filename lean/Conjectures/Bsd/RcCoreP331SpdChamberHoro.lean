import Conjectures.Bsd.ClosureRcCoreP331V1

open Matrix Finset
open Conjectures.Bsd.RcCoreP331V1.SpdGrid
open Conjectures.Bsd.RcCoreP331V1.Frames (SPD)
open scoped MatrixOrder

namespace RatioCert
variable {n : Type} [Fintype n] [DecidableEq n]

lemma expand (p q : SPD n) :
    defect p q = (p.mat⁻¹ * (p.mat - q.mat) * q.mat⁻¹ * (p.mat - q.mat)).trace := by
  have hp := nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp p.posDef.isUnit)
  have hq := mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp q.posDef.isUnit)
  unfold defect
  rw [Matrix.mul_sub p.mat⁻¹, hp, Matrix.sub_mul 1, Matrix.one_mul,
    Matrix.mul_assoc p.mat⁻¹, hq, Matrix.mul_one]

lemma ratio (p q : SPD n) :
    defect p q = (p.mat * q.mat⁻¹).trace + (q.mat * p.mat⁻¹).trace -
      2 * (Fintype.card n : ℝ) := by
  have hp := nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp p.posDef.isUnit)
  have hq := nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp q.posDef.isUnit)
  unfold defect
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub p.mat⁻¹, hp, hq,
      trace_sub, trace_sub, trace_sub, trace_one, trace_mul_comm q.mat⁻¹, trace_mul_comm p.mat⁻¹]
  ring

lemma strict (p q : SPD n) :
    0 ≤ defect p q ∧ (defect p q = 0 ↔ p.mat = q.mat) := by
  obtain ⟨A,hA,eA⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    p.posDef.inv.isStrictlyPositive
  obtain ⟨B,hB,eB⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    q.posDef.inv.isStrictlyPositive
  let D := p.mat - q.mat
  have hd : Dᴴ = D := (p.posDef.isHermitian.sub q.posDef.isHermitian).eq
  let V := B * D * Aᴴ
  have hv : defect p q = (Vᴴ * V).trace := by
    rw [expand, eA, eB, star_eq_conjTranspose, star_eq_conjTranspose]
    change (Aᴴ * A * D * (Bᴴ * B) * D).trace = ((B * D * Aᴴ)ᴴ * (B * D * Aᴴ)).trace
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hd,Matrix.mul_assoc]
    rw [trace_mul_comm Aᴴ]
    simp only [Matrix.mul_assoc]
  rw [hv, trace_conjTranspose_mul_self_eq_zero_iff]
  refine ⟨(posSemidef_conjTranspose_mul_self V).trace_nonneg,?_⟩
  have ha : IsUnit Aᴴ := hA.star
  change B * D * Aᴴ = 0 ↔ p.mat = q.mat
  rw [← Matrix.zero_mul Aᴴ, ha.mul_left_inj, ← Matrix.mul_zero B, hB.mul_right_inj]
  exact sub_eq_zero
end RatioCert

theorem Conjectures.Bsd.RcCoreP331SpdChamberHoro : (Conjectures.Bsd.RcCoreP331V1.SpdGrid.SpdChamberHoroProp) := by
  refine ⟨fun n _ _ => RatioCert.expand,?_,?_,?_⟩
  · intro n _ _ p q x
    by_cases hx : x = 0
    · left
      simp [hx]
    right
    constructor
    · simpa [SPD.eval] using p.posDef.dotProduct_mulVec_pos hx
    · simpa [SPD.eval] using q.posDef.dotProduct_mulVec_pos hx
  · intro n _ _ p q
    rw [← RatioCert.ratio]
    exact (RatioCert.strict p q).1
  · intro n m _ _ _ _ p e x
    unfold SPD.eval
    simp only [dotProduct,mulVec,relabel,Conjectures.Bsd.RcCoreP331V1.SpdGrid.restrict,submatrix_apply,Equiv.toEmbedding_apply,
      Function.comp_apply]
    rw [← Equiv.sum_comp e]
    apply sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp e]
    simp

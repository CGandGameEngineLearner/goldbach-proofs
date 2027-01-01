import Conjectures.EdgePublic.FerroTwoRootClustering.Base

noncomputable section
namespace FTOD.Two
open Matrix NormedSpace Equiv Finset
open scoped Classical Matrix.Norms.L2Operator Kronecker

namespace Bound
open Press.Tangent

variable {n : Type} [Fintype n] [DecidableEq n]
variable {A B P : FSM.Mat n}

lemma path_step (hc : Commute P A) (t : ℝ) :
    HasDerivAt (path A B 0 P) (path A B 0 (P*(A-B)) t) t := by
  have hd := path_deriv (Commute.zero_right B) A P t
  have he (E Q : FSM.Mat n) (ha : Commute A E) (hb : Commute B Q) :
      trace (E * P * Q * (A-B)) = trace (E * (P*(A-B)) * Q) := by
    rw [← mul_assoc E P (A-B),mul_sub,trace_sub,trace_mul_comm (E*P*Q) A,
      ← mul_assoc A (E*P) Q,(ha.mul_right hc.symm).eq,mul_sub (E*P),sub_mul,
      trace_sub,mul_assoc (E*P) Q B,← hb.eq,← mul_assoc (E*P) B Q]
  rw [he _ _ (Axis.commuting_exp A t)
    ((Axis.commuting_exp B (1-t)).mul_right (Commute.zero_right B).exp_right)] at hd
  exact hd

lemma weight_exp (hp : P.PosSemidef) (hc : Commute P A) (ha : Aᵀ = A) (t : ℝ) :
    (exp (t • A) * P).PosSemidef := by
  have h := hp.mul_mul_conjTranspose_same (exp ((t/2) • A))
  rw [conjTranspose_eq_transpose_of_trivial,← Matrix.exp_transpose,transpose_smul,ha,
    mul_assoc, (hc.smul_right _).exp_right.eq,← mul_assoc,Axis.half_exp] at h
  exact h

lemma path_rising (hp : P.PosSemidef) (hc : Commute P A) (ha : Aᵀ = A) (hb : Bᵀ = B) :
    Monotone (path A B 0 (P*(A-B))) := by
  refine monotone_of_hasDerivAt_nonneg (path_deriv (Commute.zero_right B) A (P*(A-B))) ?_
  intro t
  have hq := (weight_exp hp hc ha t).conjTranspose_mul_mul_same (A-B)
  rw [conjTranspose_eq_transpose_of_trivial,transpose_sub,ha,hb] at hq
  dsimp only [Pi.zero_apply]
  rw [exp_zero,mul_one,← mul_assoc (exp (t • A)) P,trace_mul_comm _ (A-B),← mul_assoc,
    ← mul_assoc (A-B) (exp (t • A) * P) (A-B)]
  exact FSM.trace_psd_mul hq (Axis.symmetric_exp hb _)

lemma tangent (hp : P.PosSemidef) (hc : Commute P A) (ha : Aᵀ = A) (hb : Bᵀ = B) :
    trace (P * exp B) + trace (P*(A-B)*exp B) ≤ trace (exp A * P) := by
  have hd := path_step (B:=B) hc
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hs := ((path_rising hp hc ha hb) hx.1.le).trans_eq he
  simp only [path,sub_zero,sub_self,zero_smul,one_smul,exp_zero,one_mul,mul_one,div_one] at hs
  linarith only [hs]

lemma exp_psd (ha : Aᵀ = A) : (exp A).PosSemidef := by
  simpa only [one_smul] using Axis.symmetric_exp ha 1

lemma weight_trace_le (hp' : (1-P).PosSemidef) (ha : Aᵀ = A) :
    trace (P * exp A) ≤ trace (exp A) := by
  have h := FSM.trace_psd_mul hp' (exp_psd ha)
  rw [sub_mul,one_mul,trace_sub] at h
  exact sub_nonneg.mp h

lemma exp_trace_pos [Nonempty n] (ha : Aᵀ = A) : 0 < trace (exp A) := by
  have ho : 0 < trace (1 : FSM.Mat n) := by
    rw [Matrix.trace_one]
    positivity
  have h := Axis.trace_jensen Matrix.PosSemidef.one ho ha
  simp only [mul_one] at h
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) ho) h

lemma tr_bound (ha : Aᵀ = A) (D : FSM.Mat n) :
    |trace (D * exp A)| ≤ ‖D‖ * trace (exp A) := by
  have he := Pack.ev_le (exp (((1:ℝ)/2) • A)) D
  rw [Pack.ev,Pack.energy,← Matrix.exp_transpose,transpose_smul,ha,mul_assoc,
    trace_mul_comm _ (D*_ ),mul_assoc D,Axis.half_exp,one_smul] at he
  exact he

open scoped MatrixOrder RealInnerProductSpace in
lemma weight_norm (hp : P.PosSemidef) (hp' : (1-P).PosSemidef) :
    ‖P‖ ≤ 1 := by
  have hs : Pᵀ = P := by rw [← conjTranspose_eq_transpose_of_trivial,hp.isHermitian.eq]
  have hc : Commute P (1-P) := (Commute.one_right _).sub_right (Commute.refl _)
  have hh : (1 - P * P).PosSemidef := by
    have hu := hp'.add (Matrix.nonneg_iff_posSemidef.mp
      (Commute.mul_nonneg hp.nonneg hp'.nonneg hc))
    rwa [mul_sub,mul_one,← add_sub_assoc,sub_add_cancel] at hu
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have ht := hh.dotProduct_mulVec_nonneg x.ofLp
  rw [star_trivial,sub_mulVec,one_mulVec,dotProduct_sub,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose P,hs] at ht
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,star_trivial]
  exact sub_nonneg.mp ht

end Bound

end FTOD.Two
end

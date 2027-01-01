import Conjectures.EdgePublic.FerroPressureDifferentiability.MeasureGrid

noncomputable section
namespace FTOD.Press
open Matrix NormedSpace Finset Equiv
open scoped Classical Matrix.Norms.L2Operator

namespace Tangent

variable {n : Type} [Fintype n] [DecidableEq n]

def path (A B H D : FSM.Mat n) (t : ℝ) :=
  trace (exp (t • A) * D * (exp ((1-t) • B) * exp H))

variable {A B H : FSM.Mat n}

lemma path_deriv (hc : Commute B H) (A D : FSM.Mat n) (t : ℝ) :
    HasDerivAt (path A B H D)
      (trace (exp (t • A) * D * (exp ((1-t) • B) * exp H) * (A-B))) t := by
  let L := (Matrix.traceLinearMap n ℝ ℝ).toContinuousLinearMap
  have ha := (hasDerivAt_exp_smul_const' A t).mul_const D
  have hf : HasDerivAt (fun s : ℝ => exp ((1-s) • B)) (-(exp ((1-t) • B) * B)) t := by
    simpa only [Function.comp_def,neg_one_smul] using
      (hasDerivAt_exp_smul_const B (1-t)).scomp t ((hasDerivAt_id' t).const_sub 1)
  have hb := hf.mul_const (exp H)
  rw [neg_mul,mul_assoc _ B, hc.exp_right.eq,← mul_assoc] at hb
  have hd := L.hasFDerivAt.comp_hasDerivAt t (ha.mul hb)
  have he (P Q : FSM.Mat n) :
      trace (A * P * D * Q + P * D * -(Q*B)) = trace (P * D * Q * (A-B)) := by
    rw [mul_neg,← mul_assoc (P*D),← sub_eq_add_neg,trace_sub,mul_sub,trace_sub,
      mul_assoc A P D,mul_assoc A (P*D) Q,trace_mul_comm A]
  rw [← he]
  exact hd

lemma path_first (hc : Commute B H) (A : FSM.Mat n) (t : ℝ) :
    HasDerivAt (path A B H 1) (path A B H (A-B) t) t := by
  have hd := path_deriv hc A 1 t
  have he (E P : FSM.Mat n) (ha : Commute A E) (hb : Commute B P) :
      trace (E * P * (A-B)) = trace (E * (A-B) * P) := by
    rw [mul_sub,trace_sub,trace_mul_comm (E*P) A,← mul_assoc A E P,ha.eq,
      mul_sub E,sub_mul,trace_sub,mul_assoc E P B,← hb.eq,← mul_assoc E B P]
  rw [mul_one,he _ _ (Axis.commuting_exp A t)
    ((Axis.commuting_exp B (1-t)).mul_right hc.exp_right)] at hd
  exact hd

lemma path_convex (hc : Commute B H) (ha : Aᵀ = A) (hb : Bᵀ = B) (hh : Hᵀ = H) :
    Monotone (path A B H (A-B)) := by
  refine monotone_of_hasDerivAt_nonneg (path_deriv hc A (A-B)) ?_
  intro t
  have hp : (exp ((1-t) • B) * exp H).PosSemidef := by
    rw [← Matrix.exp_add_of_commute _ _ (hc.smul_left _)]
    simpa only [one_smul] using Axis.symmetric_exp
      (show (((1-t) • B) + H)ᵀ = _ from
        (by rw [transpose_add,transpose_smul,hb,hh] :
          (((1-t) • B) + H)ᵀ = (1-t) • B + H)) 1
  have hq := (Axis.symmetric_exp ha t).conjTranspose_mul_mul_same (A-B)
  rw [conjTranspose_eq_transpose_of_trivial,transpose_sub,ha,hb] at hq
  dsimp only [Pi.zero_apply]
  rw [trace_mul_comm _ (A-B),← mul_assoc,← mul_assoc (A-B) (exp (t • A)) (A-B)]
  exact FSM.trace_psd_mul hq hp

lemma trace_support (hc : Commute B H) (ha : Aᵀ = A) (hb : Bᵀ = B) (hh : Hᵀ = H) :
    trace (exp B * exp H) + trace ((A-B) * (exp B * exp H)) ≤ trace (exp A * exp H) := by
  have hd := path_first hc A
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hs := ((path_convex hc ha hb hh) hx.1.le).trans_eq he
  simp only [path,sub_zero,sub_self,zero_smul,one_smul,exp_zero,one_mul,mul_one,div_one] at hs
  linarith

lemma log_support (hc : Commute B H) (ha : Aᵀ = A) (hb : Bᵀ = B) (hh : Hᵀ = H)
    (hp : 0 < trace (exp A * exp H)) (hq : 0 < trace (exp B * exp H)) :
    (Real.log (trace (exp B * exp H)) - Real.log (trace (exp A * exp H))) *
       trace (exp B * exp H) + trace ((A-B) * (exp B * exp H)) ≤ 0 := by
  let δ := Real.log (trace (exp B * exp H)) - Real.log (trace (exp A * exp H))
  have hd : (A + δ • (1 : FSM.Mat n))ᵀ = A + δ • (1 : FSM.Mat n) := by
    rw [transpose_add,ha,transpose_smul,transpose_one]
  have h := trace_support hc hd hb hh
  have he : Real.exp δ * trace (exp A * exp H) = trace (exp B * exp H) := by
    unfold δ
    rw [Real.exp_sub,Real.exp_log hq,Real.exp_log hp,
      div_mul_cancel₀ _ hp.ne']
  rw [Axis.shifted_exp,Matrix.smul_mul, trace_smul,smul_eq_mul,he] at h
  rw [add_sub_right_comm,add_mul,Matrix.smul_mul,one_mul,trace_add,trace_smul,smul_eq_mul] at h
  dsimp only [δ] at h
  linarith only [h]

lemma average (hc : Commute B H) (hb : Bᵀ = B) (hh : Hᵀ = H)
    (D : Grid.Direction → FSM.Mat n) (hd : ∀ d, (D d)ᵀ = D d)
    (he : ∑ d, D d = (6:ℕ) • B)
    (hp : ∀ d, 0 < trace (exp (D d) * exp H)) (hq : 0 < trace (exp B * exp H)) :
    6 * Real.log (trace (exp B * exp H)) ≤ ∑ d, Real.log (trace (exp (D d) * exp H)) := by
  have ht := sum_le_sum (s:=univ) (fun d _ => log_support hc (hd d) hb hh (hp d) hq)
  have hz : ∑ d, trace ((D d - B) * (exp B * exp H)) = 0 := by
    rw [← Matrix.trace_sum,← sum_mul,sum_sub_distrib,sum_const,card_univ,Grid.direction_card,
      he,sub_self,zero_mul,trace_zero]
  rw [sum_const_zero,sum_add_distrib,hz,add_zero,← sum_mul,sum_sub_distrib,
    sum_const,card_univ,Grid.direction_card,nsmul_eq_mul,Nat.cast_ofNat] at ht
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left ht hq)

end Tangent

end FTOD.Press
end

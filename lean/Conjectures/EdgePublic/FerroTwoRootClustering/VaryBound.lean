import Conjectures.EdgePublic.FerroTwoRootClustering.VaryGolden
import Conjectures.EdgePublic.FerroTwoRootClustering.VaryTangent

noncomputable section
namespace FTOD.Two
open Matrix NormedSpace Equiv Finset
open scoped Classical Matrix.Norms.L2Operator Kronecker

namespace Bound

variable {n : Type} [Fintype n] [DecidableEq n]
variable {A B P K D : FSM.Mat n}

/-- Use a scalar shift before differentiating the two weighted exponentials. -/
lemma shifted {T : ℝ} (ht : 0 < T) (hz : 0 < trace (exp B)) (he : trace (exp A) ≤ T)
    (hp : P.PosSemidef) (hp' : (1-P).PosSemidef) (hc : Commute P A)
    (ha : Aᵀ = A) (hb : Bᵀ = B) :
    trace (P*exp B) + trace (P*(A-B)*exp B) ≤
      trace (exp B) + (Real.log T - Real.log (trace (exp B))) * trace (P*exp B) := by
  let δ := Real.log (trace (exp B)) - Real.log T
  have hs : (A + δ • (1 : FSM.Mat n))ᵀ = A + δ • (1 : FSM.Mat n) := by
    rw [transpose_add,transpose_smul,transpose_one,ha]
  have hv := tangent hp (hc.add_right ((Commute.one_right _).smul_right δ)) hs hb
  have hw := weight_trace_le hp' hs
  rw [trace_mul_comm] at hw
  have h := hv.trans hw
  rw [Axis.shifted_exp,trace_smul,smul_eq_mul,add_sub_right_comm,mul_add,
    Matrix.mul_smul,mul_one,add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul] at h
  have hl : Real.exp δ * trace (exp A) ≤ trace (exp B) := by
    refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq ?_
    unfold δ
    rw [Real.exp_sub,Real.exp_log hz,Real.exp_log ht,
      div_mul_cancel₀ _ ht.ne']
  have hh := h.trans hl
  dsimp only [δ] at hh
  linarith only [hh]

variable [Nonempty n]

lemma log_part_diff (hk : Kᵀ = K) (hb : Bᵀ = B) :
    Real.log (trace (exp K)) - Real.log (trace (exp B)) ≤ ‖K-B‖ := by
  have hz := exp_trace_pos hk
  have ht := exp_trace_pos hb
  have ho : ((1 : FSM.Mat n)-1).PosSemidef := by rw [sub_self]; exact .zero
  have h := shifted ht hz le_rfl Matrix.PosSemidef.one ho (Commute.one_left _) hb hk
  simp only [one_mul] at h
  have ht' := (abs_le.mp (tr_bound hk (B-K))).1
  rw [norm_sub_rev] at ht'
  apply le_of_mul_le_mul_right _ hz
  linarith only [h,ht']

lemma error_bound (hp : P.PosSemidef) (hp' : (1-P).PosSemidef) (hb : Bᵀ = B)
    (D : FSM.Mat n) :
    -(‖D‖ * trace (exp B)) ≤ trace (P*D*exp B) := by
  have hc := (norm_mul_le P D).trans (mul_le_of_le_one_left (norm_nonneg _) (weight_norm hp hp'))
  have h := (tr_bound hb (P*D)).trans (mul_le_mul_of_nonneg_right hc (exp_trace_pos hb).le)
  exact (abs_le.mp h).1

private lemma collect {u w y c e d : ℝ} (hy : 0 < y) (hw : 0 ≤ w) (hw' : w ≤ y)
    (hc : 0 ≤ c) (hd : d ≤ c) (h : w + u ≤ y + (e + d)*w + c*y) :
    u/y ≤ w/y * e + (2*c+1) := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hy,add_mul,div_mul_cancel₀ _ hy.ne']
  linarith only [h,hw,mul_le_mul_of_nonneg_right hd hw,
    mul_le_mul_of_nonneg_left hw' hc]

/-- A local perturbation can be charged with two boundary terms, independently of the
volume of the environment and without division by the weight of the conditioned event. -/
theorem weighted (hk : Kᵀ = K) (hb : Bᵀ = B) (hd : Dᵀ = D)
    (hp : P.PosSemidef) (hp' : (1-P).PosSemidef) (hc : Commute P K) (hq : Commute P D) :
    trace (P*D*exp B)/trace (exp B) ≤
      trace (P*exp B)/trace (exp B) * Real.log (trace (exp D * exp K) / trace (exp K)) +
        (2 * ‖K-B‖ + 1) := by
  have hs : (D+K)ᵀ = D+K := by rw [transpose_add,hd,hk]
  have hy := exp_trace_pos hb
  have he := Golden.golden hd hk
  have ht := lt_of_lt_of_le (exp_trace_pos hs) he
  have h := shifted ht hy he hp hp' (hq.add_right hc) hs hb
  rw [add_sub_assoc,mul_add,add_mul,trace_add] at h
  have hE := error_bound hp hp' hb (K-B)
  refine collect hy (FSM.trace_psd_mul hp (exp_psd hb)) (weight_trace_le hp' hb)
    (norm_nonneg _) (log_part_diff hk hb) ?_
  rw [Real.log_div ht.ne' (exp_trace_pos hk).ne',sub_add_sub_cancel]
  linarith only [h,hE]

end Bound

end FTOD.Two
end

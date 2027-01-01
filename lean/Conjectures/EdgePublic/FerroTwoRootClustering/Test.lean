import Conjectures.EdgePublic.FerroTwoRootClustering.Pairing

noncomputable section
namespace FTOD.Two
open Press Axis Root Matrix NormedSpace Finset Filter
open scoped Topology Classical

variable {l r : ℕ} {β t α x v : ℝ} {J : Type} [Fintype J]

def testM (e : Pairs r J) (t v : ℝ) :=
  t • spinM (X r) + v • matchingSum e

lemma test_sym (e : Pairs r J) (t v : ℝ) : (testM e t v)ᵀ = testM e t v := by
  rw [testM,transpose_add,transpose_smul,transpose_smul,Lee.spinM_symm]
  have h : (matchingSum e)ᵀ = matchingSum e := by
    rw [matchingSum,transpose_sum]
    exact sum_congr rfl fun j _ => FSM.T_transpose (Equiv.swap_mul_self _ _)
  rw [h]

def testLog (e : Pairs r J) (β t v : ℝ) :=
  Real.log (trace (exp (v • matchingSum e) * tilted r β t) / part r β t)

lemma test_lo (e : Pairs r J) (hb : 0 < β) (t v : ℝ) :
    v * mean r β t (matchingSum e) ≤ testLog e β t v := by
  have hd : (v • matchingSum e)ᵀ = v • matchingSum e := by
    simpa only [testM,zero_smul,zero_add] using test_sym e 0 v
  have hh := trace_jensen (tilted_pos r β t) (by rw [tilted_trace];exact part_pos _ hb _) hd
  rw [tilted_trace,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_div_assoc,
    ← le_div_iff₀ (part_pos r hb t)] at hh
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hh)).mpr hh

omit [Fintype J] in
private theorem face_bound {l : ℕ} (e : Pairs l J)
    {m : ℝ} (hm : |m| ≤ 1/2) (b : Bool) (u : Col l) (j : J) :
    |face e m b u j| ≤ 1 := by
  apply (abs_sub _ _).trans
  rw [spinValue_abs]
  linarith only [hm]

def charge (α x : ℝ) : ℝ := 1000000000*(α+x^2)*α^2

theorem pulse_both (e : Pairs r J) (hb : 0 < β) (ht : 0 < t) (hta : t ≤ α)
    (ha : α ≤ 1/1000) (hx : 0 < x) (hxr : x ≤ 1/2000) :
    testLog e β t (t*α^2*x) + testLog e β t (-(t*α^2*x)) ≤
      charge α x*t * Fintype.card J := by
  obtain ⟨m,hm,hmg⟩ := diag_moment e hb ht
  obtain ⟨Ω,I,w,y,χ,hw,hw1,hχ,hp,hr,hs⟩ := measurement e hb ht m
  rw [testLog,testLog,← hs,← hs,charge,mul_right_comm _ (α^2) t]
  apply cost_pair w (fun u => face e m false (y u)) (fun u => face e m true (y u)) χ
    hw hw1 (fun u => face_bound e hm false (y u)) (fun u => face_bound e hm true (y u)) hχ
    ht hta ha hx hxr
  · intro c hc d hd hd'
    exact (hp (fun g => Real.exp (d * ∑ j, c j * g j))).le.trans (hmg c hc d hd hd')
  · intro ι z hz
    rw [hr]
    exact reading_ne e hb ht (ht.trans_le hta) ha hm ι z hz

theorem cost_read {e : Pairs r J} {z : Z} (hj : Joins z r e) (hb : 0 < β) (ht : 0 < t)
    (hta : t ≤ α) (ha : α ≤ 1/1000) (hx : 0 < x) (hxr : x ≤ 1/2000)
    (hv : v = t*α^2*x ∨ v = -(t*α^2*x)) :
    Real.log (trace (exp (testM e t v) * exp (spinH r β)) / part r β 0) / V r ≤
      v * bond r β t (md r z)/2 + charge α x*t/2 + (value β t r-value β 0 r) := by
  have hm : Commute (matchingSum e) (spinM (X r)) :=
    Commute.sum_left _ _ _ fun j _ => spin_commute _
  have hh : testLog e β t v + testLog e β t (-v) ≤ charge α x*t * Fintype.card J := by
    rcases hv with rfl|rfl
    · exact pulse_both e hb ht hta ha hx hxr
    · rw [neg_neg,add_comm]; exact pulse_both e hb ht hta ha hx hxr
  have hu := test_lo e hb t (-v)
  rw [match_mean hj] at hu
  have hw : testLog e β t v ≤ (v*bond r β t (md r z)/2 + charge α x*t/2) * V r := by
    rw [← pair_card e] at hu ⊢
    linarith only [hu,hh]
  have hd : (v • matchingSum e)ᵀ = v • matchingSum e := by
    simpa only [testM,zero_smul,zero_add] using test_sym e 0 v
  have hp := trace_jensen (tilted_pos r β t) (by rw [tilted_trace];exact part_pos _ hb _) hd
  have hp' : 0 < trace (exp (v • matchingSum e) * tilted r β t) :=
    (mul_pos (Real.exp_pos _) (by rw [tilted_trace];exact part_pos _ hb _)).trans_le hp
  rw [testM,add_comm (t • spinM (X r)),Matrix.exp_add_of_commute _ _ ((hm.smul_left v).smul_right t),
    Matrix.mul_assoc,← tilted_factor,Real.log_div hp'.ne' (part_zero _ hb).ne']
  rw [testLog,Real.log_div hp'.ne' (part_pos _ hb _).ne'] at hw
  rw [value,value,← sub_div,← sub_le_iff_le_add,←sub_div, div_le_iff₀ (volume_pos r)]
  linarith only [hw]

end FTOD.Two

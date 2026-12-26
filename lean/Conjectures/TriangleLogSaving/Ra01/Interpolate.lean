import Conjectures.TriangleLogSaving.Ra01.Plan

namespace RAOne.LB.Plan
noncomputable section
open Real

variable {P : Plan}

lemma Valid.log_tangent (h : P.Valid) {s : ℝ} (hs : 0 < s) :
    log s ≤ P.lt + s/P.t - 1 := by
  have ht := log_le_sub_one_of_pos (div_pos hs h.ht)
  rw [log_div hs.ne' h.ht.ne'] at ht
  linarith only [ht,h.hlog]

lemma Valid.curvature (h : P.Valid) {s : ℝ} (hs : 0 < s) :
    P.A + (s-P.h)^2/(4*P.C) ≤
      P.c*(P.z-P.ratio*s)^2 + s*(3-log s) := by
  have g := quad_min h.hqa h.hdisc s
  have ha := mul_le_mul_of_nonneg_left (h.log_tangent hs) hs.le
  have hi : P.qa*s^2 + P.qb*s + P.qc =
      P.c*(P.z-P.ratio*s)^2 + s*(3-(P.lt+s/P.t-1)) - (P.A + (s-P.h)^2/(4*P.C)) := by
    unfold qa qb qc
    field_simp [h.hC.ne', h.ht.ne']
    ring
  rw [hi] at g
  linarith only [ha,g]

lemma exp_tangent (x s : ℝ) (hs : 0 < s) : s*(1+x-log s) ≤ exp x := by
  have h := add_one_le_exp (x-log s)
  rw [exp_sub, exp_log hs] at h
  exact (show s*(1+x-log s) = (x-log s+1)*s by ring).trans_le ((le_div_iff₀ hs).mp h)

lemma Valid.interpolate (h : P.Valid) (x J u : ℝ) (hu : u < P.z) :
    P.A - P.h*x - P.C*x^2 - P.D*J - P.c*u^2 ≤
      exp (2-x-P.B*(P.z/(P.z-u)*J)) := by
  let s := P.D*(P.z-u)/(P.z*P.B)
  have hs := div_pos (mul_pos h.hD (sub_pos.mpr hu)) (mul_pos h.hz h.hB)
  have hi : P.z-P.ratio*s = u := by
    unfold s ratio
    field_simp [h.hD.ne', h.hB.ne', h.hz.ne']
    ring
  have hj : s*(P.B*(P.z/(P.z-u)*J)) = P.D*J := by
    unfold s
    field_simp [h.hz.ne', h.hB.ne', (sub_pos.mpr hu).ne']
  have hc := h.curvature (s:=s) hs
  rw [hi] at hc
  refine le_trans ?_ (exp_tangent _ s hs)
  linarith only [hc,hj,quad_high h.hC (s-P.h) x]

lemma Valid.controls (h : P.Valid) {x J v w l e : ℝ}
    (hv : 0 ≤ v) (_hw : 0 ≤ w) (_he : 0 ≤ e) :
    P.score x J v w l e ≤ P.F - P.D*J - P.c*(√v+l)^2 - P.W*w - P.F*e := by
  unfold score
  linarith only [h.top x, h.pair hv l]

lemma Valid.positive (h : P.Valid) {x J v w l e : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (he : 0 ≤ e) (hj : 0 ≤ J)
    (hs : 0 < P.score x J v w l e) :
    e < 1 ∧ √v+l < P.z ∧ P.b + √w < 1 ∧
    P.D*J < P.F - P.c*(√v+l)^2 - P.W*w := by
  have hi := hs.trans_le (h.controls hv hw he)
  have hP := mul_nonneg h.hD.le hj
  have hQ := mul_nonneg h.hc.le (sq_nonneg (√v+l))
  have hR := mul_nonneg h.hW.le hw
  have hS := mul_nonneg h.hF.le he
  refine ⟨?_,?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ h.hF.le
    linarith only [hi,hP,hQ,hR]
  · by_contra! hn
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.hz.le hn 2) h.hc.le
    linarith only [this,hi,h.hfirst,hP,hR,hS]
  · by_contra! hn
    have he' : 1-P.b ≤ √w := by linarith
    have hi' := pow_le_pow_left₀ (sub_nonneg.mpr h.hb'.le) he' 2
    rw [sq_sqrt hw] at hi'
    linarith only [mul_le_mul_of_nonneg_left hi' h.hW.le,h.hsecond,hi,hP,hQ,hS]
  · linarith only [hi,hS]

theorem Valid.pay (h : P.Valid) {x J v w l e : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (he : 0 ≤ e) (hu : √v+l < P.z) :
    P.score x J v w l e ≤ exp (2-x-P.B*(P.z/(P.z-(√v+l))*J)) := by
  refine le_trans ?_ (h.interpolate x J _ hu)
  unfold score
  linarith only [h.pair hv l,mul_nonneg h.hW.le hw,mul_nonneg h.hF.le he]

end
end RAOne.LB.Plan

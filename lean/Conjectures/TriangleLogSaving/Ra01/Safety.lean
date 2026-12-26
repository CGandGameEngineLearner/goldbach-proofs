import Conjectures.TriangleLogSaving.Ra01.Interpolate

namespace RAOne.LB.Plan
noncomputable section
open Real
variable {P : Plan}

lemma Valid.poly_test (h : P.Valid) {u y : ℝ} (hu : 0 ≤ u) (hu' : u < P.z)
    (hy : 0 ≤ y) :
    (P.m-P.z+u)*(P.F-P.c*u^2-P.W*(y^2-P.b)^2) * P.z ≤
      P.D * P.m * (P.z-u) * (1-y)^2 := by
  have hh := h.hsos (u/P.z) y (div_nonneg hu h.hz.le)
    ((div_le_one h.hz).mpr hu'.le) hy
  unfold poly at hh
  rw [mul_div_cancel₀ _ h.hz.ne', show 1-u/P.z = (P.z-u)/P.z by field_simp [h.hz.ne']] at hh
  field_simp [h.hz] at hh
  have hk := mul_nonneg hh h.hz.le
  rw [add_mul, div_mul_cancel₀ _ h.hz.ne'] at hk
  linarith only [hk]

lemma Valid.safe (h : P.Valid) {J w u : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u) (hu' : u < P.z)
    (hy : P.b + √w < 1)
    (hc : P.D*J < P.F - P.c*u^2 - P.W*w) :
    √(P.b + √w) + √((1 - (P.z-u)/P.m)*(P.z/(P.z-u)*J)) ≤ 1 := by
  let y := √(P.b + √w)
  have hy' : 0 ≤ P.b + √w := add_nonneg h.hb (sqrt_nonneg _)
  have he : (y^2-P.b)^2 = w := by
    unfold y
    rw [sq_sqrt hy', add_sub_cancel_left, sq_sqrt hw]
  have hr : y ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hy.le⟩
  have hm := h.hz.trans h.hm
  have hmz := sub_pos.mpr h.hm
  have hzu := sub_pos.mpr hu'
  have hb := h.poly_test hu hu' (show 0 ≤ y from sqrt_nonneg _)
  rw [he] at hb
  have hd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc.le (add_nonneg hmz.le hu)) h.hz.le
  have hd' : (P.m - P.z + u)*P.z*J ≤ P.m*(P.z-u)*(1-y)^2 := by
    apply le_of_mul_le_mul_left _ h.hD
    linarith only [hd.trans hb]
  rw [← le_sub_iff_add_le']
  apply sqrt_le_iff.mpr
  refine ⟨sub_nonneg.mpr hr, ?_⟩
  change _ ≤ (1-y)^2
  field_simp
  linarith only [hd']

lemma Valid.payout (h : P.Valid) {μ x J v w l e cost lower : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (he : 0 ≤ e) (hu : √v+l < P.z)
    (hc : cost ≤ P.B*(P.z/(P.z-(√v+l))*J))
    (hl : exp (-(μ+x)-cost) ≤ lower) :
    exp (-(μ+2))*P.score x J v w l e ≤ lower := by
  have hd := mul_le_mul_of_nonneg_left (h.pay (J:=J) (x:=x) hv hw he hu) (exp_pos (-(μ+2))).le
  refine hd.trans (le_trans ?_ hl)
  rw [← exp_add]
  exact exp_monotone (by linarith)

end
end RAOne.LB.Plan

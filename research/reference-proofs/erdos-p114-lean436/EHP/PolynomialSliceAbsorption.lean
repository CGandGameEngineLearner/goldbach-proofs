module

public import EHP.PolynomialManyZeros

@[expose] public section

noncomputable section

open Polynomial Finset Complex Metric Set

namespace EHP

theorem polynomial_slice_absorption (Q T:ℂ[X]) (k:ℕ) (hk:Q.natDegree≤k)
    (A:Finset ℂ) (hA:∀ a∈A,(Q+T).eval a=0)
    (s b:ℝ) (hs:0<s) (hb:s<b) (hsmall:∀ a∈A,‖a‖≤s)
    (M:ℝ) (hM:0≤M) (hT:∀ z:ℂ,‖z‖≤b→‖T.eval z‖≤M)
    (habs:(2*s*b/(s^2+b^2))^A.card*(b/s)^k<1)
    (z:ℂ) (hz:‖z‖≤s) :
    ‖Q.eval z‖≤
      ((1+(2*s*b/(s^2+b^2))^A.card)/
        (1-(2*s*b/(s^2+b^2))^A.card*(b/s)^k))*M := by
  let q:ℝ:=2*s*b/(s^2+b^2)
  have hb0:0<b:=hs.trans hb
  have hq:0≤q:=by dsimp [q]; positivity
  obtain ⟨w,hw,hwmax⟩:=(isCompact_closedBall (0:ℂ) s).exists_isMaxOn
    (nonempty_closedBall.mpr hs.le) Q.continuous.norm.continuousOn
  have hws:‖w‖≤s:=by simpa only [mem_closedBall,dist_zero_right] using hw
  have hQ:∀ v:ℂ,‖v‖≤s→‖Q.eval v‖≤‖Q.eval w‖:=by
    intro v hv
    exact hwmax (by simpa only [mem_closedBall,dist_zero_right] using hv)
  have houter:∀ v:ℂ,‖v‖=b→‖(Q+T).eval v‖≤‖Q.eval w‖*(b/s)^k+M:=by
    intro v hv
    rw [eval_add]
    exact (norm_add_le _ _).trans (add_le_add
      (polynomial_disk_growth Q k hk s hs _ (norm_nonneg _) hQ b hb.le v hv.le)
      (hT v hv.le))
  have hsum:=polynomial_many_zeros_bound (Q+T) A hA s b hs.le hb hsmall
    (‖Q.eval w‖*(b/s)^k+M) (by positivity) houter w hws
  have htri:‖Q.eval w‖≤‖(Q+T).eval w‖+‖T.eval w‖:=by
    simpa only [eval_add,add_sub_cancel_right] using
      norm_sub_le (Q.eval w+T.eval w) (T.eval w)
  have htw:=hT w (hws.trans hb.le)
  have hD:0<1-q^A.card*(b/s)^k:=by dsimp [q]; linarith only [habs]
  have hmax:‖Q.eval w‖≤((1+q^A.card)/(1-q^A.card*(b/s)^k))*M:=by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hD).mpr
    change ‖(Q+T).eval w‖≤q^A.card*(‖Q.eval w‖*(b/s)^k+M) at hsum
    nlinarith only [htri,htw,hsum]
  exact (hQ z hz).trans hmax

end EHP

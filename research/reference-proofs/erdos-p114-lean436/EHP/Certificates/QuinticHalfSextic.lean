module

public import EHP.Certificates.QuinticHalfData
public import EHP.QuinticCoefficientDisk
public import EHP.Certificates.QuinticQuarterBand

@[expose] public section
noncomputable section
open Set
namespace EHP.Certificates.QuinticHalf
open QuinticPaired (Band)
open QuinticQuarter (height)

/-- The integer sextic is a lower bound on the entire coefficient box for
every nonnegative height. Both signs of the radial coordinate are allowed. -/
theorem poly_lower {Y X S K R : IntSpan} {y x s k r h : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k))
    (hr : R.Contains (65536*r)) (hh : 0 ≤ h) :
    (poly Y X S K R).value (512*h) ≤
      512^6*(27*65536^7)*quinticCartesianTest y x s k r h := by
  let J := (Y.mul K).sub (X.mul S)
  let j := y*k-x*s
  have hj : J.Contains (65536^2*j) := by
    have e : (65536:ℝ)^2*j = (65536*y)*(65536*k)-(65536*x)*(65536*s) := by
      dsimp only [j]; ring
    rw [e]
    exact IntSpan.sub_mem (IntSpan.mul_mem hy hk) (IntSpan.mul_mem hx hs)
  let A : ℤ := 27*65536^3*(R.mul Y).square.lo + 4*(Y.mul (J.mul J.square)).lo
  let B : ℤ := 54*65536^4*((R.mul Y).mul S).lo
  let C : ℤ := 27*65536^5*S.square.lo-36*65536^3*J.square.hi
  let D : ℤ := 108*65536^5*(R.mul X).lo
  let E : ℤ := 108*65536^6*K.lo
  have ha : (A:ℝ) ≤ 27*65536^7*((r*y)^2+4/27*y*j^3) := by
    dsimp only [A]
    push_cast
    linarith only [(IntSpan.square_mem (IntSpan.mul_mem hr hy)).1,
      (IntSpan.mul_mem hy (IntSpan.mul_mem hj (IntSpan.square_mem hj))).1]
  have hb : (B:ℝ) ≤ 27*65536^7*(2*r*y*s) := by
    dsimp only [B]; push_cast
    linarith only [(IntSpan.mul_mem (IntSpan.mul_mem hr hy) hs).1]
  have hc : (C:ℝ) ≤ 27*65536^7*(s^2-4/3*j^2) := by
    dsimp only [C]; push_cast
    linarith only [(IntSpan.square_mem hs).1,(IntSpan.square_mem hj).2]
  have hd : (D:ℝ) ≤ 27*65536^7*(4*r*x) := by
    dsimp only [D]; push_cast
    linarith only [(IntSpan.mul_mem hr hx).1]
  have he : (E:ℝ) ≤ 27*65536^7*(4*k) := by
    dsimp only [E]; push_cast
    linarith only [hk.1]
  change (HeightSextic.mk (A*512^6) (B*512^5) (C*512^4) (D*512^3)
    (E*512^2) (-108*65536^7)).value _ ≤ _
  dsimp only [HeightSextic.value,quinticCartesianTest]
  change _ ≤ 512^6*(27*65536^7)*((r*y)^2+4/27*y*j^3 + h^2*(s^2-4/3*j^2) +
    4*k*h^4 - 4*h^6 + r*(2*h*y*s+4*h^3*x))
  push_cast
  linarith only [ha, mul_le_mul_of_nonneg_right hb hh,
    mul_le_mul_of_nonneg_right hc (sq_nonneg h),
    mul_le_mul_of_nonneg_right hd (pow_nonneg hh 3),
    mul_le_mul_of_nonneg_right he (pow_nonneg hh 4)]

theorem band_positive {Y X S K R : IntSpan} {y x s k r h : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k))
    (hr : R.Contains (65536*r)) {w : Band} (hw : w.lo < w.hi)
    (hc : (poly Y X S K R).positive w = true)
    (hh : h ∈ Icc (height w.lo) (height w.hi)) :
    0 < quinticCartesianTest y x s k r h := by
  have hl : (w.lo:ℝ)/512 ≤ h := hh.1
  have hu : h ≤ (w.hi:ℝ)/512 := hh.2
  have ht : 512*h ∈ Icc (w.lo:ℝ) w.hi :=
    ⟨by linarith only [hl],by linarith only [hu]⟩
  have hpos := (HeightSextic.positive_sound hw hc ht).trans_le
    (poly_lower hy hx hs hk hr (le_trans (by positivity) hl))
  exact pos_of_mul_pos_right hpos (by norm_num)

end EHP.Certificates.QuinticHalf

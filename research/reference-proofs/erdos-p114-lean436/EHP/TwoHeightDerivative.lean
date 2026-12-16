module

public import EHP.ComplexSlice
public import EHP.PolynomialCentralDifference

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set

namespace EHP

def sourceShiftPolynomial (p:ℂ[X]) (u:ℂ) (h:ℝ) : ℂ[X] :=
  p.comp (C u*X+C (u*(h:ℂ)*I))

theorem sourceShiftPolynomial_eval (p:ℂ[X]) (u:ℂ) (h:ℝ) (z:ℂ) :
    (sourceShiftPolynomial p u h).eval z=p.eval (u*(z+(h:ℂ)*I)) := by
  simp only [sourceShiftPolynomial,eval_comp,eval_add,eval_mul,eval_C,eval_X]
  congr 1
  ring

theorem sourceShiftPolynomial_natDegree (p:ℂ[X]) (u:ℂ) (h:ℝ) :
    (sourceShiftPolynomial p u h).natDegree≤p.natDegree := by
  apply natDegree_comp_le.trans
  simpa only [mul_one] using Nat.mul_le_mul_left p.natDegree
    (show (C u*X+C (u*(h:ℂ)*I)).natDegree≤1 from natDegree_linear_le)

theorem sourceShiftPolynomial_derivative_eval (p:ℂ[X]) (u:ℂ) (h:ℝ) (z:ℂ) :
    (sourceShiftPolynomial p u h).derivative.eval z=
      p.derivative.eval (u*(z+(h:ℂ)*I))*u := by
  simp only [sourceShiftPolynomial,derivative_comp,derivative_add,derivative_C_mul_X,
    derivative_C,add_zero,eval_mul,eval_comp,eval_add,eval_C,eval_X]
  have he : u * z + u * (h:ℂ) * I = u * (z + (h:ℂ) * I) := by ring
  rw [he, mul_comm]

theorem sourceShiftPolynomial_difference (p:ℂ[X]) (u:ℂ) (h η:ℝ) (z:ℂ) :
    polynomialCentralDifference (sourceShiftPolynomial p u h) η z=
      ((complexSlice p u (h+η)).eval z-(complexSlice p u h).eval (z-(η:ℂ)*I))/(η:ℂ) := by
  have he:=complexSlice_two_heights p u h (h+η) z
  simp only [add_sub_cancel_left] at he
  rw [he,polynomialCentralDifference,sourceShiftPolynomial_eval,sourceShiftPolynomial_eval]
  have hplus:z+(η:ℂ)*I+(h:ℂ)*I=z+((h+η:ℝ):ℂ)*I:=by push_cast; ring
  have hminus:z-(η:ℂ)*I+(h:ℂ)*I=z+(2*(h:ℂ)-((h+η:ℝ):ℂ))*I:=by push_cast; ring
  rw [hplus,hminus]
  ring

theorem two_height_local_derivative_bound (p:ℂ[X]) (u:ℂ) (k:ℕ) (hk:0<k)
    (hdeg:p.natDegree≤k) (h s η M:ℝ) (hs:0<s) (hη:0<η)
    (hηs:η≤s/(16*(k:ℝ))) (_hM:0≤M)
    (hfirst:∀ z:ℂ,‖z‖≤s→‖(complexSlice p u h).eval z‖≤M)
    (hsecond:∀ z:ℂ,‖z‖≤s→‖(complexSlice p u (h+η)).eval z‖≤M)
    (z:ℂ) (hz:‖z‖≤s/2) :
    ‖(sourceShiftPolynomial p u h).derivative.eval z‖≤4*M/η := by
  have hkR:(1:ℝ)≤k:=by exact_mod_cast hk
  have hηhalf:η≤s/2:=hηs.trans (div_le_div_of_nonneg_left hs.le (by norm_num) (by linarith only [hkR]))
  have hdiff:∀ w:ℂ,‖w‖≤s/2→
      ‖polynomialCentralDifference (sourceShiftPolynomial p u h) η w‖≤2*M/η:=by
    intro w hw
    rw [sourceShiftPolynomial_difference,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη]
    apply div_le_div_of_nonneg_right _ hη.le
    apply (norm_sub_le _ _).trans
    have h1:=hsecond w (by linarith only [hw,hs])
    have hstep:‖(η:ℂ)*I‖=η:=by simp only [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hη]
    have h2:=hfirst (w-(η:ℂ)*I) (by
      have hh:=norm_sub_le w ((η:ℂ)*I)
      rw [hstep] at hh
      linarith only [hh,hw,hηhalf])
    linarith only [h1,h2]
  have hd:(sourceShiftPolynomial p u h).derivative.natDegree≤k:=
    ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans
      ((sourceShiftPolynomial_natDegree p u h).trans hdeg)
  have hh:=polynomial_derivative_bound_of_difference (sourceShiftPolynomial p u h) k hk hd
    s η (2*M/η) hs hη hηs hdiff z hz
  convert hh using 1; ring

theorem two_height_global_derivative_bound (p:ℂ[X]) (u:ℂ) (hu:‖u‖=1)
    (k:ℕ) (hk:0<k) (hdeg:p.natDegree≤k)
    (h s η M H r:ℝ) (hs:0<s) (hη:0<η) (hηs:η≤s/(16*(k:ℝ)))
    (hM:0≤M) (hH:|h|≤H) (hr:s/2≤r+H)
    (hfirst:∀ z:ℂ,‖z‖≤s→‖(complexSlice p u h).eval z‖≤M)
    (hsecond:∀ z:ℂ,‖z‖≤s→‖(complexSlice p u (h+η)).eval z‖≤M)
    (z:ℂ) (hz:‖z‖≤r) :
    ‖p.derivative.eval z‖≤(4*M/η)*(2*(r+H)/s)^k := by
  have hu0:u≠0:=norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let w:ℂ:=u⁻¹*z-(h:ℂ)*I
  have hw:‖w‖≤r+H:=by
    have hh:=norm_sub_le (u⁻¹*z) ((h:ℂ)*I)
    simp only [norm_mul,norm_inv,hu,inv_one,one_mul,norm_I,mul_one,
      norm_real,Real.norm_eq_abs] at hh
    exact hh.trans (add_le_add hz hH)
  have hd:(sourceShiftPolynomial p u h).derivative.natDegree≤k:=
    ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans
      ((sourceShiftPolynomial_natDegree p u h).trans hdeg)
  have hlocal:=fun v hv => two_height_local_derivative_bound p u k hk hdeg h s η M
    hs hη hηs hM hfirst hsecond v hv
  have hh:=polynomial_disk_growth (sourceShiftPolynomial p u h).derivative k hd
    (s/2) (by positivity) (4*M/η) (by positivity) hlocal (r+H) hr w hw
  rw [sourceShiftPolynomial_derivative_eval,norm_mul,hu,mul_one] at hh
  have he:u*(w+(h:ℂ)*I)=z:=by dsimp [w]; field_simp; ring
  rw [he] at hh
  convert hh using 1; congr 2; field_simp

end EHP

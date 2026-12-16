module

public import EHP.AngularInvariance
public import EHP.RootDirections

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Set
open scoped Topology

namespace EHP

theorem continuous_modelProjectionSlope (m : ℕ) : Continuous (modelProjectionSlope m) := by
  unfold modelProjectionSlope normalProjection
  fun_prop

theorem modelProjectionSlope_periodic (m : ℕ) (hm : 0 < m) :
    Function.Periodic (modelProjectionSlope m) (Real.pi/(m:ℝ)) := by
  classical
  let a := Real.pi/(m:ℝ)
  let v := Complex.exp ((a:ℂ)*Complex.I)
  let U := nthRootsFinset (2*m) (1:ℂ)
  have hm0 : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have hn : 0 < 2*m := by omega
  have hv0 : v≠0 := Complex.exp_ne_zero _
  have hv : v^(2*m)=1 := by
    dsimp [v,a]
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 1
    congr 1
    push_cast
    field_simp
  intro θ
  have hperm : (∑ u ∈ U, |normalProjection (θ+a) (v*u)|)=
      ∑ u ∈ U, |normalProjection (θ+a) u| := by
    apply Finset.sum_bij (fun u _ => v*u)
    · intro u hu
      apply (mem_nthRootsFinset hn 1).mpr
      rw [mul_pow,hv,(mem_nthRootsFinset hn 1).mp hu,one_mul]
    · intro u hu w hw he
      exact mul_left_cancel₀ hv0 he
    · intro w hw
      refine ⟨v⁻¹*w,?_,by simp [hv0]⟩
      apply (mem_nthRootsFinset hn 1).mpr
      rw [mul_pow,inv_pow,hv,inv_one,one_mul]
      exact (mem_nthRootsFinset hn 1).mp hw
    · intro u hu
      rfl
  change (∑ u ∈ U, |normalProjection (θ+a) u|)=∑ u ∈ U, |normalProjection θ u|
  rw [← hperm]
  apply Finset.sum_congr rfl
  intro u hu
  exact congrArg abs (normalProjection_rotation θ a u)

theorem integral_modelProjectionSlope_period (m : ℕ) (hm : 0 < m) :
    (∫ θ in (0:ℝ)..Real.pi/(m:ℝ), modelProjectionSlope m θ)=4 := by
  have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have hi (a b : ℝ) : IntervalIntegrable (modelProjectionSlope m) volume a b :=
    (continuous_modelProjectionSlope m).intervalIntegrable a b
  have h := (modelProjectionSlope_periodic m hm).intervalIntegral_add_zsmul_eq (m:ℤ) 0 hi
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast,mul_div_cancel₀ _ hmR] at h
  have ht := integral_modelProjectionSlope m hm
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.pi_pos.le] at ht
  rw [ht] at h
  exact (mul_left_cancel₀ hmR (by nlinarith : (m:ℝ)*
    (∫ θ in (0:ℝ)..Real.pi/(m:ℝ), modelProjectionSlope m θ)=(m:ℝ)*4))

theorem integral_modelProjectionSlope_sampled (m k : ℕ) (hm : 0 < m) (ψ : ℝ) :
    (∫ θ in Icc (0:ℝ) Real.pi,
      modelProjectionSlope m (θ-(ψ-(k:ℝ)*θ)/(m:ℝ)))=4*m := by
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hnR : (0:ℝ)<m+k := by positivity
  let c : ℝ := ((m:ℝ)+(k:ℝ))/(m:ℝ)
  let d : ℝ := -ψ/(m:ℝ)
  have hc : c≠0 := ne_of_gt (div_pos hnR hmR)
  have harg (θ : ℝ) : θ-(ψ-(k:ℝ)*θ)/(m:ℝ)=c*θ+d := by
    dsimp [c,d]
    field_simp
    ring
  have hi (a b : ℝ) : IntervalIntegrable (modelProjectionSlope m) volume a b :=
    (continuous_modelProjectionSlope m).intervalIntegrable a b
  have hp := modelProjectionSlope_periodic m hm
  have hmul := hp.intervalIntegral_add_zsmul_eq ((m+k):ℤ) d hi
  have hbase := hp.intervalIntegral_add_eq d 0
  rw [zero_add,integral_modelProjectionSlope_period m hm] at hbase
  rw [hbase] at hmul
  simp only [zsmul_eq_mul,Int.cast_add,Int.cast_natCast] at hmul
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.pi_pos.le]
  simp_rw [harg]
  rw [intervalIntegral.integral_comp_mul_add _ hc d,mul_zero,zero_add]
  rw [show c*Real.pi+d=d+((m:ℝ)+(k:ℝ))*(Real.pi/(m:ℝ)) by dsimp [c]; ring,hmul]
  simp only [smul_eq_mul]
  dsimp [c]
  field_simp

end EHP

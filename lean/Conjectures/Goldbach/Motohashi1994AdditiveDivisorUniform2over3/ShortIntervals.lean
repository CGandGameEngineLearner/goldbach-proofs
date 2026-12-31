import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.WideIntervals
-- SPDX-License-Identifier: Apache-2.0

/-! Bound the translated kernels and the signed oscillatory terms
on short intervals. -/

/-! ## Profile High -/

section
/-! The stationary modes require only an interpolated singleton estimate. -/
noncomputable section
namespace UniformDivisor.Spectral
open Set Real Filter MeasureTheory HeathBrown1979 DiAdditiveResearch.Arithmetic
open scoped Topology ContDiff

theorem profile_high_bound (hmass : HybridMass) {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/300) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℝ in atTop, ∀ (h : ℕ) (Δ : ℝ),
      (h:ℝ) ≤ M^2 → profile M h * M^(2*ν) ≤ Δ → Δ ≤ M →
      ‖high h M Δ ν‖ ≤ C*h.divisors.card*profile M h*M^(21*ν) := by
  obtain ⟨A,hA,a⟩ := profile_uniform_global_retained_power hmass hn (by linarith) hn (by linarith)
  obtain ⟨V,hV,HV⟩ := sharpWindow_variation
  refine ⟨A*V,by positivity,?_⟩
  filter_upwards [a,eventually_ge_atTop (1:ℝ)] with M H hm
  intro h Δ hh hd hu
  have hp := one_pos.trans_le hm
  have hbudget : 0 < profile M h := one_pos.trans_le (profile_ge hm)
  have dp := (Real.rpow_pos_of_pos hp _).trans_le (profile_width hm hn hd)
  have w : ContDiff ℝ 2 (sharpWindow M Δ) := (sharpWindow_data hp dp hu).1.of_le (by decide)
  have v := HV hp dp hu
  have p := H h hh Δ 1 hd le_rfl _ w
  have q := Real.rpow_le_rpow_of_exponent_le hm (by linarith : 13*ν/2+14*ν ≤ 21*ν)
  apply p.trans
  calc _ ≤ A*h.divisors.card*profile M h*M^(21*ν)*V :=
            mul_le_mul (mul_le_mul_of_nonneg_left q (by positivity)) v
              (cutoffVariation_nonneg _ hp.le) (by positivity)
       _ = _ := by ring

end UniformDivisor.Spectral
end
end

/-! ## Twin Decay -/

section
/-! A pair of translated Cauchy kernels controls the small-argument
transforms, uniformly for spectral orders with real part at most 1/2. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set BlueMod.FI BlueMod.FI.Bessel Erdos287.BesselTransform
open scoped ContDiff

def bumps (τ v : ℝ) := (1+(v+log τ)^2)⁻¹ + (1+(-v+log τ)^2)⁻¹

theorem bumps_nonneg (τ v : ℝ) : 0 ≤ bumps τ v := by unfold bumps; positivity

theorem bumps_integrable (τ : ℝ) : Integrable (bumps τ) := by
  have h := integrable_inv_one_add_sq.comp_add_right (log τ)
  exact h.add h.comp_neg

theorem bumps_integral (τ : ℝ) : ∫ v, bumps τ v = 2*Real.pi := by
  let F := fun x : ℝ => (1+x^2)⁻¹
  have h := integrable_inv_one_add_sq.comp_add_right (log τ)
  unfold bumps
  rw [integral_add h h.comp_neg,integral_neg_eq_self (fun v : ℝ => F (v+log τ)) volume,
    integral_add_right_eq_self F,show (∫ x, F x) = Real.pi from integral_univ_inv_one_add_sq]
  ring

theorem exp_cosh_left (v : ℝ) : exp |v| ≤ 2*cosh v := by
  rw [Real.cosh_eq]
  rcases le_total 0 v with h|h
  · rw [abs_of_nonneg h];linarith [Real.exp_pos (-v)]
  · rw [abs_of_nonpos h];linarith [Real.exp_pos v]

theorem bump_algebra {w b q : ℝ} (_hb : 0 ≤ b) (hq : 0 ≤ q)
    (ha : q ≤ b) (hu : q*exp w ≤ 2*b) :
    exp (w/2)*q*(1+w^2) ≤ 12*b := by
  have h : 1+w^2 ≤ 8*cosh (w/2) := by nlinarith only [one_add_sq_le_two_cosh (w/2)]
  calc
    _ ≤ exp (w/2)*q*(8*cosh (w/2)) := by gcongr
    _ = 4*(q*exp w+q) := by
      rw [Real.cosh_eq]
      have e : exp (w/2)*exp (w/2) = exp w := by rw [←Real.exp_add,add_halves]
      have f : exp (w/2)*exp (-(w/2)) = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
      linear_combination 4*q*e+4*q*f
    _ ≤ _ := by linarith

lemma decay_slope {q t b : ℝ} (hq : 0 ≤ q) (_ht : 0 ≤ t) (h : q ≤ b) (u : q*t^2 ≤ b) :
    q*t ≤ b := by
  rcases le_total t 1 with a|a
  · exact (mul_le_of_le_one_right hq a).trans h
  · exact (mul_le_mul_of_nonneg_left (le_self_pow₀ a (by decide : 2 ≠ 0)) hq).trans u

theorem bump_bound {τ q b : ℝ} (ht : 0 < τ) {v : ℝ} (hq : 0 ≤ q)
    (h : q ≤ b) (u : q*(τ*cosh v)^2 ≤ b) :
    exp (|v|/2)*q ≤ 12*b/√τ*bumps τ v := by
  have hb := hq.trans h
  have e : exp (|v|+log τ) = exp |v| *τ := by rw [exp_add,exp_log ht]
  have u1 : q*exp (|v|+log τ) ≤ 2*b := by
    rw [e]
    have a := decay_slope hq (mul_nonneg ht.le (cosh_pos v).le) h u
    nlinarith only [a,mul_le_mul_of_nonneg_left (exp_cosh_left v) (mul_nonneg hq ht.le)]
  have d := bump_algebra hb hq h u1
  have hv : (1+(|v|+log τ)^2)⁻¹ ≤ bumps τ v := by
    unfold bumps
    rcases le_total 0 v with hv|hv
    · rw [abs_of_nonneg hv];exact le_add_of_nonneg_right (by positivity)
    · rw [abs_of_nonpos hv];exact le_add_of_nonneg_left (by positivity)
  have hr : exp ((|v|+log τ)/2) = exp (|v|/2)*√τ := by
    rw [add_div,Real.exp_add,Real.exp_half (log τ),Real.exp_log ht]
  rw [hr] at d
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 12*b/√τ))
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  linarith only [d]

theorem bump_bound_plain {τ q b : ℝ} (ht : 0 < τ) {v : ℝ} (hq : 0 ≤ q)
    (h : q ≤ b) (u : q*(τ*cosh v)^2 ≤ b) :
    q ≤ 12*b/√τ*bumps τ v :=
  (le_mul_of_one_le_left hq (Real.one_le_exp (by positivity))).trans (bump_bound ht hq h u)

theorem bump_majorant {F : ℝ → ℂ} {τ B : ℝ} (h : ∀ v, ‖F v‖ ≤ B*bumps τ v) :
    ‖∫ v, F v‖ ≤ B*(2*Real.pi) := by
  apply (norm_integral_le_of_norm_le ((bumps_integrable τ).const_mul B)
    (Filter.Eventually.of_forall h)).trans_eq
  rw [integral_const_mul,bumps_integral]

theorem bump_majorant_on {F : ℝ → ℂ} {τ B : ℝ} {s : Set ℝ} (hb : 0 ≤ B)
    (h : ∀ v, ‖F v‖ ≤ B*bumps τ v) :
    ‖∫ v in s, F v‖ ≤ B*(2*Real.pi) := by
  have hi := (bumps_integrable τ).const_mul B
  apply (norm_integral_le_of_norm_le hi.integrableOn (Filter.Eventually.of_forall h)).trans
  refine (setIntegral_le_integral hi (Filter.Eventually.of_forall fun v =>
    mul_nonneg hb (bumps_nonneg τ v))).trans_eq ?_
  rw [integral_const_mul,bumps_integral]

end UniformDivisor.Spectral
end
end

/-! ## Short Jets -/

section
/-!
Logarithmic tests on positive scales, allowing scales below one.
Adapted from BlueKloostermanModulationV2 packs 32 and 47 by the
Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Filter BlueMod.FI BlueMod.FI.Bessel Erdos287.BesselTransform
open scoped Topology ContDiff

variable {y0 c1 N : ℝ} {φ : ℝ → ℂ}

lemma short_lo_le_hi (hy0 : 0 < y0) (hc1 : 1 ≤ c1) : y0 / c1 ≤ c1 * y0 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ c1 - 1) (by linarith : (0:ℝ) ≤ y0),
    mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ c1 - 1) (by linarith : (0:ℝ) ≤ y0))
      (by linarith : (0:ℝ) ≤ c1)]

lemma short_log_lo_le_hi (hy0 : 0 < y0) (hc1 : 1 ≤ c1) : Real.log (y0 / c1) ≤ Real.log (c1 * y0) :=
  Real.log_le_log (by positivity) (short_lo_le_hi hy0 hc1)

lemma short_log_hi_sub_lo (hy0 : 0 < y0) (hc1 : 1 ≤ c1) :
    Real.log (c1 * y0) - Real.log (y0 / c1) = 2 * Real.log c1 := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  ring

lemma short_exp_facts (hy0 : 0 < y0) (hc1 : 1 ≤ c1) {u : ℝ}
    (hu : u ∈ Icc (Real.log (y0 / c1)) (Real.log (c1 * y0))) :
    Real.exp u ^ 2 ≤ (c1 * y0) ^ 2 ∧ Real.exp (-2 * u) ≤ c1 ^ 2 / y0 ^ 2 ∧
      Real.exp (-2 * u) * Real.exp u ^ 2 = 1 := by
  have hm := exp_mem_Icc (by positivity) (by positivity) hu
  have hX := Real.exp_pos u
  have he : Real.exp (-2 * u) * Real.exp u ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show -2 * u + (u + u) = 0 by ring, Real.exp_zero]
  refine ⟨pow_le_pow_left₀ hX.le hm.2 2, ?_, he⟩
  have hlo : (y0 / c1) ^ 2 ≤ Real.exp u ^ 2 := pow_le_pow_left₀ (by positivity) hm.1 2
  have hc : (0 : ℝ) < c1 := by linarith
  rw [div_pow, div_le_iff₀ (by positivity)] at hlo
  rw [le_div_iff₀ (by positivity)]
  have hE := (Real.exp_pos (-2 * u)).le
  nlinarith [mul_le_mul_of_nonneg_left hlo hE]

lemma short_kMode_eq_zero (hy0 : 0 < y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) (k j : ℕ) (u : ℝ)
    (hu : u ∉ Icc (Real.log (y0 / c1)) (Real.log (c1 * y0))) : kMode (gj φ 0) k j u = 0 := by
  rw [kMode_eq_power, iteratedDeriv_gj hφ.1, gj_eq_zero (by positivity) hφ.2.1 j u hu, mul_zero]

lemma short_opH_eq_zero (hy0 : 0 < y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) (u : ℝ)
    (hu : u ∉ Icc (Real.log (y0 / c1)) (Real.log (c1 * y0))) :
    opH (gj φ 0) u = 0 ∧ opH1 (gj φ 0) u = 0 ∧ opH2 (gj φ 0) u = 0 := by
  simp only [opH, opH1, opH2, short_kMode_eq_zero hy0 hc1 hφ _ _ u hu]
  norm_num

lemma short_A2_gj_le (hy0 : 0 < y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) (j : ℕ) (hj : j ≤ 4) :
    A2 (gj φ j) ≤ 6 * N * (c1 ^ 2 / y0 ^ 2) * (2 * Real.log c1) := by
  have hN := BlueMod.FI.testClass_N_nonneg hφ
  have d1 : deriv (gj φ j) = gj φ (j + 1) := deriv_gj hφ.1 j
  have d2 : deriv (gj φ (j + 1)) = gj φ (j + 1 + 1) := deriv_gj hφ.1 (j + 1)
  rw [← short_log_hi_sub_lo hy0 hc1]
  unfold A2
  rw [d1, d2]
  apply integral_le_of_supp (short_log_lo_le_hi hy0 hc1)
  · intro u hu
    simp [gj_eq_zero (by positivity : 0 < y0 / c1) hφ.2.1 _ u hu]
  · intro u hu
    obtain ⟨_, he, _⟩ := short_exp_facts hy0 hc1 hu
    rw [Real.norm_of_nonneg (by positivity)]
    have hb : ‖gj φ (j + 1 + 1) u - 3 * gj φ (j + 1) u + 2 * gj φ j u‖ ≤ N + 3 * N + 2 * N :=
      norm_add_le_of_le (norm_sub_le_of_le (hφ.2.2 (j + 1 + 1) (by omega) _)
        (norm_ofNat_mul_le 3 (hφ.2.2 (j + 1) (by omega) _)))
        (norm_ofNat_mul_le 2 (hφ.2.2 j (by omega) _))
    calc ‖gj φ (j + 1 + 1) u - 3 * gj φ (j + 1) u + 2 * gj φ j u‖ * Real.exp (-2 * u)
        ≤ (N + 3 * N + 2 * N) * (c1 ^ 2 / y0 ^ 2) :=
          mul_le_mul hb he (Real.exp_pos _).le (by linarith)
      _ = 6 * N * (c1 ^ 2 / y0 ^ 2) := by ring


structure TransformControl (f : ℝ → ℂ) (τ B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  mass : A0 f ≤ B
  curvature : A2 f * τ^2 ≤ B

def jetCost (N : ℝ) := 248*8^2*N*(2*Real.log 8)

lemma jetCost_nonneg (h : 0 ≤ N) : 0 ≤ jetCost N := by
  unfold jetCost
  exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))

theorem control_gj (hy : 0 < y0) (hφ : TestClass y0 8 N φ) (j : ℕ) (hj : j ≤ 4) :
    TransformControl (gj φ j) y0 (jetCost N) := by
  have hN := BlueMod.FI.testClass_N_nonneg hφ
  have hL := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
  refine ⟨contDiff_gj hφ.1 j,HasCompactSupport.intro isCompact_Icc
    (fun u hu => gj_eq_zero (by positivity : 0 < y0 / 8) hφ.2.1 j u hu),?_,?_⟩
  · apply le_trans (b:=N*(2*Real.log 8))
    · rw [← short_log_hi_sub_lo hy (by norm_num : (1:ℝ) ≤ 8)]
      unfold A0
      apply integral_le_of_supp (short_log_lo_le_hi hy (by norm_num : (1:ℝ) ≤ 8))
      · intro u hu;rw [gj_eq_zero (by positivity) hφ.2.1 j u hu,norm_zero]
      · intro u _;rw [norm_norm];exact hφ.2.2 _ (by omega : j ≤ 6) _
    · unfold jetCost
      nlinarith only [mul_nonneg hN hL]
  · apply (mul_le_mul_of_nonneg_right (short_A2_gj_le hy (by norm_num) hφ j hj) (sq_nonneg y0)).trans
    unfold jetCost
    field_simp
    linarith only [hN]

theorem control_op (hy : 0 < y0) (hu : 8*y0 ≤ 1) (hφ : TestClass y0 8 N φ) :
    TransformControl (kTestOperator (kTestOperator (gj φ 0))) y0 (jetCost N) := by
  have h8 : (1:ℝ) ≤ 8 := by norm_num
  have hN := BlueMod.FI.testClass_N_nonneg hφ
  have hL := Real.log_nonneg h8
  have h := control_gj hy hφ 0 (by decide)
  have hf := h.smooth
  have hh : kTestOperator (kTestOperator (gj φ 0)) = opH (gj φ 0) := op_two_eq hf
  have d1 : deriv (opH (gj φ 0)) = opH1 (gj φ 0) := funext fun u => (hasDerivAt_opH hf u).deriv
  have d2 : deriv (opH1 (gj φ 0)) = opH2 (gj φ 0) := funext fun u => (hasDerivAt_opH1 hf u).deriv
  have l : (8*y0)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (by positivity) hu 2
  have f (u : ℝ) (h : Real.exp u ^ 2 ≤ (8*y0)^2) :
      ‖opH (gj φ 0) u‖ ≤ 12*N ∧ ‖opH1 (gj φ 0) u‖ ≤ 36*N ∧ ‖opH2 (gj φ 0) u‖ ≤ 116*N := by
    have a := h.trans l
    have b : (Real.exp u ^ 2)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (sq_nonneg _) a 2
    have i := mul_le_of_le_one_left hN a
    have k := mul_le_of_le_one_left hN b
    exact ⟨by linarith only [norm_opH_le hφ u,i,k],by linarith only [norm_opH1_le hφ u,i,k],
      by linarith only [norm_opH2_le hφ u,i,k]⟩
  suffices a : A0 (opH (gj φ 0)) ≤ jetCost N ∧ A2 (opH (gj φ 0))*y0^2 ≤ jetCost N from
    ⟨kTestOperator_smooth (kTestOperator_smooth h.smooth),
      kTestOperator_compact (kTestOperator_compact h.compact),hh.symm ▸ a.1,hh.symm ▸ a.2⟩
  constructor
  · apply le_trans (b:=12*N*(2*Real.log 8))
    · rw [← short_log_hi_sub_lo hy h8]
      unfold A0
      apply integral_le_of_supp (short_log_lo_le_hi hy h8)
      · intro u hu;rw [(short_opH_eq_zero hy h8 hφ u hu).1,norm_zero]
      · intro u hv
        rw [norm_norm]
        exact (f u (short_exp_facts hy h8 hv).1).1
    · unfold jetCost
      nlinarith only [mul_nonneg hN hL]
  · rw [←le_div_iff₀ (sq_pos_of_pos hy)]
    have e : jetCost N/y0^2 = (248*N*(8^2/y0^2))*(2*Real.log 8) := by unfold jetCost;ring
    rw [e,←short_log_hi_sub_lo hy h8]
    unfold A2
    rw [d1,d2]
    apply integral_le_of_supp (short_log_lo_le_hi hy h8)
    · intro u hv
      obtain ⟨z0,z1,z2⟩ := short_opH_eq_zero hy h8 hφ u hv
      simp [z0,z1,z2]
    · intro u hv
      obtain ⟨hx,he,-⟩ := short_exp_facts hy h8 hv
      obtain ⟨a,b,c⟩ := f u hx
      rw [Real.norm_of_nonneg (by positivity)]
      apply mul_le_mul _ he (Real.exp_pos _).le (by positivity)
      apply (norm_add_le_of_le (norm_sub_le_of_le c (norm_ofNat_mul_le 3 b))
        (norm_ofNat_mul_le 2 a)).trans
      linarith

end UniformDivisor.Spectral
end
end

/-! ## Short Cosine -/

section
/-!
An estimate for the cosine transform of the logarithmic source.
The third derivative identity uses the conventions of the Goldbach-Proofs
contributors in BlueKloostermanModulationV2 pack 32 (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Filter BlueMod.FI BlueMod.FI.Bessel Erdos287.BesselTransform
open scoped Topology ContDiff

variable {τ B N : ℝ} {f φ : ℝ → ℂ}

theorem TransformControl.pos (h : TransformControl f τ B) : 0 ≤ B := (A0_nonneg _).trans h.mass

theorem exp_cosh_upper {r v : ℝ} (h : |r| ≤ |v|/2) : cosh r ≤ exp (|v|/2) := by
  rw [Real.cosh_eq]
  obtain ⟨a,b⟩ := abs_le.mp h
  linarith [Real.exp_le_exp.mpr b,Real.exp_le_exp.mpr (show -r ≤ |v|/2 by linarith)]

theorem fe_bump (ht : 0 < τ) (h : TransformControl f τ B) (v : ℝ) :
    exp (|v|/2)*‖Fe f 0 v‖ ≤ 24*B/√τ*bumps τ v := by
  rw [show (24:ℝ)*B=12*(2*B) by ring]
  apply bump_bound ht (norm_nonneg _)
  · unfold Fe
    apply (norm_add_le ..).trans
    rw [two_mul]
    exact add_le_add ((norm_lapL_le_A0 h.smooth.continuous h.compact (by simp)).trans h.mass)
      ((norm_lapL_le_A0 h.smooth.continuous h.compact (by simp)).trans h.mass)
  · have hc := Real.cosh_pos v
    calc
      _ ≤ 2*A2 f / cosh v ^ 2 * (τ*cosh v)^2 :=
        mul_le_mul_of_nonneg_right (norm_Fe_le h.smooth h.compact le_rfl v) (sq_nonneg _)
      _ = 2*(A2 f*τ^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h.curvature (by norm_num)

theorem short_rep (ht : 0 < τ) (h : TransformControl f τ B)
    {ν : ℂ} (hν : |ν.re| ≤ 1/2) :
    ‖repR f ν‖ ≤ 4*Real.pi*(24*B/√τ) := by
  have hb := h.pos
  have hc : 0 ≤ 24*B/√τ := by positivity
  unfold repR
  apply le_trans (b:=24*B/√τ*(2*Real.pi))
  · apply bump_majorant_on hc
    intro v
    rw [norm_mul]
    apply le_trans _ (fe_bump ht h v)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_cosh_le_real_cosh _).trans
    apply exp_cosh_upper
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,abs_mul]
    linarith only [mul_le_mul_of_nonneg_right hν (abs_nonneg v)]
  · linarith only [mul_nonneg Real.pi_pos.le hc]

theorem fe_bump_plain (ht : 0 < τ) (h : TransformControl f τ B) (v : ℝ) :
    ‖Fe f 0 v‖ ≤ 24*B/√τ*bumps τ v :=
  (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans (fe_bump ht h v)

lemma p3_budget {v L : ℝ} (h₁ : ‖Fe (deriv f) 0 v‖ ≤ L)
    (h₂ : ‖Fe (deriv (deriv f)) 0 v‖ ≤ L) (h₃ : ‖Fe (deriv (deriv (deriv f))) 0 v‖ ≤ L) :
    ‖P3 f v‖ ≤ 6*L := by
  have h := norm_thC_le v
  have k := norm_shC_le_one v
  have hl := (norm_nonneg _).trans h₁
  unfold P3
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (le_refl _)).trans
  simp only [norm_mul,Complex.norm_ofNat]
  calc
    _ ≤ 2*1*1*L + 3*1*1*L + 1*1*1*L := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 900000 in
theorem cosine_decay (ht : 0 < τ) (hφ : TestClass τ 8 N φ) {t : ℝ} (hp : 0 < t) :
    ‖∫ v in Ici (0:ℝ), (Real.cos (2*t*v) : ℂ)*Fe (gj φ 0) 0 v‖ ≤
      Real.pi/(16*t^3)*(12*(24*jetCost N/√τ)) := by
  let F := gj φ 0
  let a := 24*jetCost N/√τ
  have h := control_gj ht hφ 0 (by decide)
  have hf := h.smooth
  have hc := h.compact
  have hi : Integrable (fun v => (Real.cos (2*t*v) : ℂ)*Fe F 0 v) := by
    have u := integrable_mul_bdd (h:=fun v => Fe F 0 v) (k:=fun v => (Real.cos (2*t*v):ℂ))
      (continuous_Fe_zero hf hc) (by fun_prop) (fun v => norm_Fe_le' hf hc le_rfl v)
      (fun v => norm_cosC_le t v)
    refine u.congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.mul_apply];ring
  have hu : ‖∫ v, P3 F v * (Real.sin (2*t*v):ℂ)‖ ≤ 6*a*(2*Real.pi) := by
    apply bump_majorant (τ:=τ)
    intro v
    rw [norm_mul,mul_assoc 6 a]
    apply (mul_le_of_le_one_right (norm_nonneg (P3 F v)) (norm_sinC_le t v)).trans
    apply p3_budget
    · rw [show deriv F = gj φ 1 from deriv_gj hφ.1 0]
      exact fe_bump_plain ht (control_gj ht hφ 1 (by decide)) _
    · rw [show deriv F = gj φ 1 from deriv_gj hφ.1 0,deriv_gj hφ.1]
      exact fe_bump_plain ht (control_gj ht hφ 2 (by decide)) _
    · rw [show deriv F = gj φ 1 from deriv_gj hφ.1 0,deriv_gj hφ.1,deriv_gj hφ.1]
      exact fe_bump_plain ht (control_gj ht hφ 3 (by decide)) _
  rw [←integral_cos_Fe_eq hf hc t,norm_mul,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hp.le,Complex.norm_ofNat] at hu
  rw [integral_Ici_eq_half_of_even hi (fun v => by simp only [Fe_neg,mul_neg,Real.cos_neg]),
    norm_mul,show ‖(1/2:ℂ)‖=(1/2:ℝ) by norm_num,div_mul_eq_mul_div Real.pi,le_div_iff₀ (by positivity)]
  dsimp only [F,a] at hu
  linarith only [hu]

end UniformDivisor.Spectral
end
end

/-! ## Short Shift -/

section
/-!
Contour rotation of the K-transform at small arguments. The shift
identity and conventions are from BlueKloostermanModulationV2 pack 32,
Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Filter BlueMod.FI BlueMod.FI.Bessel Erdos287.BesselTransform
open scoped Topology ContDiff

variable {τ B N : ℝ} {f φ : ℝ → ℂ}

theorem laplace_bump (ht : 0 < τ) (hu : τ ≤ 1) (h : TransformControl f τ B)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ < Real.pi/2) (v : ℝ) :
    ‖lapL f (wRot δ v)‖ ≤ 24*B/√τ*bumps τ v := by
  have hb := h.pos
  have hw := wRot_re_nonneg hδ hd.le v
  have hp : 0 < (wRot δ v).re := by
    rw [wRot_re]
    exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hd⟩) (Real.cosh_pos _)
  have hn : wRot δ v ≠ 0 := by intro e;rw [e] at hp;exact lt_irrefl _ hp
  have a := (norm_lapL_le_A0 h.smooth.continuous h.compact hw).trans h.mass
  have b := (le_div_iff₀ (by positivity)).mp (norm_lapL_le_A2 h.smooth h.compact hw hn)
  have t : cosh v^2 ≤ 1+‖wRot δ v‖^2 := by
    rw [Real.cosh_sq,wRot_normSq];linarith [sq_nonneg (Real.cos δ)]
  rw [show (24:ℝ)*B=12*(2*B) by ring]
  apply bump_bound_plain ht (norm_nonneg _) (a.trans (by linarith))
  rw [mul_pow]
  calc
    _ ≤ ‖lapL f (wRot δ v)‖*(τ^2*(1+‖wRot δ v‖^2)) := by gcongr
    _ = ‖lapL f (wRot δ v)‖*τ^2+‖lapL f (wRot δ v)‖*‖wRot δ v‖^2*τ^2 := by ring
    _ ≤ B*1+A2 f*τ^2 := add_le_add (mul_le_mul a (show τ^2 ≤ 1 by simpa using pow_le_pow_left₀ ht.le hu 2) (sq_nonneg _) hb) (mul_le_mul_of_nonneg_right b (sq_nonneg _))
    _ ≤ _ := by linarith [h.curvature]

lemma short_rotate (ht : 0 < τ) (hu : τ ≤ 1) (h : TransformControl f τ B)
    {y δ : ℝ} (hy : 0 ≤ y) (hδ : 0 ≤ δ) (hd : δ < Real.pi/2) :
    ‖kTestIntegral y f‖ ≤ exp (-(y*δ))*(24*B/√τ)*Real.pi := by
  have e := two_kTestIntegral_eq_shift h.smooth.continuous h.compact hy hδ hd
  have a : ‖∫ v : ℝ, Complex.exp ((y:ℂ)*(-(δ:ℂ)+(v:ℂ)*Complex.I))*lapL f (wRot δ v)‖ ≤
      exp (-(y*δ))*(24*B/√τ)*(2*Real.pi) := by
    apply bump_majorant (τ:=τ)
    intro v
    rw [norm_mul,Complex.norm_exp]
    have hre : ((y:ℂ)*(-(δ:ℂ)+(v:ℂ)*Complex.I)).re = -(y*δ) := by
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im]
      ring
    rw [hre,mul_assoc (exp (-(y*δ)))]
    exact mul_le_mul_of_nonneg_left (laplace_bump ht hu h hδ hd v) (Real.exp_pos _).le
  rw [←e,norm_mul,Complex.norm_ofNat] at a
  linarith

theorem short_k (ht : 0 < τ) (hu : τ ≤ 1) (h : TransformControl f τ B)
    {y : ℝ} (hy : 0 ≤ y) :
    Real.cosh (Real.pi*y/2)*‖kTestIntegral y f‖ ≤ (24*B/√τ)*Real.pi := by
  have hb := h.pos
  have hcont : Continuous (fun δ => exp (-(y*δ))*(24*B/√τ)*Real.pi) := by fun_prop
  have z := (hcont.tendsto (Real.pi/2)).mono_left (nhdsWithin_le_nhds (s:=Iio (Real.pi/2)))
  have a : ‖kTestIntegral y f‖ ≤ exp (-(y*(Real.pi/2)))*(24*B/√τ)*Real.pi := by
    apply ge_of_tendsto z
    have hev : ∀ᶠ δ in 𝓝[<] (Real.pi/2), 0 < δ :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by positivity))
    filter_upwards [hev,self_mem_nhdsWithin] with δ hδ hd
    exact short_rotate ht hu h hy hδ.le hd
  have k : Real.cosh (Real.pi*y/2) ≤ exp (y*(Real.pi/2)) := by
    rw [Real.cosh_eq]
    have d : -(Real.pi*y/2) ≤ Real.pi*y/2 := neg_le_self (by positivity)
    rw [show y*(Real.pi/2)=Real.pi*y/2 by ring]
    linarith [Real.exp_le_exp.mpr d]
  apply (mul_le_mul k a (norm_nonneg _) (by positivity)).trans_eq
  rw [Real.exp_neg]
  field_simp

theorem short_k_decay (ht : 0 < τ) (hu : 8*τ ≤ 1) (hφ : TestClass τ 8 N φ)
    {y : ℝ} (hy : 0 ≤ y) :
    Real.cosh (Real.pi*y/2)*(y^4*‖kTestIntegral y (gj φ 0)‖) ≤
      (24*jetCost N/√τ)*Real.pi := by
  have h := control_gj ht hφ 0 (by decide)
  have hf := h.smooth
  have hc := h.compact
  have hf1 := kTestOperator_smooth hf
  have hcc := kTestOperator_compact hc
  have eq : kTestIntegral y (kTestOperator (kTestOperator (gj φ 0))) =
      (y:ℂ)^2*((y:ℂ)^2*kTestIntegral y (gj φ 0)) := by
    rw [kTestIntegral_operator hf hc y,kTestIntegral_operator hf1 hcc y]
  have hn : ‖kTestIntegral y (kTestOperator (kTestOperator (gj φ 0)))‖ =
      y^4*‖kTestIntegral y (gj φ 0)‖ := by
    rw [eq,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs];ring
  rw [←hn]
  exact short_k ht (by linarith) (control_op ht hu hφ) hy

end UniformDivisor.Spectral
end
end

/-! ## Short Opposite -/

section
/-! The real and imaginary orders of the K-transform. The support
argument uses BlueKloostermanModulationV2 pack 32, Goldbach-Proofs
contributors (Apache-2.0). -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Filter BlueMod.FI BlueMod.FI.Bessel Erdos287.BesselTransform
open scoped Topology ContDiff

variable {τ N : ℝ} {φ : ℝ → ℂ}

lemma exp_decay_four {x : ℝ} (hx : 0 ≤ x) : exp (-x)*x^2 ≤ 4 := by
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  have a : x ≤ 2*exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  apply (pow_le_pow_left₀ hx a 2).trans_eq
  rw [mul_pow,sq (exp _),←Real.exp_add,add_halves];ring

theorem real_order_short {r x : ℝ} (hr : 3/16 ≤ r) (hx : 0 < x) :
    |kerK r x| ≤ (12*4/√x)*(2*Real.pi) := by
  have ht : thpar r ≤ 1/4 := by
    unfold thpar
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have ht0 : 0 ≤ thpar r := Real.sqrt_nonneg _
  let G := fun v : ℝ => (12*4/√x)*bumps x v
  have hgi : Integrable G := (bumps_integrable x).const_mul _
  unfold kerK
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hgi.integrableOn (Eventually.of_forall fun v => ?_)).trans ?_
  · rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.cosh_pos _).le]
    have hs : cosh (2*thpar r*v) ≤ exp (|v|/2) := by
      apply exp_cosh_upper
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*thpar r)]
      nlinarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg v)]
    have hv := Real.cosh_pos v
    have h0 : exp (-(x*cosh v)) ≤ 4 := (Real.exp_le_one_iff.mpr (by simp;positivity)).trans
      (by norm_num)
    apply le_trans _ (bump_bound hx (Real.exp_pos _).le h0 (exp_decay_four (by positivity)))
    rw [mul_comm (exp (|v|/2))]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (mul_le_of_le_one_right (Real.cosh_pos _).le
      (by rw [Real.norm_eq_abs];exact Real.abs_cos_le_one _)).trans hs
  · apply (setIntegral_le_integral hgi (Eventually.of_forall fun v =>
      mul_nonneg (by positivity) (bumps_nonneg x v))).trans_eq
    unfold G
    rw [integral_const_mul,bumps_integral]

theorem short_opp_low (ht : 0 < τ) (hφ : TestClass τ 8 N φ)
    {r : ℝ} (hr : 3/16 ≤ r) :
    ‖multOpp φ r‖ ≤ 36864*Real.pi*N/√τ := by
  have hN := BlueMod.FI.testClass_N_nonneg hφ
  have hlo : 0 < τ/8 := by positivity
  have hab : τ/8 ≤ 8*τ := by linarith
  have hpt : ∀ x ∈ Icc (τ/8) (8*τ), ‖((kerK r x/x:ℝ):ℂ)*φ x‖ ≤
      ((12*4*3/√τ)*(2*Real.pi))/(τ/8)*N := by
    intro x hx
    have hx0 := hlo.trans_le hx.1
    have hw : √τ ≤ 3*√x := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hx0.le]
      linarith [hx.1]
    have hk := real_order_short hr hx0
    have hk' : |kerK r x| ≤ 12*4*3/√τ*(2*Real.pi) := by
      apply hk.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hφx : ‖φ x‖ ≤ N := hφ.2.2 0 (by norm_num) x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hx0]
    exact mul_le_mul (div_le_div₀ (by positivity) hk' hlo hx.1) hφx (norm_nonneg _) (by positivity)
  unfold multOpp
  rw [norm_mul,Complex.norm_ofNat]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (t:=Ioi (0:ℝ))
    (s:=Icc (τ/8) (8*τ)) measurableSet_Ioi
    (fun x hx => show x ∈ Ioi (0:ℝ) from hlo.trans_le hx.1) (fun x hx => ?_)]
  · have hfin : volume (Icc (τ/8) (8*τ)) < ⊤ := by rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top
    have hI := norm_setIntegral_le_of_norm_le_const hfin hpt
    rw [Real.volume_real_Icc_of_le hab] at hI
    have h3 : ((12*4*3/√τ)*(2*Real.pi))/(τ/8)*N*(8*τ-τ/8) ≤
        ((12*4*3/√τ)*(2*Real.pi))/(τ/8)*N*(8*τ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    apply (mul_le_mul_of_nonneg_left (hI.trans h3) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    field_simp
    ring
  · have h0 : φ x = 0 := by by_contra h;exact hx.2 (hφ.2.1 h)
    rw [h0,mul_zero]

theorem short_opp_high (ht : 0 < τ) (hu : 8*τ ≤ 1) (hφ : TestClass τ 8 N φ)
    {r : ℝ} (hr : 1/4 ≤ r) :
    ‖multOpp φ r‖ ≤ 2*((24*jetCost N/√τ)*Real.pi)*rho 1 r := by
  have h := control_gj ht hφ 0 (by decide)
  have hN := h.pos
  have hy : 0 ≤ 2*tpar r := by unfold tpar;positivity
  have hC := Real.cosh_pos (Real.pi*tpar r)
  rw [multOpp_eq hr,norm_mul,Complex.norm_ofNat,mul_assoc 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have harg : Real.pi*(2*tpar r)/2 = Real.pi*tpar r := by ring
  unfold rho wdec
  rcases le_total (tpar r) 1 with a|a
  · have hb := short_k ht (by linarith) h hy
    rw [harg] at hb
    rw [max_eq_left a,div_one,one_pow,mul_one,mul_one_div,le_div_iff₀ hC,mul_comm _ (Real.cosh _)]
    exact hb
  · have hb := short_k_decay ht hu hφ hy
    rw [harg] at hb
    have t := one_pos.trans_le a
    have hs : tpar r ^ 3 ≤ (2*tpar r)^4 := by
      apply le_trans (pow_le_pow_right₀ a (by decide : 3 ≤ 4))
      gcongr;linarith
    rw [max_eq_right a,one_div,one_div,inv_pow,←mul_inv,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    apply le_trans _ hb
    rw [show ∀ u : ℝ, u*(Real.cosh (Real.pi*tpar r)*tpar r^3) =
      Real.cosh (Real.pi*tpar r)*(tpar r^3*u) by intro u;ring]
    gcongr

end UniformDivisor.Spectral
end
end

/-! ## Short Same -/

section
/-!
A same-sign multiplier estimate uniform down to scale zero.
Adapted from BlueKloostermanModulationV2 packs 32 and 47 by the
Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Filter BlueMod.FI BlueMod.FI.Bessel Erdos287.BesselTransform
open scoped Topology ContDiff

variable {τ N : ℝ} {φ : ℝ → ℂ}

theorem short_mid (ht : 0 < τ) (hφ : TestClass τ 8 N φ) {r : ℝ}
    (h1 : 3/16 < r) (hr : r < 1/4) :
    ‖multSame0 φ r‖ ≤ 16*(24*jetCost N/√τ) := by
  have h := control_gj ht hφ 0 (by decide)
  have hf := h.smooth
  have hc := h.compact
  obtain ⟨hν, hs⟩ := strip_of_lt h1 hr
  obtain ⟨hθ0, hθ1⟩ := thpar_bounds h1 hr
  have hcos := half_le_norm_cos_nuS h1 hr
  have hR : ‖repR (gj φ 0) (nuS r)‖ ≤ 4 * Real.pi * (24*jetCost N/√τ) := by
    apply short_rep ht h
    rw [nuS_of_le hr.le, Complex.ofReal_re, abs_le]
    constructor <;> linarith
  rw [multSame0_eq_rep hf hc hν hs, norm_mul, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_neg_two]
  have hpi := Real.pi_pos
  have hA : 0 ≤ 24*jetCost N/√τ := by have := h.pos;positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hA hpi.le) (sub_nonneg.mpr hcos)]


theorem short_low (ht : 0 < τ) (hφ : TestClass τ 8 N φ) {r : ℝ}
    (h1 : 3/16 ≤ r) (hr : r < 1/4) :
    ‖multSame0 φ r‖ ≤ 16*(24*jetCost N/√τ) := by
  rcases eq_or_lt_of_le h1 with h|h
  · rw [← h]
    have hT := multSame0_tendsto_edge hφ.1.continuous (by positivity : 0 < τ/8) hφ.2.1
    apply le_of_tendsto hT.norm
    filter_upwards [Ioo_mem_nhdsGT (show (3/16:ℝ) < 1/4 by norm_num)] with s hs
    exact short_mid ht hφ hs.1 hs.2
  · exact short_mid ht hφ h hr

set_option maxHeartbeats 850000 in
theorem short_same (ht : 0 < τ) (hφ : TestClass τ 8 N φ) (r : ℝ) (hr : 3/16 ≤ r) :
    ‖multSame φ r‖ ≤ 16*(24*jetCost N/√τ)*rho 1 r := by
  have h := control_gj ht hφ 0 (by decide)
  have hN := h.pos
  have hf := h.smooth
  have hc := h.compact
  have hy := (one_pos : (0:ℝ)<1)
  have hpi := Real.pi_pos
  let a := 24*jetCost N/√τ
  have ha : 0 ≤ a := by unfold a;positivity
  have hpa := mul_nonneg hpi.le ha
  change _ ≤ 16*a*rho 1 r
  rcases lt_or_ge r (1 / 4) with hr4 | hr4
  ·
    have hrho : rho (1:ℝ) r = 1 := by
      unfold rho wdec
      rw [tpar_eq_zero hr4.le]
      simp
    have hm : multSame φ r = multSame0 φ r := by
      unfold multSame; split_ifs with h
      · exact absurd h hr4.ne
      · rfl
    rw [hrho, mul_one, hm]
    exact short_low ht hφ hr hr4
  rcases eq_or_lt_of_le hr4 with hq | hq
  ·
    rw [← hq]
    have hrho : rho (1:ℝ) (1 / 4) = 1 := by
      unfold rho wdec
      rw [tpar_eq_zero le_rfl]
      simp
    have hm : multSame φ (1 / 4) = -2 / (Real.pi : ℂ) * repR (gj φ 0) 0 := by
      unfold multSame; split_ifs with h
      · exact (tendsto_multSame0_quarter hf hc).limUnder_eq
      · exact absurd rfl h
    rw [hrho, mul_one, hm]
    have hR : ‖repR (gj φ 0) 0‖ ≤ 4 * Real.pi * a :=
      short_rep ht h (by simp)
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hpi.le, norm_neg_two,
      div_mul_eq_mul_div, div_le_iff₀ hpi]
    linarith
  ·
    have hm : multSame φ r = multSame0 φ r := by
      unfold multSame; split_ifs with h
      · exact absurd h hq.ne'
      · rfl
    rw [hm, norm_multSame0_eq_of_gt hf hc hq]
    have ht0 : 0 < tpar r := Real.sqrt_pos.mpr (by linarith)
    have hsize : ‖∫ v in Ici (0 : ℝ), (Real.cos (2 * tpar r * v) : ℂ) * Fe (gj φ 0) 0 v‖ ≤
        4 * Real.pi * a := by
      rw [← repR_of_ge _ hr4]
      apply short_rep ht h
      rw [nuS_of_ge hr4, Complex.re_ofReal_mul, Complex.I_re, mul_zero, abs_zero]
      norm_num
    have hdec := cosine_decay ht hφ ht0
    have hC := Real.cosh_pos (Real.pi * tpar r)
    have hdec2 : ‖∫ v in Ici (0 : ℝ), (Real.cos (2 * tpar r * v) : ℂ) * Fe (gj φ 0) 0 v‖ *
        (16 * tpar r ^ 3) ≤ Real.pi * (12*a) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hdec
      exact hdec
    set Rn := ‖∫ v in Ici (0 : ℝ), (Real.cos (2 * tpar r * v) : ℂ) * Fe (gj φ 0) 0 v‖ with hRn
    have e1' : 2 / (Real.pi * Real.cosh (Real.pi * tpar r)) * Rn =
        (2 * Rn / Real.pi) / Real.cosh (Real.pi * tpar r) := by
      rw [div_mul_eq_mul_div, div_div]
    rw [e1']
    rcases le_or_gt (tpar r) (1:ℝ) with hty | hty
    · have hw : rho (1:ℝ) r = 1 / Real.cosh (Real.pi * tpar r) := by
        unfold rho wdec
        rw [max_eq_left hty, div_self hy.ne', one_pow, mul_one]
      rw [hw, mul_one_div]
      apply div_le_div_of_nonneg_right _ hC.le
      rw [div_le_iff₀ hpi]
      linarith
    · have hw : rho (1:ℝ) r = 1 / Real.cosh (Real.pi * tpar r) * ((1:ℝ) / tpar r) ^ 3 := by
        unfold rho wdec
        rw [max_eq_right hty.le]
      have e2' : 16 * a * (1 / Real.cosh (Real.pi * tpar r) * ((1:ℝ) / tpar r) ^ 3) =
          ((16 * a * (1:ℝ) ^ 3) / tpar r ^ 3) / Real.cosh (Real.pi * tpar r) := by
        ring
      rw [hw, e2']
      apply div_le_div_of_nonneg_right _ hC.le
      rw [div_le_div_iff₀ hpi (by positivity)]
      norm_num only [one_pow,mul_one]
      linarith only [hdec2,hpa]

end UniformDivisor.Spectral
end
end

/-! ## Short Multiplier -/

section
/-!
Combining the regular and small arguments for the three Bessel transforms.
Adapted from BlueKloostermanModulationV2 packs 32 and 47 by the
Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Filter BlueMod.FI BlueMod.FI.Bessel Erdos287.BesselTransform
open scoped Topology ContDiff

open BlueMod.FI.BesselHol
variable {τ N : ℝ} {φ : ℝ → ℂ}

lemma short_hol_decay {y0 c1 : ℝ} (hy0 : 0 < y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) {k : ℕ} (hk : 2 ≤ k)
    (hky : 8 * c1 * y0 ≤ k) :
    ‖multHol φ k‖ ≤ 144 / (k : ℝ) ^ 3 * N * (2 * Real.log c1) := by
  have hN := BlueMod.FI.testClass_N_nonneg hφ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [multHol_eq, ← short_log_hi_sub_lo hy0 hc1]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_le_of_supp (short_log_lo_le_hi hy0 hc1)
  · intro u hu
    rw [gj_eq_zero (by positivity : 0 < y0 / c1) hφ.2.1 0 u hu, mul_zero, norm_zero]
  · intro u hu
    have hm := exp_mem_Icc (by positivity) (by positivity) hu
    have hxk : Real.exp u ≤ (k : ℝ) / 8 := by
      have := hm.2; linarith
    rw [norm_norm, norm_mul]
    have hJ := norm_besselJ_le_decay hk (Real.exp_pos u).le hxk
    have hf : ‖gj φ 0 u‖ ≤ N := hφ.2.2 0 (by norm_num) _
    calc ‖Complex.besselJ ((k - 1 : ℕ) : ℂ) (Real.exp u : ℂ)‖ * ‖gj φ 0 u‖
        ≤ 144 / (k : ℝ) ^ 3 * N := mul_le_mul hJ hf (norm_nonneg _) (by positivity)

def shortLoss (τ : ℝ) := max 1 (1/√τ)

theorem shortLoss_ge (τ : ℝ) : 1 ≤ shortLoss τ := le_max_left ..

theorem shortLoss_pos (τ : ℝ) : 0 < shortLoss τ := one_pos.trans_le (shortLoss_ge _)

def FullTransform {ι : Type*} (F : (ℝ → ℂ) → ι → ℂ) (w : ℝ → ι → ℝ) (p : ι → Prop) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (τ N : ℝ) (φ : ℝ → ℂ), 0 < τ → TestClass τ 8 N φ →
    ∀ i, p i → ‖F φ i‖ ≤ K*(N*shortLoss τ)/max 1 τ * w (max 1 τ) i

lemma extend_multiplier {ι : Type*} {F : (ℝ → ℂ) → ι → ℂ}
    {w : ℝ → ι → ℝ} {p : ι → Prop} (hw : ∀ y, 1 ≤ y → ∀ i, 0 ≤ w y i)
    (hL : ∃ K : ℝ, 0 < K ∧ ∀ (y N : ℝ) (φ : ℝ → ℂ), 1 ≤ y → TestClass y 1024 N φ →
      ∀ i, p i → ‖F φ i‖ ≤ K*N/y * w y i)
    {A : ℝ} (ha : 0 ≤ A)
    (hS : ∀ (τ N : ℝ) (φ : ℝ → ℂ), 0 < τ → τ < 1/128 → TestClass τ 8 N φ →
      ∀ i, p i → ‖F φ i‖ ≤ A*N/√τ * w 1 i) :
    FullTransform F w p := by
  obtain ⟨K,hK,b⟩ := hL
  refine ⟨K+A,by positivity,?_⟩
  intro τ N φ ht hφ i hi
  have hn := BlueMod.FI.testClass_N_nonneg hφ
  have hy : 1 ≤ max 1 τ := le_max_left ..
  have hy0 := one_pos.trans_le hy
  have hl := shortLoss_ge τ
  have hl' := shortLoss_pos τ
  have hρ := hw _ hy i
  rcases lt_or_ge τ (1/128) with hu|hu
  · have e : max 1 τ = 1 := max_eq_left (by linarith)
    rw [e,div_one]
    apply (hS τ N φ ht hu hφ i hi).trans
    apply mul_le_mul_of_nonneg_right _ (hw _ le_rfl i)
    rw [div_eq_mul_one_div,mul_assoc]
    have he : 1/√τ ≤ shortLoss τ := le_max_right ..
    gcongr
    linarith
  · have hT : TestClass (max 1 τ) 1024 N φ := by
      refine ⟨hφ.1,hφ.2.1.trans (Icc_subset_Icc ?_ ?_),hφ.2.2⟩
      · rw [div_le_iff₀ (by norm_num : (0:ℝ)<1024)]
        exact max_le (by linarith) (by linarith)
      · linarith [le_max_right (1:ℝ) τ]
    apply (b _ N φ hy hT i hi).trans
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul (by linarith) (le_mul_of_one_le_right hn hl) hn (by positivity)) hy0.le) hρ

theorem jetCost_linear (N : ℝ) : jetCost N = jetCost 1*N := by unfold jetCost;ring

theorem full_same : FullTransform multSame rho (fun r => 3/16 ≤ r) := by
  have z := jetCost_nonneg (N:=1) zero_le_one
  refine extend_multiplier (fun _ hy => rho_nonneg (zero_le_one.trans hy))
    (fiBessel_same 1024 (by norm_num)) (A:=16*24*jetCost 1) (by positivity) ?_
  intro τ N φ ht _ hφ r hr
  apply (short_same ht hφ r hr).trans_eq
  rw [jetCost_linear N];ring

theorem full_opp : FullTransform multOpp rho (fun r => 3/16 ≤ r) := by
  have z := jetCost_nonneg (N:=1) zero_le_one
  refine extend_multiplier (fun _ hy => rho_nonneg (zero_le_one.trans hy))
    (fiBessel_opp 1024 (by norm_num)) (A:=36864*Real.pi+2*24*jetCost 1*Real.pi) (by positivity) ?_
  intro τ N φ ht hu hφ r hr
  have hn := BlueMod.FI.testClass_N_nonneg hφ
  have hw := rho_nonneg (by norm_num : (0:ℝ) ≤ 1) r
  rcases le_total r (1/4) with a|a
  · have he : rho 1 r = 1 := by unfold rho wdec;rw [tpar_eq_zero a];simp
    rw [he,mul_one]
    apply (short_opp_low ht hφ hr).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hn) (by positivity)
  · apply (short_opp_high ht (by linarith) hφ a).trans
    rw [jetCost_linear N,show 2*(24*(jetCost 1*N)/√τ*Real.pi) =
      2*24*jetCost 1*Real.pi*N/√τ by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) hn) (by positivity)) hw

theorem full_hol : FullTransform multHol (fun y k => wdec y k) (fun k => 2 ≤ k) := by
  have h8 : (1:ℝ) ≤ 8 := by norm_num
  have hL := Real.log_nonneg h8
  refine extend_multiplier (fun _ hy k => wdec_nonneg (zero_le_one.trans hy) _ (Nat.cast_nonneg k))
    (fiBessel_hol 1024 (by norm_num)) (A:=144*(2*Real.log 8)) (by positivity) ?_
  intro τ N φ ht hu hφ k hk
  have hn := BlueMod.FI.testClass_N_nonneg hφ
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : 0 < (k:ℝ) := by linarith
  have hs : √τ ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  apply (short_hol_decay ht h8 hφ hk (by linarith)).trans
  rw [wdec,max_eq_right (by linarith : (1:ℝ) ≤ k)]
  calc
    _ = 144*(2*Real.log 8)*N*(1/(k:ℝ))^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_div_self (by positivity)
      (by positivity) hs) (by positivity)

end UniformDivisor.Spectral
end
end

/-! ## Short Post -/

section
/-!
Both signs in the fixed-index Kuznetsov inequality. The physical
support here is slightly wider, and the coefficient set need not
be an interval. Adapted from BlueKloostermanModulationV2 packs 11
and 63, Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set BlueMod.FI
open scoped ContDiff

def short_OppPost (Mo : SpecModel) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (I : Finset ℕ) (b : ℕ → ℂ) (φ : ℝ → ℂ) (τ y0 N ΛM ΛV : ℝ),
    0 < R → 0 < m → (∀ j ∈ I, 0 < j) → 0 < τ → max 1 τ = y0 → TestClass τ 8 N φ →
    (∀ U : ℝ, massM Mo R {-(m : ℤ)} one U y0 ≤ ΛM) →
    (∀ U : ℝ, massM Mo R (jSet I) (jCoef b) U y0 ≤ ΛV) →
    ‖geo (-1) R m I b φ‖ ≤ K * (N*shortLoss τ) / y0 * Real.sqrt ΛM * Real.sqrt ΛV

def short_SamePost (Mo : SpecModel) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (I : Finset ℕ) (b : ℕ → ℂ) (φ : ℝ → ℂ) (τ y0 N ΛM ΛV : ℝ),
    0 < R → 0 < m → (∀ j ∈ I, 0 < j) → 0 < τ → max 1 τ = y0 → TestClass τ 8 N φ →
    (∀ (U : ℝ) (Kh : ℕ), massM Mo R {(m : ℤ)} one U y0 + massH Mo R {(m : ℤ)} one Kh y0 ≤ ΛM) →
    (∀ (U : ℝ) (Kh : ℕ), massM Mo R (jSet I) (jCoef b) U y0 + massH Mo R (jSet I) (jCoef b) Kh y0 ≤ ΛV) →
    ‖geo 1 R m I b φ‖ ≤ K * (N*shortLoss τ) / y0 * Real.sqrt ΛM * Real.sqrt ΛV

lemma short_testClass_dil {y0 N lam : ℝ} {φ : ℝ → ℂ} (hlam : 0 < lam) (hφ : TestClass y0 8 N φ) :
    TestClass (lam * y0) 8 (N / lam) (dil lam φ) := by
  obtain ⟨hs, hsupp, hb⟩ := hφ
  refine ⟨?_, ?_, ?_⟩
  · exact contDiff_const.mul (hs.comp (contDiff_id.div_const lam))
  · intro x hx
    have hx' : φ (x / lam) ≠ 0 := by
      intro h; apply hx; simp [dil, h]
    obtain ⟨h1, h2⟩ := hsupp hx'
    constructor
    · have := mul_le_mul_of_nonneg_left h1 hlam.le
      rw [mul_div_cancel₀ x hlam.ne'] at this
      calc lam * y0 / 8 = lam * (y0 / 8) := by ring
        _ ≤ x := this
    · have := mul_le_mul_of_nonneg_left h2 hlam.le
      rw [mul_div_cancel₀ x hlam.ne'] at this
      calc x ≤ lam * (8 * y0) := this
        _ = 8 * (lam * y0) := by ring
  · intro a ha x
    rw [euler_dil, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc 1 / lam * ‖euler a φ (x / lam)‖ ≤ 1 / lam * N :=
          mul_le_mul_of_nonneg_left (hb a ha _) (by positivity)
      _ = N / lam := by ring


theorem short_rho {z y lam : ℝ} (hy : 0 < y) (_hl : 1 ≤ lam) (hz : y ≤ z)
    (h : z ≤ lam*y) (r : ℝ) : rho z r ≤ lam^3*rho y r := by
  have a : 1 ≤ z/y := (one_le_div hy).mpr hz
  have b : z/y ≤ lam := (div_le_iff₀ hy).mpr h
  have t := rho_dil hy a r
  rw [div_mul_cancel₀ _ hy.ne'] at t
  exact t.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans a) b _)
    (rho_nonneg hy.le r))

theorem short_dil {F : (ℝ → ℂ) → ℝ → ℂ} {K τ N : ℝ} {φ : ℝ → ℂ}
    (hk : 0 < K) (ht : 0 < τ) (hφ : TestClass τ 8 N φ)
    (hb : ∀ (u W : ℝ) (ψ : ℝ → ℂ), 0 < u → TestClass u 8 W ψ →
      ∀ r : ℝ, 3/16 ≤ r → ‖F ψ r‖ ≤ K*(W*shortLoss u)/max 1 u *rho (max 1 u) r) :
    ∀ lam : ℝ, 1 ≤ lam → ∀ r : ℝ, 3/16 ≤ r →
      ‖F (dil lam φ) r‖ ≤ K*(N*shortLoss τ)/max 1 τ *lam^6 *rho (max 1 τ) r := by
  intro lam hl r hr
  have hl0 := one_pos.trans_le hl
  have hn := testClass_N_nonneg hφ
  have x := short_testClass_dil hl0 hφ
  have b := hb _ _ _ (mul_pos hl0 ht) x r hr
  have v : τ ≤ lam*τ := le_mul_of_one_le_left ht.le hl
  have h₁ : max 1 τ ≤ max 1 (lam*τ) := max_le_max le_rfl v
  have h₂ : max 1 (lam*τ) ≤ lam*max 1 τ := max_le
    (one_le_mul_of_one_le_of_one_le hl (le_max_left ..))
    (mul_le_mul_of_nonneg_left (le_max_right ..) hl0.le)
  have hy : 0 < max 1 τ := lt_of_lt_of_le one_pos (le_max_left ..)
  have h₃ : shortLoss (lam*τ) ≤ shortLoss τ := by unfold shortLoss;gcongr
  have h₄ := shortLoss_pos (lam*τ)
  have h₅ := shortLoss_pos τ
  have h₆ := short_rho hy hl h₁ h₂ r
  have hr0 := rho_nonneg hy.le r
  have hr1 := rho_nonneg (hy.le.trans h₁) r
  have hl6 : lam^3 ≤ lam^6 := pow_le_pow_right₀ hl (by norm_num)
  have h₇ : N/lam ≤ N := div_le_self hn hl
  apply b.trans
  rw [mul_assoc _ (lam^6) (rho (max 1 τ) r)]
  exact mul_le_mul (by gcongr) (h₆.trans (mul_le_mul_of_nonneg_right hl6 hr0)) hr1 (by positivity)

theorem short_oppPost_of (Mo : SpecModel) (hK : KuzOppCS Mo) : short_OppPost Mo := by
  obtain ⟨K, hK0, hKz⟩ := hK
  obtain ⟨KB, hKB0, hB⟩ := full_opp
  refine ⟨K * KB, by positivity, ?_⟩
  intro R m I b φ τ y0 N ΛM ΛV hR hm hI ht he hφ hM hV
  subst y0
  let y0 := max 1 τ
  have hy0 : 1 ≤ y0 := le_max_left ..
  have hl := shortLoss_pos τ
  have hy00 : 0 < y0 := by linarith
  have hN := testClass_N_nonneg hφ
  have key := hKz R m I b φ (rho y0) (KB * (N*shortLoss τ) / y0) ΛM ΛV hR hm hI hφ.1
    ⟨τ / 8, 8 * τ, by positivity, hφ.2.1⟩ (measurable_rho y0) (rho_nonneg hy00.le)
    (rho_le_one hy00.le) (by positivity) (short_dil hKB0 ht hφ hB) hM hV
  calc ‖geo (-1) R m I b φ‖ ≤ K * (KB * (N*shortLoss τ) / y0) * Real.sqrt ΛM * Real.sqrt ΛV := key
    _ = K * KB * (N*shortLoss τ) / y0 * Real.sqrt ΛM * Real.sqrt ΛV := by ring

theorem short_samePost_of_cs (Mo : SpecModel) (hK : KuzSameCS Mo) : short_SamePost Mo := by
  obtain ⟨K, hK0, hKz⟩ := hK
  obtain ⟨KS, hKS0, hS⟩ := full_same
  obtain ⟨KH, hKH0, hH⟩ := full_hol
  refine ⟨K * (KS + KH), by positivity, ?_⟩
  intro R m I b φ τ y0 N ΛM ΛV hR hm hI ht he hφ hM hV
  subst y0
  let y0 := max 1 τ
  have hy0 : 1 ≤ y0 := le_max_left ..
  have hl := shortLoss_pos τ
  have hy00 : 0 < y0 := by linarith
  have hN := testClass_N_nonneg hφ
  have hM1 : ∀ U : ℝ, ∫ r, rho y0 r ∂(Mo.μ R {(m : ℤ)} one U) ≤ ΛM := fun U =>
    le_trans (le_add_of_nonneg_right (massH_nonneg Mo R _ one 0 hy00.le)) (hM U 0)
  have hV1 : ∀ U : ℝ, ∫ r, rho y0 r ∂(Mo.μ R (jSet I) (jCoef b) U) ≤ ΛV := fun U =>
    le_trans (le_add_of_nonneg_right (massH_nonneg Mo R _ _ 0 hy00.le)) (hV U 0)
  have hM2 : ∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, wdec y0 k * Mo.hol R {(m : ℤ)} one k ≤ ΛM := fun Kh =>
    le_trans (le_add_of_nonneg_left (massM_nonneg Mo R _ one 0 hy00.le)) (hM 0 Kh)
  have hV2 : ∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, wdec y0 k * Mo.hol R (jSet I) (jCoef b) k ≤ ΛV := fun Kh =>
    le_trans (le_add_of_nonneg_left (massM_nonneg Mo R _ _ 0 hy00.le)) (hV 0 Kh)
  have key := hKz R m I b φ (rho y0) (fun k : ℕ => wdec y0 k) (KS * (N*shortLoss τ) / y0) (KH * (N*shortLoss τ) / y0) ΛM ΛV ΛM ΛV hR hm hI hφ.1
    ⟨τ / 8, 8 * τ, by positivity, hφ.2.1⟩ (measurable_rho y0) (rho_nonneg hy00.le)
    (rho_le_one hy00.le) (fun k => wdec_nonneg hy00.le _ (Nat.cast_nonneg k))
    (fun k => wdec_le_one hy00.le _ (Nat.cast_nonneg k)) (by positivity) (by positivity)
    (short_dil hKS0 ht hφ hS)
    (fun k hk => hH τ N φ ht hφ k hk) hM1 hV1 hM2 hV2
  calc ‖geo 1 R m I b φ‖
      ≤ K * (KS * (N*shortLoss τ) / y0 * Real.sqrt ΛM * Real.sqrt ΛV + KH * (N*shortLoss τ) / y0 * Real.sqrt ΛM * Real.sqrt ΛV) := key
    _ = K * (KS + KH) * (N*shortLoss τ) / y0 * Real.sqrt ΛM * Real.sqrt ΛV := by ring

end UniformDivisor.Spectral
end
end

/-! ## Power Row -/

section
/-!
An ordinary-cusp bilinear estimate for either sign. The column index
arises as a product after applying the Selberg identity.
-/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set BlueMod.FI Real

theorem power_combine {B A C Y d m P Z U ε : ℝ} (hB : 0 ≤ B)
    (hA : 0 < A) (hC : 0 < C) (hY : 0 < Y) (hp : 0 < P) (hm : 0 ≤ m)
    (hd : m ≤ d) (hZ : d ≤ Z) (hz : P+1 ≤ Z) (hu : 0 ≤ U) (he : 0 ≤ ε) :
    B*Real.sqrt (A*(Y^2*m^(0:ℝ))*(m*Y)^ε) *
      Real.sqrt (C*(Y^2+P)*((P+1)*Y)^ε*U) ≤
    (Real.sqrt A * Real.sqrt C * B * Real.sqrt (Y^2*d^(0:ℝ)) * Real.sqrt (Y^2+P) *
      (Z*Y)^ε)*Real.sqrt U := by
  have h1 : 0 ≤ d := hm.trans hd
  have h2 := h1.trans hZ
  calc
    _ ≤ B*Real.sqrt (A*(Y^2*d^(0:ℝ))*(Z*Y)^ε) *
        Real.sqrt (C*(Y^2+P)*(Z*Y)^ε*U) := by
      have h := hd.trans hZ
      gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ A*(Y^2*d^(0:ℝ))),
        Real.sqrt_mul (by positivity : 0 ≤ A),
        Real.sqrt_mul (by positivity : 0 ≤ C*(Y^2+P)*(Z*Y)^ε),
        Real.sqrt_mul (by positivity : 0 ≤ C*(Y^2+P)),
        Real.sqrt_mul (by positivity : 0 ≤ C)]
      have h := Real.sq_sqrt (show 0 ≤ (Z*Y)^ε by positivity)
      linear_combination Real.sqrt A * Real.sqrt C * B * Real.sqrt (Y^2*d^(0:ℝ)) *
        Real.sqrt (Y^2+P) * Real.sqrt U * h

set_option maxHeartbeats 1000000 in
theorem power_row (hmass : MaassPower) (hhol : HolPower) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 0 < a → ∀ (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (Φ : ℝ → ℂ) (P y B Z : ℝ) (d : ℕ),
      0 < P → 1 ≤ y → (d:ℝ) ≤ Z → P+1 ≤ Z →
      (∀ t < a, Φ t = 0) → max 1 a = y → TestClass a 8 B Φ →
      RowEstimate (ordPair s a Φ) d P
        (C * ((B*shortLoss a)/y) * √(y^2*(d:ℝ)^(0:ℝ)) * √(y^2+P) * (Z*y)^ε) := by
  obtain ⟨O,hO,o⟩ := short_oppPost_of _ kuzOpp_cs
  obtain ⟨S,hS,same⟩ := short_samePost_of_cs _ fiInverse_cs
  obtain ⟨A,hA,a⟩ := hmass ε he he'
  obtain ⟨C,hC,c⟩ := hhol ε he he'
  obtain ⟨D,hD,d⟩ := jside_maass he he'
  obtain ⟨E,hE,e⟩ := jside_hol he he'
  refine ⟨√(A+C)*√(D+E)*(O+S),by positivity,?_⟩
  intro l hl s hs Φ P y B Z t hp hy ht hz hΦ heq hT m hm hmt J b hj
  have hsl := shortLoss_pos l
  have y0 := one_pos.trans_le hy
  have hB := testClass_N_nonneg hT
  have hi (n : ℕ) (hn : n ∈ J) : 0 < n ∧ (n:ℝ) ≤ 2*P :=
    ⟨(hj n hn).1,(hj n hn).2.trans (by linarith)⟩
  have hj0 (n : ℕ) (hn : n ∈ J) := (hj n hn).1
  let M := (A+C)*(y^2*(m:ℝ)^(0:ℝ))*((m:ℝ)*y)^ε
  let V := (D+E)*(y^2+P)*((P+1)*y)^ε*∑ j ∈ J, ‖b j‖^2
  have aa (n : ℤ) (hn : n.natAbs = m) (U : ℝ) :
      massM specModel 1 {n} BlueMod.FI.one U y ≤ A*(y^2*(m:ℝ)^(0:ℝ))*((m:ℝ)*y)^ε := by
    have ne : n ≠ 0 := by omega
    simpa only [maassRow,hn] using a n U y ne hy
  have cc (k : ℕ) : massH specModel 1 {(m:ℤ)} BlueMod.FI.one k y ≤ C*(y^2*(m:ℝ)^(0:ℝ))*((m:ℝ)*y)^ε := by
    exact c m k y hm hy
  have dd (U : ℝ) : massM specModel 1 (jSet J) (jCoef b) U y ≤
      D*(y^2+P)*((P+1)*y)^ε*∑ j ∈ J, ‖b j‖^2 := by
    simpa only [Nat.cast_one,one_mul,div_one] using d 1 P U y J b one_pos hp hy hi
  have ee (k : ℕ) : massH specModel 1 (jSet J) (jCoef b) k y ≤
      E*(y^2+P)*((P+1)*y)^ε*∑ j ∈ J, ‖b j‖^2 := by
    simpa only [Nat.cast_one,one_mul,div_one] using e 1 P y k J b one_pos hp hy hi
  have raw : ‖geo s 1 m J b Φ‖ ≤ (O+S)*(B*shortLoss l)/y * √M * √V := by
    rcases hs with rfl|rfl
    · have hm' (u : ℝ) (k : ℕ) : massM specModel 1 {(m:ℤ)} BlueMod.FI.one u y +
          massH specModel 1 {(m:ℤ)} BlueMod.FI.one k y ≤ M :=
        (add_le_add (aa _ (Int.natAbs_natCast m) u) (cc k)).trans_eq (by unfold M;ring)
      have hv' (u : ℝ) (k : ℕ) : massM specModel 1 (jSet J) (jCoef b) u y +
          massH specModel 1 (jSet J) (jCoef b) k y ≤ V :=
        (add_le_add (dd u) (ee k)).trans_eq (by unfold V;ring)
      apply (same 1 m J b Φ l y B M V one_pos hm hj0 hl heq hT hm' hv').trans
      gcongr; linarith
    · have hm' (u : ℝ) : massM specModel 1 {-(m:ℤ)} BlueMod.FI.one u y ≤ M := by
        apply (aa _ (by simp) u).trans
        unfold M
        gcongr;linarith
      have hv' (u : ℝ) : massM specModel 1 (jSet J) (jCoef b) u y ≤ V := by
        apply (dd u).trans
        unfold V
        gcongr;linarith
      apply (o 1 m J b Φ l y B M V one_pos hm hj0 hl heq hT hm' hv').trans
      gcongr;linarith
  simp_rw [ordPair_geo hs hl hΦ]
  exact (raw.trans (power_combine (by positivity : 0 ≤ (O+S)*(B*shortLoss l)/y)
    (add_pos hA hC) (add_pos hD hE) y0 hp (Nat.cast_nonneg m)
    (by exact_mod_cast hmt : (m:ℝ) ≤ t) ht hz (by positivity) he.le)).trans_eq (by ring)

end UniformDivisor.Spectral
end
end

/-! ## Power Grid -/

section
/-!
A bilinear estimate in two positive integer variables with the
first frequency multiplied by a common divisor.
-/
noncomputable section
namespace UniformDivisor.Spectral
open Set BlueMod.FI Real

set_option maxHeartbeats 800000 in
theorem power_grid (hmass : MaassPower) (hhol : HolPower) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 0 < a → ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ (Φ : ℝ → ℂ) (H K y B : ℝ) (d : ℕ) (U V : Finset ℕ) (b c : ℕ → ℂ),
      0 < d → 1/2 ≤ H → 0 < K → 1 ≤ y →
      (∀ m ∈ U, 0 < m ∧ (m:ℝ) ≤ 2*H) → (∀ n ∈ V, 0 < n ∧ (n:ℝ) ≤ 2*K) →
      (∀ t < a, Φ t = 0) → max 1 a = y → TestClass a 8 B Φ →
      let Q := (d:ℝ)*H
      ‖∑ m ∈ U, b m * ∑ n ∈ V, c n * ordPair s a Φ (d*m) n‖ ≤
        B*shortLoss a/y * √(C*(y^2*(d:ℝ)^(0:ℝ))*((Q+1)*y)^ε * energy U b) *
          √(C*(y^2+4*K*H)*((K+1)*y)^ε * energy V c) := by
  have he0 : 0 < ε/8 := by positivity
  obtain ⟨C,hC,cr⟩ := power_row hmass hhol he0 (by linarith)
  obtain ⟨G,hG,τ⟩ := tau_bound he0
  let A := 1+G
  have hA : 1 ≤ A := le_add_of_nonneg_right hG.le
  have hA' := one_pos.trans_le hA
  refine ⟨4*A^3*C,by positivity,?_⟩
  intro a ha s hs Φ H K y B d U V b c hd hh hk hy hu hv hΦ heq hT Q
  have hsl := shortLoss_pos a
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hp : 0 < H := by linarith
  have hq : 0 < Q := mul_pos dp hp
  have hq' : (d:ℝ) ≤ 2*Q := by unfold Q;nlinarith
  have hB := testClass_N_nonneg hT
  let Z := 4*(Q+1)*(K+1)
  let t := (Z*y)^(ε/8)
  obtain ⟨z1,zp,zq,zr,zx,zd,ze⟩ := sparse_ranges hk hq hd hq'
  have z0 : 0 < Z := one_pos.trans_le z1
  have y0 := one_pos.trans_le hy
  have t1 : 1 ≤ t := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le z1 hy) he0.le
  have t0 := one_pos.trans_le t1
  have ct : DivisorCost Z (A*t) := by
    intro n hn hu
    apply (τ n hn).trans
    exact mul_le_mul (le_add_of_nonneg_left one_pos.le)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (hu.trans (le_mul_of_one_le_right z0.le hy)) he0.le)
      (by positivity) hA'.le
  have hpd : 4*K*H+1 ≤ Z := (by rw [show 4*K*H=4*K*Q/d by unfold Q;field_simp];exact zx)
  have Hrow := cr ha s hs Φ _ y B Z d (by positivity) hy zd hpd hΦ heq hT
  have mu (m : ℕ) (hm : m ∈ U) : (d:ℝ)*m ≤ 2*Q :=
    (mul_le_mul_of_nonneg_left (hu m hm).2 dp.le).trans_eq (by unfold Q;ring)
  have w := sparse_multiples (ordPair_selberg hs ha _) Hrow (by positivity)
    (by positivity) ct hd zd U V b c (fun m i => ⟨(hu _ i).1,(mu m i).trans zq⟩)
    (fun n j => ⟨(hv n j).1,(hv n j).2.trans zp⟩)
    (fun m i n j => by
      have l : (d:ℝ)*m*n ≤ 4*K*Q :=
        (mul_le_mul (mu m i) (hv n j).2 (by positivity) (by positivity)).trans_eq (by ring)
      exact ⟨l.trans zr,l.trans_eq (by unfold Q;ring)⟩)
  exact w.trans (spectral_product hC.le hA'.le (by positivity) (by positivity)
    hk hq hy (by positivity) he he' t rfl (one_le_mul_of_one_le_of_one_le hA t1))

end UniformDivisor.Spectral
end
end

/-! ## Power Cells -/

section
/-!
Double summation by parts for natural frequency rectangles. We require
mixed bounds on the logarithmic derivatives of the test. The difference
argument is based on DeshouillersIwaniec1982AdditiveDivisor2over3 parts
048 and 054 (Goldbach-Proofs contributors, Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex BlueMod.FI BlueMod.FI.Bessel DiAdditiveResearch.Signed
open scoped Topology ContDiff

theorem short_log_test {τ D : ℝ} (ht : 0 < τ)
    {F : ℝ → ℂ} (hf : ContDiff ℝ ∞ F) (hs : ∀ t ∉ Icc (1:ℝ) 8, F t = 0) (hd : 0 ≤ D)
    (hj : ∀ l ≤ 6, ∀ u ∈ Icc (0:ℝ) (Real.log 8),
      ‖iteratedDeriv l (fun s => F (Real.exp s)) u‖ ≤ D) :
    TestClass τ 8 D (fun t => F (t/τ)) := by
  let φ (t : ℝ) := F (t/τ)
  have hp : 0 < τ := by linarith
  have hφ : ContDiff ℝ ∞ φ := hf.comp (contDiff_id.div_const τ)
  have hs' : Function.support φ ⊆ Icc τ (8*τ) := by
    intro x hx
    have h1 : x/τ ∈ Icc (1:ℝ) 8 := by by_contra h; exact hx (hs _ h)
    exact ⟨by linarith [(le_div_iff₀ hp).mp h1.1],(div_le_iff₀ hp).mp h1.2⟩
  refine ⟨hφ,hs'.trans (Icc_subset_Icc ?_ ?_),?_⟩
  · linarith
  · exact le_rfl
  intro j hj' x
  change ‖euler j φ x‖ ≤ D
  by_cases hx : x ∈ Icc τ (8*τ)
  · have hxp := hp.trans_le hx.1
    have hh : Real.log x - Real.log τ ∈ Icc (0:ℝ) (Real.log 8) := by
      have hu := Real.log_le_log hxp hx.2
      rw [Real.log_mul (by norm_num) hp.ne'] at hu
      exact ⟨sub_nonneg.mpr (Real.log_le_log hp hx.1),by linarith⟩
    have eq : gj φ 0 = fun s => F (Real.exp (s-Real.log τ)) := by
      funext s
      rw [Real.exp_sub,Real.exp_log hp]
      rfl
    have ej := congrFun (iteratedDeriv_gj hφ j) (Real.log x)
    rw [eq,gj,Real.exp_log hxp] at ej
    rw [←ej]
    change ‖iteratedDeriv j (fun s => (fun t => F (Real.exp t)) (s-Real.log τ)) _‖ ≤ _
    rw [iteratedDeriv_comp_sub_const (f:=fun t => F (Real.exp t))]
    exact hj j hj' _ hh
  · rw [euler_eq_zero hs' j x hx,norm_zero]
    exact hd

theorem short_cell {F : ℝ → ℝ → ℝ → ℂ} {H K τ D : ℝ}
    (ht : 0 < τ) (hh : 0 < H) (hk : 0 < K) (hd : 0 ≤ D)
    (hf : ∀ x y, ContDiff ℝ ∞ (F x y))
    (hs : ∀ x y t, t ∉ Icc (1:ℝ) 8 → F x y t = 0)
    (hb : ∀ l ≤ 6, ∀ u ∈ Icc (0:ℝ) (Real.log 8), MixedBound (fun x y => logJets F l x y u) D)
    (i j : ℕ) (hi : (i:ℝ)+1 ≤ 2*H) (hj : (j:ℝ)+1 ≤ 2*K) :
    (∀ t < τ, mixedStep (sampled F H K τ) i j t = 0) ∧
    TestClass τ 8 (D/(H*K)) (mixedStep (sampled F H K τ) i j) := by
  let G := cellDifference F ((i:ℝ)/H) ((i+1:ℝ)/H) ((j:ℝ)/K) ((j+1:ℝ)/K)
  have g0 := cell_support hs ((i:ℝ)/H) ((i+1:ℝ)/H) ((j:ℝ)/K) ((j+1:ℝ)/K)
  have eq : mixedStep (sampled F H K τ) i j = fun t => G (t/τ) := by
    funext t
    simp only [mixedStep,sampled,G,cellDifference,Nat.cast_add,Nat.cast_one]
  rw [eq]
  have hp : 0 < τ := by linarith
  refine ⟨fun t h => g0 _ (fun e => (not_le.mpr h) (by linarith [(le_div_iff₀ hp).mp e.1])),
    short_log_test ht (cell_smooth hf _ _ _ _) g0 (by positivity) ?_⟩
  intro l hl u hu
  let B (x y s : ℝ) := F x y (Real.exp s)
  have hB (x y : ℝ) : ContDiff ℝ ∞ (B x y) := (hf x y).comp Real.contDiff_exp
  change ‖iteratedDeriv l (cellDifference B _ _ _ _) u‖ ≤ _
  rw [cell_iteratedDeriv hB]
  exact mixedBound_cell hh hk i j hi hj (F:=fun x y => iteratedDeriv l (B x y)) (hb l hl u hu)


end UniformDivisor.Spectral
end
end

/-! ## Power Hessian -/

section
/-! The geometric estimate with a coupled frequency and modulus weight. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set BlueMod.FI DiAdditiveResearch.Signed
open scoped Topology ContDiff

set_option maxHeartbeats 1200000 in
theorem power_hessian (hmass : MaassPower) (hhol : HolPower) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ}, 0 < τ → ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ (F : ℝ → ℝ → ℝ → ℂ) (H K D : ℝ) (d : ℕ) (U V : Finset ℕ) (b c : ℕ → ℂ),
      0 < d → 1/2 ≤ H → 0 < K → 0 ≤ D →
      (∀ m ∈ U, 0 < m ∧ (m:ℝ) ≤ 2*H) → (∀ n ∈ V, 0 < n ∧ (n:ℝ) ≤ 2*K) →
      (∀ x y, ContDiff ℝ ∞ (F x y)) →
      (∀ x y t, t ∉ Icc (1:ℝ) 8 → F x y t = 0) →
      (∀ y t, F 0 y t = 0) → (∀ x t, F x 0 t = 0) →
      (∀ l ≤ 6, ∀ u ∈ Icc (0:ℝ) (Real.log 8), MixedBound (fun x y => logJets F l x y u) D) →
      let Q := (d:ℝ)*H
      let y := max 1 τ
      ‖gridSum s τ d U V b c (sampled F H K τ)‖ ≤
        4*D*shortLoss τ/y * √(C*(y^2*(d:ℝ)^(0:ℝ))*((Q+1)*y)^ε * energy U b) *
          √(C*(y^2+4*K*H)*((K+1)*y)^ε * energy V c) := by
  obtain ⟨C,hC,g⟩ := power_grid hmass hhol he he'
  refine ⟨C,hC,?_⟩
  intro τ ht s hs F H K D d U V b c hd hh hk hD hu hv hf hsup h1 h2 hj Q y
  have hsl := shortLoss_pos τ
  let A := ⌊2*H⌋₊
  let B := ⌊2*K⌋₊
  let L := √(C*(y^2*(d:ℝ)^(0:ℝ))*((Q+1)*y)^ε * energy U b)
  let R := √(C*(y^2+4*K*H)*((K+1)*y)^ε * energy V c)
  have hy : 1 ≤ y := le_max_left ..
  have yp := one_pos.trans_le hy
  have hp : 0 < H := by linarith
  have tp : 0 < τ := by linarith
  have qp : 0 < Q := mul_pos (Nat.cast_pos.mpr hd) hp
  have hA : (A:ℝ) ≤ 2*H := Nat.floor_le (by positivity)
  have hB : (B:ℝ) ≤ 2*K := Nat.floor_le (by positivity)
  have hA' (m : ℕ) (hm : m ∈ U) : m ≤ A := Nat.le_floor (hu m hm).2
  have hB' (n : ℕ) (hn : n ∈ V) : n ≤ B := Nat.le_floor (hv n hn).2
  rw [grid_decompose s τ d A B U V b c _ (by intro m t;simpa [sampled] using h1 (m/K) (t/τ))
    (by intro n t;simpa [sampled] using h2 (n/H) (t/τ)) hA' hB']
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _i ∈ Finset.range A, ∑ _j ∈ Finset.range B, D/(H*K)*shortLoss τ/y * L * R)
  · refine Finset.sum_le_sum fun i hi => (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj' => ?_)
    have i1 : (i:ℝ)+1 ≤ 2*H := (by exact_mod_cast Finset.mem_range.mp hi : (i:ℝ)+1 ≤ A).trans hA
    have j1 : (j:ℝ)+1 ≤ 2*K := (by exact_mod_cast Finset.mem_range.mp hj' : (j:ℝ)+1 ≤ B).trans hB
    obtain ⟨z,t⟩ := short_cell ht hp hk hD hf hsup hj i j i1 j1
    apply (g tp s hs _ H K y _ d U V (above i b) (above j c) hd hh hk hy hu hv z rfl t).trans
    dsimp only [L,R,Q]
    gcongr
    · exact above_le .. 
    · exact above_le ..
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hprod : (A:ℝ)*B ≤ 4*(H*K) :=
      (mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    have hL : 0 ≤ L := Real.sqrt_nonneg _
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    calc
      _ = (A:ℝ)*B*(D/(H*K)*shortLoss τ/y*L*R) := by ring
      _ ≤ 4*(H*K)*(D/(H*K)*shortLoss τ/y*L*R) := by gcongr
      _ = 4*D*shortLoss τ/y*L*R := by field_simp

end UniformDivisor.Spectral
end
end

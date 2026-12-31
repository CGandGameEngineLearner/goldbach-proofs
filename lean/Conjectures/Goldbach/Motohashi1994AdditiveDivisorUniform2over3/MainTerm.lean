import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.LowFrequencies
-- SPDX-License-Identifier: Apache-2.0

/-! Truncation of the residue term and transfer from smoothed dyadic
sums to the sharp sum over the full length. -/

/-! ## Zero Mode -/

section
/-!
Uniform treatment of the zero frequency. Adapted from the Goldbach-Proofs
contributors, DeshouillersIwaniec1982AdditiveDivisor2over3/Part005 and
HeathBrown1979RiemannZetaFourthMomentPowerSaving/ShiftedDivisorWeilMain
at bd017028c331e8c2178f5b2fc52b0d6ce0c6dc68 (Apache-2.0).

We keep the two logarithms distinct throughout. The resulting range of shifts
includes all f ≤ M³, enough even for shorter dyadic subintervals.
-/

open private HeathBrown1979.wmCis_smooth
  HeathBrown1979.wmDensity
  HeathBrown1979.wmDensity_cont
  HeathBrown1979.wmDensity_eq
  HeathBrown1979.wmL
  HeathBrown1979.wmLogBound
  HeathBrown1979.wmMomentTerm
  HeathBrown1979.wmMu
  HeathBrown1979.wmSH
  HeathBrown1979.wmSH_bound
  HeathBrown1979.wmST
  HeathBrown1979.wmST_finite
  HeathBrown1979.wmSqrt_le
  HeathBrown1979.wmZero_integral
  from Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorWeilMain
namespace UniformDivisor
open Real MeasureTheory Set Filter HeathBrown1979 DiAdditiveResearch
open scoped Topology ContDiff
noncomputable section

private def cross (x y : ℝ) (g d : ℕ) : ℝ :=
  HeathBrown1979.wmMu d / (d:ℝ)^2 * (HeathBrown1979.wmL x g d * HeathBrown1979.wmL y g d)

private theorem cross_series (x y : ℝ) (g : ℕ) :
    Summable (cross x y g) ∧ (∑' d : ℕ, cross x y g d) =
      moebiusLogMoment 0 * (Real.log x/2 + Real.eulerMascheroniConstant - Real.log g) *
        (Real.log y/2 + Real.eulerMascheroniConstant - Real.log g) -
      moebiusLogMoment 1 * ((Real.log x/2 + Real.eulerMascheroniConstant - Real.log g) +
        (Real.log y/2 + Real.eulerMascheroniConstant - Real.log g)) + moebiusLogMoment 2 := by
  let l := Real.log x/2 + Real.eulerMascheroniConstant - Real.log g
  let r := Real.log y/2 + Real.eulerMascheroniConstant - Real.log g
  have H (k : ℕ) : HasSum (HeathBrown1979.wmMomentTerm k) (moebiusLogMoment k) :=
    (summable_moebiusLogMoment k).hasSum
  have h := (((H 0).mul_left (l*r)).sub ((H 1).mul_left (l+r))).add (H 2)
  have e : cross x y g = (fun d => l*r * HeathBrown1979.wmMomentTerm 0 d -
      (l+r) * HeathBrown1979.wmMomentTerm 1 d + HeathBrown1979.wmMomentTerm 2 d) := by
    funext d
    by_cases hd : d = 0
    · simp [hd,cross,HeathBrown1979.wmMomentTerm]
    · simp only [cross,HeathBrown1979.wmL,HeathBrown1979.wmMomentTerm,hd,↓reduceIte,
        pow_zero,pow_one,mul_one,l,r]; ring
  rw [e]
  exact ⟨h.summable,h.tsum_eq.trans (by dsimp only [l,r]; ring)⟩

set_option maxHeartbeats 750000 in
private theorem density_eq {h : ℕ} (hh : 1 ≤ h) (x : ℝ) :
    density eulerMascheroniConstant h x =
      4*∑ g ∈ h.divisors, (g:ℝ)⁻¹ * ∑' d : ℕ, cross x (x+h) g d := by
  let l := Real.log x + 2*Real.eulerMascheroniConstant
  let r := Real.log (x+h) + 2*Real.eulerMascheroniConstant
  let b₀ := moebiusLogMoment 0
  let b₁ := moebiusLogMoment 1
  let b₂ := moebiusLogMoment 2
  have H0 : ramanujanLogSum 0 h = b₀*sigmaNegOne h := by
    simpa [ramanujanLogSum,b₀,moebiusLogMoment_zero] using tsum_ramanujanSumReal_div_sq hh
  have H1 : ramanujanLogSum 1 h = b₀*sigmaNegOneLog h + b₁*sigmaNegOne h := by
    simpa [ramanujanLogSum,b₀,b₁,moebiusLogMoment_zero] using tsum_ramanujanSumReal_log_div_sq hh
  have H2 : ramanujanLogSum 2 h = b₀*sigmaNegOneLogSq h + 2*b₁*sigmaNegOneLog h + b₂*sigmaNegOne h := by
    simpa [ramanujanLogSum,b₀,b₁,b₂,moebiusLogMoment_zero] using tsum_ramanujanSumReal_log_sq_div_sq hh
  calc
    _ = (l*r*b₀-2*(l+r)*b₁+4*b₂)*sigmaNegOne h + (-2*(l+r)*b₀+8*b₁)*sigmaNegOneLog h +
        4*b₀*sigmaNegOneLogSq h := by
      simp only [density,H0,H1,H2,l,r]; ring
    _ = _ := by
      simp only [sigmaNegOne,sigmaNegOneLog,sigmaNegOneLogSq,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [(cross_series x (x+h) g).2]
      dsimp only [l,r,b₀,b₁,b₂]; ring

set_option maxHeartbeats 1500000 in
private theorem moebius_density_term :
    ∃ K : ℝ, 0 < K ∧ ∀ {M x : ℝ} {h g d : ℕ},
    4 ≤ M → x ∈ Icc (M/2) (4*M) → (h:ℝ) ≤ M^3 → 1 ≤ g → (g:ℝ) ≤ M^3 →
    |HeathBrown1979.wmST x (x+h) g d - cross x (x+h) g d| ≤
      K*(1+Real.log (10*M^3))*M^(-(1/3:ℝ))*(g:ℝ)^(2/3:ℝ)*(d:ℝ)^(-(13/12:ℝ)) := by
  obtain ⟨B,hB,H⟩ := smoothed_harmonic_two_thirds
  refine ⟨14*(2*B+1),by positivity,?_⟩
  intro M x h g d hM hx hh hg hgM
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hx1 : 1 ≤ x := by linarith [hx.1]
  have hy1 : 1 ≤ x+h := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hg1 : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hM3 : M ≤ M^3 := le_self_pow₀ hM1 (by decide)
  have hY : 1 ≤ 10*M^3 := by linarith
  by_cases hd0 : d = 0
  · simp [hd0,HeathBrown1979.wmST,cross,Real.zero_rpow (by norm_num : -(13/12:ℝ) ≠ 0)]
  have hd := Nat.pos_of_ne_zero hd0
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hdR : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  let Z := 1+Real.log (10*M^3)
  let Q := (d:ℝ)^(1/4:ℝ)
  let T := M^(-(1/3:ℝ))*(g:ℝ)^(2/3:ℝ)*(d:ℝ)^(2/3:ℝ)
  let X := Real.sqrt x / ((g:ℝ)*d)
  let Y := Real.sqrt (x+h) / ((g:ℝ)*d)
  let L := HeathBrown1979.wmL x g d
  let V := Z*Q
  let E := (2*B+1)*T
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith only [Real.log_nonneg hY]
  have hQ : 1 ≤ Q := Real.one_le_rpow hd1 (by norm_num)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hE : 0 ≤ E := mul_nonneg (by positivity) hT
  have hV : 0 ≤ V := mul_nonneg (zero_le_one.trans hZ) (zero_le_one.trans hQ)
  have hVZ : Z ≤ V := le_mul_of_one_le_right (zero_le_one.trans hZ) hQ
  have hVQ : Q ≤ V := le_mul_of_one_le_left (zero_le_one.trans hQ) hZ
  have hA : |HeathBrown1979.wmSH X-L| ≤ E := by
    have H' := smoothed_harmonic_scale hM0 hx.1 hg hd hB.le H
    exact H'.trans (by dsimp only [E,T]; nlinarith only [hT])
  let L' := HeathBrown1979.wmL (x+h) g d
  have hA' : |HeathBrown1979.wmSH Y-L'| ≤ E := by
    have H' := smoothed_harmonic_scale hM0 (by linarith [hx.1,Nat.cast_nonneg (α := ℝ) h] : M/2 ≤ x+h) hg hd hB.le H
    exact H'.trans (by dsimp only [E,T]; nlinarith only [hT])
  have hS : |HeathBrown1979.wmSH Y| ≤ 7*V := by
    have hgd : 1 ≤ (g:ℝ)*d := one_le_mul_of_one_le_of_one_le hg1 hd1
    have hY' : 2*Y ≤ 10*M^3 := by
      have hYx : Y ≤ x+h := (div_le_self (Real.sqrt_nonneg _) hgd).trans (HeathBrown1979.wmSqrt_le hy1)
      linarith [hx.2]
    exact (HeathBrown1979.wmSH_bound hY hY').trans (by dsimp only [Z] at hVZ; linarith only [hVZ,hV])
  have hL : |L| ≤ 7*V := by
    have hxlog := Real.log_le_log (zero_lt_one.trans_le hx1) (by linarith [hx.2] : x ≤ 10*M^3)
    have hglog := Real.log_le_log (zero_lt_one.trans_le hg1) (by linarith : (g:ℝ) ≤ 10*M^3)
    have hdlog := Real.log_le_rpow_div hdR.le (by norm_num : (0:ℝ)<1/4)
    have hlow : -(7*V) ≤ L := by
      dsimp only [L,HeathBrown1979.wmL]
      dsimp only [Z] at hVZ
      dsimp only [Q] at hVQ
      linarith only [Real.log_nonneg hx1,Real.one_half_lt_eulerMascheroniConstant,hglog,
        hdlog,hVQ,hVZ,hV]
    refine abs_le.mpr ⟨hlow,?_⟩
    dsimp only [L,HeathBrown1979.wmL]
    dsimp only [Z] at hVZ
    linarith only [hxlog,Real.eulerMascheroniConstant_lt_two_thirds,Real.log_nonneg hg1,
      Real.log_nonneg hd1,hVZ,hV,hZ.trans hVZ]
  have hprod : |HeathBrown1979.wmSH X*HeathBrown1979.wmSH Y-L*L'| ≤ 14*E*V := by
    rw [show HeathBrown1979.wmSH X*HeathBrown1979.wmSH Y-L*L' = (HeathBrown1979.wmSH X-L)*HeathBrown1979.wmSH Y+L*(HeathBrown1979.wmSH Y-L') by ring]
    apply (abs_add_le ..).trans; rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul hA hS (abs_nonneg _) hE)
      (mul_le_mul hL hA' (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have hmu : |HeathBrown1979.wmMu d| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hpower : (d:ℝ)^(2/3:ℝ)*Q/(d:ℝ)^2 = (d:ℝ)^(-(13/12:ℝ)) := by
    rw [show -(13/12:ℝ) = (2/3+1/4)-2 by norm_num,Real.rpow_sub hdR,Real.rpow_add hdR,Real.rpow_two]
  change |HeathBrown1979.wmMu d/(d:ℝ)^2*HeathBrown1979.wmSH X*HeathBrown1979.wmSH Y - HeathBrown1979.wmMu d/(d:ℝ)^2*(L*L')| ≤ _
  rw [show HeathBrown1979.wmMu d/(d:ℝ)^2*HeathBrown1979.wmSH X*HeathBrown1979.wmSH Y - HeathBrown1979.wmMu d/(d:ℝ)^2*(L*L') =
    (HeathBrown1979.wmMu d/(d:ℝ)^2)*(HeathBrown1979.wmSH X*HeathBrown1979.wmSH Y-L*L') by ring,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
  apply (mul_le_mul (div_le_div_of_nonneg_right hmu (sq_nonneg _)) hprod (abs_nonneg _) (by positivity)).trans_eq
  change 1/(d:ℝ)^2*(14*E*V) = 14*(2*B+1)*Z*M^(-(1/3:ℝ))*(g:ℝ)^(2/3:ℝ)*_
  rw [← hpower]
  dsimp only [V,E,T]; ring

set_option maxHeartbeats 1500000 in
theorem poisson_density_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M x : ℝ} {h : ℕ}, 4 ≤ M → 1 ≤ h →
      (h:ℝ) ≤ M^3 → x ∈ Icc (M/2) (4*M) →
      |HeathBrown1979.wmDensity h M x - density eulerMascheroniConstant h x| ≤ C*M^(-(1/3:ℝ)+δ) := by
  obtain ⟨K,hK,HK⟩ := moebius_density_term
  let e := δ/6
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D,hD,HD⟩ := tau_bound he
  let Zeta := ∑' d : ℕ, (d:ℝ)^(-(13/12:ℝ))
  have hsζ : Summable (fun d : ℕ => (d:ℝ)^(-(13/12:ℝ))) := Real.summable_nat_rpow.mpr (by norm_num)
  have hζ : 0 ≤ Zeta := tsum_nonneg fun _ => by positivity
  let C := 4*K*(1+Zeta)*D*(1+1/e)*(10:ℝ)^e
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro M x h hM hh hh' hx
  have hM0 : 0 < M := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  have hM3 : M ≤ M^3 := le_self_pow₀ (by linarith) (by decide)
  have hhM : (h:ℝ) ≤ M^3 := hh'
  let Z := 1 + Real.log (10*M^3)
  have hZ : 0 ≤ Z := by dsimp [Z]; linarith only [Real.log_nonneg (by linarith : 1 ≤ 10*M^3)]
  let B := K*Z*M^(-(1/3:ℝ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have H (g : ℕ) (hg : g ∈ h.divisors) :
      |(g:ℝ)⁻¹*((∑' d : ℕ, HeathBrown1979.wmST x (x+h) g d)-(∑' d : ℕ, cross x (x+h) g d))| ≤ B*Zeta := by
    have hg0 := Nat.pos_of_mem_divisors hg
    have hg1 : 1 ≤ (g:ℝ) := by exact_mod_cast hg0
    have hgM : (g:ℝ) ≤ M^3 := (by exact_mod_cast Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hg) : (g:ℝ) ≤ h).trans hhM
    have hst : Summable (HeathBrown1979.wmST x (x+h) g) := summable_of_ne_finset_zero
      (HeathBrown1979.wmST_finite hx0 (by linarith [hx.2,Nat.cast_nonneg (α := ℝ) h] : x ≤ 4*M+h) hg0)
    have hmt := (cross_series x (x+h) g).1
    have hE : |(∑' d : ℕ, HeathBrown1979.wmST x (x+h) g d)-(∑' d : ℕ, cross x (x+h) g d)| ≤ B*(g:ℝ)^(2/3:ℝ)*Zeta := by
      rw [← hst.tsum_sub hmt,← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm (hst.sub hmt).norm).trans ?_
      apply ((hst.sub hmt).norm.tsum_le_tsum (g := fun d : ℕ =>
        B*(g:ℝ)^(2/3:ℝ)*(d:ℝ)^(-(13/12:ℝ))) (fun d => ?_) (hsζ.mul_left _)).trans_eq (tsum_mul_left)
      exact HK hM hx hh' hg0 hgM
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (g:ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans ?_
    have hgR : 0 < (g:ℝ) := Nat.cast_pos.mpr hg0
    calc (g:ℝ)⁻¹*(B*(g:ℝ)^(2/3:ℝ)*Zeta) = (B*Zeta)*((g:ℝ)^(2/3:ℝ)/g) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hB hζ) ((div_le_one hgR).mpr (by simpa using Real.rpow_le_rpow_of_exponent_le hg1 (by norm_num : (2/3:ℝ) ≤ 1)))
  rw [HeathBrown1979.wmDensity_eq hx0 hx.2,density_eq hh,← mul_sub,← Finset.sum_sub_distrib,abs_mul]
  simp only [← mul_sub,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  have hsum := Finset.abs_sum_le_sum_abs (fun g : ℕ => (g:ℝ)⁻¹ * ((∑' d : ℕ, HeathBrown1979.wmST x (x+h) g d)-
    (∑' d : ℕ, cross x (x+h) g d))) h.divisors
  have hcard : (h.divisors.card:ℝ) ≤ D*(M^3)^e := (HD h hh).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hhM he.le) hD.le)
  have hlog : Z ≤ (1+1/e)*(10:ℝ)^e*(M^3)^e := by
    simpa only [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 10) (by positivity : 0 ≤ M^3),mul_assoc] using
      HeathBrown1979.wmLogBound (by linarith : 1 ≤ 10*M^3) he
  calc _ ≤ 4*∑ g ∈ h.divisors, B*Zeta :=
            mul_le_mul_of_nonneg_left (hsum.trans (Finset.sum_le_sum H)) (by norm_num)
    _ = 4*(h.divisors.card:ℝ)*(K*Z*M^(-(1/3:ℝ))*Zeta) := by simp [B]; ring
    _ ≤ 4*(D*(M^3)^e)*(K*((1+1/e)*(10:ℝ)^e*(M^3)^e)*M^(-(1/3:ℝ))*(1+Zeta)) := by gcongr; linarith
    _ = _ := by
      dsimp only [C]
      rw [show -(1/3:ℝ)+δ = 3*e+3*e+(-(1/3:ℝ)) by dsimp [e]; ring,
        Real.rpow_add hM0,Real.rpow_add hM0,← Real.rpow_natCast_mul hM0.le]; push_cast; ring

set_option maxHeartbeats 1500000 in
theorem zero_mode_uniform (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ} {M γ A : ℝ} {W : ℝ → ℂ},
    1 ≤ h → 4 ≤ M → (h:ℝ) ≤ M^3 → 0 ≤ A → ContDiff ℝ 2 W →
    (∀ x, x ∉ Icc (M/2) (4*M) → W x = 0) → (∀ x, ‖W x‖ ≤ A) →
    ‖doublePoissonZeroSum h M γ W - ∫ x in (M/2)..(4*M),
      W x * Complex.exp (((γ/x:ℝ):ℂ)*Complex.I) *
        (density eulerMascheroniConstant h x : ℂ)‖ ≤
      C*(A*M)*M^(-(1/3:ℝ)+δ) := by
  obtain ⟨K,hK,HK⟩ := poisson_density_uniform hδ
  refine ⟨4*K,by positivity,?_⟩
  intro h M γ A W hh hM hhM hA hW hs hWb
  have hM0 : 0 < M := by linarith
  have hab : M/2 ≤ 4*M := by linarith
  let F (x : ℝ) := W x * Complex.exp (((γ/x:ℝ):ℂ)*Complex.I)
  have HI (p : ℝ → ℝ) (hp : ∀ x : ℝ, 0 < x → ContinuousAt p x) :
      IntervalIntegrable (fun x => F x * (p x:ℂ)) volume (M/2) (4*M) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    exact (hW.continuous.continuousAt.mul (HeathBrown1979.wmCis_smooth.continuous.continuousAt.comp
      (continuousAt_const.div continuousAt_id hx0.ne'))).mul (Complex.continuous_ofReal.continuousAt.comp (hp x hx0))
  rw [HeathBrown1979.wmZero_integral hM0 hW hs]
  change ‖(∫ x in (M/2)..(4*M), F x*(HeathBrown1979.wmDensity h M x:ℂ)) -
    (∫ x in (M/2)..(4*M),F x*(density eulerMascheroniConstant h x:ℂ))‖ ≤ _
  rw [← intervalIntegral.integral_sub (HI _ (fun _ hx => HeathBrown1979.wmDensity_cont h hx)) (HI _ (fun _ hx => density_continuous hx _ h))]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := M/2) (b := 4*M) (C := A*(K*M^(-(1/3:ℝ)+δ)))
    (f := fun x => F x*(HeathBrown1979.wmDensity h M x:ℂ)-F x*(density eulerMascheroniConstant h x:ℂ)) (by
      intro x hx; rw [Set.uIoc_of_le hab] at hx
      rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have hF : ‖F x‖ ≤ A := by simpa [F,norm_mul,Complex.norm_exp] using hWb x
      exact mul_le_mul hF (HK hM hh hhM ⟨hx.1.le,hx.2⟩) (abs_nonneg _) hA)
  refine hbd.trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ 4*M-M/2)]
  calc _ ≤ A*(K*M^(-(1/3:ℝ)+δ))*(4*M) := by gcongr; linarith
    _ = _ := by ring
end
end UniformDivisor
end

/-! ## Tail -/

section
/-! Uniform truncation of the main term for every shift at most M². -/
noncomputable section
namespace UniformDivisor
open Real Filter MeasureTheory HeathBrown1979
open scoped Topology

theorem log_factor_bound {η γ y : ℝ} (he : 0 < η) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {q : ℕ} (hq : 1 ≤ (q:ℝ)) (hy : 1 ≤ y) (hu : y ≤ (q:ℝ)^3) :
    |factor γ q y| ≤ (2 + 5/η) * (q:ℝ)^η := by
  have hl := Real.log_le_log (zero_lt_one.trans_le hy) hu
  rw [Real.log_pow] at hl
  push_cast at hl
  have hb := Real.log_le_rpow_div (Nat.cast_nonneg q) he
  have h1 := Real.one_le_rpow hq he.le
  have h2 := Real.log_nonneg hy
  have h3 := Real.log_nonneg hq
  unfold factor
  rw [abs_le]
  simp only [div_eq_mul_inv] at hb ⊢
  constructor <;> linarith only [hl,hb,h1,h2,h3,hg,hg']

theorem tail_term {η γ x : ℝ} (he : 0 < η) (he' : η ≤ 1/4) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {M f q : ℕ} (hm : (2:ℝ) ≤ M) (hf : (f:ℝ) ≤ (M:ℝ)^2)
    (hx : x ∈ Set.Icc 1 (M:ℝ)) (hq : q ∉ Finset.Icc 1 M) :
    |summand γ f x q| ≤ ((2 + 5/η)^2 * (M:ℝ)^(-1+3*η)) *
      (|ramanujanSumReal q f| * (q:ℝ)^(-1-η)) := by
  by_cases hq0 : q = 0
  · simp [hq0,summand,ramanujanSumReal]
  have hmq : (M:ℝ) ≤ q := by
    simp only [Finset.mem_Icc] at hq
    exact_mod_cast (by omega : M ≤ q)
  have hp : 0 < (M:ℝ) := by linarith
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hqp : 0 < (q:ℝ) := by linarith
  have hy : x + f ≤ (q:ℝ)^3 := by
    have hx2 : x ≤ (M:ℝ)^2 := hx.2.trans (by nlinarith)
    have hm3 : (M:ℝ)^2 + (M:ℝ)^2 ≤ (M:ℝ)^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (M:ℝ))]
    exact (add_le_add hx2 hf).trans (hm3.trans (by gcongr))
  have hfx := log_factor_bound he hg hg' hq1 hx.1
    ((le_add_of_nonneg_right (Nat.cast_nonneg f)).trans hy)
  have hfy := log_factor_bound he hg hg' hq1
    (hx.1.trans (le_add_of_nonneg_right (Nat.cast_nonneg f))) hy
  have hpow := Real.rpow_le_rpow_of_nonpos hp hmq
    (show -1+3*η ≤ 0 by linarith)
  unfold summand
  rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (q:ℝ)), abs_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hfx hfy (abs_nonneg _) (by positivity))
    (by positivity)).trans
  calc
    _ = ((2 + 5/η)^2 * (q:ℝ)^(-1+3*η)) *
        (|ramanujanSumReal q f| * (q:ℝ)^(-1-η)) := by
      have id : (q:ℝ) ^ η * (q:ℝ) ^ η / (q:ℝ)^2 =
          (q:ℝ)^(-1+3*η) * (q:ℝ)^(-1-η) := by
        rw [← Real.rpow_add hqp, ← Real.rpow_add hqp, ← Real.rpow_two,
          ← Real.rpow_sub hqp]
        congr 1
        ring
      linear_combination (norm := ring) (2 + 5/η)^2 * |ramanujanSumReal q f| * id
    _ ≤ _ := by gcongr

def zetaMass (η : ℝ) := ∑' n : ℕ, (n:ℝ) ^ (-1-η)

theorem zetaMass_nonneg (η : ℝ) : 0 ≤ zetaMass η :=
  tsum_nonneg fun _ => by positivity

theorem tail_bound {η γ x : ℝ} (he : 0 < η) (he' : η ≤ 1/4) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {M f : ℕ} (hm : (2:ℝ) ≤ M) (hf : 1 ≤ f) (hu : (f:ℝ) ≤ (M:ℝ)^2)
    (hx : x ∈ Set.Icc 1 (M:ℝ)) :
    |density γ f x - truncated γ M f x| ≤
      (2 + 5/η)^2 * (M:ℝ)^(-1+3*η) * (f.divisors.card * zetaMass η) := by
  let U := Finset.Icc 1 M
  let a := summand γ f x
  have hs : Tendsto (fun V : Finset ℕ => ∑ q ∈ V, a q) atTop (𝓝 (density γ f x)) :=
    density_series γ hf x
  change |density γ f x - ∑ q ∈ U, a q| ≤ _
  apply le_of_tendsto ((hs.sub (tendsto_const_nhds (x := ∑ q ∈ U, a q))).abs)
  filter_upwards [eventually_ge_atTop U] with V hV
  rw [← Finset.sum_sdiff_eq_sub hV]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (fun q (hq : q ∈ V \ U) =>
    tail_term he he' hg hg' hm hu hx (Finset.mem_sdiff.mp hq).2)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ramanujan_majorant (by linarith : -1-η < -1) hf _) (by positivity)

/-- The total cost of truncating at M is subpolynomial, uniformly in γ and f. -/
theorem full_sub_main {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (M f : ℕ), 0 ≤ γ → γ ≤ 1 →
      2 ≤ M → 1 ≤ f → (f:ℝ) ≤ (M:ℝ)^2 →
      |full γ f M - mainTerm γ M f| ≤ C * (M:ℝ)^ε := by
  let η := min (ε/5) (1/4 : ℝ)
  have hp : 0 < η := lt_min (by positivity) (by norm_num)
  have hη : η ≤ 1/4 := min_le_right ..
  have hη' : η ≤ ε/5 := min_le_left ..
  obtain ⟨D,hd,tau⟩ := tau_bound hp
  have hz := zetaMass_nonneg η
  let B := (2 + 5/η)^2
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B * D * (1 + zetaMass η),by positivity,?_⟩
  intro γ M f hg hg' hM hf hu
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hm1 : (1:ℝ) ≤ M := by linarith
  have hm0 : (0:ℝ) < M := by linarith
  have ht : IntervalIntegrable (truncated γ M f) volume 1 M :=
    (continuousOn_of_forall_continuousAt fun x (hx : x ∈ Set.Icc (1:ℝ) M) =>
      continuous_truncated (one_pos.trans_le hx.1) γ M f).intervalIntegrable_of_Icc hm1
  rw [full, main_eq γ (by omega) f,
    ← intervalIntegral.integral_sub (density_int one_pos hm1 γ f) ht, ← Real.norm_eq_abs]
  have u : (f.divisors.card:ℝ) ≤ D * ((M:ℝ)^2)^η :=
    (tau f hf).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hu hp.le) hd.le)
  have p : |(M:ℝ)-1| ≤ M := by rw [abs_of_nonneg (by linarith)]; linarith
  calc
    _ ≤ (B * (M:ℝ)^(-1+3*η) * (f.divisors.card * zetaMass η)) * |(M:ℝ)-1| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le hm1] at hx
      rw [Real.norm_eq_abs]
      exact tail_bound hp hη hg hg' hm hf hu ⟨hx.1.le,hx.2⟩
    _ ≤ (B * (M:ℝ)^(-1+3*η) * (D * ((M:ℝ)^2)^η * (1 + zetaMass η))) * M := by
      gcongr
      linarith
    _ = B * D * (1 + zetaMass η) * (M:ℝ)^(5*η) := by
      rw [← Real.rpow_natCast_mul hm0.le, show 5*η = (-1+3*η) + (2:ℝ)*η + 1 by ring,
        Real.rpow_add hm0 _ 1, Real.rpow_add hm0 (-1+3*η) (2*η), Real.rpow_one]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1
      (by linarith)) (by positivity)

end UniformDivisor
end
end

/-! ## Local Bounds -/

section
/-! Uniform local bounds for the summands and the full density. -/

noncomputable section
namespace UniformDivisor
open Real MeasureTheory Set Filter HeathBrown1979 DiAdditiveResearch.Arithmetic
open scoped Topology

theorem scaled_tau {δ : ℝ} (hd : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {M : ℝ} {n : ℕ}, 1 ≤ M → 1 ≤ n → (n:ℝ) ≤ 5*M^3 →
      (n.divisors.card:ℝ) ≤ D*M^δ := by
  obtain ⟨C,hC,H⟩ := tau_bound (show 0 < δ/3 by positivity)
  refine ⟨C*(5:ℝ)^(δ/3),by positivity,?_⟩
  intro M n hm hn hn'
  have hm0 := zero_lt_one.trans_le hm
  refine ((H n hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hn' (by positivity : 0 ≤ δ/3)) hC.le)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) (by positivity), ← Real.rpow_natCast_mul hm0.le]
  push_cast
  rw [show 3*(δ/3) = δ by ring, mul_assoc]

theorem product_tau {δ : ℝ} (hd : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {M : ℝ} {n f : ℕ}, 1 ≤ M → 1 ≤ n → (n:ℝ) ≤ 4*M →
      (f:ℝ) ≤ M^3 → (n.divisors.card:ℝ) * (n+f).divisors.card ≤ D*M^δ := by
  obtain ⟨C,hC,H⟩ := scaled_tau (show 0 < δ/2 by positivity)
  refine ⟨C*C,by positivity,?_⟩
  intro M n f hm hn hn' hf
  have hm3 : M ≤ M^3 := le_self_pow₀ hm (by decide)
  have hm0 := zero_lt_one.trans_le hm
  refine (mul_le_mul (H hm hn (by linarith))
    (H (n := n+f) hm (by omega) (by push_cast; linarith))
    (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add hm0, add_halves]

theorem scaled_factor {δ : ℝ} (hd : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {M y γ : ℝ} {q : ℕ}, 1 ≤ M → 1 ≤ y → y ≤ 5*M^3 →
      0 ≤ γ → γ ≤ 1 → 1 ≤ q → |factor γ q y| ≤ D*M^δ*(q:ℝ)^(1/4:ℝ) := by
  let L := (5:ℝ)^(δ/3)/(δ/3)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L+10,by positivity,?_⟩
  intro M y γ q hm hy hu hg hg' hq
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hm0 := zero_lt_one.trans_le hm
  have h1 := Real.one_le_rpow hm hd.le
  have h2 := Real.one_le_rpow hq1 (by norm_num : (0:ℝ) ≤ 1/4)
  have hq' := Real.log_le_rpow_div (Nat.cast_nonneg q) (by norm_num : (0:ℝ) < 1/4)
  have hy0 := zero_lt_one.trans_le hy
  have hy' : Real.log y ≤ L*M^δ := by
    have hδ : 0 < δ/3 := by positivity
    refine ((Real.log_le_rpow_div hy0.le hδ).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow hy0.le hu hδ.le) hδ.le)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) (by positivity), ← Real.rpow_natCast_mul hm0.le]
    push_cast
    rw [show 3*(δ/3) = δ by ring]
    unfold L
    ring
  have a := le_mul_of_one_le_right (show 0 ≤ L*M^δ by positivity) h2
  have b := le_mul_of_one_le_left (show 0 ≤ (q:ℝ)^(1/4:ℝ) by positivity) h1
  unfold factor
  apply abs_le.mpr
  constructor <;> linarith only [h2,hq',hy',a,b,hg,hg',Real.log_nonneg hy,
    Real.log_nonneg hq1, show 0 ≤ L*M^δ by positivity]

set_option maxHeartbeats 800000 in
theorem partial_density_power {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M x γ : ℝ} {f : ℕ}, 1 ≤ M → 1 ≤ f → (f:ℝ) ≤ M^3 →
      0 ≤ γ → γ ≤ 1 → x ∈ Icc 1 (4*M) → ∀ V : Finset ℕ, |∑ q ∈ V, summand γ f x q| ≤ C*M^δ := by
  have he : 0 < δ/3 := by positivity
  obtain ⟨D,hD,H⟩ := scaled_factor he
  obtain ⟨B,hB,tau⟩ := scaled_tau he
  have hz := zetaMass_nonneg (1/2)
  refine ⟨D^2 * B * (1 + zetaMass (1/2)), by positivity,?_⟩
  intro M x γ f hm hf hf' hg hg' hx V
  have hm0 := zero_lt_one.trans_le hm
  have hm3 : M ≤ M^3 := le_self_pow₀ hm (by decide)
  have hτ := tau hm hf (by linarith)
  let A := D*M^(δ/3)
  have hA : 0 < A := by unfold A; positivity
  have bound (q : ℕ) : |summand γ f x q| ≤
      A^2 * (|ramanujanSumReal q f| * (q:ℝ)^(-1-1/2:ℝ)) := by
    by_cases hq : q = 0
    · simp [hq,summand,ramanujanSumReal]
    have hq1 : 1 ≤ q := by omega
    have hq0 : 0 < (q:ℝ) := by positivity
    have hb (y : ℝ) (hy : 1 ≤ y) (hu : y ≤ 5*M^3) :
        |factor γ q y| ≤ A * (q:ℝ)^(1/4:ℝ) := H hm hy hu hg hg' hq1
    unfold summand
    rw [abs_mul,abs_div,abs_of_nonneg (sq_nonneg (q:ℝ)),abs_mul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul
      (hb x hx.1 (by linarith [hx.2]))
      (hb (x+f) (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) f]) (by linarith [hx.2]))
      (abs_nonneg _) (by positivity)) (by positivity)).trans_eq
    have p : (q:ℝ)^(1/4:ℝ)*(q:ℝ)^(1/4:ℝ)/(q:ℝ)^2 = (q:ℝ)^(-1-1/2:ℝ) := by
      rw [← Real.rpow_add hq0, ← Real.rpow_two, ← Real.rpow_sub hq0]
      congr 1
      norm_num
    linear_combination (norm := ring) A^2 * |ramanujanSumReal q f| * p
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (fun q (_ : q ∈ V) => bound q)).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (ramanujan_majorant
    (by norm_num : (-1-1/2:ℝ) < -1) hf _) (sq_nonneg _)).trans
  change A^2 * (f.divisors.card * zetaMass (1/2)) ≤ _
  calc
    _ ≤ A^2 * (B*M^(δ/3) * (1 + zetaMass (1/2))) := by gcongr; linarith
    _ = _ := by
      have p : M^(δ/3)*M^(δ/3)*M^(δ/3) = M^δ := by
        rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]
        congr 1
        ring
      unfold A
      linear_combination (norm := ring) D^2 * B * (1 + zetaMass (1/2)) * p

theorem density_power {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M x γ : ℝ} {f : ℕ}, 1 ≤ M → 1 ≤ f → (f:ℝ) ≤ M^3 →
      0 ≤ γ → γ ≤ 1 → x ∈ Icc 1 (4*M) → |density γ f x| ≤ C*M^δ := by
  obtain ⟨C,hC,b⟩ := partial_density_power hd
  refine ⟨C,hC,?_⟩
  intro M x γ f hm hf hf' hg hg' hx
  have hs : Tendsto (fun V : Finset ℕ => ∑ q ∈ V, summand γ f x q) atTop
      (𝓝 (density γ f x)) := density_series γ hf x
  exact le_of_tendsto hs.abs (Eventually.of_forall (b hm hf hf' hg hg' hx))

def discrepancy (f : ℕ) (X : ℝ) := sharpCount f X - full eulerMascheroniConstant f X

theorem discrepancy_trivial {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M x : ℝ} {f : ℕ}, 1 ≤ M → 1 ≤ f → (f:ℝ) ≤ M^3 →
      x ∈ Icc 1 (4*M) → |discrepancy f x| ≤ C*x*M^δ := by
  obtain ⟨D,hD,H⟩ := product_tau hd
  obtain ⟨B,hB,b⟩ := density_power hd
  refine ⟨D+B,by positivity,?_⟩
  intro M x f hm hf hf' hx
  have hm0 := zero_lt_one.trans_le hm
  have hx0 := zero_lt_one.trans_le hx.1
  have hcount : |sharpCount f x| ≤ x * (D*M^δ) := by
    unfold sharpCount
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    apply (Finset.sum_le_sum (fun n (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) =>
      H hm (Finset.mem_Icc.mp hn).1
        (((Nat.le_floor_iff hx0.le).mp (Finset.mem_Icc.mp hn).2).trans hx.2) hf')).trans
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le hx0.le) (by positivity)
  have hint : |full eulerMascheroniConstant f x| ≤ (B*M^δ) * |x-1| := by
    rw [full, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hx.1] at ht
    rw [Real.norm_eq_abs]
    exact b hm hf hf' gamma_pos.le gamma_lt.le ⟨ht.1.le,ht.2.trans hx.2⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hint
  unfold discrepancy
  exact (abs_sub ..).trans ((add_le_add hcount hint).trans
    (by linarith only [show 0 ≤ B*M^δ by positivity]))

end UniformDivisor
end
end

/-! ## Boundary -/

section
/-!
Boundary estimates adapted from the Goldbach-Proofs contributors,
DeshouillersIwaniec1982AdditiveDivisor2over3/Part066 (Apache-2.0).
Both estimates below are uniform in the shift.
-/

noncomputable section
namespace UniformDivisor
open Set Real MeasureTheory HeathBrown1979 DiAdditiveResearch.Arithmetic
open Classical

set_option maxHeartbeats 800000 in
theorem discrete_boundary_uniform {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ,0<C ∧ ∀ {M Δ : ℝ} (h : ℕ),1≤M → (h:ℝ) ≤ M^3 → 1≤Δ → Δ≤M →
      let S := Finset.Icc 1 ⌊4*M⌋₊
      let d (n : ℕ) := ((n.divisors.card*(n+h).divisors.card:ℕ):ℂ)
      ‖(∑ n∈S, d n*sharpWindow M Δ n)-(∑ n∈S,d n*dyadicIndicator M n)‖ ≤ C*Δ*M^δ := by
  obtain ⟨K,hK,bd⟩ := product_tau hδ
  refine ⟨8*K,by positivity,?_⟩
  intro M Δ h hm hh hd hΔ
  let S := Finset.Icc 1 ⌊4*M⌋₊
  let d (n : ℕ) := ((n.divisors.card*(n+h).divisors.card:ℕ):ℂ)
  let V := 2*K*M^δ
  let edge (c : ℝ) (n : ℕ) : Prop := c < (n:ℝ) ∧ (n:ℝ) ≤ c+Δ
  have hm0 := zero_lt_one.trans_le hm
  have hd0 := zero_lt_one.trans_le hd
  have hV : 0≤V := by dsimp only [V];positivity
  have db (n : ℕ) (hn : n∈S) : ‖d n‖ ≤ K*M^δ := by
    obtain ⟨np,nu⟩ := Finset.mem_Icc.mp hn
    have n4 := (Nat.le_floor_iff (by positivity : 0≤4*M)).mp nu
    dsimp only [d]; rw [Complex.norm_natCast, Nat.cast_mul]
    exact bd hm np n4 hh
  have wi := (sharpWindow_data hm0 hd0 hΔ).2.1
  obtain ⟨below,mid,above⟩ := sharpWindow_flat hm0 hd0
  have term (n : ℕ) (hn : n∈S) :
      ‖d n*sharpWindow M Δ n-d n*dyadicIndicator M n‖ ≤
      (if edge M n then V else 0)+(if edge (2*M) n then V else 0) := by
    have ub : ‖d n*sharpWindow M Δ n-d n*dyadicIndicator M n‖ ≤ V := by
      rw [←mul_sub,norm_mul]
      have iv : ‖dyadicIndicator M n‖ ≤ 1 := by unfold dyadicIndicator;split <;> simp
      exact (mul_le_mul (db n hn) ((norm_sub_le ..).trans (by linarith [wi n,iv] : ‖sharpWindow M Δ n‖+‖dyadicIndicator M n‖ ≤ 2)) (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [V];ring)
    by_cases e1 : edge M n <;> by_cases e2 : edge (2*M) n <;> simp only [e1,e2,ite_true,ite_false,zero_add,add_zero]
    · exact ub.trans (by linarith)
    · exact ub
    · exact ub
    · have same : sharpWindow M Δ n = dyadicIndicator M n := by
        by_cases a : (n:ℝ) ≤ M
        · rw [below _ a];simp [dyadicIndicator,not_lt_of_ge a]
        · have m : M+Δ ≤ (n:ℝ) := le_of_lt (lt_of_not_ge (fun z => e1 ⟨lt_of_not_ge a,z⟩))
          by_cases t : (n:ℝ) ≤ 2*M
          · rw [mid _ m t];simp [dyadicIndicator,lt_of_not_ge a,t]
          · have v : 2*M+Δ ≤ (n:ℝ) := le_of_lt (lt_of_not_ge (fun z => e2 ⟨lt_of_not_ge t,z⟩))
            rw [above _ v];simp [dyadicIndicator,t]
      simp [same]
  have cost (c : ℝ) (hc : 0≤c) : (∑ n∈S,if edge c n then V else 0) ≤ (Δ+1)*V := by
    rw [←Finset.sum_filter];simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (edge_card S hc hd0.le) hV
  change ‖(∑ n∈S,_)-(∑ n∈S,_)‖ ≤ _
  rw [←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans ((Finset.sum_le_sum term).trans _)
  rw [Finset.sum_add_distrib]
  apply (add_le_add (cost M hm0.le) (cost (2*M) (by positivity))).trans
  dsimp only [V];nlinarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hK.le (Real.rpow_nonneg hm0.le δ))]

set_option maxHeartbeats 800000 in
theorem continuous_boundary_uniform {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ {M Δ : ℝ} {h : ℕ}, 2≤M → 1≤h → (h:ℝ)≤M^3 → 0<Δ → Δ≤M →
      ‖(∫ x in (M/2)..(4*M),sharpWindow M Δ x*(density eulerMascheroniConstant h x:ℂ))-
        (∫ x in M..(2*M),(density eulerMascheroniConstant h x:ℂ))‖ ≤ C*Δ*M^δ := by
  obtain ⟨D,hD,bd⟩ := density_power hδ
  refine ⟨3*D,by positivity,?_⟩
  intro M Δ h hm hh hhM hd hΔ
  have hm0 : 0<M := by linarith
  let V := D*M^δ
  let f (x : ℝ) : ℂ := density eulerMascheroniConstant h x
  let F (x : ℝ) := sharpWindow M Δ x*f x
  have hw := sharpWindow_data hm0 hd hΔ
  obtain ⟨z1,mid,z2⟩ := sharpWindow_flat hm0 hd
  have hfc (x : ℝ) (xp : 0<x) : ContinuousAt f x := by
    exact Complex.continuous_ofReal.continuousAt.comp (density_continuous xp _ h)
  have fint (a b : ℝ) (ha : 0<a) (hab : a≤b) : IntervalIntegrable f volume a b :=
    (continuousOn_of_forall_continuousAt (fun x (hx : x∈Icc a b) => hfc x (ha.trans_le hx.1))).intervalIntegrable_of_Icc hab
  have Fint (a b : ℝ) (ha : 0<a) (hab : a≤b) : IntervalIntegrable F volume a b :=
    (continuousOn_of_forall_continuousAt (fun x (hx : x∈Icc a b) => hw.1.continuous.continuousAt.mul (hfc x (ha.trans_le hx.1)))).intervalIntegrable_of_Icc hab
  let I (t : ℝ → ℂ) (a b : ℝ) := ∫ x in a..b,t x
  have edge (t : ℝ → ℂ) (a : ℝ) (hlo : M/2≤a) (hhi : a+Δ ≤ 4*M) (ti : IntervalIntegrable t volume a (a+Δ))
      (bt : ∀ x∈Icc (M/2) (4*M),‖t x‖≤V) : ‖I t a (a+Δ)‖ ≤ Δ*V := by
    apply (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
    calc _ ≤ ∫ _ in a..(a+Δ),V := intervalIntegral.integral_mono_on (by linarith) ti.norm intervalIntegrable_const
           (fun x hx => bt x ⟨hlo.trans hx.1,hx.2.trans hhi⟩)
         _ = _ := by simp [smul_eq_mul]
  have bf (x : ℝ) (hx : x∈Icc (M/2) (4*M)) : ‖f x‖≤V := by simpa only [f,Complex.norm_real,Real.norm_eq_abs] using bd (show 1 ≤ M by linarith) hh hhM gamma_pos.le gamma_lt.le (x := x) ⟨by linarith [hx.1],hx.2⟩
  have bF (x : ℝ) (hx : x∈Icc (M/2) (4*M)) : ‖F x‖≤V := by
    dsimp only [F];rw [norm_mul];exact (mul_le_mul_of_nonneg_right (hw.2.1 _) (norm_nonneg _)).trans (by simpa using bf x hx)
  have zero (a b : ℝ) (hab : a≤b) (z : ∀ x∈Icc a b,sharpWindow M Δ x=0) : I F a b=0 := by
    calc _ = ∫ _ in a..b,(0:ℂ) := intervalIntegral.integral_congr (fun x hx => by rw [uIcc_of_le hab] at hx;change sharpWindow M Δ x*f x=0;rw [z x hx,zero_mul])
         _ = _ := by simp
  have hi1 := zero (M/2) M (by linarith) (fun x hx => z1 x hx.2)
  have hi2 := zero (2*M+Δ) (4*M) (by linarith) (fun x hx => z2 x hx.1)
  have same : I F (M+Δ) (2*M)=I f (M+Δ) (2*M) := intervalIntegral.integral_congr (fun x hx => by
    rw [uIcc_of_le (by linarith : M+Δ≤2*M)] at hx;change sharpWindow M Δ x*f x=f x;rw [mid x hx.1 hx.2,one_mul])
  have spl (a b c : ℝ) (ap : 0<a) (ab : a≤b) (bc : b≤c) : I F a b+I F b c=I F a c :=
    intervalIntegral.integral_add_adjacent_intervals (Fint a b ap ab) (Fint b c (ap.trans_le ab) bc)
  have splf : I f M (M+Δ)+I f (M+Δ) (2*M)=I f M (2*M) :=
    intervalIntegral.integral_add_adjacent_intervals (fint M (M+Δ) hm0 (by linarith)) (fint (M+Δ) (2*M) (by linarith) (by linarith))
  have eq : I F (M/2) (4*M)-I f M (2*M)=I F M (M+Δ)+I F (2*M) (2*M+Δ)-I f M (M+Δ) := by
    linear_combination hi1+hi2+same + spl (M/2) M (M+Δ) (by linarith) (by linarith) (by linarith) * (-1) - spl (M/2) (M+Δ) (2*M) (by linarith) (by linarith) (by linarith) - spl (M/2) (2*M) (2*M+Δ) (by linarith) (by linarith) (by linarith) - spl (M/2) (2*M+Δ) (4*M) (by linarith) (by linarith) (by linarith) +splf
  change ‖I F _ _-I f _ _‖ ≤ _
  rw [eq];apply (norm_sub_le ..).trans ((add_le_add (norm_add_le ..) (le_refl _)).trans _)
  have e1 := edge F M (by linarith) (by linarith) (Fint _ _ hm0 (by linarith)) bF
  have e2 := edge F (2*M) (by linarith) (by linarith) (Fint _ _ (by linarith) (by linarith)) bF
  have e3 := edge f M (by linarith) (by linarith) (fint _ _ hm0 (by linarith)) bf
  dsimp only [V] at e1 e2 e3;linarith

end UniformDivisor
end
end

/-! ## Poisson -/

section
/-! Reduction of the sharp discrepancy to the nonzero Poisson frequencies. -/
noncomputable section
namespace UniformDivisor
open Set Real MeasureTheory Filter HeathBrown1979 DiAdditiveResearch.Arithmetic
open scoped ContDiff Topology

def residual (f : ℕ) (M Δ : ℝ) : ℂ :=
  doublePoissonNonzeroSum f M 0 (sharpWindow M Δ)

theorem full_diff (γ : ℝ) (f : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    full γ f b - full γ f a = ∫ x in a..b, density γ f x := by
  apply sub_eq_iff_eq_add'.mpr
  exact (intervalIntegral.integral_add_adjacent_intervals
    (density_int one_pos ha γ f) (density_int (one_pos.trans_le ha) hab γ f)).symm

set_option maxHeartbeats 800000 in
theorem dyadic_poisson {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M Δ : ℝ} {f : ℕ}, 4 ≤ M → 1 ≤ f → (f:ℝ) ≤ M^3 →
      1 ≤ Δ → Δ ≤ M →
      ‖((discrepancy f (2*M) - discrepancy f M : ℝ) : ℂ) - residual f M Δ‖ ≤
        C*(Δ + M^(2/3:ℝ))*M^δ := by
  obtain ⟨A,hA,disc⟩ := discrete_boundary_uniform hd
  obtain ⟨B,hB,cont⟩ := continuous_boundary_uniform hd
  obtain ⟨K,hK,zero⟩ := zero_mode_uniform δ hd
  refine ⟨A+K+B,by positivity,?_⟩
  intro M Δ f hm hf hu hd1 hd2
  have hm0 : 0 < M := by linarith
  have hm1 : 1 ≤ M := by linarith
  have hd0 := one_pos.trans_le hd1
  let W := sharpWindow M Δ
  obtain ⟨hW,hw,hs,-,-⟩ := sharpWindow_data hm0 hd0 hd2
  have hW2 : ContDiff ℝ 2 W := hW.of_le (by decide)
  let u := ∑ n ∈ Finset.Icc 1 ⌊4*M⌋₊, ((n.divisors.card*(n+f).divisors.card:ℕ):ℂ) * W n
  let v := ∫ x in (M/2)..(4*M), W x * (density eulerMascheroniConstant f x : ℂ)
  let u' : ℂ := ↑(sharpCount f (2*M) - sharpCount f M)
  let v' : ℂ := ↑(full eulerMascheroniConstant f (2*M) - full eulerMascheroniConstant f M)
  have du : ‖u' - u‖ ≤ A*Δ*M^δ := by
    rw [norm_sub_rev]
    unfold u'
    rw [← indicator_counts f hm0]
    exact disc f hm1 hu hd1 hd2
  have dv : ‖v - v'‖ ≤ B*Δ*M^δ := by
    have e : (∫ x in M..(2*M), (density eulerMascheroniConstant f x : ℂ)) = v' := by
      unfold v'
      rw [intervalIntegral.integral_ofReal,full_diff _ _ hm1 (by linarith)]
    rw [← e]
    exact cont (by linarith) hf hu hd0 hd2
  have he := shiftedDivisor_eq_doublePoisson (γ:=0) hf hm W hW2 hs
  have hz := zero (γ:=0) hf hm hu zero_le_one hW2 hs hw
  simp only [zero_div,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,one_mul] at he hz
  have hp : M * M^(-(1/3:ℝ)+δ) = M^(2/3:ℝ) * M^δ := by
    rw [← Real.rpow_add hm0, show (2/3:ℝ)+δ = 1+(-(1/3:ℝ)+δ) by ring,
      Real.rpow_add hm0 1, Real.rpow_one]
  have dz : ‖u - residual f M Δ - v‖ ≤ K*M^(2/3:ℝ)*M^δ := by
    change u = doublePoissonZeroSum f M 0 W + residual f M Δ at he
    rw [he,add_sub_cancel_right,mul_assoc,← hp,← mul_assoc]
    exact hz
  have id : ((discrepancy f (2*M) - discrepancy f M : ℝ) : ℂ) - residual f M Δ =
      (u'-u) + (u - residual f M Δ - v) + (v-v') := by
    unfold discrepancy u' v'
    push_cast
    ring
  rw [id]
  apply (norm_add_le ..).trans ((add_le_add (norm_add_le ..) (le_refl _)).trans _)
  refine (add_le_add (add_le_add du dz) dv).trans ?_
  calc
    _ ≤ A*(Δ+M^(2/3:ℝ))*M^δ + K*(Δ+M^(2/3:ℝ))*M^δ + B*(Δ+M^(2/3:ℝ))*M^δ := by
      gcongr <;> first | exact le_add_of_nonneg_right (by positivity) | exact le_add_of_nonneg_left (by positivity)
    _ = _ := by ring

theorem dyadic_inequality {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M Δ : ℝ} {f : ℕ}, 4 ≤ M → 1 ≤ f → (f:ℝ) ≤ M^3 →
      1 ≤ Δ → Δ ≤ M →
      |discrepancy f (2*M) - discrepancy f M| ≤
        ‖residual f M Δ‖ + C*(Δ + M^(2/3:ℝ))*M^δ := by
  obtain ⟨C,hC,H⟩ := dyadic_poisson hd
  refine ⟨C,hC,fun hm hf hu hd1 hd2 => ?_⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, add_comm]
  exact (norm_le_norm_sub_add ..).trans (add_le_add_left (H hm hf hu hd1 hd2) _)

end UniformDivisor
end
end

/-! ## Rates -/

section
/-!
The first summand of the Meurman rate will suffice for both inequalities.
-/
noncomputable section
namespace UniformDivisor
open Real

theorem size_ge {M f : ℝ} (hM : 1 ≤ M) (hf : 0 ≤ f) : M ≤ size M f := by
  unfold size
  nlinarith [mul_nonneg (by linarith : 0 ≤ M) hf]

theorem size_one {M f : ℝ} (hM : 1 ≤ M) (hf : 0 ≤ f) : 1 ≤ size M f :=
  hM.trans (size_ge hM hf)

theorem size_upper {M f : ℝ} (hM : 2 ≤ M) (hu : f ≤ M^2) : size M f ≤ M^(4:ℕ) := by
  unfold size
  calc
    _ ≤ M^2 + M * M^2 := by gcongr
    _ = M^2 * (1+M) := by ring
    _ ≤ M^2 * M^2 := by gcongr; nlinarith
    _ = M^4 := by ring

theorem one_third_le {M f : ℝ} (hM : 1 ≤ M) (hf : 0 ≤ f) :
    M ^ (2/3 : ℝ) ≤ size M f ^ (1/3 : ℝ) := by
  have m : 0 < M := by linarith
  calc
    _ = (M^2)^(1/3 : ℝ) := by rw [← Real.rpow_natCast_mul m.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (by positivity)) (by norm_num)

theorem meuRate_le_motRate {δ ε M f : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (hM : 1 ≤ M) (hf : 0 ≤ f) : meuRate δ M f ≤ motRate ε M f := by
  have m : 0 < M := by linarith
  have s := one_pos.trans_le (size_one hM hf)
  have hp : M^δ ≤ size M f ^ ε :=
    (Real.rpow_le_rpow m.le (size_ge hM hf) hδ).trans
      (Real.rpow_le_rpow_of_exponent_le (size_one hM hf) hδε)
  unfold meuRate motRate
  rw [Real.rpow_add s, Real.rpow_add s, mul_comm (f ^ (23/128 : ℝ))]
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  apply add_le_add
  · gcongr
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) (min_le_right ..)
      (by positivity) (by positivity)

theorem shift_le_sq {M f : ℝ} (hm : 1 ≤ M) {a : ℝ} (ha : a ≤ 2) (hu : f ≤ M ^ a) :
    f ≤ M ^ (2 : ℕ) := by
  simpa using hu.trans (Real.rpow_le_rpow_of_exponent_le hm ha)

end UniformDivisor
end
end

/-! ## Transfer -/

section
/-!
Uniform dyadic transfer. The parameter B is the desired error at the upper
limit X, before allowing a factor X^δ. All intervals smaller than B are
covered by a single elementary estimate.
-/

noncomputable section
namespace UniformDivisor
open Set Real Filter HeathBrown1979 DiAdditiveResearch.Arithmetic

private theorem propagate {δ A K L X B : ℝ} (F : ℝ → ℝ)
    (hd : 0 < δ) (hA : 0 < A) (hK : 0 < K) (hL : 1 ≤ L) (hX : 1 ≤ X) (hB : 1 ≤ B)
    (small : ∀ x ∈ Icc 1 X, |F x| ≤ A*x*X^δ)
    (step : ∀ M : ℝ, L ≤ M → B ≤ M → M ≤ X → |F (2*M)-F M| ≤ K*B*M^δ) :
    |F X| ≤ (2*L*A + K/((2:ℝ)^δ-1))*B*X^δ := by
  let D := K/((2:ℝ)^δ-1)
  have hX0 := one_pos.trans_le hX
  have hL0 := one_pos.trans_le hL
  have hB0 := one_pos.trans_le hB
  have hp := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hd)
  have hd0 : 0 < D := div_pos hK hp
  have heq : D*((2:ℝ)^δ-1) = K := div_mul_cancel₀ _ hp.ne'
  have ind (n : ℕ) : ∀ x : ℝ, ⌊x⌋₊ = n → x ∈ Icc 1 X →
      |F x| ≤ 2*L*A*B*X^δ + D*B*x^δ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x nx hx
      have hx0 := one_pos.trans_le hx.1
      by_cases hs : x ≤ 2*L*B
      · apply (small x hx).trans
        apply le_trans _ (le_add_of_nonneg_right (by positivity))
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hA.le)
          (Real.rpow_nonneg hX0.le _)).trans_eq (by ring)
      have hl : L ≤ x/2 := by nlinarith only [not_le.mp hs,le_mul_of_one_le_right hL0.le hB]
      have hb : B ≤ x/2 := by nlinarith only [not_le.mp hs,le_mul_of_one_le_left hB0.le hL]
      have hx' : x/2 ∈ Icc 1 X := ⟨hL.trans hl,by linarith [hx.2]⟩
      have sub : ⌊x/2⌋₊ < n := by
        rw [← nx]
        apply Nat.lt_of_succ_le
        apply Nat.le_floor
        push_cast
        linarith [Nat.floor_le (zero_le_one.trans hx'.1),hx'.1]
      have dy := step (x/2) hl hb hx'.2
      rw [show 2*(x/2) = x by ring] at dy
      have ix := ih _ sub (x/2) rfl hx'
      have eq : x^δ = (2:ℝ)^δ*(x/2)^δ := by
        rw [← Real.mul_rpow (by norm_num) (by linarith : 0 ≤ x/2)]
        congr 1
        ring
      calc
        |F x| = |(F x-F (x/2))+F (x/2)| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add dy ix
        _ = _ := by rw [eq, ← heq]; ring
  exact (ind _ X rfl ⟨hX,le_rfl⟩).trans_eq (by unfold D; ring)

theorem transfer {δ : ℝ} (hd : 0 < δ) {K L : ℝ} (hK : 0 < K) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X f : ℕ) (B : ℝ), 2 ≤ X → 1 ≤ f → (f:ℝ) ≤ (X:ℝ)^2 →
      1 ≤ B → (∀ M : ℝ, L ≤ M → B ≤ M → M ≤ X →
        |discrepancy f (2*M)-discrepancy f M| ≤ K*B*M^δ) →
      |shifted X f - mainTerm eulerMascheroniConstant X f| ≤ C*B*(X:ℝ)^δ := by
  obtain ⟨A,hA,H⟩ := discrepancy_trivial hd
  obtain ⟨D,hD,tail⟩ := full_sub_main hd
  have hp := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hd)
  have hL0 := one_pos.trans_le hL
  refine ⟨2*L*A + K/((2:ℝ)^δ-1)+D,by positivity,?_⟩
  intro X f B hX hf hu hB step
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hx0 := one_pos.trans_le hx
  have hu' : (f:ℝ) ≤ (X:ℝ)^3 := hu.trans (pow_le_pow_right₀ hx (by decide))
  have p := propagate (discrepancy f) hd hA hK hL hx hB
    (fun x h => H hx hf hu' ⟨h.1,by linarith [h.2]⟩) step
  have a : |shifted X f - full eulerMascheroniConstant f X| ≤
      (2*L*A + K/((2:ℝ)^δ-1))*B*(X:ℝ)^δ := by
    simpa only [discrepancy,sharpCount,shifted,Nat.floor_natCast] using p
  have b := tail _ X f gamma_pos.le gamma_lt.le hX hf hu
  have c := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD.le hB)
    (Real.rpow_nonneg hx0.le δ)
  exact (abs_sub_le _ _ _).trans ((add_le_add a (b.trans c)).trans_eq (by ring))

/-- The two terms from the stationary and short-argument estimates.
On the square range the second is bounded by the first. -/
def core (M f : ℝ) := size M f^(1/3:ℝ) + size M f^(1/4:ℝ)*f^(1/8:ℝ)

theorem core_ge {M f : ℝ} (hm : 1 ≤ M) (hf : 0 ≤ f) :
    M^(2/3:ℝ) ≤ core M f := by
  have hs := one_pos.trans_le (size_one hm hf)
  exact (one_third_le hm hf).trans (le_add_of_nonneg_right (by positivity))

theorem core_mono {M X f : ℝ} (hm : 1 ≤ M) (hx : M ≤ X) (hf : 0 ≤ f) :
    core M f ≤ core X f := by
  have hm0 := one_pos.trans_le hm
  have hx0 := hm0.trans_le hx
  have hs : size M f ≤ size X f := by unfold size; gcongr
  have hs0 := one_pos.trans_le (size_one hm hf)
  have hs1 := hs0.trans_le hs
  unfold core
  gcongr

theorem core_sq {M f : ℝ} (hm : 1 ≤ M) (hf : 0 ≤ f) (h : core M f ≤ M) :
    f ≤ M^2 := by
  have hm0 := one_pos.trans_le hm
  have hs := one_pos.trans_le (size_one hm hf)
  have h1 : size M f ^ (1/3:ℝ) ≤ M := by
    apply le_trans _ h
    exact le_add_of_nonneg_right (by positivity)
  have h2 := pow_le_pow_left₀ (by positivity) h1 3
  rw [← Real.rpow_mul_natCast hs.le] at h2
  norm_num at h2
  unfold size at h2
  apply le_of_mul_le_mul_left _ hm0
  linarith [sq_nonneg M]

end UniformDivisor
end
end

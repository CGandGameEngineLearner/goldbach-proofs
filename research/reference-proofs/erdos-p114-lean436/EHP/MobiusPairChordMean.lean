module

public import EHP.MobiusPairTaylor

@[expose] public section
noncomputable section

open Complex Filter Finset Metric Set MeasureTheory
open scoped ComplexConjugate ENNReal Topology BigOperators

namespace EHP

/-- Coefficients of the normalized pair, with half the norm of the sum
of the two unit points as the real parameter. -/
def chordTaylorCoefficient (x C : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x*C
  | k+2 => (((2*((k:ℝ)+1)+x)*C)*chordTaylorCoefficient x C (k+1) -
      ((k:ℝ)+x)*chordTaylorCoefficient x C k)/((k:ℝ)+2)

private theorem chord_unit_phase (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hpos : 0<‖a+b‖) :
    ∃ u : ℂ, ‖u‖=1 ∧ a+b=(‖a+b‖:ℂ)*u ∧ a*b=u^2 := by
  have hn : (‖a+b‖:ℂ)≠0 := by exact_mod_cast hpos.ne'
  have hA : a*conj a=1 := by rw [Complex.mul_conj',ha]; norm_num
  have hB : b*conj b=1 := by rw [Complex.mul_conj',hb]; norm_num
  have hsum : a*b*conj (a+b)=a+b := by
    rw [map_add]
    linear_combination b*hA + a*hB
  have hs : (‖a+b‖:ℂ)^2*(a*b)=(a+b)^2 := by
    rw [←Complex.mul_conj']
    linear_combination (a+b)*hsum
  refine ⟨(a+b)/(‖a+b‖:ℂ),?_,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self hpos.ne']
  · field_simp
  · rw [div_pow,eq_div_iff (pow_ne_zero 2 hn)]
    simpa [mul_comm] using hs

private theorem pair_coeff_eq_phase (a b u : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x C : ℝ) (hs : a+b=(2*(C:ℂ))*u) (hp : a*b=u^2) (k : ℕ) :
    PowerSeries.coeff k (analyticTaylorSeries (mobiusPairAnalytic a b x)) =
      u^k * (chordTaylorCoefficient x C k : ℂ) := by
  let G := analyticTaylorSeries (mobiusPairAnalytic a b x)
  let g := chordTaylorCoefficient x C
  have hpair (j : ℕ) :
      PowerSeries.coeff j G=u^j*(g j:ℂ) ∧
        PowerSeries.coeff (j+1) G=u^(j+1)*(g (j+1):ℂ) := by
    induction j with
    | zero =>
      obtain ⟨h₀,h₁⟩ := mobiusPairAnalytic_initial a b ha hb x
      constructor
      · simpa [G,g,chordTaylorCoefficient] using h₀
      · dsimp [G,g,chordTaylorCoefficient]
        rw [h₁,hs]
        push_cast
        ring
    | succ j ih =>
      refine ⟨ih.2,?_⟩
      have h := mobiusPairAnalytic_coeff_recurrence a b ha hb x j
      change ((j:ℂ)+2)*PowerSeries.coeff (j+2) G = _ at h
      change _=(a+b)*((j:ℂ)+1+(x:ℂ)/2)*PowerSeries.coeff (j+1) G-
        (a*b)*((j:ℂ)+x)*PowerSeries.coeff j G at h
      rw [ih.1,ih.2,hs,hp] at h
      have hn : (j:ℂ)+2≠0 := by exact_mod_cast (by omega : j+2≠0)
      change PowerSeries.coeff (j+2) G=u^(j+2)*(chordTaylorCoefficient x C (j+2):ℂ)
      rw [chordTaylorCoefficient]
      push_cast
      change PowerSeries.coeff (j+2) G = _ * ((_ * (g (j+1) : ℂ) - _ * (g j : ℂ)) / _)
      field_simp [hn] at h ⊢
      simp only [pow_succ] at h ⊢
      linear_combination h
  exact (hpair k).1

private theorem pair_mean_taylor_lower (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x : ℝ) (hx : 0≤x) (J : ℕ) :
    ENNReal.ofReal (∑ k∈range J,
      ‖PowerSeries.coeff k (analyticTaylorSeries (mobiusPairAnalytic a b x))‖^2) ≤
      ∫⁻ z, ENNReal.ofReal (mobiusPairKernel a b x z) ∂unitCircleProbability := by
  let f := mobiusPairAnalytic a b x
  let S (r : ℝ) := ∑ k∈range J, ‖PowerSeries.coeff k (analyticTaylorSeries f)‖^2*r^(2*k)
  have hrad (r : ℝ) (hr : 0<r) (hr₁ : r<1) :
      ENNReal.ofReal (r^x*S r) ≤ ∫⁻ z, ENNReal.ofReal (mobiusPairKernel a b x z)
          ∂unitCircleProbability := by
    let K := fun z : ℂ => mobiusPairKernel a b x ((r:ℂ)*z)
    have hm : Measurable K := by dsimp [K,mobiusPairKernel]; fun_prop
    have ha' := (mobiusPairAnalytic_analytic a b ha hb x).mono (closedBall_subset_ball hr₁)
    have hi : Integrable K unitCircleProbability := by
      apply integrable_unitCircleProbability_of_circleIntegrable K hm
      apply ContinuousOn.circleIntegrable zero_le_one
      have hmap : MapsTo (fun z : ℂ => (r:ℂ)*z) (sphere 0 1) (closedBall 0 r) := by
        intro z hz
        rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
          mem_sphere_zero_iff_norm.mp hz,mul_one]
      exact ((ha'.continuousOn.comp (by fun_prop) hmap).norm.pow 2).congr
        (fun z _ => (mobiusPairAnalytic_norm_sq a b x _).symm)
    have hs : ENNReal.ofReal (S r) ≤ ∫⁻ z, ENNReal.ofReal (K z) ∂unitCircleProbability := by
      rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ =>
        Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _)),
        integral_unitCircleProbability_eq_circleAverage K hm]
      apply ENNReal.ofReal_le_ofReal
      have h := analytic_circle_parseval f r hr ha'
      have hsum := h.summable.sum_le_tsum (range J) (fun k _ => by positivity)
      rw [h.tsum_eq,Real.circleAverage_eq_circleAverage_zero_one] at hsum
      simpa only [S,analyticTaylorSeries_coeff,f,add_zero,mobiusPairAnalytic_norm_sq] using hsum
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    exact (mul_le_mul' (le_refl (ENNReal.ofReal (r^x))) hs).trans
      (mobius_pair_radial_lintegral_le a b ha hb x hx r hr)
  have hc : Continuous S := by dsimp only [S]; fun_prop
  have hlim := ((ENNReal.continuous_ofReal.continuousAt.comp
    ((Real.continuousAt_rpow_const 1 x (Or.inl one_ne_zero)).mul hc.continuousAt)).tendsto).mono_left
      (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  apply le_of_tendsto (f:=fun r : ℝ => ENNReal.ofReal (r^x*S r)) (x:=(𝓝[<] (1:ℝ)))
      (by simpa [S,f,Function.comp_def] using hlim)
  filter_upwards [Ioo_mem_nhdsLT (a:=0) (b:=1) zero_lt_one] with r hr
  exact hrad r hr.1 hr.2

/-- A finite real recurrence bounds the angular mean for a specified chord.
It is valid without any assumptions on the finiteness of the boundary integral. -/
theorem mobius_pair_chord_taylor_lower (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x : ℝ) (hx : 0≤x) (J : ℕ) (hpos : 0<‖a+b‖) :
    ENNReal.ofReal (∑ k∈range J, chordTaylorCoefficient x (‖a+b‖/2) k ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal (mobiusPairKernel a b x z) ∂unitCircleProbability := by
  obtain ⟨u,hu,hs,hp⟩ := chord_unit_phase a b ha hb hpos
  have he : a+b=(2*((‖a+b‖/2:ℝ):ℂ))*u := by push_cast; convert hs using 1; ring
  apply le_trans _ (pair_mean_taylor_lower a b ha hb x hx J)
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  apply sum_congr rfl
  intro k _
  rw [pair_coeff_eq_phase a b u ha hb x _ he hp k,norm_mul,norm_pow,hu,one_pow,
    one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end EHP

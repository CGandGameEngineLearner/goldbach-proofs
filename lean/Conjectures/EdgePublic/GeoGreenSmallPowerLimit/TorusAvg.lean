import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PeakNet

noncomputable section
namespace GLim.Tri
open MeasureTheory UnitAddTorus Set
open scoped Real ComplexConjugate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


variable {n : (Fin 2 → ℤ)} {W : (UnitAddTorus (Fin 2)) → ℝ} {q : ℝ → (UnitAddTorus (Fin 2))}

lemma char_add (n : (Fin 2 → ℤ)) (x y : (UnitAddTorus (Fin 2))) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add,Circle.coe_mul, Finset.prod_mul_distrib]

lemma char_mean (hn : n ≠ 0) : (∫ x, mFourier (-n) x) = 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2)) n 0
  simp only [ContinuousMap.inner_toLp, ← mFourier_neg, ← mFourier_add, zero_add,
    ite_eq_right hn] at h
  exact h

lemma char_norm (n : (Fin 2 → ℤ)) (x : (UnitAddTorus (Fin 2))) : ‖mFourier n x‖ = 1 := by
  simp only [mFourier,fourier_apply,ContinuousMap.coe_mk,norm_prod,Circle.norm_coe,
    Finset.prod_const_one]

lemma shift_coeff (W : (UnitAddTorus (Fin 2)) → ℝ) (n : (Fin 2 → ℤ)) (y : (UnitAddTorus (Fin 2))) :
    (∫ x, mFourier (-n) x * (W (x+y) : ℂ)) =
      mFourier n y * mFourierCoeff (fun x => (W x : ℂ)) n := by
  simp only [mFourierCoeff,smul_eq_mul]
  conv_rhs =>
    rw [← integral_add_right_eq_self (μ := volume) (fun x => mFourier (-n) x * (W x : ℂ)) y,
      ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h : mFourier n y * mFourier (-n) y = 1 := by
    rw [← mFourier_add,add_neg_cancel,mFourier_zero,ContinuousMap.one_apply]
  dsimp only
  rw [char_add]
  linear_combination -mFourier (-n) x * (W (x+y) : ℂ) * h

private lemma tor_int {G : Type} [NormedAddCommGroup G] {f : (UnitAddTorus (Fin 2)) → G}
    (h : Continuous f) : Integrable f :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def avgW (q : ℝ → (UnitAddTorus (Fin 2))) (W : (UnitAddTorus (Fin 2)) → ℝ) (x : (UnitAddTorus (Fin 2))) := ∫ t, W (x + q t) ∂ν

private lemma avg_prod (hw : Continuous W) (hq : Continuous q) :
    Integrable (fun p : (UnitAddTorus (Fin 2)) × ℝ => W (p.1 + q p.2)) (volume.prod ν) := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  refine (integrable_const M).mono' (by fun_prop) (.of_forall fun p => hM _ (mem_univ _))

lemma avg_mean (hw : Continuous W) (hq : Continuous q) :
    (∫ x, avgW q W x) = ∫ x, W x := by
  unfold avgW
  rw [integral_integral_swap (f := fun x t => W (x + q t)) (avg_prod hw hq)]
  simp_rw [integral_add_right_eq_self W]
  simp

lemma avg_coeff (hw : Continuous W) (hq : Continuous q) (n : (Fin 2 → ℤ)) :
    (∫ x, mFourier (-n) x * (avgW q W x : ℂ)) =
      (∫ t, mFourier n (q t) ∂ν) * mFourierCoeff (fun x => (W x : ℂ)) n := by
  have hi : Integrable (fun p : (UnitAddTorus (Fin 2)) × ℝ => mFourier (-n) p.1 * (W (p.1 + q p.2) : ℂ))
      (volume.prod ν) := by
    apply (avg_prod hw hq).norm.mono' (by fun_prop)
    filter_upwards with p
    rw [norm_mul,char_norm,one_mul,Complex.norm_real]
  unfold avgW
  have e (x : (UnitAddTorus (Fin 2))) : mFourier (-n) x * ((∫ t, W (x + q t) ∂ν : ℝ) : ℂ) =
      ∫ t, mFourier (-n) x * (W (x + q t) : ℂ) ∂ν := by
    rw [integral_const_mul,integral_complex_ofReal]
  simp_rw [e]
  rw [integral_integral_swap (f := fun x t => mFourier (-n) x * (W (x + q t) : ℂ)) hi]
  simp_rw [shift_coeff,integral_mul_const]

theorem submean_coeff (hw : Continuous W) (hq : Continuous q) (hn : n ≠ 0)
    {e : ℝ} (h : ∀ x, W x ≤ avgW q W x + e) :
    (1 - (∫ t, mFourier n (q t) ∂ν).re) * ‖mFourierCoeff (fun x => (W x : ℂ)) n‖ ≤ e := by
  let R := fun x => avgW q W x - W x + e
  let χ := fun x => mFourier (-n) x
  have hχ : Continuous χ := (mFourier (-n)).continuous
  have ha : Integrable (avgW q W) := (avg_prod hw hq).integral_prod_left
  have hr : Integrable R := (ha.sub (tor_int hw)).add (integrable_const e)
  have he : (∫ x, R x) = e := by
    unfold R
    rw [integral_add (ha.sub' (tor_int hw)) (integrable_const _),integral_sub ha (tor_int hw),
      avg_mean hw hq]
    simp
  have h₀ : (∫ x, χ x * (R x:ℂ)) =
      ((∫ t, mFourier n (q t) ∂ν) - 1) * mFourierCoeff (fun x => (W x : ℂ)) n := by
    have hi : Integrable (fun x => χ x * (avgW q W x : ℂ)) := by
      apply ha.norm.mono' (hχ.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable ha.aestronglyMeasurable))
      filter_upwards with x
      rw [Pi.mul_apply,norm_mul,show ‖χ x‖ = 1 from char_norm _ _,one_mul,Complex.norm_real]
    have hj : Integrable (fun x => χ x * (W x : ℂ)) :=
      tor_int (hχ.mul (Complex.continuous_ofReal.comp hw))
    have hk : Integrable (fun x => χ x * (e : ℂ)) := (tor_int hχ).mul_const _
    simp only [R,Complex.ofReal_add,Complex.ofReal_sub,mul_add,mul_sub]
    rw [integral_add (hi.sub' hj) hk, integral_sub hi hj,integral_mul_const]
    unfold χ
    rw [avg_coeff hw hq,char_mean hn,zero_mul,add_zero,sub_mul,one_mul]
    rfl
  have hb : ‖∫ x, χ x * (R x:ℂ)‖ ≤ ∫ x, R x := by
    apply norm_integral_le_of_norm_le hr
    filter_upwards with x
    rw [norm_mul,show ‖χ x‖ = 1 from char_norm _ _,one_mul,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ R x by unfold R; linarith [h x])]
  rw [he,h₀,norm_mul] at hb
  apply le_trans _ hb
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← norm_neg, neg_sub]
  simpa only [Complex.sub_re,Complex.one_re] using
    Complex.re_le_norm (1 - ∫ t, mFourier n (q t) ∂ν)

end GLim.Tri
end

import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllFormSmooth

noncomputable section
namespace GSQ
open MeasureTheory Set
open scoped ContDiff

lemma ellPair_meas (η : ℂ) (W T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    Measurable (Function.uncurry (ellPair η W T f)) := by
  let F := fun (x : ℂ × ℂ) (z : ℂ) =>
    f (ellA η z/T) * ellBoth η W (ellA η z) x.1 x.2
  let G := fun (x : ℂ × ℂ) (z : ℂ) =>
    f (ellA η z/T) * ellCrossTerm η W x.1 x.2 (ellA η z)
  have := (ellA η).continuous_of_finiteDimensional
  have := (ellB η).continuous_of_finiteDimensional
  have := (ellU η).continuous_of_finiteDimensional
  have h1 : Measurable F.uncurry := by
    unfold F Function.uncurry ellBoth ellWeight
    have := ellG_continuous
    fun_prop
  have h2 : Measurable G.uncurry := by
    unfold G Function.uncurry ellCrossTerm ellOnly ellX ellRot ellWeight
    have := ellG_continuous
    fun_prop
  have h3 : Measurable (fun x : ℂ × ℂ => ellL η (x.2-x.1)) := by
    unfold ellL
    fun_prop
  have h4 : Measurable (fun x => ∫ z, F x z) :=
    h1.stronglyMeasurable.integral_prod_right.measurable
  have h5 : Measurable (fun x => ∫ z, G x z) :=
    h2.stronglyMeasurable.integral_prod_right.measurable
  exact ((measurable_const.mul h4).mul h3).add (measurable_const.mul (measurable_const.mul h5))

lemma ellAvg_bound {η : ℂ} {W T K : ℝ} {f H : ℂ → ℝ}
    (hi : Integrable (fun z => f (ellA η z / T)))
    (hk : ∀ y, |H y| ≤ K) :
    |ellAvg η W T f H| ≤ (W^2)⁻¹ * ((∫ z, |f (ellA η z / T)|) * K) := by
  rw [ellAvg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (W^2)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.norm_eq_abs, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.abs.mul_const _)
  filter_upwards with z
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hk _) (abs_nonneg _)

lemma ellPair_bound {η : ℂ} {W T : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (hT : 0 < T) {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ M : ℝ, ∀ p q, |ellPair η W T f p q| ≤ M := by
  obtain ⟨K,hK,hh⟩ := ellOnly_lipschitz
  have hi := ellCenter_int he hT hf hs
  let V := ∫ z : ℂ, |f (ellA η z / T)|
  refine ⟨(W^2)⁻¹ * (V * 1) + 2 * ((W^2)⁻¹ * (V * (4*K))), ?_⟩
  intro p q
  have hb (y : ℂ) : |ellBoth η W y p q| ≤ 1 := by
    have h1 : 0 ≤ ellBoth η W y p q :=
      le_min (ellWeight_mem _ _ _ _).1 (ellWeight_mem _ _ _ _).1
    rw [abs_of_nonneg h1]
    exact (min_le_left _ _).trans (ellWeight_mem _ _ _ _).2
  have hx (y : ℂ) : |ellCrossTerm η W p q y| ≤ 4*K := by
    have hl : 0 ≤ ellOnly η W y p q := le_max_right _ _
    rw [ellCrossTerm, abs_mul, abs_of_nonneg hl]
    exact ellOnly_abs_bound hK he hW (hh he hW) y p q
  rw [ellPair]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (ellL_bound he _)).trans
    (ellAvg_bound hi hb)) (mul_le_mul_of_nonneg_left (ellAvg_bound hi hx) (by norm_num))

end GSQ

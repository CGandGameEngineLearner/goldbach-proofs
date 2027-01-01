import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Poisson

noncomputable section
namespace GLim.Tri

open MeasureTheory UnitAddTorus Filter Topology Set
open scoped Real ENNReal

scoped instance torusMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
scoped instance torusHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
scoped instance torusProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


private def freq : (Fin 2 → ℤ) ≃ ℤ × ℤ where
  toFun n := (n 0,n 1)
  invFun p := ![p.1,p.2]
  left_inv n := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma integral_ct {W : (UnitAddTorus (Fin 2)) → ℝ} (hc : Continuous W) : Integrable W :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma parseval_torus (W : (UnitAddTorus (Fin 2)) → ℝ) (hc : Continuous W) :
    HasSum (fun n => ‖mFourierCoeff (fun x => (W x : ℂ)) n‖^2) (∫ x, W x^2) := by
  let F : C((UnitAddTorus (Fin 2)),ℂ) := ⟨fun x => W x,Complex.continuous_ofReal.comp hc⟩
  have hp := hasSum_sq_mFourierCoeff (ContinuousMap.toLp 2 volume ℂ F)
  simp only [mFourierCoeff_toLp] at hp
  have he : (∫ x, ‖ContinuousMap.toLp 2 volume ℂ F x‖^2) = ∫ x, W x^2 := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume F] with x hx
    rw [hx]
    change ‖(W x:ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [he] at hp
  exact hp

private lemma variance_eq (W : (UnitAddTorus (Fin 2)) → ℝ) (hc : Continuous W) :
    (∫ x, (W x - ∫ y, W y)^2) = (∫ x, W x^2) - (∫ x, W x)^2 := by
  let m := ∫ x, W x
  have h₂ : Integrable (fun x => W x^2) := integral_ct (hc.pow 2)
  have hm := (integral_ct hc).mul_const (2*m)
  have he (x : (UnitAddTorus (Fin 2))) : (W x-m)^2 = W x^2-W x*(2*m)+m^2 := by ring
  change (∫ x, (W x-m)^2) = _
  simp_rw [he]
  rw [integral_add (h₂.sub' hm) (integrable_const _),integral_sub h₂ hm,
    integral_mul_const,integral_const,probReal_univ,one_smul]
  unfold m
  ring

private lemma zero_coeff (W : (UnitAddTorus (Fin 2)) → ℝ) :
    ‖mFourierCoeff (fun x => (W x:ℂ)) 0‖^2 = (∫ x, W x)^2 := by
  simp only [mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul]
  have he : (∫ t, (W t:ℂ)) = Complex.ofReal (∫ t, W t) :=
    Complex.ofRealLI.integral_comp_comm (μ := volume) W
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem coeff_variance (W : (UnitAddTorus (Fin 2)) → ℝ) (hc : Continuous W)
    (hb : ∀ n : Fin 2 → ℤ, n ≠ 0 →
      ‖mFourierCoeff (fun x => (W x : ℂ)) n‖ ≤ 1/(2*π*b*‖dual (n 0, n 1)‖^2)) :
    (∫ x, (W x - ∫ y, W y)^2) ≤ D := by
  have hd₀ : HasSum (fun p => PS.coeff p / (4*π^2)) D :=
    D_summable.hasSum.div_const (4*π^2)
  have hd : HasSum (fun n => PS.coeff (freq n) / (4*π^2)) D :=
    freq.hasSum_iff.mpr hd₀
  have hm := hasSum_ite_eq (0 : Fin 2 → ℤ) ((∫ x, W x)^2)
  rw [variance_eq W hc,sub_le_iff_le_add]
  refine hasSum_le (fun n => ?_) (parseval_torus W hc) (hd.add hm)
  by_cases h : n = 0
  · rw [h,zero_coeff,ite_eq_left rfl]
    exact le_add_of_nonneg_left (by unfold PS.coeff; split <;> positivity)
  have hn : freq n ≠ (0,0) := fun e => h (freq.injective (show freq n = freq 0 from e))
  rw [ite_eq_right h,add_zero,PS.coeff,ite_eq_right hn]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hb n h) 2).trans_eq ?_
  change (1/(2*π*b*‖dual (freq n)‖^2))^2 = _
  ring

private def cut (V : (UnitAddTorus (Fin 2)) → ℝ) (j : ℕ) (x : (UnitAddTorus (Fin 2))) :=
  Real.log (max (Real.exp (-(j:ℝ))) (V x))
private def mean (V : (UnitAddTorus (Fin 2)) → ℝ) (j : ℕ) := ∫ x, cut V j x

variable {V : (UnitAddTorus (Fin 2)) → ℝ}

private lemma cut_ct (hc : Continuous V) (j : ℕ) : Continuous (cut V j) :=
  (continuous_const.max hc).log (fun _ => (lt_max_of_lt_left (Real.exp_pos _)).ne')

private lemma cut_bound (hc : Continuous V)
    (hb : ∀ j, (∫ x, (cut V j x - mean V j)^2) ≤ D)
    {s : Set (UnitAddTorus (Fin 2))} (hs : MeasurableSet s) (hp : 0 < volume.real s) (j : ℕ)
    (t : ℝ) (ht : ∀ x ∈ s, t ≤ |cut V j x - mean V j|) :
    t ≤ 1 + D / volume.real s := by
  rcases le_total t 0 with h|h
  · exact h.trans (by have := D_pos; positivity)
  have hi : Integrable (fun x => (cut V j x - mean V j)^2) :=
    integral_ct (((cut_ct hc j).sub continuous_const).pow 2)
  have hb' : (∫ _x in s, t^2) ≤ ∫ x in s, (cut V j x - mean V j)^2 := by
    refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hs
      (fun x hx => ?_)
    exact (pow_le_pow_left₀ h (ht x hx) 2).trans_eq (sq_abs _)
  rw [setIntegral_const,smul_eq_mul] at hb'
  have hu := hb'.trans ((setIntegral_le_integral hi (.of_forall fun x => sq_nonneg _)).trans (hb j))
  have hu' : t^2 ≤ D / volume.real s := (le_div_iff₀ hp).mpr (by rwa [mul_comm])
  nlinarith [sq_nonneg (t-1/2)]

private lemma mean_limit (hc : Continuous V) (hp : ∃ x, 0 < V x)
    (hb : ∀ j, (∫ x, (cut V j x - mean V j)^2) ≤ D) :
    ∃ c : ℝ, Tendsto (mean V) atTop (𝓝 c) ∧ ∀ j, c ≤ mean V j := by
  obtain ⟨x,hx⟩ := hp
  let a := V x / 2
  have ha : 0 < a := by unfold a; positivity
  let s := {y | a < V y}
  have hs : IsOpen s := isOpen_lt continuous_const hc
  have hm : 0 < volume.real s :=
    ENNReal.toReal_pos (hs.measure_pos volume ⟨x,by change a < V x; unfold a; linarith⟩).ne'
      (measure_ne_top _ _)
  have hbb : BddBelow (Set.range (mean V)) := by
    refine ⟨Real.log a - (1+D/volume.real s),?_⟩
    rintro _ ⟨j,rfl⟩
    have h := cut_bound hc hb hs.measurableSet hm j (Real.log a - mean V j) (fun y hy =>
      (sub_le_sub_right (Real.log_le_log ha
        (show a ≤ max (Real.exp (-(j:ℝ))) (V y) from (le_of_lt hy).trans (le_max_right _ _)))
        (mean V j)).trans (le_abs_self _))
    linarith
  have hm' : Antitone (mean V) := by
    intro i j hij
    apply integral_mono (integral_ct (cut_ct hc j)) (integral_ct (cut_ct hc i))
    intro y
    exact Real.log_le_log (lt_max_of_lt_left (Real.exp_pos _)) (max_le_max
      (Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hij))) le_rfl)
  exact ⟨_, tendsto_atTop_ciInf hm' hbb,fun j => ciInf_le hbb j⟩

private lemma ae_positive (hc : Continuous V) (hn : ∀ x, 0 ≤ V x)
    (hb : ∀ j, (∫ x, (cut V j x - mean V j)^2) ≤ D) {c : ℝ} (h : ∀ j, c ≤ mean V j) :
    ∀ᵐ x, 0 < V x := by
  rw [ae_iff]
  let s := {x | ¬ 0 < V x}
  have hs : MeasurableSet s := (show IsOpen {x | 0 < V x} from
    isOpen_lt continuous_const hc).measurableSet.compl
  change volume s = 0
  by_contra hh
  have hm : 0 < volume.real s := ENNReal.toReal_pos hh (measure_ne_top _ _)
  obtain ⟨j,hj⟩ := exists_nat_gt (1 + D/volume.real s - c)
  have ht := cut_bound hc hb hs hm j (c + j) (fun x hx => by
    have he : V x = 0 := le_antisymm (le_of_not_gt hx) (hn x)
    rw [cut,he,max_eq_left (Real.exp_pos _).le,Real.log_exp]
    linarith only [h j,neg_le_abs (-(j:ℝ) - mean V j)])
  linarith

private lemma fatou_sq {f : (UnitAddTorus (Fin 2)) → ℝ} {g : ℕ → (UnitAddTorus (Fin 2)) → ℝ} (hf : Measurable f)
    (hg : ∀ j, Continuous (g j)) (h : ∀ᵐ x, Tendsto (fun j => g j x) atTop (𝓝 (f x)))
    (hb : ∀ j, (∫ x, g j x ^ 2) ≤ D) :
    Integrable (fun x => f x^2) ∧ (∫ x, f x^2) ≤ D := by
  let G (j : ℕ) (x : (UnitAddTorus (Fin 2))) := ENNReal.ofReal (g j x^2)
  have hm (j : ℕ) : Measurable (G j) := ((hg j).pow 2).measurable.ennreal_ofReal
  have he : (fun x => ENNReal.ofReal (f x^2)) =ᵐ[volume]
      (fun x => liminf (fun j => G j x) atTop) := by
    filter_upwards [h] with x hx
    exact (ENNReal.tendsto_ofReal (hx.pow 2)).liminf_eq.symm
  have hu : (∫⁻ x, ENNReal.ofReal (f x^2)) ≤ ENNReal.ofReal D := by
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le'
      (Eventually.frequently (.of_forall fun j => ?_)))
    unfold G
    have hi : Integrable (fun x => g j x^2) := integral_ct ((hg j).pow 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb j)
  have hn : 0 ≤ᵐ[volume] fun x => f x^2 := .of_forall fun x => sq_nonneg _
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (hf.pow_const 2).aestronglyMeasurable hn).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu)
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hu
  exact (ENNReal.ofReal_le_ofReal_iff D_pos.le).mp hu

theorem log_moment (V : (UnitAddTorus (Fin 2)) → ℝ) (hc : Continuous V) (hn : ∀ x, 0 ≤ V x)
    (hp : ∃ x, 0 < V x)
    (hb : ∀ r : ℝ, 0 < r →
      (∫ x, (Real.log (max r (V x)) - ∫ y, Real.log (max r (V y)))^2) ≤ D) :
    ∃ c : ℝ, (∀ᵐ x, 0 < V x) ∧ Integrable (fun x => (Real.log (V x)-c)^2) ∧
      (∫ x, (Real.log (V x)-c)^2) ≤ D := by
  have hb' (j : ℕ) : (∫ x, (cut V j x - mean V j)^2) ≤ D := hb _ (Real.exp_pos _)
  obtain ⟨c,ht,hc'⟩ := mean_limit hc hp hb'
  have ha := ae_positive hc hn hb' hc'
  refine ⟨c,ha,fatou_sq (g := fun j x => cut V j x - mean V j)
    (hc.measurable.log.sub measurable_const) (fun j => (cut_ct hc j).sub continuous_const) ?_ hb'⟩
  filter_upwards [ha] with x hx
  refine Tendsto.sub ?_ ht
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.eventually (ge_mem_nhds hx)] with j hj
  change Real.exp (-(j:ℝ)) ≤ V x at hj
  rw [cut,max_eq_right hj]

end GLim.Tri
end

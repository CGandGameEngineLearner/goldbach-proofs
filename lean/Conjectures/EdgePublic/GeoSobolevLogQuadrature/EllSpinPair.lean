import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSpinBound
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.RadialTrace

noncomputable section
namespace GSQ
open MeasureTheory Filter

theorem PairOK.of_bounded_measurable {R : ℝ} (hR : 0 < R) {K : ℂ → ℂ → ℝ}
    (hk : Measurable K.uncurry) {M : ℝ} (hb : ∀ p q, |K p q| ≤ M) : PairOK R K := by
  have hi := Green.rho_int hR
  constructor
  · intro p
    exact hi.bdd_mul (f := K p)
      (hk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun q => (Real.norm_eq_abs _).le.trans (hb p q))
  · intro q
    exact hi.bdd_mul (f := fun p => K p q)
      (hk.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (hb p q))
  · have hh := (hi.mul_prod hi).bdd_mul hk.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (hb z.1 z.2))
    simpa only [Function.uncurry,mul_assoc,mul_comm (rho R _) (rho R _)] using hh

def spinCut (ξ : ℂ) (W T : ℝ) (f : ℂ → ℝ) (p q : ℂ) : ℝ :=
  f (p/T) * window W (q-p) * spin ξ (q-p)

theorem spinCut_ok {R : ℝ} (hR : 0 < R) (ξ : ℂ) (W T : ℝ) {f : ℂ → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ z, |f z| ≤ M) : PairOK R (spinCut ξ W T f) := by
  refine PairOK.of_bounded_measurable hR ?_ (M:=M*‖ξ‖) ?_
  · have hd : Measurable (fun z : ℂ × ℂ => z.2 - z.1) := measurable_snd.sub measurable_fst
    have hm : Measurable (fun z : ℂ × ℂ => f (z.1/T)) :=
      hf.comp (measurable_fst.div_const (T:ℂ))
    have hw : Measurable (fun z : ℂ × ℂ => window W (z.2-z.1)) :=
      (smooth_window W).continuous.measurable.comp hd
    have he : Measurable (fun z : ℂ × ℂ => spin ξ (z.2-z.1)) :=
      by unfold spin; fun_prop
    exact (hm.mul hw).mul he
  · intro p q
    rw [spinCut,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ window W (q-p) from bump_nonneg _)]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (show window W (q-p) ≤ 1 from bump_le_one _)).trans (hb _))
      (spin_bound _ _) (abs_nonneg _) ((abs_nonneg _).trans (hb 0))

lemma spinCut_diag (ξ : ℂ) (W T : ℝ) (f : ℂ → ℝ) (p : ℂ) : spinCut ξ W T f p p = 0 :=
  by simp [spinCut,spin_zero]

def spinCoef (R T : ℝ) (z : ℂ) : ℂ :=
  ((deriv (profile R T) (‖z‖^2) : ℝ) : ℂ) * z^2

lemma spinV_split (R W : ℝ) {T : ℝ} (hT : 0 < T) (p q : ℂ) :
    window W (q-p) * spinV R T p q =
      spinCut 1 W T (fun z => (spinCoef R T z).re) p q +
      spinCut Complex.I W T (fun z => (spinCoef R T z).im) p q := by
  have he : spinCoef R T (p/T) =
      ((deriv (profile R T) (rad T p) / T^2 : ℝ) : ℂ) * p^2 := by
    rw [spinCoef,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,div_pow,
      rad,Complex.ofReal_div,Complex.ofReal_pow,div_pow]
    ring
  rw [spinV,← spin_left_scale,← neg_sub q p,spin_even,← he,spin_linear]
  simp only [spinCut]
  ring

end GSQ

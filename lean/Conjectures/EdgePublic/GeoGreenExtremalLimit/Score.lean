import Conjectures.EdgePublic.GeoGreenExtremalLimit.Projection

noncomputable section
namespace GLim
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n m : ℕ} {p : ℝ} {x : Fin n → Y}

def pay (p r t : ℝ) := if p = 0 then r else t^p

lemma pay_c (hp : 0 ≤ p) (r : ℝ) : Continuous (pay p r) := by
  change Continuous (fun t => pay p r t)
  unfold pay
  split
  · exact continuous_const
  · exact continuous_id.rpow_const (fun _ => Or.inr hp)

lemma trial (hp : 0 ≤ p) {S : Y → ℂ} (hs : Chart n S) (hb : BddM S)
    (ha : ∀ᵐ y ∂μ, 0 < ‖S y‖) {r : ℝ} {f : Y → ℝ} (hi : Integrable (fun y => pay p r (f y)) μ)
    (hu : ∀ y, ‖S y‖ ≤ f y) (hr : ∀ y, f y ≤ r) :
    val p n + coeff p n * (∫ y, Real.log ‖S y‖ ∂μ) ≤ ∫ y, pay p r (f y) ∂μ := by
  rcases hp.eq_or_lt with h|h
  · subst p
    simpa [pay] using variation_zero hs ha (r := r) (fun y => (hu y).trans (hr y))
  obtain ⟨x,he,hx⟩ := attained hp n
  have hm : Min p x := by simpa [Min,fee,h.ne'] using hx
  rw [coeff,← he,fee,ite_eq_right h.ne',ite_eq_right h.ne']
  apply (variation h hm hs ha).trans
  apply integral_mono (cost_int h hb) hi
  intro y
  change ‖S y‖ ^ p ≤ pay p r (f y)
  rw [pay,ite_eq_right h.ne']
  exact Real.rpow_le_rpow (norm_nonneg _) (hu _) hp

lemma margin (hp : 0 ≤ p) {M ε : ℝ} (_hM : 1 ≤ M) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ t l : ℝ, 0 ≤ t → t ≤ M → 0 ≤ l → l ≤ d →
      (t+l)^p ≤ t^p + ε := by
  have h : Continuous (fun t : ℝ => t ^ p) :=
    continuous_id.rpow_const (fun _ => Or.inr hp)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0:ℝ) (M+1)) h.continuousOn)
    ε he
  refine ⟨min 1 (δ/2),by positivity,fun t l ht ht' hl hl' => ?_⟩
  have h₁ := (le_min_iff.mp hl').1
  have h₂ := (le_min_iff.mp hl').2
  have hw := hu (t+l) (show t+l ∈ Icc (0:ℝ) (M+1) from ⟨by linarith,by linarith⟩)
    t (show t ∈ Icc (0:ℝ) (M+1) from ⟨ht,by linarith⟩)
    (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg hl]; linarith)
  rw [Real.dist_eq] at hw
  linarith [(abs_lt.mp hw).2]


def tlog (b t : ℝ) := Real.log (max t b)
def score (p : ℝ) (n : ℕ) (r l b : ℝ) (x : Fin m → Y) (y : Y) :=
  pay p r (F x y + l) - coeff p n * tlog b (F x y)

lemma tlog_c {b : ℝ} (hb : 0 < b) : Continuous (tlog b) :=
  (continuous_id.max continuous_const).log (fun _ => (lt_max_of_lt_right hb).ne')

lemma score_c (hp : 0 ≤ p) (n : ℕ) (r l : ℝ) {b : ℝ} (hb : 0 < b) (x : Fin m → Y) :
    Continuous (score p n r l b x) :=
  ((pay_c hp r).comp ((Fc x).add continuous_const)).sub
    (continuous_const.mul ((tlog_c hb).comp (Fc x)))

lemma score_int (hp : 0 ≤ p) (n : ℕ) {l b ε : ℝ} (hb : 0 < b)
    (hl : l ≤ ε) (hu : ∀ y, (F x y + l)^p ≤ F x y ^ p + ε) :
    (∫ y, score p n (topF x + l) l b x y ∂μ) ≤ fee p x + ε := by
  have hi := ci ((tlog_c hb).comp (Fc x))
  have hlog : 0 ≤ ∫ y, tlog b (F x y) ∂μ := by
    rw [← log_F_mean x]
    exact integral_mono_ae (log_F_int x) hi ((Fae x).mono fun y hy =>
      Real.log_le_log hy (le_max_left _ _))
  have hpay : Integrable (fun y => pay p (topF x + l) (F x y + l)) μ :=
    ci ((pay_c hp _).comp ((Fc x).add continuous_const))
  unfold score
  rw [integral_sub hpay ((show Integrable (fun y => tlog b (F x y)) μ from hi).const_mul _),
    integral_const_mul]
  apply (sub_le_self _ (mul_nonneg (coeff_nn hp n) hlog)).trans
  rcases hp.eq_or_lt with h|h
  · subst p
    simpa [pay,fee] using hl
  have h₁ : (∫ y, pay p (topF x + l) (F x y + l) ∂μ) ≤
      ∫ y, F x y ^ p + ε ∂μ := by
    refine integral_mono hpay ((ci (Fpc h x)).add (integrable_const ε)) fun y => ?_
    simpa [pay,h.ne'] using hu y
  rw [integral_add (ci (Fpc h x)) (integrable_const _)] at h₁
  simpa [fee,B,h.ne'] using h₁

lemma log_guard {b t g η δ M : ℝ} (hb : 0 < b) (he : 0 < η) (hd : 2*δ ≤ b*η)
    (ht : t ≤ M) (hb' : b ≤ M) (P : Prop) [Decidable P] (hh : P → t ≤ g+2*δ) :
    tlog b t - (η + if P then 0 else M - Real.log b) ≤ tlog b g := by
  have hg : 0 < max g b := lt_max_of_lt_right hb
  have ht' : 0 < max t b := lt_max_of_lt_right hb
  unfold tlog
  split
  next h =>
    have hm : max t b ≤ max g b * Real.exp η := by
      have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) hg.le
      have h₂ := mul_le_mul_of_nonneg_right (le_max_right g b) he.le
      exact max_le (by linarith [le_max_left g b,hh h]) (by linarith [le_max_right g b,mul_nonneg hb.le he.le])
    have h₃ := Real.log_le_log ht' hm
    rw [Real.log_mul hg.ne' (Real.exp_pos _).ne',Real.log_exp] at h₃
    linarith
  next =>
    linarith [Real.log_le_log hb (le_max_right g b),Real.log_le_sub_one_of_pos ht',
      max_le ht hb']

end GLim
end

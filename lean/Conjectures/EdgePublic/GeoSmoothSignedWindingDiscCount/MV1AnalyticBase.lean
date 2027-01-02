import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Sobolev

open MeasureTheory Filter Topology Real
open scoped ContDiff

namespace GeoMV1

open GeoFreeBdy

/-- `L²` norm on a set in `ℂ`. -/
noncomputable def l2Norm (S : Set ℂ) (f : ℂ → ℝ) : ℝ :=
  Real.sqrt (∫ z in S, f z ^ 2)

lemma l2Norm_nonneg (S : Set ℂ) (f : ℂ → ℝ) : 0 ≤ l2Norm S f := Real.sqrt_nonneg _

lemma l2Norm_sq {S : Set ℂ} (hS : MeasurableSet S) (f : ℂ → ℝ) :
    l2Norm S f ^ 2 = ∫ z in S, f z ^ 2 :=
  Real.sq_sqrt (setIntegral_nonneg hS fun _ _ => sq_nonneg _)

lemma l2Norm_sq_ball {z₀ : ℂ} {R : ℝ} (f : ℂ → ℝ) :
    l2Norm (Metric.ball z₀ R) f ^ 2 = ∫ z in Metric.ball z₀ R, f z ^ 2 :=
  Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)

lemma l2Norm_mono_set {z₀ : ℂ} {r R : ℝ} (h : r ≤ R) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    l2Norm (Metric.ball z₀ r) f ≤ l2Norm (Metric.ball z₀ R) f := by
  apply Real.sqrt_le_sqrt
  exact setIntegral_mono_set
    (((cont_of_sm hf).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z₀ R)
      |>.mono_set Metric.ball_subset_closedBall)
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => Metric.ball_subset_ball h hx)

lemma l2Norm_add_le {z₀ : ℂ} {R : ℝ} {f g : ℂ → ℝ}
    (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) :
    l2Norm (Metric.ball z₀ R) (fun z => f z + g z) ≤
      l2Norm (Metric.ball z₀ R) f + l2Norm (Metric.ball z₀ R) g := by
  have hi : ∀ φ : ℂ → ℝ, ContDiff ℝ sm φ → IntegrableOn φ (Metric.ball z₀ R) := fun φ hφ =>
    ((cont_of_sm hφ).continuousOn.integrableOn_compact (isCompact_closedBall z₀ R))
      |>.mono_set Metric.ball_subset_closedBall
  have h1 := hi _ (hf.pow 2)
  have h2 := hi _ (hg.pow 2)
  have h12 := hi _ (hf.mul hg)
  have hzero_of_l2 : ∀ φ : ℂ → ℝ, ContDiff ℝ sm φ → l2Norm (Metric.ball z₀ R) φ = 0 →
      ∀ z ∈ Metric.ball z₀ R, φ z = 0 := fun φ hφ h0 z hz => by
    by_contra hne
    have hpos : 0 < φ z ^ 2 := sq_pos_of_ne_zero hne
    have hopen : IsOpen ({w : ℂ | φ z ^ 2 / 2 < φ w ^ 2} ∩ Metric.ball z₀ R) :=
      (isOpen_lt continuous_const ((cont_of_sm hφ).pow 2)).inter Metric.isOpen_ball
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen z ⟨half_lt_self hpos, hz⟩
    have hle : (φ z ^ 2 / 2) * (volume (Metric.ball z δ)).toReal ≤
        ∫ w in Metric.ball z₀ R, φ w ^ 2 := by
      calc (φ z ^ 2 / 2) * (volume (Metric.ball z δ)).toReal
          = ∫ _ in Metric.ball z δ, (φ z ^ 2 / 2) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
        _ ≤ ∫ w in Metric.ball z δ, φ w ^ 2 :=
            setIntegral_mono_on
              (integrableOn_const (by
                rw [Complex.volume_ball]
                exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top))
              ((hi _ (hφ.pow 2)).mono_set fun w hw => (hδ_sub hw).2)
              measurableSet_ball fun w hw => (hδ_sub hw).1.le
        _ ≤ ∫ w in Metric.ball z₀ R, φ w ^ 2 :=
            setIntegral_mono_set (hi _ (hφ.pow 2)) (Eventually.of_forall fun _ => sq_nonneg _)
              (Filter.Eventually.of_forall fun w hw => (hδ_sub hw).2)
    have hvol : 0 < (volume (Metric.ball z δ)).toReal := by
      rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal hδ_pos.le, ENNReal.coe_toReal]
      have : (0 : ℝ) < (NNReal.pi : ℝ) := NNReal.coe_pos.mpr Real.pi_pos
      positivity
    have hiz : ∫ w in Metric.ball z₀ R, φ w ^ 2 = 0 := by rw [← l2Norm_sq_ball, h0]; ring
    linarith [mul_pos (half_pos hpos) hvol]
  have hcs : ∫ z in Metric.ball z₀ R, f z * g z ≤
      l2Norm (Metric.ball z₀ R) f * l2Norm (Metric.ball z₀ R) g := by
    by_cases hf0 : l2Norm (Metric.ball z₀ R) f = 0
    · have h0 := hzero_of_l2 f hf hf0
      have : ∫ z in Metric.ball z₀ R, f z * g z = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun z hz => by rw [h0 z hz, zero_mul]
      rw [this, hf0, zero_mul]
    · by_cases hg0 : l2Norm (Metric.ball z₀ R) g = 0
      · have h0 := hzero_of_l2 g hg hg0
        have : ∫ z in Metric.ball z₀ R, f z * g z = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun z hz => by rw [h0 z hz, mul_zero]
        rw [this, hg0, mul_zero]
      · have hfpos : 0 < l2Norm (Metric.ball z₀ R) f :=
          lt_of_le_of_ne (l2Norm_nonneg _ _) (Ne.symm hf0)
        have hgpos : 0 < l2Norm (Metric.ball z₀ R) g :=
          lt_of_le_of_ne (l2Norm_nonneg _ _) (Ne.symm hg0)
        set t := l2Norm (Metric.ball z₀ R) g / l2Norm (Metric.ball z₀ R) f
        have htpos : 0 < t := div_pos hgpos hfpos
        have hsq : 0 ≤ ∫ z in Metric.ball z₀ R, (t * f z - g z) ^ 2 :=
          setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
        have hexp : (fun z => (t * f z - g z) ^ 2) =
            fun z => (t ^ 2 * f z ^ 2 + g z ^ 2) - 2 * (t * (f z * g z)) := funext fun _ => by ring
        have ha1 : IntegrableOn (fun z => t ^ 2 * f z ^ 2) (Metric.ball z₀ R) volume := h1.const_mul _
        have ha12 : IntegrableOn (fun z => t ^ 2 * f z ^ 2 + g z ^ 2) (Metric.ball z₀ R) volume := ha1.add h2
        have ha3 : IntegrableOn (fun z => 2 * (t * (f z * g z))) (Metric.ball z₀ R) volume :=
          (h12.const_mul t).const_mul 2
        rw [hexp, integral_sub ha12 ha3, integral_add ha1 h2, integral_const_mul, integral_const_mul,
            integral_const_mul, ← l2Norm_sq_ball, ← l2Norm_sq_ball] at hsq
        have ht_eq : t ^ 2 * l2Norm (Metric.ball z₀ R) f ^ 2 = l2Norm (Metric.ball z₀ R) g ^ 2 := by
          dsimp [t]; field_simp [hfpos.ne']
        rw [ht_eq] at hsq
        have hle1 : ∫ z in Metric.ball z₀ R, f z * g z ≤ l2Norm (Metric.ball z₀ R) g ^ 2 / t := by
          rw [le_div_iff₀ htpos]; linarith
        have heq1 : l2Norm (Metric.ball z₀ R) g ^ 2 / t =
            l2Norm (Metric.ball z₀ R) f * l2Norm (Metric.ball z₀ R) g := by
          dsimp [t]; field_simp [hfpos.ne', hgpos.ne']
        linarith
  have hsum_sq : ∫ z in Metric.ball z₀ R, (f z + g z) ^ 2 ≤
      (l2Norm (Metric.ball z₀ R) f + l2Norm (Metric.ball z₀ R) g) ^ 2 := by
    have hrew : (fun z => (f z + g z) ^ 2) = fun z => (f z ^ 2 + g z ^ 2) + 2 * (f z * g z) :=
      funext fun _ => by ring
    have ha12 : IntegrableOn (fun z => f z ^ 2 + g z ^ 2) (Metric.ball z₀ R) volume := h1.add h2
    have ha3 : IntegrableOn (fun z => 2 * (f z * g z)) (Metric.ball z₀ R) volume := h12.const_mul 2
    rw [hrew, integral_add ha12 ha3, integral_add h1 h2, integral_const_mul,
        ← l2Norm_sq_ball, ← l2Norm_sq_ball]
    nlinarith
  exact Real.sqrt_le_iff.mpr
    ⟨by linarith [l2Norm_nonneg (Metric.ball z₀ R) f, l2Norm_nonneg (Metric.ball z₀ R) g], hsum_sq⟩

lemma l2Norm_sub_le {z₀ : ℂ} {R : ℝ} {f g : ℂ → ℝ}
    (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) :
    l2Norm (Metric.ball z₀ R) (fun z => f z - g z) ≤
      l2Norm (Metric.ball z₀ R) f + l2Norm (Metric.ball z₀ R) g := by
  have heq : (fun z => f z - g z) = fun z => f z + (-g z) := funext fun _ => sub_eq_add_neg _ _
  have hneg : l2Norm (Metric.ball z₀ R) (fun z => -g z) = l2Norm (Metric.ball z₀ R) g := by
    unfold l2Norm; congr 1; congr 1; ext z; ring
  rw [heq, ← hneg]; exact l2Norm_add_le hf hg.neg

lemma l2Norm_const_mul (S : Set ℂ) (c : ℝ) (f : ℂ → ℝ) :
    l2Norm S (fun z => c * f z) = |c| * l2Norm S f := by
  unfold l2Norm
  have : (fun z => (c * f z) ^ 2) = fun z => c ^ 2 * f z ^ 2 := funext fun _ => by ring
  rw [this, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma l2Norm_neg (S : Set ℂ) (f : ℂ → ℝ) :
    l2Norm S (fun z => -f z) = l2Norm S f := by
  have := l2Norm_const_mul S (-1) f; simpa using this

lemma l2Norm_mul_le_sup {z₀ : ℂ} {R M : ℝ} (hM : 0 ≤ M) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
    (hbd : ∀ z ∈ Metric.ball z₀ R, |g z| ≤ M) :
    l2Norm (Metric.ball z₀ R) (fun z => f z * g z) ≤ M * l2Norm (Metric.ball z₀ R) f := by
  have hi : ∀ φ : ℂ → ℝ, ContDiff ℝ sm φ → IntegrableOn φ (Metric.ball z₀ R) := fun φ hφ =>
    ((cont_of_sm hφ).continuousOn.integrableOn_compact (isCompact_closedBall z₀ R))
      |>.mono_set Metric.ball_subset_closedBall
  have hle : ∫ z in Metric.ball z₀ R, (f z * g z) ^ 2 ≤
      M ^ 2 * ∫ z in Metric.ball z₀ R, f z ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hi _ ((hf.mul hg).pow 2)) (hi _ (contDiff_const.mul (hf.pow 2)))
      measurableSet_ball fun z hz => ?_
    have hgsq : g z ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (g z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd z hz) 2
    nlinarith [sq_nonneg (f z)]
  rw [show M * l2Norm (Metric.ball z₀ R) f = Real.sqrt (M ^ 2 * ∫ z in Metric.ball z₀ R, f z ^ 2) by
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]; rfl]
  exact Real.sqrt_le_sqrt hle

lemma l2Norm_sum_le {z₀ : ℂ} {R : ℝ} {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ sm (f i)) :
    l2Norm (Metric.ball z₀ R) (fun z => ∑ i ∈ s, f i z) ≤
      ∑ i ∈ s, l2Norm (Metric.ball z₀ R) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2Norm]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hfs : ContDiff ℝ sm (fun z => ∑ i ∈ s, f i z) :=
      ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (l2Norm_add_le hfa hfs).trans
      (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- `L²` Hessian and Sobolev bounds in `l2Norm` form. -/
lemma l2Norm_cacc_H2 {C_c : ℝ} (hCc : 1 ≤ C_c)
    (hcacc : ∀ (z₀ : ℂ) {ρ R : ℝ}, 0 ≤ ρ → ρ < R → ∀ (v : ℂ → ℝ), ContDiff ℝ sm v →
      (∫ z in Metric.ball z₀ ρ, (dx v z ^ 2 + dy v z ^ 2) ≤
        (R - ρ) ^ 2 * (∫ z in Metric.ball z₀ R, lap v z ^ 2) +
        C_c / (R - ρ) ^ 2 * (∫ z in Metric.ball z₀ R, v z ^ 2)) ∧
      (∫ z in Metric.ball z₀ ρ, (dx (dx v) z ^ 2 + 2 * dx (dy v) z ^ 2 + dy (dy v) z ^ 2) ≤
        4 * (∫ z in Metric.ball z₀ R, lap v z ^ 2) +
        C_c / (R - ρ) ^ 2 * (∫ z in Metric.ball z₀ R, (dx v z ^ 2 + dy v z ^ 2)) +
        C_c / (R - ρ) ^ 4 * (∫ z in Metric.ball z₀ R, v z ^ 2)))
    {z₀ : ℂ} {ρ R : ℝ} (hρ : 0 ≤ ρ) (hlt : ρ < R) {v : ℂ → ℝ} (hv : ContDiff ℝ sm v) :
    let δ := R - ρ
    l2Norm (Metric.ball z₀ ρ) (dx (dx v)) ≤
      2 * l2Norm (Metric.ball z₀ R) (lap v) +
      C_c / δ * (l2Norm (Metric.ball z₀ R) (dx v) + l2Norm (Metric.ball z₀ R) (dy v)) +
      C_c / δ ^ 2 * l2Norm (Metric.ball z₀ R) v ∧
    l2Norm (Metric.ball z₀ ρ) (dx (dy v)) ≤
      2 * l2Norm (Metric.ball z₀ R) (lap v) +
      C_c / δ * (l2Norm (Metric.ball z₀ R) (dx v) + l2Norm (Metric.ball z₀ R) (dy v)) +
      C_c / δ ^ 2 * l2Norm (Metric.ball z₀ R) v ∧
    l2Norm (Metric.ball z₀ ρ) (dy (dy v)) ≤
      2 * l2Norm (Metric.ball z₀ R) (lap v) +
      C_c / δ * (l2Norm (Metric.ball z₀ R) (dx v) + l2Norm (Metric.ball z₀ R) (dy v)) +
      C_c / δ ^ 2 * l2Norm (Metric.ball z₀ R) v := by
  intro δ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hH2 := (hcacc z₀ hρ hlt v hv).2
  have hCc_sq : C_c ≤ C_c ^ 2 := by nlinarith
  have hi : ∀ φ : ℂ → ℝ, ContDiff ℝ sm φ → IntegrableOn φ (Metric.ball z₀ ρ) := fun φ hφ =>
    ((cont_of_sm hφ).continuousOn.integrableOn_compact (isCompact_closedBall z₀ ρ))
      |>.mono_set Metric.ball_subset_closedBall
  have hiR : ∀ φ : ℂ → ℝ, ContDiff ℝ sm φ → IntegrableOn φ (Metric.ball z₀ R) := fun φ hφ =>
    ((cont_of_sm hφ).continuousOn.integrableOn_compact (isCompact_closedBall z₀ R))
      |>.mono_set Metric.ball_subset_closedBall
  have hsum_R : ∫ z in Metric.ball z₀ R, (dx v z ^ 2 + dy v z ^ 2) =
      l2Norm (Metric.ball z₀ R) (dx v) ^ 2 + l2Norm (Metric.ball z₀ R) (dy v) ^ 2 := by
    rw [integral_add (hiR _ ((contDiff_dx hv).pow 2)) (hiR _ ((contDiff_dy hv).pow 2)),
        ← l2Norm_sq_ball, ← l2Norm_sq_ball]
  set T := 2 * l2Norm (Metric.ball z₀ R) (lap v) +
      C_c / δ * (l2Norm (Metric.ball z₀ R) (dx v) + l2Norm (Metric.ball z₀ R) (dy v)) +
      C_c / δ ^ 2 * l2Norm (Metric.ball z₀ R) v
  have hT_nn : 0 ≤ T := by
    dsimp [T]
    have := l2Norm_nonneg (Metric.ball z₀ R) (lap v)
    have := l2Norm_nonneg (Metric.ball z₀ R) (dx v)
    have := l2Norm_nonneg (Metric.ball z₀ R) (dy v)
    have := l2Norm_nonneg (Metric.ball z₀ R) v
    positivity
  have hRHS_le : 4 * (∫ z in Metric.ball z₀ R, lap v z ^ 2) +
      C_c / δ ^ 2 * (∫ z in Metric.ball z₀ R, (dx v z ^ 2 + dy v z ^ 2)) +
      C_c / δ ^ 4 * (∫ z in Metric.ball z₀ R, v z ^ 2) ≤ T ^ 2 := by
    rw [hsum_R, ← l2Norm_sq_ball (lap v), ← l2Norm_sq_ball v]
    set a := l2Norm (Metric.ball z₀ R) (lap v)
    set b := l2Norm (Metric.ball z₀ R) (dx v)
    set c := l2Norm (Metric.ball z₀ R) (dy v)
    set d := l2Norm (Metric.ball z₀ R) v
    have ha : 0 ≤ a := l2Norm_nonneg _ _
    have hb : 0 ≤ b := l2Norm_nonneg _ _
    have hc : 0 ≤ c := l2Norm_nonneg _ _
    have hd : 0 ≤ d := l2Norm_nonneg _ _
    have h1 : C_c / δ ^ 2 * (b ^ 2 + c ^ 2) ≤ (C_c / δ * (b + c)) ^ 2 := by
      have : C_c / δ ^ 2 * (b ^ 2 + c ^ 2) ≤ C_c ^ 2 / δ ^ 2 * (b ^ 2 + c ^ 2) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCc_sq (sq_nonneg δ)) (by positivity)
      have : C_c ^ 2 / δ ^ 2 * (b ^ 2 + c ^ 2) ≤ (C_c / δ * (b + c)) ^ 2 := by
        rw [show (C_c / δ * (b + c)) ^ 2 = C_c ^ 2 / δ ^ 2 * (b ^ 2 + 2 * b * c + c ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    have h2 : C_c / δ ^ 4 * d ^ 2 ≤ (C_c / δ ^ 2 * d) ^ 2 := by
      rw [show (C_c / δ ^ 2 * d) ^ 2 = C_c ^ 2 / δ ^ 4 * d ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCc_sq (by positivity)) (sq_nonneg d)
    dsimp [T]
    have h3 : (2 * a) ^ 2 + (C_c / δ * (b + c)) ^ 2 + (C_c / δ ^ 2 * d) ^ 2 ≤
        (2 * a + C_c / δ * (b + c) + C_c / δ ^ 2 * d) ^ 2 := by
      have : 0 ≤ 2 * a := by positivity
      have : 0 ≤ C_c / δ * (b + c) := by positivity
      have : 0 ≤ C_c / δ ^ 2 * d := by positivity
      nlinarith
    nlinarith
  have hle_comp : ∀ φ : ℂ → ℝ, ContDiff ℝ sm φ →
      (∀ z, φ z ^ 2 ≤ dx (dx v) z ^ 2 + 2 * dx (dy v) z ^ 2 + dy (dy v) z ^ 2) →
      l2Norm (Metric.ball z₀ ρ) φ ≤ T := fun φ hφ hpt => by
    apply Real.sqrt_le_iff.mpr ⟨hT_nn, ?_⟩
    have hm := setIntegral_mono_on (hi _ (hφ.pow 2))
      (hi _ ((((contDiff_dx (contDiff_dx hv)).pow 2).add
        (contDiff_const.mul ((contDiff_dx (contDiff_dy hv)).pow 2))).add
        ((contDiff_dy (contDiff_dy hv)).pow 2)))
      measurableSet_ball fun z _ => hpt z
    linarith
  exact ⟨hle_comp _ (contDiff_dx (contDiff_dx hv)) fun z => by nlinarith [sq_nonneg (dx (dy v) z), sq_nonneg (dy (dy v) z)],
    hle_comp _ (contDiff_dx (contDiff_dy hv)) fun z => by nlinarith [sq_nonneg (dx (dx v) z), sq_nonneg (dy (dy v) z)],
    hle_comp _ (contDiff_dy (contDiff_dy hv)) fun z => by nlinarith [sq_nonneg (dx (dx v) z), sq_nonneg (dx (dy v) z)]⟩

lemma abs_le_of_disc_sobolev {z₀ : ℂ} {ρ R : ℝ} (hlt : ρ < R) {v : ℂ → ℝ} (hv : ContDiff ℝ sm v) :
    let s := R - ρ
    ∀ w ∈ Metric.ball z₀ ρ,
      |v w| ≤ 2 / s * l2Norm (Metric.ball z₀ R) v +
        2 * (l2Norm (Metric.ball z₀ R) (dx v) + l2Norm (Metric.ball z₀ R) (dy v)) +
        s * l2Norm (Metric.ball z₀ R) (dx (dy v)) := by
  intro s w hw
  have hs : 0 < s := by dsimp [s]; linarith
  have h := disc_sobolev_linf hlt hv w hw
  have hiR : ∀ φ : ℂ → ℝ, ContDiff ℝ sm φ → IntegrableOn φ (Metric.ball z₀ R) := fun φ hφ =>
    ((cont_of_sm hφ).continuousOn.integrableOn_compact (isCompact_closedBall z₀ R))
      |>.mono_set Metric.ball_subset_closedBall
  rw [integral_add (hiR _ ((contDiff_dx hv).pow 2)) (hiR _ ((contDiff_dy hv).pow 2)),
      ← l2Norm_sq_ball v, ← l2Norm_sq_ball (dx v), ← l2Norm_sq_ball (dy v),
      ← l2Norm_sq_ball (dx (dy v))] at h
  set a := l2Norm (Metric.ball z₀ R) v
  set b := l2Norm (Metric.ball z₀ R) (dx v)
  set c := l2Norm (Metric.ball z₀ R) (dy v)
  set d := l2Norm (Metric.ball z₀ R) (dx (dy v))
  have ha : 0 ≤ a := l2Norm_nonneg _ _
  have hb : 0 ≤ b := l2Norm_nonneg _ _
  have hc : 0 ≤ c := l2Norm_nonneg _ _
  have hd : 0 ≤ d := l2Norm_nonneg _ _
  have hRHS : 4 / s ^ 2 * a ^ 2 + 2 * (b ^ 2 + c ^ 2) + s ^ 2 * d ^ 2 ≤
      (2 / s * a + 2 * (b + c) + s * d) ^ 2 := by
    have h1 : 4 / s ^ 2 * a ^ 2 = (2 / s * a) ^ 2 := by ring
    have : 0 ≤ 2 / s * a := by positivity
    have : 0 ≤ 2 * (b + c) := by positivity
    have : 0 ≤ s * d := by positivity
    rw [h1]; nlinarith [sq_nonneg (b - c)]
  have hsq : |v w| ^ 2 ≤ (2 / s * a + 2 * (b + c) + s * d) ^ 2 := by
    rw [sq_abs]
    change v w ^ 2 ≤ 4 / s ^ 2 * a ^ 2 + 2 * (b ^ 2 + c ^ 2) + s ^ 2 * d ^ 2 at h
    exact h.trans hRHS
  nlinarith [abs_nonneg (v w), show 0 ≤ 2 / s * a + 2 * (b + c) + s * d by positivity]

/-- Analytic algebra weight `w(k) = 1/8` for `k ≤ 2`, `(k - 2)! / (k + 1)²` for `k ≥ 3`. -/
noncomputable def aWeight (k : ℕ) : ℝ :=
  if k ≤ 2 then 1 / 8 else ((k - 2).factorial : ℝ) / ((k + 1 : ℝ) ^ 2)

lemma aWeight_pos (k : ℕ) : 0 < aWeight k := by
  unfold aWeight; split_ifs
  · norm_num
  · positivity

private lemma cast_fact_two (k : ℕ) (hk : 3 ≤ k) :
    (k.factorial : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k - 2).factorial : ℝ) := by
  have heq : k = (k - 2) + 2 := by omega
  have h1 : k.factorial = (k - 2 + 2) * (k - 2 + 1) * (k - 2).factorial := by
    conv_lhs => rw [heq, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hc : (k.factorial : ℝ) = ((k - 2 + 2 : ℕ) : ℝ) * ((k - 2 + 1 : ℕ) : ℝ) * ((k - 2).factorial : ℝ) := by
    exact_mod_cast h1
  have hc1 : ((k - 2 + 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast heq.symm
  have hc2 : ((k - 2 + 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have : (k - 2 + 1 : ℕ) + 1 = k := by omega
    have : ((k - 2 + 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
    linarith
  rw [hc, hc1, hc2]

private lemma cast_fact_one (k : ℕ) (hk : 3 ≤ k) :
    ((k - 1).factorial : ℝ) = ((k : ℝ) - 1) * ((k - 2).factorial : ℝ) := by
  have heq : k - 1 = (k - 2) + 1 := by omega
  have h1 : (k - 1).factorial = (k - 2 + 1) * (k - 2).factorial := by
    conv_lhs => rw [heq, Nat.factorial_succ]
  have hc : ((k - 1).factorial : ℝ) = ((k - 2 + 1 : ℕ) : ℝ) * ((k - 2).factorial : ℝ) := by
    exact_mod_cast h1
  have hc2 : ((k - 2 + 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have : (k - 2 + 1 : ℕ) + 1 = k := by omega
    have : ((k - 2 + 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
    linarith
  rw [hc, hc2]

lemma sum_inv_sq_le_two (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℝ) ^ 2) ≤ 2 := by
  have htele : ∀ k : ℕ, 1 ≤ k →
      ∑ i ∈ Finset.range k, (1 : ℝ) / ((i + 2 : ℝ) ^ 2) ≤ 1 - 1 / (k + 1 : ℝ) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ihk =>
      rw [Finset.sum_range_succ]
      by_cases hk0 : k = 0
      · subst hk0; norm_num
      · have h1 := ihk (Nat.pos_of_ne_zero hk0)
        have hstep : (1 : ℝ) / ((k + 2 : ℝ) ^ 2) ≤ 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) := by
          have hk1 : (0 : ℝ) < k + 1 := by positivity
          have hk2 : (0 : ℝ) < k + 2 := by positivity
          rw [div_sub_div _ _ hk1.ne' hk2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        rw [hcast]; linarith
  by_cases hn : n = 0
  · subst hn; norm_num
  · rw [Finset.sum_range_succ']
    have h0 := htele n (Nat.pos_of_ne_zero hn)
    have hrew : ∑ k ∈ Finset.range n, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 =
        ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 2 : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [hrew]
    have h0_eq : (1 : ℝ) / ((0 : ℝ) + 1) ^ 2 = 1 := by norm_num
    rw [Nat.cast_zero, h0_eq]
    linarith [show (0 : ℝ) ≤ 1 / (n + 1 : ℝ) by positivity]

lemma sum_inv_sq_conv (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      (1 : ℝ) / (((i + 1 : ℝ) ^ 2) * (((n - i : ℕ) : ℝ) + 1) ^ 2) ≤ 16 / ((n + 1 : ℝ) ^ 2) := by
  have hsplit : ∀ i ∈ Finset.range (n + 1),
      (1 : ℝ) / (((i + 1 : ℝ) ^ 2) * (((n - i : ℕ) : ℝ) + 1) ^ 2) ≤
      4 / ((n + 1 : ℝ) ^ 2) * (1 / ((i + 1 : ℝ) ^ 2) + 1 / (((n - i : ℕ) : ℝ) + 1) ^ 2) := by
    intro i hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcast : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub hle
    by_cases hhalf : 2 * i ≤ n
    · have hbig : (n + 1 : ℝ) / 2 ≤ ((n - i : ℕ) : ℝ) + 1 := by
        rw [hcast]; have : (2 : ℝ) * i ≤ n := by exact_mod_cast hhalf
        linarith
      have hsq : ((n + 1 : ℝ) / 2) ^ 2 ≤ (((n - i : ℕ) : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbig 2
      have h1 : (1 : ℝ) / ((((n - i : ℕ) : ℝ) + 1) ^ 2) ≤ 4 / ((n + 1 : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / ((i + 1 : ℝ) ^ 2))
      have hmul_d : (4 / ((n + 1 : ℝ) ^ 2)) * (1 / ((i + 1 : ℝ) ^ 2) + 1 / ((((n - i : ℕ) : ℝ) + 1) ^ 2)) =
          4 / ((n + 1 : ℝ) ^ 2) * (1 / ((i + 1 : ℝ) ^ 2)) +
          4 / ((n + 1 : ℝ) ^ 2) * (1 / ((((n - i : ℕ) : ℝ) + 1) ^ 2)) := by ring
      have hnn : (0 : ℝ) ≤ 4 / ((n + 1 : ℝ) ^ 2) * (1 / ((((n - i : ℕ) : ℝ) + 1) ^ 2)) := by positivity
      rw [show (1 : ℝ) / (((i + 1 : ℝ) ^ 2) * (((n - i : ℕ) : ℝ) + 1) ^ 2) =
          (1 / ((((n - i : ℕ) : ℝ) + 1) ^ 2)) * (1 / ((i + 1 : ℝ) ^ 2)) by
            rw [one_div_mul_one_div, mul_comm], hmul_d]; linarith
    · have hbig : (n + 1 : ℝ) / 2 ≤ (i : ℝ) + 1 := by
        have : (n : ℝ) < 2 * i := by exact_mod_cast Nat.lt_of_not_ge hhalf
        linarith
      have hsq : ((n + 1 : ℝ) / 2) ^ 2 ≤ ((i : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbig 2
      have h1 : (1 : ℝ) / ((i + 1 : ℝ) ^ 2) ≤ 4 / ((n + 1 : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / ((((n - i : ℕ) : ℝ) + 1) ^ 2))
      have hmul_d : (4 / ((n + 1 : ℝ) ^ 2)) * (1 / ((i + 1 : ℝ) ^ 2) + 1 / ((((n - i : ℕ) : ℝ) + 1) ^ 2)) =
          4 / ((n + 1 : ℝ) ^ 2) * (1 / ((i + 1 : ℝ) ^ 2)) +
          4 / ((n + 1 : ℝ) ^ 2) * (1 / ((((n - i : ℕ) : ℝ) + 1) ^ 2)) := by ring
      have hnn : (0 : ℝ) ≤ 4 / ((n + 1 : ℝ) ^ 2) * (1 / ((i + 1 : ℝ) ^ 2)) := by positivity
      rw [show (1 : ℝ) / (((i + 1 : ℝ) ^ 2) * (((n - i : ℕ) : ℝ) + 1) ^ 2) =
          (1 / ((i + 1 : ℝ) ^ 2)) * (1 / ((((n - i : ℕ) : ℝ) + 1) ^ 2)) by
            rw [one_div_mul_one_div], hmul_d]; linarith
  have hsum := Finset.sum_le_sum hsplit
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hrefl : ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((((n - i : ℕ) : ℝ) + 1) ^ 2) =
      ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℝ) ^ 2) :=
    Finset.sum_bij (fun i _ => n - i)
      (fun i _ => Finset.mem_range.mpr (by omega))
      (fun i₁ hi₁ i₂ hi₂ heq => by have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
      (fun j hj => ⟨n - j, Finset.mem_range.mpr (by omega), by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ => rfl)
  rw [hrefl] at hsum
  have h2 := sum_inv_sq_le_two n
  have hfac : (0 : ℝ) ≤ 4 / ((n + 1 : ℝ) ^ 2) := by positivity
  calc _ ≤ 4 / ((n + 1 : ℝ) ^ 2) * (2 * ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℝ) ^ 2)) := by
          linarith
    _ ≤ 4 / ((n + 1 : ℝ) ^ 2) * 4 := mul_le_mul_of_nonneg_left (by linarith) hfac
    _ = 16 / ((n + 1 : ℝ) ^ 2) := by ring

/-- Key convolution inequality for `aWeight`. -/
lemma aWeight_conv_bound (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1),
      (Nat.choose k r : ℝ) * aWeight r * aWeight (k - r) ≤ 512 * aWeight k := by
  have hterm : ∀ r ∈ Finset.range (k + 1),
      (Nat.choose k r : ℝ) * aWeight r * aWeight (k - r) ≤
      128 * aWeight k * (1 / ((r + 1 : ℝ) ^ 2) + 1 / (((k - r : ℕ) : ℝ) + 1) ^ 2) := by
    intro r hr
    have hle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsym : (Nat.choose k r : ℝ) * aWeight r * aWeight (k - r) =
        (Nat.choose k (k - r) : ℝ) * aWeight (k - r) * aWeight r := by
      rw [Nat.choose_symm hle]; ring
    have hhalf : ∀ a b : ℕ, a + b = k → b ≤ a →
        (Nat.choose k a : ℝ) * aWeight a * aWeight b ≤
        128 * aWeight k * (1 / ((b + 1 : ℝ) ^ 2)) := fun a b hab hba => by
      have ha_big : k ≤ 2 * a := by omega
      by_cases hk2 : k ≤ 2
      · have hwk : aWeight k = 1 / 8 := ite_eq_left hk2
        have hwa : aWeight a = 1 / 8 := ite_eq_left (by omega)
        have hwb : aWeight b = 1 / 8 := ite_eq_left (by omega)
        have hch : (Nat.choose k a : ℝ) ≤ 2 := by
          have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl | rfl <;>
          · have ha_le : a = 0 ∨ a = 1 ∨ a = 2 := by omega
            rcases ha_le with rfl | rfl | rfl <;> norm_num
        have hb1 : (1 : ℝ) / 9 ≤ 1 / ((b + 1 : ℝ) ^ 2) := by
          have : (b : ℝ) ≤ 1 := by exact_mod_cast (show b ≤ 1 by omega)
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        rw [hwk, hwa, hwb]; nlinarith
      · have hk3n : 3 ≤ k := by omega
        have hwk : aWeight k = ((k - 2).factorial : ℝ) / ((k + 1 : ℝ) ^ 2) := ite_eq_right hk2
        have hch_fac : (Nat.choose k a : ℝ) =
            (k.factorial : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ)) := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ k by omega)
          rw [show k - a = b by omega, mul_assoc] at h1
          have h1r : (Nat.choose k a : ℝ) * ((a.factorial : ℝ) * (b.factorial : ℝ)) = (k.factorial : ℝ) := by
            exact_mod_cast h1
          exact eq_div_of_mul_eq (by positivity) h1r
        have hkf := cast_fact_two k hk3n
        by_cases ha2 : a ≤ 2
        · have hk_cases : k = 3 ∨ k = 4 := by omega
          have hwa : aWeight a = 1 / 8 := ite_eq_left ha2
          have hwb : aWeight b = 1 / 8 := ite_eq_left (by omega)
          rw [hwk, hwa, hwb]
          rcases hk_cases with rfl | rfl
          · have ha_eq : a = 2 := by omega
            have hb_eq : b = 1 := by omega
            rw [ha_eq, hb_eq]; norm_num [Nat.choose, Nat.factorial]
          · have ha_eq : a = 2 := by omega
            have hb_eq : b = 2 := by omega
            rw [ha_eq, hb_eq]; norm_num [Nat.choose, Nat.factorial]
        · have ha3n : 3 ≤ a := by omega
          have hwa : aWeight a = ((a - 2).factorial : ℝ) / ((a + 1 : ℝ) ^ 2) := ite_eq_right ha2
          have haf := cast_fact_two a ha3n
          have ha_rat : (k : ℝ) * ((k : ℝ) - 1) * ((k + 1 : ℝ) ^ 2) /
              ((a : ℝ) * ((a : ℝ) - 1) * ((a + 1 : ℝ) ^ 2)) ≤ 32 := by
            have ha3 : (3 : ℝ) ≤ a := by exact_mod_cast ha3n
            have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3n
            have hk_le : (k : ℝ) ≤ 2 * a := by exact_mod_cast ha_big
            have h1 : (k : ℝ) / a ≤ 2 := (div_le_iff₀ (by linarith)).mpr hk_le
            have h2 : ((k : ℝ) - 1) / ((a : ℝ) - 1) ≤ 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
            have h3 : (k + 1 : ℝ) / (a + 1 : ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
            have h3s : ((k + 1 : ℝ) ^ 2) / ((a + 1 : ℝ) ^ 2) ≤ 4 := by
              rw [← div_pow]
              have hnn3 : 0 ≤ (k + 1 : ℝ) / (a + 1 : ℝ) := div_nonneg (by linarith) (by linarith)
              calc ((k + 1 : ℝ) / (a + 1 : ℝ)) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hnn3 h3 2
                _ = 4 := by norm_num
            have hfac_eq : (k : ℝ) * ((k : ℝ) - 1) * ((k + 1 : ℝ) ^ 2) /
                ((a : ℝ) * ((a : ℝ) - 1) * ((a + 1 : ℝ) ^ 2)) =
                ((k : ℝ) / a) * (((k : ℝ) - 1) / ((a : ℝ) - 1)) *
                (((k + 1 : ℝ) ^ 2) / ((a + 1 : ℝ) ^ 2)) := by
              rw [div_mul_div_comm, div_mul_div_comm]
            rw [hfac_eq]
            have hp1 : 0 ≤ (k : ℝ) / a := div_nonneg (by linarith) (by linarith)
            have hp2 : 0 ≤ ((k : ℝ) - 1) / ((a : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
            have h12 : ((k : ℝ) / a) * (((k : ℝ) - 1) / ((a : ℝ) - 1)) ≤ 6 :=
              (mul_le_mul h1 h2 hp2 (by norm_num)).trans_eq (by norm_num)
            calc _ ≤ 6 * 4 := mul_le_mul h12 h3s (by positivity) (by norm_num)
              _ ≤ 32 := by norm_num
          have hb_rat : aWeight b / (b.factorial : ℝ) ≤ 4 / ((b + 1 : ℝ) ^ 2) := by
            by_cases hb2 : b ≤ 2
            · rw [show aWeight b = 1 / 8 from ite_eq_left hb2]
              have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
              rcases this with rfl | rfl | rfl <;> norm_num
            · have hb3n : 3 ≤ b := by omega
              rw [show aWeight b = ((b - 2).factorial : ℝ) / ((b + 1 : ℝ) ^ 2) from ite_eq_right hb2,
                  cast_fact_two b hb3n]
              have hbm : (0 : ℝ) < ((b - 2).factorial : ℝ) := by positivity
              have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb3n
              rw [show ((b - 2).factorial : ℝ) / ((b + 1 : ℝ) ^ 2) /
                  ((b : ℝ) * ((b : ℝ) - 1) * ((b - 2).factorial : ℝ)) =
                  1 / ((b : ℝ) * ((b : ℝ) - 1)) * (1 / ((b + 1 : ℝ) ^ 2)) by
                    field_simp [hbm.ne', (show (b : ℝ) ≠ 0 by linarith),
                      (show (b : ℝ) - 1 ≠ 0 by linarith), (show (b + 1 : ℝ) ≠ 0 by linarith)]]
              have hbl : 1 / ((b : ℝ) * ((b : ℝ) - 1)) ≤ 4 := by
                rw [div_le_iff₀ (by nlinarith)]; nlinarith
              calc 1 / ((b : ℝ) * ((b : ℝ) - 1)) * (1 / ((b + 1 : ℝ) ^ 2))
                  ≤ 4 * (1 / ((b + 1 : ℝ) ^ 2)) :=
                    mul_le_mul_of_nonneg_right hbl (by positivity)
                _ = 4 / ((b + 1 : ℝ) ^ 2) := by ring
          rw [hch_fac, hkf, hwa, haf, hwk]
          have ham : (0 : ℝ) < ((a - 2).factorial : ℝ) := by positivity
          have ha3 : (3 : ℝ) ≤ a := by exact_mod_cast ha3n
          rw [show (k : ℝ) * ((k : ℝ) - 1) * ((k - 2).factorial : ℝ) /
              (((a : ℝ) * ((a : ℝ) - 1) * ((a - 2).factorial : ℝ)) * (b.factorial : ℝ)) *
              (((a - 2).factorial : ℝ) / ((a + 1 : ℝ) ^ 2)) * aWeight b =
              ((k : ℝ) * ((k : ℝ) - 1) * ((k + 1 : ℝ) ^ 2) /
                ((a : ℝ) * ((a : ℝ) - 1) * ((a + 1 : ℝ) ^ 2))) *
              (aWeight b / (b.factorial : ℝ)) *
              (((k - 2).factorial : ℝ) / ((k + 1 : ℝ) ^ 2)) by
            field_simp [ham.ne', (show (b.factorial : ℝ) ≠ 0 by positivity),
              (show (k + 1 : ℝ) ≠ 0 by positivity), (show (a : ℝ) ≠ 0 by linarith),
              (show (a : ℝ) - 1 ≠ 0 by linarith), (show (a + 1 : ℝ) ≠ 0 by linarith)]]
          have hprod : ((k : ℝ) * ((k : ℝ) - 1) * ((k + 1 : ℝ) ^ 2) /
              ((a : ℝ) * ((a : ℝ) - 1) * ((a + 1 : ℝ) ^ 2))) *
              (aWeight b / (b.factorial : ℝ)) ≤ 128 * (1 / ((b + 1 : ℝ) ^ 2)) :=
            (mul_le_mul ha_rat hb_rat (div_nonneg (aWeight_pos b).le (by positivity)) (by norm_num)).trans_eq (by ring)
          have hwk_eq : 0 ≤ ((k - 2).factorial : ℝ) / ((k + 1 : ℝ) ^ 2) :=
            div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
          exact (mul_le_mul_of_nonneg_right hprod hwk_eq).trans_eq (by ring)
    by_cases hbr : k - r ≤ r
    · have h1 := hhalf r (k - r) (by omega) hbr
      have hnn : 0 ≤ 128 * aWeight k * (1 / ((r + 1 : ℝ) ^ 2)) := by
        have := aWeight_pos k; positivity
      linarith
    · rw [hsym]
      have h1 := hhalf (k - r) r (by omega) (by omega)
      have hnn : 0 ≤ 128 * aWeight k * (1 / ((((k - r : ℕ) : ℝ) + 1) ^ 2)) := by
        have := aWeight_pos k; positivity
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hrefl : ∑ r ∈ Finset.range (k + 1), (1 : ℝ) / ((((k - r : ℕ) : ℝ) + 1) ^ 2) =
      ∑ r ∈ Finset.range (k + 1), (1 : ℝ) / ((r + 1 : ℝ) ^ 2) :=
    Finset.sum_bij (fun r _ => k - r)
      (fun r _ => Finset.mem_range.mpr (by omega))
      (fun r₁ hr₁ r₂ hr₂ heq => by have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega)
      (fun j hj => ⟨k - j, Finset.mem_range.mpr (by omega), by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ => rfl)
  rw [hrefl] at hsum
  have h2 := sum_inv_sq_le_two k
  have hwk_nn := (aWeight_pos k).le
  calc ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℝ) * aWeight r * aWeight (k - r)
      ≤ 128 * aWeight k * (2 * ∑ r ∈ Finset.range (k + 1), (1 : ℝ) / ((r + 1 : ℝ) ^ 2)) := by linarith
    _ ≤ 128 * aWeight k * 4 := by nlinarith
    _ = 512 * aWeight k := by ring

lemma aWeight_conv_512 (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1),
      (Nat.choose k r : ℝ) * aWeight r * aWeight (k - r) ≤ 512 * aWeight k :=
  aWeight_conv_bound k

lemma aWeight_sum_le (k : ℕ) :
    (k + 1 : ℝ) ^ 2 * aWeight k ≤ 16 * aWeight (k + 2) := by
  by_cases hk : k ≤ 2
  · rw [show aWeight k = 1 / 8 from ite_eq_left hk]
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> (unfold aWeight; norm_num)
  · have hk3n : 3 ≤ k := by omega
    rw [show aWeight k = ((k - 2).factorial : ℝ) / ((k + 1 : ℝ) ^ 2) from ite_eq_right hk,
        show aWeight (k + 2) = (k.factorial : ℝ) / (((k + 2 : ℕ) : ℝ) + 1) ^ 2 by
          unfold aWeight; rw [ite_eq_right (by omega : ¬(k + 2 ≤ 2)), show k + 2 - 2 = k by omega],
        cast_fact_two k hk3n]
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3n
    rw [show (k + 1 : ℝ) ^ 2 * (((k - 2).factorial : ℝ) / ((k + 1 : ℝ) ^ 2)) =
        ((k - 2).factorial : ℝ) by field_simp [(show (k + 1 : ℝ) ≠ 0 by positivity)],
        mul_div_assoc', le_div_iff₀ (by positivity)]
    push_cast
    have h1 : (((k : ℝ) + 2 + 1) ^ 2) ≤ 16 * ((k : ℝ) * ((k : ℝ) - 1)) := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (k - 2).factorial)
    linarith

lemma aWeight_step_ratio (k : ℕ) :
    (k + 1 : ℝ) * aWeight k ≤ 16 * aWeight (k + 1) := by
  by_cases hk : k ≤ 2
  · rw [show aWeight k = 1 / 8 from ite_eq_left hk]
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> (unfold aWeight; norm_num)
  · have hk3n : 3 ≤ k := by omega
    rw [show aWeight k = ((k - 2).factorial : ℝ) / ((k + 1 : ℝ) ^ 2) from ite_eq_right hk,
        show aWeight (k + 1) = ((k - 1).factorial : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 by
          unfold aWeight; rw [ite_eq_right (by omega : ¬(k + 1 ≤ 2)), show k + 1 - 2 = k - 1 by omega],
        cast_fact_one k hk3n]
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3n
    push_cast
    rw [show (k + 1 : ℝ) * (((k - 2).factorial : ℝ) / (k + 1 : ℝ) ^ 2) =
        ((k - 2).factorial : ℝ) / (k + 1 : ℝ) by field_simp [(show (k + 1 : ℝ) ≠ 0 by positivity)],
        mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((k : ℝ) + 1 + 1) ^ 2 ≤ 16 * (((k : ℝ) - 1) * ((k : ℝ) + 1)) := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (k - 2).factorial)
    linarith

lemma aWeight_le_succ_mul (k : ℕ) :
    aWeight (k + 1) ≤ (k + 1 : ℝ) * aWeight k := by
  by_cases hk : k ≤ 2
  · rw [show aWeight k = 1 / 8 from ite_eq_left hk]
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> (unfold aWeight; norm_num)
  · have hk3n : 3 ≤ k := by omega
    rw [show aWeight k = ((k - 2).factorial : ℝ) / ((k + 1 : ℝ) ^ 2) from ite_eq_right hk,
        show aWeight (k + 1) = ((k - 1).factorial : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 by
          unfold aWeight; rw [ite_eq_right (by omega : ¬(k + 1 ≤ 2)), show k + 1 - 2 = k - 1 by omega],
        cast_fact_one k hk3n]
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3n
    push_cast
    rw [show (k + 1 : ℝ) * (((k - 2).factorial : ℝ) / (k + 1 : ℝ) ^ 2) =
        ((k - 2).factorial : ℝ) / (k + 1 : ℝ) by field_simp [(show (k + 1 : ℝ) ≠ 0 by positivity)],
        div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) ≤ ((k - 2).factorial : ℝ) by positivity]

lemma aWeight_le_succ_two (k : ℕ) :
    aWeight (k + 2) ≤ (k + 1 : ℝ) ^ 2 * aWeight k := by
  by_cases hk2 : k ≤ 2
  · rw [show aWeight k = 1 / 8 from ite_eq_left hk2]
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> (unfold aWeight; norm_num)
  · have hk3n : 3 ≤ k := by omega
    rw [show aWeight k = ((k - 2).factorial : ℝ) / ((k + 1 : ℝ) ^ 2) from ite_eq_right hk2,
        show aWeight (k + 2) = (k.factorial : ℝ) / (((k + 2 : ℕ) : ℝ) + 1) ^ 2 by
          unfold aWeight; rw [ite_eq_right (by omega : ¬(k + 2 ≤ 2)), show k + 2 - 2 = k by omega],
        cast_fact_two k hk3n]
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3n
    rw [show (k + 1 : ℝ) ^ 2 * (((k - 2).factorial : ℝ) / ((k + 1 : ℝ) ^ 2)) =
        ((k - 2).factorial : ℝ) by field_simp [(show (k + 1 : ℝ) ≠ 0 by positivity)],
        div_le_iff₀ (by positivity)]
    push_cast; nlinarith [show (0 : ℝ) ≤ ((k - 2).factorial : ℝ) by positivity]

/-- One-step ratio bound `(1 + 1/m)^m ≤ exp 1`. -/
lemma one_add_inv_pow_le_exp {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  calc (1 + 1 / (m : ℝ)) ^ m
      ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (m : ℝ))]) m
    _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp 1 := by rw [mul_one_div_cancel hm_pos.ne']

lemma ratio_pow_le_exp {ρ R₁ : ℝ} {k m : ℕ} (hρ : ρ < R₁) (hkm : k ≤ m) (hm : 1 ≤ m) :
    let δ := (R₁ - ρ) / (m + 1 : ℝ)
    (R₁ - ρ) ^ k / (R₁ - (ρ + δ)) ^ k ≤ Real.exp 1 := by
  intro δ
  have hd_pos : 0 < R₁ - ρ := by linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : R₁ - (ρ + δ) = (m : ℝ) / (m + 1 : ℝ) * (R₁ - ρ) := by
    dsimp [δ]; field_simp [(show (m + 1 : ℝ) ≠ 0 by positivity)]; ring
  rw [hden, mul_pow]
  have hden_pos : (0 : ℝ) < ((m : ℝ) / (m + 1 : ℝ)) ^ k := by positivity
  rw [show (R₁ - ρ) ^ k / (((m : ℝ) / (m + 1 : ℝ)) ^ k * (R₁ - ρ) ^ k) =
      ((m + 1 : ℝ) / (m : ℝ)) ^ k by
        rw [div_pow, div_pow]
        field_simp [hd_pos.ne', hm_pos.ne', (show (m + 1 : ℝ) ≠ 0 by positivity)]]
  rw [show (m + 1 : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) by field_simp [hm_pos.ne']]
  have h1 : (1 + 1 / (m : ℝ)) ^ k ≤ (1 + 1 / (m : ℝ)) ^ m :=
    pow_le_pow_right₀ (by linarith [div_nonneg zero_le_one hm_pos.le]) hkm
  exact h1.trans (one_add_inv_pow_le_exp hm)

/-- Real-analyticity predicate in 2D via uniform Cauchy derivative bounds. -/
def IsRealAnalyticAt2D (f : ℂ → ℝ) (z₀ : ℂ) : Prop :=
  ∃ r C M : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 < M ∧
    ∀ p q : ℕ, ∀ w ∈ Metric.ball z₀ r,
      |iterD p q f w| ≤ C * M ^ (p + q) * ((p + q).factorial : ℝ)

/-- Magnetic translation preserves the entire GL equation and shifts `z₀` to `0`. -/
noncomputable def magTrans (z₀ : ℂ) (u : ℂ → ℂ) (w : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (((z₀.re * w.im - z₀.im * w.re) / 2 : ℝ) : ℂ)) * u (z₀ + w)

/-- Polynomial Ginzburg–Landau PDE on `ℂ` with magnetic potential `A₀(z) = (-z.im/2, z.re/2)`. -/
def SatisfiesEntireGL (c_pot : ℝ) (u : ℂ → ℂ) : Prop :=
  ContDiff ℝ sm u ∧ (∀ z : ℂ, ‖u z‖ ≤ 1) ∧
  ∀ z : ℂ, lapc u z =
    2 * Complex.I * (((-z.im / 2 : ℝ) : ℂ) * dxc u z + ((z.re / 2 : ℝ) : ℂ) * dyc u z) +
    ((((-z.im / 2) ^ 2 + (z.re / 2) ^ 2 : ℝ)) : ℂ) * u z -
    ((c_pot * (1 - ‖u z‖ ^ 2) : ℝ) : ℂ) * u z

lemma satisfiesEntireGL_magTrans {c_pot : ℝ} {u : ℂ → ℂ} (h : SatisfiesEntireGL c_pot u) (z₀ : ℂ) :
    SatisfiesEntireGL c_pot (magTrans z₀ u) := by
  obtain ⟨hu, hbd, hpde⟩ := h
  let φ : ℂ → ℝ := fun w => -(z₀.re * w.im - z₀.im * w.re) / 2
  have hφ_cd : ContDiff ℝ sm φ :=
    ((contDiff_const.mul Complex.imCLM.contDiff).sub
      (contDiff_const.mul Complex.reCLM.contDiff)).neg.div_const 2
  have hmt_eq : magTrans z₀ u = fun w => Complex.exp (Complex.I * (φ w : ℂ)) * u (z₀ + w) :=
    funext fun w => by dsimp [magTrans, φ]; congr 2; push_cast; ring
  have hcd_mt : ContDiff ℝ sm (magTrans z₀ u) := by
    rw [hmt_eq]
    exact (Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp hφ_cd)) |>.of_le (by simp [sm])).mul
      (hu.comp (contDiff_const.add contDiff_id))
  refine ⟨hcd_mt, ?_, ?_⟩
  · intro w
    rw [hmt_eq, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact hbd (z₀ + w)
  · intro w
    let E := Complex.exp (Complex.I * (φ w : ℂ))
    have hdx_φ_all : ∀ v : ℂ, dx φ v = z₀.im / 2 := fun v => by
      have h1 : HasDerivAt (fun t : ℝ => -(z₀.re * v.im - z₀.im * (v.re + t)) / 2)
          (z₀.im / 2) 0 := by
        have := ((((hasDerivAt_id (0 : ℝ)).const_add v.re).const_mul z₀.im).const_sub
          (z₀.re * v.im)).neg.div_const 2
        exact this.congr_deriv (by ring)
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        dsimp [φ]; simp)).deriv
    have hdy_φ_all : ∀ v : ℂ, dy φ v = -z₀.re / 2 := fun v => by
      have h1 : HasDerivAt (fun t : ℝ => -(z₀.re * (v.im + t) - z₀.im * v.re) / 2)
          (-z₀.re / 2) 0 := by
        have := ((((hasDerivAt_id (0 : ℝ)).const_add v.im).const_mul z₀.re).sub_const
          (z₀.im * v.re)).neg.div_const 2
        exact this.congr_deriv (by ring)
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        dsimp [φ]; simp)).deriv
    have hdx_φ : dx φ w = z₀.im / 2 := hdx_φ_all w
    have hdy_φ : dy φ w = -z₀.re / 2 := hdy_φ_all w
    have hE_dx : ∀ v, dxc (magTrans z₀ u) v =
        Complex.exp (Complex.I * (φ v : ℂ)) *
        (Complex.I * ((z₀.im / 2 : ℝ) : ℂ) * u (z₀ + v) + dxc u (z₀ + v)) := fun v => by
      rw [hmt_eq]; unfold dxc
      have h1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (φ (v + (t : ℂ)) : ℂ)))
          (Complex.exp (Complex.I * (φ v : ℂ)) * (Complex.I * ((z₀.im / 2 : ℝ) : ℂ))) 0 := by
        have hr : HasDerivAt (fun t : ℝ => φ (v + (t : ℂ))) (z₀.im / 2) 0 := by
          simpa [hdx_φ_all v] using hasDerivAt_x hφ_cd v 0
        have hl : HasDerivAt (fun t : ℝ => Complex.I * (φ (v + (t : ℂ)) : ℂ))
            (Complex.I * ((z₀.im / 2 : ℝ) : ℂ)) 0 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr).const_mul Complex.I
        have h0 : φ (v + ((0 : ℝ) : ℂ)) = φ v := by simp
        have he := hl.cexp
        rw [h0] at he; exact he
      have h2 : HasDerivAt (fun t : ℝ => u (z₀ + (v + (t : ℂ)))) (dxc u (z₀ + v)) 0 := by
        have hg : HasDerivAt (fun t : ℝ => (z₀ + v) + (t : ℂ)) (1 : ℂ) 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (z₀ + v)
        have hd := HasFDerivAt.comp_hasDerivAt 0 (by simpa using (diff_of_sm hu (z₀ + v)).hasFDerivAt) hg
        have heq : fderiv ℝ u (z₀ + v) 1 = dxc u (z₀ + v) := (deriv_x_eq_fderiv (diff_of_sm hu _)).symm
        rw [heq] at hd
        exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t => by
          dsimp only [Function.comp_apply]; congr 1; ring)
      have hmul : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (φ (v + (t : ℂ)) : ℂ)) * u (z₀ + (v + (t : ℂ))))
          (Complex.exp (Complex.I * (φ v : ℂ)) * (Complex.I * ((z₀.im / 2 : ℝ) : ℂ) * u (z₀ + v) + dxc u (z₀ + v))) 0 :=
        (h1.mul h2).congr_deriv (by
          rw [show φ (v + ((0 : ℝ) : ℂ)) = φ v by simp, Complex.ofReal_zero, add_zero]; ring)
      exact hmul.deriv
    have hE_dy : ∀ v, dyc (magTrans z₀ u) v =
        Complex.exp (Complex.I * (φ v : ℂ)) *
        (Complex.I * ((-z₀.re / 2 : ℝ) : ℂ) * u (z₀ + v) + dyc u (z₀ + v)) := fun v => by
      rw [hmt_eq]; unfold dyc
      have h1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (φ (v + Complex.I * (t : ℂ)) : ℂ)))
          (Complex.exp (Complex.I * (φ v : ℂ)) * (Complex.I * ((-z₀.re / 2 : ℝ) : ℂ))) 0 := by
        have hr : HasDerivAt (fun t : ℝ => φ (v + Complex.I * (t : ℂ))) (-z₀.re / 2) 0 := by
          simpa [hdy_φ_all v] using hasDerivAt_y hφ_cd v 0
        have hl : HasDerivAt (fun t : ℝ => Complex.I * (φ (v + Complex.I * (t : ℂ)) : ℂ))
            (Complex.I * ((-z₀.re / 2 : ℝ) : ℂ)) 0 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr).const_mul Complex.I
        have h0 : φ (v + Complex.I * ((0 : ℝ) : ℂ)) = φ v := by simp
        have he := hl.cexp
        rw [h0] at he; exact he
      have h2 : HasDerivAt (fun t : ℝ => u (z₀ + (v + Complex.I * (t : ℂ)))) (dyc u (z₀ + v)) 0 := by
        have hg : HasDerivAt (fun t : ℝ => (z₀ + v) + Complex.I * (t : ℂ)) Complex.I 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add (z₀ + v)
        have hd := HasFDerivAt.comp_hasDerivAt 0 (by simpa using (diff_of_sm hu (z₀ + v)).hasFDerivAt) hg
        have heq : fderiv ℝ u (z₀ + v) Complex.I = dyc u (z₀ + v) := (deriv_y_eq_fderiv (diff_of_sm hu _)).symm
        rw [heq] at hd
        exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t => by
          dsimp only [Function.comp_apply]; congr 1; ring)
      have hmul : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (φ (v + Complex.I * (t : ℂ)) : ℂ)) * u (z₀ + (v + Complex.I * (t : ℂ))))
          (Complex.exp (Complex.I * (φ v : ℂ)) * (Complex.I * ((-z₀.re / 2 : ℝ) : ℂ) * u (z₀ + v) + dyc u (z₀ + v))) 0 :=
        (h1.mul h2).congr_deriv (by
          rw [show φ (v + Complex.I * ((0 : ℝ) : ℂ)) = φ v by simp, Complex.ofReal_zero, mul_zero, add_zero]; ring)
      exact hmul.deriv
    -- Apply the exact same rule to `dxc (magTrans z₀ u)` and `dyc (magTrans z₀ u)`
    have hE_xx : dxc (dxc (magTrans z₀ u)) w =
        E * (-(z₀.im / 2 : ℝ) ^ 2 * u (z₀ + w) +
             2 * Complex.I * ((z₀.im / 2 : ℝ) : ℂ) * dxc u (z₀ + w) +
             dxc (dxc u) (z₀ + w)) := by
      have hrew := funext hE_dx
      rw [hrew]; unfold dxc
      have h1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (φ (w + (t : ℂ)) : ℂ)))
          (E * (Complex.I * ((z₀.im / 2 : ℝ) : ℂ))) 0 := by
        have hr : HasDerivAt (fun t : ℝ => φ (w + (t : ℂ))) (z₀.im / 2) 0 := by
          simpa [hdx_φ] using hasDerivAt_x hφ_cd w 0
        have hl : HasDerivAt (fun t : ℝ => Complex.I * (φ (w + (t : ℂ)) : ℂ))
            (Complex.I * ((z₀.im / 2 : ℝ) : ℂ)) 0 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr).const_mul Complex.I
        have h0 : φ (w + ((0 : ℝ) : ℂ)) = φ w := by simp
        have he := hl.cexp
        rw [h0] at he; exact he
      have h2 : HasDerivAt (fun t : ℝ =>
          Complex.I * ((z₀.im / 2 : ℝ) : ℂ) * u (z₀ + (w + (t : ℂ))) + dxc u (z₀ + (w + (t : ℂ))))
          (Complex.I * ((z₀.im / 2 : ℝ) : ℂ) * dxc u (z₀ + w) + dxc (dxc u) (z₀ + w)) 0 := by
        have hd_u : HasDerivAt (fun t : ℝ => u (z₀ + (w + (t : ℂ)))) (dxc u (z₀ + w)) 0 := by
          have hg : HasDerivAt (fun t : ℝ => (z₀ + w) + (t : ℂ)) 1 0 := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (z₀ + w)
          have hd := HasFDerivAt.comp_hasDerivAt 0 (by simpa using (diff_of_sm hu (z₀ + w)).hasFDerivAt) hg
          rw [← deriv_x_eq_fderiv (diff_of_sm hu _)] at hd
          exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t => by
            dsimp only [Function.comp_apply]; congr 1; ring)
        have hd_ux : HasDerivAt (fun t : ℝ => dxc u (z₀ + (w + (t : ℂ)))) (dxc (dxc u) (z₀ + w)) 0 := by
          have hg : HasDerivAt (fun t : ℝ => (z₀ + w) + (t : ℂ)) 1 0 := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (z₀ + w)
          have hd := HasFDerivAt.comp_hasDerivAt 0
            (by simpa using (diff_of_sm (contDiff_dxc hu) (z₀ + w)).hasFDerivAt) hg
          rw [← deriv_x_eq_fderiv (diff_of_sm (contDiff_dxc hu) _)] at hd
          exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t => by
            dsimp only [Function.comp_apply]; congr 1; ring)
        exact (hd_u.const_mul _).add hd_ux
      have hmul : HasDerivAt (fun t : ℝ =>
          Complex.exp (Complex.I * (φ (w + (t : ℂ)) : ℂ)) *
            (Complex.I * ((z₀.im / 2 : ℝ) : ℂ) * u (z₀ + (w + (t : ℂ))) + dxc u (z₀ + (w + (t : ℂ)))))
          (E * (-(z₀.im / 2 : ℝ) ^ 2 * u (z₀ + w) +
                2 * Complex.I * ((z₀.im / 2 : ℝ) : ℂ) * dxc u (z₀ + w) +
                dxc (dxc u) (z₀ + w))) 0 :=
        (h1.mul h2).congr_deriv (by
          rw [show φ (w + ((0 : ℝ) : ℂ)) = φ w by simp, Complex.ofReal_zero, add_zero]
          dsimp only [E]; push_cast; ring_nf; rw [Complex.I_sq]; ring)
      exact hmul.deriv
    have hE_yy : dyc (dyc (magTrans z₀ u)) w =
        E * (-(-z₀.re / 2 : ℝ) ^ 2 * u (z₀ + w) +
             2 * Complex.I * ((-z₀.re / 2 : ℝ) : ℂ) * dyc u (z₀ + w) +
             dyc (dyc u) (z₀ + w)) := by
      have hrew := funext hE_dy
      rw [hrew]; unfold dyc
      have h1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ)))
          (E * (Complex.I * ((-z₀.re / 2 : ℝ) : ℂ))) 0 := by
        have hr : HasDerivAt (fun t : ℝ => φ (w + Complex.I * (t : ℂ))) (-z₀.re / 2) 0 := by
          simpa [hdy_φ] using hasDerivAt_y hφ_cd w 0
        have hl : HasDerivAt (fun t : ℝ => Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ))
            (Complex.I * ((-z₀.re / 2 : ℝ) : ℂ)) 0 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr).const_mul Complex.I
        have h0 : φ (w + Complex.I * ((0 : ℝ) : ℂ)) = φ w := by simp
        have he := hl.cexp
        rw [h0] at he; exact he
      have h2 : HasDerivAt (fun t : ℝ =>
          Complex.I * ((-z₀.re / 2 : ℝ) : ℂ) * u (z₀ + (w + Complex.I * (t : ℂ))) +
          dyc u (z₀ + (w + Complex.I * (t : ℂ))))
          (Complex.I * ((-z₀.re / 2 : ℝ) : ℂ) * dyc u (z₀ + w) + dyc (dyc u) (z₀ + w)) 0 := by
        have hd_u : HasDerivAt (fun t : ℝ => u (z₀ + (w + Complex.I * (t : ℂ)))) (dyc u (z₀ + w)) 0 := by
          have hg : HasDerivAt (fun t : ℝ => (z₀ + w) + Complex.I * (t : ℂ)) Complex.I 0 := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add (z₀ + w)
          have hd := HasFDerivAt.comp_hasDerivAt 0 (by simpa using (diff_of_sm hu (z₀ + w)).hasFDerivAt) hg
          rw [← deriv_y_eq_fderiv (diff_of_sm hu _)] at hd
          exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t => by
            dsimp only [Function.comp_apply]; congr 1; ring)
        have hd_uy : HasDerivAt (fun t : ℝ => dyc u (z₀ + (w + Complex.I * (t : ℂ))))
            (dyc (dyc u) (z₀ + w)) 0 := by
          have hg : HasDerivAt (fun t : ℝ => (z₀ + w) + Complex.I * (t : ℂ)) Complex.I 0 := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add (z₀ + w)
          have hd := HasFDerivAt.comp_hasDerivAt 0
            (by simpa using (diff_of_sm (contDiff_dyc hu) (z₀ + w)).hasFDerivAt) hg
          rw [← deriv_y_eq_fderiv (diff_of_sm (contDiff_dyc hu) _)] at hd
          exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t => by
            dsimp only [Function.comp_apply]; congr 1; ring)
        exact (hd_u.const_mul _).add hd_uy
      have hmul : HasDerivAt (fun t : ℝ =>
          Complex.exp (Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ)) *
            (Complex.I * ((-z₀.re / 2 : ℝ) : ℂ) * u (z₀ + (w + Complex.I * (t : ℂ))) +
             dyc u (z₀ + (w + Complex.I * (t : ℂ)))))
          (E * (-(-z₀.re / 2 : ℝ) ^ 2 * u (z₀ + w) +
                2 * Complex.I * ((-z₀.re / 2 : ℝ) : ℂ) * dyc u (z₀ + w) +
                dyc (dyc u) (z₀ + w))) 0 :=
        (h1.mul h2).congr_deriv (by
          rw [show φ (w + Complex.I * ((0 : ℝ) : ℂ)) = φ w by simp, Complex.ofReal_zero, mul_zero, add_zero]
          dsimp only [E]; push_cast; ring_nf; rw [Complex.I_sq]; ring)
      exact hmul.deriv
    have hnorm : ‖magTrans z₀ u w‖ = ‖u (z₀ + w)‖ := by
      rw [hmt_eq, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    have hp := hpde (z₀ + w)
    unfold lapc at hp ⊢
    rw [hE_xx, hE_yy, hE_dx w, hE_dy w, hnorm]
    have hm_val : magTrans z₀ u w = E * u (z₀ + w) := by rw [hmt_eq]
    rw [hm_val]
    have hlin : E * (-(z₀.im / 2 : ℝ) ^ 2 * u (z₀ + w) +
        2 * Complex.I * ((z₀.im / 2 : ℝ) : ℂ) * dxc u (z₀ + w) + dxc (dxc u) (z₀ + w)) +
        E * (-(-z₀.re / 2 : ℝ) ^ 2 * u (z₀ + w) +
        2 * Complex.I * ((-z₀.re / 2 : ℝ) : ℂ) * dyc u (z₀ + w) + dyc (dyc u) (z₀ + w)) =
        E * (dxc (dxc u) (z₀ + w) + dyc (dyc u) (z₀ + w) +
          2 * Complex.I * ((z₀.im / 2 : ℝ) : ℂ) * dxc u (z₀ + w) +
          2 * Complex.I * ((-z₀.re / 2 : ℝ) : ℂ) * dyc u (z₀ + w) -
          (((z₀.im / 2) ^ 2 + (z₀.re / 2) ^ 2 : ℝ) : ℂ) * u (z₀ + w)) := by push_cast; ring
    rw [hlin, hp]
    simp only [Complex.add_re, Complex.add_im]
    push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Auxiliary `L^∞` weight `v(s) = 1` for `s ≤ 2`, `(s - 2)! / (s + 1)` for `s ≥ 3`. -/
noncomputable def vWeight (s : ℕ) : ℝ :=
  if s ≤ 2 then 1 else ((s - 2).factorial : ℝ) / (s + 1 : ℝ)

lemma vWeight_pos (s : ℕ) : 0 < vWeight s := by
  unfold vWeight; split_ifs
  · norm_num
  · positivity

lemma aWeight_div_fact (r : ℕ) : aWeight r / (r.factorial : ℝ) ≤ 8 / ((r + 1 : ℝ) ^ 2) := by
  by_cases hr : r ≤ 2
  · rw [show aWeight r = 1 / 8 from ite_eq_left hr]
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num
  · have hr3n : 3 ≤ r := by omega
    rw [show aWeight r = ((r - 2).factorial : ℝ) / ((r + 1 : ℝ) ^ 2) from ite_eq_right hr,
        cast_fact_two r hr3n]
    have hrm : (0 : ℝ) < ((r - 2).factorial : ℝ) := by positivity
    have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr3n
    have hden_pos : (0 : ℝ) < ((r + 1 : ℝ) ^ 2) * ((r : ℝ) * ((r : ℝ) - 1) * ((r - 2).factorial : ℝ)) :=
      mul_pos (by positivity) (mul_pos (mul_pos (by linarith) (by linarith)) hrm)
    rw [div_div, div_le_div_iff₀ hden_pos (by positivity)]
    have h1 : (1 : ℝ) ≤ 8 * ((r : ℝ) * ((r : ℝ) - 1)) := by nlinarith
    have h2 : (r + 1 : ℝ) ^ 2 ≤ 8 * ((r : ℝ) * ((r : ℝ) - 1) * (r + 1 : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (r + 1 : ℝ)); linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (r - 2).factorial)
    linarith

lemma vWeight_div_fact (s : ℕ) : vWeight s / (s.factorial : ℝ) ≤ 9 / ((s + 1 : ℝ) ^ 2) := by
  by_cases hs : s ≤ 2
  · rw [show vWeight s = 1 from ite_eq_left hs]
    have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num
  · have hs3n : 3 ≤ s := by omega
    rw [show vWeight s = ((s - 2).factorial : ℝ) / (s + 1 : ℝ) from ite_eq_right hs,
        cast_fact_two s hs3n]
    have hsm : (0 : ℝ) < ((s - 2).factorial : ℝ) := by positivity
    have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs3n
    have hden_pos : (0 : ℝ) < (s + 1 : ℝ) * ((s : ℝ) * ((s : ℝ) - 1) * ((s - 2).factorial : ℝ)) :=
      mul_pos (by positivity) (mul_pos (mul_pos (by linarith) (by linarith)) hsm)
    rw [div_div, div_le_div_iff₀ hden_pos (by positivity)]
    have h1 : (s + 1 : ℝ) ≤ 9 * ((s : ℝ) * ((s : ℝ) - 1)) := by nlinarith
    have h2 : (s + 1 : ℝ) ^ 2 ≤ 9 * ((s + 1 : ℝ) * ((s : ℝ) * ((s : ℝ) - 1))) := by
      have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ s + 1); linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (s - 2).factorial)
    linarith

lemma fact_div_sq_le_aWeight (k : ℕ) :
    (k.factorial : ℝ) / ((k + 1 : ℝ) ^ 2) ≤ 9 * aWeight (k + 2) := by
  by_cases hk0 : k = 0
  · subst hk0; norm_num [aWeight]
  · rw [show aWeight (k + 2) = (k.factorial : ℝ) / (((k + 2 : ℕ) : ℝ) + 1) ^ 2 by
      unfold aWeight; rw [ite_eq_right (show ¬(k + 2 ≤ 2) by omega), show k + 2 - 2 = k by omega]]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : ((k : ℝ) + 2 + 1) ^ 2 ≤ 9 * ((k : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k.factorial)
    linarith

lemma sum_choose_real (p q : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
      (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * F (i + j) =
    ∑ r ∈ Finset.range (p + q + 1), (Nat.choose (p + q) r : ℝ) * F r := by
  induction p generalizing F with
  | zero => simp
  | succ p ih =>
    have hsplit : ∑ i ∈ Finset.range (p + 2), ∑ j ∈ Finset.range (q + 1),
        (Nat.choose (p + 1) i : ℝ) * (Nat.choose q j : ℝ) * F (i + j) =
      (∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
        (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * F (i + j)) +
      (∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
        (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * F (i + 1 + j)) := by
      have hL : ∀ j ∈ Finset.range (q + 1),
          ∑ i ∈ Finset.range (p + 2), (Nat.choose (p + 1) i : ℝ) * (Nat.choose q j : ℝ) * F (i + j) =
          (∑ i ∈ Finset.range (p + 1), (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * F (i + j)) +
          (∑ i ∈ Finset.range (p + 1), (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * F (i + 1 + j)) := by
        intro j _
        rw [Finset.sum_range_succ' (f := fun i => (Nat.choose (p + 1) i : ℝ) * (Nat.choose q j : ℝ) * F (i + j))]
        have hstep : ∑ i ∈ Finset.range (p + 1),
            (Nat.choose (p + 1) (i + 1) : ℝ) * (Nat.choose q j : ℝ) * F (i + 1 + j) =
          (∑ i ∈ Finset.range (p + 1), (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * F (i + 1 + j)) +
          (∑ i ∈ Finset.range (p + 1), (Nat.choose p (i + 1) : ℝ) * (Nat.choose q j : ℝ) * F (i + 1 + j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Nat.choose_succ_succ]; push_cast; ring
        rw [hstep,
            Finset.sum_range_succ (f := fun i => (Nat.choose p (i + 1) : ℝ) * (Nat.choose q j : ℝ) * F (i + 1 + j)),
            Finset.sum_range_succ' (f := fun i => (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * F (i + j)),
            Nat.choose_zero_right, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self p)]
        simp; ring
      rw [Finset.sum_comm, Finset.sum_congr rfl hL, Finset.sum_add_distrib,
          Finset.sum_comm (s := Finset.range (q + 1)), Finset.sum_comm (s := Finset.range (q + 1))]
    rw [hsplit, ih F,
        show (∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
            (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * F (i + 1 + j)) =
          ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
            (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * (fun s => F (s + 1)) (i + j) from
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            congr 1; ring_nf,
        ih (fun s => F (s + 1))]
    rw [show p + 1 + q = (p + q) + 1 by omega,
        Finset.sum_range_succ' (f := fun r => (Nat.choose (p + q + 1) r : ℝ) * F r),
        Finset.sum_range_succ' (f := fun r => (Nat.choose (p + q) r : ℝ) * F r),
        Finset.sum_range_succ (f := fun r => (Nat.choose (p + q) r : ℝ) * F (r + 1)),
        Finset.sum_range_succ (f := fun r => (Nat.choose (p + q + 1) (r + 1) : ℝ) * F (r + 1))]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
    have hcomb : ∑ r ∈ Finset.range (p + q), (Nat.choose (p + q) (r + 1) : ℝ) * F (r + 1) +
        ∑ r ∈ Finset.range (p + q), (Nat.choose (p + q) r : ℝ) * F (r + 1) =
        ∑ r ∈ Finset.range (p + q), (Nat.choose (p + q + 1) (r + 1) : ℝ) * F (r + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [Nat.choose_succ_succ]; push_cast; ring
    linarith [hcomb]

lemma triple_weight_sum_le (p q : ℕ) :
    let k := p + q
    ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
      (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
      ∑ i' ∈ Finset.range (p - i + 1), ∑ j' ∈ Finset.range (q - j + 1),
        (Nat.choose (p - i) i' : ℝ) * (Nat.choose (q - j) j' : ℝ) *
        (aWeight (i + j) * vWeight (i' + j') * vWeight (p - i - i' + (q - j - j'))) ≤
    2 * 10 ^ 6 * aWeight (k + 2) := by
  intro k
  have hinner : ∀ i ∈ Finset.range (p + 1), ∀ j ∈ Finset.range (q + 1),
      ∑ i' ∈ Finset.range (p - i + 1), ∑ j' ∈ Finset.range (q - j + 1),
        (Nat.choose (p - i) i' : ℝ) * (Nat.choose (q - j) j' : ℝ) *
        (vWeight (i' + j') * vWeight (p - i - i' + (q - j - j'))) =
      ∑ s ∈ Finset.range (k - (i + j) + 1),
        (Nat.choose (k - (i + j)) s : ℝ) * vWeight s * vWeight (k - (i + j) - s) := by
    intro i hi j hj
    have hi_le : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj_le : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hrem : (p - i) + (q - j) = k - (i + j) := by omega
    have h1 := sum_choose_real (p - i) (q - j)
      (fun s => vWeight s * vWeight (k - (i + j) - s))
    rw [hrem] at h1
    refine (Finset.sum_congr rfl fun i' hi' => Finset.sum_congr rfl fun j' hj' => ?_).trans h1
      |>.trans (Finset.sum_congr rfl fun _ _ => by ring)
    have hi'_le : i' ≤ p - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
    have hj'_le : j' ≤ q - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
    rw [show p - i - i' + (q - j - j') = k - (i + j) - (i' + j') by omega]
  have hcol1 : ∀ m : ℕ, ∑ s ∈ Finset.range (m + 1),
      (Nat.choose m s : ℝ) * vWeight s * vWeight (m - s) ≤
      1296 * (m.factorial : ℝ) / ((m + 1 : ℝ) ^ 2) := fun m => by
      have hterm : ∀ s ∈ Finset.range (m + 1),
          (Nat.choose m s : ℝ) * vWeight s * vWeight (m - s) ≤
          81 * (m.factorial : ℝ) *
            (1 / (((s + 1 : ℝ) ^ 2) * ((((m - s : ℕ) : ℝ) + 1) ^ 2))) := by
        intro s hs
        have hle : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hch : (Nat.choose m s : ℝ) =
            (m.factorial : ℝ) / ((s.factorial : ℝ) * ((m - s).factorial : ℝ)) := by
          have h1 := Nat.choose_mul_factorial_mul_factorial hle
          rw [mul_assoc] at h1
          have h1r : (Nat.choose m s : ℝ) * ((s.factorial : ℝ) * ((m - s).factorial : ℝ)) =
              (m.factorial : ℝ) := by exact_mod_cast h1
          exact eq_div_of_mul_eq (by positivity) h1r
        rw [hch]
        rw [show (m.factorial : ℝ) / ((s.factorial : ℝ) * ((m - s).factorial : ℝ)) *
            vWeight s * vWeight (m - s) =
            (m.factorial : ℝ) * ((vWeight s / (s.factorial : ℝ)) *
            (vWeight (m - s) / ((m - s).factorial : ℝ))) by
          field_simp [(show (s.factorial : ℝ) ≠ 0 by positivity),
            (show ((m - s).factorial : ℝ) ≠ 0 by positivity)]]
        have hprod := mul_le_mul (vWeight_div_fact s) (vWeight_div_fact (m - s))
          (div_nonneg (vWeight_pos _).le (by positivity)) (by positivity)
        calc _ ≤ (m.factorial : ℝ) * ((9 / ((s + 1 : ℝ) ^ 2)) * (9 / ((((m - s : ℕ) : ℝ) + 1) ^ 2))) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = 81 * (m.factorial : ℝ) * (1 / (((s + 1 : ℝ) ^ 2) * ((((m - s : ℕ) : ℝ) + 1) ^ 2))) := by
              field_simp; norm_num
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      calc 81 * (m.factorial : ℝ) * ∑ s ∈ Finset.range (m + 1),
              1 / (((s + 1 : ℝ) ^ 2) * ((((m - s : ℕ) : ℝ) + 1) ^ 2))
          ≤ 81 * (m.factorial : ℝ) * (16 / ((m + 1 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_conv m) (by positivity)
        _ = 1296 * (m.factorial : ℝ) / ((m + 1 : ℝ) ^ 2) := by ring
  have houter : ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
      (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
      (aWeight (i + j) * ∑ s ∈ Finset.range (k - (i + j) + 1),
        (Nat.choose (k - (i + j)) s : ℝ) * vWeight s * vWeight (k - (i + j) - s)) =
      ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℝ) * aWeight r *
        ∑ s ∈ Finset.range (k - r + 1),
          (Nat.choose (k - r) s : ℝ) * vWeight s * vWeight (k - r - s) := by
    have h := sum_choose_real p q (fun r => aWeight r *
      ∑ s ∈ Finset.range (k - r + 1),
        (Nat.choose (k - r) s : ℝ) * vWeight s * vWeight (k - r - s))
    simpa [k, mul_assoc] using h
  calc _ = ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
            (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
            (aWeight (i + j) * ∑ i' ∈ Finset.range (p - i + 1), ∑ j' ∈ Finset.range (q - j + 1),
              (Nat.choose (p - i) i' : ℝ) * (Nat.choose (q - j) j' : ℝ) *
              (vWeight (i' + j') * vWeight (p - i - i' + (q - j - j')))) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => by ring
    _ = ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
            (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
            (aWeight (i + j) * ∑ s ∈ Finset.range (k - (i + j) + 1),
              (Nat.choose (k - (i + j)) s : ℝ) * vWeight s * vWeight (k - (i + j) - s)) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
            rw [hinner i hi j hj]
    _ = ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℝ) * aWeight r *
            ∑ s ∈ Finset.range (k - r + 1),
              (Nat.choose (k - r) s : ℝ) * vWeight s * vWeight (k - r - s) := houter
    _ ≤ ∑ r ∈ Finset.range (k + 1), 10368 * (k.factorial : ℝ) *
            (1 / (((r + 1 : ℝ) ^ 2) * ((((k - r : ℕ) : ℝ) + 1) ^ 2))) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hch : (Nat.choose k r : ℝ) =
              (k.factorial : ℝ) / ((r.factorial : ℝ) * ((k - r).factorial : ℝ)) := by
            have h1 := Nat.choose_mul_factorial_mul_factorial hle
            rw [mul_assoc] at h1
            have h1r : (Nat.choose k r : ℝ) * ((r.factorial : ℝ) * ((k - r).factorial : ℝ)) =
                (k.factorial : ℝ) := by exact_mod_cast h1
            exact eq_div_of_mul_eq (by positivity) h1r
          refine (mul_le_mul_of_nonneg_left (hcol1 (k - r)) (by have := aWeight_pos r; positivity)).trans ?_
          rw [hch]
          rw [show (k.factorial : ℝ) / ((r.factorial : ℝ) * ((k - r).factorial : ℝ)) *
              aWeight r * (1296 * ((k - r).factorial : ℝ) / ((((k - r : ℕ) : ℝ) + 1) ^ 2)) =
              1296 * (k.factorial : ℝ) * (aWeight r / (r.factorial : ℝ)) *
              (1 / ((((k - r : ℕ) : ℝ) + 1) ^ 2)) by
            field_simp [(show (r.factorial : ℝ) ≠ 0 by positivity),
              (show ((k - r).factorial : ℝ) ≠ 0 by positivity)]]
          have ha := aWeight_div_fact r
          calc _ ≤ 1296 * (k.factorial : ℝ) * (8 / ((r + 1 : ℝ) ^ 2)) *
                (1 / ((((k - r : ℕ) : ℝ) + 1) ^ 2)) := by gcongr
            _ = 10368 * (k.factorial : ℝ) * (1 / (((r + 1 : ℝ) ^ 2) * ((((k - r : ℕ) : ℝ) + 1) ^ 2))) := by
                field_simp; norm_num
    _ = 10368 * (k.factorial : ℝ) * ∑ r ∈ Finset.range (k + 1),
            1 / (((r + 1 : ℝ) ^ 2) * ((((k - r : ℕ) : ℝ) + 1) ^ 2)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 10368 * (k.factorial : ℝ) * (16 / ((k + 1 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_conv k) (by positivity)
    _ = 165888 * ((k.factorial : ℝ) / ((k + 1 : ℝ) ^ 2)) := by ring
    _ ≤ 165888 * (9 * aWeight (k + 2)) :=
          mul_le_mul_of_nonneg_left (fact_div_sq_le_aWeight k) (by norm_num)
    _ ≤ 2 * 10 ^ 6 * aWeight (k + 2) := by linarith [aWeight_pos (k + 2)]

lemma aWeight_step_le_v (s : ℕ) :
    (s + 1 : ℝ) * aWeight s ≤ 4 * vWeight s ∧
    aWeight (s + 1) ≤ 4 * vWeight s ∧
    aWeight (s + 2) / (s + 1 : ℝ) ≤ 4 * vWeight s := by
  by_cases hs : s ≤ 2
  · rw [show aWeight s = 1 / 8 from ite_eq_left hs, show vWeight s = 1 from ite_eq_left hs]
    have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases this with rfl | rfl | rfl <;> (unfold aWeight; norm_num)
  · have hs3n : 3 ≤ s := by omega
    rw [show aWeight s = ((s - 2).factorial : ℝ) / ((s + 1 : ℝ) ^ 2) from ite_eq_right hs,
        show vWeight s = ((s - 2).factorial : ℝ) / (s + 1 : ℝ) from ite_eq_right hs,
        show aWeight (s + 1) = ((s - 1).factorial : ℝ) / (((s + 1 : ℕ) : ℝ) + 1) ^ 2 by
          unfold aWeight; rw [ite_eq_right (by omega : ¬(s + 1 ≤ 2)), show s + 1 - 2 = s - 1 by omega],
        show aWeight (s + 2) = (s.factorial : ℝ) / (((s + 2 : ℕ) : ℝ) + 1) ^ 2 by
          unfold aWeight; rw [ite_eq_right (by omega : ¬(s + 2 ≤ 2)), show s + 2 - 2 = s by omega],
        cast_fact_one s hs3n, cast_fact_two s hs3n]
    have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs3n
    have h1 : (s + 1 : ℝ) * (((s - 2).factorial : ℝ) / (s + 1 : ℝ) ^ 2) =
        ((s - 2).factorial : ℝ) / (s + 1 : ℝ) := by
      field_simp [(show (s + 1 : ℝ) ≠ 0 by positivity)]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; nlinarith [show (0 : ℝ) ≤ ((s - 2).factorial : ℝ) / (s + 1 : ℝ) by positivity]
    · push_cast; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) ≤ ((s - 2).factorial : ℝ) by positivity]
    · push_cast; rw [div_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : (s : ℝ) * ((s : ℝ) - 1) ≤ 4 * ((s : ℝ) + 2 + 1) ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (s - 2).factorial))
        (by linarith : (0 : ℝ) ≤ (s : ℝ) + 1)
      linarith

private lemma iterD_zero_const (p q : ℕ) (hpq : 1 ≤ p + q) (c : ℝ) :
    iterD p q (fun _ : ℂ => c) = fun _ => 0 := by
  induction p generalizing q with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      induction q with
      | zero => funext z; simp [iterD, dy, deriv_const]
      | succ q ih =>
        change dy (iterD 0 (q + 1) (fun _ => c)) = fun _ => 0
        rw [ih (by omega)]; funext z; simp [dy, deriv_const]
  | succ p ih =>
    cases p with
    | zero =>
      cases q with
      | zero => funext z; simp [iterD, dx, deriv_const]
      | succ q =>
        change dx (iterD 0 (q + 1) (fun _ => c)) = fun _ => 0
        have h0 : iterD 0 (q + 1) (fun _ : ℂ => c) = fun _ => 0 := by
          clear ih hpq; induction q with
          | zero => funext z; simp [iterD, dy, deriv_const]
          | succ q ihq => change dy (iterD 0 (q + 1) _) = _; rw [ihq]; funext z; simp [dy, deriv_const]
        rw [h0]; funext z; simp [dx, deriv_const]
    | succ p =>
      change dx (iterD (p + 1) q (fun _ => c)) = fun _ => 0
      rw [ih q (by omega)]; funext z; simp [dx, deriv_const]

/-- Derivative bound for `z ↦ z.re * f z` and `z ↦ z.im * f z` on `ball 0 2`. -/
lemma iterD_re_mul (p q : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    iterD p q (fun w => w.re * f w) z =
      z.re * iterD p q f z + (if 1 ≤ p then (p : ℝ) * iterD (p - 1) q f z else 0) := by
  have hre : ContDiff ℝ sm (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  induction p generalizing q z with
  | zero =>
    simp only [show ¬(1 ≤ 0) by decide, ↓reduceIte, add_zero]
    induction q generalizing z with
    | zero => rfl
    | succ q ih =>
      change dy (iterD 0 q (fun w => w.re * f w)) z = z.re * dy (iterD 0 q f) z
      rw [funext ih, dy_mul' hre (contDiff_iterD 0 q hf) z]
      have hdy : dy (fun w : ℂ => w.re) z = 0 :=
        ((hasDerivAt_const (0 : ℝ) z.re).congr_of_eventuallyEq
          (Eventually.of_forall fun t : ℝ => by simp [Complex.add_re])).deriv
      rw [hdy]; ring
  | succ p ih =>
    change dx (iterD p q (fun w => w.re * f w)) z = _
    rw [funext (fun w => ih q w)]
    have hdx_r : dx (fun w : ℂ => w.re) z = 1 :=
      (((hasDerivAt_id (0 : ℝ)).const_add z.re).congr_of_eventuallyEq
        (Eventually.of_forall fun t : ℝ => by simp [Complex.add_re])).deriv
    by_cases hp : 1 ≤ p
    · simp only [hp, ↓reduceIte, Nat.le_add_left, Nat.add_sub_cancel]
      rw [dx_add (hre.mul (contDiff_iterD p q hf))
            (contDiff_const.mul (contDiff_iterD (p - 1) q hf)),
          dx_mul' hre (contDiff_iterD p q hf),
          dx_const_mul _ (contDiff_iterD (p - 1) q hf), hdx_r]
      have hstep : dx (iterD (p - 1) q f) z = iterD p q f z := by
        rw [show p = (p - 1) + 1 by omega]; rfl
      have hstep2 : dx (iterD p q f) z = iterD (p + 1) q f z := rfl
      rw [hstep, hstep2]; push_cast; ring
    · have hp0 : p = 0 := by omega
      subst hp0
      simp only [show ¬(1 ≤ 0) by decide, ↓reduceIte, add_zero, Nat.le_add_left, Nat.add_sub_cancel]
      rw [dx_mul' hre (contDiff_iterD 0 q hf), hdx_r]
      rw [show dx (iterD 0 q f) z = iterD 1 q f z from rfl]; push_cast; ring

lemma iterD_im_mul (p q : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    iterD p q (fun w => w.im * f w) z =
      z.im * iterD p q f z + (if 1 ≤ q then (q : ℝ) * iterD p (q - 1) f z else 0) := by
  have him : ContDiff ℝ sm (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  induction p generalizing q z with
  | zero =>
    induction q generalizing z with
    | zero => simp [iterD]
    | succ q ih =>
      change dy (iterD 0 q (fun w => w.im * f w)) z = _
      rw [funext ih]
      have hdy_i : dy (fun w : ℂ => w.im) z = 1 :=
        (((hasDerivAt_id (0 : ℝ)).const_add z.im).congr_of_eventuallyEq
          (Eventually.of_forall fun t : ℝ => by simp [Complex.add_im])).deriv
      by_cases hq : 1 ≤ q
      · simp only [hq, ↓reduceIte, Nat.le_add_left, Nat.add_sub_cancel]
        rw [dy_add (him.mul (contDiff_iterD 0 q hf))
              (contDiff_const.mul (contDiff_iterD 0 (q - 1) hf)),
            dy_mul' him (contDiff_iterD 0 q hf),
            dy_const_mul _ (contDiff_iterD 0 (q - 1) hf), hdy_i]
        have hstep : dy (iterD 0 (q - 1) f) z = iterD 0 q f z := by
          rw [show q = (q - 1) + 1 by omega]; rfl
        have hstep2 : dy (iterD 0 q f) z = iterD 0 (q + 1) f z := rfl
        rw [hstep, hstep2]; push_cast; ring
      · have hq0 : q = 0 := by omega
        subst hq0
        simp only [show ¬(1 ≤ 0) by decide, ↓reduceIte, add_zero, Nat.le_add_left, Nat.add_sub_cancel]
        rw [dy_mul' him (contDiff_iterD 0 0 hf), hdy_i]
        rw [show dy (iterD 0 0 f) z = iterD 0 1 f z from rfl]; push_cast; ring
  | succ p ih =>
    change dx (iterD p q (fun w => w.im * f w)) z = _
    rw [funext (fun w => ih q w)]
    have hdx_i : dx (fun w : ℂ => w.im) z = 0 :=
      ((hasDerivAt_const (0 : ℝ) z.im).congr_of_eventuallyEq
        (Eventually.of_forall fun t : ℝ => by simp [Complex.add_im])).deriv
    by_cases hq : 1 ≤ q
    · simp only [hq, ↓reduceIte]
      rw [dx_add (him.mul (contDiff_iterD p q hf))
            (contDiff_const.mul (contDiff_iterD p (q - 1) hf)),
          dx_mul' him (contDiff_iterD p q hf),
          dx_const_mul _ (contDiff_iterD p (q - 1) hf), hdx_i]
      change (0 * iterD p q f z + z.im * iterD (p + 1) q f z) +
        (q : ℝ) * iterD (p + 1) (q - 1) f z = _
      ring
    · simp only [hq, ↓reduceIte, add_zero]
      rw [dx_mul' him (contDiff_iterD p q hf), hdx_i]
      change 0 * iterD p q f z + z.im * iterD (p + 1) q f z = _
      ring

end GeoMV1

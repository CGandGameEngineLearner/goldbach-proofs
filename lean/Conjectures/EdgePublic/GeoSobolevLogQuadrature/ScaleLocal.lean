import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ScaleFamily

noncomputable section
namespace GSQ.EllScale
open Filter Topology
open scoped ContDiff

variable {L s W T t : ℝ} {ξ p q d : ℂ} {f : ℂ → ℝ}

lemma raw_pack (L s W T t : ℝ) (ξ p d : ℂ) (f : ℂ → ℝ) (z : ℂ × ℂ) :
    let v := d + z.2 - z.1
    let u := p/T + ((t/T : ℝ) : ℂ)*z.1
    let a := t/W
    let A := amp L t
    raw ξ f (z, pack L s W T t p d) =
      ellForm s ξ v u (W/T) a f (window 1 ((a:ℂ)*v))
        (s^2/A) ((2*s*(W/T))/A) ((-2*s*a)/A) (gated s a/A)
        ((2*a*Real.log a)/A) ((2*a)/A) := by
  rfl

lemma gate_cancel (s : ℝ) {a : ℝ} (ha : 0 < a) {v : ℂ} (hv : ‖v‖ ≤ 2) :
    2*s*(1-window 1 ((a:ℂ)*v)) = gated s a * (1-window 1 ((a:ℂ)*v)) := by
  rw [gated]
  split
  · rename_i h
    have h1 : ‖(a:ℂ)*v‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      nlinarith
    rw [win_inner h1, sub_self, mul_zero, mul_zero]
  · rfl

lemma form_gate (s : ℝ) (ξ v u : ℂ) (w : ℝ) {a : ℝ} (ha : 0 < a) (f : ℂ → ℝ)
    (hv : ‖v‖ ≤ 2) (c₀ c₁ c₂ c₄ c₅ : ℝ) :
    ellForm s ξ v u w a f (window 1 ((a:ℂ)*v)) c₀ c₁ c₂ (2*s) c₄ c₅ =
      ellForm s ξ v u w a f (window 1 ((a:ℂ)*v)) c₀ c₁ c₂ (gated s a) c₄ c₅ := by
  unfold ellForm
  dsimp only
  rw [← mul_assoc (2*s) (1-window 1 ((a:ℂ)*v)), gate_cancel s ha hv, mul_assoc (gated s a)]

lemma raw_identity (h : Ok L s W T ξ) (ht : 0 < t) (p d : ℂ) (f : ℂ → ℝ)
    (z : ℂ × ℂ) (hv : ‖d + z.2 - z.1‖ ≤ 2) :
    let v := d + z.2 - z.1
    let u := p/T + ((t/T : ℝ) : ℂ)*z.1
    let a := t/W
    ellForm s ξ v u (W/T) a f (window 1 ((a:ℂ)*v)) (s^2) (2*s*(W/T)) (-2*s*a)
      (2*s) (2*a*Real.log a) (2*a) = amp L t * raw ξ f (z, pack L s W T t p d) := by
  intro v u a
  have ha := div_pos ht h.wp
  have hA := (amp_pos h.lp ht).ne'
  rw [raw_pack, ← ellForm_scale]
  simp only [mul_div_cancel₀ _ hA]
  exact form_gate s ξ v u (W/T) ha f hv _ _ _ _ _

lemma err_identity (h : Ok L s W T ξ) (hf : ContDiff ℝ ∞ f) (ht : 0 < t)
    (htw : t ≤ 5*W) (p d : ℂ) (z : ℂ × ℂ)
    (hv : 1/2 ≤ ‖d + z.2 - z.1‖) (hv' : ‖d + z.2 - z.1‖ ≤ 2) :
    ellErr s ξ W T f (p + t • z.1) (p+t*d + t • z.2) =
      amp L t * raw ξ f (z, pack L s W T t p d) := by
  let v := d + z.2 - z.1
  let P := p + t • z.1
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by change 1/2 ≤ ‖v‖ at hv; linarith)
  have he1 : ‖(s : ℂ)*ξ‖ < 1 := by linarith [h.eta]
  have h0 : |t/W| ≤ 16 := by
    rw [abs_of_pos (div_pos ht h.wp), div_le_iff₀ h.wp]
    linarith [h.wp]
  have hshift := ellShift_small h.eta (show ‖v‖ ≤ 3 by
    change ‖v‖ ≤ 2 at hv'
    linarith) h0
  have hq : p+t*d + t • z.2 = P+t*v := by
    simp only [v, P, Complex.real_smul]
    ring
  have hu : P/T = p/T + ((t/T : ℝ) : ℂ)*z.1 := by
    simp only [P, Complex.real_smul, Complex.ofReal_div]
    ring
  let χ := window 1 (((t/W : ℝ) : ℂ)*v)
  have hx := ellPair_expand he1 hv0 h.wp ht hshift P T hf χ
  calc
    ellErr s ξ W T f (p + t • z.1) (p+t*d + t • z.2) =
        ellPair (s * ξ) W T f P (P+t*v) - 2*s*ellMassG*f (P/T)*χ*spin ξ ((t:ℂ)*v) := by
      rw [hq, ellErr, spinCut, add_sub_cancel_left, win_scale]
      change ellPair _ _ _ _ P _ - _ * (f (P/T) * χ * _) = _
      ring
    _ = _ := by
      rw [hx, hu]
      exact raw_identity h ht p d f z hv'

lemma cut_identity (h : Ok L s W T ξ) (hf : ContDiff ℝ ∞ f) (ht : 0 < t)
    (htw : t ≤ 5*W) (p d : ℂ) (z : ℂ × ℂ)
    (hv : 1/2 ≤ ‖d + z.2 - z.1‖) (hv' : ‖d + z.2 - z.1‖ ≤ 2) :
    ellCutErr s ξ W T f (p + t • z.1) (p+t*d + t • z.2) =
      amp L t * trim ξ f (z, pack L s W T t p d) := by
  have he : p + t • z.1 - (p+t*d+t • z.2) = -((t:ℂ)*(d + z.2 - z.1)) := by
    simp only [Complex.real_smul]
    ring
  rw [ellCutErr, err_identity h hf ht htw p d z hv hv', he, win_neg, win_min t hv, mul_left_comm]
  rfl

lemma cut_rescale (h : Ok L s W T ξ) (hf : ContDiff ℝ ∞ f) (ht : 0 < t)
    (htw : t ≤ 5*W) (p : ℂ) (hd : ‖d‖ = 1) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (0,0),
      ellCutErr s ξ W T f (p + t • z.1) (p+t*d + t • z.2) =
        amp L t * trim ξ f (z, pack L s W T t p d) := by
  have h0 : Tendsto (fun z : ℂ × ℂ => ‖d + z.2 - z.1‖) (𝓝 (0,0)) (𝓝 1) := by
    have hc : Continuous (fun z : ℂ × ℂ => ‖d + z.2 - z.1‖) := by fun_prop
    simpa only [add_zero, sub_zero, hd] using (hc.tendsto (0,0))
  filter_upwards [h0.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    h0.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with z hz hz'
  exact cut_identity h hf ht htw p d z (le_of_lt hz) (le_of_lt hz')

end GSQ.EllScale

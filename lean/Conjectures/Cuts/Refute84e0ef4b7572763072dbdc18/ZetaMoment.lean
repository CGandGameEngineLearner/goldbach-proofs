import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.ZetaMoment1

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical

def ker4 (w : ℂ) : ℂ := 48 / (w * (w + 2) * (w + 4) * (w + 6))

lemma ker4_pf {w : ℂ} (h0 : w ≠ 0) (h2 : w + 2 ≠ 0) (h4 : w + 4 ≠ 0) (h6 : w + 6 ≠ 0) :
    ker4 w = 1 / w - 3 / (w + 2) + 3 / (w + 4) - 1 / (w + 6) := by
  unfold ker4; field_simp [h0, h2, h4, h6]; ring

lemma rect_res_simple_pole {f : ℂ → ℂ} {a b c d : ℝ} {p r L : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d)
    (hdiff : ∀ z ∈ Set.uIcc a b ×ℂ Set.uIcc c d, z ≠ p → DifferentiableAt ℂ f z)
    (htend : Tendsto (fun z => f z - r / (z - p)) (𝓝[≠] p) (𝓝 L)) :
    (∫ x in a..b, f (x + c * Complex.I)) - (∫ x in a..b, f (x + d * Complex.I)) +
    Complex.I * (∫ y in c..d, f (b + y * Complex.I)) -
    Complex.I * (∫ y in c..d, f (a + y * Complex.I)) = 2 * Real.pi * Complex.I * r := by
  let g : ℂ → ℂ := fun z => if z = 0 then L else f (z + p)
  have hres_g : ContinuousAt (fun z => g z - r / z) 0 := by
    rw [ContinuousAt, show g 0 - r / 0 = L by simp [g]]
    have ht0 : Tendsto (fun z : ℂ => z + p) (𝓝[≠] (0 : ℂ)) (𝓝[≠] p) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun z : ℂ => z + p)
        (by simpa using ((continuousAt_id (x := (0 : ℂ))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℂ)}ᶜ)))).add (tendsto_const_nhds (x := p)))
        (Filter.Eventually.mono (self_mem_nhdsWithin (a := (0 : ℂ))) fun z hz he =>
          (Set.mem_compl_singleton_iff.mp hz) (by have he' : z + p = p := Set.mem_singleton_iff.mp he; linear_combination he'))
    have ht1 : Tendsto (fun z => g z - r / z) (𝓝[≠] (0 : ℂ)) (𝓝 L) :=
      (htend.comp ht0).congr' (Filter.Eventually.mono (self_mem_nhdsWithin (a := (0 : ℂ))) fun z hz => by
        dsimp only [g, Function.comp_apply]; rw [ite_eq_right (Set.mem_compl_singleton_iff.mp hz)]; simp)
    rw [Metric.tendsto_nhdsWithin_nhds] at ht1
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδp⟩ := ht1 ε hε
    exact Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun z hz => by
      by_cases hz0 : z = 0
      · subst hz0; simp [g, hε]
      · exact hδp hz0 hz⟩
  have h := rect_residue_at_zero (f := g)
    (a := a - p.re) (b := b - p.re) (c := c - p.im) (d := d - p.im)
    (by linarith) (by linarith) (by linarith) (by linarith) r
    (fun z hz hzn => by
      have hm : z + p ∈ Set.uIcc a b ×ℂ Set.uIcc c d := by
        simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : a - p.re ≤ b - p.re),
          Set.uIcc_of_le (by linarith : c - p.im ≤ d - p.im),
          Set.uIcc_of_le (by linarith : a ≤ b), Set.uIcc_of_le (by linarith : c ≤ d),
          Complex.add_re, Complex.add_im] at hz ⊢
        exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
      have hloc : g =ᶠ[𝓝 z] fun u => f (u + p) :=
        Filter.Eventually.mono (isOpen_ne.mem_nhds hzn) fun u hu => by simp [g, hu]
      exact ((hdiff (z + p) hm (by intro he; exact hzn (by linear_combination he))).comp z
        (differentiableAt_id.add_const p)).congr_of_eventuallyEq hloc)
    hres_g
  have hh : ∀ y : ℝ, y ≠ 0 → ∫ x in (a - p.re)..(b - p.re), g ((x : ℂ) + (y : ℂ) * Complex.I) =
      ∫ x in a..b, f ((x : ℂ) + ((y + p.im : ℝ) : ℂ) * Complex.I) := fun y hy => by
    have heq := intervalIntegral.integral_comp_add_right
      (f := fun x : ℝ => f ((x : ℂ) + ((y + p.im : ℝ) : ℂ) * Complex.I)) p.re (a := a - p.re) (b := b - p.re)
    rw [show a - p.re + p.re = a by ring, show b - p.re + p.re = b by ring] at heq
    rw [← heq]; refine intervalIntegral.integral_congr fun x _ => ?_
    have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => hy (by have := congrArg Complex.im h0; simpa using this)
    dsimp only [g]; rw [ite_eq_right_iff.mpr fun h => absurd h hne]; congr 1; apply Complex.ext <;> simp
  have hv : ∀ x : ℝ, x ≠ 0 → ∫ y in (c - p.im)..(d - p.im), g ((x : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y in c..d, f (((x + p.re : ℝ) : ℂ) + (y : ℂ) * Complex.I) := fun x hx => by
    have heq := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ => f (((x + p.re : ℝ) : ℂ) + (y : ℂ) * Complex.I)) p.im (a := c - p.im) (b := d - p.im)
    rw [show c - p.im + p.im = c by ring, show d - p.im + p.im = d by ring] at heq
    rw [← heq]; refine intervalIntegral.integral_congr fun y _ => ?_
    have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => hx (by have := congrArg Complex.re h0; simpa using this)
    dsimp only [g]; rw [ite_eq_right_iff.mpr fun h => absurd h hne]; congr 1; apply Complex.ext <;> simp
  rw [hh (c - p.im) (by linarith), hh (d - p.im) (by linarith),
    hv (b - p.re) (by linarith), hv (a - p.re) (by linarith)] at h
  simpa [sub_add_cancel] using h

lemma ker4_norm_eq (w : ℂ) :
    ‖ker4 w‖ = 48 / (‖w‖ * ‖w + 2‖ * ‖w + 4‖ * ‖w + 6‖) := by
  unfold ker4; simp

lemma ker4_diff {w : ℂ} (h0 : w ≠ 0) (h2 : w + 2 ≠ 0) (h4 : w + 4 ≠ 0) (h6 : w + 6 ≠ 0) :
    DifferentiableAt ℂ ker4 w := by
  unfold ker4
  have hd : DifferentiableAt ℂ (fun z : ℂ => z * (z + 2) * (z + 4) * (z + 6)) w :=
    ((differentiableAt_id.fun_mul (differentiableAt_id.add_const (2 : ℂ))).fun_mul
      (differentiableAt_id.add_const (4 : ℂ))).fun_mul (differentiableAt_id.add_const (6 : ℂ))
  exact (differentiableAt_const (48 : ℂ)).fun_div hd (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h2) h4) h6)

private lemma ker4_vert_pt_bound {c d v : ℝ} (hd : 0 < d)
    (hc : d ≤ min |c| (min |c + 2| (min |c + 4| |c + 6|))) :
    ‖ker4 ((c : ℂ) + (v : ℂ) * Complex.I)‖ ≤ (48 / d ^ 2) * (d ^ 2 + v ^ 2)⁻¹ := by
  have hlb : ∀ r : ℝ, d ≤ |c + r| →
      Real.sqrt (d ^ 2 + v ^ 2) ≤ ‖((c : ℂ) + (v : ℂ) * Complex.I) + (r : ℂ)‖ := fun r hr =>
    (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have : d ^ 2 ≤ (c + r) ^ 2 := by rw [← sq_abs (c + r)]; exact pow_le_pow_left₀ hd.le hr 2
      simp; linarith⟩
  have h0 : Real.sqrt (d ^ 2 + v ^ 2) ≤ ‖(c : ℂ) + (v : ℂ) * Complex.I‖ := by
    simpa using hlb 0 (by simpa using hc.trans (min_le_left _ _))
  have h2 : Real.sqrt (d ^ 2 + v ^ 2) ≤ ‖(c : ℂ) + (v : ℂ) * Complex.I + 2‖ := by
    simpa using hlb 2 (hc.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 : Real.sqrt (d ^ 2 + v ^ 2) ≤ ‖(c : ℂ) + (v : ℂ) * Complex.I + 4‖ := by
    simpa using hlb 4 (hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h6 : Real.sqrt (d ^ 2 + v ^ 2) ≤ ‖(c : ℂ) + (v : ℂ) * Complex.I + 6‖ := by
    simpa using hlb 6 (hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hsp : 0 < Real.sqrt (d ^ 2 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [ker4_norm_eq]
  have hpr : (d ^ 2 + v ^ 2) ^ 2 ≤
      ‖(c : ℂ) + (v : ℂ) * Complex.I‖ * ‖(c : ℂ) + (v : ℂ) * Complex.I + 2‖ *
      ‖(c : ℂ) + (v : ℂ) * Complex.I + 4‖ * ‖(c : ℂ) + (v : ℂ) * Complex.I + 6‖ := by
    have h4s : Real.sqrt (d ^ 2 + v ^ 2) ^ 4 = (d ^ 2 + v ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    have hm := mul_le_mul (mul_le_mul (mul_le_mul h0 h2 hsp.le (norm_nonneg _))
      h4 (by positivity) (by positivity)) h6 (by positivity) (by positivity)
    linarith [show Real.sqrt (d ^ 2 + v ^ 2) * Real.sqrt (d ^ 2 + v ^ 2) *
        Real.sqrt (d ^ 2 + v ^ 2) * Real.sqrt (d ^ 2 + v ^ 2) = Real.sqrt (d ^ 2 + v ^ 2) ^ 4 by ring]
  calc 48 / (‖(c : ℂ) + (v : ℂ) * Complex.I‖ * ‖(c : ℂ) + (v : ℂ) * Complex.I + 2‖ *
        ‖(c : ℂ) + (v : ℂ) * Complex.I + 4‖ * ‖(c : ℂ) + (v : ℂ) * Complex.I + 6‖)
      ≤ 48 / (d ^ 2 + v ^ 2) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpr
    _ ≤ 48 / (d ^ 2 * (d ^ 2 + v ^ 2)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg v])
    _ = (48 / d ^ 2) * (d ^ 2 + v ^ 2)⁻¹ := by field_simp [hd.ne']

lemma ker4_integrable_vert {c : ℝ} (hc0 : c ≠ 0) (hc2 : c ≠ -2) (hc4 : c ≠ -4) (hc6 : c ≠ -6) :
    Integrable (fun v : ℝ => ‖ker4 ((c : ℂ) + (v : ℂ) * Complex.I)‖) volume := by
  set d : ℝ := min |c| (min |c + 2| (min |c + 4| |c + 6|))
  have hd : 0 < d :=
    lt_min (abs_pos.mpr hc0) (lt_min (abs_pos.mpr fun h => hc2 (by linarith))
      (lt_min (abs_pos.mpr fun h => hc4 (by linarith)) (abs_pos.mpr fun h => hc6 (by linarith))))
  have hcont : Continuous (fun v : ℝ => ‖ker4 ((c : ℂ) + (v : ℂ) * Complex.I)‖) :=
    continuous_iff_continuousAt.mpr fun v => (ker4_diff
      (fun h => hc0 (by have := congrArg Complex.re h; simpa using this))
      (fun h => hc2 (by have := congrArg Complex.re h; simp at this; linarith))
      (fun h => hc4 (by have := congrArg Complex.re h; simp at this; linarith))
      (fun h => hc6 (by have := congrArg Complex.re h; simp at this; linarith))).continuousAt.comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt) |>.norm
  have hdom : Integrable (fun v : ℝ => (48 / d ^ 2) * (d ^ 2 + v ^ 2)⁻¹) volume := by
    refine ((integrable_inv_one_add_sq.comp_div hd.ne').const_mul (48 / d ^ 4)).congr
      (Filter.Eventually.of_forall fun v => by field_simp [hd.ne'])
  exact hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ker4_vert_pt_bound hd le_rfl)

lemma ker4_edge_tail_bound {B : ℝ} (hB : 8 ≤ B) :
    ∫ v : ℝ, ‖ker4 ((B : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 48 * Real.pi / (B - 6) ^ 3 ∧
    ∫ v : ℝ, ‖ker4 ((-B : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 48 * Real.pi / (B - 6) ^ 3 := by
  have haux : ∀ c : ℝ, B - 6 ≤ min |c| (min |c + 2| (min |c + 4| |c + 6|)) →
      ∫ v : ℝ, ‖ker4 ((c : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 48 * Real.pi / (B - 6) ^ 3 := fun c hc => by
    set d : ℝ := B - 6
    have hd : 0 < d := by dsimp only [d]; linarith
    have hdom : Integrable (fun v : ℝ => (48 / d ^ 2) * (d ^ 2 + v ^ 2)⁻¹) volume :=
      ((integrable_inv_one_add_sq.comp_div hd.ne').const_mul (48 / d ^ 4)).congr
        (Filter.Eventually.of_forall fun v => by field_simp [hd.ne'])
    have hval : ∫ v : ℝ, (48 / d ^ 2) * (d ^ 2 + v ^ 2)⁻¹ = 48 * Real.pi / d ^ 3 := by
      have heq : (fun v : ℝ => (48 / d ^ 2) * (d ^ 2 + v ^ 2)⁻¹) =
          fun v => (48 / d ^ 4) * (1 + (v / d) ^ 2)⁻¹ := funext fun v => by field_simp [hd.ne']
      rw [heq, integral_const_mul, Measure.integral_comp_div (fun u : ℝ => (1 + u ^ 2)⁻¹) d,
        abs_of_pos hd, smul_eq_mul, integral_univ_inv_one_add_sq]
      field_simp [hd.ne']
    exact (integral_mono
      (ker4_integrable_vert
        (by intro h; have := hc.trans (min_le_left _ _); rw [h, abs_zero] at this; linarith)
        (by intro h; have := hc.trans ((min_le_right _ _).trans (min_le_left _ _)); rw [show c + 2 = 0 by linarith, abs_zero] at this; linarith)
        (by intro h; have := hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); rw [show c + 4 = 0 by linarith, abs_zero] at this; linarith)
        (by intro h; have := hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))); rw [show c + 6 = 0 by linarith, abs_zero] at this; linarith))
      hdom fun v => ker4_vert_pt_bound hd hc).trans_eq hval
  refine ⟨haux B ?_, haux (-B) ?_⟩
  · refine le_min (by rw [abs_of_pos (by linarith)]; linarith)
      (le_min (by rw [abs_of_pos (by linarith)]; linarith)
        (le_min (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)))
  · refine le_min (by rw [abs_of_neg (by linarith)]; linarith)
      (le_min (by rw [abs_of_neg (by linarith)]; linarith)
        (le_min (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)))

lemma ker4_horiz_norm_le {w : ℂ} {R : ℝ} (hR : 8 ≤ R) (him : R ≤ |w.im|) :
    ‖ker4 w‖ ≤ 48 / (R - 6) ^ 4 := by
  have hlb : ∀ r : ℝ, R - 6 ≤ ‖w + (r : ℂ)‖ := fun r => by
    have := Complex.abs_im_le_norm (w + (r : ℂ))
    rw [show (w + (r : ℂ)).im = w.im by simp] at this; linarith
  have h0 : R - 6 ≤ ‖w‖ := by simpa using hlb 0
  have h2 : R - 6 ≤ ‖w + 2‖ := by simpa using hlb 2
  have h4 : R - 6 ≤ ‖w + 4‖ := by simpa using hlb 4
  have h6 : R - 6 ≤ ‖w + 6‖ := by simpa using hlb 6
  have hR6 : 0 < R - 6 := by linarith
  rw [ker4_norm_eq]
  refine div_le_div_of_nonneg_left (by norm_num) (pow_pos hR6 4) ?_
  have hm1 : (R - 6) ^ 2 ≤ ‖w‖ * ‖w + 2‖ := by
    rw [sq]; exact mul_le_mul h0 h2 hR6.le (norm_nonneg _)
  have hm2 : (R - 6) ^ 2 ≤ ‖w + 4‖ * ‖w + 6‖ := by
    rw [sq]; exact mul_le_mul h4 h6 hR6.le (norm_nonneg _)
  calc (R - 6) ^ 4 = (R - 6) ^ 2 * (R - 6) ^ 2 := by ring
    _ ≤ (‖w‖ * ‖w + 2‖) * (‖w + 4‖ * ‖w + 6‖) := mul_le_mul hm1 hm2 (by positivity) (by positivity)
    _ = ‖w‖ * ‖w + 2‖ * ‖w + 4‖ * ‖w + 6‖ := by ring

private lemma tendsto_div_add {p c a : ℂ} (h : p + c ≠ 0) :
    Tendsto (fun z : ℂ => a / (z + c)) (𝓝[≠] p) (𝓝 (a / (p + c))) :=
  (tendsto_const_nhds (x := a)).div
    ((continuousAt_id.tendsto.mono_left (nhdsWithin_le_nhds (s := ({p}ᶜ)))).add (tendsto_const_nhds (x := c))) h

lemma ker4_res_0 : Tendsto (fun z : ℂ => ker4 z - 1 / z) (𝓝[≠] (0 : ℂ)) (𝓝 (-3 / 2 + 3 / 4 - 1 / 6 : ℂ)) := by
  have ht := ((tendsto_div_add (p := 0) (c := 2) (a := -3) (by norm_num)).add
    (tendsto_div_add (p := 0) (c := 4) (a := 3) (by norm_num))).sub
    (tendsto_div_add (p := 0) (c := 6) (a := 1) (by norm_num))
  rw [show (-3 : ℂ) / (0 + 2) + 3 / (0 + 4) - 1 / (0 + 6) = -3 / 2 + 3 / 4 - 1 / 6 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ -2)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ -4)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ -6))] with z h0 h2 h4 h6
  rw [Set.mem_compl_singleton_iff] at h0
  rw [ker4_pf h0 (fun h => h2 (by linear_combination h)) (fun h => h4 (by linear_combination h))
    (fun h => h6 (by linear_combination h))]; ring

private lemma ker4_res_m2 : Tendsto (fun z : ℂ => ker4 z - (-3) / (z - (-2))) (𝓝[≠] (-2 : ℂ)) (𝓝 (1 / (-2) + 3 / 2 - 1 / 4 : ℂ)) := by
  have ht := ((tendsto_div_add (p := -2) (c := 0) (a := 1) (by norm_num)).add
    (tendsto_div_add (p := -2) (c := 4) (a := 3) (by norm_num))).sub
    (tendsto_div_add (p := -2) (c := 6) (a := 1) (by norm_num))
  rw [show (1 : ℂ) / (-2 + 0) + 3 / (-2 + 4) - 1 / (-2 + 6) = 1 / (-2) + 3 / 2 - 1 / 4 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (-2 : ℂ)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-2 : ℂ) ≠ 0)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-2 : ℂ) ≠ -4)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-2 : ℂ) ≠ -6))] with z h2 h0 h4 h6
  rw [Set.mem_compl_singleton_iff] at h2
  rw [ker4_pf h0 (fun h => h2 (by linear_combination h)) (fun h => h4 (by linear_combination h))
    (fun h => h6 (by linear_combination h))]; ring

private lemma ker4_res_m4 : Tendsto (fun z : ℂ => ker4 z - 3 / (z - (-4))) (𝓝[≠] (-4 : ℂ)) (𝓝 (1 / (-4) - 3 / (-2) - 1 / 2 : ℂ)) := by
  have ht := ((tendsto_div_add (p := -4) (c := 0) (a := 1) (by norm_num)).sub
    (tendsto_div_add (p := -4) (c := 2) (a := 3) (by norm_num))).sub
    (tendsto_div_add (p := -4) (c := 6) (a := 1) (by norm_num))
  rw [show (1 : ℂ) / (-4 + 0) - 3 / (-4 + 2) - 1 / (-4 + 6) = 1 / (-4) - 3 / (-2) - 1 / 2 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (-4 : ℂ)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-4 : ℂ) ≠ 0)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-4 : ℂ) ≠ -2)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-4 : ℂ) ≠ -6))] with z h4 h0 h2 h6
  rw [Set.mem_compl_singleton_iff] at h4
  rw [ker4_pf h0 (fun h => h2 (by linear_combination h)) (fun h => h4 (by linear_combination h))
    (fun h => h6 (by linear_combination h))]; ring

private lemma ker4_res_m6 : Tendsto (fun z : ℂ => ker4 z - (-1) / (z - (-6))) (𝓝[≠] (-6 : ℂ)) (𝓝 (1 / (-6) - 3 / (-4) + 3 / (-2) : ℂ)) := by
  have ht := ((tendsto_div_add (p := -6) (c := 0) (a := 1) (by norm_num)).sub
    (tendsto_div_add (p := -6) (c := 2) (a := 3) (by norm_num))).add
    (tendsto_div_add (p := -6) (c := 4) (a := 3) (by norm_num))
  rw [show (1 : ℂ) / (-6 + 0) - 3 / (-6 + 2) + 3 / (-6 + 4) = 1 / (-6) - 3 / (-4) + 3 / (-2) by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (-6 : ℂ)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-6 : ℂ) ≠ 0)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-6 : ℂ) ≠ -2)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-6 : ℂ) ≠ -4))] with z h6 h0 h2 h4
  rw [Set.mem_compl_singleton_iff] at h6
  rw [ker4_pf h0 (fun h => h2 (by linear_combination h)) (fun h => h4 (by linear_combination h))
    (fun h => h6 (by linear_combination h))]; ring

lemma kernel4_mellin_inv {y : ℝ} (hy : 0 < y) :
    (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, ker4 ((2 : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) =
      if 1 < y then (((1 - y ^ (-(2 : ℝ))) ^ 3 : ℝ) : ℂ) else 0 := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hshift_line : ∀ {a b : ℝ}, a < b → ∀ R : ℝ, 1 ≤ R →
      (∀ z ∈ Set.uIcc a b ×ℂ Set.uIcc (-R) R, z ≠ 0 ∧ z ≠ -2 ∧ z ≠ -4 ∧ z ≠ -6) →
      (∫ v in (-R)..R, ker4 ((b : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((b : ℂ) + (v : ℂ) * Complex.I)) -
      (∫ v in (-R)..R, ker4 ((a : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I)) =
      Complex.I * ((∫ x in a..b, ker4 ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) * (y : ℂ) ^ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ x in a..b, ker4 ((x : ℂ) + (R : ℂ) * Complex.I) * (y : ℂ) ^ ((x : ℂ) + (R : ℂ) * Complex.I))) := by
    intro a b hab R hR hno
    let f : ℂ → ℂ := fun z => ker4 z * (y : ℂ) ^ z
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (a + (-R) * Complex.I) (b + R * Complex.I)
      fun z hz => by
        have hm := hno z (by simpa using hz)
        exact ((ker4_diff hm.1 (by intro h; exact hm.2.1 (by linear_combination h))
          (by intro h; exact hm.2.2.1 (by linear_combination h))
          (by intro h; exact hm.2.2.2 (by linear_combination h))).fun_mul
          (differentiableAt_id.const_cpow (Or.inl hy_ne))).differentiableWithinAt
    simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.neg_im,
      Complex.mul_im, zero_add, neg_zero, smul_eq_mul] at h0
    have h1 := congrArg (Complex.I * ·) h0
    simp only [mul_add, mul_sub, mul_zero, ← mul_assoc, Complex.I_mul_I, neg_one_mul] at h1
    dsimp only [f] at h1
    linear_combination -h1
  have hhoriz : ∀ (a b : ℝ), a ≤ b → ∀ R : ℝ, 8 ≤ R →
      ‖∫ x in a..b, ker4 ((x : ℂ) + (R : ℂ) * Complex.I) * (y : ℂ) ^ ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤
        (b - a) * (48 / (R - 6) ^ 4) * max (y ^ a) (y ^ b) ∧
      ‖∫ x in a..b, ker4 ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) * (y : ℂ) ^ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖ ≤
        (b - a) * (48 / (R - 6) ^ 4) * max (y ^ a) (y ^ b) := fun a b hab R hR => by
    have hbd : ∀ sgn : ℝ, |sgn| = 1 →
        ‖∫ x in a..b, ker4 ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) * (y : ℂ) ^ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤
          (b - a) * (48 / (R - 6) ^ 4) * max (y ^ a) (y ^ b) := fun sgn hsgn => by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun x : ℝ => ker4 ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) * (y : ℂ) ^ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I))
        (C := (48 / (R - 6) ^ 4) * max (y ^ a) (y ^ b)) fun x hx => by
        rw [Set.uIoc_of_le hab] at hx
        set w : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I
        have hk : ‖ker4 w‖ ≤ 48 / (R - 6) ^ 4 :=
          ker4_horiz_norm_le hR (by rw [show w.im = sgn * R by simp [w], abs_mul, hsgn, one_mul, abs_of_pos (by linarith)])
        have hyp : ‖(y : ℂ) ^ w‖ ≤ max (y ^ a) (y ^ b) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, show w.re = x by simp [w]]
          rcases le_or_gt 1 y with hy1 | hy1
          · exact (Real.rpow_le_rpow_of_exponent_le hy1 hx.2).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le hx.1.le).trans (le_max_left _ _)
        rw [norm_mul (ker4 w)]; exact mul_le_mul hk hyp (norm_nonneg _) (div_nonneg (by norm_num) (pow_nonneg (by linarith) 4))
      rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at h1; linarith [mul_comm ((48 / (R - 6) ^ 4) * max (y ^ a) (y ^ b)) (b - a)]
    exact ⟨by simpa using hbd 1 (by simp), by simpa using hbd (-1) (by simp)⟩
  have hline_int : ∀ c : ℝ, c ≠ 0 → c ≠ -2 → c ≠ -4 → c ≠ -6 →
      Integrable (fun v : ℝ => ker4 ((c : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((c : ℂ) + (v : ℂ) * Complex.I)) volume :=
    fun c h0 h2 h4 h6 => by
      refine ((ker4_integrable_vert h0 h2 h4 h6).mul_const (y ^ c)).mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
      · exact (continuous_iff_continuousAt.mpr fun v =>
          ((ker4_diff (fun h => h0 (by have := congrArg Complex.re h; simpa using this))
            (fun h => h2 (by have := congrArg Complex.re h; simp at this; linarith))
            (fun h => h4 (by have := congrArg Complex.re h; simp at this; linarith))
            (fun h => h6 (by have := congrArg Complex.re h; simp at this; linarith))).fun_mul
            (differentiableAt_id.const_cpow (Or.inl hy_ne))).continuousAt.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, show ((c : ℂ) + (v : ℂ) * Complex.I).re = c by simp]
  have hline_eq : ∀ {a b : ℝ}, a < b →
      (∀ x ∈ Set.Icc a b, x ≠ 0 ∧ x ≠ -2 ∧ x ≠ -4 ∧ x ≠ -6) →
      (∫ v : ℝ, ker4 ((b : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((b : ℂ) + (v : ℂ) * Complex.I)) =
      (∫ v : ℝ, ker4 ((a : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I)) := by
    intro a b hab hno
    have ha := hno a ⟨le_rfl, hab.le⟩; have hb := hno b ⟨hab.le, le_rfl⟩
    have hlim_b := intervalIntegral_tendsto_integral (hline_int b hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    have hlim_a := intervalIntegral_tendsto_integral (hline_int a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    have hlim_0 : Tendsto (fun n : ℕ =>
        (∫ v in (-(n : ℝ))..(n : ℝ), ker4 ((b : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((b : ℂ) + (v : ℂ) * Complex.I)) -
        (∫ v in (-(n : ℝ))..(n : ℝ), ker4 ((a : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I)))
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' (a := fun n : ℕ =>
        2 * (b - a) * (48 / ((n : ℝ) - 6) ^ 4) * max (y ^ a) (y ^ b)) ?_ ?_)
      · filter_upwards [eventually_ge_atTop 8] with n hn
        have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [hshift_line hab (n : ℝ) (by linarith) fun z hz => by
          simp only [Complex.mem_reProdIm, Set.uIcc_of_le hab.le] at hz
          have hn4 := hno z.re hz.1
          exact ⟨fun h => hn4.1 (by rw [h]; simp), fun h => hn4.2.1 (by rw [h]; simp),
            fun h => hn4.2.2.1 (by rw [h]; simp), fun h => hn4.2.2.2 (by rw [h]; simp)⟩]
        rw [norm_mul, Complex.norm_I, one_mul, norm_norm]
        have ⟨h1, h2⟩ := hhoriz a b hab.le (n : ℝ) hnR
        have hns := norm_sub_le
          (∫ x in a..b, ker4 ((x : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) * Complex.I) * (y : ℂ) ^ ((x : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) * Complex.I))
          (∫ x in a..b, ker4 ((x : ℂ) + ((n : ℝ) : ℂ) * Complex.I) * (y : ℂ) ^ ((x : ℂ) + ((n : ℝ) : ℂ) * Complex.I))
        simp only [Complex.ofReal_neg, Complex.ofReal_natCast] at h1 h2 hns ⊢
        linarith
      · have h0 : Tendsto (fun n : ℕ => ((n : ℝ) - 6)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-6) tendsto_natCast_atTop_atTop)
        simpa [div_eq_mul_inv, inv_pow] using (((h0.pow 4).const_mul (48 : ℝ)).const_mul (2 * (b - a))).mul_const (max (y ^ a) (y ^ b))
    exact sub_eq_zero.mp (tendsto_nhds_unique (hlim_b.sub hlim_a) hlim_0)
  have htail_bd : ∀ sgn : ℝ, |sgn| = 1 → (∀ x : ℝ, 8 ≤ x → y ^ (sgn * x) ≤ 1) →
      Tendsto (fun n : ℕ =>
        ∫ v : ℝ, ker4 (((sgn * ((n + 8 : ℕ) : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) *
          (y : ℂ) ^ (((sgn * ((n + 8 : ℕ) : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I)) atTop (𝓝 0) := fun sgn hsgn hyb => by
    have hlim : Tendsto (fun n : ℕ => 48 * Real.pi / (((n + 8 : ℕ) : ℝ) - 6) ^ 3) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (((n + 8 : ℕ) : ℝ) - 6)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-6)
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 8)))
      simpa [div_eq_mul_inv, inv_pow] using (h0.pow 3).const_mul (48 * Real.pi)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim)
    have hB : (8 : ℝ) ≤ (n + 8 : ℕ) := by exact_mod_cast (by omega : 8 ≤ n + 8)
    set c : ℝ := sgn * ((n + 8 : ℕ) : ℝ)
    have hc_abs : |c| = ((n + 8 : ℕ) : ℝ) := by dsimp only [c]; rw [abs_mul, hsgn, one_mul, abs_of_nonneg (by positivity)]
    have hc0 : c ≠ 0 := fun h => by rw [h, abs_zero] at hc_abs; linarith
    have hc2 : c ≠ -2 := fun h => by rw [h] at hc_abs; norm_num at hc_abs; linarith
    have hc4 : c ≠ -4 := fun h => by rw [h] at hc_abs; norm_num at hc_abs; linarith
    have hc6 : c ≠ -6 := fun h => by rw [h] at hc_abs; norm_num at hc_abs; linarith
    have hside : ∫ v : ℝ, ‖ker4 ((c : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 48 * Real.pi / (((n + 8 : ℕ) : ℝ) - 6) ^ 3 := by
      rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl
      · simpa [c] using (ker4_edge_tail_bound hB).1
      · simpa [c] using (ker4_edge_tail_bound hB).2
    calc ‖∫ v : ℝ, ker4 ((c : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((c : ℂ) + (v : ℂ) * Complex.I)‖
        ≤ ∫ v : ℝ, ‖ker4 ((c : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((c : ℂ) + (v : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ, ‖ker4 ((c : ℂ) + (v : ℂ) * Complex.I)‖ :=
          integral_mono (hline_int c hc0 hc2 hc4 hc6).norm (ker4_integrable_vert hc0 hc2 hc4 hc6) fun v => by
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, show ((c : ℂ) + (v : ℂ) * Complex.I).re = c by simp]
            exact mul_le_of_le_one_right (norm_nonneg _) (hyb _ hB)
      _ ≤ _ := hside
  split_ifs with hy1
  · have hpole : ∀ {a b k : ℝ} {res : ℂ}, a < k → k < b →
        (∀ x ∈ Set.Icc a b, x ≠ k → x ≠ 0 ∧ x ≠ -2 ∧ x ≠ -4 ∧ x ≠ -6) →
        (∃ L : ℂ, Tendsto (fun z => ker4 z - res / (z - (k : ℂ))) (𝓝[≠] (k : ℂ)) (𝓝 L)) →
        (∫ v : ℝ, ker4 ((b : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((b : ℂ) + (v : ℂ) * Complex.I)) -
        (∫ v : ℝ, ker4 ((a : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I)) =
        2 * Real.pi * (res * (y : ℂ) ^ (k : ℂ)) := by
      intro a b k res hak hkb hno ⟨L, hL⟩
      have ha := hno a ⟨le_rfl, (hak.trans hkb).le⟩ hak.ne
      have hb := hno b ⟨(hak.trans hkb).le, le_rfl⟩ hkb.ne'
      have hlim_b := intervalIntegral_tendsto_integral (hline_int b hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
      have hlim_a := intervalIntegral_tendsto_integral (hline_int a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
      have hderiv_y : HasDerivAt (fun z : ℂ => (y : ℂ) ^ z) (Complex.log (y : ℂ) * (y : ℂ) ^ (k : ℂ)) (k : ℂ) := by
        have heq : (fun z : ℂ => (y : ℂ) ^ z) = fun z => Complex.exp (Complex.log (y : ℂ) * z) := by
          ext z; rw [Complex.cpow_def_of_ne_zero hy_ne]
        rw [heq]; refine ((hasDerivAt_id (k : ℂ)).const_mul (Complex.log (y : ℂ)) |>.cexp).congr_deriv ?_
        rw [← Complex.cpow_def_of_ne_zero hy_ne, show id (k : ℂ) = (k : ℂ) from rfl]; ring
      have htend_tot : Tendsto (fun z => ker4 z * (y : ℂ) ^ z - (res * (y : ℂ) ^ (k : ℂ)) / (z - (k : ℂ)))
          (𝓝[≠] (k : ℂ)) (𝓝 (L * (y : ℂ) ^ (k : ℂ) + res * (Complex.log (y : ℂ) * (y : ℂ) ^ (k : ℂ)))) := by
        have ht1 := hL.mul ((continuousAt_id.const_cpow (Or.inl hy_ne)).tendsto.mono_left nhdsWithin_le_nhds)
        have hsub_t : Tendsto (fun z : ℂ => z - (k : ℂ)) (𝓝[≠] (k : ℂ)) (𝓝[≠] (0 : ℂ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun z : ℂ => z - (k : ℂ)) ?_ ?_
          · have h := ((continuousAt_id (x := (k : ℂ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {(k : ℂ)}ᶜ))).sub (tendsto_const_nhds (x := (k : ℂ)))
            rwa [id_eq, sub_self] at h
          · filter_upwards [self_mem_nhdsWithin (a := (k : ℂ))] with z hz he
            exact (Set.mem_compl_singleton_iff.mp hz) (by have he' : z - (k : ℂ) = 0 := Set.mem_singleton_iff.mp he; linear_combination he')
        have ht2 := (hderiv_y.tendsto_slope_zero.comp hsub_t).const_mul res
        refine (ht1.add ht2).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun z hz => ?_)
        have hne : z - (k : ℂ) ≠ 0 := sub_ne_zero.mpr hz
        dsimp only [Function.comp_apply, id_eq, smul_eq_mul]
        rw [show (k : ℂ) + (z - (k : ℂ)) = z by ring]; field_simp [hne]; ring
      have hlim_r : Tendsto (fun n : ℕ =>
          (∫ v in (-(n : ℝ))..(n : ℝ), ker4 ((b : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((b : ℂ) + (v : ℂ) * Complex.I)) -
          (∫ v in (-(n : ℝ))..(n : ℝ), ker4 ((a : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I)) -
          2 * Real.pi * (res * (y : ℂ) ^ (k : ℂ))) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' (a := fun n : ℕ =>
          2 * (b - a) * (48 / ((n : ℝ) - 6) ^ 4) * max (y ^ a) (y ^ b)) ?_ ?_)
        · filter_upwards [eventually_ge_atTop 8] with n hn
          have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hrr := rect_res_simple_pole (f := fun z => ker4 z * (y : ℂ) ^ z)
            (a := a) (b := b) (c := -(n : ℝ)) (d := (n : ℝ)) (p := (k : ℂ))
            (r := res * (y : ℂ) ^ (k : ℂ)) (by simpa using hak) (by simpa using hkb)
            (by simp; linarith) (by simp; linarith)
            (fun z hz hzn => by
              simp only [Complex.mem_reProdIm, Set.uIcc_of_le (hak.trans hkb).le] at hz
              have hxr : z.re ≠ k ∨ z.im ≠ 0 := by
                by_contra hc; push Not at hc; exact hzn (Complex.ext hc.1 hc.2)
              have hne : z ≠ 0 ∧ z ≠ -2 ∧ z ≠ -4 ∧ z ≠ -6 := by
                rcases hxr with hre | him
                · have h4 := hno z.re hz.1 hre
                  exact ⟨fun h => h4.1 (by rw [h]; simp), fun h => h4.2.1 (by rw [h]; simp),
                    fun h => h4.2.2.1 (by rw [h]; simp), fun h => h4.2.2.2 (by rw [h]; simp)⟩
                · exact ⟨fun h => him (by rw [h]; simp), fun h => him (by rw [h]; simp),
                    fun h => him (by rw [h]; simp), fun h => him (by rw [h]; simp)⟩
              exact (ker4_diff hne.1 (by intro h; exact hne.2.1 (by linear_combination h))
                (by intro h; exact hne.2.2.1 (by linear_combination h))
                (by intro h; exact hne.2.2.2 (by linear_combination h))).fun_mul
                (differentiableAt_id.const_cpow (Or.inl hy_ne)))
            htend_tot
          have hI := congrArg (-Complex.I * ·) hrr
          simp only [mul_add, mul_sub, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at hI
          have hI_rhs : -(Complex.I * 2 * (Real.pi : ℂ) * Complex.I * res * (y : ℂ) ^ (k : ℂ)) =
              2 * (Real.pi : ℂ) * (res * (y : ℂ) ^ (k : ℂ)) := by
            calc -(Complex.I * 2 * (Real.pi : ℂ) * Complex.I * res * (y : ℂ) ^ (k : ℂ))
                = -(Complex.I * Complex.I) * (2 * (Real.pi : ℂ) * (res * (y : ℂ) ^ (k : ℂ))) := by ring
              _ = 2 * (Real.pi : ℂ) * (res * (y : ℂ) ^ (k : ℂ)) := by rw [Complex.I_mul_I]; ring
          rw [hI_rhs] at hI
          have heq_I : (∫ v in (-(n : ℝ))..(n : ℝ), ker4 ((b : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((b : ℂ) + (v : ℂ) * Complex.I)) -
              (∫ v in (-(n : ℝ))..(n : ℝ), ker4 ((a : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I)) -
              2 * Real.pi * (res * (y : ℂ) ^ (k : ℂ)) =
              Complex.I * ((∫ x in a..b, ker4 ((x : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) * Complex.I) * (y : ℂ) ^ ((x : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) * Complex.I)) -
                (∫ x in a..b, ker4 ((x : ℂ) + ((n : ℝ) : ℂ) * Complex.I) * (y : ℂ) ^ ((x : ℂ) + ((n : ℝ) : ℂ) * Complex.I))) := by
            linear_combination hI
          rw [heq_I, norm_mul, Complex.norm_I, one_mul, norm_norm]
          have ⟨h1, h2⟩ := hhoriz a b (hak.trans hkb).le (n : ℝ) hnR
          have hns := norm_sub_le
            (∫ x in a..b, ker4 ((x : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) * Complex.I) * (y : ℂ) ^ ((x : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) * Complex.I))
            (∫ x in a..b, ker4 ((x : ℂ) + ((n : ℝ) : ℂ) * Complex.I) * (y : ℂ) ^ ((x : ℂ) + ((n : ℝ) : ℂ) * Complex.I))
          simp only [Complex.ofReal_neg, Complex.ofReal_natCast] at h1 h2 hns ⊢
          linarith
        · have h0 : Tendsto (fun n : ℕ => ((n : ℝ) - 6)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-6) tendsto_natCast_atTop_atTop)
          simpa [div_eq_mul_inv, inv_pow] using (((h0.pow 4).const_mul (48 : ℝ)).const_mul (2 * (b - a))).mul_const (max (y ^ a) (y ^ b))
      exact sub_eq_zero.mp (tendsto_nhds_unique ((hlim_b.sub hlim_a).sub_const _) hlim_r)
    have h0 := hpole (a := -1) (b := 2) (k := 0) (res := 1) (by norm_num) (by norm_num)
      (fun x hx hne => ⟨hne, by linarith [hx.1], by linarith [hx.1], by linarith [hx.1]⟩)
      ⟨-3 / 2 + 3 / 4 - 1 / 6, by simpa using ker4_res_0⟩
    have h2 := hpole (a := -3) (b := -1) (k := -2) (res := -3) (by norm_num) (by norm_num)
      (fun x hx hne => ⟨by linarith [hx.2], hne, by linarith [hx.1], by linarith [hx.1]⟩)
      ⟨1 / (-2) + 3 / 2 - 1 / 4, by simpa using ker4_res_m2⟩
    have h4 := hpole (a := -5) (b := -3) (k := -4) (res := 3) (by norm_num) (by norm_num)
      (fun x hx hne => ⟨by linarith [hx.2], by linarith [hx.2], hne, by linarith [hx.1]⟩)
      ⟨1 / (-4) - 3 / (-2) - 1 / 2, by simpa using ker4_res_m4⟩
    have h6 : ∀ B : ℝ, 8 ≤ B →
        (∫ v : ℝ, ker4 ((-5 : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((-5 : ℂ) + (v : ℂ) * Complex.I)) -
        (∫ v : ℝ, ker4 ((-B : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((-B : ℂ) + (v : ℂ) * Complex.I)) =
        2 * Real.pi * ((-1 : ℂ) * (y : ℂ) ^ (-6 : ℂ)) := fun B hB =>
      hpole (a := -B) (b := -5) (k := -6) (res := -1) (by linarith) (by norm_num)
        (fun x hx hne => ⟨by linarith [hx.2], by linarith [hx.2], by linarith [hx.2], hne⟩)
        ⟨1 / (-6) - 3 / (-4) + 3 / (-2), by simpa using ker4_res_m6⟩
    have htail := htail_bd (-1) (by simp) fun x hx => Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
    have hsum_eq : (∫ v : ℝ, ker4 ((2 : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I)) =
        2 * Real.pi * (1 * (y : ℂ) ^ (0 : ℂ) + (-3) * (y : ℂ) ^ (-2 : ℂ) + 3 * (y : ℂ) ^ (-4 : ℂ) + (-1) * (y : ℂ) ^ (-6 : ℂ)) := by
      have hconst : Tendsto (fun n : ℕ =>
          (∫ v : ℝ, ker4 ((2 : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I)) -
          (∫ v : ℝ, ker4 ((((-1 : ℝ) * ((n + 8 : ℕ) : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) *
            (y : ℂ) ^ ((((-1 : ℝ) * ((n + 8 : ℕ) : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I))) atTop
          (𝓝 (2 * Real.pi * (1 * (y : ℂ) ^ (0 : ℂ) + (-3) * (y : ℂ) ^ (-2 : ℂ) + 3 * (y : ℂ) ^ (-4 : ℂ) + (-1) * (y : ℂ) ^ (-6 : ℂ)))) := by
        refine tendsto_const_nhds.congr fun n => ?_
        have h6n := h6 (n + 8 : ℕ) (by exact_mod_cast (by omega : 8 ≤ n + 8))
        have hcast : (((-1 : ℝ) * ((n + 8 : ℕ) : ℝ) : ℝ) : ℂ) = -(((n + 8 : ℕ) : ℝ) : ℂ) := by push_cast; ring
        rw [hcast]
        have h0' : (∫ v : ℝ, ker4 (2 + (v : ℂ) * Complex.I) * (y : ℂ) ^ (2 + (v : ℂ) * Complex.I)) -
            (∫ v : ℝ, ker4 (-1 + (v : ℂ) * Complex.I) * (y : ℂ) ^ (-1 + (v : ℂ) * Complex.I)) =
            2 * Real.pi * (1 * (y : ℂ) ^ (0 : ℂ)) := by simpa using h0
        have h2' : (∫ v : ℝ, ker4 (-1 + (v : ℂ) * Complex.I) * (y : ℂ) ^ (-1 + (v : ℂ) * Complex.I)) -
            (∫ v : ℝ, ker4 (-3 + (v : ℂ) * Complex.I) * (y : ℂ) ^ (-3 + (v : ℂ) * Complex.I)) =
            2 * Real.pi * ((-3) * (y : ℂ) ^ (-2 : ℂ)) := by simpa using h2
        have h4' : (∫ v : ℝ, ker4 (-3 + (v : ℂ) * Complex.I) * (y : ℂ) ^ (-3 + (v : ℂ) * Complex.I)) -
            (∫ v : ℝ, ker4 (-5 + (v : ℂ) * Complex.I) * (y : ℂ) ^ (-5 + (v : ℂ) * Complex.I)) =
            2 * Real.pi * (3 * (y : ℂ) ^ (-4 : ℂ)) := by simpa using h4
        linear_combination -(h0' + h2' + h4' + h6n)
      simpa using tendsto_nhds_unique (tendsto_const_nhds.sub htail) hconst
    rw [hsum_eq]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    rw [show (1 / (2 * Real.pi : ℂ)) * (2 * Real.pi * (1 * (y : ℂ) ^ (0 : ℂ) + (-3) * (y : ℂ) ^ (-2 : ℂ) +
        3 * (y : ℂ) ^ (-4 : ℂ) + (-1) * (y : ℂ) ^ (-6 : ℂ))) =
        1 * (y : ℂ) ^ (0 : ℂ) + (-3) * (y : ℂ) ^ (-2 : ℂ) + 3 * (y : ℂ) ^ (-4 : ℂ) + (-1) * (y : ℂ) ^ (-6 : ℂ)
        by field_simp [hpi]]
    have hcp : ∀ k : ℝ, (y : ℂ) ^ (k : ℂ) = ((y ^ k : ℝ) : ℂ) := fun k => (Complex.ofReal_cpow hy.le k).symm
    have hm2 : (y ^ (-(2 : ℝ))) ^ 2 = y ^ (-(4 : ℝ)) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy.le]; norm_num
    have hm3 : (y ^ (-(2 : ℝ))) ^ 3 = y ^ (-(6 : ℝ)) := by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hy.le]; norm_num
    simp only [Complex.cpow_zero, mul_one, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
      show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num, show (-6 : ℂ) = ((-6 : ℝ) : ℂ) by norm_num, hcp]
    rw [← hm2, ← hm3]; push_cast; ring
  · push Not at hy1
    have htail := htail_bd 1 (by simp) fun x hx => Real.rpow_le_one hy.le hy1 (by linarith)
    have hconst : Tendsto (fun n : ℕ =>
        ∫ v : ℝ, ker4 ((((1 : ℝ) * ((n + 8 : ℕ) : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) *
          (y : ℂ) ^ ((((1 : ℝ) * ((n + 8 : ℕ) : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I)) atTop
        (𝓝 (∫ v : ℝ, ker4 ((2 : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I))) :=
      tendsto_const_nhds.congr fun n => by
        have h := hline_eq (a := 2) (b := ((n + 8 : ℕ) : ℝ))
          (by exact_mod_cast (by omega : 2 < n + 8))
          (fun x hx => ⟨by linarith [hx.1], by linarith [hx.1], by linarith [hx.1], by linarith [hx.1]⟩)
        rw [one_mul]; exact h.symm
    rw [tendsto_nhds_unique hconst htail, mul_zero]

end BH04
end

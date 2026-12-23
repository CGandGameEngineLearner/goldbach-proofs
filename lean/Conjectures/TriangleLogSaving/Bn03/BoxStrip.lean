import Conjectures.TriangleLogSaving.Bn03.BoxRect

/-! Start the box recurrence with an analytic function on a closed rectangle. -/

noncomputable section
namespace WindowBN.Box

open MeasureTheory Set VariationBI

def Agrees (F : ℝ × ℝ → ℂ) (f : ℂ → ℂ) (σ R : ℝ) : Prop :=
  ∀ x t : ℝ, σ ≤ x → x ≤ 4 → |t| ≤ R → F (x,t) = f (vert x t)

variable {F : ℝ × ℝ → ℂ} {f : ℂ → ℂ} {h σ R : ℝ}

/-- A globally continuous representative is convenient for Fubini.
Only its values in the original rectangle enter the estimates. -/
theorem extension (hs : σ ≤ 4) (hR : 0 ≤ R)
    (hc : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → |s.im| ≤ R → ContinuousAt f s) :
    ∃ F : ℝ × ℝ → ℂ, Continuous F ∧ Agrees F f σ R := by
  let g := fun p : ℝ × ℝ => vert (max σ (min 4 p.1)) (max (-R) (min R p.2))
  have hg : Continuous g := by unfold g vert; fun_prop
  refine ⟨fun p => f (g p), continuous_iff_continuousAt.mpr ?_, ?_⟩
  · intro p
    have hf : ContinuousAt f (g p) := by
      apply hc
      · simp only [g, vert_re]
        exact le_max_left _ _
      · simp only [g, vert_re]
        exact max_le hs (min_le_left _ _)
      · simp only [g, vert_im]
        exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    exact hf.comp (hg.continuousAt)
  · intro x t hx hx' ht
    simp only [g, min_eq_right hx', max_eq_right hx, min_eq_right (abs_le.mp ht).2,
      max_eq_right (abs_le.mp ht).1]

theorem avg_eq (hf : Agrees F f σ R) {x t : ℝ}
    (hx : σ ≤ x) (hx' : x ≤ 4) (hh : 0 ≤ h) (ht : |t| + h ≤ R) :
    avg h F (x,t) = (∫ v in t-h..t+h, f (vert x v)) / (2 * (h : ℂ)) := by
  change (∫ v in -h..h, F (x,t+v)) / _ = _
  rw [sub_eq_add_neg, ← intervalIntegral.integral_comp_add_left (fun v => f (vert x v)) t]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  exact hf x (t+v) hx hx' (by linarith [abs_add_le t v, abs_box hh hv])

theorem across_eq (hf : Agrees F f σ R) {x t : ℝ}
    (hx : σ ≤ x) (hx' : x ≤ 4) (ht : |t| ≤ R) :
    across F σ x t = ∫ r in σ..x, f (vert r t) := by
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hx] at hr
  exact hf r t hr.1 (hr.2.trans hx') ht

theorem endpoints {t : ℝ} (hh : 0 ≤ h) (ht : |t| + h ≤ R) :
    |t-h| ≤ R ∧ |t+h| ≤ R := by
  constructor
  · linarith [abs_sub t h, abs_of_nonneg hh]
  · linarith [abs_add_le t h, abs_of_nonneg hh]

theorem rect_initial (hh : 0 ≤ h) (hf : Agrees F f σ R)
    (hd : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → |s.im| ≤ R → DifferentiableAt ℂ f s) :
    rect F σ R h := by
  intro x t hx hx' ht
  obtain ⟨hb,hc⟩ := endpoints hh ht
  have hrect : DifferentiableOn ℂ f
      (uIcc (vert σ (t-h)).re (vert x (t+h)).re ×ℂ
       uIcc (vert σ (t-h)).im (vert x (t+h)).im) := by
    intro s hs
    rw [Complex.mem_reProdIm, vert_re, vert_re, vert_im, vert_im, uIcc_of_le hx,
      uIcc_of_le (by linarith : t-h ≤ t+h)] at hs
    exact (hd s hs.1.1 (hs.1.2.trans hx')
      (abs_le.mpr ⟨(abs_le.mp hb).1.trans hs.2.1, hs.2.2.trans (abs_le.mp hc).2⟩)).differentiableWithinAt
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (vert σ (t-h)) (vert x (t+h)) hrect
  simp only [vert_re, vert_im, smul_eq_mul] at he
  let H := fun u : ℝ => ∫ r in σ..x, f (vert r u)
  let V := fun r : ℝ => ∫ u in t-h..t+h, f (vert r u)
  change H (t-h) - H (t+h) + Complex.I * V x - Complex.I * V σ = 0 at he
  have hv : V x = V σ + Complex.I * (H (t-h) - H (t+h)) := by
    have hi := Complex.I_mul_I
    linear_combination -Complex.I * he + (V x - V σ) * hi
  rw [avg_eq hf hx hx' hh ht, avg_eq hf le_rfl (hx.trans hx') hh ht,
    across_eq hf hx hx' hb, across_eq hf hx hx' hc]
  change V x / (2*(h : ℂ)) =
    V σ / (2*(h : ℂ)) + Complex.I / (2*(h : ℂ)) * (H (t-h) - H (t+h))
  rw [hv]
  ring

theorem norm_den (hh : 0 < h) : ‖2 * (h : ℂ)‖ = 2 * h := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  norm_num

theorem avg_bound (hh : 0 < h) {x t A : ℝ}
    (hb : ∀ v : ℝ, |v| ≤ h → ‖F (x,t+v)‖ ≤ A) : ‖avg h F (x,t)‖ ≤ A := by
  have hi : ‖∫ v in -h..h, F (x,t+v)‖ ≤ A * |h - -h| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun v hv =>
      hb v (abs_box hh.le (uIoc_subset_uIcc hv))
  rw [abs_of_pos (by linarith : 0 < h - -h), show h - -h = 2*h by ring] at hi
  rw [avg, norm_div, norm_den hh, div_le_iff₀ (by positivity : 0 < 2*h)]
  exact hi

theorem across_bound {x t A : ℝ} (hs : 0 < σ) (hx : σ ≤ x) (hx' : x ≤ 4)
    (ha : 0 ≤ A) (hb : ∀ u, σ ≤ u → u ≤ 4 → ‖F (u,t)‖ ≤ A) :
    ‖across F σ x t‖ ≤ A * 4 := by
  have hi : ‖across F σ x t‖ ≤ A * |x - σ| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hx] at hu
    exact hb u hu.1.le (hu.2.trans hx')
  exact hi.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) ha)

end WindowBN.Box
end

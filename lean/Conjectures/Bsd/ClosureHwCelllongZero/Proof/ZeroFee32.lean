import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroSquare32

noncomputable section
namespace FlipHarm.Conductor.ZeroSquare
open MeasureTheory Finset Filter
open scoped RealInnerProductSpace

/-- The frequency integral does not depend on which symmetric power provided
the zeros. This is essential when charging the Walsh coefficients. -/
def density (F G : ℝ → ℂ) (t : ℝ) := ‖F t‖^2 + ‖G t‖^2
def fee (F G : ℝ → ℂ) := ∫ t, weight t * density F G t

lemma density_nonneg (F G : ℝ → ℂ) (t : ℝ) : 0 ≤ density F G t := by
  unfold density
  positivity

lemma density_cont {F G : ℝ → ℂ} (df : ∀ t, HasDerivAt F (G t) t) (cg : Continuous G) :
    Continuous (density F G) := by
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  exact (cf.norm.pow 2).add (cg.norm.pow 2)

/-- Integrate the derivative of (t-γ+1)‖F(t)‖² on [γ-1,γ]. -/
lemma point {F G : ℝ → ℂ} (df : ∀ t, HasDerivAt F (G t) t) (cg : Continuous G) (γ : ℝ) :
    ‖F γ‖^2 ≤ 2 * ∫ t in Set.Ioc (γ-1) γ, density F G t := by
  let u (t : ℝ) := (t - (γ - 1)) * ‖F t‖^2
  let v (t : ℝ) := ‖F t‖^2 + (t - (γ - 1)) * (2 * ⟪F t, G t⟫)
  have du (t : ℝ) : HasDerivAt u (v t) t := by
    simpa only [u,v,one_mul,id_eq,Pi.mul_def] using
      ((hasDerivAt_id' t).sub_const (γ-1)).mul (df t).norm_sq
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have cv : Continuous v := by unfold v;fun_prop
  have cd := density_cont df cg
  have hγ : γ-1 ≤ γ := by linarith
  have ht (t : ℝ) (h : t ∈ Set.Icc (γ-1) γ) : v t ≤ 2 * density F G t := by
    have q : 2 * ⟪F t, G t⟫ ≤ density F G t := by
      unfold density
      nlinarith only [real_inner_le_norm (F t) (G t), sq_nonneg (‖F t‖ - ‖G t‖)]
    have b := (mul_le_mul_of_nonneg_left q (sub_nonneg.mpr h.1)).trans
      (mul_le_of_le_one_left (density_nonneg F G t) (by linarith [h.2]))
    unfold density at b
    unfold v density
    linarith only [b,sq_nonneg ‖G t‖]
  have h := intervalIntegral.integral_mono_on (μ := volume) hγ (cv.intervalIntegrable _ _)
    (((continuous_const (y:=(2:ℝ))).mul cd).intervalIntegrable _ _) ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => du t)
    (cv.intervalIntegrable _ _),intervalIntegral.integral_of_le hγ] at h
  change u γ - u (γ - 1) ≤ ∫ t in Set.Ioc (γ - 1) γ, 2 * density F G t at h
  rw [integral_const_mul] at h
  simpa [u] using h

theorem sample (z : ℝ → ℕ) {A : ℝ}
    (count : Count (fun γ => (z γ:ℝ)) A) {F G : ℝ → ℂ}
    (df : ∀ t, HasDerivAt F (G t) t) (cg : Continuous G)
    (hi : Integrable (fun t => weight t * density F G t)) (s : Finset ℝ) :
    (∑ γ ∈ s, (z γ:ℝ) * ‖F γ‖^2) ≤ 2 * A * fee F G := by
  classical
  let J (γ : ℝ) := Set.Ioc (γ-1) γ
  let W (γ t : ℝ) := (2 * (z γ:ℝ)) * (J γ).indicator (density F G) t
  have hw (γ : ℝ) (_ : γ ∈ s) : Integrable (W γ) := by
    have h : IntegrableOn (density F G) (J γ) :=
      ((density_cont df cg).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr h).const_mul _
  have one (γ : ℝ) (_ : γ ∈ s) : (z γ:ℝ) * ‖F γ‖^2 ≤ ∫ t, W γ t := by
    unfold W J
    rw [integral_const_mul,integral_indicator measurableSet_Ioc]
    exact (mul_le_mul_of_nonneg_left (point df cg γ) (Nat.cast_nonneg _)).trans_eq (by ring)
  apply (sum_le_sum one).trans
  rw [← integral_finsetSum s hw,fee,←integral_const_mul]
  apply integral_mono (integrable_finsetSum s hw) (hi.const_mul _)
  intro t
  let p (γ : ℝ) : Prop := t ∈ J γ
  have hh := count t (s.filter p) (by
    intro γ hγ
    have hp : t ∈ Set.Ioc (γ-1) γ := (mem_filter.mp hγ).2
    exact abs_le.mpr ⟨by linarith [hp.2],by linarith [hp.1]⟩)
  have eq : ∑ γ ∈ s, W γ t = 2 * (∑ γ ∈ s.filter p, (z γ:ℝ)) * density F G t := by
    rw [sum_filter,mul_sum,sum_mul]
    apply sum_congr rfl
    intro γ _
    by_cases h : t ∈ J γ <;> simp [W,h]
  change (∑ γ ∈ s, W γ t) ≤ 2 * A * (weight t * density F G t)
  rw [eq]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
    (density_nonneg F G t)).trans_eq (by ring)

end FlipHarm.Conductor.ZeroSquare
end

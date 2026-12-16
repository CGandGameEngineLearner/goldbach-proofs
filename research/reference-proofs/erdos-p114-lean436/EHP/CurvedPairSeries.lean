module

public import EHP.ExteriorPolarSeries
public import EHP.CurvedRayWeight
public import EHP.SeparatedSeriesIntegral

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate

namespace EHP

def inversePairTerm (a : ℕ → ℂ) (x r θ : ℝ) (jk : ℕ × ℕ) : ℂ :=
  a jk.1*conj (a jk.2)*
    ((r^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ)*
    Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I)

def curvedPairTerm (n : ℕ) (a : ℕ → ℂ) (x τ θ ε : ℝ)
    (jk : ℕ × ℕ) (r : ℝ) : ℂ :=
  if (jk.1 : ZMod n) = (jk.2 : ZMod n) then
    inversePairTerm a x r (θ+ε*Real.arcsin (τ*r)) jk /
      (Real.sqrt (1-(τ*r)^2) : ℂ)
  else 0

theorem inversePairTerm_norm (a : ℕ → ℂ) (x r θ : ℝ) (hr : 0 < r) (jk : ℕ × ℕ) :
    ‖inversePairTerm a x r θ jk‖ =
      ‖a jk.1‖*‖a jk.2‖*r^(x-1)*r^(-(jk.1 : ℝ)*x)*r^(-(jk.2 : ℝ)*x) := by
  simp only [inversePairTerm, norm_mul, norm_conj, norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  have he : r^(x-1)*r^(-(jk.1 : ℝ)*x)*r^(-(jk.2 : ℝ)*x) =
      r^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    ring
  rw [← he]
  ring

theorem curvedPairTerm_measurable (n : ℕ) (a : ℕ → ℂ) (x τ θ ε : ℝ)
    (jk : ℕ × ℕ) : Measurable (curvedPairTerm n a x τ θ ε jk) := by
  unfold curvedPairTerm
  split_ifs
  · unfold inversePairTerm
    fun_prop
  · exact measurable_const

/-- A geometric coefficient majorant works uniformly along the whole
curved arm, including near the square-root endpoint. -/
theorem curvedPairTerm_bound (n : ℕ) (a : ℕ → ℂ) (x τ θ ε s r : ℝ)
    (hx : 0 < x) (hτ : 0 < τ) (hs : 0 < s)
    (hr : s ≤ r) (hrt : r < 1/τ) (jk : ℕ × ℕ) :
    ‖curvedPairTerm n a x τ θ ε jk r‖ ≤
      (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x))*
        ((1/τ)^(x+1)*curvedRayWeight τ 2 r) := by
  have hr0 : 0 < r := hs.trans_le hr
  have hT : 0 < 1/τ := one_div_pos.mpr hτ
  have hy : 0 ≤ τ*r := by positivity
  have hy1 : τ*r < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hrt]
  have hd : 0 < 1-(τ*r)^2 := by nlinarith
  have hg : 0 < Real.sqrt (1-(τ*r)^2) := Real.sqrt_pos.mpr hd
  have hj : r^(-(jk.1 : ℝ)*x) ≤ s^(-(jk.1 : ℝ)*x) :=
    Real.rpow_le_rpow_of_nonpos hs hr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hx.le)
  have hk : r^(-(jk.2 : ℝ)*x) ≤ s^(-(jk.2 : ℝ)*x) :=
    Real.rpow_le_rpow_of_nonpos hs hr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hx.le)
  have hmain : r^(x-1) ≤ (1/τ)^(x+1)*r^(-2 : ℝ) := by
    calc
      _ = r^(x+1)*r^(-2 : ℝ) := by rw [← Real.rpow_add hr0]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hr0.le hrt.le (by linarith)) (Real.rpow_nonneg hr0.le _)
  unfold curvedPairTerm
  split_ifs
  · rw [norm_div, inversePairTerm_norm a x r _ hr0 jk,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
    calc
      _ ≤ (‖a jk.1‖*‖a jk.2‖*((1/τ)^(x+1)*r^(-2 : ℝ))*
          s^(-(jk.1 : ℝ)*x)*s^(-(jk.2 : ℝ)*x))/Real.sqrt (1-(τ*r)^2) := by
        gcongr
      _ = _ := by unfold curvedRayWeight; ring
  · rw [norm_zero]
    unfold curvedRayWeight
    positivity

/-- Termwise integration follows from an explicit summable majorant;
pointwise convergence alone is not used as a substitute. -/
theorem curved_pair_series_integral (n : ℕ) (a : ℕ → ℂ) (x τ θ ε s : ℝ)
    (hx : 0 < x) (hτ : 0 < τ) (hs : 0 < s) (hst : s < 1/τ)
    (ha : Summable (fun j => ‖a j‖*s^(-(j : ℝ)*x)))
    (f : ℝ → ℂ) (hmf : AEStronglyMeasurable f (volume.restrict (Ioo s (1/τ))))
    (hseries : ∀ r ∈ Ioo s (1/τ), HasSum (fun jk => curvedPairTerm n a x τ θ ε jk r) (f r)) :
    IntegrableOn f (Ioo s (1/τ)) ∧
      HasSum (fun jk => ∫ r in Ioo s (1/τ), curvedPairTerm n a x τ θ ε jk r)
        (∫ r in Ioo s (1/τ), f r) := by
  have hprod : Summable (fun jk : ℕ × ℕ =>
      (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x))) :=
    ha.mul_of_nonneg ha (fun j => by positivity) (fun j => by positivity)
  obtain ⟨hiW, _⟩ := curvedRayWeight_integral_bound τ 2 s hτ (by norm_num) hs hst
  have hi : IntegrableOn (fun r => (1/τ)^(x+1)*curvedRayWeight τ 2 r) (Ioo s (1/τ)) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp hiW).mono_set
      Ioo_subset_Ioc_self).const_mul _
  apply separated_series_integral (volume.restrict (Ioo s (1/τ)))
    (fun jk r => curvedPairTerm n a x τ θ ε jk r) f
    (fun jk : ℕ × ℕ => (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x)))
    (fun r => (1/τ)^(x+1)*curvedRayWeight τ 2 r) hprod hi
    (fun jk => (curvedPairTerm_measurable n a x τ θ ε jk).aestronglyMeasurable) hmf
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    intro jk
    exact curvedPairTerm_bound n a x τ θ ε s r hx hτ hs hr.1.le hr.2 jk
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hseries r hr

end EHP

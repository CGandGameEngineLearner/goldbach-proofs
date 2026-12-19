module

public import EHP.ComplexAreaSubstitution
public import EHP.DiskResolventComparison
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section
noncomputable section

open Complex Real Set Metric MeasureTheory
open scoped ENNReal

namespace EHP

private theorem lintegral_scaled_cos (b : ℝ) (hb : 0<b) (f : ℝ → ℝ≥0∞) :
    (∫⁻ v in Ioo (-b) b, f v) = ∫⁻ θ in Ioo (0:ℝ) Real.pi,
      ENNReal.ofReal (b*Real.sin θ)*f (b*Real.cos θ) := by
  have image : (fun θ : ℝ => b*Real.cos θ) '' Ioo 0 Real.pi = Ioo (-b) b := by
    ext v
    constructor
    · rintro ⟨θ,hθ,rfl⟩
      have h0 : (0:ℝ)∈Icc 0 Real.pi := ⟨le_rfl,Real.pi_pos.le⟩
      have hp : Real.pi∈Icc 0 Real.pi := ⟨Real.pi_pos.le,le_rfl⟩
      have hi : θ∈Icc 0 Real.pi := ⟨hθ.1.le,hθ.2.le⟩
      have hl := Real.strictAntiOn_cos hi hp hθ.2
      have hr := Real.strictAntiOn_cos h0 hi hθ.1
      rw [Real.cos_pi] at hl
      rw [Real.cos_zero] at hr
      exact ⟨by nlinarith only [mul_lt_mul_of_pos_left hl hb],
        by nlinarith only [mul_lt_mul_of_pos_left hr hb]⟩
    · rintro ⟨hl,hr⟩
      have hx : -1<v/b ∧ v/b<1 := ⟨(lt_div_iff₀ hb).mpr (by linarith),
        (div_lt_iff₀ hb).mpr (by linarith)⟩
      refine ⟨Real.arccos (v/b),⟨Real.arccos_pos.mpr hx.2,Real.arccos_lt_pi.mpr hx.1⟩,?_⟩
      dsimp only
      rw [Real.cos_arccos hx.1.le hx.2.le]
      field_simp
  have hi : InjOn (fun θ : ℝ => b*Real.cos θ) (Ioo 0 Real.pi) := fun x hx y hy he =>
    Real.strictAntiOn_cos.injOn ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ (mul_left_cancel₀ hb.ne' he)
  have hs := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f:=fun θ : ℝ => b*Real.cos θ) (f':=fun θ => b*(-Real.sin θ))
    (fun θ _ => ((Real.hasDerivAt_cos θ).const_mul b).hasDerivWithinAt) hi f
  rw [image] at hs
  rw [hs]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only
  rw [abs_mul,abs_of_pos hb,abs_neg,abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]

private theorem disk_section (x y : ℝ) (hx : x∈Ioo (-1:ℝ) 1) :
    ((⟨x,y⟩:ℂ)∈ball (0:ℂ) 1) ↔ y∈Ioo (-Real.sqrt (1-x^2)) (Real.sqrt (1-x^2)) := by
  have hpos : 0<1-x^2 := by
    have h := (sq_lt_sq₀ (abs_nonneg x) (by norm_num : (0:ℝ)≤1)).mpr (abs_lt.mpr hx)
    rw [sq_abs,one_pow] at h
    linarith
  rw [mem_ball,dist_zero_right,←sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1),
    Complex.sq_norm,Complex.normSq_apply,one_pow]
  change x*x+y*y<1 ↔ -_ < y ∧ y < _
  rw [←abs_lt,←sq_lt_sq₀ (abs_nonneg y) (Real.sqrt_nonneg _),sq_abs,Real.sq_sqrt hpos.le]
  constructor <;> intro h <;> nlinarith only [h]

private theorem lintegral_disk_vertical (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in ball (0:ℂ) 1, f z) = ∫⁻ x in Ioo (-1:ℝ) 1,
      ∫⁻ y in Ioo (-Real.sqrt (1-x^2)) (Real.sqrt (1-x^2)), f ⟨x,y⟩ := by
  classical
  let D := ball (0:ℂ) 1
  have hh := lintegral_complex_rectangle (univ : Set ℝ) univ MeasurableSet.univ MeasurableSet.univ
    (D.indicator f) (hf.indicator measurableSet_ball)
  have hmk (x y : ℝ) : (x:ℂ)+(y:ℂ)*I=⟨x,y⟩ := (Complex.re_add_im (⟨x,y⟩:ℂ))
  simp only [Set.mem_univ,true_and,Set.ofPred_true,Measure.restrict_univ,hmk] at hh
  rw [←lintegral_indicator measurableSet_ball,hh,←lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro x
  by_cases hx : x∈Ioo (-1:ℝ) 1
  · rw [indicator_of_mem hx,←lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro y
    by_cases hy : y∈Ioo (-Real.sqrt (1-x^2)) (Real.sqrt (1-x^2))
    · rw [indicator_of_mem hy,indicator_of_mem ((disk_section x y hx).mpr hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (mt (disk_section x y hx).mp hy)]
  · rw [indicator_of_notMem hx]
    have he (y : ℝ) : (⟨x,y⟩:ℂ)∉D := by
      intro h
      have hxy : ‖(⟨x,y⟩:ℂ)‖<1 := by simpa [D,mem_ball] using h
      exact hx (abs_lt.mp ((Complex.abs_re_le_norm (⟨x,y⟩:ℂ)).trans_lt hxy))
    simp only [indicator_of_notMem (he _),lintegral_zero]

def angularDiskPoint (θ φ : ℝ) : ℂ := ⟨Real.cos θ,Real.sin θ*Real.cos φ⟩

theorem lintegral_disk_angles (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in ball (0:ℂ) 1, f z) = ∫⁻ θ in Ioo (0:ℝ) Real.pi, ∫⁻ φ in Ioo (0:ℝ) Real.pi,
      ENNReal.ofReal ((Real.sin θ)^2*Real.sin φ)*f (angularDiskPoint θ φ) := by
  rw [lintegral_disk_vertical f hf,lintegral_scaled_cos 1 (by norm_num)]
  simp only [one_mul]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  have hθs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hroot : Real.sqrt (1-(Real.cos θ)^2)=Real.sin θ := by
    rw [←Real.sin_sq,Real.sqrt_sq hθs.le]
  dsimp only
  rw [hroot,lintegral_scaled_cos _ hθs,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro φ _
  dsimp only
  rw [←mul_assoc,←ENNReal.ofReal_mul hθs.le]
  rw [show Real.sin θ*(Real.sin θ*Real.sin φ)=(Real.sin θ)^2*Real.sin φ by ring]
  rfl

theorem angularDiskWeight_at_point {θ φ : ℝ} (hθ : θ∈Ioo (0:ℝ) Real.pi)
    (hφ : φ∈Ioo (0:ℝ) Real.pi) : angularDiskWeight (angularDiskPoint θ φ)=Real.sin φ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have ht := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hsq : 1-‖angularDiskPoint θ φ‖^2 = (Real.sin θ*Real.sin φ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change 1-(Real.cos θ*Real.cos θ+(Real.sin θ*Real.cos φ)*(Real.sin θ*Real.cos φ))=_
    linear_combination -(Real.sin_sq_add_cos_sq θ) - (Real.sin θ)^2*(Real.sin_sq_add_cos_sq φ)
  unfold angularDiskWeight
  rw [hsq,Real.sqrt_sq (mul_nonneg hs.le ht.le)]
  change _/Real.sqrt (1-(Real.cos θ)^2)=_
  rw [←Real.sin_sq,Real.sqrt_sq hs.le]
  field_simp

theorem lintegral_weighted_disk_angles (f : ℂ → ℝ) (hf : Measurable f) :
    (∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z*f z)) =
      ∫⁻ θ in Ioo (0:ℝ) Real.pi, ∫⁻ φ in Ioo (0:ℝ) Real.pi,
        ENNReal.ofReal ((Real.sin θ)^2*(Real.sin φ)^2*f (angularDiskPoint θ φ)) := by
  have hW : Measurable angularDiskWeight := by unfold angularDiskWeight; fun_prop
  rw [lintegral_disk_angles (fun z => ENNReal.ofReal (angularDiskWeight z*f z))
    (ENNReal.measurable_ofReal.comp (hW.mul hf))]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro φ hφ
  dsimp only
  rw [angularDiskWeight_at_point hθ hφ,←ENNReal.ofReal_mul
    (mul_nonneg (sq_nonneg _) (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).le)]
  congr 1
  ring

end EHP

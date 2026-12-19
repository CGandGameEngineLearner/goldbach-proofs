module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Real Finset Set

namespace EHP

def sampledSine (k : ℕ) (v : ℝ) : ℝ :=
  (∑ j ∈ Finset.range k, |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))|)/(k : ℝ)

theorem continuous_sampledSine (k : ℕ) : Continuous (sampledSine k) := by
  unfold sampledSine
  fun_prop

theorem sampledSine_nonneg (k : ℕ) (v : ℝ) : 0 ≤ sampledSine k v := by
  unfold sampledSine
  positivity

theorem sampledSine_periodic (k : ℕ) (hk : 0 < k) :
    Function.Periodic (sampledSine k) Real.pi := by
  intro v
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  let f (j : ℕ) : ℝ := |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))|
  have hshift (j : ℕ) :
      |Real.sin ((v+Real.pi+(j : ℝ)*Real.pi)/(k : ℝ))| = f (j+1) := by
    dsimp [f]
    push_cast
    congr 2
    ring
  have hf : f k = f 0 := by
    dsimp [f]
    rw [show (v+(k : ℝ)*Real.pi)/(k : ℝ) = v/(k : ℝ)+Real.pi by field_simp,
      Real.sin_add_pi, abs_neg]
    simp
  have hs₁ := Finset.sum_range_succ f k
  have hs₂ := Finset.sum_range_succ' f k
  rw [hf] at hs₁
  unfold sampledSine
  simp_rw [hshift]
  change (∑ j ∈ Finset.range k, f (j+1))/(k : ℝ) =
    (∑ j ∈ Finset.range k, f j)/(k : ℝ)
  congr 1
  linarith

theorem sampledSine_formula (k : ℕ) (hk : 0 < k) (v : ℝ)
    (hv : v ∈ Icc (0 : ℝ) Real.pi) :
    sampledSine k v = Real.cos ((v-Real.pi/2)/(k : ℝ)) /
      ((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsin : 0 < Real.sin (Real.pi/(2*(k : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · apply (div_lt_iff₀ (by positivity : 0 < 2*(k : ℝ))).mpr
      nlinarith [Real.pi_pos]
  have habs (j : ℕ) (hj : j ∈ Finset.range k) :
      |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))| =
        Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ)) := by
    apply abs_of_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · apply div_nonneg _ hkR.le
      have hv0 := hv.1
      positivity
    · apply (div_le_iff₀ hkR).mpr
      have hjR : (j : ℝ)+1 ≤ k := by exact_mod_cast (Finset.mem_range.mp hj)
      nlinarith [hv.2, Real.pi_pos]
  have hs := Real.sin_mul_sum_sin k (Real.pi/(k : ℝ)) (v/(k : ℝ))
  have harg (j : ℕ) : Real.pi/(k : ℝ)*(j : ℝ)+v/(k : ℝ) =
      (v+(j : ℝ)*Real.pi)/(k : ℝ) := by ring
  have harg₁ : (k : ℝ)*(Real.pi/(k : ℝ))/2 = Real.pi/2 := by field_simp
  have harg₂ : ((k : ℝ)-1)*(Real.pi/(k : ℝ))/2+v/(k : ℝ) =
      Real.pi/2+(v-Real.pi/2)/(k : ℝ) := by field_simp; ring
  simp_rw [harg] at hs
  rw [harg₁, harg₂, Real.sin_pi_div_two, one_mul] at hs
  simp only [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
    one_mul, zero_mul, add_zero] at hs
  rw [show (Real.pi/(k : ℝ))/2 = Real.pi/(2*(k : ℝ)) by ring] at hs
  unfold sampledSine
  rw [Finset.sum_congr rfl habs]
  apply (eq_div_iff (mul_ne_zero hkR.ne' hsin.ne')).mpr
  rw [← mul_assoc, div_mul_cancel₀ _ hkR.ne']
  simpa only [mul_comm] using hs

theorem sampledSine_denominator_pos (k : ℕ) (hk : 0 < k) :
    0 < (k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply mul_pos hkR
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 2*(k : ℝ))).mpr
    nlinarith [Real.pi_pos]

theorem sampledSine_bounds (k : ℕ) (hk : 0 < k) (v : ℝ) :
    Real.cos (Real.pi/(2*(k : ℝ)))/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) ≤
      sampledSine k v ∧
    sampledSine k v ≤ 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) := by
  obtain ⟨u,hu,he⟩ := (sampledSine_periodic k hk).exists_mem_Ico₀ Real.pi_pos v
  rw [he, sampledSine_formula k hk u ⟨hu.1,hu.2.le⟩]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : |(u-Real.pi/2)/(k : ℝ)| ≤ Real.pi/(2*(k : ℝ)) := by
    rw [abs_div, abs_of_pos hkR, show Real.pi/(2*(k : ℝ)) = (Real.pi/2)/(k : ℝ) by ring]
    apply (div_le_div_iff_of_pos_right hkR).mpr
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2]
  have hδ : Real.pi/(2*(k : ℝ)) ≤ Real.pi := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(k : ℝ))).mpr
    nlinarith [Real.pi_pos]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ((u-Real.pi/2)/(k : ℝ))) hδ ha
  rw [Real.cos_abs] at hc
  exact ⟨div_le_div_of_nonneg_right hc (sampledSine_denominator_pos k hk).le,
    div_le_div_of_nonneg_right (Real.cos_le_one _) (sampledSine_denominator_pos k hk).le⟩

theorem integral_sampledSine (k : ℕ) (hk : 0 < k) :
    (∫ v in (0 : ℝ)..Real.pi, sampledSine k v) = 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsin : Real.sin (Real.pi/(2*(k : ℝ))) ≠ 0 := by
    intro hz
    have hpos := sampledSine_denominator_pos k hk
    rw [hz, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  let f (v : ℝ) := Real.sin ((v-Real.pi/2)/(k : ℝ))/Real.sin (Real.pi/(2*(k : ℝ)))
  let g (v : ℝ) := Real.cos ((v-Real.pi/2)/(k : ℝ))/
    ((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))
  have hd (v : ℝ) : HasDerivAt f (g v) v := by
    have h := ((Real.hasDerivAt_sin ((v-Real.pi/2)/(k : ℝ))).comp v
      (((hasDerivAt_id v).sub_const (Real.pi/2)).div_const (k : ℝ))).div_const
      (Real.sin (Real.pi/(2*(k : ℝ))))
    convert h using 1 <;> dsimp [f,g]; ring
  have hi : IntervalIntegrable g MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    dsimp [g]
    fun_prop
  have he : (∫ v in (0 : ℝ)..Real.pi, sampledSine k v) =
      ∫ v in (0 : ℝ)..Real.pi, g v := by
    apply intervalIntegral.integral_congr
    intro v hv
    exact sampledSine_formula k hk v (by simpa only [uIcc_of_le Real.pi_pos.le] using hv)
  rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) hi]
  dsimp [f]
  rw [show (Real.pi-Real.pi/2)/(k : ℝ) = Real.pi/(2*(k : ℝ)) by ring,
    show ((0 : ℝ)-Real.pi/2)/(k : ℝ) = -(Real.pi/(2*(k : ℝ))) by ring,
    Real.sin_neg, neg_div, div_self hsin]
  norm_num

end EHP

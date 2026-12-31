import Mathlib

namespace Hide801
open MeasureTheory Finset
open scoped Classical
noncomputable section

def tally {I W : Type} [Fintype I] (Q : I → Set W) (w : W) : ℝ :=
  ∑ i, (Q i).indicator (1 : W → ℝ) w

lemma insVariance {I W : Type} [Fintype I] [MeasurableSpace W] (ρ : Measure W)
    [IsProbabilityMeasure ρ] (p : I → ℝ) (hH : 0 < ∑ i, p i)
    (Q : I → Set W) (hm : ∀ i, MeasurableSet (Q i)) (a : ℝ)
    (hQ : ∀ i, p i * (1-a) ≤ ρ.real (Q i) ∧ ρ.real (Q i) ≤ p i)
    (hQQ : ∀ i j, i ≠ j → ρ.real (Q i ∩ Q j) ≤ p i * p j) :
    let H := ∑ i, p i
    Integrable (fun w => (H-tally Q w)^2) ρ ∧
    (∫ w, (H-tally Q w)^2 ∂ρ) ≤ H + 2*a*H^2 := by
  intro H
  let T := tally Q
  have ht (i) (_ : i ∈ univ) : Integrable ((Q i).indicator (1 : W → ℝ)) ρ := (integrable_const (μ := ρ) (1:ℝ)).indicator (hm i)
  have it : Integrable T ρ := integrable_finsetSum _ ht
  have hlo : H * (1-a) ≤ ∫ w, T w ∂ρ := by
    unfold H T tally
    rw [sum_mul,integral_finsetSum _ ht]
    exact sum_le_sum fun i _ => (hQ i).1.trans_eq (integral_indicator_one (hm i)).symm
  let Y (i j : I) := (Q i ∩ Q j).indicator (1 : W → ℝ)
  have he (w) : T w ^ 2 = ∑ i, ∑ j, Y i j w := by
    unfold T tally
    rw [sq,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : w ∈ Q i <;> by_cases h' : w ∈ Q j <;> simp [Y,h,h']
  have iy (i j) (_ : j ∈ univ) : Integrable (Y i j) ρ :=
    (integrable_const (μ := ρ) (1:ℝ)).indicator ((hm i).inter (hm j))
  have iy' (i) (_ : i ∈ univ) := integrable_finsetSum _ (iy i)
  have it2 : Integrable (fun w => T w^2) ρ := by
    simp_rw [he]
    exact integrable_finsetSum _ iy'
  have hh : (∫ w, T w^2 ∂ρ) ≤ H + H^2 := by
    simp_rw [he]
    rw [integral_finsetSum _ iy']
    calc
      _ ≤ ∑ i, (p i + p i * H) := by
        refine sum_le_sum fun i _ => ?_
        rw [integral_finsetSum _ (iy i)]
        calc
          _ ≤ ∑ j, ((if i = j then p i else 0) + p i * p j) := by
            refine sum_le_sum fun j _ => ?_
            unfold Y
            rw [integral_indicator_one ((hm i).inter (hm j))]
            by_cases hij : i = j
            · subst j
              simpa using (hQ i).2.trans (le_add_of_nonneg_right (mul_self_nonneg (p i)))
            simpa [hij] using hQQ i j hij
          _ = _ := by simp [sum_add_distrib, ← mul_sum, H]
      _ = _ := by rw [sum_add_distrib, ← sum_mul, sq]
  have hs (w) : (H - tally Q w)^2 = (H^2 - 2*H*T w) + T w^2 := by
    change (H - T w)^2 = _
    ring
  simp_rw [hs]
  have hi := (integrable_const (μ := ρ) (H^2)).sub' (it.const_mul (2*H))
  refine ⟨hi.add it2, ?_⟩
  rw [integral_add hi it2, integral_sub (integrable_const _) (it.const_mul _), integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  have hp : 0 < H := hH
  linarith only [hh,mul_le_mul_of_nonneg_left hlo hp.le]

lemma insCauchy {W : Type} [MeasurableSpace W] (ρ : Measure W) [IsProbabilityMeasure ρ]
    (F T : W → ℝ) (hF : ∀ w, |F w| ≤ 1)
    (hi : Integrable (fun w => T w * F w) ρ) (ht : Integrable (fun w => T w ^ 2) ρ) :
    (∫ w, T w * F w ∂ρ)^2 ≤ ∫ w, (T w)^2 ∂ρ := by
  let t := ∫ w, T w * F w ∂ρ
  have h (w) : 2*t*(T w * F w) - t^2 ≤ T w ^ 2 := by
    have hs := mul_le_mul_of_nonneg_left ((sq_le_one_iff_abs_le_one _).mpr (hF w))
      (sq_nonneg t)
    nlinarith only [sq_nonneg (T w - t*F w), hs]
  have he := integral_mono ((hi.const_mul (2*t)).sub' (integrable_const (t^2))) ht h
  rw [integral_sub (hi.const_mul (2*t)) (integrable_const (t^2)), integral_const_mul] at he
  simp only [integral_const,probReal_univ,one_smul] at he
  unfold t at he
  linarith

end
end Hide801

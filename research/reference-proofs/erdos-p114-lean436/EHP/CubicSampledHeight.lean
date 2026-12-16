module

public import EHP.PolynomialSignMesh
public import EHP.CubicPhase
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
noncomputable section

open Polynomial MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- A finite list of positive samples for the sextic certifies a length
after at most six mesh widths have been subtracted. -/
theorem sextic_sampled_height_lower (a₀ a₁ a₂ a₃ a₄ start step : ℝ)
    (hw : 0 < step) (m : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hp : ∀ k ∈ s, 0 < sexticDeficit a₀ a₁ a₂ a₃ a₄ (start + (k : ℝ)*step)) :
    ENNReal.ofReal (((s.card - 6 : ℕ) : ℝ)*step) ≤
      ∫⁻ h : ℝ, if 0 < sexticDeficit a₀ a₁ a₂ a₃ a₄ h then (1:ℝ≥0∞) else 0 := by
  classical
  let P : ℝ[X] := C a₀ + C a₁*X + C a₂*X^2 + C a₃*X^3 + C a₄*X^4 - C 4*X^6
  have deg : P.natDegree ≤ 6 := by dsimp [P]; compute_degree
  have ev (h : ℝ) : P.eval h = sexticDeficit a₀ a₁ a₂ a₃ a₄ h := by simp [P,sexticDeficit]
  have low := polynomial_positive_samples_lower P start step hw m s hs (fun k hk => (ev _).symm ▸ hp k hk)
  let A := {h : ℝ | 0 < P.eval h}
  have hm : MeasurableSet A := (isOpen_lt continuous_const P.continuous).measurableSet
  have hle : s.card - 6 ≤ s.card - P.natDegree := by omega
  calc
    _ ≤ ENNReal.ofReal (((s.card - P.natDegree : ℕ) : ℝ)*step) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hw.le)
    _ ≤ _ := low
    _ ≤ volume A := measure_mono inter_subset_left
    _ = ∫⁻ h : ℝ, A.indicator 1 h := (lintegral_indicator_one hm).symm
    _ = _ := by
      apply lintegral_congr
      intro h
      simp only [A,Set.indicator_apply,Set.mem_ofPred_eq,Pi.one_apply,ev]

/-- The mesh bound for the actual slice, with no restriction on either
phase or either coefficient. -/
theorem cubic_sampled_height_lower (n α β f g θ start step : ℝ)
    (hw : 0 < step) (m : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hp : ∀ k ∈ s, 0 < cubicPhaseTest n α β f g θ (start+(k:ℝ)*step)) :
    ENNReal.ofReal (((s.card - 6 : ℕ) : ℝ)*step) ≤
      ∫⁻ h : ℝ, if 0 < cubicPhaseTest n α β f g θ h then (1:ℝ≥0∞) else 0 := by
  rw [cubicPhaseTest_as_sextic] at hp ⊢
  exact sextic_sampled_height_lower _ _ _ _ _ start step hw m s hs hp

end EHP

import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.LargeShifts
import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.HolomorphicLift
import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.MaassLift
-- SPDX-License-Identifier: Apache-2.0

/-! A single bound for all shifts.

Use the full modulus-one conclusion for the local parameters. The
secondary term is absorbed up to the square of the length, and the
elementary estimate suffices for all larger shifts. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real

theorem row_estimates (h : RankTwoForms.Statement.Claims) : MaassPower ∧ HolPower := by
  constructor
  · apply MaassRoots.mass
    intro T u χ a p
    exact maass_unit h a p
  exact hol_power (local_hol (hol_unit h))

/-- One witness for both rates on the closed square range. -/
def SquareEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M f : ℕ, 2 ≤ M → 1 ≤ f →
    (f:ℝ) ≤ (M:ℝ)^2 →
    |shifted M f - mainTerm eulerMascheroniConstant M f| ≤
      C * min (motRate ε M f) (meuRate ε M f)

/-- One constant for all lengths and all positive shifts, with
Euler’s constant in the main term. -/
def CubeRootEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M f : ℕ, 2 ≤ M → 1 ≤ f →
    |shifted M f - mainTerm eulerMascheroniConstant M f| ≤
      C * (size M f ^ (1/3:ℝ) * (M:ℝ)^ε)

lemma core_le_cube {M f : ℝ} (hm : 1 ≤ M) (hf : 0 < f) (hq : f ≤ M^2) (ε : ℝ) :
    core M f * M^ε ≤ 2 * (size M f ^ (1/3:ℝ) * M^ε) := by
  have hp := one_pos.trans_le hm
  have hs := one_pos.trans_le (size_one hm hf.le)
  have a : f^(1/24:ℝ) ≤ M^(1/12:ℝ) := by
    apply (Real.rpow_le_rpow hf.le hq (by norm_num : (0:ℝ) ≤ 1/24)).trans_eq
    rw [←Real.rpow_natCast_mul hp.le]
    norm_num
  have b : f^(1/8:ℝ) ≤ size M f^(1/12:ℝ) := by
    calc
      _ = f^(1/24:ℝ) * f^(1/12:ℝ) := by rw [←Real.rpow_add hf]; norm_num
      _ ≤ M^(1/12:ℝ) * f^(1/12:ℝ) := by gcongr
      _ = (M*f)^(1/12:ℝ) := (Real.mul_rpow hp.le hf.le).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left (sq_nonneg M)) (by norm_num)
  rw [core,add_mul,two_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq
  rw [←Real.rpow_add hs]
  norm_num

theorem cube_from_rank_two (h : RankTwoForms.Statement.Claims) : CubeRootEstimate := by
  obtain ⟨m,k⟩ := row_estimates h
  intro ε he
  obtain ⟨C,hC,b⟩ := spectral_square m k he
  obtain ⟨D,hD,d⟩ := large_shifts he
  refine ⟨max (C*2) D,lt_max_of_lt_right hD,fun M f hm hf => ?_⟩
  have hm1 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hf0 : (0:ℝ) < f := Nat.cast_pos.mpr hf
  have hs := one_pos.trans_le (size_one hm1 hf0.le)
  rcases le_total (f:ℝ) ((M:ℝ)^2) with hq|hq
  · refine (b M f hm hf hq).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (core_le_cube hm1 hf0 hq _) hC.le
  exact (d M f hm hf hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem CubeRootEstimate.square (b : CubeRootEstimate) : SquareEstimate := by
  intro ε he
  obtain ⟨C,hC,a⟩ := b ε he
  refine ⟨C,hC,fun M f hm hf _ => ?_⟩
  have hm1 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hs := one_pos.trans_le (size_one hm1 (Nat.cast_nonneg f))
  rw [min_eq_right (meuRate_le_motRate he.le le_rfl hm1 (Nat.cast_nonneg _))]
  exact (a M f hm hf).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC.le)

theorem square_from_rank_two (h : RankTwoForms.Statement.Claims) : SquareEstimate :=
  (cube_from_rank_two h).square

theorem SquareEstimate.issued (H : SquareEstimate) : Motohashi ∧ Meurman := by
  constructor
  · refine ⟨eulerMascheroniConstant,gamma_pos,gamma_lt,?_⟩
    intro ε he
    obtain ⟨C,hC,b⟩ := H ε he
    refine ⟨C,hC,fun M f hm hf hq => ?_⟩
    have hm1 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    exact (b M f hm hf (shift_le_sq hm1 (by norm_num) hq)).trans
      (mul_le_mul_of_nonneg_left (min_le_left ..) hC.le)
  · refine ⟨eulerMascheroniConstant,gamma_pos,gamma_lt,?_⟩
    intro ε he
    obtain ⟨C,hC,b⟩ := H ε he
    refine ⟨C,hC,fun M f hm hf hq => ?_⟩
    have hm1 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    exact (b M f hm hf (shift_le_sq hm1 (by linarith) hq)).trans
      (mul_le_mul_of_nonneg_left (min_le_right ..) hC.le)

/-- The conclusion with no upper restriction on the shift. -/
theorem uniform_cube_root : CubeRootEstimate :=
  cube_from_rank_two RankTwoForms.Main.riemann_hypothesis_gl2_cusp_forms

theorem uniform_square : SquareEstimate := uniform_cube_root.square

end UniformDivisor.Spectral
end

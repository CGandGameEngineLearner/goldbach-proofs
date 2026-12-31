import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.MainTerm
-- SPDX-License-Identifier: Apache-2.0

/-! The elementary estimate on the complementary range.
A power of the shift can be absorbed after the shift exceeds the square of
the length. The finite Ramanujan sum is estimated with its actual cutoff. -/
noncomputable section
namespace UniformDivisor
open Real MeasureTheory Set Filter HeathBrown1979 DiAdditiveResearch.Arithmetic

lemma all_trivial {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M f : ℕ, 2 ≤ M → 1 ≤ f →
    |shifted M f - mainTerm eulerMascheroniConstant M f| ≤ C * (M * size M f ^ δ) := by
  obtain ⟨D,hD,H⟩ := product_tau hd
  obtain ⟨B,hB,b⟩ := partial_density_power hd
  refine ⟨D+B,by positivity,fun M f hM hf => ?_⟩
  have hm : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  let S := size M f
  have hs : (M:ℝ) ≤ S := size_ge hm (Nat.cast_nonneg _)
  have h1 : 1 ≤ S := hm.trans hs
  have hf' : (f:ℝ) ≤ S^3 :=
    (le_mul_of_one_le_left (Nat.cast_nonneg f) hm).trans
      ((le_add_of_nonneg_left (sq_nonneg (M:ℝ))).trans (le_self_pow₀ h1 (by decide)))
  have a : |shifted M f| ≤ M * (D*S^δ) := by
    unfold shifted
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    apply (Finset.sum_le_sum (fun n (hn : n ∈ Finset.Icc 1 M) =>
      H h1 (Finset.mem_Icc.mp hn).1
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (by linarith)) hf')).trans
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have i : |mainTerm eulerMascheroniConstant M f| ≤ (B*S^δ) * |(M:ℝ)-1| := by
    rw [main_eq _ (by omega), ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hm] at hx
    rw [Real.norm_eq_abs]
    exact b h1 hf hf' gamma_pos.le gamma_lt.le ⟨hx.1.le,by linarith [hx.2]⟩ (Finset.Icc 1 M)
  rw [abs_of_nonneg (sub_nonneg.mpr hm)] at i
  change _ ≤ (D+B)*((M:ℝ)*S^δ)
  apply (abs_sub ..).trans ((add_le_add a i).trans ?_)
  have ps := one_pos.trans_le h1
  linarith only [show 0 ≤ B*S^δ by positivity]

lemma length_absorb {M S ε δ : ℝ} (hm : 1 ≤ M) (hs : M^3 ≤ S)
    (hd' : δ ≤ 1) (he : δ ≤ ε) :
    M * S^(δ/3) ≤ S^(1/3:ℝ) * M^ε := by
  have hp := one_pos.trans_le hm
  have sp := (pow_pos hp 3).trans_le hs
  have a : M^(1-δ) ≤ S^((1-δ)/3) := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) hs (by linarith : 0 ≤ (1-δ)/3))
    rw [←Real.rpow_natCast_mul hp.le,Nat.cast_ofNat]
    exact (congrArg (fun t : ℝ => M^t) (by ring : 1-δ = 3*((1-δ)/3))).le
  calc
    _ = (M^(1-δ) * S^(δ/3)) * M^δ := by
      rw [mul_right_comm,←Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
    _ ≤ (S^((1-δ)/3) * S^(δ/3)) * M^ε :=
      mul_le_mul (mul_le_mul_of_nonneg_right a (by positivity))
        (Real.rpow_le_rpow_of_exponent_le hm he) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add sp,show (1-δ)/3+δ/3 = 1/3 by ring]

theorem large_shifts {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M f : ℕ, 2 ≤ M → 1 ≤ f → (M:ℝ)^2 ≤ f →
    |shifted M f - mainTerm eulerMascheroniConstant M f| ≤
      C * (size M f ^ (1/3:ℝ) * (M:ℝ)^ε) := by
  let δ := min ε 1
  have hd : 0 < δ := lt_min he one_pos
  obtain ⟨C,hC,b⟩ := all_trivial (by positivity : 0 < δ/3)
  refine ⟨C,hC,fun M f hm hf hq => ?_⟩
  have hm1 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have e : (M:ℝ)^3 ≤ size M f := by
    rw [size,pow_succ,mul_comm]
    exact (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  exact (b M f hm hf).trans (mul_le_mul_of_nonneg_left
    (length_absorb hm1 e (min_le_right _ _) (min_le_left _ _)) hC.le)

end UniformDivisor
end

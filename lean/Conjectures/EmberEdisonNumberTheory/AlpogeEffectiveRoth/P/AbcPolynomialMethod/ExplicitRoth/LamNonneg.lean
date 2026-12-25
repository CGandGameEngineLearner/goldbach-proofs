import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.LogCondition

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial

theorem lamNonneg_10 {n d k K h e t₀ : ℕ} {κ logInProof_23 ly J lam s : ℝ} (hG : ArithmeticRothCondition_8 n d k K
    h e t₀ κ) (hlH : 0 < logInProof_23)
    (hLogBound_51 : logInProof_23 ≤ ly) (hJImpl : J = 4 * ((d : ℝ) + 2) * logInProof_23) (hlam : lam = logInProof_23 / J) (hs : s = 1 / ((K : ℝ) +
        e)) :
    0 ≤ lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) ∧
      lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) + 1 / k ≤ K * (ly / J) := by
  obtain ⟨-, -, hzeroZMOD, -, -, -, -, -, -, hupImpl, hlowImpl⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hAddEqHzeroZMOD : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hzeroZMOD
  have hIdealEqBy : 0 < J := by rw [hJImpl]; positivity
  have hLamEqLeMulOfOneLeRight : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hlam, hJImpl]; field_simp
  have hLamNonneg_2 : 0 ≤ lam := by rw [hLamEqLeMulOfOneLeRight]; positivity
  have hsK : (1 + s) * ((K : ℝ) + e) = K + e + 1 := by
    rw [hs]; field_simp
  rw [hsK]
  refine ⟨mul_nonneg hLamNonneg_2 (by linarith), ?_⟩
  have h1 : (K : ℝ) * lam ≤ K * (ly / J) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
    rw [hlam]; exact div_le_div_of_nonneg_right hLogBound_51 hIdealEqBy.le
  have h2 : 1 / (k : ℝ) ≤ lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by
    have h3 : 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1) - e - 1 := by linarith
    calc 1 / (k : ℝ) = 1 / (4 * ((d : ℝ) + 2)) * (4 * ((d : ℝ) + 2) / k) := by
          field_simp
      _ ≤ _ := by rw [hLamEqLeMulOfOneLeRight]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : lam * ((K : ℝ) + e + 1 - κ * ((t₀ : ℝ) - 1)) =
      K * lam - lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by ring
  rw [h4]
  linarith

theorem lamNonneg_8 {n d k K h e t₀ : ℕ} {κ logInProof_23 lx ly J lam s : ℝ} (hG : ArithmeticRothCondition_8 n d k
    K h e t₀ κ) (hlH : 0 < logInProof_23)
    (hLogLeLx : logInProof_23 ≤ lx) (hLogBound_51 : logInProof_23 ≤ ly) (hJImpl : J = 4 * ((d : ℝ) + 2) * logInProof_23) (hlam : lam = logInProof_23 / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧ lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h
        : ℕ) * (ly / J) := by
  obtain ⟨-, hh, hzeroZMOD, -, -, -, -, hdk, -, -, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hAddEqHzeroZMOD : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hzeroZMOD
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hAddIdentity_47 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hIdealEqBy : 0 < J := by rw [hJImpl]; positivity
  have hLamEqLeMulOfOneLeRight : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hlam, hJImpl]; field_simp
  have hLamNonneg_2 : 0 ≤ lam := by rw [hLamEqLeMulOfOneLeRight]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hSBound_4 : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) hAddEqHzeroZMOD
  refine ⟨mul_nonneg hLamNonneg_2 (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [hlam]; exact div_le_div_of_nonneg_right hLogLeLx hIdealEqBy.le
  have hy : lam ≤ ly / J := by rw [hlam]; exact div_le_div_of_nonneg_right hLogBound_51 hIdealEqBy.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx
      (Nat.cast_nonneg _)
  have hy3Impl : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy
      (Nat.cast_nonneg _)
  have hslImpl : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hSBound_4 (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) hAddIdentity_47
      _ = 1 * lam := by rw [hLamEqLeMulOfOneLeRight, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' hLamNonneg_2
  push_cast at hx3 hy3Impl ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end ExplicitBounds.RothTheorem

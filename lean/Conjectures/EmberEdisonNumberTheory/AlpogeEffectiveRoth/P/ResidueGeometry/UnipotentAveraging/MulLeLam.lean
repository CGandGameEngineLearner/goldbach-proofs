module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.LamBox

@[expose] public section

open Filter
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases

theorem lamIdentity_5 {s : Sc} (h : 0 ≤ s.lam) (c : ℕ) : (s.polynomialMvPolynomial c : ℝ) = s.tiImpl c :=
  Real.coe_toNNReal _ (by unfold Sc.tiImpl; positivity)

theorem lamIdentity_8 {s : Sc} (h : 0 < s.lam) (a b : ℕ) : s.tiImpl (a + b) * s.lam ^ b = s.tiImpl a := by
  rw [Sc.tiImpl, Sc.tiImpl, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, mul_one]

theorem arithmeticLeLam {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ s.t) : (hiN s.subringMembership s.lam : ℝ) ≤ 2 * s.lam := by
  have η₁ : s.subringMembership ≤ 1 := pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
  rw [hiN, Real.coe_toNNReal', max_le_iff, hiEnd]
  exact ⟨by nlinarith, by positivity⟩

theorem mulLeLam_2 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ r : ℕ, (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 →
    (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.boxSubmoduleZMod C₀ + 1) * (2 * r)) ≤ s.lam ∧ 80 * (r : ℝ) ^ 3 ≤ s.boxSubmoduleZMod C₀ + 1 ∧
      ∀ p : submoduleInProof_12 C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧ 4 * (p.1 : ℕ) ≤ s.boxSubmoduleZMod C₀ + 1 := by
  filter_upwards [cLeLam 1, lamBound 80 60, lamBound 16 52, lamBound 8 20, cBound 8, aevalIdentity_9 (3 * C₀ + 1) 1]
    with s hl h₁ h₂ h₃ hJImpl differentiableOnEqExp r hr
  have pos : 0 < s.lam := one_pos.trans_le hl
  have J₁ : 1 ≤ s.J := by linarith
  have count : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg pos.le 16)
    rwa [lamIdentity_5 pos.le, mul_assoc, lamIdentity_8 pos 0 16, Sc.tiImpl, pow_zero, mul_one, ← pow_add] at this
  have low : s.J ^ (3 * C₀) ≤ s.boxSubmoduleZMod C₀ + 1 := (Nat.lt_floor_add_one _).le
  have high : (s.boxSubmoduleZMod C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have one : 1 ≤ s.J ^ (3 * C₀) := one_le_pow₀ J₁
  have self : ∀ k, k ≠ 0 → s.J ≤ s.J ^ k := fun k hk => le_self_pow₀ J₁ hk
  refine ⟨count, ?_, ?_, fun p => ⟨h₂.trans ((self C₀ (by omega)).trans p.2.1), ?_⟩⟩
  · have le : 2 * ((s.boxSubmoduleZMod C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 1) :=
      calc 2 * ((s.boxSubmoduleZMod C₀ : ℝ) + 1) * (2 * r) ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.lam ^ 20) := by gcongr; linarith
        _ = s.J ^ (3 * C₀) * (8 * s.lam ^ 20) := by ring
        _ ≤ s.J ^ (3 * C₀) * s.J := by gcongr
        _ = s.J ^ (3 * C₀ + 1) := (pow_succ _ _).symm
    rcases r.eq_zero_or_pos with rfl | hr₀
    · simpa using pos.le
    refine (Real.log_le_log (by positivity) le).trans ?_
    rw [Real.log_pow]
    simpa [Sc.t] using differentiableOnEqExp
  · calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := by gcongr
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ s.boxSubmoduleZMod C₀ + 1 := h₁.trans ((self _ (by omega)).trans low)
  · have : 4 * ((p.1 : ℕ) : ℝ) ≤ s.boxSubmoduleZMod C₀ + 1 :=
      calc 4 * ((p.1 : ℕ) : ℝ) ≤ 8 * s.J ^ C₀ := by linarith [p.2.2]
        _ ≤ s.J ^ (2 * C₀) * s.J ^ C₀ := by gcongr; exact hJImpl.trans (self _ (by omega))
        _ = s.J ^ (3 * C₀) := by ring
        _ ≤ s.boxSubmoduleZMod C₀ + 1 := low
    exact_mod_cast this

end ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases

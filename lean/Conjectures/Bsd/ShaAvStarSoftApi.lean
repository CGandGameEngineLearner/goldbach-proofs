import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

lemma softConst {I : Type*} [Fintype I] [Nonempty I] (w a : ℝ) :
    soft w (fun _ : I => (a : WithBot ℝ)) = ((a + w * Real.log (Fintype.card I : ℝ)) : WithBot ℝ) := by
  by_cases hw : w = 0
  · simp [soft, hw, Finset.sup_const, Finset.univ_nonempty]
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [soft, ite_eq_right hw, scaleBot, WithBot.map_coe, expBot, WithBot.recBotCoe_coe,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [logBot, ite_eq_right (mul_pos hn (Real.exp_pos _)).ne',
    Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp, WithBot.map_coe]
  congr 1
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hw, one_mul, add_comm]

lemma softBot {I : Type*} [Fintype I] (w : ℝ) :
    soft w (fun _ : I => (⊥ : WithBot ℝ)) = ⊥ := by
  by_cases hw : w = 0 <;> simp [soft, hw, scaleBot, expBot, logBot]

theorem Conjectures.Bsd.ShaAvStarSoftApi : ((∀ x : ℝ, 0 ≤ x → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.expBot (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.logBot x) = x) ∧ (∀ c : WithBot ℝ, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.logBot (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.expBot c) = c) ∧ (∀ {I : Type} [Fintype I] [Nonempty I] (w a : ℝ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.soft w (fun _ : I => (a : WithBot ℝ)) = ((a + w * Real.log (Fintype.card I : ℝ)) : WithBot ℝ)) ∧ (∀ {I : Type} [Fintype I] [Nonempty I] (w : ℝ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.soft w (fun _ : I => (⊥ : WithBot ℝ)) = ⊥) ∧ (∀ {I : Type} [Fintype I] [Unique I] (w : ℝ) (c : I → WithBot ℝ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.soft w c = c default)) := by
  refine ⟨?_, ?_, fun w a => softConst w a, fun w => softBot w, ?_⟩
  · intro x hx
    rcases hx.eq_or_lt with h | h
    · simp [← h, expBot, logBot]
    · simp [expBot, logBot, h.ne', Real.exp_log h]
  · intro c
    cases c <;> simp [expBot, logBot, (Real.exp_pos _).ne']
  · intro I _ _ w c
    have h : c = fun _ : I => c default := funext fun i => congrArg c (Subsingleton.elim i _)
    conv_lhs => rw [h]
    cases c default with
    | bot => exact softBot w
    | coe a => simp [softConst, Fintype.card_unique]

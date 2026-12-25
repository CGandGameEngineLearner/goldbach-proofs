import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

open Conjectures.Bsd.ShaAvInitialBaseV1
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.RankCircuits.Modular

private lemma scaleAdd (a : ℝ) (x y : WithBot ℝ) :
    scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe <;>
    simp [scaleBot, -WithBot.coe_mul, ← WithBot.coe_add, mul_add]

private lemma scaleCompose (a b : ℝ) (x : WithBot ℝ) :
    scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x using WithBot.recBotCoe <;> simp [scaleBot, -WithBot.coe_mul, mul_assoc]

private lemma scaleMono {a : ℝ} (ha : 0 < a) : Monotone (scaleBot a) := by
  intro x y le
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe <;>
    simp [scaleBot, -WithBot.coe_mul] at le ⊢
  exact mul_le_mul_of_nonneg_left le ha.le

private lemma scaleSoft {I : Type} [Fintype I] {a : ℝ} (ha : 0 < a)
    (w : ℝ) (t : I → WithBot ℝ) :
    scaleBot a (soft w t) = soft (a*w) (fun i => scaleBot a (t i)) := by
  by_cases hw : w = 0
  · simp only [hw, mul_zero, soft, ite_true]
    exact Finset.apply_sup_eq_sup_comp _ (scaleMono ha).map_sup rfl
  · simp only [soft, ite_eq_right hw, ite_eq_right (mul_ne_zero ha.ne' hw), scaleCompose,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

private noncomputable def dilate {S K : Type} [Field K] {W : Finset S → ℝ}
    (p : Price W (trivAV K)) {a : ℝ} (ha : 0 < a) :
    Price (fun s => a * W s) (trivAV K) where
  val L t := scaleBot a (p.val L t)
  ultra := p.ultra
  val_eq_bot := WithBot.map_eq_bot_iff.trans p.val_eq_bot
  val_tmul L M t u := by rw [p.val_tmul, scaleAdd]
  val_smul L c t := by
    classical
    rw [p.val_smul, scaleAdd]
    by_cases h : c = 0
    · simp [h, logBot, scaleBot]
    · simp [trivAV, AbsoluteValue.trivial_apply h, logBot, scaleBot]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hi h
    exact scaleMono ha (p.mono_kernel hf hi h)
  width_nonneg s h := mul_nonneg ha.le (p.width_nonneg s h)
  width_singleton x := by rw [p.width_singleton, mul_zero]
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [p.direct hs hL hT, scaleSoft ha]

theorem Conjectures.Bsd.ShaAvStarMpriceScale : ((∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a : ℝ), 0 < a → ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S, (∀ x y : S, q.d x y = a * p.d x y) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), q.price.val L t = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot a (p.price.val L t)))) := by
  intro S p a ha
  have hp : Preserves (dilate p.price ha) := by
    intro I _ f X Y _ _ L t M u e
    exact scaleMono ha (p.preserves f e)
  exact ⟨⟨_, dilate p.price ha, hp⟩,fun _ _ => rfl, fun _ _ => rfl⟩

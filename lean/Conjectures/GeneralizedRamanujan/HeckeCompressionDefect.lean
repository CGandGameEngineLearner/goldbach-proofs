import Mathlib

theorem Conjectures.GeneralizedRamanujan.HeckeCompressionDefect : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (P A B : Module.End ℂ V), P*P=P → P*(A*B)*P-(P*A*P)*(P*B*P)=P*A*(1-P)*B*P ∧ (P*B*P=B*P → P*(A*B)*P=(P*A*P)*(P*B*P))) := by
  intro V _ _ P A B h
  constructor
  · rw [← mul_assoc (P*A*P) (P*B) P, ← mul_assoc (P*A*P) P B,
      mul_assoc (P*A) P P, h]
    noncomm_ring
  intro e
  rw [e, ← mul_assoc P A, mul_assoc (P*A) P, ← mul_assoc P B, e, mul_assoc]

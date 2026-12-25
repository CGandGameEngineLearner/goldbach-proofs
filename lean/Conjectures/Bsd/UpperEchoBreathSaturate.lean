import Mathlib
import Conjectures.Bsd.ClosureUpperPorEchoV1

open Conjectures.Bsd.UpperPorEchoV1.Echo in
private theorem Conjectures.Bsd.UpperEchoBreathSaturate.aux_tri (a b c : ℝ) :
    overhang a c ≤ overhang a b + overhang b c := by
  unfold overhang
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have h1 := le_max_left (a - b) 0
  have h2 := le_max_left (b - c) 0
  linarith

theorem Conjectures.Bsd.UpperEchoBreathSaturate : (Conjectures.Bsd.UpperPorEchoV1.Echo.PeEchoBreathSlotFee) := by
  open Conjectures.Bsd.UpperPorEchoV1.Echo in
  refine ⟨?_, ?_⟩
  · intro I s p x a b hp hs
    refine ⟨?_, ?_⟩
    · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, wMean, sub_self]
    · intro hx
      refine ⟨?_, ?_⟩
      · calc a = ∑ i ∈ s, p i * a := by rw [← Finset.sum_mul, hs, one_mul]
          _ ≤ ∑ i ∈ s, p i * x i :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi).1 (hp i hi)
      · calc wMean s p x = ∑ i ∈ s, p i * x i := rfl
          _ ≤ ∑ i ∈ s, p i * b :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi).2 (hp i hi)
          _ = b := by rw [← Finset.sum_mul, hs, one_mul]
  · intro I s w x y z hw
    refine ⟨Conjectures.Bsd.UpperEchoBreathSaturate.aux_tri, ?_, ?_⟩
    · intro a b
      exact ⟨le_max_right _ _, max_le (le_abs_self _) (abs_nonneg _)⟩
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (Conjectures.Bsd.UpperEchoBreathSaturate.aux_tri _ _ _) (hw i hi)

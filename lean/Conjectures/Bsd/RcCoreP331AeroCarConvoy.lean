import Mathlib
import Conjectures.Bsd.ClosureRcCoreP331V1

open Conjectures.Bsd.RcCoreP331V1.Aero

theorem Conjectures.Bsd.RcCoreP331AeroCarConvoy : (Conjectures.Bsd.RcCoreP331V1.Aero.AeroConvoyScriptProp) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S c t₀ t₁
    have h := c.step t₀ t₁
    have e : |c.rate * (t₀ - t₁)| = |c.rate| * |t₁ - t₀| := by
      rw [abs_mul, abs_sub_comm]
    rw [e] at h
    exact h
  · intro S c a b t ht0 ht1
    have h := c.step ((1 - t) * a + t * b) a
    have e : |c.rate * ((1 - t) * a + t * b - a)| = t * |c.rate * (b - a)| := by
      have h2 : c.rate * ((1 - t) * a + t * b - a) = t * (c.rate * (b - a)) := by ring
      rw [h2, abs_mul, abs_of_nonneg ht0]
    rw [e] at h
    exact h
  · intro S L A T c hc
    exact ⟨⟨T.leftDev.bonus c, T.rightDev, T.midDev, T.cost + c, by linarith [T.cost_nonneg]⟩, rfl, rfl⟩
  · intro S X Y Z L M N e₁ e₂ h₁ h₂
    unfold Layout.Local at *
    exact ⟨fun s => (h₁.1 s).trans (h₂.1 s), fun x => (h₁.2 x).trans (h₂.2 (e₁ x))⟩

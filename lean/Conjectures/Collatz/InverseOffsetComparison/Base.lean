import Mathlib

noncomputable section
open Finset
namespace IOC

def cost {k : ℕ} (v : Fin k → Fin 54) : ℕ := ∑ i, ((v i).val + 1)

def hit (m x : ℕ) : ℝ := if x ≤ m then 1 else 0

def diff (a : ℕ) (f : ℕ → ℝ) (x : ℕ) := f (x+a) - f x

def Smooth (w : ℕ) (f : ℕ → ℝ) : Prop :=
  (∀ x a : ℕ, a ≤ 54 → |diff a f x| ≤ 108 / (w:ℝ)) ∧
  (∀ x a b c : ℕ, a ≤ 54 → b ≤ 54 → c ≤ 54 →
    |diff a (diff b (diff c f)) x| ≤ (108 / (w:ℝ)) ^ 3)

end IOC
end

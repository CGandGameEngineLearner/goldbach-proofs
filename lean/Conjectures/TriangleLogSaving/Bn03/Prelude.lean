import Conjectures.TriangleLogSaving.Bi02.Gap
import Conjectures.TriangleLogSaving.Bi02.Shift

/-! Common definitions for finite-height coefficient tests. -/
noncomputable section
namespace WindowBN
open VariationBI

def arg (n m : ℕ) : ℝ := (n : ℝ) * (Real.log n - Real.log m)
def amp (P : ℕ → Bool) (n m : ℕ) : ℝ := delta P m * ((n : ℝ) / (m : ℝ)) ^ 4
def phase (u y : ℝ) : ℂ := Complex.exp (((u*y : ℝ) : ℂ) * Complex.I)

def Tested (P : ℕ → Bool) (n : ℕ) (g : ℝ → ℂ) (B : ℝ) : Prop :=
  ∃ z : ℂ, HasSum (fun m : ℕ => (amp P n m : ℂ) * g (arg n m)) z ∧ ‖z‖ ≤ B

def Basic (P : ℕ → Bool) (n : ℕ) (a B : ℝ) : Prop :=
  ∀ (k : ℕ), 10 ≤ k → k ≤ 12 → ∀ u : ℝ, |u| + (k : ℝ)*a ≤ 9/10 →
    Tested P n (fun y => (Real.sinc (a*y) : ℂ)^k * phase u y) B

def LeftBound (D : ℂ → ℂ) (σ : ℝ) (n : ℕ) (L : ℝ) : Prop :=
  ∀ b c : ℝ, -(9/10)*(n : ℝ) ≤ b → b ≤ c → c ≤ 9/10*(n : ℝ) →
    ‖∫ t in b..c, D (vert σ t) * (n : ℂ) ^ (vert σ t)‖ ≤ (n : ℝ)*L

end WindowBN
end

import Mathlib.NumberTheory.Padics.Complex

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Log/Def.lean
   Original module: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Def -/
section

noncomputable section

namespace PadicComplex

 
structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (n+1) / ((n : K) + 1)) (f (1+x))

 
def log {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)

end PadicComplex

 
def Padic.log {p : ℕ} [Fact p.Prime] : ℚ_[p] → ℚ_[p] :=
  Classical.epsilon (PadicComplex.IsLog p)

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

 
def LogCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ f : ℂ_[p] → ℂ_[p], PadicComplex.IsLog p f ↔ f = PadicComplex.log) ∧
    (∀ f : ℚ_[p] → ℚ_[p], PadicComplex.IsLog p f ↔ f = Padic.log)

end OAI.NumberTheory.Transcendence.PadicLogarithms

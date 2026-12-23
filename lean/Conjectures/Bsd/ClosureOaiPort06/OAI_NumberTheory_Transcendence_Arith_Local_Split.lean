import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RamificationInertia.Basic

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/Transcendence/Arith/Local/Split.lean
   Original module: OAI.NumberTheory.Transcendence.Arith.Local.Split -/
section
namespace OAI.NumberTheory.Transcendence.Arith.Local

open NumberField

 
def SplitsCompletely (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  p.Prime ∧ ∀ P : Ideal (𝓞 K), P.IsPrime → (p : 𝓞 K) ∈ P →
    P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1

theorem SplitsCompletely.prime {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (h : SplitsCompletely K p) : p.Prime := h.1

end OAI.NumberTheory.Transcendence.Arith.Local

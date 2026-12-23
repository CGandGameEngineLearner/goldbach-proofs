import Mathlib.Analysis.Complex.Exponential

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/C04/Seek/SmoothDef.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.C04.Seek.SmoothDef -/
section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

def sweep (b : ℕ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (∑ l ∈ Finset.range (b^2), f (z + ((l:ℝ)+1)/b)) / b

def smooth (b : ℕ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0 => id
  | d+1 => sweep b ∘ smooth b d

 
def Offer {ι : Type*} (l : Filter ι) (d : ℕ) (r : ι → ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ z, ∀ ε > (0 : ℝ), ∀ᶠ b in Filter.atTop, ∀ᶠ i in l,
    smooth b d (r i) z ≤ Real.exp (-z) * p + ε

end OAI.NumberTheory.BSD.RADCOM.Find

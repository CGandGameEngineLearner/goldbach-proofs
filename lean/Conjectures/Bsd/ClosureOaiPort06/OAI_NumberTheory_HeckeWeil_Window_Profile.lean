import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Function

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/HeckeWeil/Window/Profile.lean
   Original module: OAI.NumberTheory.HeckeWeil.Window.Profile -/
section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win

open Set MeasureTheory

 
abbrev cell : Set ℝ := Icc 0 1

 
def ang : Measure ℝ := volume.restrict cell

instance : IsProbabilityMeasure ang := ⟨by simp [ang, cell]⟩

instance : NullSingletonClass ang := by unfold ang; infer_instance

 
abbrev Heat := ℝ × ℝ → ℝ

 
def beam : Measure (ℝ × ℝ) := volume.prod ang

 
def region : Set (ℝ × ℝ) := univ ×ˢ cell

 
structure Bdd (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  bdd : ∃ C, ∀ θ ∈ cell, |g θ| ≤ C

 
structure IsTap (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  convex : ConvexOn ℝ cell g
  continuous : ContinuousOn g cell

 
def mom (r θ : ℝ) : ℝ × ℝ := (r, r * θ)

 
def polar (z : ℝ × ℝ) : ℝ × ℝ := (-Real.log z.1, z.2 / z.1)

 
def cone (S : Set ℝ) : Set (ℝ × ℝ) :=
  {z | z = 0 ∨ (0 < z.1 ∧ z.2 / z.1 ∈ S)}

 
def energy (f : Heat) (z : ℝ × ℝ) : ℝ :=
  z.1 * f (polar z)

 
def heat (e : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.exp x.1 * e (mom (Real.exp (-x.1)) x.2)

 
def box (I S : Set ℝ) (t : ℝ) : ℝ × ℝ → ℝ := (I ×ˢ S).indicator fun _ => t

 
def move (h : ℝ) (f : Heat) (x : ℝ × ℝ) : ℝ :=
  f (x.1 - h, x.2)

 
def lose (k : ℝ) (f : Heat) (x : ℝ × ℝ) : ℝ :=
  max (f x - k * Real.exp x.1) 0

 
def BandOn (f : Heat) (I : Set ℝ) : Prop :=
  ∀ x ∈ region, x.1 ∉ I → f x = 0

 
def Cap (f : Heat) (T : ℝ) : Prop :=
  ∀ x ∈ region, f x ≤ T

 
structure Profile (f : Heat) : Prop where
  measurable : Measurable f
  nonneg : ∀ x ∈ region, 0 ≤ f x
  bdd : ∃ T, Cap f T
  supp : ∃ L U, BandOn f (Icc L U)

 
def LowerOK (f : Heat) : Prop :=
  ∀ᵐ x ∂beam, LowerSemicontinuousWithinAt f region x

 
def EB (s : ℝ) (f : Heat) (E : ℝ) : Prop :=
  ∀ x ∈ region, s * (Real.exp (-x.1) * f x) ≤ E

 
def Width (f : Heat) (L : ℝ) : Prop :=
  ∃ b, BandOn f (Icc b (b + L))

 
structure Fits (s : ℝ) (f : Heat) (L E : ℝ) : Prop extends Profile f where
  width : Width f L
  eb : EB s f E

 
def JointBand (L : ℝ) (f g : Heat) : Prop :=
  ∃ b, BandOn f (Icc b (b + L)) ∧ BandOn g (Icc b (b + L))

 
def burn (s k : ℝ) (f : Heat) : Heat :=
  if s = 0 ∧ 0 < k then 0 else lose (k / s) f

 
def below (t : ℝ) (f : Heat) (x : ℝ × ℝ) : ℝ := min (f x) t

 
def above (t : ℝ) (f : Heat) (x : ℝ × ℝ) : ℝ := max (f x - t) 0

 
def angles (S : Set ℝ) (f : Heat) := (univ ×ˢ S).indicator f

end OAI.NumberTheory.HeckeWeil.Win

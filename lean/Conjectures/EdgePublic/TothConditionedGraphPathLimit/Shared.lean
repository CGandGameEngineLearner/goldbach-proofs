import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Common

noncomputable section
namespace GPath
open TothPTL MeasureTheory GPathBridge GPathHeat
open scoped Classical

abbrev J (r : ℕ) := Fin r → ℕ
abbrev U (d r : ℕ) := Fin r → Q → Y d

structure Scene (d r : ℕ) where
  β : ℝ
  I : InterchangeData d β
  a : Fin r → Lat d
  b : Fin r → Lat d
  h : ℝ

variable {d r : ℕ}

namespace Scene
variable (s : Scene d r)
def tm (j : J r) (i : Fin r) : ℝ := ((j i : ℝ) + 1) * s.β
def mid (j : J r) (i : Fin r) : ℝ := s.tm j i - 2 * s.h
def left (i : Fin r) (t : ℝ) (ω : s.I.Ω) := s.I.π t ω (s.a i)
def right (i : Fin r) (t : ℝ) (ω : s.I.Ω) := s.I.π (s.β-t) ω ((s.I.π s.β ω).symm (s.b i))
def gap (ω : s.I.Ω) (i : Fin r) : Lat d := s.right i s.h ω - s.left i s.h ω
def law (R : RWData d) (j : J r) (ω : s.I.Ω) : Measure (Fin r → R.Ξ) :=
  Measure.pi fun i => (conditioned R.ν {ξ | disp R.N ξ (s.mid j i) = s.gap ω i} : Measure R.Ξ)
instance law_prob (R : RWData d) (j : J r) (ω : s.I.Ω) : IsProbabilityMeasure (s.law R j ω) := by
  unfold law
  infer_instance

def stitch (R : RWData d) (j : J r) (ω : s.I.Ω) (i : Fin r) (ξ : R.Ξ) (t : ℝ) : Lat d :=
  if t ≤ s.h then s.left i t ω else if s.tm j i - s.h ≤ t then s.right i (s.tm j i - t) ω
  else rwPos R (s.left i s.h ω) ξ (t - s.h)
def refPath (R : RWData d) (j : J r) (ω : s.I.Ω) (ξ : Fin r → R.Ξ) : U d r :=
  fun i u k => ((s.stitch R j ω i (ξ i) ((u.val:ℝ) * s.tm j i) k:ℝ) - s.a i k) / Real.sqrt s.β
def value (R : RWData d) (j : J r) (f : U d r → ℝ) (ω : s.I.Ω) : ℝ :=
  ∫ ξ, f (s.refPath R j ω ξ) ∂s.law R j ω

def closeTo (x y : Lat d) (η : ℝ) : Prop :=
  ∀ k, |(x k : ℝ)-y k| ≤ η * Real.sqrt s.β

def Good (j : J r) (η : ℝ) (ω : s.I.Ω) : Prop :=
  ∀ i, s.closeTo (s.left i s.h ω) (s.a i) η ∧ s.closeTo (s.right i s.h ω) (s.b i) η ∧
    (∀ u : Q, (u.val:ℝ) * s.tm j i ≤ s.h →
      s.closeTo (s.left i ((u.val:ℝ)*s.tm j i) ω) (s.a i) η) ∧
    (∀ u : Q, s.tm j i-s.h ≤ (u.val:ℝ)*s.tm j i →
      s.closeTo (s.right i (s.tm j i - (u.val:ℝ)*s.tm j i) ω) (s.b i) η)

def Valid : Prop := 1 ≤ s.β ∧ 1 ≤ s.h ∧ 2 * s.h < s.β
def off (i : Fin r) (k : Fin d) := ((s.b i k:ℝ)-s.a i k) / Real.sqrt s.β
def w (R : RWData d) (j : J r) : ℝ :=
  ∏ i, (R.ν {ξ | rwPos R (s.a i) ξ (s.tm j i) = s.b i}).toReal
end Scene

def Test (f : U d r → ℝ) := Measurable f ∧ (∀ p, |f p| ≤ 1) ∧
  ∀ p q (u : ℝ), 0 ≤ u → (∀ i a k, |p i a k-q i a k| ≤ u) → |f p-f q| ≤ u

def expected (κ : Measure (U d r)) (z : Fin r → Y d) (j : J r) (f : U d r → ℝ) :=
  ∫ w, f (fun i t k => (t.val:ℝ)*z i k + Real.sqrt ((j i:ℝ)+1)*w i t k) ∂κ

end GPath
end

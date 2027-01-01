import Ring180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]
local notation "ν" => NormedField.toAbsoluteValue K

open BoundedContinuousFunction
variable [CompleteSpace K] [IsAlgClosed K] {Y : Type} [TopologicalSpace Y]
structure Stage (Y k K : Type) [TopologicalSpace Y] [Field k] [NormedField K] where
  j : k →+* K
  a : ℝ
  b : ℝ
  pos : 0 < a
  lt : b < 1
  ordered : a ≤ b
  left : ∃ t : K, ‖t‖ = a
  right : ∃ t : K, ‖t‖ = b
  g : Y → LaurentSeries k →+* K
  cont : ∀ x, Continuous fun y => g y x
  range : Set.range g = branch j a b

namespace Stage
variable (D : Stage Y k K)

omit [Finite k] [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist K] in
theorem point (y : Y) : D.g y ∈ branch D.j D.a D.b := by
  rw [← D.range]
  exact Set.mem_range_self y

def param : Param Y K where
  a := D.a
  b := D.b
  positive := D.pos
  ordered := D.ordered
  left := D.left
  right := D.right
  t y := D.g y (coord k)
  cont := D.cont _
  range := by
    rw [← realize D.j D.pos D.lt,← D.range,← Set.range_comp]
    rfl

def algebra := (D.param.chart D.j).analytic

theorem criterion (x : Y →ᵇ K) (h : x ∈ D.algebra) (he : IsIdempotentElem x) :
    x = 0 ∨ x = 1 := (D.param.chart D.j).trivial x he h

theorem approx (p : K[X]) (n : ℕ) :
    ∃ f ∈ D.algebra, ∀ y : Y, f y = fraction p n (D.g y (coord k)) :=
  ⟨_,(D.param.chart D.j).mem_analytic p n,D.param.apply_laurent p n⟩
#print axioms criterion
#print axioms approx

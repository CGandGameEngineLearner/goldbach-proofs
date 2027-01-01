import Integral180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]
local notation "ν" => NormedField.toAbsoluteValue K

open BoundedContinuousFunction
variable [CompleteSpace K] [IsAlgClosed K] {Y : Type} [TopologicalSpace Y]
namespace Stage
variable (D : Stage Y k K)

theorem exponent (m : ℤ) :
    ∃ f ∈ D.algebra, ∀ y, f y = (D.g y (coord k)) ^ m := by
  cases m with
  | ofNat n =>
    obtain ⟨f,hf,h⟩ := D.approx (X ^ n) 0
    refine ⟨f,hf,fun y => ?_⟩
    simp [h,fraction]
  | negSucc n =>
    obtain ⟨f,hf,h⟩ := D.approx 1 (n+1)
    refine ⟨f,hf,fun y => ?_⟩
    simp [h,fraction,zpow_negSucc]

theorem expansion (x : LaurentSeries k) :
    ∃ f ∈ D.algebra, ∀ y, f y = D.g y x := by
  obtain ⟨f,hf,h⟩ := D.exponent x.order
  refine ⟨_, D.algebra.mul_mem hf (D.regular_mem x.powerSeriesPart), fun y => ?_⟩
  rw [mul_apply,h]
  conv_rhs => rw [← x.single_order_mul_powerSeriesPart, RatFunc.single_zpow,map_mul,
    map_zpow₀,← PowerSeries.coe_X]
  rfl
#print axioms expansion

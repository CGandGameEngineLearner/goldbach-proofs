import Expansion180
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

variable {l : Type} [Field l] [Finite l] (E : Stage Y l K)
  (i : LaurentSeries k →+* LaurentSeries l) (hi : ∀ y, D.g y = (E.g y).comp i)

include hi in
omit [Finite k] in
theorem pull_power (m : ℤ) :
    ∃ f ∈ E.algebra, ∀ y, f y = D.g y (coord k) ^ m := by
  obtain ⟨f,hf,h⟩ := E.expansion (i (coord k ^ m))
  exact ⟨f,hf,fun y => by rw [h,hi,RingHom.comp_apply,map_zpow₀,map_zpow₀]⟩

include hi in
omit [Finite k] in
theorem pull_poly (p : K[X]) :
    ∃ f ∈ E.algebra, ∀ y, f y = p.eval (D.g y (coord k)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f,hf,h⟩ := hp
    obtain ⟨g,hg,r⟩ := hq
    exact ⟨_,E.algebra.add_mem hf hg,fun y => by rw [add_apply,h,r,eval_add]⟩
  | monomial n a =>
    obtain ⟨f,hf,h⟩ := E.approx (C a) 0
    obtain ⟨g,hg,r⟩ := D.pull_power E i hi n
    refine ⟨_,E.algebra.mul_mem hf hg,fun y => ?_⟩
    rw [mul_apply,h,r,← C_mul_X_pow_eq_monomial]
    simp [fraction]

include hi in
theorem transition : D.algebra ≤ E.algebra := by
  refine (Subring.topologicalClosure_minimal _ ?_ (E.param.chart E.j).closed)
  rintro x ⟨p,n,rfl⟩
  obtain ⟨f,hf,h⟩ := D.pull_poly E i hi p
  obtain ⟨g,hg,r⟩ := D.pull_power E i hi (-(n : ℤ))
  have e : (D.param.chart D.j).eval p n = f*g := by
    ext y
    rw [mul_apply,h,r,zpow_neg,zpow_natCast]
    exact (D.param.apply_laurent p n y).trans (div_eq_mul_inv _ _)
  rw [e]
  exact E.algebra.mul_mem hf hg
#print axioms transition

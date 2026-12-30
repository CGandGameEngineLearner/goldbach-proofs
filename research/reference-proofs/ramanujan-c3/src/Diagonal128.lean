import UpperConst128
namespace ResearchSupport.Defs.Ramanujan.C3.SplitSatake
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V} (Q : LocalWD D B)

variable (φ : SL →* B.G)

omit [FiniteDimensional ℂ V] in
theorem diagonal_trivial (h : ∀ t, φ (upper t) = 1) (u : ℂˣ) : φ (diagonal u) = 1 := by
  have lo (t : ℂ) : φ (lower t) = 1 := by
    rw [flipConjugate,map_mul,map_mul,h,mul_one,map_inv,mul_inv_cancel]
  let a := (u : ℂ) - 1
  have ha : 1+a = (u : ℂ) := add_sub_cancel _ _
  have hn : 1+a ≠ 0 := by rw [ha];exact u.ne_zero
  have e : Units.mk0 (1+a) hn = u := Units.ext ha
  rw [← e,← cartanEq]
  simp only [cartanCurve,map_mul,lo,h,mul_one]

#print axioms diagonal_trivial

import Fixed179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]

theorem finite_constant (j : AlgebraicClosure k →+* K)
    {x : AlgebraicClosure k} (hx : x ≠ 0) : ‖j x‖ = 1 := by
  let E := IntermediateField.adjoin k ({x} : Set (AlgebraicClosure k))
  let _ : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  let _ : Finite E := Module.finite_of_finite k
  let y : E := ⟨x,IntermediateField.mem_adjoin_simple_self k x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  exact constant_norm (j.comp E.subtype) hy

theorem separated (j : AlgebraicClosure k →+* K) {x y : AlgebraicClosure k}
    (h : x ≠ y) (t : K) : ‖t * j x - t * j y‖ = ‖t‖ := by
  rw [← mul_sub,← map_sub,norm_mul,finite_constant j (sub_ne_zero.mpr h),mul_one]
#print axioms separated

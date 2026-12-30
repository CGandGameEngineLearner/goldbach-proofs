import Parameter180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]
local notation "ν" => NormedField.toAbsoluteValue K

open BoundedContinuousFunction
namespace Param
variable {Y : Type} [TopologicalSpace Y] (P : Param Y K)

omit [IsUltrametricDist K] in
theorem apply_laurent (p : K[X]) (n : ℕ) (y : Y) :
    (P.polynomial p * (P.variableUnit⁻¹).val ^ n) y = fraction p n (P.t y) := by
  rw [mul_apply,apply_polynomial,pow_apply,fraction,div_eq_mul_inv,← inv_pow]
  rfl

variable [IsAlgClosed K] (j : k →+* K)
include j in
theorem max_norm (p : K[X]) (n : ℕ) :
    ‖P.polynomial p * (P.variableUnit⁻¹).val ^ n‖ = boundary ν P.a P.b p n := by
  obtain ⟨u,hu,he⟩ := lower j p n P.positive P.ordered P.left P.right
  rw [← P.range] at hu
  obtain ⟨y,rfl⟩ := hu
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (he ▸ norm_nonneg _)).mpr
    intro z
    rw [apply_laurent]
    exact upper P.positive p n (P.bounds z)
  · rw [← he,← apply_laurent]
    exact norm_coe_le_norm _ _

def chart (j : k →+* K) : Chart K (BoundedContinuousFunction Y K) where
  value := ν
  ultrametric := IsUltrametricDist.isNonarchimedean_norm
  a := P.a
  b := P.b
  pos := P.positive
  ordered := P.ordered
  j := P.polynomial
  u := P.variableUnit
  coord := aeval_X _
  norm := P.max_norm j
#print axioms chart

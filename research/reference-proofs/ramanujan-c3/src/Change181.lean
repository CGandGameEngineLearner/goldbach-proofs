import Comparison180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open scoped TensorProduct
variable {k C : Type} [Field k] [Field C] [Algebra k C]
attribute [local instance high] HahnSeries.instAlgebra

def changeCoeffs : HahnSeries ℤ k →ₐ[k] HahnSeries ℤ C where
  toFun x := x.map (algebraMap k C)
  map_zero' := by ext; simp
  map_one' := HahnSeries.map_one (algebraMap k C).toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap k C).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap k C).toNonUnitalRingHom
  commutes' a := by
    ext n
    change algebraMap k C ((HahnSeries.single (0 : ℤ) a).coeff n) = (HahnSeries.single 0 (algebraMap k C a)).coeff n
    by_cases h : n = 0 <;> simp [h]

def combine : C ⊗[k] HahnSeries ℤ k →ₐ[k] HahnSeries ℤ C :=
  Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k C (HahnSeries ℤ C)) changeCoeffs

theorem combine_coeff (c : C) (x : HahnSeries ℤ k) (n : ℤ) :
    (combine (c ⊗ₜ[k] x)).coeff n = x.coeff n • c := by
  change (HahnSeries.single 0 c * x.map (algebraMap k C)).coeff n = _
  rw [HahnSeries.coeff_single_zero_mul,HahnSeries.map_coeff,Algebra.smul_def,mul_comm]
#print axioms combine_coeff

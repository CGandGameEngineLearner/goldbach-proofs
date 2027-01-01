import Change181
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open scoped TensorProduct
variable {k C : Type} [Field k] [Field C] [Algebra k C]
attribute [local instance high] HahnSeries.instAlgebra

theorem read_coeff {ι : Type} [DecidableEq ι] (b : Module.Basis ι k C)
    (z : C ⊗[k] HahnSeries ℤ k) (i : ι) (n : ℤ) :
    ((TensorProduct.equivFinsuppOfBasisLeft b z) i).coeff n =
      b.repr ((combine z).coeff n) i := by
  induction z with
  | add x y hx hy => simp [hx,hy]
  | tmul c x =>
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,HahnSeries.coeff_smul,
      combine_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

theorem independent : Function.Injective (combine (k := k) (C := C)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  classical
  let b := Module.Free.chooseBasis k C
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  rw [map_zero]
  ext i n
  rw [read_coeff,hz]
  simp
#print axioms independent

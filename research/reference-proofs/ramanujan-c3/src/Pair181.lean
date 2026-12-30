import TensorField181
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open scoped TensorProduct
variable {k C : Type} [Field k] [Field C] [Algebra k C]
attribute [local instance high] HahnSeries.instAlgebra

variable {E : Type} [Field E] (c : C →+* E) (e : LaurentSeries k →+* E)
def Agrees : Prop := ∀ a : k, c (algebraMap k C a) = e (inc k (PowerSeries.C a))

def pairMap (h : Agrees c e) : C ⊗[k] HahnSeries ℤ k →+* E := by
  let _ := (c.comp (algebraMap k C)).toAlgebra
  let u : C →ₐ[k] E := { c with commutes' := fun _ => rfl }
  let v : HahnSeries ℤ k →ₐ[k] E := by
    refine { e with commutes' := ?_ }
    intro a
    change e (HahnSeries.C a) = c (algebraMap k C a)
    rw [← PowerSeries.coe_C]
    exact (h a).symm
  exact (Algebra.TensorProduct.productMap u v).toRingHom

theorem pair_tmul (h : Agrees c e) (a : C) (x : LaurentSeries k) :
    pairMap c e h (a ⊗ₜ[k] x) = c a * e x := rfl
#print axioms pair_tmul

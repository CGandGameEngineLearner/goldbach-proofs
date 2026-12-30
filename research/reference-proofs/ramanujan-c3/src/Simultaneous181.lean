import Pair181
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open scoped TensorProduct
variable {k C : Type} [Field k] [Field C] [Algebra k C]
attribute [local instance high] HahnSeries.instAlgebra

theorem simultaneous [Algebra.IsAlgebraic k C] {E K : Type}
    [Field E] [Field K] [IsAlgClosed K]
    (c : C →+* E) (e : LaurentSeries k →+* E) (h : Agrees c e)
    (ha : let _ := e.toAlgebra; Algebra.IsAlgebraic (LaurentSeries k) E)
    (j : C →+* K) (g : LaurentSeries k →+* K) (hj : Agrees j g) :
    ∃ G : E →+* K, G.comp c = j ∧ G.comp e = g := by
  let i : LaurentSeries k →+* C ⊗[k] HahnSeries ℤ k :=
    Algebra.TensorProduct.includeRight.toRingHom
  have hi (x : LaurentSeries k) : pairMap c e h (i x) = e x := by
    change pairMap c e h (1 ⊗ₜ[k] x) = _
    rw [pair_tmul,map_one,one_mul]
  obtain ⟨G,hG⟩ := extend_common tensor_field e ha i (pairMap c e h) (pairMap j g hj) hi
  refine ⟨G,RingHom.ext fun a => ?_,RingHom.ext fun x => ?_⟩
  · have H := hG (a ⊗ₜ[k] 1)
    rw [pair_tmul,pair_tmul,map_one,map_one,mul_one,mul_one] at H
    exact H
  have H := hG (1 ⊗ₜ[k] x)
  rw [pair_tmul,pair_tmul,map_one,map_one,one_mul,one_mul] at H
  exact H
#print axioms simultaneous

import Order182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open PowerSeries
noncomputable section
variable {k R : Type} [Field k] [CommRing R]

variable {E B : Type} [Field E] [Field B] [IsAlgClosed B] [Finite k]

theorem finite_factor (c : B →+* E) (f : k →+* E) : ∃ i : k →+* B, c.comp i = f := by
  let _ := c.toAlgebra
  let _ := Fintype.ofFinite k
  have h (x : k) : f x ∈ c.range := by
    have hm : (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial B).Monic :=
      Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast Fintype.one_lt_card)
    have hx : IsIntegral B (f x) := by
      refine ⟨_,hm,?_⟩
      rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,← map_pow,FiniteField.pow_card,sub_self]
    have hy : f x ∈ algebraicClosure B E := mem_algebraicClosure_iff.mpr hx.isAlgebraic
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure B E)] at hy
    exact hy
  have he (x : k) : ∃ y, c y = f x := h x
  choose i hi using he
  let g : k →+* B := {
    toFun := i
    map_one' := c.injective (by rw [hi,map_one,map_one])
    map_zero' := c.injective (by rw [hi,map_zero,map_zero])
    map_mul' := fun x y => c.injective (by rw [hi,map_mul,map_mul,hi,hi])
    map_add' := fun x y => c.injective (by rw [hi,map_add,map_add,hi,hi]) }
  exact ⟨g,RingHom.ext hi⟩
#print axioms finite_factor

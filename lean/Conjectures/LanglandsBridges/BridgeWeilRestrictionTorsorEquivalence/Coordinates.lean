import Mathlib

open scoped TensorProduct
open TensorProduct

namespace WRT

variable {R B L M κ : Type} [CommRing R] [CommRing B] [CommRing L] [CommRing M]
  [Algebra R B] [Algebra R L] [Algebra R M] [Fintype κ]

noncomputable def coord (b : Module.Basis κ R B) (L : Type) [CommRing L] [Algebra R L] :
    (B ⊗[R] L) ≃ (κ → L) :=
  (Algebra.TensorProduct.comm R B L).toEquiv.trans
    (Algebra.TensorProduct.basis L b).equivFun.toEquiv

lemma coord_map (b : Module.Basis κ R B) (f : L →ₐ[R] M) (x : B ⊗[R] L) (i : κ) :
    coord b M (Algebra.TensorProduct.map (AlgHom.id B B) f x) i =
      f (coord b L x i) := by
  change (Algebra.TensorProduct.basis M b).repr (Algebra.TensorProduct.comm R B M
      (Algebra.TensorProduct.map (AlgHom.id B B) f x)) i =
    f ((Algebra.TensorProduct.basis L b).repr (Algebra.TensorProduct.comm R B L x) i)
  induction x using TensorProduct.inductionOn with
  | tmul a c =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.basis_repr_tmul,
      Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, map_mul, f.commutes]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

lemma coord_zero (b : Module.Basis κ R B) (i : κ) : coord b L 0 i = 0 := by
  change (Algebra.TensorProduct.basis L b).repr (Algebra.TensorProduct.comm R B L 0) i = 0
  simp

lemma coord_ext (b : Module.Basis κ R B) {x y : B ⊗[R] L}
    (h : ∀ i, coord b L x i = coord b L y i) : x = y :=
  (coord b L).injective (funext h)

lemma tensor_nil (b : Module.Basis κ R B) (I : Ideal L) (hi : I ^ 2 = ⊥) :
    IsNilpotent (RingHom.ker
      (Algebra.TensorProduct.map (AlgHom.id B B) (Ideal.Quotient.mkₐ R I)).toRingHom) := by
  let J := I.map (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := L))
  have he : RingHom.ker
      (Algebra.TensorProduct.map (AlgHom.id B B) (Ideal.Quotient.mkₐ R I)).toRingHom ≤ J := by
    intro x hx
    change Algebra.TensorProduct.map (AlgHom.id B B) (Ideal.Quotient.mkₐ R I) x = 0 at hx
    have hm (i : κ) : coord b L x i ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change Ideal.Quotient.mkₐ R I _ = 0
      rw [← coord_map, hx, coord_zero]
    have hs : x = ∑ i, (b i) ⊗ₜ[R] (coord b L x i) := by
      apply (Algebra.TensorProduct.comm R B L).injective
      rw [map_sum]
      conv_lhs => rw [← (Algebra.TensorProduct.basis L b).sum_repr
        (Algebra.TensorProduct.comm R B L x)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.basis_apply]
      change (coord b L x i) • ((1 : L) ⊗ₜ[R] (b i)) = _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hs]
    apply Ideal.sum_mem
    intro i _
    have hu : (1 : B) ⊗ₜ[R] (coord b L x i) ∈ J := Ideal.mem_map_of_mem _ (hm i)
    simpa using J.mul_mem_left ((b i) ⊗ₜ[R] (1 : L)) hu
  refine ⟨2, le_bot_iff.mp ((pow_le_pow_left' he 2).trans ?_)⟩
  unfold J
  rw [← Ideal.map_pow, hi, Ideal.map_bot]

end WRT

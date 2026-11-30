import New.Congruences.FirstOrder.RitterWeiss
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Integral lattices in the two-kernel presentation -/

noncomputable section

namespace New.OddPart.RitterWeiss

open LinearMap

private theorem integralSource {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (d : V →ₗ[ℤ] W) [Module.Finite ℤ W] [Module.Free ℤ W]
    [Module.Finite ℤ (ker d)] [Module.Free ℤ (ker d)] : Module.Finite ℤ V ∧ Module.Free ℤ V := by
  have : Module.Finite ℤ (range d) := Module.Finite.of_injective (range d).subtype Subtype.val_injective
  have : Module.Finite ℤ V := Module.Finite.of_exact (f := (ker d).subtype) (g := d.rangeRestrict)
    (LinearMap.exact_iff.mpr (by rw [Submodule.range_subtype, ker_rangeRestrict])) d.surjective_rangeRestrict
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.of_smul_eq_zero <| by
    intro n x hx
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    have hdx : n • d x = 0 := (d.map_smul n x).symm.trans ((congrArg d hx).trans (map_zero d))
    let y : ker d := ⟨x,(smul_eq_zero.mp hdx).resolve_left hn⟩
    have hy : n • y = 0 := Subtype.ext hx
    exact congrArg Subtype.val ((smul_eq_zero.mp hy).resolve_left hn)
  exact ⟨inferInstance, Module.free_of_finite_type_torsion_free'⟩

/-- The integral upper lattice is an extension of its degree-zero kernel
by a submodule of the lower lattice. -/
theorem upperFiniteFreeOfUnitKernelAndBasis {R V B U : Type} [Ring R]
    [Module.Finite ℤ R] [Module.Free ℤ R]
    [AddCommGroup V] [Module R V] [AddCommGroup B] [Module R B]
    [AddCommGroup U] [Module.Finite ℤ U] [Module.Free ℤ U]
    {ι : Type} [Fintype ι] (d : V →ₗ[R] B) (b : Module.Basis ι R B)
    (u : ker d ≃ₗ[ℤ] U) : Module.Finite ℤ V ∧ Module.Free ℤ V := by
  let l := (b.repr.trans (Finsupp.linearEquivFunOnFinite R R ι)).restrictScalars ℤ
  have := Module.Finite.of_surjective l.symm.toLinearMap l.symm.surjective
  have := Module.Free.of_equiv l.symm
  let f := d.restrictScalars ℤ
  have : Module.Finite ℤ (ker f) := Module.Finite.of_surjective u.symm.toLinearMap u.symm.surjective
  have : Module.Free ℤ (ker f) := Module.Free.of_equiv u.symm
  exact integralSource f

end New.OddPart.RitterWeiss

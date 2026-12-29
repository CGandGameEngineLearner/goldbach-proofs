import Conjectures.Liuxiv.GlobalFunctionField
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Full constants of a finite extension

Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv 2612.0205v1,
§2, p. 5, proof of Theorem 2.1, “Factor fields and the test to be met”.
-/

namespace Liuxiv

/-- The full field of constants of `L` relative to `k`. -/
noncomputable def fullConstants (k L : Type*) [Field k] [Field L] [Algebra k L] :
    IntermediateField k L := algebraicClosure k L

section
open scoped Polynomial RatFunc
attribute [local instance] Polynomial.algebra

/-- Agreement on the constants and parameter gives agreement on all fractions. -/
private theorem parameterMap (k E L : Type*) [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [Algebra (RatFunc k) L] [Algebra (RatFunc E) L]
    [IsScalarTower k (RatFunc k) L] [IsScalarTower E (RatFunc E) L]
    (hX : algebraMap (RatFunc E) L RatFunc.X = algebraMap (RatFunc k) L RatFunc.X) :
    algebraMap (RatFunc k) L =
      (algebraMap (RatFunc E) L).comp (algebraMap (RatFunc k) (RatFunc E)) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq k[X] (RatFunc k) (RatFunc E)]
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply k[X] E[X] (RatFunc E)]
    change algebraMap (RatFunc k) L (algebraMap k (RatFunc k) a) =
      algebraMap (RatFunc E) L (algebraMap E[X] (RatFunc E)
        ((Polynomial.C a).map (algebraMap k E)))
    rw [Polynomial.map_C, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  · simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply k[X] E[X] (RatFunc E)]
    change algebraMap (RatFunc k) L RatFunc.X =
      algebraMap (RatFunc E) L (algebraMap E[X] (RatFunc E)
        (Polynomial.X.map (algebraMap k E)))
    rw [Polynomial.map_X, RatFunc.algebraMap_X, hX]

end

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F)

include h

/-- The original field has no extra algebraic constants. -/
theorem fullConstants_self : fullConstants k F = ⊥ :=
  bot_unique fun x hx => IntermediateField.mem_bot.mpr
    (h.2.2.2 x (mem_algebraicClosure_iff.mp hx))

variable (L : Type*) [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [FiniteDimensional F L]

attribute [local instance] Polynomial.algebra in
open scoped RatFunc in
/-- Embed the new rational function field using the old parameter. The resulting tower
gives both the degree bound for the constants and finiteness over the new base. -/
private theorem extendConstants :
    FiniteDimensional k (fullConstants k L) ∧
      ∃ _ : Algebra (RatFunc (fullConstants k L)) L,
        IsGlobalFunctionField (fullConstants k L) L ∧
        algebraMap (RatFunc (fullConstants k L)) L RatFunc.X =
          algebraMap F L (algebraMap (RatFunc k) F RatFunc.X) := by
  unfold fullConstants
  let E := algebraicClosure k L
  have : Finite k := h.1
  have : IsScalarTower k (RatFunc k) F := h.2.1
  have : FunctionField k F := h.2.2.1
  let : Algebra (RatFunc k) L :=
    ((algebraMap F L).comp (algebraMap (RatFunc k) F)).toAlgebra
  have : IsScalarTower (RatFunc k) F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (RatFunc k) L := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [IsScalarTower.algebraMap_apply k F L, IsScalarTower.algebraMap_apply k (RatFunc k) F]
    rfl
  have : FunctionField k L := Module.Finite.trans F L
  let t := algebraMap (RatFunc k) L RatFunc.X
  have ht : Transcendental k t :=
    (transcendental_algebraMap_iff (algebraMap F L).injective).2
      (parameter_transcendental (k := k) (F := F) h)
  let j : RatFunc E →ₐ[E] L := (IntermediateField.adjoin E {t}).val.comp
    (RatFunc.algEquivOfTranscendental t ht.algebraicClosure).toAlgHom
  let : Algebra (RatFunc E) L := j.toRingHom.toAlgebra
  have hX : algebraMap (RatFunc E) L RatFunc.X = t :=
    RatFunc.algEquivOfTranscendental_X t ht.algebraicClosure
  have hE : IsScalarTower E (RatFunc E) L :=
    IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  have := IsScalarTower.of_algebraMap_eq' (parameterMap k E L hX)
  -- Use the scalar action from the coefficient embedding in the tower above.
  let : SMul (RatFunc k) (RatFunc E) := (RatFunc.liftAlgebra k (RatFunc E)).toSMul
  have : FiniteDimensional (RatFunc k) (RatFunc E) :=
    .equiv (AlgEquiv.ofInjectiveField
      (IsScalarTower.toAlgHom (RatFunc k) (RatFunc E) L)).toLinearEquiv.symm
  have hfin : FiniteDimensional k E :=
    Module.finite_of_finrank_pos ((RatFunc.finrank_ratFunc_ratFunc k E) ▸ Module.finrank_pos)
  refine ⟨hfin, inferInstance, ⟨Module.finite_of_finite k, hE,
    Module.Finite.of_restrictScalars_finite (RatFunc k) (RatFunc E) L, ?_⟩, hX⟩
  intro x hx
  have hx' : x ∈ algebraicClosure (algebraicClosure k L) L := mem_algebraicClosure_iff.mpr hx
  rw [algebraicClosure.algebraicClosure_eq_bot] at hx'
  exact IntermediateField.mem_bot.mp hx'

/-- The full constants are a finite extension of the original constants. -/
theorem finiteDimensional_fullConstants : FiniteDimensional k (fullConstants k L) :=
  (extendConstants h L).1

/-- The full constants form a finite field. -/
theorem finite_fullConstants : Finite (fullConstants k L) := by
  have : Finite k := h.1
  have := finiteDimensional_fullConstants h L
  exact Module.finite_of_finite k

/-- The cardinality of the constant field in terms of the constant extension degree. -/
theorem natCard_fullConstants :
    Nat.card (fullConstants k L) = Nat.card k ^ Module.finrank k (fullConstants k L) := by
  have := finiteDimensional_fullConstants h L
  exact Module.natCard_eq_pow_finrank

/-- The same parameter presents the extension over its full constants. -/
theorem exists_isGlobalFunctionField_fullConstants :
    ∃ _ : Algebra (RatFunc (fullConstants k L)) L,
      IsGlobalFunctionField (fullConstants k L) L ∧
      algebraMap (RatFunc (fullConstants k L)) L RatFunc.X =
        algebraMap F L (algebraMap (RatFunc k) F RatFunc.X) :=
  (extendConstants h L).2

end Liuxiv

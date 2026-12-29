import Mathlib.NumberTheory.FunctionField
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Global function fields and full constant fields

Public base-field interface for Jihao Liu,
*Global Langlands functoriality over function fields* (`liuxiv:2612.0205v1`, §1.1, p. 2).

Downstream modules should import `Conjectures.Liuxiv.GlobalFunctionField`.
-/

namespace Liuxiv

/-- A field `F` with a compatible embedding of `RatFunc k` is a global function field
with full constant field `k` if `k` is finite, `F` is finite-dimensional over `RatFunc k`,
and every element of `F` algebraic over `k` lies in the image of `k`. -/
def IsGlobalFunctionField (k F : Type*) [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F] : Prop :=
  Finite k ∧
  IsScalarTower k (RatFunc k) F ∧
  FunctionField k F ∧
  ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x

theorem constants_eq_range {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F] :
    IsGlobalFunctionField k F →
      {x : F | IsAlgebraic k x} = Set.range (algebraMap k F) := by
  intro h
  ext x
  refine ⟨fun hx => h.2.2.2 x hx, ?_⟩
  rintro ⟨a, rfl⟩
  exact isAlgebraic_algebraMap a

theorem parameter_transcendental {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F] :
    IsGlobalFunctionField k F →
      Transcendental k (algebraMap (RatFunc k) F RatFunc.X) := by
  intro h halg
  have : IsScalarTower k (RatFunc k) F := h.2.1
  have hX : Transcendental k (RatFunc.X : RatFunc k) := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨c, hc⟩
    have hnum := congrArg RatFunc.num hc
    simp only [RatFunc.num_X, RatFunc.num_C] at hnum
    exact Polynomial.X_ne_C c hnum
  exact hX ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom k (RatFunc k) F)
    (algebraMap (RatFunc k) F).injective).mp halg)

theorem ratFunc_isGlobalFunctionField {k : Type*} [Field k] :
    Finite k → IsGlobalFunctionField k (RatFunc k) := by
  intro hfin
  refine ⟨hfin, inferInstance, inferInstance, fun x hx => ?_⟩
  by_contra h
  have hne : ¬∃ c : k, x = RatFunc.C c := by
    rintro ⟨c, rfl⟩
    exact h ⟨c, rfl⟩
  exact RatFunc.transcendental_of_ne_C x hne hx

end Liuxiv

import Conjectures.Liuxiv.GlobalFunctionField
import Mathlib.FieldTheory.Finite.Valuation
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Reduction of the full constant field

An auxiliary result for the global function field convention in Jihao Liu,
*Global Langlands functoriality over function fields*, liuxiv 2612.0205v1, §1.1, p. 2.
-/

namespace Liuxiv

open IsLocalRing

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F) (A : ValuationSubring F)

/-- Every valuation of `F` is trivial on the finite field `k`, so constants lie in `A`. -/
noncomputable def constantLift : k →+* A :=
  letI : Finite k := h.1
  algebraMap k A

@[simp]
theorem constantLift_coe (a : k) : (constantLift h A a : F) = algebraMap k F a :=
  rfl

/-- The canonical map from the full constant field to the residue field of `A`. -/
noncomputable def constantReduction : k →+* ResidueField A :=
  (residue A).comp (constantLift h A)

theorem constantReduction_injective : Function.Injective (constantReduction h A) :=
  (constantReduction h A).injective

/-- A residue class has a lift algebraic over `k` exactly when it comes from a unique constant. -/
theorem residue_of_algebraic_iff (z : ResidueField A) :
    (∃ x : A, IsAlgebraic k (x : F) ∧ residue A x = z) ↔
      ∃! a : k, constantReduction h A a = z := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem : (x : F) ∈ Set.range (algebraMap k F) := by
      rw [← constants_eq_range k F h]
      exact hx
    obtain ⟨a, ha⟩ := hmem
    have hax : constantLift h A a = x := Subtype.ext ha
    have hz : constantReduction h A a = residue A x := congrArg (residue A) hax
    exact ⟨a, hz, fun b hb => constantReduction_injective h A (hb.trans hz.symm)⟩
  · rintro ⟨a, ha, _⟩
    refine ⟨constantLift h A a, ?_, ha⟩
    rw [constantLift_coe]
    exact isAlgebraic_algebraMap a

end Liuxiv

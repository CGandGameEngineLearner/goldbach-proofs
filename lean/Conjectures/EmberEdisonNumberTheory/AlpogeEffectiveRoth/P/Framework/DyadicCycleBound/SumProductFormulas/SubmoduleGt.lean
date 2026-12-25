module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ProductSubmodules2

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZero_2
variable {ι : Type} {l cardFactorial : ℕ}

lemma submoduleGtAdd_2 (sh : Fin l → ι) (u : zMod l → ι) :
    submoduleInProof_4 (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) fun x p => x (u (p + fun i => x (sh i))) := by
  have submoduleFrame_4 := submoduleGt_19 (ι := ι ⊕ zMod l) (σ := l + 1) (J := zMod l) (K1 := Fin l) (K2 := Unit)
    (by simp [pow_succ]; omega) (fun p i => (CompCondition.existsArithmeticAbelianHeights (Sum.inl (sh i))).map (p i + ·))
    (fun p _ => CompCondition.existsArithmeticAbelianHeights (.inr p)) fun p _ => CompCondition.existsArithmeticAbelianHeights (.inl (u p))
  refine submoduleFrame_4.mono (by simp) fun x => propextExactsEq ?_
  simp only [funext_iff, forall_const]
  rfl

lemma submoduleGt_33 (cardFactorial_24 : Fin cardFactorial → ι) (c : Fin cardFactorial → F) :
    submoduleInProof_4 (5 * cardFactorial + 1) fun x (_ : Unit) => adjoinEqTop ((fun i => x (cardFactorial_24 i)) = c) := by
  have cmp := DyadicCycleBound.submoduleSubmoduleGt_5.submoduleGt_7 cardFactorial (ι := ι ⊕ Unit) (a := fun x i => x (.inl (cardFactorial_24 i)) - c i) (b := fun _ => 0)
    (fun i => (CompCondition.existsArithmeticAbelianHeights (Sum.inl (cardFactorial_24 i))).map (· - c i)) (fun _ => CompCondition.const _) (CompCondition.const 1) (CompCondition.existsArithmeticAbelianHeights (.inr ()))
  refine submoduleInProof_40 cmp fun x => propextExactsEq ?_
  have zero : normedFieldEqNorm (0 : Fin cardFactorial → F) = 0 := by simp [sumIdentity]
  have gate : normedFieldEqNorm (fun i => x (.inl (cardFactorial_24 i)) - c i) = normedFieldEqNorm (0 : Fin cardFactorial → F) ↔ (fun i => x (.inl (cardFactorial_24 i))) = c := by
    simp only [injectiveInProof.eq_iff, funext_iff, Pi.zero_apply, sub_eq_zero]
  rw [gate, zero]
  simp [funext_iff, iffAIdentity, Unique.forall_iff]

end
end ArithmeticProofFramework.DyadicCycleBound

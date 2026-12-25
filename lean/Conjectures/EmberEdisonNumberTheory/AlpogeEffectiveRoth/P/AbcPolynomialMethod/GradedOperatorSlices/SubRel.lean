import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition

namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem

theorem subRel_2 : PrimeSubCondition := by
  intro p _ B _ _ j Ω N κ η r X P G τ L S S' hS
  have hrel : ∀ A A' : N.Sub Unit, RealValuedLattice.rel A A' = rank A - rank (A ⊓ A') := fun _ _ => rfl
  have hRelEqSub : ∀ A A' : Ω.Sub Unit, RealValuedLattice.rel A A' = rank A - rank (A ⊓ A') := fun _ _ => rfl
  have e1 := L.length S
  rw [inf_eq_left.2 hS] at e1
  refine ⟨fun h0 h0Impl hS' => ?_, fun hle => ?_⟩
  · have e2 := L.length S'
    have e3Impl := L.length (S ⊔ S')
    have e4 := L.length (S ⊓ S')
    rw [inf_eq_right.2 h0] at e1
    rw [inf_eq_left.2 hS', inf_eq_right.2 h0Impl] at e2
    rw [inf_eq_left.2 (sup_le hS hS'), inf_eq_right.2 (h0.trans le_sup_left)] at e3Impl
    rw [inf_eq_left.2 (inf_le_left.trans hS), inf_eq_right.2 (le_inf h0 h0Impl)] at e4
    simp only [Set.mem_Icc] at e1 e2 e3Impl e4
    have hinf : L.lift (S ⊓ S') = L.lift S ⊓ L.lift S' := L.lift_inf S S' h0Impl
    have hsup : L.lift S ⊔ L.lift S' ≤ L.lift (S ⊔ S') :=
      sup_le (L.mono le_sup_left) (L.mono le_sup_right)
    have m1 := rank_sup_add_rank_inf S S'
    have prodEqMul := rank_sup_add_rank_inf (L.lift S) (L.lift S')
    rw [← hinf] at prodEqMul
    refine ⟨?_, ?_⟩
    · rw [hRelEqSub, hrel, ← hinf, abs_le]
      constructor <;> linarith
    · rw [hrel, inf_eq_right.2 hsup]
      linarith
  · have e2 := L.length S'
    rw [inf_eq_left.2 (hle.trans hS)] at e2
    simp only [Set.mem_Icc] at e1 e2
    have hK : rank (S' ⊓ X.submoduleMatrix_5 P) ≤ rank (S ⊓ X.submoduleMatrix_5 P) := strictMono_rank.monotone (inf_le_inf_right _ hle)
    linarith

end Arithmetic.AbcPolynomialMethod

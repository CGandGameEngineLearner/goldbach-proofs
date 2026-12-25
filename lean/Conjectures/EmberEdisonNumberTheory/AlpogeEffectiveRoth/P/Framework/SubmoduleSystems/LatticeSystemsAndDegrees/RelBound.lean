module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relLe {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V :=
  fun _ hx => aevalMemSubmodule_3.2 fun i => h (aevalMemSubmodule_3.1 hx i)

theorem directSumSubmodulesIdentity_2 (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).directSum (pow κ U) :=
  aEqB fun x => by simp only [aevalMemSubmodule_3, directSumSubmodulesIffInl, Sum.forall]

theorem comapSubmoduleIdentity_16 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (U : M.Sub Unit) :
    (pow κ U).comap t = pow ι U := by
  refine le_antisymm (fun x hx => ?_) (comapSubmoduleIff_3.1 (arithmeticActionSumMemLe t U))
  rw [← arithmeticActionEqEval (R := R) x, ← h, arithmeticActionIdentity]
  exact arithmeticActionSumMemLe s U ⟨_, hx, rfl⟩
end SubmoduleSystem.Sub

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleSystem SubmoduleSystem.Sub

theorem relIdentity_76 (e : ι ≃ κ) (U V : M.toSubmoduleSystem.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h₁ : matrixInProof_76 R e.symm * (matrixInProof_76 R e.symm).transpose = 1 := matrixEqOne_21 e.symm.injective
  have h₂ : (matrixInProof_76 R e.symm).transpose * matrixInProof_76 R e.symm = 1 := (Matrix.mul_eq_one_comm_of_equiv e.symm).1 h₁
  rw [← powEqObj h₁ U, ← powEqObj h₁ V, M.relIdentity_10 h₂]

theorem relEqCard (ι : Type) [Fintype ι] (U V : M.toSubmoduleSystem.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [M.relIdentity_76 e, ih, Fintype.card_congr e]
  · rw [M.rel_eq_zero_of_le (sIdentity_2 _ _).le]; simp
  · intro α _ ih
    rw [M.relIdentity_76 (Equiv.optionEquivSumPUnit.{0} α).symm, directSumSubmodulesIdentity_2, directSumSubmodulesIdentity_2, M.relIdentity_13, ih, nIdentity,
      nIdentity, Fintype.card_option, Nat.cast_succ, add_mul, one_mul]

theorem relIdentity_9 {A C : M.toSubmoduleSystem.Sub ι} (h : A ≤ C) (B : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.relIdentity, sup_right_comm, sup_eq_right.2 h, M.relIdentity_7]

theorem relBound_19 (A B N : M.toSubmoduleSystem.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have h₁ : M.rel (A ⊔ B) N ≤ M.rel B (A ⊔ N) + M.rel A N := by
    have := M.relBound_2 (A ⊔ B) (A ⊔ N) N
    rwa [M.relIdentity_9 le_sup_left, M.relIdentity] at this
  have h₂ : M.rel B (A ⊔ N) + M.rel (A ⊓ B) N ≤ M.rel B N := by
    rw [← M.rel_inf B N, M.rel_add (le_sup_right : B ⊓ N ≤ A ⊓ B ⊔ B ⊓ N) (sup_le inf_le_right inf_le_left),
      M.relIdentity]
    exact add_le_add (M.relBound _ (sup_le_sup inf_le_left inf_le_right)) (M.relBound _ inf_le_right)
  calc _ ≤ M.rel B (A ⊔ N) + M.rel A N + M.rel (A ⊓ B) N := add_le_add h₁ le_rfl
    _ = M.rel A N + (M.rel B (A ⊔ N) + M.rel (A ⊓ B) N) := by ring
    _ ≤ _ := add_le_add le_rfl h₂

theorem relBound_37 (t : Matrix κ ι R) (A : M.toSubmoduleSystem.Sub ι) {N : M.toSubmoduleSystem.Sub ι} {N' : M.toSubmoduleSystem.Sub κ}
    (h : N.map t ≤ N') : M.rel (A.map t) N' + M.rel (A ⊓ comap t ⊥) N ≤ M.rel A N := by
  rw [← M.rel_inf A N, M.relIdentity_8 t (inf_le_left : A ⊓ N ≤ A)]
  exact add_le_add (M.relBound _ ((monoIdentity t inf_le_right).trans h)) (M.relBound _ inf_le_right)
end MeasuredSubmoduleSystem

end ArithmeticProofFramework

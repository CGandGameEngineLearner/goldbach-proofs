module

public import Mathlib

@[expose] public section

open Finset OrderDual
open scoped ENNReal
namespace ArithmeticProofFramework.FlatRealization.IsModularLatticeSupLeSupRightTheory

structure LatticeRelOfLeOfDualData (L : Type*) [Lattice L] where
  rel : L → L → ℝ≥0∞
  of_le : ∀ {A B}, A ≤ B → rel A B = 0
  inf : ∀ A B, rel A (A ⊓ B) = rel A B
  sup : ∀ A B, rel (A ⊔ B) B = rel A B
  add : ∀ {A B C}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  strict : ∀ {A B}, rel A B = 0 → A ≤ B

namespace LatticeRelOfLeOfDualData
variable {L : Type*} [Lattice L] (M : LatticeRelOfLeOfDualData L)

def evalIdentity_3 : LatticeRelOfLeOfDualData Lᵒᵈ where
  rel A B := M.rel (ofDual B) (ofDual A)
  of_le h := M.of_le h
  inf A B := (congrArg (M.rel · _) (sup_comm (ofDual A) (ofDual B))).trans (M.sup _ _)
  sup A B := (congrArg (M.rel _) (inf_comm (ofDual A) (ofDual B))).trans (M.inf _ _)
  add h h' := (M.add (A := ofDual _) h' h).trans (add_comm _ _)
  strict h := M.strict h

theorem relBound_17 {A A' : L} (h : A ≤ A') (B : L) : M.rel A B ≤ M.rel A' B := by
  rw [← M.sup A, ← M.sup A', M.add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem relBound_24 (A : L) {B B' : L} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  rw [← M.inf A B, ← M.inf A B', M.add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem mono {A A' B B' : L} (h : A ≤ A') (h' : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.relBound_17 h B).trans (M.relBound_24 A' h')

theorem relBound_34 (A B C : L) : M.rel A C ≤ M.rel A B + M.rel B C := by
  rw [← M.sup A B, ← M.inf B C, ← M.add inf_le_left le_sup_right]
  exact M.mono le_sup_left inf_le_right

theorem relIdentity_33 (A : L) {B C : L} (h : B ≤ C) : M.rel (A ⊔ B) C = M.rel A C := by
  rw [← M.sup, sup_assoc, sup_eq_right.2 h, M.sup]

theorem relIdentity_30 {A S : L} (h : A ≤ S) (C : L) : M.rel A (C ⊓ S) = M.rel A C := by
  rw [← M.inf, inf_comm C, ← inf_assoc, inf_eq_left.2 h, M.inf]

theorem aBound_3 {A B C : L} (h : M.rel (A ⊔ B) C ≤ M.rel B C) (hfin : M.rel B C ≠ ∞) : A ≤ B ⊔ C := by
  rw [← M.sup, M.add le_sup_right (sup_le_sup_right le_sup_right C), M.sup B C] at h
  have h0 := (ENNReal.add_le_add_iff_right hfin).1 (h.trans_eq (zero_add _).symm)
  exact le_sup_left.trans (le_sup_left.trans (M.strict (le_zero_iff.1 h0)))

theorem aLeB_13 {A B : L} (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense h))

variable [IsModularLattice L]

theorem split {A B : L} (h : B ≤ A) (X : L) : M.rel (A ⊔ X) (B ⊔ X) + M.rel (A ⊓ X) (B ⊓ X) = M.rel A B := by
  have h₁ : M.rel (A ⊔ X) (B ⊔ X) = M.rel A (B ⊔ A ⊓ X) := by
    rw [M.relIdentity_33 A le_sup_right, ← M.inf, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm X]
  have h₂ : M.rel (A ⊓ X) (B ⊓ X) = M.rel (B ⊔ A ⊓ X) B := by
    rw [M.relIdentity_30 inf_le_right, sup_comm, M.sup]
  rw [h₁, h₂, ← M.add le_sup_left (sup_le h inf_le_left)]

theorem cardLeLog (A B X : L) : M.rel (A ⊓ X) (B ⊓ X) ≤ M.rel A B := by
  rw [← M.inf A B, ← M.split inf_le_left X]
  exact le_add_left (M.relBound_24 _ (inf_le_inf_right _ inf_le_right))

theorem relBound_40 (A B A' B' : L) :
    M.rel (A ⊔ A') (B ⊔ B') + M.rel (A ⊓ A') (B ⊓ B') ≤ M.rel A B + M.rel A' B' := by
  have key : ∀ {A B A' B' : L}, B ≤ A → B' ≤ A' →
      M.rel (A ⊔ A') (B ⊔ B') + M.rel (A ⊓ A') (B ⊓ B') = M.rel A B + M.rel A' B' := fun {A B A' B'} h h' => by
    rw [M.add (sup_le_sup_right h B') (sup_le_sup_left h' A), M.add (inf_le_inf_right B' h) (inf_le_inf_left A h'),
      ← M.split h B', ← M.split h' A, sup_comm A' A, sup_comm B' A, inf_comm A' A, inf_comm B' A]
    ring
  rw [← M.sup A B, ← M.sup A' B', ← key le_sup_right le_sup_right]
  exact add_le_add (M.relBound_17 (sup_le_sup le_sup_left le_sup_left) _)
    (M.relBound_17 (inf_le_inf le_sup_left le_sup_left) _)

theorem relBound_70 (A B A' B' : L) : M.rel (A ⊔ A') (B ⊔ B') ≤ M.rel A B + M.rel A' B' :=
  le_self_add.trans (M.relBound_40 A B A' B')

theorem relBound_38 (A B A' B' : L) : M.rel (A ⊓ A') (B ⊓ B') ≤ M.rel A B + M.rel A' B' :=
  le_add_self.trans (M.relBound_40 A B A' B')

theorem relBound_27 (A A' B : L) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  simpa using M.relBound_70 A B A' B

theorem relBound_46 (A B B' : L) : M.rel A (B ⊓ B') ≤ M.rel A B + M.rel A B' := by
  simpa using M.relBound_38 A B A B'

theorem relBound_44 [OrderBot L] {J : Type*} (s : Finset J) (A : J → L) (B : L) :
    M.rel (s.sup A) B ≤ ∑ j ∈ s, M.rel (A j) B := by
  induction s using Finset.cons_induction with
  | empty => simp [M.of_le bot_le]
  | cons j s hj ih => rw [sup_cons, sum_cons]; exact (M.relBound_27 _ _ _).trans (by gcongr)

theorem relBound_33 [OrderTop L] {J : Type*} (s : Finset J) (A : L) (B : J → L) :
    M.rel A (s.inf B) ≤ ∑ j ∈ s, M.rel A (B j) := by
  induction s using Finset.cons_induction with
  | empty => simp [M.of_le le_top]
  | cons j s hj ih => rw [inf_cons, sum_cons]; exact (M.relBound_46 _ _ _).trans (by gcongr)

theorem relIdentity_22 {A S B U K : L} (hA : A ≤ S ⊔ B) (hU : U ≤ S) (hB : B ≤ K) :
    M.rel A (U ⊔ K) = M.rel A (U ⊔ B ⊔ (S ⊓ K ⊔ B)) := by
  rw [← M.relIdentity_30 hA, sup_inf_assoc_of_le _ (hU.trans le_sup_left), inf_comm K, sup_comm S,
    sup_inf_assoc_of_le _ hB, sup_assoc, sup_comm (S ⊓ K), ← sup_assoc B, sup_idem]

theorem relIdentity_37 {A C S B : L} (hA : A ≤ S) (hC : C ≤ S) (hB : B ⊓ S ≤ C) : M.rel A C = M.rel (A ⊔ B) (C ⊔ B) := by
  rw [M.relIdentity_33 _ le_sup_right, ← M.relIdentity_30 hA (C ⊔ B), sup_inf_assoc_of_le _ hC, sup_eq_left.2 hB]

end LatticeRelOfLeOfDualData
end ArithmeticProofFramework.FlatRealization.IsModularLatticeSupLeSupRightTheory

import Conjectures.TriangleLogSaving.Oh04.Base
namespace OI
open Finset

def fork (A B C U : Finset ℕ) : Prop :=
  A ∩ B ⊆ C ∧ ((A \ C) ∪ (B \ C) ∪ (A ∩ B)) ⊆ U

def Cases (A B C U : Finset ℕ) : Prop :=
  U ⊆ A ∨ U ⊆ B ∨ U ⊆ C ∨ A ⊆ U ∨ B ⊆ U ∨ C ⊆ U ∨
    fork A B C U ∨ fork B C A U ∨ fork C A B U
end OI

import Conjectures.TriangleLogSaving.Pa05.OV.Upper
import Conjectures.TriangleLogSaving.Pa05.OV.Lower
import Conjectures.TriangleLogSaving.Pa05.OV.Tape
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/- SPDX-License-Identifier: Apache-2.0
   Work in the space of the 181 signed readout differences.
   Repeated entries outside the finite domain are irrelevant. -/
namespace CollisionSpan
open XFour Finset
open scoped Classical
noncomputable section

abbrev V := Fin 181 → ℝ
abbrev W := Fin 171 → ℝ
def M : Finset (Finset ℕ) := I.image r

def pos (x : ℕ → ℝ) := ∀ z ∈ D, 0 < x z
def equalOn (G : Finset (Finset ℕ)) (x y : ℕ → ℝ) :=
  ∀ U ∈ G, sc x U ^ 2 = sc y U ^ 2
def obs (x y : ℕ → ℝ) : V := fun i => sc x (r i.val) - sc y (r i.val)
def dir (G : Finset (Finset ℕ)) (a : V) :=
  ∃ x y : ℕ → ℝ, pos x ∧ pos y ∧ equalOn G x y ∧ a = obs x y
def space (G : Finset (Finset ℕ)) := Submodule.span ℝ {a : V | dir G a}
def lift (f : ℕ → ℤ) : V := fun i => (f i.val : ℝ)
def mass (U : Finset ℕ) (x : ℕ → ℝ) : ℝ := ∑ z ∈ U, x z
def fits (U Z : Finset ℕ) := (∃ i ∈ U, i ∈ Z) ∧ (∃ i ∈ U, i ∉ Z) ∧ (∃ i ∈ Z, i ∉ U)
instance (U Z : Finset ℕ) : Decidable (fits U Z) := by unfold fits; infer_instance

def response (p : ℕ → ℤ) (A : Finset ℕ) (den : ℤ) :=
  den ≠ 0 ∧ ∀ x : ℕ → ℝ, (∑ i ∈ I, (p i : ℝ) * sc x (r i)) = (den : ℝ) * sc x A

def annihilator (S : Finset ℕ) (f : ℕ → ℤ) :=
  ∀ j ∈ Ico 171 181, ∑ i ∈ S, adj j i * f i = 0
instance (S : Finset ℕ) (f : ℕ → ℤ) : Decidable (annihilator S f) := by
  unfold annihilator
  infer_instance

def seed (S : Finset ℕ) (f : ℕ → ℤ) : V := fun i =>
  if i.val ∈ S then (f i.val : ℝ) else 0

def goodSeed (S : Finset ℕ) (f : ℕ → ℤ) := S ⊆ I ∧ (∀ i ∈ S, f i ≠ 0) ∧ annihilator S f
instance (S : Finset ℕ) (f : ℕ → ℤ) : Decidable (goodSeed S f) := by
  unfold goodSeed; infer_instance

end
end CollisionSpan

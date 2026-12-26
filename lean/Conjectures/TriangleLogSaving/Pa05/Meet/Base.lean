import Conjectures.TriangleLogSaving.Pa05.Dim.Response
import Conjectures.TriangleLogSaving.Pa05.Dim.Tri

/- SPDX-License-Identifier: Apache-2.0
   Each repair leaves thirty directions on the common triangles.
   The remaining directions, when present, live on two-point supports. -/
namespace CollisionSpan
open XFour Finset
open scoped Classical

def independentAt (k l n : ℕ) : Prop :=
  let i := coord n 0
  let j := coord n 1
  valAt k n i * valAt l n j ≠ valAt k n j * valAt l n i

instance (k l n : ℕ) : Decidable (independentAt k l n) := by
  unfold independentAt
  dsimp only
  infer_instance

noncomputable def coreSpan (k : ℕ) := Submodule.span ℝ (vector k '' (↑core : Set ℕ))

def GoodRepairs : Prop :=
  ∀ k ∈ range 42, fix k ∉ M ∧ ∀ F ∈ (insert (fix k) M).powersetCard 4,
    ¬ ∃ m, pos m ∧ ∀ U ∈ F, sc m U = 0

def exactSet (G F : Finset (Finset ℕ)) :=
  ∃ x y, pos x ∧ pos y ∧ (¬ ∀ i ∈ D, x i = y i) ∧ equalOn G x y ∧
    (G.filter fun U => sc x U ≠ sc y U) = F
def sharedThree (k l : ℕ) : Prop :=
  ∃ F ∈ M.powersetCard 3, exactSet (insert (fix k) (insert (fix l) M)) F
noncomputable def commonDim (k l : ℕ) := Module.finrank ℝ (one k ⊓ one l : Submodule ℝ V)
def depths : Finset ℕ := {5,6,7,8,9,24,25,30}
def distinctIds : Finset (ℕ × ℕ) :=
  ((range 42) ×ˢ (range 42)).filter fun p => p.1 ≠ p.2

end CollisionSpan

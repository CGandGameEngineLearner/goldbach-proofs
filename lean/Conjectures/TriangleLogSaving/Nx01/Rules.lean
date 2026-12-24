import Conjectures.TriangleLogSaving.Nx01.Catalog
import Conjectures.TriangleLogSaving.Nx01.Inv

namespace XFour
open Finset

def recovers (T : Finset ℕ) : Prop := tag T < 1473 ∧ S (tag T) = T
instance (T : Finset ℕ) : Decidable (recovers T) := by unfold recovers; infer_instance

def u (i : ℕ) : ℤ := adj 171 i + 17*adj 172 i + 169*adj 173 i + 1729*adj 174 i
def v (i : ℕ) : ℤ := 13*adj 171 i + 257*adj 172 i + 827*adj 173 i + 11*adj 174 i
def w (i : ℕ) : ℤ := 23*adj 171 i + 157*adj 172 i + 29*adj 173 i + 919*adj 174 i

def minor (i j : ℕ) : ℤ := u i * v j - u j * v i
def test3 (i j k : ℕ) : Prop :=
    w i * minor j k - w j * minor i k + w k * minor i j ≠ 0 ∨
    (minor i j = 0 ∧ minor i k ≠ 0) ∨ (minor i k = 0 ∧ minor i j ≠ 0) ∨
    (minor j k = 0 ∧ minor i j ≠ 0) ∨ recovers {i,j,k}
instance (i j k : ℕ) : Decidable (test3 i j k) := by unfold test3; infer_instance

def root (i : ℕ) : Prop :=
  u i ≠ 0 ∧ ∀ j ∈ nbr i, (minor i j ≠ 0 ∨ recovers {i,j}) ∧ ∀ k ∈ nbr i ∩ nbr j, test3 i j k
instance (i : ℕ) : Decidable (root i) := by unfold root; infer_instance
end XFour

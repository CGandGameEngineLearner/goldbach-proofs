import Conjectures.Cuts.Refute91aa5156dba2b1bae239b570
import Conjectures.TriangleLogSaving.WeightedRowLoss

open Finset BalancedCuts
open scoped Classical
namespace OGWitness

noncomputable section

def atom (x y z : ℕ) (c : ℝ) (i : ℕ) : ℝ :=
  if i = x then c else if i = y then 4-c else if i = z then 1 else 0

def TestPair (D : Block) (w v : Signal) : Prop :=
  ((∀ i ∈ D, 0 < w i) ∧ (∀ i ∈ D, 0 < v i)) ∨
  ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    w = atom x y z 1 ∧ v = atom x y z 2

def Actual (Q : Block) (H : Family) : Prop :=
  ∀ e ∈ H, ∀ w v : Signal, TestPair Q w v →
    (∀ s ∈ H.erase e,
       (∑ x ∈ Q, if x ∈ JRSeven.cut s then -w x else w x)^2 =
       (∑ x ∈ Q, if x ∈ JRSeven.cut s then -v x else v x)^2) → ∀ x ∈ Q, w x = v x

def Indexed {α : Type} [DecidableEq α] (M : Finset α) (c : α → Block) : Prop :=
  ∀ E ∈ M, ∀ w v : Signal, TestPair TapeRigidity.pts w v →
    (∀ U ∈ M.erase E, read TapeRigidity.pts (c U) w ^ 2 =
      read TapeRigidity.pts (c U) v ^ 2) → ∀ i ∈ TapeRigidity.pts, w i = v i

end
end OGWitness

import Conjectures.TriangleLogSaving.Ov01.Bound
import Conjectures.TriangleLogSaving.Ov01.Order
import Conjectures.TriangleLogSaving.Ov01.Direction
import Conjectures.TriangleLogSaving.Ov01.Centers
namespace OV01
open PairErasure Finset

def Exact (F : Finset (Finset ℕ)) : Prop :=
  ∃ w v : ℕ → ℝ, Pos w ∧ Pos v ∧ (¬ ∀ x ∈ D, w x = v x) ∧
    (∀ C ∈ M, (obs C w)^2 = (obs C v)^2) ∧
    (∀ C, C ∈ F ↔ C ∈ M ∧ obs C w ≠ obs C v)

end OV01

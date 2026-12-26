import Conjectures.TriangleLogSaving.Ox03.Base
namespace OX3
open F Finset
open scoped Classical
noncomputable section
def board (k : ℕ) (q : State) := B ∪ (couple k ∪ dry q)
def block (k i j : ℕ) := couple k ∪ {r i,r j}
def edges : Finset (ℕ × ℕ) :=
  {(12,5),(12,0),(17,5),(17,0),(78,0),(109,12),(120,78),(120,17),(152,109),(152,5)}
def tenShape (q : State) : Prop :=
  q.1.1 = 1848 ∧ q.2.1 ≠ 3419 ∧ q.2.2 ∈ ({4220,4222,4224,4226} : Finset ℕ)
instance (q : State) : Decidable (tenShape q) := by unfold tenShape; infer_instance
def unitShape (q : State) : Prop := q.2.1 = 4478
instance (q : State) : Decidable (unitShape q) := by unfold unitShape; infer_instance

end
end OX3

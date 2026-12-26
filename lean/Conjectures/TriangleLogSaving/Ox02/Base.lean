import Conjectures.TriangleLogSaving.Os04.Finish
namespace OX2
open Finset F
open scoped Classical
noncomputable section
def pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
def eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
def same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
def diff := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => M.filter fun C => lin C w ≠ lin C v
def exactSet := fun M F => ∃ w v, pos w ∧ pos v ∧ ¬ eqD w v ∧ same M w v ∧ diff M w v = F
def family := (E.powersetCard 10).filter fun H => ten H ∧ fullRank (B ∪ H)
def best := family.filter fun H => (quads (B ∪ H)).card = 4
end
end OX2

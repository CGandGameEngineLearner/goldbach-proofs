import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Speed
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Archive

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Scan
open FourPlan Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {n m a b : ℕ} {P : List ℕ} {S : Finset Alt}


def CheckedRange (a b : ℕ) := ∀ k ∈ Ico a b, run archive k = true

instance (a b : ℕ) : Decidable (CheckedRange a b) := by
  unfold CheckedRange
  infer_instance

theorem CheckedRange.merge {c : ℕ}
    (u : CheckedRange a b) (v : CheckedRange b c) : CheckedRange a c := by
  intro j hj
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  rcases lt_or_ge j b with l|h
  · exact u _ (mem_Ico.mpr ⟨lo,l⟩)
  · exact v _ (mem_Ico.mpr ⟨h,hi⟩)


end Scan

end TapeRigidity.JD04
end

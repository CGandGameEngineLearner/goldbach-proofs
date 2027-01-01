import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockCuts
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockKernelSplit
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockKernelDye
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockSpinAny
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockSpinTensor
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockSteps
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockEnd
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockPrice

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical

variable {l D : ℕ}
abbrev Slot (l D : ℕ) := T D × E l
abbrev Bits (l D : ℕ) := Slot l D → Bool

def dt (β : ℝ) (D : ℕ) := β / 2 / ((D:ℝ)+1)
def law (β : ℝ) (p : FixedClock.Path l D) := ∏ i, ker l (dt β D) (p i)
def joint (β t : ℝ) (p : FixedClock.Path l D) (u : Spins l D) := law β p * dye t p u

def mask (p : FixedClock.Path l D) : Bits l D := fun z => decide (z.2 ∈ (p z.1).2)
def bit (p : FixedClock.Path l D) (z : Slot l D) : ℝ := if mask p z then 1 else 0

def tip (e : E l) : X l := FSM.tip (L:=l+3) e
def alone (A : Finset (E l)) (e : E l) : Prop :=
  ∀ i ∈ A, i ∈ Patch.touch {e.1,tip e} → i = e
def bad (e : E l) (w : W l) : ℝ :=
  if e ∈ w.2 ∧ ¬(alone w.2 e ∧ w.1 e.1 = tip e ∧ w.1 (tip e) = e.1) then 1 else 0

def long (k : ℕ) (σ : Perm (X l)) (x : X l) : ℝ := if Alive σ x k then 1 else 0
def score (k : ℕ) (a : X l → ℝ) (σ : Perm (X l)) := ∑ x, a x * long k σ x
end FTOD.FLC

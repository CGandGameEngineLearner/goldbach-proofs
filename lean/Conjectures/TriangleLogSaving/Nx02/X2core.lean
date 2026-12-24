import Mathlib
import Conjectures.TriangleLogSaving.Nx04.Positive
import Conjectures.TriangleLogSaving.Nx04.Graph
import Conjectures.TriangleLogSaving.Nx04.Tape

namespace X2
open XFour Finset
noncomputable section

def eqD (w v : ℕ → ℝ) : Prop := ∀ x ∈ D, w x = v x
def pos (w : ℕ → ℝ) : Prop := ∀ x ∈ D, 0 < w x
def agree (w v : ℕ → ℝ) : Prop := ∀ i ∈ I, sc w (r i)^2 = sc v (r i)^2
def pair (w v : ℕ → ℝ) : Prop := pos w ∧ pos v ∧ agree w v ∧ ¬ eqD w v

open scoped Classical in
def flip (w v : ℕ → ℝ) : Finset ℕ := I.filter fun i => sc w (r i) ≠ sc v (r i)

def tri (w v u : ℕ → ℝ) : Prop := pair w v ∧ pair w u ∧ pair v u

def propair (i j : ℕ) : Prop := ∀ l ∈ Ico 171 175, adj l i * rel j = adj l j * rel i
instance (i j : ℕ) : Decidable (propair i j) := by unfold propair; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rn_int : ∀ i ∈ I, rel i ≠ 0 := by decide +kernel

lemma rn (i : ℕ) (hi : i ∈ I) : (rel i : ℝ) ≠ 0 := by exact_mod_cast rn_int i hi

end
end X2

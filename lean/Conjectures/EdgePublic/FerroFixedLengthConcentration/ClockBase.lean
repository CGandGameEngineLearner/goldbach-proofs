import Conjectures.EdgePublic.FerroTwoRootClustering

noncomputable section
namespace FTOD.FixedClock
open Filter Finset Equiv Matrix NormedSpace Press
open scoped Classical Topology

abbrev E (l : ℕ) := X l × Fin 3
abbrev W (l : ℕ) := Perm (X l) × Finset (E l)
abbrev T (D : ℕ) := Fin (D+1)
abbrev Path (l D : ℕ) := T D → W l
abbrev Spins (l D : ℕ) := T D → Col l
variable {l D : ℕ}

def zeroW (l : ℕ) : W l := (1,∅)

def tick (e : E l) (w : W l) : W l := (w.1 * tau l e, insert e w.2)

def ker (l : ℕ) (s : ℝ) (w : W l) : ℝ :=
  exp (s • EndWindow.Last.gen tick univ) (zeroW l) w

def valid (p : Path l D) (u : Spins l D) : Prop :=
  ∀ i, u (i+1) = u i ∘ (p i).1

def dye (h : ℝ) (p : Path l D) (u : Spins l D) : ℝ :=
  if valid p u then Real.exp (h * spinSum (u 0)) else 0

def net (p : Path l D) := Clock.joined (fun i : T D => (p i).1)

end FTOD.FixedClock

import Conjectures.EdgePublic.FerroDisjointBlockDeficit

noncomputable section
namespace FTOD.Press

def xi (b : Bool) : ℂ := if b then 1 + Complex.I else 1 - Complex.I

def pulse (α : ℝ) (b : Option Bool) (z : ℂ) (X Y χ : ℝ) : ℂ :=
  match b with
  | none => 1
  | some i => (1 + α * xi i * X) * (1 + α * xi i * Y) + (α : ℂ)^2 * z * χ

def row {Ω J : Type} [Fintype Ω] [Fintype J] (w : Ω → ℝ) (X Y χ : Ω → J → ℝ)
    (t α : ℝ) (ι : J → Option Bool) (z : ℂ) :=
  ∑ u, (w u:ℂ) * ∏ j, pulse α (ι j) z (X u j) (Y u j) (χ u j) *
    (Real.exp (-t*α*(X u j+Y u j)):ℂ)

abbrev Col (l : ℕ) := X l → Bool
abbrev Pairs (l : ℕ) (J : Type) := (J × Bool) ≃ X l

variable {l : ℕ} {J : Type} [Fintype J]
def face (e : Pairs l J) (m : ℝ) (b : Bool) (u : Col l) (j : J) :=
  spinValue (u (e (j,b))) - m
def edgeSum (e : Pairs l J) (m : ℝ) (u : Col l) (j : J) :=
  face e m false u j + face e m true u j
def diagLaw (l : ℕ) (β t : ℝ) (u : Col l) := Axis.tilted l β t u u / part l β t

def gate (α m : ℝ) (b : Option Bool) (z : ℂ) (u v : Bool → Bool) : ℂ :=
  (if u = v then pulse α b z (spinValue (u false)-m) (spinValue (u true)-m) 0 else 0) +
  (if v = fun i => u (!i) then (if b.isSome then (α:ℂ)^2 * z else 0) else 0)

def reading (e : Pairs l J) (β t α m : ℝ) (ι : J → Option Bool) (z : ℂ) : ℂ :=
  (∑ u : Col l, ∑ v : Col l, (Axis.tilted l β t u v : ℂ) *
    ∏ j, gate α m (ι j) z (fun i => u (e (j,i))) (fun i => v (e (j,i))) *
      (Real.exp (-t*α*edgeSum e m u j):ℂ)) / (part l β t:ℂ)

def Pattern (e : Pairs l J) (β t m : ℝ) (w : Col l → ℝ) : Prop :=
  ∀ f : (J → ℝ) → ℝ, ∑ u, w u * f (edgeSum e m u) =
    ∑ u, diagLaw l β t u * f (edgeSum e m u)

def signPart {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (χ : Ω → J → ℝ) (v : ℝ) :=
  ∑ u, w u * Real.exp (v * ∑ j, χ u j)

end FTOD.Press

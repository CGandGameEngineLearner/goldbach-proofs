import Conjectures.EdgePublic.FerroTwoRootClustering

noncomputable section
namespace FTOD.HC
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

def small (β : ℝ) (D : ℕ) := β / 4 / D

def time (β : ℝ) (D : ℕ) (i : T D) :=
  if i = Fin.last D then β/4 else small β D

def law (β : ℝ) (p : Path l D) : ℝ := ∏ i, ker l (time β D i) (p i)

def valid (p : Path l D) (u : Spins l D) : Prop :=
  ∀ i, u (i+1) = u i ∘ (p i).1

def dye (h : ℝ) (p : Path l D) (u : Spins l D) : ℝ :=
  if valid p u then Real.exp (h * spinSum (u 0)) else 0

def joint (β h : ℝ) (p : Path l D) (u : Spins l D) := law β p * dye h p u

def seen (p : Path l D) : Finset (E l) :=
  univ.biUnion (fun i : Fin D => (p i.castSucc).2)

def net (p : Path l D) := Clock.joined (fun i : T D => (p i).1)

def slab (l : ℕ) (β h : ℝ) (F : Finset (E l) → ℝ) :=
  ∑' k : ℕ × ℕ, (β/4)^(k.1+k.2)/((k.1.factorial:ℝ)*k.2.factorial) *
    (∑ e : Fin k.1 → E l, ∑ f : Fin k.2 → E l,
     weight h ((FSM.net (tau l) e).trans (FSM.net (tau l) f))*F (univ.image e))

def other (x : X l) := FSM.tip (L:=l+3) (x,0)

def face (s : ℝ) (x : X l) (u v : Col l) : ℝ :=
  if u x = u (other x) then (1+s)⁻¹ else
    if u x ≠ v x ∧ u (other x) ≠ v (other x) then 0 else 1

def proxy (s : ℝ) (x : X l) (u : Spins l D) :=
  ∏ i : Fin D, face s x (u i.castSucc) (u (i.castSucc+1))

def miss (x : X l) (A : Finset (E l)) : ℝ :=
  if (x,0) ∈ A then 0 else 1

end FTOD.HC

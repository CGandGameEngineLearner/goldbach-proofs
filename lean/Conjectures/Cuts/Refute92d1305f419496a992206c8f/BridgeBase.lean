import Conjectures.TriangleLogSaving.Gr05.Defs

-- Uses our verified GR05 definitions for the Fourier phase.
open Finset
noncomputable section
namespace AsymG
open Crown

def W (n : ℕ) := Icc (-(n:ℤ)) (n:ℤ)

def corr (X Y : Finset ℕ) (f g : ℕ → ℝ) (d : ℤ) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, if (y:ℤ)-x=d then f x*g y else 0

end AsymG

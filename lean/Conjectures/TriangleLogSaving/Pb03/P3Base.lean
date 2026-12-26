import Conjectures.TriangleLogSaving.Ox04.Lower
namespace P3
open F Finset OX4
open scoped Classical
noncomputable section
def stock : State := ((1856,2297),(3090,4226))
def coreTen := couple 5 ∪ dry stock
def more : Finset (Finset ℕ) := {{37,43},{30,63},{29,50},{37,53}}
def H := coreTen ∪ more
def pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
def eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
def same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
def inj := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → same M w v → eqD w v
def safe := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ C ∈ M, inj p (M.erase C)

end
end P3

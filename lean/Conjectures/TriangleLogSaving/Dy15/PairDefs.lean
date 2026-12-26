import Conjectures.TriangleLogSaving.Dy14.PrimeMomentsDefs
import Conjectures.TriangleLogSaving.Dy14.WindowMean

/-! Ordered pairs below a variable upper cutoff, with product above the square root. -/

namespace TriangleDensity
open Finset
noncomputable section

def pairSet (N : ℕ) (b : ℝ) : Finset (ℕ × ℕ) :=
  (upto N b ×ˢ upto N b).filter (fun z => z.1 < z.2 ∧ N < (z.1 * z.2) ^ 2)

def pairKernel (u v : ℝ) : ℝ := (u - v) ^ 2 - (1 - u - v) ^ 2 / 3

def pairWeight (N p q : ℕ) : ℝ := tp N p * tp N q * pairKernel (tp N p) (tp N q)

def pairScore (N : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  ∑ z ∈ pairSet N b, if z.1 * z.2 ∣ n then pairWeight N z.1 z.2 else 0

def pairMass (N : ℕ) (b : ℝ) : ℝ :=
  ∑ z ∈ pairSet N b, pairWeight N z.1 z.2 / ((z.1 * z.2 : ℕ) : ℝ)

def pairAbsMass (N : ℕ) (b : ℝ) : ℝ :=
  ∑ z ∈ pairSet N b, |pairWeight N z.1 z.2| / ((z.1 * z.2 : ℕ) : ℝ)

theorem mem_pairSet {N p q : ℕ} {b : ℝ} :
    (p,q) ∈ pairSet N b ↔
      (p ∈ upto N b ∧ q ∈ upto N b) ∧ p < q ∧ N < (p * q) ^ 2 := by
  simp only [pairSet, mem_filter, mem_product]

end
end TriangleDensity

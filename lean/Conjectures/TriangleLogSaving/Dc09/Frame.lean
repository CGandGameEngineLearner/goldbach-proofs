import Conjectures.TriangleLogSaving.Dc09.Height
import Conjectures.TriangleLogSaving.Dc09.Resist
import Conjectures.TriangleLogSaving.Dc09.Fees

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Dike

open scoped Topology

open Wdg Lanes

def pitch (K : ℕ) : ℝ := H / (K:ℝ)^2
def edgeN (K : ℕ) (δ : ℝ) : ℕ := ⌊δ/pitch K⌋₊ - 1
def lengthL (K : ℕ) : ℝ := log ((8^K : ℕ) : ℝ)
def normC (K N : ℕ) (X : ℝ) := sg N * X / lengthL K ^ 3

structure Region (K Z N D : ℕ) (X V d δ η : ℝ) : Prop extends Site K Z N D X V d δ where
  base : Z = 8^K
  up : 0 < η
  us : η ≤ 1/100000
  small : δ ≤ η/100
  roomK : 10^6 ≤ η*(K:ℝ)
  roomD : 10^6 ≤ η^2*δ*(K:ℝ)
  ample : sg N ≤ 100*log Z
  largeG : sg N*X/((K:ℝ)*(log Z)^3) ≤ (gold N).card

end Dike

import Conjectures.TriangleLogSaving.Gh08.Defs
import Conjectures.TriangleLogSaving.Dc04.Defs

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Uses our verified GH08 logarithmic layers and DC04 Fourier definitions.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace FArc

open scoped Topology

open DR AreaH
variable {n H T : ℕ} {a : ℝ}

def win (n H : ℕ) := (Icc 2 n).filter fun q => q.Prime ∧ n ≤ 4*(H*q) ∧ 2*(H*q) < n
def signal (n H : ℕ) (a : ℝ) := ∑ q ∈ win n H, e (a*(H*q:ℕ))
def tones (n : ℕ) := ((Icc 2 n) ×ˢ (Icc 2 n)).filter fun h =>
  let p := h.1
  let u := h.2
  p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧ n < u.minFac^4
def tagged (n : ℕ) (hi j : Bool) := (tones n).filter fun h =>
  (if hi then n^2 < h.1^5 else h.1^5 ≤ n^2) ∧
    (if j then ¬h.2.Prime else h.2.Prime)
def wave (n : ℕ) (hi j : Bool) (a : ℝ) :=
  ∑ h ∈ tagged n hi j, e (a*(h.1*h.2:ℕ))
def part (n : ℕ) (hi : Bool) (η : ℝ) :=
  layer n (leftE hi + η) (rightE hi - η)
def pattern (n : ℕ) (hi j : Bool) (η : ℝ) (a : ℝ) :=
  ∑ p ∈ part n hi η, ∑ r ∈ mults n p η j, signal n (p*r) a
def density (n : ℕ) (hi j : Bool) (η : ℝ) :=
  ∑ p ∈ part n hi η, ∑ r ∈ mults n p η j, (1/(p:ℝ))*(1/(r:ℝ))*(1/(1-lv n p-lv n r))
def main (hi j : Bool) :=
  ∫ t in leftE hi..rightE hi, (1/t)*curve j t
def big (T n : ℕ) : Prop := 1024 ≤ T ∧ log n ≤ T ∧ (T:ℝ) ≤ 2*log n ∧ (T:ℝ)^(1000000:ℕ) ≤ n

end FArc

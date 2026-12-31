import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Using the verified GreenTao SelbergWeights construction.

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

open GreenTao

def mixVal (W V R b n : ℕ) := selbergG V R * selbergSum V R (W*n+b) ^ 2

def mixNu (k w N V b : ℕ) (x : ZMod N) : ℝ :=
  mixVal (gtW w) V (gtR k N) b x.val

theorem mixNonneg (k w N V b : ℕ) (x : ZMod N) : 0 ≤ mixNu k w N V b x :=
  mul_nonneg (selbergG_nonneg _ _) (sq_nonneg _)

def gateP (W y : ℕ) := y.primesLE.filter fun p => ¬ p ∣ W
def sieveV (W R y : ℕ) := W * ∏ p ∈ R.primesLE.filter (fun p => y < p), p
theorem dividesV (W R y : ℕ) : W ∣ sieveV W R y := dvd_mul_right _ _
def countRate (W y : ℕ) : ℝ := ∏ p ∈ gateP W y, (1 - 1/(p:ℝ))
def passP (W y b x : ℕ) := ∀ p ∈ gateP W y, ¬ p ∣ W*x+b
def cutY (N : ℕ) := ⌊exp (2 * √(log N))⌋₊

def fogV (k w N : ℕ) := sieveV (gtW w) (gtR k N) (cutY N)
def fog (k w N b : ℕ) (x : ZMod N) : ℝ :=
  if passP (gtW w) (cutY N) b x.val then selbergG (fogV k w N) (gtR k N) else 0

end TileC

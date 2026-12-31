import Conjectures.TriangleLogSaving.Dc06.Defs

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lanes

open scoped Topology

open Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}

def h (K : ℕ) : ℝ := 1/(1000*(K:ℝ))
def a (δ : ℝ) : ℝ := δ/100
def wide (K i : ℕ) (δ : ℝ) := if i ≤ 1 ∨ 2*K ≤ i then a δ else h K

def left (K j i : ℕ) : ℝ := 17/20 - (i:ℝ)/(100*K) + 4*h K*j
def right (K j i : ℕ) : ℝ := (1/2 + h K)/left K j (K-1-i)

def A (K : ℕ) (δ : ℝ) (j i : ℕ) :=
  if i = 0 then 1-δ/4 else if i = K then 1+δ/5 else left K j i

def B (K : ℕ) (δ : ℝ) (j i : ℕ) :=
  if i = 0 then 1-δ/2 else if i = K then 1+δ/10 else right K j i

def pos (K : ℕ) (V δ : ℝ) (j i : ℕ) :=
  if Even i then
    (2:ℝ)^(K-i/2)*V*(if i = 0 then (B K δ j K)/2 else B K δ j (K-i/2))
  else
    (2:ℝ)^(i/2)*V*(if i = 2*K+1 then (A K δ j K)/2 else A K δ j (i/2))

end Lanes

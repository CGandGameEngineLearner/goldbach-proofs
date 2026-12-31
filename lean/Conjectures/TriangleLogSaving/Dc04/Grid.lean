import Conjectures.TriangleLogSaving.Dc04.World

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DR

open scoped Topology

def step (T B : ℕ) := B/(T^14) + 1
def cut (T B i : ℕ) := i * step T B
def quiet (T M P B n : ℕ) :=
  ∀ i : ℕ, i ≤ T^14 → cut T B i ≤ B →
    (∑ p ∈ range P, |conv M (T^400) p 0 (cut T B i) n|) * (T:ℝ)^9 ≤ (P:ℝ)*B
def running (n p u : ℕ) : ℝ := ∑ q ∈ Ico 0 u, wt q * wt (n-p*q)
def rect (Y : ℕ) (u v : ℝ) := (Icc 2 Y).filter fun (p : ℕ) => p.Prime ∧ u ≤ (p:ℝ) ∧ (p:ℝ) < v
def amount (Y n p : ℕ) (V v : ℝ) := ∑ q ∈ (rect Y V v).filter (fun q => (n-p*q).Prime),
  Real.log q * Real.log (n-p*q : ℕ)
def PB (Y d : ℕ) := 2*Y/(2^d) + 1
def BB (d : ℕ) := 4*2^d
def calm (T Y n : ℕ) := mild T n ∧ ∀ d : ℕ, d ≤ 2*T →
   Okay T (128*Y) (PB Y d) (BB d) → quiet T (128*Y) (PB Y d) (BB d) n
end DR

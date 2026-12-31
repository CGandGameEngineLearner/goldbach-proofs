import Mathlib

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AreaH

open scoped Topology

def lv (x p : ℕ) := Real.log p / Real.log x
def margin (x : ℕ) := Real.log 8 / Real.log x
def rate (x : ℕ) := 8*(Real.log x)^2/(3*(x:ℝ)^2)
def pool (x : ℕ) := (Icc 2 (2*x)).filter Nat.Prime
def layer (x : ℕ) (a b : ℝ) :=
  (pool x).filter fun p => a < lv x p ∧ lv x p ≤ b
def box (x H : ℕ) := (pool x ×ˢ pool x).filter fun t =>
   let k := H*t.1
   x ≤ k+t.2 ∧ k+t.2 < 2*x ∧ k+t.2 ≤ 4*k ∧ 2*k < k+t.2

def splitP (x p : ℕ) (η : ℝ) := layer x (1/4+η) ((1-lv x p)/2-η)
def mults (x p : ℕ) (η : ℝ) (j : Bool) :=
  if j then splitP x p η else ({1} : Finset ℕ)
def units (x : ℕ) (a b η : ℝ) (j : Bool) :=
  (layer x (a+η) (b-η)).sigma fun p => (mults x p η j).sigma fun r => box x (p*r)
def model (x : ℕ) (a b η : ℝ) (j : Bool) : ℝ :=
  rate x * (units x a b η j).card

def marks (n : ℕ) := ((Icc 2 n) ×ˢ (Icc 2 n)).filter fun a =>
  let p := a.1
  let u := a.2
  p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧
  (n-p*u).Prime ∧ n < u.minFac^4
def groupP (n : ℕ) (hi j : Bool) := (marks n).filter fun a =>
  (if hi then n^2 < a.1^5 else a.1^5 ≤ n^2) ∧ (if j then ¬a.2.Prime else a.2.Prime)
def actual (x : ℕ) (hi j : Bool) :=
  ((Ico x (2*x)).filter Even).sigma fun n => groupP n hi j
def leftE (hi : Bool) : ℝ := if hi then 2/5 else 1/3
def rightE (hi : Bool) : ℝ := if hi then 1/2 else 2/5

def kern (x H : ℕ) : ℝ := rate x * H * (box x H).card
def curve (j : Bool) (a : ℝ) : ℝ :=
  if j then Real.log (3-4*a) / (1-a) else 1/(1-a)

end AreaH

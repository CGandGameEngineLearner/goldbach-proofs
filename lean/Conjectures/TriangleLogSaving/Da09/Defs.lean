import Mathlib

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

def sg (N : ℕ) := 2 * ∏ p ∈ (Icc 3 N).filter Nat.Prime,
    (1 - 1/((p:ℝ)-1)^2) * (if p ∣ N then ((p:ℝ)-1)/((p:ℝ)-2) else 1)

def box (Y : ℕ) (u v : ℝ) := (Icc 2 Y).filter fun (p : ℕ) => p.Prime ∧ u ≤ (p:ℝ) ∧ (p:ℝ) < v

def band (Y : ℕ) (h U : ℝ) := box Y U ((1+h)*U)

def arcs (Y N : ℕ) (h U V : ℝ) :=
    ((band Y h U) ×ˢ (band Y h V)).filter fun e => (N-e.1*e.2).Prime

def net (Y N : ℕ) (h : ℝ) (P : ℕ → ℝ) (i : ℕ) := arcs Y N h (P i) (P (i+1))

def fine (N : ℕ) :=
  let I := (Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
  let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
  R.filter fun x => ¬∃ r : ℕ, r^2 = x

def gold (N : ℕ) := (fine N).filter Nat.Prime

structure Chain (Y N K D : ℕ) (h : ℝ) (P : ℕ → ℝ) : Prop where
  depth : 1 ≤ K
  big : 1024 ≤ Y
  nearN : Y ≤ N
  farN : 4*N ≤ 5*Y
  even : Even N
  pos : 0 < h
  tiny : h ≤ 1/100
  root : 2^(K-1)*(N/2) ≤ D^2
  root' : D^2 < 2^K*(N/2)
  low : 2*D < N/2
  sizes : ∀ i ≤ 2*K+1, 100 ≤ P i ∧ (Y:ℝ) ≤ (P i)^4 ∧ (1+h)*P i ≤ Y ∧ (N:ℝ) < (P i)^3
  bands : ∀ i ≤ 2*K+1, ∀ p ∈ band Y h (P i), D < p ↔ i = 0 ∨ i = 2*K+1
  apart : ∀ i ≤ 2*K+1, ∀ j ≤ 2*K+1, i ≠ j → Disjoint (band Y h (P i)) (band Y h (P j))
  rect : ∀ i ≤ 2*K, (N:ℝ)/4 ≤ P i * P (i+1) ∧ ((1+h)*P i)*((1+h)*P (i+1)) ≤ (N:ℝ)/2

end Lad

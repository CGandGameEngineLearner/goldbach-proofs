import Mathlib
import Conjectures.EdgePublic.TothQuantitativePrefixLaw

namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section

def distK (k : ℕ) (u : ℝ) (x : ℕ → ℝ) (π : Equiv.Perm (Fin k)) : ℝ :=
  ∑ i ∈ Finset.range k, |x i - u * ranksK k π i|

def observable (F : List (ℕ → ℝ) → ℝ) : Prop :=
  (∀ p, |F p| ≤ 1) ∧
  (∀ n : ℕ, Measurable (fun x : Fin n → (ℕ → ℝ) => F (List.ofFn x))) ∧
  (∀ (n : ℕ) (x y : Fin n → (ℕ → ℝ)) (r : ℝ), 0 ≤ r → (∀ i j, |x i j-y i j| ≤ r) →
    |F (List.ofFn x)-F (List.ofFn y)| ≤ r)

def finitePath (k : ℕ) (u q : ℝ) (F : List (ℕ → ℝ) → ℝ) (n : ℕ) (π : Equiv.Perm (Fin k)) : ℝ :=
  let read := fun (γ : Equiv.Perm (Fin k)) i => u * ranksK k γ i
  let go := fun (h : List (ℕ → ℝ) → Equiv.Perm (Fin k) → ℝ) (p : List (ℕ → ℝ)) γ =>
    (1-q)*h (p ++ [read γ]) γ + q * K_op k (h (p ++ [read γ])) γ
  (go^[n] (fun p γ => F (p ++ [read γ]))) [] π

def actual (d l : ℕ) (F : List (ℕ → ℝ) → ℝ) (n : ℕ) (σ : Equiv.Perm (X d l)) : ℝ :=
  (∑ e : Fin n → E d l, F (List.ofFn (fun j : Fin (n+1) => ranks d l
    ((((List.finRange n).take j.val).map (fun i => step d l (e i))).reverse.prod*σ)))) /
    ((d:ℝ)*V d l)^n

def prob (η : ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  min (x i) (max 0 (η-∑ j ∈ Finset.range i, x j))/η

def kernel (η lam : ℝ) (f : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :=
  f x + lam * ∑' i, ∑' j, prob η x i * prob η x j * (RefreshPath.payoff f x i j - f x)

def ideal (η lam : ℝ) (F : List (ℕ → ℝ) → ℝ) (n : ℕ) (x : ℕ → ℝ) :=
  let go := fun (h : List (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (p : List (ℕ → ℝ)) z =>
    kernel η lam (h (p ++ [z])) z
  (go^[n] (fun p z => F (p ++ [z]))) [] x

end
end Path765

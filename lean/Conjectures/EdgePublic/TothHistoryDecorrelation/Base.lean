import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

namespace History726
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
noncomputable section

def moment (d l : ℕ) (a t : ℝ) (g : (ℕ → ℝ) → ℝ) :=
  avg d l a (fun σ => (avg d l (t-a) (fun τ => g (ranks d l (τ*σ))))^2)

def var (d l : ℕ) (a t : ℝ) (g : (ℕ → ℝ) → ℝ) :=
  moment d l a t g - (avg d l t (fun σ => g (ranks d l σ)))^2

def err (d l : ℕ) (a t : ℝ) (g : (ℕ → ℝ) → ℝ) (m : ℝ) :=
  avg d l a (fun σ => (avg d l (t-a) (fun τ => g (ranks d l (τ*σ))) - m)^2)

end
end History726

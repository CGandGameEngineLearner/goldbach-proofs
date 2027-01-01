import Conjectures.EdgePublic.FerroTwoRootClustering

noncomputable section
namespace FTOD.CD
open Filter Finset Matrix Equiv
open scoped Topology Classical

def perm (l : ℕ) (p : List (Z × Z)) : Perm (X l) :=
  (p.map (fun z => Equiv.swap (md l z.1) (md l z.2))).prod

def frac (l k : ℕ) (σ : Perm (X l)) := ((univ.filter (fun x => Alive σ x k)).card : ℝ) / V l

def Static (β : ℝ) : Prop :=
  ∀ (p : List (Z × Z)), ∃ a : ℝ, Tendsto (fun l => thermal l β (FSM.T (perm l p))) atTop (𝓝 a)

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]

def up (A : Finset I) (x : I → Bool) : ℝ := if ∀ i ∈ A, x i = true then 1 else 0

def Q (s : ℂ) (x : I → Bool) : ℂ := ∏ i, if x i then 1+s else 1

def mu (w : Ω → ℝ) (f : Ω → J → ℝ) (j : J) : ℝ := ∑ u, w u * f u j

def Calm (w : Ω → ℝ) (f : Ω → J → ℝ) (ε d : ℝ) : Prop :=
  ∀ c : J → ℝ, (∀ j, |c j| ≤ 1) →
  ∑ u, w u * Real.exp (d * ∑ j, c j * (f u j - mu w f j)) ≤
    Real.exp (ε*d*(Fintype.card J:ℝ))

def Read (w : Ω → ℝ) (y : Ω → J → I → Bool) (χ : Ω → J → ℝ)
    (s : J → ℂ) (b : J → ℂ) : ℂ :=
  ∑ u, (w u : ℂ) * ∏ j, (Q (s j) (y u j) + b j * (χ u j : ℂ))

def Safe (w : Ω → ℝ) (y : Ω → J → I → Bool) (χ : Ω → J → ℝ) : Prop :=
  ∀ s b : J → ℂ, (∀ j, (s j = 0 ∧ b j = 0) ∨
    (0 < (s j).re ∧ ‖s j‖ ≤ 1 ∧ ‖b j‖ ≤ ((s j).re/8)^Fintype.card I)) →
    Read w y χ s b ≠ 0

end FTOD.CD

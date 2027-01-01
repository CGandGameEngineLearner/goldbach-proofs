import Mathlib

noncomputable section
namespace GLim.Tri

def b := Real.sqrt 3/2
def L := fun p : ℤ × ℤ => ((p.1:ℂ)+(p.2:ℂ)*((1:ℂ)/2+Complex.I*(b:ℂ)))
def dual := fun p : ℤ × ℤ => (p.1:ℂ)+Complex.I*((((p.2:ℝ)-(p.1:ℝ)/2)/b:ℝ):ℂ)
def aux : Prop := ∀ v : ℝ, 0 < v → ∃ f : ℂ → ℝ,
 ContDiff ℝ ⊤ f ∧ (∀ j k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1+‖z‖)^k*‖iteratedFDeriv ℝ j f z‖ ≤ C) ∧
 (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧
 (∀ z, f z ≤ Real.exp (-v*‖z‖^2)) ∧
 (∀ p, p ≠ (0,0) → f (L p) = Real.exp (-v*‖L p‖^2)) ∧
 let FT := fun w : ℂ => ∫ z : ℂ, f z * Real.cos (2*Real.pi*(z.re*w.re+z.im*w.im))
 (∀ w, 0 ≤ FT w) ∧ (∀ p, p ≠ (0,0) → FT (dual p) = 0)

def D := (∑' p : ℤ × ℤ, if p = (0,0) then 0 else 1/(b^2*‖dual p‖^4))/(4*Real.pi^2)

end GLim.Tri
end

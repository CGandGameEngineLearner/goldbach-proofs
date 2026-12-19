import Mathlib

theorem Conjectures.Goldbach.PhaseAdd :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); ∀ s t, E (s+t)=E s*E t := by
  dsimp only
  intro s t
  rw [show (((2*Real.pi*(s+t):ℝ):ℂ)*Complex.I)
        = (((2*Real.pi*s:ℝ):ℂ)*Complex.I) + (((2*Real.pi*t:ℝ):ℂ)*Complex.I) by
    push_cast
    ring]
  rw [Complex.exp_add]

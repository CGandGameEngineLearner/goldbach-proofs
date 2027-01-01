import RootRay141
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


open scoped Matrix.Norms.Operator
theorem constant_pair (f g : ℝ → (Matrix (Fin d) (Fin d) ℂ)) (X Y H : (Matrix (Fin d) (Fin d) ℂ))
    (hf : ∀ t, HasDerivAt f (X * f t) t)
    (hg : ∀ t, HasDerivAt g (-Y * g t) t)
    (h : Xᴴ * H = H * Y) (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) :
    (f 1)ᴴ * H * g 1 = H := by
  have hd (t : ℝ) : HasDerivAt (fun s => (f s)ᴴ * H * g s) 0 t := by
    have a : HasDerivAt (fun s => (f s)ᴴ) (X * f t)ᴴ t := by
      have e := hf t
      change HasDerivAt (fun s i j => f s i j) (fun i j => (X * f t) i j) t at e
      change HasDerivAt (fun s i j => star (f s j i)) (fun i j => star ((X * f t) j i)) t
      exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp e j) i).star
    have e := (a.mul_const H).mul (hg t)
    rw [conjTranspose_mul,Matrix.mul_assoc _ Xᴴ H,h,Matrix.neg_mul,Matrix.mul_neg] at e
    simpa only [Pi.mul_def,Matrix.mul_assoc,add_neg_cancel] using! e
  simpa only [hf₀,hg₀,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0

#print axioms constant_pair

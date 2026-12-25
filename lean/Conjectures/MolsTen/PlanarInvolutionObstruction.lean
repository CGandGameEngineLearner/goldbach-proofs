import Mathlib

theorem Conjectures.MolsTen.PlanarInvolutionObstruction : ∀ (G : Type) [AddCommGroup G] [Fintype G] (f : G → G) (a : G), a ≠ 0 → a + a = 0 → ¬ Function.Injective (fun x => f (x + a) - f x) := by
  intro G _ _ f a ha haa hinj
  have hbij : Function.Bijective (fun x => f (x + a) - f x) :=
    Finite.injective_iff_bijective.mp hinj
  obtain ⟨x₀, hx₀⟩ := hbij.surjective 0
  have hshift : f (x₀ + a + a) - f (x₀ + a) = 0 := by
    have e : x₀ + a + a = x₀ := by
      rw [add_assoc, haa, add_zero]
    rw [e]
    have h0 : f (x₀ + a) - f x₀ = 0 := hx₀
    have : f (x₀ + a) = f x₀ := sub_eq_zero.mp h0
    rw [this, sub_self]
  have heq : x₀ + a = x₀ := hinj (by show f (x₀ + a + a) - f (x₀ + a) = f (x₀ + a) - f x₀; rw [hshift]; exact (show f (x₀ + a) - f x₀ = 0 from hx₀).symm)
  apply ha
  have := congrArg (fun w => w - x₀) heq
  simpa using this

import Lib.General.Algebra.FittingIdealTensor

/-!
# A principal Fitting ideal determined on two components

Dasgupta–Kakde–Silliman–Wang (arXiv:2310.16399, Lemma 2.9; Dasgupta–Kakde, Lemma 7.1): the group
ring `ℤ_p[G]^-` injects into the product `R_Ψ × R_Ψ'` of two character group rings, onto the first
factor. If the Fitting ideal of a quadratically presented module is `(Θ)` over `R_Ψ`, and both it
and `Θ` vanish over `R_Ψ'`, then it is `(Θ)` over `ℤ_p[G]^-`.

* `New.Selmer.span_singleton_eq_of_components`: the statement on principal ideals.
* `New.Selmer.fitt_eq_span_of_components`: the statement for the Fitting ideal of a module with a
  principal Fitting ideal.
-/

namespace New.Selmer

open TensorProduct

variable {R R₁ R₂ : Type} [CommRing R] [CommRing R₁] [CommRing R₂]

/-- Let `f₁ : R → R₁` be surjective and `(f₁, f₂) : R → R₁ × R₂` injective. If `x` and `θ` both
vanish in `R₂` and generate the same ideal of `R₁`, they generate the same ideal of `R`. -/
theorem span_singleton_eq_of_components (f₁ : R →+* R₁) (f₂ : R →+* R₂)
    (h_surj : Function.Surjective f₁) (h_inj : ∀ r : R, f₁ r = 0 → f₂ r = 0 → r = 0)
    {x θ : R} (hx₂ : f₂ x = 0) (hθ₂ : f₂ θ = 0)
    (h₁ : Ideal.span {f₁ x} = Ideal.span {f₁ θ}) : Ideal.span {x} = Ideal.span {θ} := by
  have key : ∀ {a b : R}, f₂ a = 0 → f₂ b = 0 → f₁ a ∈ Ideal.span {f₁ b} →
      a ∈ Ideal.span {b} := by
    intro a b ha hb hab
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 hab
    obtain ⟨w, rfl⟩ := h_surj v
    have h0 : a - w * b = 0 := by
      refine h_inj _ ?_ ?_
      · rw [map_sub, map_mul, hv, sub_self]
      · rw [map_sub, map_mul, ha, hb, mul_zero, sub_self]
    rw [sub_eq_zero.1 h0]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem]
    exact key hx₂ hθ₂ (h₁ ▸ Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact key hθ₂ hx₂ (h₁ ▸ Ideal.mem_span_singleton_self _)

variable [Algebra R R₁] [Algebra R R₂] {M : Type*} [AddCommGroup M] [Module R M]

/-- **A principal Fitting ideal determined on two components** (the source's Lemma 2.9). Let
`R → R₁` be surjective and `R → R₁ × R₂` injective, and let `M` have principal Fitting ideal `(x)`
over `R` (for instance `M` quadratically presented). If the Fitting ideal of `R₁ ⊗ M` is generated
by the image of `θ`, the Fitting ideal of `R₂ ⊗ M` is `0`, and `θ` vanishes in `R₂`, then the
Fitting ideal of `M` is `(θ)`. -/
theorem fitt_eq_span_of_components [Module.Finite R M] [Module.Finite R₁ (R₁ ⊗[R] M)]
    [Module.Finite R₂ (R₂ ⊗[R] M)] (h_surj : Function.Surjective (algebraMap R R₁))
    (h_inj : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0) {x θ : R}
    (hM : fitt R M = Ideal.span {x})
    (h₁ : fitt R₁ (R₁ ⊗[R] M) = Ideal.span {algebraMap R R₁ θ})
    (h₂ : fitt R₂ (R₂ ⊗[R] M) = ⊥) (hθ₂ : algebraMap R R₂ θ = 0) :
    fitt R M = Ideal.span {θ} := by
  rw [hM]
  rw [fitt_baseChange, hM, Ideal.map_span, Set.image_singleton] at h₁ h₂
  exact span_singleton_eq_of_components (algebraMap R R₁) (algebraMap R R₂) h_surj h_inj
    (Ideal.span_singleton_eq_bot.1 h₂) hθ₂ h₁

end New.Selmer

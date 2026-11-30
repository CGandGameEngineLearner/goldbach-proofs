import New.Colmez.LocalSchwartz

/-!
# A generator of the dual lattice of `O_w` exists at every finite place

For a number field `K` and a finite place `w`, the dual lattice of `O_w` for the local additive
character `ψ_w` is the inverse different at `w` (`ERH.Colmez.localAddChar_mul_eq_one_iff`); it is
`δ₀⁻¹ O_w` for an element `δ₀` of the different ideal of largest valuation at `w`
(`exists_isDualGen`). So the hypothesis `IsDualGen K w d` of the Fourier analysis on `K_w^n`
(`fourierPi_fourierPi_of_mem`, `weil_identity`, …) can be satisfied at every finite place, also
at the places dividing the different.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain WithZero

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- The value group `ℤᵐ⁰` is discrete: above `exp (-(m + 1))` there is nothing below
`exp (-m)`. -/
lemma exp_neg_le_of_lt {x : ℤᵐ⁰} {m : ℕ} (h : exp (-((m : ℤ) + 1)) < x) : exp (-(m : ℤ)) ≤ x := by
  have hx : x ≠ 0 := fun h0 ↦ by
    rw [h0] at h
    exact not_lt_zero h
  rw [← exp_log hx] at h ⊢
  rw [exp_lt_exp] at h
  rw [exp_le_exp]
  omega

/-- **A generator of the dual lattice of `O_w` exists.** -/
theorem exists_isDualGen : ∃ d : (LocField w)ˣ, IsDualGen K w d := by
  classical
  have hne : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  obtain ⟨δ₁, hδ₁, hδ₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  -- some power of the prime does not contain the different
  have hex : ∃ k : ℕ, ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal ^ (k + 1) := by
    have hv : w.intValuation δ₁ ≠ 0 := w.intValuation_ne_zero δ₁ hδ₁0
    obtain ⟨L, hL⟩ : ∃ L : ℤ, w.intValuation δ₁ = exp L := ⟨_, (exp_log hv).symm⟩
    have hL0 : L ≤ 0 := by
      have h := w.intValuation_le_one δ₁
      rw [hL] at h
      exact exp_le_one_iff.1 h
    refine ⟨(-L).toNat, fun hle ↦ ?_⟩
    have h1 := (w.intValuation_le_pow_iff_mem δ₁ _).2 (hle hδ₁)
    rw [hL, exp_le_exp] at h1
    push_cast at h1
    omega
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := IsConcreteLE.not_le_iff_exists.1 (Nat.find_spec hex)
  have hle : differentIdeal ℤ (𝓞 K) ≤ w.asIdeal ^ Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, Ideal.one_eq_top]
      exact le_top
    · have h1 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [not_not, Nat.sub_add_cancel hpos] at h1
      exact h1
  -- `δ₀` has the largest valuation in the different
  have hv₀ : ∀ δ ∈ differentIdeal ℤ (𝓞 K), w.intValuation δ ≤ w.intValuation δ₀ := by
    intro δ hδ
    have h1 := (w.intValuation_le_pow_iff_mem δ (Nat.find hex)).2 (hle hδ)
    have h2 : exp (-((Nat.find hex : ℤ) + 1)) < w.intValuation δ₀ := by
      refine lt_of_not_ge fun h ↦ hδ₀' ((w.intValuation_le_pow_iff_mem δ₀ (Nat.find hex + 1)).1 ?_)
      push_cast
      exact h
    exact h1.trans (exp_neg_le_of_lt h2)
  have hδ₀0 : δ₀ ≠ 0 := fun h ↦ hδ₀' (h ▸ zero_mem _)
  have hu0 : algebraMap K (LocField w) (δ₀ : K) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact fun h ↦ hδ₀0 (RingOfIntegers.coe_eq_zero_iff.1 h)
  have hval (δ : 𝓞 K) : Valued.v (algebraMap K (LocField w) (δ : K)) = w.intValuation δ :=
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (δ : K)).trans
      (w.valuation_of_algebraMap δ)
  refine ⟨(Units.mk0 _ hu0)⁻¹, fun t ↦ ?_⟩
  rw [localAddChar_mul_eq_one_iff, inv_inv, Units.val_mk0]
  constructor
  · intro h
    have h1 := h δ₀ hδ₀
    rwa [mul_comm] at h1
  · intro h δ hδ
    have h1 : t * algebraMap K (LocField w) (δ : K) =
        algebraMap K (LocField w) (δ₀ : K) * t *
          (algebraMap K (LocField w) (δ : K) * (algebraMap K (LocField w) (δ₀ : K))⁻¹) := by
      field_simp
    rw [h1]
    refine mul_mem h ?_
    change Valued.v (algebraMap K (LocField w) (δ : K) *
      (algebraMap K (LocField w) (δ₀ : K))⁻¹) ≤ 1
    rw [map_mul, map_inv₀, hval, hval, ← div_eq_mul_inv,
      div_le_one₀ (zero_lt_iff.2 (w.intValuation_ne_zero δ₀ hδ₀0))]
    exact hv₀ δ hδ

end ERH.Colmez

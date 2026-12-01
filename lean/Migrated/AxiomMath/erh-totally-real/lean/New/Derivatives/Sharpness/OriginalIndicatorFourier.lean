import New.Derivatives.Sharpness.LevelPrimeJetImage

/-!
# Fourier coordinates of the original level indicators

The vacuum partition fixes the scale of every original column once the deck
action in an integral weight basis is known. Reading a single basis coordinate
proves nonvanishing of every generic projector, including at a split level prime.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open NumberField Matrix Space Module

/-- An original residue indicator has its exact Fourier coordinates, with the
same vacuum scalar in every column. The hypothesis on `transport` describes
the deck action on the vacuum and the eigencharacter of the indicator. No
separate nonvanishing hypothesis on its projections is needed. -/
theorem modDatum_eq_weightBasis_sum {n n' E : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s') (𝔪 : Modulus E)
    {C H B W : Type*} [CommGroup C] [Fintype C] [CommGroup H] [Fintype H]
    [Fintype B] [DecidableEq B] [AddCommGroup W] [Module ℂ W]
    (transport : 𝒮 (V.hom V') →ₗ[ℂ] W) (D : C × H →* Module.End ℂ W)
    (e : Basis (C × B) ℂ W) (c : ℂ) (hc : c ≠ 0)
    (η : B → H →* ℂˣ)
    (orth : ∀ i j : B, ∑ h : H, (((η i h)⁻¹ : ℂˣ) : ℂ) * (η j h : ℂ) =
      if i = j then (Fintype.card H : ℂ) else 0)
    (vac : ∀ x h, D (x, h) (transport (V.hom V').vacElem) =
      c • ∑ d : B, (η d h : ℂ) • e (x, d))
    (lam : Matrix n' n 𝔪.ResidueRing → (C × H →* ℂˣ))
    (eig : ∀ t y, D y (transport (modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector)) =
      (lam t y : ℂ) • transport (modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector))
    (Ψ : Finset (C × H →* ℂˣ)) (card : Ψ.card = Fintype.card (Matrix n' n 𝔪.ResidueRing))
    (mem : ∀ t, lam t ∈ Ψ)
    (split : ∀ χ ∈ Ψ, ∃ (ξ : C →* ℂˣ) (d : B), ∀ y : C × H, χ y = ξ y.1 * η d y.2) :
    Function.Injective lam ∧ ∀ t (ξ : C →* ℂˣ) (d : B),
      (∀ y : C × H, lam t y = ξ y.1 * η d y.2) →
      transport (modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector) =
        (c / (Fintype.card C : ℂ)) • ∑ x : C, (((ξ x)⁻¹ : ℂˣ) : ℂ) • e (x, d) := by
  classical
  let w := transport (V.hom V').vacElem
  let I := fun t : Matrix n' n 𝔪.ResidueRing ↦
    transport (modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector)
  have part : ∑ t, I t = w := by
    simpa only [I, w, ← map_sum] using congrArg transport (sum_modDatum_vacVector_eq_vacElem V V' 𝔪)
  have formula (χ : C × H →* ℂˣ) (ξ : C →* ℂˣ) (d : B)
      (hχ : ∀ y : C × H, χ y = ξ y.1 * η d y.2) :
      (Fintype.card (C × H) : ℂ)⁻¹ • ∑ y : C × H, (((χ y)⁻¹ : ℂˣ) : ℂ) • D y w =
        (c / (Fintype.card C : ℂ)) • ∑ x : C, (((ξ x)⁻¹ : ℂˣ) : ℂ) • e (x, d) := by
    simp_rw [hχ]
    exact deckProjector_eq_cleared_weightBasis D η orth e c w vac ξ d
  have ne_proj (χ) (hχ : χ ∈ Ψ) :
      (Fintype.card (C × H) : ℂ)⁻¹ • ∑ y : C × H, (((χ y)⁻¹ : ℂˣ) : ℂ) • D y w ≠ 0 := by
    obtain ⟨ξ, d, h⟩ := split χ hχ
    rw [formula χ ξ d h]
    apply smul_ne_zero (div_ne_zero hc (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    intro hz
    have hcoord := congrArg (e.coord (1, d)) hz
    simp [map_sum, Basis.coord_apply, Finsupp.single_apply, mul_ite] at hcoord
  obtain ⟨hinj, _, proj⟩ := indicator_eq_deckProjector D I w lam part eig card mem ne_proj
  exact ⟨hinj, fun t ξ d h ↦ (proj t).trans (formula _ ξ d h)⟩

end New.LevelPrimeJetImage

end

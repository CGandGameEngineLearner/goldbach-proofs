import New.Congruences.FirstOrder.FittingRelationsOf
import New.Congruences.FirstOrder.LayerCharsFiniteness
import New.Congruences.FirstOrder.OddClasses

/-!
# `StrongBrumerStarkStatement` from a Fitting-ideal membership on the layer module

`New.OddPart.StrongBrumerStarkStatement ℓ E b` asks for an integer-valued `θ` (the smoothed
Stickelberger coefficients), a generating family `φ` of the layer module
`N_B = layerCharsMinus … (inertiaAwayFrom E 𝔮)` over `ℤ_ℓ[X]` (with `X` acting as conjugation by a
generator `g` of `Gal(E(μ_{ℓ^b}) / E)`), and an element of the Fitting ideal of the relations of
`φ` congruent to `∑ (θ(g^i, +) - θ(g^i, -)) X^i` modulo `X ^ m - 1`.

The first is `exists_stickelbergerInt` (through `StrongBrumerStarkStatement.of_forall_theta`), the
second is `exists_fin_generators_layerCharsMinus_inertiaAwayFrom`, and the third does not depend on
`φ` (`exists_mem_fittingIdeal_relationsOf_iff`). What remains is one membership in the Fitting
ideal `New.Selmer.fitt` of the module itself:

* `New.OddPart.StrongBrumerStarkStatement.of_fitt`.
-/

open NumberField Polynomial

namespace New.OddPart

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

/-- `ℤ_ℓ` itself is an `ℓ`-adic integer ring in the sense of `New.PadicIntegerRing` (not a global
instance): its quotients by nonzero ideals are the finite rings `ℤ / ℓ^n`. -/
@[instance_reducible]
noncomputable def padicIntegerRingPadicInt (ℓ : ℕ) [New.ThePrime ℓ] :
    New.PadicIntegerRing ℤ_[ℓ] ℓ where
  toDVR := { }
  finiteQuotient {I} hI := by
    obtain ⟨n, rfl⟩ := PadicInt.ideal_eq_span_pow_p hI
    have : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
    rw [← PadicInt.ker_toZModPow]
    exact Finite.of_equiv _
      (RingHom.quotientKerEquivOfSurjective
        (ZMod.ringHom_surjective (PadicInt.toZModPow (p := ℓ) n))).symm.toEquiv

/-- The layer module of `StrongBrumerStarkStatement` is finitely generated over `ℤ_ℓ[X]`, with `X`
acting as conjugation by `g`. -/
theorem module_finite_aeval_layerMinusConj {ℓ : ℕ} [New.ThePrime ℓ] (b B : ℕ)
    (𝔮 : FinPlace (maximalRealSubfield E)) (g : Gal(New.Ω / E)) :
    Module.Finite (ℤ_[ℓ])[X] (Module.AEval' (layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
      (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮) g)) := by
  classical
  let _ := padicIntegerRingPadicInt ℓ
  obtain ⟨r, φ, hφ⟩ :=
    exists_fin_generators_layerCharsMinus_inertiaAwayFrom (ℓ := ℓ) (O := ℤ_[ℓ]) b B 𝔮 g
  exact ⟨⟨Finset.univ.image fun i ↦ Module.AEval'.of _ (φ i), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact span_range_aeval_of_eq_top _ φ hφ⟩⟩

/-- **`StrongBrumerStarkStatement` from a Fitting-ideal membership.** If, for the data of the
statement and the integer-valued smoothed Stickelberger coefficients `θ`, for every `B₀` there is
`B ≥ B₀` such that for every generator `g` of the layer group, of order `m`,

  `∑ i < m, (θ(g^i, +) - θ(g^i, -)) X^i ∈ Fitt_{ℤ_ℓ[X]}(N_B) + (X ^ m - 1)`,

where `N_B` is the minus layer module at `𝔮` with `X` acting as conjugation by `g`, then
`StrongBrumerStarkStatement ℓ E b` holds. -/
theorem StrongBrumerStarkStatement.of_fitt {ℓ b : ℕ} [New.ThePrime ℓ]
    (h : ℓ ≠ 2 → ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
      ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
        (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
        (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
        (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
          Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
      ∀ (z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ), (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
      ∀ (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ),
        (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) →
      ∀ B₀ : ℕ, ∃ B, B₀ ≤ B ∧
        ∀ (g : Gal(New.Ω / E)) (m : ℕ), 0 < m →
          (∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ New.OddPart.layerKer ℓ E b) →
          (∀ i : ℕ, g ^ i ∈ New.OddPart.layerKer ℓ E b ↔ m ∣ i) →
          ∀ [Module.Finite (ℤ_[ℓ])[X] (Module.AEval' (layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b)
            (B := B) (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮) g))],
          (∑ i : Fin m, C (((θ (layerClass ℓ E b (g ^ (i : ℕ)) false) -
              θ (layerClass ℓ E b (g ^ (i : ℕ)) true) : ℤ)) : ℤ_[ℓ]) * X ^ (i : ℕ) : (ℤ_[ℓ])[X]) ∈
            New.Selmer.fitt (ℤ_[ℓ])[X] (Module.AEval' (layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ])
              (b := b) (B := B) (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮) g)) ⊔
              Ideal.span {(X ^ m - 1 : (ℤ_[ℓ])[X])}) :
    StrongBrumerStarkStatement ℓ E b := by
  refine StrongBrumerStarkStatement.of_forall_theta
    fun hℓ2 η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz θ hθ B₀ ↦ ?_
  obtain ⟨B, hB, hfit⟩ := h hℓ2 η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz θ hθ B₀
  refine ⟨B, hB, fun g m hm hgen hord ↦ ?_⟩
  let _ := padicIntegerRingPadicInt ℓ
  obtain ⟨r, φ, hφ⟩ :=
    exists_fin_generators_layerCharsMinus_inertiaAwayFrom (ℓ := ℓ) (O := ℤ_[ℓ]) b B 𝔮 g
  have : Module.Finite (ℤ_[ℓ])[X] (Module.AEval' (layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b)
      (B := B) (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮) g)) :=
    module_finite_aeval_layerMinusConj b B 𝔮 g
  exact ⟨r, φ, hφ, (exists_mem_fittingIdeal_relationsOf_iff _ φ hφ m _).2 (hfit g m hm hgen hord)⟩

end New.OddPart

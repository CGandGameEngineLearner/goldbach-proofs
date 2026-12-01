import New.Congruences.FirstOrder.FixedParameterOddClassBounds
import New.Congruences.FirstOrder.FixedParameterOddClasses
import New.Reduction.SelectedCofinalPolarFamilies

/-!
# Brumer–Stark arithmetic on cofinally selected auxiliary moduli

The arithmetic hypotheses are used only at the chosen parameters. The regular
family is constructed from their quantitative odd-class bound, and the existing
selected-ray analytic theorem descends to each original character modulus.
These results do not prove the finite-layer Brumer–Stark hypotheses.
-/

open New Filter NumberField

namespace ERH

/-- A tower of finite-layer arithmetic statements supplies a single quantitative
odd-class exponent, uniformly in stage, weight range and coefficient prime. -/
theorem oddClassesAtParameter_of_brumerStark
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k)
    (hBS₂ : ∀ s b : ℕ, ∀ [ThePrime 2],
      OddPart.LocalizedAnnihilationStatement 2 (P.E s) b)
    (hSBS : ∀ (s ℓ : ℕ) [ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
      OddPart.StrongBrumerStarkStatement ℓ (P.E s) b) :
    ∃ C : ℕ, ∀ (s t' : ℕ),
      ∃ X : ℕ, X ≠ 0 ∧
        Real.log X ≤ ((P.q₁ s * P.d + t' + 3 : ℕ) : ℝ) ^ C ∧
        ∀ (ℓ : ℕ) [ThePrime ℓ], ∀ᶠ O : CoeffRing ℓ in atTop,
          ∀ e < t', ∀ ν : ℕ,
            Module.length O (Selmer.shaOdd ℓ (P.E s) O e ν) ≤
              IsDiscreteValuationRing.addVal O X :=
  oddClassesAtParameter_of_two_and_odd_bounds k P (A₁ := 14) (B₁ := 3)
    (fun s t' ↦ exists_two_and_odd_bounds_of_brumerStark_at P s t' (hBS₂ s) (hSBS s))

/-- Construct the actual regular family for every sufficiently large datum at
one supported parameter, without an all-parameter arithmetic hypothesis. -/
theorem exists_isRegularFamily_atParameter_of_brumerStark
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (S : P.SourceProfile)
    (h_div : P.HasStandardDataIntegrality S)
    (hBS₂ : ∀ s b : ℕ, ∀ [ThePrime 2],
      OddPart.LocalizedAnnihilationStatement 2 (P.E s) b)
    (hSBS : ∀ (s ℓ : ℕ) [ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
      OddPart.StrongBrumerStarkStatement ℓ (P.E s) b) :
    ∃ C : ℕ, ∀ D : Data P, D.src = S → (C : ℝ) ≤ D.logX →
      ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ := by
  obtain ⟨C, hC⟩ := oddClassesAtParameter_of_brumerStark P hBS₂ hSBS
  exact ⟨C, fun D hs hlarge ↦
    New.exists_isRegularFamily_of_exp D (hs ▸ h_div) hlarge (hC D.towerExp D.t)⟩

/-- Feed the actual arithmetic construction at the good moduli into the existing
selected-principal-ray criterion. The conjugate threshold and the arithmetic
exponent are combined before any datum is selected. -/
theorem main_of_cofinal_brumerStark
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (S : ∀ P : Parameters k, P.SourceProfile)
    (h_div : ∀ P : Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : Parameters k, P.HasIntegralVacuum)
    (h_conj : ∀ P : Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      HasOneSidedConjugateDatum P s ((S P).val s))
    (h_lw : LowerWitness S)
    (Good : ℕ → Prop)
    (hcofinal : ∀ q : ℕ, q ≠ 0 → ∃ q₀ : ℕ, 0 < q₀ ∧ q ∣ q₀ ∧ Good q₀)
    (hmod : ∀ q₀ : ℕ, Good q₀ → 18480 * discrRad k * abelianConductor k ∣ q₀)
    (hBS₂ : ∀ P : Parameters k, Good P.q₀ → ∀ s b : ℕ, ∀ [ThePrime 2],
      OddPart.LocalizedAnnihilationStatement 2 (P.E s) b)
    (hSBS : ∀ P : Parameters k, Good P.q₀ → ∀ (s ℓ : ℕ) [ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
      OddPart.StrongBrumerStarkStatement ℓ (P.E s) b)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0 := by
  apply main_of_cofinal_selected_principal_ray k S h_div h_vac h_lw Good hcofinal hmod
    (q := q) (χ := χ) (hρ := hρ)
  intro P hgood
  obtain ⟨C, hreg⟩ := exists_isRegularFamily_atParameter_of_brumerStark P (S P)
    (h_div P).toHasStandardDataIntegrality (hBS₂ P hgood) (hSBS P hgood)
  obtain ⟨s₀, hs₀⟩ := h_conj P
  refine ⟨max C s₀, fun D hs _ hC ↦
    ⟨?_, hreg D hs ((Nat.cast_le.2 (le_max_left C s₀)).trans hC)⟩⟩
  have hs₀_le : s₀ ≤ D.towerExp := by
    exact_mod_cast ((Nat.cast_le.2 (le_max_right C s₀)).trans hC).trans D.logX_le_towerExp
  simpa only [Data.sourceProfile, hs] using hs₀ D.towerExp hs₀_le

end ERH

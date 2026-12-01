import New.Derivatives.Divisibility.AuxPrimeMarkedRadii
import New.Derivatives.Divisibility.WeightedPatternCount

/-!
# The weighted pattern count contract at the distinguished prime `P.d`

At the prime `P.d` below the ramified prime `(δ)` of `F = k(√−δ)` the marked radii
`ERH.AuxPrimeMarked.exists_scales`, their rate `ERH.AuxPrimeMarked.rate_exitSet`, the two local
moduli `ERH.AuxPrimeMarked.localMod_spec` and the translated normal forms
`ERH.AuxPrimeMarked.translated_forms` are the fields of `ERH.WeightedPatternCountContract` with the
valuations `ERH.AuxPrimeMarked.exitVal P s` (`1 / 2` above `(δ)`, `1` elsewhere). This file puts
them together and applies the count with one modulus per source place.

## Main results

* `ERH.AuxPrimeMarked.weightedPatternCountContract`: a physical line `u` with the normal form whose
  coefficients carry the ramification-class factors, and a translated common frame for a family
  `ℱ`, give `ERH.WeightedPatternCountContract` on `ℱ`.
* `ERH.WeightedPatternCountContract.toWeightedSchurDivisibility_frobPatternWeight`: the contract
  with the valuations `exitVal` gives `ERH.WeightedSchurDivisibility` for the weights
  `P.frobPatternWeight s P.d` of `New.Parameters.HasStandardDataDivisibility`.
* `ERH.AuxPrimeMarked.weightedSchurDivisibility`: the two combined.
-/

noncomputable section

open New NumberField Finset
open scoped Classical

namespace ERH

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (s : ℕ) [PadicPlace P.d]

/-- **A physical line and a translated common frame give the weighted contract at `P.d`.** Let the
single-copy series `u` have the source-labelled normal form at the marked radii `t`, with common
constant `auxPrimeCommonKappa P.d` and coefficients `auxPrimeClassScale * l` (the factor is a
square root of `P.d` at the places above `(δ)` and `1` at the others), and let `C` be a translated
common frame of the family `ℱ` on `u`. Then `ℱ` satisfies `ERH.WeightedPatternCountContract` for
the exit sets and partners of the endpoint and the valuations `ERH.AuxPrimeMarked.exitVal P s`. -/
theorem AuxPrimeMarked.weightedPatternCountContract {n n' : Type} [Fintype n] [Fintype n']
    {u : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d]} {t : P.Φ s → ℂ_[P.d]}
    (ht : ∀ τ, ‖t τ‖ = (P.d : ℝ) ^
      (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s)))
    {l : P.Φ s → ℕ → ℕ → valRingCp P.d}
    (hu : HasPatternForm (CouplingPattern.ofSourceExits (P.frobExitSet s P.d) (P.partner s P.d))
      t (auxPrimeCommonKappa P.d) (fun τ e j ↦
        auxPrimeClassScale P.d (decide (‖ιₚ (Φ τ (P.rE s))‖ < 1)) * l τ e j) u)
    {ℱ : Set (MvPowerSeries (P.Φ s × n' × n) ℂ_[P.d])}
    (C : TranslatedCommonFrame P.d u t ℱ) :
    ERH.WeightedPatternCountContract (P.frobExitSet s P.d) (P.partner s P.d)
      (AuxPrimeMarked.exitVal P s) ℱ := by
  obtain ⟨h_norm, h_forms⟩ := AuxPrimeMarked.translated_forms P s ht hu C
  refine ⟨fun τ ↦ auxPrimeLocalMod P.d (decide (‖ιₚ (Φ τ (P.rE s))‖ < 1)),
    fun τ ↦ C.s_scale τ * t τ,
    fun τ ↦ (AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s,
    auxPrimeCommonKappa P.d,
    fun τ ↦ (AuxPrimeMarked.localMod_spec P s τ).1,
    fun τ ↦ (AuxPrimeMarked.localMod_spec P s τ).2.1, h_norm,
    fun τ ↦ AuxPrimeMarked.rate_exitSet P s τ, fun F hF ↦ ?_⟩
  obtain ⟨c, hc, h_bound⟩ := h_forms F hF
  exact ⟨c, fun τ e j ↦ h_bound τ e j, hc⟩

/-- `ERH.WeightedPatternCountContract` with the valuations `ERH.AuxPrimeMarked.exitVal P s` gives
`ERH.WeightedSchurDivisibility` for the weights `P.frobPatternWeight s P.d`: these are `exitVal` on
the exit set and zero off it. -/
theorem WeightedPatternCountContract.toWeightedSchurDivisibility_frobPatternWeight
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {ℱ : Set (MvPowerSeries (P.Φ s × n' × n) ℂ_[P.d])}
    (hC : ERH.WeightedPatternCountContract (P.frobExitSet s P.d) (P.partner s P.d)
      (AuxPrimeMarked.exitVal P s) ℱ) :
    ERH.WeightedSchurDivisibility (P.frobExitSet s P.d) (P.partner s P.d)
      (P.frobPatternWeight s P.d) (fun τ ↦ P.frobPatternWeight s P.d τ 0) ℱ := by
  intro F hF
  exact hC.toWeightedSchurDivisibility hF

/-- **The mixed Schur estimate at `P.d` from a physical line and a translated common frame.** Under
the hypotheses of `ERH.AuxPrimeMarked.weightedPatternCountContract`, every Schur-jet entry of every
series of `ℱ` has the divisibility of
`New.Parameters.HasStandardDataDivisibility.weightedSchurDivisibility` at `p = P.d`, with weight
`1 / 2` at every exponent above `(δ)` and `1` on the exits of the other places. -/
theorem AuxPrimeMarked.weightedSchurDivisibility {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n']
    {u : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d]} {t : P.Φ s → ℂ_[P.d]}
    (ht : ∀ τ, ‖t τ‖ = (P.d : ℝ) ^
      (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s)))
    {l : P.Φ s → ℕ → ℕ → valRingCp P.d}
    (hu : HasPatternForm (CouplingPattern.ofSourceExits (P.frobExitSet s P.d) (P.partner s P.d))
      t (auxPrimeCommonKappa P.d) (fun τ e j ↦
        auxPrimeClassScale P.d (decide (‖ιₚ (Φ τ (P.rE s))‖ < 1)) * l τ e j) u)
    {ℱ : Set (MvPowerSeries (P.Φ s × n' × n) ℂ_[P.d])}
    (C : TranslatedCommonFrame P.d u t ℱ) :
    ERH.WeightedSchurDivisibility (P.frobExitSet s P.d) (P.partner s P.d)
      (P.frobPatternWeight s P.d) (fun τ ↦ P.frobPatternWeight s P.d τ 0) ℱ :=
  WeightedPatternCountContract.toWeightedSchurDivisibility_frobPatternWeight P s
    (AuxPrimeMarked.weightedPatternCountContract P s ht hu C)

end ERH

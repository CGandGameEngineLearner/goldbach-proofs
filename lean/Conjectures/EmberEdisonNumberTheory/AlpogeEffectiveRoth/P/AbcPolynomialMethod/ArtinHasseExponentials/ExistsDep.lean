module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.DepExpand
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.EndDep

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open RestrictSupportMonomialMemRestrictTheory in
theorem existsDep {c : ℕ → ℕ} (hc : WittVectorRangeCoeffToZModData p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, DepSurjSurjectiveDepData p dep K π (depInProof_23 p dep c K) := by
  classical
  choose π₀ hmapImpl htrImpl using fun (N : ℝ) (hN : N ≤ p) => submoduleEqDep (dep := dep) (K := K) hc hN
  have hgeImpl : ∀ N hN τ γ, (submoduleDep_9 p dep K τ γ).map (π₀ N hN) = natDegreeEqPolynomial p dep K N (submoduleDep_6 p dep K τ γ) := fun N hN τ γ => by
    simpa only [submoduleDep_9, submoduleDep_6, depIdentity_30, depIdentity_19, not_le] using hmapImpl N hN fun w => γ ≤ depInProof_15 p dep τ w
  have hle : ∀ N hN τ γ, (submoduleDep_10 p dep K τ γ).map (π₀ N hN) = natDegreeEqPolynomial p dep K N (submoduleDep_7 p dep K τ γ) := fun N hN τ γ => by
    simpa only [submoduleDep_10, submoduleDep_7, depIdentity_30, depIdentity_19, not_le] using hmapImpl N hN fun w => depInProof_15 p dep τ w ≤ γ
  have hlt : ∀ N hN, (submoduleDep_13 p dep K 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← depEqTop]
    simpa only [submoduleDep_13, submoduleDep_3, depIdentity_30, depIdentity_19, not_lt] using hmapImpl N hN fun w => depInProof_15 p dep 1 w < N
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, fun N hN => ?_, fun N hN => ?_, constantCoeffEqOne hc.zero,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;> simp only [dite_eq_left hN]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · exact linearMapEqDep _ (hlt N hN) ((hgeImpl N hN 1 N).trans depEqBot)
  · exact htrImpl N hN z _ _ (hle N hN _ θ)
  · exact hgeImpl N hN τ γ

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

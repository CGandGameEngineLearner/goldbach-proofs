module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MassSucc
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.HasDerivAtBddEvalBoundCosData
import all Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MassSucc

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open ResidueGeometry RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)
  {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsBoundedWeight p (γ α))
  {E : σ → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : L2Filtration.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.weightedFiltration (γ α) (E α)))
include rep

private theorem sumEqZero_23 (j : σ) {F : ℝ → ℝ} (hF : MeasurableBddCosData F) : ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have valuationIdentity_2 := hE.reindexImpl (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.submoduleMatrixGt_3 (fun i : {i // i ≠ j} => hγ i) valuationIdentity_2
  have supportIdentity := D.matrixEqZero_20 (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.integralEqZero (hγ j) (hE.ackMembership j) valuationIdentity_2.1 fix fix supportIdentity supportIdentity (rep j) (D.repGtSum rep j)
    (D.repGtSum rep j) (hF.measurableGtENNReal.comp measurable_fst)
    (hF.integrableGtGaussianReal (D.submatrixFlat (hγ j) (hE.ackMembership j) (rep j)).integrableInProof (D.sumGt_9 hγ hE rep j).measurableGtENNReal)

private theorem sumEqIndicatorIdentity (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : MeasurableBddCosData F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      radius (D.weightedFiltration (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have others := (D.sumGt_9 hγ hE rep j).measurableGtENNReal
  exact L2Filtration.Flat.integralIdentity_5 (rep j) (D.repGtSum rep j) (fun a => D.stepIdentity_17 (fun i : {i // i ≠ j} => hγ i)
    (hE.reindexImpl (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) hF.measurableGtENNReal
    (hF.integrableGtGaussianReal ((D.submatrixFlat (hγ j) (hE.ackMembership j) (rep j)).pow 2).integrableInProof others) (hF.integrableInProof others)

private theorem indicatorIdentityFlat (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : HasDerivAtBddEvalBoundCosData f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, radius (D.weightedFiltration (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.weightedFiltration (γ j) (E j)).rankMeasure +
        radius (D.weightedFiltration (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.weightedFiltration (γ j) (E j)).rankMeasure) := by
  simp only [fun j => L2Filtration.Flat.integralEqSSup (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => L2Filtration.Flat.integralEqSSup (rep j) (F := fun t => |t|) (by fun_prop)]
  exact h.infinitePlaceLeLogHeight (fun α => D.submatrixFlat (hγ α) (hE.ackMembership α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => sumEqZero_23 D hγ hE rep j h.bdd) fun j => sumEqIndicatorIdentity D hγ hE rep hp j h.cosInProof
end Flat

private theorem integralEqSum {N q : ℕ} (hq : q = p ^ (2 * N)) : ∃ (E' : (Σ _ : σ, Fin q) → MixedSampleSpace → ZMod p)
    (_ : IsUniformLocal fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : L2Filtration.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.weightedFiltration (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F → ∫ s, F s ∂(D.boundedDegreeMembership γ E).rankMeasure = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  obtain ⟨E', hEImpl⟩ := zModGt_7 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.existsSubalgebraAlgebraicIndependent (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE hEImpl
  obtain ⟨ν, fin, Φ, rep⟩ := D.isFiniteMeasureGtIndicatorIdentity hEImpl id (fun j => γ j.1) fun j => hγ j.1
  have left : FiniteMassSubmoduleSystem.mapFiltration φ hφ (boxSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.boundedDegreeMembership γ E := by
    rw [spanIdentity_16]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, ((p : ℝ) ^ N)⁻¹ * ∑ l, ω ⟨α, l⟩)
      (FiniteMassSubmoduleSystem.mapFiltration ψ hψ (boxSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [spanIdentity_16]
    refine repGtSpan _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.indicatorIdentityIdentity_3 (hγ α) (hEImpl.ackMembership _) hq, ← root]
    exact Φ.smul _ (repGtSpan _ fun l => rep ⟨α, l⟩)
  refine ⟨E', hEImpl, ν, fin, Φ, rep, fun F hF => ?_⟩
  rw [← left, coneIdentity_3, ← coneIdentity_3 ψ hψ, L2Filtration.Flat.integralEqSSup right hF]
  simp only [← Finset.mul_sum, Fintype.sum_sigma]

private theorem indicatorIdentity_13 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : HasDerivAtBddEvalBoundCosData f f' L) (N : ℕ) :
    |∫ s, s * f s ∂(D.boundedDegreeMembership γ E).rankMeasure - (∑ α, radius (D.weightedFiltration (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.boundedDegreeMembership γ E).rankMeasure| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.weightedFiltration (γ α) (E α)).rankMeasure +
        radius (D.weightedFiltration (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.weightedFiltration (γ α) (E α)).rankMeasure)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', hEImpl, ν, _, Φ, rep, law⟩ := integralEqSum D hγ hE hq
  obtain ⟨u, hu⟩ : ∃ u, u = ((p : ℝ) ^ N)⁻¹ := ⟨_, rfl⟩
  have vMemSubmodule_2 : 0 < u := by rw [hu]; positivity
  have submoduleEqM : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have bGt : ∀ j : Σ _ : σ, Fin q, (D.weightedFiltration (γ j.1) (E' j)).rankMeasure = (D.weightedFiltration (γ j.1) (E j.1)).rankMeasure := fun j =>
    D.indicatorIdentityIdentity_6 hγ j.1 (hEImpl.ackMembership j) (hE.ackMembership j.1)
  have existsMatrixDiagonal : ∀ g : σ → ℝ, ∑ j : Σ _ : σ, Fin q, g j.1 = q * ∑ α, g α := fun g => by
    simp [Fintype.sum_sigma, Finset.mul_sum]
  have main := indicatorIdentityFlat D (fun j => hγ j.1) hEImpl rep hp (h.evalIff u)
  simp only [L2Filtration.powEqIntegral, bGt] at main
  rw [existsMatrixDiagonal fun α => ∫ a, a ^ 2 ∂(D.weightedFiltration (γ α) (E α)).rankMeasure, existsMatrixDiagonal fun α => ∫ t, |t| ^ 3 ∂(D.weightedFiltration (γ α) (E α)).rankMeasure +
    (∫ a, a ^ 2 ∂(D.weightedFiltration (γ α) (E α)).rankMeasure) * ∫ t, |t| ∂(D.weightedFiltration (γ α) (E α)).rankMeasure, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id'.mul h.bdd.measurableGtENNReal), law _ h.cosInProof.measurableGtENNReal, ← hu]
  simp only [L2Filtration.powEqIntegral, mul_assoc u, integral_const_mul]
  have injectiveEqAlgebraMap := mul_le_mul_of_nonneg_left main vMemSubmodule_2.le
  rw [← abs_of_pos vMemSubmodule_2, ← abs_mul, abs_of_pos vMemSubmodule_2] at injectiveEqAlgebraMap
  convert injectiveEqAlgebraMap using 1
  · congr 1
    linear_combination ((∑ α, ∫ a, a ^ 2 ∂(D.weightedFiltration (γ α) (E α)).rankMeasure) * ∫ ω, f' (u * ∑ j, ω j) ∂ν) * submoduleEqM
  · linear_combination -(u * L * ∑ α, (∫ t, |t| ^ 3 ∂(D.weightedFiltration (γ α) (E α)).rankMeasure +
      (∫ a, a ^ 2 ∂(D.weightedFiltration (γ α) (E α)).rankMeasure) * ∫ t, |t| ∂(D.weightedFiltration (γ α) (E α)).rankMeasure)) * submoduleEqM

theorem integralEqIndicatorIdentity (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : HasDerivAtBddEvalBoundCosData f f' L) :
    ∫ s, s * f s ∂(D.boundedDegreeMembership γ E).rankMeasure = (∑ α, radius (D.weightedFiltration (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.boundedDegreeMembership γ E).rankMeasure := by
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have le := ge_of_tendsto' (small.mul_const _) (indicatorIdentity_13 D hγ hE hp h)
  rwa [zero_mul, abs_nonpos_iff, sub_eq_zero] at le

end ArithmeticProofFramework.PrimePowerModules

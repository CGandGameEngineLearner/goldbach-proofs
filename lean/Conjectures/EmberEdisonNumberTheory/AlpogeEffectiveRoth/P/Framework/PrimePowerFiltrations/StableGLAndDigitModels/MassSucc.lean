module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.UnivIciIndicatorIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)
namespace PrimeDigitModel
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsBoundedWeight p (γ α))
  {E : σ → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : L2Filtration.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.weightedFiltration (γ α) (E α)))
include rep

omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem repGtSum (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.boundedDegreeMembership (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : ∀ ω, ∑ i, X i ω - X j ω = ∑ i : {i // i ≠ j}, X i ω := fun ω => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, add_sub_cancel_left]
  simpa only [e, boundedDegreeMembership] using repGtSpan (Φ := Φ) Finset.univ fun i : {i // i ≠ j} => rep i

private theorem sumGt_9 (j : σ) : MeasureMeasurableIntIsFiniteData ν fun ω => ∑ i, X i ω - X j ω :=
  have schemeSetting := fun α => D.submatrixFlat (hγ α) (hE.ackMembership α) (rep α)
  (MeasureMeasurableIntIsFiniteData.mprInProof _ fun α _ => schemeSetting α).intermediateFieldGt (schemeSetting j)

private theorem comapSubmodule_5 (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have valuationIdentity_2 := hE.reindexImpl (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.submoduleMatrixGt_3 (fun i : {i // i ≠ j} => hγ i) valuationIdentity_2
  have supportIdentity := D.matrixEqZero_20 (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.integralEqZero (hγ j) (hE.ackMembership j) valuationIdentity_2.1 fix fix supportIdentity supportIdentity (rep j) (D.repGtSum rep j)
    (D.repGtSum rep j) (F := fun q => q.1 ^ n) (by fun_prop)
    ((D.submatrixFlat (hγ j) (hE.ackMembership j) (rep j)).mul ((D.sumGt_9 hγ hE rep j).pow n)).integrableInProof

private theorem sumLeDist_2 (hp : 3 ≤ p) (j : σ) (n : ℕ) : ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    radius (D.weightedFiltration (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have others := (D.sumGt_9 hγ hE rep j).pow n
  exact L2Filtration.Flat.integralIdentity_5 (rep j) (D.repGtSum rep j) (fun a => D.stepIdentity_17 (fun i : {i // i ≠ j} => hγ i)
    (hE.reindexImpl (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) (F := fun t => t ^ n) (by fun_prop)
    (((D.submatrixFlat (hγ j) (hE.ackMembership j) (rep j)).pow 2).mul others).integrableInProof others.integrableInProof

private theorem sumLeIndicatorIdentity (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, radius (D.weightedFiltration (γ j) (E j)) ^ 2) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ t, t ^ (2 * m + 2) ∂(D.weightedFiltration (γ j) (E j)).rankMeasure) := by
  simp only [fun j => L2Filtration.Flat.integralEqSSup (rep j) (F := fun t => t ^ (2 * m + 2)) (by fun_prop)]
  exact sumBound_39 (fun α => D.submatrixFlat (hγ α) (hE.ackMembership α) (rep α)) (fun _ => sq_nonneg _) hδ m
    (D.comapSubmodule_5 hγ hE rep) fun j => D.sumLeDist_2 hγ hE rep hp j _
end Flat

theorem integrableGtPow_3 (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.boundedDegreeMembership γ E).rankMeasure := by
  obtain ⟨ν, _, Φ, rep⟩ := D.isFiniteMeasureGtIndicatorIdentity hE id γ hγ
  exact (L2Filtration.Flat.integrableIff (repGtSpan _ rep) (by fun_prop)).2
    ((MeasureMeasurableIntIsFiniteData.mprInProof _ fun α _ => D.submatrixFlat (hγ α) (hE.ackMembership α) (rep α)).pow n).integrableInProof

theorem indicatorIdentityLePow : ∑ α, radius (D.weightedFiltration (γ α) (E α)) ^ 2 ≤ radius (D.boundedDegreeMembership γ E) ^ 2 := by
  rw [← matrixEqPow (D.boundedDegreeMembership γ E)]
  refine (Finset.sum_le_sum fun α _ => ?_).trans (matrixBound_2 _ _ _)
  rw [matrixIdentity, ← matrixEqPow]
  refine le_trans ?_ (matrixBound_2 _ _ _)
  exact Finset.single_le_sum (f := fun β => conePairing (D.weightedFiltration (γ α) (E α)) (D.weightedFiltration (γ β) (E β))) (fun β _ =>
    matrixNonneg (D.eqvRefl (hγ α)) (D.le (hγ α) (hγ α) fun _ _ => le_rfl) (hE.ackMembership α) ((D.submoduleMatrixGtIndicatorIdentity (hγ β) hE β).impMono hE.1))
    (Finset.mem_univ α)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem indicatorIdentityIdentity_6 (α : σ) {e e' : MixedSampleSpace → ZMod p} (he : IsUniformLocal e) (heImpl : IsUniformLocal e') :
    (D.weightedFiltration (γ α) e).rankMeasure = (D.weightedFiltration (γ α) e').rankMeasure := by
  obtain ⟨g, rfl⟩ := conj' he.1 heImpl.1 fun c => (he.2 c).trans (heImpl.2 c).symm
  rw [← D.eqv _ (hγ α) g e he, (actIndEq g _).1]

theorem integralLeIndicatorIdentity (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.boundedDegreeMembership γ E).rankMeasure ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, radius (D.weightedFiltration (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.boundedDegreeMembership γ E).rankMeasure) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.weightedFiltration (γ α) (E α)).rankMeasure) := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have tpos : 0 < t := by rw [ht]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * (2 * N)) := ⟨_, rfl⟩
  have logBound_4 : (t ^ 2) ^ 2 * q = 1 := by
    rw [ht, hq, ← pow_mul, inv_pow, ← pow_mul, Nat.cast_pow, show N * (2 * 2) = 2 * (2 * N) by ring]
    exact inv_mul_cancel₀ (by positivity)
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = t ^ 2 := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, eq_inv_of_mul_eq_one_right logBound_4, Real.sqrt_inv,
      Real.sqrt_sq (sq_nonneg t), inv_inv]
  obtain ⟨E', hEImpl⟩ := zModGt_7 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.existsSubalgebraAlgebraicIndependent (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE hEImpl
  obtain ⟨ν, _, Φ, rep⟩ := D.isFiniteMeasureGtIndicatorIdentity hEImpl id (fun j => γ j.1) fun j => hγ j.1
  have left : FiniteMassSubmoduleSystem.mapFiltration φ hφ (boxSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.boundedDegreeMembership γ E := by
    rw [spanIdentity_16]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, t ^ 2 * ∑ l, ω ⟨α, l⟩)
      (FiniteMassSubmoduleSystem.mapFiltration ψ hψ (boxSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [spanIdentity_16]
    refine repGtSpan _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.indicatorIdentityIdentity_3 (hγ α) (hEImpl.ackMembership _) hq, ← root]
    exact Φ.smul _ (repGtSpan _ fun l => rep ⟨α, l⟩)
  have moment : ∀ n : ℕ, ∫ s, s ^ n ∂(D.boundedDegreeMembership γ E).rankMeasure = (t ^ 2) ^ n * ∫ ω, (∑ j, ω j) ^ n ∂ν := fun n => by
    rw [← left, coneIdentity_3, ← coneIdentity_3 ψ hψ, L2Filtration.Flat.integralEqSSup right (by fun_prop), ← integral_const_mul]
    simp only [← Finset.mul_sum, mul_pow, Fintype.sum_sigma]
  have bGt : ∀ j : Σ _ : σ, Fin q, (D.weightedFiltration (γ j.1) (E' j)).rankMeasure = (D.weightedFiltration (γ j.1) (E j.1)).rankMeasure := fun j =>
    D.indicatorIdentityIdentity_6 hγ j.1 (hEImpl.ackMembership j) (hE.ackMembership j.1)
  have main := D.sumLeIndicatorIdentity (fun j => hγ j.1) hEImpl rep hp tpos m
  simp only [L2Filtration.powEqIntegral, bGt, Fintype.sum_sigma (fun j : Σ _ : σ, Fin q => ∫ s, _ ∂(D.weightedFiltration (γ j.1) (E j.1)).rankMeasure),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at main
  rw [moment, moment]
  refine (mul_le_mul_of_nonneg_left main (by positivity)).trans_eq ?_
  have split : t ^ 2 + t = t ^ 2 * (1 + t⁻¹) := by field_simp
  simp only [L2Filtration.powEqIntegral, split, mul_pow (t ^ 2), pow_add (t ^ 2)]
  linear_combination (2 * m + 1) * (t ^ 2) ^ (2 * m) * ((1 + t) ^ (2 * m) *
    ((∑ α, ∫ s, s ^ 2 ∂(D.weightedFiltration (γ α) (E α)).rankMeasure) * ∫ ω, (∑ j, ω j) ^ (2 * m) ∂ν) +
      (1 + t⁻¹) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.weightedFiltration (γ α) (E α)).rankMeasure) * logBound_4

theorem integralBound_6 (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.boundedDegreeMembership γ E).rankMeasure ≤
    (2 * m + 1) * (radius (D.boundedDegreeMembership γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.boundedDegreeMembership γ E).rankMeasure) := by
  set c := ∑ α, radius (D.weightedFiltration (γ α) (E α)) ^ 2
  set M := ∫ s, s ^ (2 * m) ∂(D.boundedDegreeMembership γ E).rankMeasure
  set R := ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.weightedFiltration (γ α) (E α)).rankMeasure
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have cont : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * (c * M) + (t ^ 2 + t) ^ (2 * m) * R) := by
    fun_prop
  have le := ge_of_tendsto' ((cont.tendsto 0).comp small) fun N => D.integralLeIndicatorIdentity hγ hE hp m N rfl
  have hM : 0 ≤ M := integral_nonneg fun s => (even_two_mul m).pow_nonneg s
  simp only [add_zero, one_pow, one_mul, zero_pow two_ne_zero, zero_pow (mul_ne_zero two_ne_zero hm), zero_mul] at le
  exact le.trans (by gcongr; exact D.indicatorIdentityLePow hγ hE)

theorem massSucc (hp : 3 ≤ p) : IntegrableDoubleFactorialCondition (D.boundedDegreeMembership γ E) := fun k => by
  refine ⟨D.integrableGtPow_3 hγ hE _, ?_⟩
  induction k with
  | zero => simpa using ((L2Filtration.rankMeasure_univ (D.boundedDegreeMembership γ E)).trans W.mass).le
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [L2Filtration.powEqIntegral]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine (D.integralBound_6 hγ hE hp hm).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) (by positivity)).trans_eq ?_)
    rw [show 2 * (n + 1 + 1) - 1 = 2 * n + 1 + 2 by omega, show 2 * n.succ - 1 = 2 * n + 1 by omega,
      Nat.doubleFactorial_add_two]
    push_cast
    ring
end PrimeDigitModel

end ArithmeticProofFramework.ResidueGeometry

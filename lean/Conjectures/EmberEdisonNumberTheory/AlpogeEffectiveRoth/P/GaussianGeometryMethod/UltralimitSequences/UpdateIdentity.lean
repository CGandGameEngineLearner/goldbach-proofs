module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.EventuallyLeConstBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.Split

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.AsymptoticsUpdateTheory

open ConeActMulActionDepthData

variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → submoduleProjectiveVarieties} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem sqEqSqDistNonnegEq (hZImpl : FamImpl R Z) (hF : FamImpl R F) (w : σ × Fin R.n → ℝ≥0) : idealEqLog (W.K F w) = idealEqLog (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.powEqFinrank, W.toConeActMulActionDepthData.matrixEqMin hZImpl, W.toConeActMulActionDepthData.matrixEqMin hF]

omit [DecidableEq σ] in
theorem distBound_245 (hn : 0 < R.n) (hF : ∀ δ, R.MeasureUniformOnCondition (F δ) (f δ)) (hi : R.MeasureUniformOnCondition_2 F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.logHeightLeFinrank_2 (f δ)) (hu : R.subfieldInProof_2 F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * eNNRealLeMetric R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toConeActMulActionDepthData.z2Impl * dist x (W.K F w) ≤ W.D x := by
  have evalEqZero_3 : FamImpl R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  refine le_trans ?_ (W.matrixBound_68 hn hF ht hu x)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun δ _ => ?_
  have evalBoundInProof := MetricSpaceZeroMulActionCombClass.matrixLeDist_5 (W.toConeActMulActionDepthData.ζ 1 (F δ)) (W.K F w) x
  rw [W.toConeActMulActionDepthData.mulIdentity_122 (hF δ), NNReal.coe_one, one_mul, MetricSpaceZeroMulActionCombClass.matrixIdentity, W.toConeActMulActionDepthData.matrixIdentity_218 evalEqZero_3,
    MetricSpaceZeroMulActionCombClass.matrixIdentity, dist_comm] at evalBoundInProof
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1

theorem signType_2 {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ lowOnePoint, R.MeasureUniformOnCondition (𝔭.natDegreeIdentity (Z α) (Z γ)) lowOnePoint)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.natDegreeIdentity (Z α) (Z γ))) w = s) (hn : idealEqLog s = idealEqLog (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (eNNRealLeMetric R.n W.κ (fun j => w (α, j)) - eNNRealLeMetric R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  refine W.toConeActMulActionDepthData.distLeAntisymmEq h hn (le_of_mul_le_mul_left (le_of_forall_pos_le_add fun η hη => ?_) hd)
  set N := idealEqLog (W.K Z w) with hN
  have inlInr : 0 ≤ N := dist_nonneg
  have hM : 0 < 1 + C + 𝔭.depth R * N := by positivity
  obtain ⟨x, isOpenMemTarget, mvPolynomialInProof_4⟩ := W.distGt Z z α γ w 𝔭 hNeInProof hZImpl hz h hw hL (η / (1 + C + 𝔭.depth R * N)) (by positivity)
  set ε := η / (1 + C + 𝔭.depth R * N) with hε
  have existsCongr : η = ε * (1 + C + 𝔭.depth R * N) := (div_mul_cancel₀ η hM.ne').symm
  rw [hs] at isOpenMemTarget
  have evalBoundInProof := W.toConeActMulActionDepthData.subLeDist_12 h x s (W.ν 𝔭 (W.K Z w))
  rw [W.hDistIdentity_3 𝔭 _ h, ← hN] at evalBoundInProof
  have hEvalBoundIdentity := mul_le_mul_of_nonneg_left (evalBoundInProof.trans (mul_le_mul_of_nonneg_right isOpenMemTarget inlInr)) hd.le
  linarith [low x, mul_le_mul_of_nonneg_left isOpenMemTarget hC]

theorem updateIdentity_9 (hn : 0 < R.n) {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) (hZImpl : R.LocMeasureCondition_2 Z z)
    (hNeInProof : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (heightLeFinrank : R.logHeightLeFinrank_2 (z α) = R.logHeightLeFinrank_2 (z γ)) (hdt : 𝔭.depth R ≤ R.logHeightLeFinrank_2 (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) {lowOnePoint : ℕ → ℝ} (hL : R.MeasureUniformOnCondition (𝔭.natDegreeIdentity (Z α) (Z γ)) lowOnePoint)
    (hIntermediateFieldMembership : R.logHeightLeFinrank_2 lowOnePoint = R.logHeightLeFinrank_2 (z γ) + 𝔭.depth R) {Y : submoduleProjectiveVarieties} {y : ℕ → ℝ} (hY : R.MeasureUniformOnCondition Y y) (hy : R.logHeightLeFinrank_2 y = R.logHeightLeFinrank_2 (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.natDegreeIdentity (Z α) (Z γ))) (hi : R.MeasureUniformOnCondition_2 F)
    (hu : R.subfieldInProof_2 F (Function.update (Function.update (fun δ => R.logHeightLeFinrank_2 (z δ)) γ (R.logHeightLeFinrank_2 (z γ) - 𝔭.depth R)) α
      (R.logHeightLeFinrank_2 (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.natDegreeIdentity (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.natDegreeIdentity (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set t := Function.update (Function.update (fun δ => R.logHeightLeFinrank_2 (z δ)) γ (R.logHeightLeFinrank_2 (z γ) - 𝔭.depth R)) α
    (R.logHeightLeFinrank_2 (z γ) + 𝔭.depth R) with ht
  let f := Function.update (Function.update z γ y) α lowOnePoint
  have data : ∀ δ, R.MeasureUniformOnCondition (F δ) (f δ) ∧ 0 ≤ t δ ∧ t δ ≤ R.logHeightLeFinrank_2 (f δ) := fun δ => by
    by_cases h₁ : δ = α
    · simp only [hF, ht, f, h₁, Function.update_self]
      exact ⟨hL, by linarith, hIntermediateFieldMembership.ge⟩
    · by_cases h₂ : δ = γ
      · simp only [hF, ht, f, h₂, Function.update_of_ne hNeInProof.symm, Function.update_self]
        exact ⟨hY, by linarith, by linarith⟩
      · simp only [hF, ht, f, Function.update_of_ne h₁, Function.update_of_ne h₂]
        exact ⟨hZImpl.addGtLog δ, (hZImpl.2.1 δ).valueNonneg_55.1, le_rfl⟩
  have evalEqZero_3 : FamImpl R F := ⟨fun δ => ⟨_, (data δ).1⟩, hi⟩
  have hC : 0 ≤ (∑ δ, t δ) * √W.toConeActMulActionDepthData.z2Impl :=
    mul_nonneg (Finset.sum_nonneg fun δ _ => (data δ).2.1) (Real.sqrt_nonneg _)
  rw [hK]
  refine signType_2 W h hd hZImpl hNeInProof hz hw ⟨_, hL⟩ hK (sqEqSqDistNonnegEq W (FamImpl.famInProof_2 hZImpl) evalEqZero_3 w) hC fun x => ?_
  have low := distBound_245 W hn (fun δ => (data δ).1) hi (fun δ => (data δ).2) hu w x
  rwa [ht, updateEqSum hNeInProof (fun δ => R.logHeightLeFinrank_2 (z δ)) _ _ heightLeFinrank, ← W.sumIdentity_75 hn hZImpl, ← ht] at low

end ArithmeticProofFramework.Ultralimits.AsymptoticsUpdateTheory

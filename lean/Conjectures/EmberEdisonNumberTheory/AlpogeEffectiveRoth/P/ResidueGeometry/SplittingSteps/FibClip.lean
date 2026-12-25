module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.PolynomialIffLeLam
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.CompletionIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

section MvPolynomialPolynomialConstBallData
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem leBotIffLtCeil {z : M.F} {R : ℕ} (h : BinaryForms.IsIntegerStepWithin z R) : StepCondition z R := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have : ((R : ℤ) : ℝ) + 1 ≤ (⌈a⌉ : ℤ) := by exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a by simpa using ha)
  rw [h.1 a, ← h.2.2]
  exact z.anti (by simpa using this)

theorem distBound_169 (hM : M.mass = 1) (R : ℕ) (z : M.F) : dist z (BinaryForms.roundedTruncation R z) ≤ dist z (z.truncate R) + 1 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  refine (dist_triangle _ (z.truncate R) _).trans (add_le_add le_rfl ?_)
  simpa [hm, BinaryForms.roundedTruncation] using L2Filtration.distLeMul (θ := 0) one_pos (z.truncate R)

def dataInProof_5 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) : BinaryForms.Data M k where
  g v := BinaryForms.toZeroMatrix (c v : OnePoint K)
  det v := onePointNeZero (c v)
  pairwise_point_ne := pairwiseNeOnePoint h
  z v := BinaryForms.roundedTruncation R (z v)
  R _ := R
  int v := BinaryForms.rangeStepIdentity R (z v)

variable [Infinite K] {hM : M.mass = 1}

theorem powBoundInProof_101 (hM : M.mass = 1) {k : ℕ} (D : BinaryForms.Data M k) : D.saturatedFiltration.ringHomEqSupport ≤ (D.sumR : ℝ) ^ 2 / 4 := by
  have pt : ((0, 1) : K × K) ≠ 0 := by simp
  set N := radius (D.saturatedFiltration.fiber (0, 1))
  have fib : ∀ p ≠ 0, radius (D.saturatedFiltration.fiber p) = N := fun p hp => by
    rw [← sq_eq_sq₀ (valueNonneg _) (valueNonneg _), ← D.saturatedFiltration.powIdentity_8 hp, ← D.saturatedFiltration.powIdentity_8 pt]
  have con : ∀ v, D.saturatedFiltration.matrixLimUnder (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have ne : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun e => D.det v <| by
      rw [Prod.mk_eq_zero, neg_eq_zero] at e
      rw [Matrix.det_fin_two, e.1, e.2, zero_mul, zero_mul, sub_zero]
    refine (BinaryForms.limUnderLeMatrix (D.det v) D.saturatedFiltration _ _ (D.int v)).2.trans ((le_abs_self _).trans ((matrixLeMul _ _).trans ?_))
    rw [fib _ ne]
    exact mul_le_mul_of_nonneg_right ((leBotIffLtCeil (D.int v)).filterLeB hM).1 (valueNonneg _)
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => con v
  have deg := D.onePointInftyEq
  rw [BinaryForms.Data.TotalDegreeTopCondition, D.saturatedFiltration.powIdentity_8 pt] at deg
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← BinaryForms.Data.sumR] at sum
  nlinarith [sq_nonneg (D.sumR - 2 * N)]

theorem toRealDistinct_2 (L : SubBoundedLatticeHomData M hM) {k : ℕ} (D : BinaryForms.Data M k) : ∃ h : L2Filtration L.S,
    (∀ s, L.evalIdentity_14 s h = D.saturatedFiltration.fiber (s, 1)) ∧ StepCondition h D.sumR ∧ L.stepSub_2 h ≠ ∞ ∧ (L.stepSub_2 h).toReal ≤ (D.sumR : ℝ) ^ 2 / 4 := by
  obtain ⟨h, ev, dg, -⟩ := L.hn D
  have fib : ∀ s, L.evalIdentity_14 s h = D.saturatedFiltration.fiber (s, 1) := fun s => L2Filtration.ext (funext (ev s))
  refine ⟨h, fib, (L.stepConditionIff 0).1 ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top dg, ?_⟩
  · rw [fib]
    exact leBotIffLtCeil (D.onePointInfty (by simp))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (dg.trans (ENNReal.ofReal_le_ofReal (powBoundInProof_101 hM D)))
end MvPolynomialPolynomialConstBallData

theorem existsRootLam {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {hM : M.mass = 1} (L : SubBoundedLatticeHomData M hM) (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ} (hk : 0 < k)
    (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K)) (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ}
    (clip : ∀ s, dist (Φ s) ((Φ s).truncate R) ≤ τ)
    (hβ : ∀ s, dist (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : L2Filtration L.S, StepCondition χ R ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.evalIdentity_14 (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  set D := dataInProof_5 _ hc R fun v : Fin k => Φ (v : ℕ)
  have dEqAdd : (D.sumR : ℝ) = k * R := by simp [BinaryForms.Data.sumR, D, dataInProof_5]
  obtain ⟨h, fib, range, fin, dg⟩ := toRealDistinct_2 L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [dEqAdd, pos.ne'] using range.smul (k : ℝ≥0)⁻¹
  · rw [L.mulIdentity_109]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin
  · rw [L.mulIdentity_109, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    exact dg.trans_eq (by rw [dEqAdd]; ring)
  · have evalBoundInProof : dist (hZImpl p (fun v : Fin k => (v : ℕ)) D.z s) (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ≤
        k * (τ + 1) := by
      refine (distBound_19 p hc _ _ s).trans ((Finset.sum_le_card_nsmul _ _ (τ + 1) fun v _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [dist_comm]
      exact (distBound_169 hM R _).trans (add_le_add_left (clip _) 1)
    have aMemU_2 : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul]
    rw [L.evalIdentityIdentity_8, fib, ← rangeBoundOnePointEq p hc hM D (fun _ => rfl) s, aMemU_2, RadialMetricAction.distIdentity, NNReal.coe_inv,
      NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    linarith [dist_triangle (hZImpl p (fun v : Fin k => (v : ℕ)) D.z s)
      (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData

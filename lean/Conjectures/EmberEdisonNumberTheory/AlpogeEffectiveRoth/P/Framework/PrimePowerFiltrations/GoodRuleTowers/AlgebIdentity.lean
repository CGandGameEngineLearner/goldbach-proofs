module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LabDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LiftGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j} [W.IsDense]

theorem LiftingModel.liftGt (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {q : PrimePowerFiltrationRule W (j + 1)}
    (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • windowTent η l) (shiftProj W l.toNNReal fun E => ρ • q E) := by
  have hl : 0 < l := by linarith [h.two_le_l]
  have le : l ≤ hiEnd η l := by rw [hiEnd]; nlinarith [h.eta_pos]
  refine IsDenseEqvTheory_2.liftGt_2 h hG (hq.smul h hG ρ) (Real.toNNReal_pos.2 hl).ne'
    ((Real.toNNReal_le_toNNReal le).trans (le_mul_of_one_le_left' hρ)) (fun μ => mul_le_mul_right ?_ ρ) fun μ hμ => ?_
  · exact (Real.le_toNNReal_iff_coe_le (hl.le.trans le)).2 (by nlinarith [(h.memLowLe μ).1, h.eta_lt])
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.memLowLe μ).2.1 e)), smul_eq_mul, mul_zero]
theorem LiftingModel.distLePow_6 (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {q : PrimePowerFiltrationRule W (j + 1)}
    (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) : ∃ G', O.Lift 1 (windowIndicator η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, IsUniformLocal L →
      dist (shiftProj W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : l.toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by linarith [h.two_le_l])).ne'
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  obtain ⟨q', hq'⟩ := LiftingModel.existsLift_2 h hG (fun n => O.liftGt h hG hq (one_le n)) ((indicatorBase_2 η l).smul l.toNNReal)
    (squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => IsDenseEqvTheory_2.toNNRealLePow_2 h (one_le n))
      (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l ^ 2)))
  have lift := hq'.smul h hG l.toNNReal⁻¹
  rw [inv_mul_cancel₀ hl, inv_smul_smul₀ hl] at lift
  refine ⟨_, lift, fun ρ hρ L hL => ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hl, one_smul, IsDenseEqvTheory_2.distEqIntegral_2 h hG (O.liftGt h hG hq hρ) hq' hL]
  exact IsDenseEqvTheory_2.toNNRealLePow_2 h hρ
theorem LiftingModel.Lift.algebIdentity {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {G' : PrimePowerFiltrationRule W (j + 1)}
    (hG' : O.Lift 1 (windowIndicator η l) G') : IsGoodRule D η l (j + 1) G' := by
  refine ⟨hG'.isCenteredEquivariant, fun β E hE => hG'.mvPolynomialIdentity h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl, fun E hE => ?_,
    fun E hE => ?_, hG.eqvReflLeSucc h hG'.isCenteredEquivariant (by simpa using hG'.le)
      ((O.liftInProof_2 h hG).mono h hG hG' le_rfl fun _ _ => zero_le)
      (hG'.mono h hG (O.liftInProof_5 h hG) le_rfl fun μ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) μ)⟩
  · convert hG'.isAsymptotic_digitFiltration E hE using 1
    refine IsDenseEqvTheory_2.spanIdentity fun i hi => congrArg (D.weightedFiltration · _) (funext fun μ => ?_)
    rw [IsDenseEqvTheory_2.mulIdentity_128 (γ := windowIndicator η l) fun μ hμ => Set.indicator_of_notMem hμ _, one_mul]
    split_ifs with h₁ h₂
    exacts [rfl, rfl, absurd (Finset.mem_range.1 hi) (by omega)]
  · rw [hG'.eNNRealLeMetric h hG hE, h.indicatorBaseIdentity.1]
    push_cast
    ring

end ArithmeticProofFramework.ResidueGeometry

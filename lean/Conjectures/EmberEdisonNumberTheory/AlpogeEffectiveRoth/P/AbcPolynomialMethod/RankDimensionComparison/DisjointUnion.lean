module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.DepRPos
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.RankDimensionComparison.PtsLeMatrixDep

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ)
theorem liftInfMatrixDepEq (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.idealMvPowerSeries S.P ≤ Z') :
    S.existsAlgebraicIndepOnInjective t (Z ⊓ Z') = S.existsAlgebraicIndepOnInjective t Z ⊓ S.existsAlgebraicIndepOnInjective t Z' := by
  rw [existsAlgebraicIndepOnInjective, S.m.lift_inf Z Z' (S.diffEventuallySubsetLe.trans h), (ProbabilityTheoryInductionOnMinTheory.galoisConnectionSub_3 S.matrixDep_2).u_inf, inf_inf_distrib_left]
  rfl
theorem cardEqPts : (Fintype.card (toLexInProof S.p dep S.P.N) : ℝ) =
    (pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => ProbabilityTheoryInductionOnMinTheory.ptsIff.symm))

private theorem GeneralPositionImpl.valueNonneg_3 {S : SubringGenEvalCanData dep} {t : WittCoordinatePolynomials.elimInr dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionImpl t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

private theorem subLeLift {Z : S.Ω.Sub Unit} (h : S.X.idealMvPowerSeries S.P ≤ Z) :
    rank (Z ⊓ S.X.M S.P) - rank (S.X.submoduleMatrix_5 S.P) ≤ rank (S.m.lift Z) ∧
      rank (S.m.lift Z) ≤ rank (Z ⊓ S.X.M S.P) - rank (S.X.submoduleMatrix_5 S.P) + 2 * S.P.ε * S.X.analyticAtInProof S.P := by
  have lower := S.m.hLiftBound Z
  have upper := S.m.logLePow Z
  rw [inf_eq_right.2 (S.diffEventuallySubsetLe.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) ≤ S.P.ε * (2 * S.X.analyticAtInProof S.P) :=
    mul_le_mul (by nlinarith [ProbabilityTheoryInductionOnMinTheory.oneBound_44 S]) S.cardLeAnalyticAt_2
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.factorialBoundValuePosLe]) _)) hε.le
  exact ⟨lower, by linarith⟩

private theorem analyticAtEqSub : S.X.analyticAtInProof S.P = rank (S.X.M S.P) - rank (S.X.idealMvPowerSeries S.P) := by
  rw [MatrixMvPolynomialMatrixZeroLocus.analyticAtInProof, RealValuedLattice.rel, inf_eq_right.2 S.interSubsetLeftEventuallyLELe]
  rfl
end SubringGenEvalCanData

theorem disjointUnionImpl (dep : ι → ℕ) (C₀ : ℝ) : DepCondition_6 dep fun S C => ∀ t, S.GeneralPositionImpl t C₀ →
    |Fintype.card (toLexInProof S.p dep S.P.N) * rank (S.oneLeValuation t) - S.X.analyticAtInProof S.P| ≤ C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C, hC, count⟩ := ProbabilityTheoryInductionOnMinTheory.depNonneg dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)), 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨low, up⟩ := count S
  have hC₀ := ht.valueNonneg_3
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.analyticAtLeCard
  have hValuationBoundIdentity := ProbabilityTheoryInductionOnMinTheory.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hε₁ := ProbabilityTheoryInductionOnMinTheory.oneBound_44 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ rank (S.oneLeValuation t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.cardEqPts]
  set V := volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hE0 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.elimInrDep_6 * rank (S.oneLeValuation t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.elimInrDep_6 * rank (S.oneLeValuation t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.elimInrDep_6 * rank (S.oneLeValuation t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)) * (S.P.ε * (2 * S.X.analyticAtInProof S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hValuationBoundIdentity hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

private theorem depConditionGtGeneralPosition (dep : ι → ℕ) (C₀ : ℝ) : DepCondition_6 dep fun S C => ∀ t, S.GeneralPositionImpl t C₀ →
    rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2 ⊔ S.m.lift (S.X.idealMvPowerSeries S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C, hC, count⟩ := ProbabilityTheoryInductionOnMinTheory.depNonneg_2 dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)) + 2, 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := ht.valueNonneg_3
  have image := ProbabilityTheoryInductionOnMinTheory.ptsLeMatrixDep S t ht.high
  have top := (S.subLeLift (le_top (a := S.X.idealMvPowerSeries S.P))).2
  have bottomImpl := (S.subLeLift le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.interSubsetLeftEventuallyLELe] at bottomImpl
  have l₂ := (abs_le.1 S.analyticAtLeCard).2
  have hValuationBoundIdentity := ProbabilityTheoryInductionOnMinTheory.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hmkImpl : 0 ≤ rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) := sub_nonneg.2 (strictMono_rank.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.elimInrDep_6 * (rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hmkImpl
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)) * (S.P.ε * (2 * S.X.analyticAtInProof S.P)) := by gcongr
  linarith [S.analyticAtEqSub]

theorem zBound (dep : ι → ℕ) (C₀ : ℝ) : DepCondition_6 dep fun S C => ∀ t, S.GeneralPositionImpl t C₀ → ∀ Z, S.X.idealMvPowerSeries S.P ≤ Z → Z ≤ S.X.M S.P →
    |rank (S.existsAlgebraicIndepOnInjective t Z) - (rank Z - rank (S.X.idealMvPowerSeries S.P))| ≤ C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := disjointUnionImpl dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, basInProof⟩ := depConditionGtGeneralPosition dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hS t ht Z hO hM => ?_⟩
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot S (hS.trans (min_le_left ..)) t ht)
  have completionIdentity := basInProof S (hS.trans (min_le_right ..)) t ht
  have elimNeZero := ProbabilityTheoryInductionOnMinTheory.subIdentity_41 S.matrixDep_2 ((S.oneLeValuation t).pow _) (S.m.lift Z)
  have below := strictMono_rank.monotone (sup_le_sup_left (S.m.mono hO) (((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2))
  have above := strictMono_rank.monotone (le_top (a := ((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2 ⊔ S.m.lift Z))
  obtain ⟨u₁, lamSubmodule⟩ := S.subLeLift (le_top (a := S.X.idealMvPowerSeries S.P))
  obtain ⟨z₁, z₂⟩ := S.subLeLift hO
  rw [S.m.lift_top, top_inf_eq] at u₁ lamSubmodule
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [subEqCard_2] at elimNeZero
  have pos : 0 ≤ C₂ * S.P.ε * S.X.analyticAtInProof S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.analyticAtPos.le
  rw [SubringGenEvalCanData.existsAlgebraicIndepOnInjective, abs_le]
  constructor <;> linarith [S.analyticAtEqSub]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry

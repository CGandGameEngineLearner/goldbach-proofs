module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.DepRPos

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryInductionOnMinTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem sumIdentity_100 (p : ℕ) (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) : WittCoordinatePolynomials.finsuppWeight p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [WittCoordinatePolynomials.finsuppWeight, Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul, Pi.one_apply, mul_one_div]

omit [DecidableEq ι] in
theorem ptsIff {p : ℕ} {N : ℝ} {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} :
    a ∈ pts (fun β : WittCoordinatePolynomials.elimInr dep => (p : ℝ) ^ β.1.2) 0 0 N ↔ WittCoordinatePolynomials.finsuppWeight p 1 a < N := by
  rw [sumIdentity_100]
  refine ⟨fun h => h.2.1, fun h => ⟨fun β => by positivity, h, ?_⟩⟩
  simp

theorem coeffConditionIdentity {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) : CoeffEvalCondition (0 : B → ℝ) c N = coeffCondition B N := by
  ext x
  simp [coeffCondition, CoeffEvalCondition, hc]

variable (S : SubringGenEvalCanData dep)

theorem oneLeLam (β : WittCoordinatePolynomials.elimInr dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem oneBound_44 : S.P.ε ≤ 1 := by
  have h := S.ok.cardDepLe
  have hb : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  nlinarith [S.ok.ε_pos]

theorem cardBound_79 : Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε ≤ 1 / 100 := by
  nlinarith [S.ok.cardDepLe, S.ok.ε_pos]

theorem volumeLeAnalyticAt : S.P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ≤ 2 * S.X.analyticAtInProof S.P := by
  have h := (abs_le.1 S.analyticAtLeCard).1
  have h₀ : 0 ≤ S.P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) := mul_nonneg S.ok.r_pos.le measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (cardBound_79 S) h₀
  nlinarith

theorem depNonneg (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SubringGenEvalCanData dep,
    S.elimInrDep_6 * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ≤
        (pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.elimInrDep_6 * ((1 + C * S.P.ε) * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)) := by
  obtain ⟨C, hC, evalBoundInProof⟩ := volumeBound_2 (WittCoordinatePolynomials.elimInr dep)
  set b : ℝ := ((Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℕ) : ℝ)
  have hb0Impl : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * b, mul_nonneg hC hb0Impl, fun S => ⟨volumeLePts (oneLeLam S) (fun _ => le_rfl) 0 _, ?_⟩⟩
  have hN := S.valuePos_7
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.variableChangeEq ▸ S.factorialBoundValuePosLe
  have isIntegralAdjoin_72 : b / S.P.N ≤ b * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hCardEqBy_51 : b ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (isIntegralAdjoin_72.trans (cardBound_79 S))
    linarith
  refine (ptsLeVolume (oneLeLam S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [coeffConditionIdentity (by positivity)]
  refine mul_le_mul_of_nonneg_left ((evalBoundInProof _ _ hN hb0Impl hCardEqBy_51).1.trans ?_) S.valuePos_41.le
  rw [mul_assoc]
  gcongr

theorem depNonneg_2 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SubringGenEvalCanData dep, ∃ V' : ℝ,
    S.elimInrDep_6 * V' ≤ (pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ∧ (1 - C * S.P.ε) * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, evalBoundInProof⟩ := volumeBound_2 (WittCoordinatePolynomials.elimInr dep)
  set b : ℝ := ((Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℕ) : ℝ)
  have hb0Impl : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * (8 * b), by positivity, fun S => ?_⟩
  set s := 4 * b * S.P.Δ with hs
  have hN := S.valuePos_7
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.variableChangeEq]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [cardBound_79 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) (S.P.N - s)) ≤ volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) :=
    volumeBound le_rfl (by linarith)
  refine ⟨volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) (S.P.N - s)), volumeLePts (oneLeLam S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, hle, ?_⟩
  have h := (evalBoundInProof _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : C * (s / (S.P.N - s)) * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) (S.P.N - s)) ≤
      C * (8 * b * S.P.ε) * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) := by gcongr
  linarith

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryInductionOnMinTheory

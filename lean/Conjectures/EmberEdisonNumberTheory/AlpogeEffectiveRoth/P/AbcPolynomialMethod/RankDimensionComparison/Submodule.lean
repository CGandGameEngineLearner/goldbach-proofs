module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.RankDimensionComparison.ArithmeticAbelianHeightsCondition

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryMeasureRealMonoTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SubringGenEvalCanData dep)

def zMod_7 (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (CoeffEvalCondition τ c N')
def logLeFinrank (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c : ℝ) : ℝ := (pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def submoduleInProof_3 (τ : WittCoordinatePolynomials.elimInr dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem cardLeOne_5 : 100 * (Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) ≤ 1 := by linarith [S.ok.cardDepLe, S.ok.ε_pos]
theorem oneBound_44 : S.P.ε ≤ 1 := by
  have : 0 ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.cardDepLe, S.ok.ε_pos]
theorem zModNonneg (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c N' : ℝ) : 0 ≤ zMod_7 S τ c N' := mul_nonneg S.ok.r_pos.le measureReal_nonneg
theorem zModBound_5 (τ : WittCoordinatePolynomials.elimInr dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) : zMod_7 S τ c N₁ ≤ zMod_7 S τ c' N₂ :=
  mul_le_mul_of_nonneg_left (volumeBound hc hN) S.ok.r_pos.le
theorem volumeLeAnalyticAt_2 : S.P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ≤ 2 * S.X.analyticAtInProof S.P := by
  have pos : 0 ≤ S.P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) := zModNonneg S 0 0 _
  have isOpenMemTarget := (abs_le.1 S.analyticAtLeCard).1
  nlinarith [cardLeOne_5 S]
theorem zModBound (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c : ℝ) : zMod_7 S τ c S.P.N ≤ 2 * S.X.analyticAtInProof S.P := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volumeNeTop _ _ _)) S.ok.r_pos.le) (volumeLeAnalyticAt_2 S)
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩

theorem depLeCard (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c : ℝ) : |(existsCastSubmatrix (fIff dep) S.κ).real (S.P.subringInProof_55 (CoeffEvalCondition τ c S.P.N)) - zMod_7 S τ c S.P.N| ≤
    20 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε * S.X.analyticAtInProof S.P := by
  have flat := S.ok.hMulBound_9 _ (measurableSetInProof_3 τ c S.P.N) fun x hx β =>
    ⟨(singleLeSumMemUnivMem τ c _ x hx β).1, by linarith [(singleLeSumMemUnivMem τ c _ x hx β).2, S.valuePos_7]⟩
  have pos : 0 ≤ 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε := by have := S.ok.ε_pos; positivity
  exact flat.trans ((mul_le_mul_of_nonneg_left (zModBound S τ c) pos).trans_eq (by ring))

theorem submoduleLeZMod (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SubringGenEvalCanData dep) (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c : ℝ), submoduleInProof_3 τ →
    zMod_7 S τ (c + 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) (S.P.N + 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) ≤
      zMod_7 S τ c S.P.N + C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C, hC, evalBoundInProof⟩ := volumeBound_2 (WittCoordinatePolynomials.elimInr dep)
  refine ⟨8 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * C, by positivity, fun S τ c hτ => ?_⟩
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.factorialBoundValuePosLe]
  have hε := S.ok.ε_pos
  have cardBound_2 := (evalBoundInProof S.P.N (4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) S.valuePos_7 (by positivity)
    (by linarith [cardBound_75 S, S.valuePos_7])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ / S.P.N = 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε := by
    rw [S.ok.variableChangeEq, div_eq_iff S.valuePos_7.ne']
    ring
  rw [ratio] at cardBound_2
  have injectiveEqAlgebraMap := mul_le_mul_of_nonneg_left cardBound_2 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (volumeLeAnalyticAt_2 S)
    (show 0 ≤ C * (4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) by positivity)
  unfold zMod_7
  linarith

variable {S} {t : WittCoordinatePolynomials.elimInr dep → ℕ} {C₀ : ℝ}
theorem mulBoundInProof_122 (h : S.GeneralPositionImpl t C₀) : |S.elimInrDep_6 * rank (S.oneLeValuation t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r :=
  h.mass.trans (by have := S.ok.ε_pos; have := S.ok.r_pos; gcongr; exact le_abs_self C₀)

theorem zModLeAnalyticAt (h : S.GeneralPositionImpl t C₀) {τ : WittCoordinatePolynomials.elimInr dep → ℝ} (hτ : submoduleInProof_3 τ) (c : ℝ) :
    zMod_7 S τ c S.P.N ≤ logLeFinrank S τ c * rank (S.oneLeValuation t) + 2 * |C₀| * S.P.ε * S.X.analyticAtInProof S.P := by
  have count := mul_le_mul_of_nonneg_right (volumeLePts (w := fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2)
    (fun β => oneLeLam S _) (fun β => (hτ.1 β).1) c S.P.N) (CompleteRankLattice.padicValRatNonneg (S.oneLeValuation t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (mulBoundInProof_122 h)).1
    (measureReal_nonneg (μ := volume) (s := CoeffEvalCondition τ c S.P.N))
  have bound := mul_le_mul_of_nonneg_left (zModBound S τ c) (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  unfold zMod_7 logLeFinrank SubringGenEvalCanData.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith

theorem cardBound_94 (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SubringGenEvalCanData dep) t, S.GeneralPositionImpl t C₀ →
    ∀ (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c c' : ℝ), submoduleInProof_3 τ → c + Fintype.card (WittCoordinatePolynomials.elimInr dep) ≤ c' + 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ →
      logLeFinrank S τ c * rank (S.oneLeValuation t) ≤ zMod_7 S τ c' S.P.N + C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C, hC, cardBound_2⟩ := submoduleLeZMod dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hc => ?_⟩
  have hε := S.ok.ε_pos
  have hl := S.analyticAtPos
  have count := mul_le_mul_of_nonneg_right (ptsLeVolume (w := fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2)
    (fun β => oneLeLam S _) hτ.1 c S.P.N) (CompleteRankLattice.padicValRatNonneg (S.oneLeValuation t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (mulBoundInProof_122 h)).2 (measureReal_nonneg (μ := volume)
    (s := CoeffEvalCondition τ (c + Fintype.card (WittCoordinatePolynomials.elimInr dep)) (S.P.N + Fintype.card (WittCoordinatePolynomials.elimInr dep))))
  have wide : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * 1 ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have isOpenMemTarget := (zModBound_5 S τ hc (N₁ := S.P.N + Fintype.card (WittCoordinatePolynomials.elimInr dep)) (by linarith)).trans (cardBound_2 S τ c' hτ)
  have small : C * S.P.ε * S.X.analyticAtInProof S.P ≤ C * 1 * S.X.analyticAtInProof S.P := by gcongr; exact oneBound_44 S
  have bound : zMod_7 S τ (c + Fintype.card (WittCoordinatePolynomials.elimInr dep)) (S.P.N + Fintype.card (WittCoordinatePolynomials.elimInr dep)) ≤ (2 + C) * S.X.analyticAtInProof S.P := by
    linarith [zModBound S τ c']
  have injectiveEqAlgebraMap := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold zMod_7 logLeFinrank SubringGenEvalCanData.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith

variable (S)
theorem ptsIff (ω : ι → ℝ) (c : ℝ) (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) :
    a ∈ pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      WittCoordinatePolynomials.finsuppWeight S.p 1 a < S.P.N ∧ WittCoordinatePolynomials.finsuppWeight S.p ω a ≤ c := by
  have := castPosOutLt S
  simp only [elimInrIdentity, Pi.one_apply, one_mul]
  exact and_iff_right fun β => by positivity

theorem finrankIdentity_7 (t : WittCoordinatePolynomials.elimInr dep → ℕ) (b : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)) :
    rank (S.subDep t b) = Module.finrank (intermediateFieldAlgebraicClosure S.p) b * rank (S.oneLeValuation t) := by
  rw [SubringGenEvalCanData.subDep, singleIdentityEqFinrank, LinearEquiv.finrank_map_eq]

theorem leRflSubmoduleLe (t : WittCoordinatePolynomials.elimInr dep → ℕ) {b b' : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)} (h : b ≤ b') :
    S.subDep t b ≤ S.subDep t b' := singleIdentityIffScalarColumnImage.2 fun v hvImpl => singleIdentityIffScalarColumnImage.1 le_rfl v (Submodule.map_mono h hvImpl)

theorem distSubmoduleLe (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') : S.submoduleDep_11 z T θ ≤ S.submoduleDep_11 z T θ' := by
  rw [SubringGenEvalCanData.submoduleDep_11, SubringGenEvalCanData.submoduleDep_11, ← S.h.dist.realInProof_21 _ S.cutValuePosLe, ← S.h.dist.realInProof_21 _ S.cutValuePosLe]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans h))

theorem finrankEqAevalIdentity (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (intermediateFieldAlgebraicClosure S.p) (S.submoduleDep_11 z T θ) : ℝ) = logLeFinrank S (fun β => aevalIdentity_3 (aevalEqZero_3 dep T) β) θ := by
  rw [SubringGenEvalCanData.submoduleDep_11, WittCoordinatePolynomials.finrankEqDep, logLeFinrank]
  simp only [aevalIdentityIdentity_32]
  exact congrArg (fun s : Set (WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) => (s.ncard : ℝ)) (Set.ext fun a => (ptsIff S _ θ a).symm)

theorem cardLeFinrank_3 (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (toLexInProof S.p dep S.P.N) : ℝ) ≤
    Module.finrank (intermediateFieldAlgebraicClosure S.p) (S.submoduleDep_12 ω γ) + logLeFinrank S (fun β => ω β.1.1) γ := by
  have fin := pts_2 (w := fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) fun β => oneLeLam S _
  have total := ptsIff S 0 0
  rw [S.cardEqPts, SubringGenEvalCanData.submoduleDep_12, WittCoordinatePolynomials.finrankEqDep_3, logLeFinrank, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (.union ((fin 0 0 S.P.N).subset fun a ha => ?_) (fin _ _ _)))
    (Set.ncard_union_le _ _)
  · have lt := ((total a).1 ha).1
    exact (le_total γ _).imp (fun le => ⟨lt, le⟩) fun le => (ptsIff S (fun l => ω l) γ a).2 ⟨lt, le⟩
  · exact (total a).2 ⟨ha.1, by simp [elimInrIdentity]⟩

theorem submoduleGtAevalIdentity {T : Finset ι} (h : (aevalEqZero_3 dep T).Nonempty) : submoduleInProof_3 fun β => (aevalIdentity_3 (aevalEqZero_3 dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun β => ?_, β, by norm_num [aevalIdentity_3, hβ]⟩
  by_cases h : β ∈ aevalEqZero_3 dep T <;> simp [aevalIdentity_3, h]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryMeasureRealMonoTheory

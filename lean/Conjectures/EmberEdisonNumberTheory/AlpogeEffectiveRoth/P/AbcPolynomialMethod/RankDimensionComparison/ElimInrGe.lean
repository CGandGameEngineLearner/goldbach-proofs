module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.RankDimensionComparison.DisjointUnion
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.RankDimensionComparison.Submodule

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData dep)
theorem leSupRightSupLeLe (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.X.idealMvPowerSeries S.P ≤ S.subInProof_73 z T θ ∧ S.subInProof_73 z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩
theorem leSupRightSupLeLe_2 (ω : ι → ℝ≥0) (γ : ℝ) : S.X.idealMvPowerSeries S.P ≤ S.subInProof_74 ω γ ∧ S.subInProof_74 ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩
theorem scalarColumnImageBound_8 {t C₀} (h : S.GeneralPositionImpl t C₀) (φ : WittCoordinatePolynomials.idealMvPowerSeries (intermediateFieldAlgebraicClosure S.p) dep) {Z : S.Ω.Sub Unit} (hZImpl : S.X.idealMvPowerSeries S.P ≤ Z)
    (hφ : (S.oneLeValuation t).subInProof_3 (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.oneLeValuation t).columnImage (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.existsAlgebraicIndepOnInjective t Z := by
  set v := S.h.bas.equivFun (S.h.π S.P.N φ)
  have statement_eq_proof_type : S.h.π S.P.N (∑ a, v a • MvPolynomial.monomial a.1 1) = S.h.π S.P.N φ := by
    simp only [map_sum, map_smul, ← S.h.xEqY_25]
    exact S.h.bas.sum_equivFun _
  have signIdentity : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ ProbabilityTheoryMeasureRealMonoTheory.finrankBound_4 S t (S.m.lift (S.X.idealMvPowerSeries S.P)) := by
    refine ProbabilityTheoryMeasureRealMonoTheory.submoduleDepLeFinrankBound h ((S.h.dist.ker _ S.cutValuePosLe).le ?_)
    rw [LinearMap.mem_ker, map_sub, statement_eq_proof_type, sub_self]
  have hMvPolynomialEqLeTrans : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ ProbabilityTheoryMeasureRealMonoTheory.finrankBound_4 S t (S.m.lift Z) := le_trans signIdentity (S.m.mono hZImpl)
  exact ProbabilityTheoryMeasureRealMonoTheory.scalarColumnImageBound_7 (((ProbabilityTheoryMeasureRealMonoTheory.finrankBound_4 S t (S.m.lift Z)).sub_mem_iff_right hφ).1 hMvPolynomialEqLeTrans)
private theorem subDepBound_5 {t C₀} (h : S.GeneralPositionImpl t C₀) {U : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.idealMvPowerSeries (intermediateFieldAlgebraicClosure S.p) dep)}
    {Z : S.Ω.Sub Unit} (hZImpl : S.X.idealMvPowerSeries S.P ≤ Z) (hU : U ≤ ProbabilityTheoryMeasureRealMonoTheory.finrankBound_4 S t (S.m.lift Z)) :
    S.subDep t (U.map (S.h.π S.P.N)) ≤ S.existsAlgebraicIndepOnInjective t Z := by
  refine singleIdentityIffScalarColumnImage.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.scalarColumnImageBound_8 h φ hZImpl (hU hφ)
theorem subDepBound_3 {t C₀} (h : S.GeneralPositionImpl t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.subDep t (S.submoduleDep_11 z T (θ - 3 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)) ≤ S.existsAlgebraicIndepOnInjective t (S.subInProof_73 z T θ) := by
  rw [submoduleDep_11, ← S.h.dist.realInProof_21 _ S.cutValuePosLe]
  exact S.subDepBound_5 h (S.leSupRightSupLeLe z T θ).1 (ProbabilityTheoryMeasureRealMonoTheory.submoduleDepLeFinrankBound_3 h z T θ)
theorem subDepBound_4 {t C₀} (h : S.GeneralPositionImpl t C₀) (ω : ι → ℝ≥0) (γ : ℝ) : S.subDep t (S.submoduleDep_12 ω γ) ≤ S.existsAlgebraicIndepOnInjective t (S.subInProof_74 ω γ) := by
  rw [submoduleDep_12, ← S.h.dist.signIdentity _ S.cutValuePosLe _ fun l => (ω l).coe_nonneg]
  exact S.subDepBound_5 h (S.leSupRightSupLeLe_2 ω γ).1 (ProbabilityTheoryMeasureRealMonoTheory.submoduleDepLeFinrankBound_2 h ω γ)
theorem subLeFIff (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : rank (S.subInProof_73 z T θ) - rank (S.X.idealMvPowerSeries S.P) ≤ (existsCastSubmatrix (fIff dep) S.κ).real
    (S.P.subringInProof_55 (CoeffEvalCondition (fun β => aevalIdentity_3 (aevalEqZero_3 dep T) β) (θ + Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) S.P.N)) :=
  ProbabilityTheoryMeasureRealMonoTheory.aevalIdentityLeReal S.X S.P (by linarith [S.factorialBoundValuePosLe]) _ _ θ
theorem subLeAnalyticAt_2 (ω : ι → ℝ≥0) (γ : ℝ) : rank (S.subInProof_74 ω γ) - rank (S.X.idealMvPowerSeries S.P) ≤
    S.X.analyticAtInProof S.P - (existsCastSubmatrix (fIff dep) S.κ).real (S.P.subringInProof_55 (CoeffEvalCondition (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  ProbabilityTheoryMeasureRealMonoTheory.subLeAnalyticAt S.X S.P _ γ
end SubringGenEvalCanData
theorem depLeAnalyticAt (dep : ι → ℕ) (C₀ : ℝ) : DepCondition_6 dep fun S C => ∀ t, S.GeneralPositionImpl t C₀ → ∀ z T θ, (aevalEqZero_3 dep T).Nonempty →
    RealValuedLattice.rankDistance (S.existsAlgebraicIndepOnInjective t (S.subInProof_73 z T θ)) (S.subDep t (S.submoduleDep_11 z T θ)) ≤ C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, existsAlgebraicIndepOnInjective⟩ := zBound dep C₀
  obtain ⟨C₂, hC₂, cardBound_2⟩ := ProbabilityTheoryMeasureRealMonoTheory.submoduleLeZMod dep
  obtain ⟨C₃, hValuePos_31, count⟩ := ProbabilityTheoryMeasureRealMonoTheory.cardBound_94 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + C₂ + C₃ + 4 * |C₀|, ε₀, by positivity, hε₀,
    fun S hε t h z T θ hT => ?_⟩
  have hτ := ProbabilityTheoryMeasureRealMonoTheory.submoduleGtAevalIdentity hT
  have wide : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * 1 ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ with hIcoMembership
  have below := S.subDepBound_3 h z T θ
  have hIioIdentity := ProbabilityTheoryMeasureRealMonoTheory.leRflSubmoduleLe S t (ProbabilityTheoryMeasureRealMonoTheory.distSubmoduleLe S z T (show θ' ≤ θ by linarith))
  have triImpl := RealValuedLattice.relBound_4 (S.existsAlgebraicIndepOnInjective t (S.subInProof_73 z T θ)) (S.subDep t (S.submoduleDep_11 z T θ')) (S.subDep t (S.submoduleDep_11 z T θ))
  rw [RealValuedLattice.supCommInfCommEq _ (S.subDep t (S.submoduleDep_11 z T θ')), RealValuedLattice.subIdentity_3 below, RealValuedLattice.subIdentity_3 hIioIdentity] at triImpl
  simp only [subCardEq, ProbabilityTheoryMeasureRealMonoTheory.finrankIdentity_7, ProbabilityTheoryMeasureRealMonoTheory.finrankEqAevalIdentity] at triImpl
  have len := (abs_le.1 (existsAlgebraicIndepOnInjective S hε t h _ (S.leSupRightSupLeLe z T θ).1 (S.leSupRightSupLeLe z T θ).2)).2
  have sizeZMod := S.subLeFIff z T θ
  have flat := (abs_le.1 (ProbabilityTheoryMeasureRealMonoTheory.depLeCard S (fun β => aevalIdentity_3 (aevalEqZero_3 dep T) β) (θ + Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ))).2
  have cut := (ProbabilityTheoryMeasureRealMonoTheory.zModBound_5 S _ (c := θ + Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) (N₁ := S.P.N) (by linarith)
    (by linarith)).trans (cardBound_2 S _ θ' hτ)
  have low := ProbabilityTheoryMeasureRealMonoTheory.zModLeAnalyticAt h hτ θ'
  have high := count S t h _ θ θ' hτ (by linarith)
  linarith
theorem elimInrGe (dep : ι → ℕ) (C₀ : ℝ) : DepCondition_6 dep fun S C => ∀ t, S.GeneralPositionImpl t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WittCoordinatePolynomials.elimInr dep, 1 / 2 ≤ ω β.1.1) →
    RealValuedLattice.rankDistance (S.existsAlgebraicIndepOnInjective t (S.subInProof_74 ω γ)) (S.subDep t (S.submoduleDep_12 ω γ)) ≤ C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, existsAlgebraicIndepOnInjective⟩ := zBound dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, all⟩ := disjointUnionImpl dep C₀
  obtain ⟨C₃, hValuePos_31, count⟩ := ProbabilityTheoryMeasureRealMonoTheory.cardBound_94 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + C₂ + C₃, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂,
    fun S hε t h ω γ hω mulMemOfReal => ?_⟩
  have hτ : ProbabilityTheoryMeasureRealMonoTheory.submoduleInProof_3 fun β : WittCoordinatePolynomials.elimInr dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, mulMemOfReal.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * 1 ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨mulMemOfReal.choose⟩)
  rw [RealValuedLattice.supCommInfCommEq, RealValuedLattice.subIdentity_3 (S.subDepBound_4 h ω γ), subCardEq, subCardEq, ProbabilityTheoryMeasureRealMonoTheory.finrankIdentity_7]
  have len := (abs_le.1 (existsAlgebraicIndepOnInjective S (hε.trans (min_le_left _ _)) t h _ (S.leSupRightSupLeLe_2 ω γ).1 (S.leSupRightSupLeLe_2 ω γ).2)).2
  have sizeZMod := S.subLeAnalyticAt_2 ω γ
  have flat := (abs_le.1 (ProbabilityTheoryMeasureRealMonoTheory.depLeCard S (fun β => ω β.1.1) (γ - 1))).1
  have fueterPolyaConjectureStatement := (abs_le.1 (all S (hε.trans (min_le_right _ _)) t h)).1
  have dim := mul_le_mul_of_nonneg_right (ProbabilityTheoryMeasureRealMonoTheory.cardLeFinrank_3 S ω γ) (CompleteRankLattice.padicValRatNonneg (S.oneLeValuation t))
  have high := count S t h _ γ (γ - 1) hτ (by linarith)
  rw [subCardEq] at dim
  linarith

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry

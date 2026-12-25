module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.ElimInrLeMatrix
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.FinrankBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.MatrixLeMul
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.ExistsNullCondition2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.LeAntisymmSqLeSq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.PerfectRingEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open PointHyperplaneModel
private theorem powLeNorm {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ u w : X}
    (hu : radius u ^ 2 ≤ conePairing σ u) (hw : radius w ^ 2 ≤ conePairing σ w) (h : conePairing u w ≤ 0) : radius u ^ 2 + radius w ^ 2 ≤ radius σ ^ 2 := by
  have h₁ := matrixBound σ u w
  have h₂ := (le_abs_self _).trans (matrixLeMul σ (u ⊞₂ w))
  have h₃ := powEqMatrix u w
  nlinarith [sq_nonneg (radius σ - radius (u ⊞₂ w))]
open IsometryPerfectRingTheory in
theorem powBoundInProof_565 {valuationSubringRatFunc_4 O₁ : FamIsClosedIInterData K (eventuallyFixingGL p)} (j : SubAppZModLeComapData valuationSubringRatFunc_4.a O₁.a) (hc : SublatticeMemMemIsComplData valuationSubringRatFunc_4.a) {ι : Type} [Fintype ι]
    (𝒢 : ι → PointHyperplaneModel valuationSubringRatFunc_4.a) (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : FamIsClosedIInterData K (eventuallyFixingGL p)) (i : SubAppZModLeComapData O₁.a O₂.a) (Φ : ZModTailDistSigData (((𝒢 i₀).topNullCondition j).topNullCondition i) 0),
      (∀ k, Φ.AtTopCondition_3 (((𝒢 k).topNullCondition j).topNullCondition i) 0) ∧
      radius Φ.fromBlocksIdentity ^ 2 ≤ (((𝒢 i₀).topNullCondition j).topNullCondition i).S ^ 2 / 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.hyperfilter_le_atTop)
  choose Φ Ψ intermediateFieldAlgebraicNumbers comapBoundZeroLeOneLe cut using fun n => matrixBound_54 valuationSubringRatFunc_4.one 𝒢 h i₀ (ε := ε n) Nat.one_div_pos_of_nat
  have indep := fun n => ZModTailDistSigData.matrixLeMul_5 valuationSubringRatFunc_4.one hc (Φ n) (intermediateFieldAlgebraicNumbers n) (Ψ n)
  obtain ⟨T, ⟨E⟩⟩ := existsDiagAct (hyperfilter ℕ) O₁.dataAt
  have one : ∀ _ : ℕ, O₁.M.mass = 1 := fun _ => O₁.one
  obtain ⟨Φ', ⟨artinLSeries_15, hbl⟩, ⟨hArtinLSeries_8, hsigImpl⟩, hK, -⟩ := ZModTailDistSigData.existsLimSig E hε fun n => (Φ n).map valuationSubringRatFunc_4.one j
  obtain ⟨toAffinePoint_50, ⟨hSrc_11, hbq⟩, ⟨hSrc_8, hSrc_4⟩, -⟩ :=
    ZModTailDistSigData.existsLimSig (E.finrankBound (rankLeMinpoly p)) hε fun n => (Ψ n).map valuationSubringRatFunc_4.one (j.finrankBound (rankLeMinpoly p))
  refine ⟨T.src, E.i, Φ', fun k => hK _ fun n => (Φ n).valuationConditionElimInr valuationSubringRatFunc_4.one j (comapBoundZeroLeOneLe n k), ?_⟩
  simp only [ZModTailDistSigData.sigEqSigEq, ZModTailDistSigData.sigIdentity, SubAppZModLeComapData.finrankBoundIdentity_6] at artinLSeries_15 hbl hArtinLSeries_8 hsigImpl hSrc_11 hbq hSrc_8 hSrc_4
  replace hbq : toAffinePoint_50.fromBlocksIdentity = E.U.lim fun n => j.linearMapIff (Ψ n).fromBlocksIdentity := hbq
  replace hSrc_4 : toAffinePoint_50.sig = E.U.lim fun n => j.linearMapIff (Ψ n).sig := hSrc_4
  obtain ⟨w, hw⟩ : ∃ w, w = T.src.a.smul (subgroupZMod_5 p 0 1) toAffinePoint_50.fromBlocksIdentity := ⟨_, rfl⟩
  have hWEqLim : w = E.U.lim fun n => j.linearMapIff (valuationSubringRatFunc_4.a.smul (subgroupZMod_5 p 0 1) (Ψ n).fromBlocksIdentity) := by
    simp only [hw, hbq, E.srcEqLim _ hSrc_11, j.zModEq]
  have mapDomainEqDegree : valuationPrimes (hyperfilter ℕ) (N := fun _ => O₁.M) fun n => j.linearMapIff (valuationSubringRatFunc_4.a.smul (subgroupZMod_5 p 0 1) (Ψ n).fromBlocksIdentity) :=
    hSrc_11.valuationToNNRealCoe fun n => by rw [j.zModEq]; exact FiniteMassSubmoduleSystem.coneIdentity_3 _ _ _
  have minAnalyticAt : radius w = radius toAffinePoint_50.fromBlocksIdentity := hw ▸ PerfectRingInfiniteTheory.coneIdentityActIdentityEq_2 _ _ _
  have supportIdentity : conePairing Φ'.fromBlocksIdentity w ≤ 0 := by
    have lim := hε.mul (E.U.tendstoGtLam one hSrc_11)
    rw [zero_mul] at lim
    rw [hbl, hWEqLim]
    refine le_of_tendsto_of_tendsto' (E.U.tendstoGtLim one artinLSeries_15 mapDomainEqDegree) lim fun n => ?_
    simpa only [matrixIdentity_146, coneIdentityDistEqEq_2] using indep n
  have col : radius w ^ 2 ≤ conePairing Φ'.sig w := by
    have lim := (E.U.tendstoGtLim one hSrc_8 hSrc_11).sub hε
    have lim' := E.U.tendstoGtLim one hArtinLSeries_8 mapDomainEqDegree
    rw [sub_zero, ← hSrc_4, ← hbq, toAffinePoint_50.matrixEqPow_9, ← minAnalyticAt] at lim
    rw [← hsigImpl, ← hWEqLim] at lim'
    refine le_of_tendsto_of_tendsto' lim lim' fun n => ?_
    simpa only [matrixIdentity_146] using cut n
  have sum := powLeNorm Φ'.matrixEqPow_9.ge col supportIdentity
  have low := toAffinePoint_50.powBoundInProof_176 T.src.one
  rw [starIdentityConeIdentityEq O₁.one, starIdentityConeIdentityEq valuationSubringRatFunc_4.one, evalIdentityIdentity_16 valuationSubringRatFunc_4.one] at low
  rw [Φ'.sigEqPow T.src.one, minAnalyticAt] at sum
  rw [starIdentityConeIdentityEq O₁.one, starIdentityConeIdentityEq valuationSubringRatFunc_4.one] at sum ⊢
  linarith
theorem algebraMapEqIsUnit (O : FamIsClosedIInterData K (eventuallyFixingGL p)) {ι : Type} [Fintype ι] (𝒢 : ι → PointHyperplaneModel O.a) (h : ∀ i k, Compatible (𝒢 i) (𝒢 k))
    (i₀ : ι) : ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a) (𝒢' : ι → PointHyperplaneModel O'.a) (P : PointHyperplaneModel O'.a),
      (∀ i, d.NullCondition (𝒢 i) (𝒢' i)) ∧ (∀ i, Compatible (𝒢' i) P) ∧ ExpSymCondition (𝒢' i₀) P := by
  obtain ⟨T, ⟨σ⟩⟩ := logBound_8 succSuccInjective O.dataAt
  obtain ⟨O₁, valuationSubringRatFunc_4, d₁, j, germInProof_17, hc, h₁⟩ := existsNullCondition_5 T.src (fun i => (𝒢 i).topNullCondition σ.E.i)
    fun i k => (iffSetoidMatrix _).2 (h i k)
  have h₀ : ∀ i k, Compatible (germInProof_17 i) (germInProof_17 k) := fun i k =>
    (iffSetoidMatrix j).1 ((h₁ i).topBoxCondition (h₁ k) ((iffSetoidMatrix _).2 (h i k))).1
  obtain ⟨O₂, i₂, Φ, hK, hb⟩ := powBoundInProof_565 j hc germInProof_17 h₀ i₀
  obtain ⟨hHbFinrankBound, c, b', hgr, hb'⟩ := existsZModFix (O₂.finrankBound (valuationEqOne_7 p succSuccInjective)) Φ.b Φ.filterUpwardsIsAlgClosedEq
  obtain ⟨Q, -, hfarImpl, hstar, hdist, hG⟩ := Φ.appBound O₂.one hb c hgr hb'
  obtain ⟨subalgebraInProof_273, rationalInProof_4, P, hP, hG'⟩ := Q.existsNullCondition_3 hHbFinrankBound hfarImpl
  choose G₃ hOneBound_47 hQ using fun k => hG _ (hK k)
  choose computableInProof_173 hcompHG hcomp using fun k => hG' _ (hQ k)
  have aevalIff_3 : ∀ k, (σ.E'.i.valueNonnegPolynomialLe.trans ((d₁.finrankBound _).trans ((i₂.valueNonnegPolynomialLe.finrankBound _).trans (c.trans rationalInProof_4)))).NullCondition
      (𝒢 k) (computableInProof_173 k) := fun k =>
    ((nullCondition_7 σ.E'.i (𝒢 k)).congr ⟨rfl, rfl⟩ (σ.comapAlgebraMap_2 (𝒢 k))).trans
      (((h₁ k).finrankBound succSuccInjective).trans (((nullCondition_7 i₂ _).finrankBound succSuccInjective).trans ((hOneBound_47 k).trans (hcompHG k))))
  refine ⟨subalgebraInProof_273, _, computableInProof_173, P, aevalIff_3, hcomp, leAntisymmSqLeSq subalgebraInProof_273.one (hcomp i₀)
    (x := (((germInProof_17 i₀).topNullCondition j).topNullCondition i₂).S ^ 2) ?_ ?_ ?_⟩
  · have h₂ := matrixIdentitySetoidLe (O₂.finrankBound (valuationEqOne_7 p succSuccInjective)).one ((hOneBound_47 i₀).trans (hcompHG i₀))
    rw [finrankBoundIdentity_9 O₂.one] at h₂
    exact pow_le_pow_left₀ dist_nonneg h₂ 2
  · have h₂ := matrixBound_16 hHbFinrankBound.one rationalInProof_4.toLaxHom fun s => Q.F (pointVector s)
    have h₃ : P.aevalIdentity_4 = matrixInProof_54 (fun s => rationalInProof_4.toLaxHom.mapFiltration (Q.F (pointVector s))) ^ 2 := by
      simp only [aevalIdentity_4, onePointInfty_3, matrixInProof_54, fun s => hP _ (valueNeZero_5 s)]; rfl
    have h₄ : radius (P.f 0) = radius (Q.F (e p 0)) := by
      rw [f, hP _ (valueNeZero_3 0)]; exact matrixIdentityLipschitzWithEq _ _
    rw [h₃, h₄]
    exact hstar.trans (pow_le_pow_left₀ dist_nonneg h₂ 2)
  · rw [← hdist, f, hP _ (valueNeZero_3 0), (hcompHG i₀).1, (hOneBound_47 i₀).1, coeffIdentity_10]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h₂ := (lipschitzWithInProof_3 rationalInProof_4.toLaxHom).dist_le_mul (Q.F (e p 0))
      ((((p : ℝ≥0) + 1) / 2) • c.linearMapIff ((((germInProof_17 i₀).topNullCondition j).topNullCondition i₂).f 1))
    rw [matrixEq] at h₂
    simpa [ZModSubAppLeComapData.linearMapIff] using h₂

end ArithmeticProofFramework.ResidueGeometry

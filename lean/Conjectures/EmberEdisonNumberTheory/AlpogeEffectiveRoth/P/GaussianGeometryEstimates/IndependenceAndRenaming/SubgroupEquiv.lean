import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.IndependenceAndRenaming.LawLoc
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.IndependenceAndRenaming.SubMass
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.IndependenceAndRenaming.AddIdentityNegAddRevEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.PsiLeSupp
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.EquivPerm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.ExplicitBoundsCondition

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.DependsOnRenamingTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

private theorem existsSupMono {ι : Type} (W : Finset ι) (q : ι → Finset MixedAlphabetIndex → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset MixedAlphabetIndex, ∀ i ∈ W, q i N := by
  classical
  choose! J hJImpl using h
  exact ⟨W.sup J, fun i hi => mono i _ _ (Finset.le_sup hi) (hJImpl i hi)⟩

private theorem xLeSqrt_7 {X r D δ : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) :
    X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1 ?_
  rcases le_total δ (Real.sqrt 2 * r) with hc | hc
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 hc) hD 2, mul_nonneg (mul_nonneg hs0 hr) hδ]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr, sq_nonneg D]

private theorem powEqDist_2 {A : ArithmeticGaussianGeometry} (g : subgroupEquiv) (y : A.M.F) :
    radius (y ⊞₂ g • y).shiftByNegFirstMoment ^ 2 = 4 * radius y.shiftByNegFirstMoment ^ 2 - dist y (g • y) ^ 2 := by
  have hENNRealGt : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have sqrtLog_7 : radius (g • y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment := CastRingHomSeparableCondition.isometryDistEqEq_3 g y
  have spanUniv_33 : (g • y).firstMoment = y.firstMoment := GaussianGeometry.subgroupEquivMatrixEq A.toGaussianGeometry g y
  have prodMulDistribHprod := RadialMetricAction.powEqMatrix y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment
  have hdist := RadialMetricAction.integrableOnEqIoi y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment
  have hctr : dist y (g • y) ^ 2 = dist y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment ^ 2 := by
    rw [L2Filtration.distIdentity_12 hENNRealGt y (g • y), spanUniv_33]
    ring
  rw [← ExplicitBounds.NegAddRevTheory.addIdentityNegAddRevEq_2]
  rw [sqrtLog_7] at prodMulDistribHprod hdist
  linarith

theorem subgroupEquiv_16 (hR : SubalgebraDifferentiableOnCondition.DistConditionMConditionCondition) : RootAckCardCondition := by
  classical
  obtain ⟨-, -, -, hT, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, transferInProof_4, -⟩ := hR
  intro A d n S I y e m finrankLog_3 ⟨B₁, hB₁, valuationAlgebraMap_5⟩ he hAddLeFoldl
  have hSubmoduleEqBy_5 : ∀ g : subgroupEquiv, S.NumberFieldLogHeightCondition_3 (g • y) := fun g => by
    obtain ⟨onePointData, hInt, hD⟩ := finrankLog_3
    obtain ⟨h₁, h₂, h₃⟩ := transferInProof_4 d y S.dimCondition g onePointData hInt
    exact ⟨h₁, h₂, h₃.le.trans hD⟩
  have htrImpl : 0 ≤ S.dimCondition_2 := Real.sqrt_nonneg _
  have hred (P : Nat.Primes) (k : subgroupEquiv) : A.reduceFiltration P (k • y) = k • A.reduceFiltration P y := A.resIdentity_5 P k y
  have hcard (B B' : Finset Nat.Primes) (h : (B.card : ℝ) ≤ m) (h' : (B'.card : ℝ) ≤ S.rootAck_2) :
      ((B ∪ B').card : ℝ) ≤ m + S.rootAck_2 := by
    have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  obtain ⟨N₀, hN₀⟩ := existsSupMono S.idealNeZero (fun P J => P ∉ B₁ → ∃ (Γ : Type) (E : MixedSampleSpace → Γ)
      (w : (A.res P).M.F), DependsOn E ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) ∧
        Indep E (ResidueGeometry.submoduleSize I) ∧ (∀ h : subgroupEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFiltration P y) w ≤ e)
    (fun P J J' hJImpl hq hP => by
      obtain ⟨Γ, E, w, hE, hw⟩ := hq hP
      exact ⟨Γ, E, w, hE.mono (Finset.coe_subset.2 (Finset.union_subset_union_right hJImpl)), hw⟩)
    (fun P hP => by
      by_cases logHeightInProof_8 : P ∈ B₁
      · exact ⟨∅, fun h => (h logHeightInProof_8).elim⟩
      obtain ⟨Γ, E, w, overIndep_2, hfix, hdist⟩ := valuationAlgebraMap_5 P hP logHeightInProof_8
      obtain ⟨J, hJImpl⟩ := overIndep_2.1
      exact ⟨J, fun _ => ⟨Γ, E, w, hJImpl.mono (Finset.coe_subset.2 Finset.subset_union_right), overIndep_2,
        hfix, hdist⟩⟩)
  set K := N₀ \ I
  have hIK : I ∪ K = I ∪ N₀ := Finset.union_sdiff_self_eq_union
  obtain ⟨g, K', hK', hEx⟩ := ResidueGeometry.existsDisjoint K I
  have hKK' : Disjoint K' K := (Finset.disjoint_union_right.1 hK').1
  have hDisjointEqDisjointUnionRight : Disjoint I (K ∪ K') := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_sdiff, (Finset.disjoint_union_right.1 hK').2.symm⟩
  have hSubmoduleDependsOn {Γ : Type} {E : MixedSampleSpace → Γ} (hE : DependsOn E ((I ∪ N₀ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex))
      (overIndep_2 : Indep E (ResidueGeometry.submoduleSize I)) :=
    disjointMonoRight_2 E I K K' g hDisjointEqDisjointUnionRight hKK' (by rwa [hIK]) hEx overIndep_2
  obtain ⟨g', N', hNN', hfarImpl, homogeneousComponentMemMove⟩ := subMass_2 y finrankLog_3.1 (I ∪ N₀)
  obtain ⟨B₃, hEncardLePow, h₃⟩ := hT S y (g' • y) finrankLog_3 (hSubmoduleEqBy_5 g')
  obtain ⟨P, hPW, logHeightInProof_8⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₃) (t := S.idealNeZero) <|
      by
    have : ((B₁ ∪ B₃).card : ℝ) < S.idealNeZero.card := by
      linarith [hcard B₁ B₃ hB₁ hEncardLePow, (Nat.cast_nonneg _ : (0 : ℝ) ≤ B₃.card).trans hEncardLePow]
    exact_mod_cast this
  rw [Finset.mem_union, not_or] at logHeightInProof_8
  obtain ⟨Γ, E, w, primesInProof_23, overIndep_2, hfix, hdist⟩ := hN₀ P hPW logHeightInProof_8.1
  obtain ⟨-, -, hHKK_2, -⟩ := h₃ P hPW logHeightInProof_8.2
  rw [hred P g'] at hHKK_2
  have heq := lawLoc E w g g' hfix (hSubmoduleDependsOn primesInProof_23 overIndep_2).1
    (ResidueGeometry.indepInProof (homogeneousComponentMemMove E primesInProof_23) primesInProof_23 hNN'.symm)
  have hlip : dist (A.reduceFiltration P y) (g • A.reduceFiltration P y) ≤ dist y (g • y) := by
    simpa [hred] using (A.distBound_3 P).dist_le_mul y (g • y)
  have a₁ := dist_triangle4 w (A.reduceFiltration P y) (g • A.reduceFiltration P y) (g • w)
  have a₂ := dist_triangle4 (A.reduceFiltration P y) w (g' • w) (g' • A.reduceFiltration P y)
  have b₁ := dist_smul g (A.reduceFiltration P y) w
  have b₂ := dist_smul g' w (A.reduceFiltration P y)
  have b₃ := dist_comm w (A.reduceFiltration P y)
  have hAlgebraMapIdentity_15 : Real.sqrt 2 * radius y.shiftByNegFirstMoment ≤ dist y (g' • y) := by
    have h₀ : 0 ≤ Real.sqrt 2 * radius y.shiftByNegFirstMoment := mul_nonneg (Real.sqrt_nonneg _) (RadialMetricAction.valueNonneg _)
    refine (pow_le_pow_iff_left₀ h₀ dist_nonneg two_ne_zero).1 ?_
    rw [hfarImpl, mul_pow, Real.sq_sqrt (by norm_num)]
  have hnorm : radius (y ⊞₂ g • y).shiftByNegFirstMoment ≤ Real.sqrt 2 * radius y.shiftByNegFirstMoment + (4 * e + S.dimCondition_2) :=
    xLeSqrt_7 (RadialMetricAction.valueNonneg _) (RadialMetricAction.valueNonneg _) (by linarith)
      (powEqDist_2 g y) (by linarith)
  obtain ⟨B₂, hB₂, h₂⟩ := hT S y (g • y) finrankLog_3 (hSubmoduleEqBy_5 g)
  refine ⟨g, ⟨K ∪ K', hDisjointEqDisjointUnionRight, (ResidueGeometry.EquivPermCondition.renaming hEx).1⟩, hnorm, B₁ ∪ B₂, hcard B₁ B₂ hB₁ hB₂,
    fun Q hQ hQLeB => ?_⟩
  rw [Finset.mem_union, not_or] at hQLeB
  obtain ⟨Γ, E, w, primesInProof_23, overIndep_2, hfix, hdist⟩ := hN₀ Q hQ hQLeB.1
  obtain ⟨-, prodMulDistribHprod, -, -⟩ := h₂ Q hQ hQLeB.2
  rw [hred Q g] at prodMulDistribHprod
  refine ⟨Γ × Γ, ResidueGeometry.pairVariables (moveVar g E) E, w ⊞₂ g • w, (hSubmoduleDependsOn primesInProof_23 overIndep_2).2, fun h hh => ?_, ?_⟩
  · have hgEImpl : moveVar h (moveVar g E) = moveVar g E := congrArg (fun F ω => (F ω).1) hh
    have hw : h • w = w := hfix h (congrArg (fun F ω => (F ω).2) hh)
    have hEvalEqZero : h • g • w = g • w := by
      have hc := hfix (g⁻¹ * h * g) <| by
        change moveVar g⁻¹ (moveVar h (moveVar g E)) = E
        rw [hgEImpl]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω)
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hc
    exact (GaussianGeometry.subgroupEquivNatAbsEq_2 (A.res Q) h w (g • w)).trans (congrArg₂ (· ⊞₂ ·) hw hEvalEqZero)
  · have := RadialMetricAction.distBound (A.reduceFiltration Q y) (g • A.reduceFiltration Q y) w (g • w)
    have := dist_smul g (A.reduceFiltration Q y) w
    linarith [dist_triangle (A.reduceFiltration Q (y ⊞₂ g • y)) (A.reduceFiltration Q y ⊞₂ g • A.reduceFiltration Q y) (w ⊞₂ g • w)]

end ExplicitBounds.DependsOnRenamingTheory

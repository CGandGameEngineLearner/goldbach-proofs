module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.AppGtGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DistLeMass
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.SubmoduleSystemSub

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
open RadialMetricAction BinaryForms SubmoduleSystem FiniteMassSubmoduleSystem

section Ultra
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
  (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) {x y z : ∀ i, L2Filtration (L i)} (hx : L2Filtration.FilterDistCondition 𝒰 x)
include hx

theorem limIdentityConstIdentity (hy : L2Filtration.FilterDistCondition 𝒰 y) (h : ∀ i, L2Filtration.IsOpposite (x i) (y i)) : L2Filtration.IsOpposite (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter y) := by
  rw [L2Filtration.IsOpposite, ← (U.limIdentity hx hy).2, funext h]
  exact (U.constIdentity_4 0).2

theorem limTendstoNhdsUnique (hy : L2Filtration.FilterDistCondition 𝒰 y) (hz : L2Filtration.FilterDistCondition 𝒰 z) (o : ∀ i, L2Filtration.IsOpposite (x i) (y i))
    (h : ∀ i, L2Filtration.PairingsCancelOnSteps (x i) (y i) (z i)) : L2Filtration.PairingsCancelOnSteps (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter y) (U.mvPolynomialIffHyperfilter z) := by
  have lim := (U.tendstoGtLim hz hx).add (U.tendstoGtLim hz hy)
  simp only [fun i => ((o i).sEqStep (z i)).1 (h i)] at lim
  exact ((limIdentityConstIdentity U hx hy o).sEqStep _).2 (tendsto_nhds_unique lim tendsto_const_nhds)

theorem mBound_14 {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞) (h : ∀ᶠ i in (𝒰 : Filter I), UnivFilterCondition (x i).rankMeasure g m)
    (a : ℝ) : (U.mvPolynomialIffHyperfilter x).rankMeasure {a} ≤ m := by
  have up : (U.mvPolynomialIffHyperfilter x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.stepEqIio hx a).trans_le (iInf₂_le _ (by simpa using hg))
  have low : (U.cls fun i => (x i).step (a - g / 2 + g)) ≤ (U.mvPolynomialIffHyperfilter x).step (a - g / 2 + g) := by
    rw [U.stepEqIio hx]
    exact le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (le_of_lt hb)
  have bound := le_of_tendsto (b := m.toReal) ((U.tendstoGtAtTop_8 fun i => (x i).step (a - g / 2)).sub
    (U.tendstoGtAtTop_8 fun i => (x i).step (a - g / 2 + g))) (h.mono fun i hi => by
      rw [← realEqStep_3 (x i) (by linarith)]
      exact ENNReal.toReal_mono hm (hi _))
  have sub : ({a} : Set ℝ) ⊆ Set.Ico a (a - g / 2 + g) := by simp; linarith
  refine (measure_mono sub).trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hm).1 ?_)
  rw [← measureReal_def, realEqStep_3 _ (by linarith)]
  linarith [L2Filtration.strictMonotoneLe up, L2Filtration.strictMonotoneLe low]
end Ultra

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → OneCoordFiltration M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, MetricSpaceCountablePolynomialDep p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem eventuallyGeMemNhdsGt (s : OnePoint K) : L2Filtration.FilterDistCondition 𝒰 fun i => (S i).T s := fun ε hε => by
  obtain ⟨A, hA⟩ := ((L2Filtration.tendstoGtDist_2 (L s)).eventually (ge_mem_nhds (half_pos hε))).exists
  refine ⟨A + ρ, .of_forall fun i => ?_⟩
  obtain ⟨y, hy, isOpenMemTarget⟩ := (S i).tail s A
  have := L2Filtration.distBound_53 (x := (S i).T s) (R := A + ρ) (hy.mono (by push_cast; linarith [hr i]))
  linarith

include S in
theorem valuedLeMultiplicative (cardBound : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), UnivFilterCondition (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.mass = 1) : ∃ (M' : FiniteMassSubmoduleSystem.{0} K) (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
      (hφ : ∀ A : M.Sub Unit, rank (M := M') (φ.app Unit A) = rank A) (L' : OnePoint K → OneCoordFiltration M'),
      OnePointTopPlaceData p L' ∧ OnePointCondition_2 p L' ∧ (∀ s, dist (L' s) (mapFiltration φ hφ (L s)) ≤ ρ) ∧
      ∀ y, OnePointInftyCondition L y → OnePointInftyCondition L' (mapFiltration φ hφ y) := by
  have hC : ∀ i, (S i).N.mass ≤ 1 := fun i => (S i).mass.le
  obtain ⟨M', ⟨U⟩⟩ := subGt 𝒰 (fun i => (S i).N) 1 hC
  have lamGt := eventuallyGeMemNhdsGt (𝒰 := 𝒰) S hr
  have hφ := U.monoIdealInclusion (.of_forall fun i => appISupCongr (S i).φ (S i).hAppIdentity_2) Unit
  have hHyperfilterLowIdentity : ∀ y, L2Filtration.FilterDistCondition 𝒰 fun i => mapFiltration (S i).φ (S i).hAppIdentity_2 y := fun y =>
    .boxLimIdentity (.of_forall fun i => L2Filtration.stepIdentityEq _ _ _ y)
  have diag : ∀ y, mapFiltration _ hφ y = U.mvPolynomialIffHyperfilter fun i => mapFiltration (S i).φ (S i).hAppIdentity_2 y := fun y =>
    (U.subInProof_35 Unit).limFilterGt _ _ _ _ _ _ (fun _ => rfl) y
  refine ⟨M', _, hφ, fun s => U.mvPolynomialIffHyperfilter fun i => (S i).T s, ⟨fun s s' h => ?_, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => impInProof_3 p fun s s' h k => ?_⟩
  · exact limIdentityConstIdentity _ (lamGt _) (lamGt _) fun i => (S i).setoidGt.topInProof s s' h
  · rw [ultraUltrafilterGt p _ _ U hC (fun v i => (S i).T v) fun v _ => lamGt v]
    simp only [fun i => (S i).setoidGt.placeInProof s]
  · have : IsProbabilityMeasure (L (onePointEmbedding p s)).rankMeasure := isProbabilityMeasure_iff_real.2 ((L2Filtration.rankMeasure_univ _).trans hM)
    refine le_zero_iff.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
      fun n => ?_)
    obtain ⟨g, hg, h⟩ := cardBound n
    exact mBound_14 _ (lamGt _) hg (by simp) (h.mono fun i hi => (S i).law _ ▸ hi.icoIdentityLintegralMono _) a
  · rw [diag]
    exact le_of_tendsto' ((U.subInProof_35 Unit).tendstoGtDist (lamGt s) (hHyperfilterLowIdentity _)) fun i => ((S i).dist_le s).trans (hr i)
  · rw [diag]
    exact limTendstoNhdsUnique _ (lamGt _) (lamGt _) (hHyperfilterLowIdentity y) (fun i => (S i).setoidGt.topInProof s s' h) fun i => (S i).comapBound s s' y h k
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory

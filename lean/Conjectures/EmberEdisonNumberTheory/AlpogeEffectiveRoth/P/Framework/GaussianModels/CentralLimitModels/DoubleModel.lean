module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.LimValid
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.MatrixEqUniv
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.ExistsSubmoduleEval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.MeasureEqProd

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

private theorem distIdentity_175 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) :
    dist (x ⊞₂ y) ((2 : ℝ≥0) • x) = dist x y := by
  rw [box, RadialMetricAction.distIdentity, dist_comm, mid, distIdentity_13 x y ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

namespace RepresentedGaussianModel
variable (P : RepresentedGaussianModel) (W : ℕ → PosMoveAddData) (𝒰 : Ultrafilter ℕ)
theorem existsMatrixModel : ∃ J Δ, P.IsAdmissibleTendstoCondition W 𝒰 J Δ :=
  ⟨_, fun ℓ _ _ s => ultralimit 𝒰 fun i => P.Δ ℓ (s.mapLabels (W i).matrixInProof_44), fun s hs =>
    ⟨(P.matrixGt_25 P.model.comapAlgebraMap 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.matrixGt_25 (P.model.letIBGt hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem matrixIdentity_835 (W : PosMoveAddData) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    L2Filtration.jointRankMeasure (P.F (W.matrixInProof_44 x)) (P.F (W.matrixInProof_44 x')) = W.castGtNeSec (L2Filtration.jointRankMeasure (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.matrixEqUniv_3, W.matrixEqUniv_3, PosMoveAddData.castGtNeSec]
  exact P.evalIffEqMeasure (I := I ∪ I') (hI.elimConditionMonoFinite Finset.subset_union_left) (hI'.elimConditionMonoFinite Finset.subset_union_right)
    (c := fun c : W.s => c.1) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) Finset.univ

variable {W} in
private theorem actionEqY_2 (hW : PosMoveAddData.AtTopMeasureCondition W) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂ L2Filtration.jointRankMeasure (P.F ((W i).matrixInProof_44 x)) (P.F ((W i).matrixInProof_44 x'))) atTop
          (𝓝 (∫ z, f z ∂measureInProof_5 p q r)) := by
  have h2 : MemLp id 2 (L2Filtration.jointRankMeasure (P.F x) (P.F x')) := memLp_prod_iff.2 ⟨L2Filtration.memLpGtMeasure _ _, L2Filtration.memLpGtMeasure_2 _ _⟩
  have h0 : ∫ z, z ∂ L2Filtration.jointRankMeasure (P.F x) (P.F x') = 0 := by
    rw [← Prod.mk_zero_zero, ← (P.rep.addEqRange aevalIffImpMap P.model hx).1]
    nth_rw 2 [(P.rep.addEqRange aevalIffImpMap P.model hx).1]
    rw [← (P.rep.addEqRange aevalIffImpMap P.model hx').1, L2Filtration.measureIdentity_7 _ (P.F x'), L2Filtration.measureIdentity_6 (P.F x),
      ← integral_pair (L2Filtration.integrableGt_2 _ _) (L2Filtration.integrableGtMeasure_2 _ _)]
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ := hW.tendstoBound_15 _ h2 h0
  refine ⟨p, q, r, ?_, fun f C hf bound => ?_⟩
  · have sq₁ := (L2Filtration.memLpGtMeasure (P.F x) (P.F x')).integrable_sq
    have sq₂ := (L2Filtration.memLpGtMeasure_2 (P.F x) (P.F x')).integrable_sq
    have detEqUniv := (L2Filtration.integrableGtMeasure_4 (P.F x) (P.F x')).const_mul 2
    have expand : ∀ z : ℝ × ℝ, (z.1 - z.2) ^ 2 = z.1 ^ 2 - 2 * (z.1 * z.2) + z.2 ^ 2 := fun z => by ring
    have left : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 - 2 * (z.1 * z.2)) _ := sq₁.sub detEqUniv
    rw [L2Filtration.dist_sq_eq_integral_sq_sub]
    simp only [expand]
    rw [integral_add left sq₂, integral_sub sq₁ detEqUniv, integral_const_mul, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.matrixIdentity_835 _ hx hx', integralEqGaussianReal p q r hf] using lim f C hf bound

variable {P W 𝒰} {J : ColumnFunctional MixedAlphabetIndex} {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (hl : P.IsAdmissibleTendstoCondition W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : PosMoveAddData.AtTopMeasureCondition W)
include hl h𝒰 hW

private theorem IsAdmissibleTendstoCondition.evalEqZero {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (ϑ : ℝ) :
    J (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.actionEqY_2 hW hx hx'
  have bound : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    have h₁ := (le_abs_self z.1).trans (norm_fst_le z)
    have h₂ := (neg_le_abs z.2).trans (norm_snd_le z)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    nlinarith [neg_le_abs ϑ, abs_nonneg ϑ, norm_nonneg z]
  have integralIdentityCoeffIdentity := ((lim _ _ (by fun_prop) bound).mono_left h𝒰).const_add ϑ
  rw [maxIdentity_6 hd] at integralIdentityCoeffIdentity
  have valid : (FilteredColumnSystem.twoColumnTest x x' ϑ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration :=
    ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
  refine tendsto_nhds_unique ((hl _ valid).1.congr fun i => ?_) integralIdentityCoeffIdentity
  rw [(W i).matrixIdentity_351]
  exact P.rep.withLpIdentity aevalIffImpMap P.model ((W i).matrixInProof_402 hx) ((W i).matrixInProof_402 hx') ϑ

theorem IsAdmissibleTendstoCondition.uniformMordellCountSharpIffRoot : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration J Δ :=
  have lim : FilterTendstoIsAdmissibleLimData 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  { columnFunctionalAxioms := lim.bGt P.model.columnFunctionalAxioms
    primeDefectAxioms := lim.letIInProof P.model.primeDefectAxioms fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩
    unit := fun _ k q hq hs hs' => lim.eq hs' hs fun i =>
      P.model.unit _ k q hq ((W i).matrixIsAdmissible hs) ((W i).matrixIsAdmissible hs')
    scale := fun s _ hξ hs => lim.evalIff P.model s hξ hs
    convex := fun s hs => lim.convexOnGt P.model s hs
    pair := fun _ _ _ ϑ hx hx' hc => by
      rw [← P.rep.distEqValuationBound aevalIffImpMap P.model hx hx' hc]
      exact hl.evalEqZero h𝒰 hW hx hx' ϑ }
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {F : PartitionPath MixedAlphabetIndex → M.F} (r : RepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration J M F)
include r

private theorem IsAdmissibleTendstoCondition.tendstoGt_8 {ι : Type} [Fintype ι] (w : submoduleInProof_72 ℚ ({x : PartitionPath MixedAlphabetIndex // x.IsFinitelySupportedFiltration} × ℝ) ι) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := P.M) (w.eval (subInProof_62 PartitionPath.IsFinitelySupportedFiltration fun x => P.F ((W i).matrixInProof_44 x)))) 𝒰
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := M) (w.eval (subInProof_62 PartitionPath.IsFinitelySupportedFiltration F)))) := by
  refine r.tendstoGt_8 aevalIffImpMap (hl.uniformMordellCountSharpIffRoot h𝒰 hW) _ PartitionPath.IsFinitelySupportedFiltration (fun _ h => h) aevalIffImpMap.zero
    (fun _ => P.M) (fun _ => P.rep.mass) _ (fun i => by rw [(W i).matrixEqZero_19, P.rep.zero]) (fun s hs => ?_) w
  refine (hl s hs).1.congr fun i => ?_
  rw [← P.rep.deg _ ((W i).matrixIsAdmissible hs), diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt]
  rfl

private theorem IsAdmissibleTendstoCondition.distEqPow_6 {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ L2Filtration.jointRankMeasure (F x) (F x') = measureInProof_5 p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.actionEqY_2 hW hx hx'
  refine ⟨p, q, s, hd, leAntisymmContEq (l := 𝒰)
    (fun i => L2Filtration.jointRankMeasure (P.F ((W i).matrixInProof_44 x)) (P.F ((W i).matrixInProof_44 x'))) (fun a b => ?_) fun f hf bound => ?_⟩
  · simp only [L2Filtration.jointRankMeasure_Ici_prod_Ici]
    have word := hl.tendstoGt_8 h𝒰 hW r ((submoduleInProof_72.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [submoduleInProof_72.eval, subInProof_62] at word
    exact word
  · have matrixEqFinitePlace : ∀ z : ℝ × ℝ, |f z| ≤ 1 * (1 + ‖z‖) := fun z => by linarith [bound z, norm_nonneg z]
    exact (lim f 1 hf matrixEqFinitePlace).mono_left h𝒰

theorem IsAdmissibleTendstoCondition.distIdentity_11 {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, law⟩ := hl.distEqPow_6 h𝒰 hW r hx hx'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hd, L2Filtration.dist_sq_eq_integral_sq_sub, law, integralEqPow]
theorem IsAdmissibleTendstoCondition.subEqSubmoduleSystem (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) : ∃ p q r, ∀ a b,
    FiniteMassSubmoduleSystem.rank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateGaussianTail p q r a b := by
  obtain ⟨p, q, s, -, law⟩ := hl.distEqPow_6 h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => by rw [← realIdentity_2, ← law, L2Filtration.jointRankMeasure_Ici_prod_Ici]; rfl⟩
theorem IsAdmissibleTendstoCondition.inlMemInr : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := existsSubmoduleEval hS
  obtain ⟨w', rfl, hcovInProof⟩ := existsSubmoduleEval hT
  obtain ⟨v, hvImpl⟩ := w.subEqEval w'
  have step : ∀ i {A : Finset MixedAlphabetIndex} (x : PartitionPath MixedAlphabetIndex) (a : ℝ), x.IsFinitelySupportedFiltration → x.IsFiltrationOn A →
      (P.F ((W i).matrixInProof_44 x)).step a ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration P.F ((W i).cardLeMul A) :=
    fun i _ x a hx hA => ⟨_, a, (W i).matrixInProof_402 hx, (W i).matrixBiUnion hA, rfl⟩
  have lim := hl.tendstoGt_8 h𝒰 hW r v
  rw [hvImpl M.toSubmoduleSystem] at lim
  refine tendsto_nhds_unique (lim.congr fun i => ?_)
    ((hl.tendstoGt_8 h𝒰 hW r w).mul (hl.tendstoGt_8 h𝒰 hW r w'))
  rw [hvImpl P.M.toSubmoduleSystem]
  exact P.prod _ _ ((W i).disjointInProof_4 hd) _ _ (on _ _ _ (step i)) (hcovInProof _ _ _ (step i))

private theorem IsAdmissibleTendstoCondition.wIdentity {y x x' : PartitionPath MixedAlphabetIndex} (hy : y.IsFinitelySupportedFiltration) (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have double : ∀ {z : PartitionPath MixedAlphabetIndex}, z.IsFinitelySupportedFiltration → dist (F y) ((2 : ℝ≥0) • F z) = dist (P.F y) ((2 : ℝ≥0) • P.F z) :=
    fun hz => by
      rw [← r.evalIffEqScaleRoots aevalIffImpMap (hl.uniformMordellCountSharpIffRoot h𝒰 hW) hz two_ne_zero,
        ← P.rep.evalIffEqScaleRoots aevalIffImpMap P.model hz two_ne_zero]
      exact hl.distIdentity_11 h𝒰 hW r hy (aevalIffImpMap.scale hz (by norm_num))
  refine wIdentity_8 ?_ ?_
  · rw [double hx, h, distIdentity_175, hl.distIdentity_11 h𝒰 hW r hx hx']
  · rw [double hx', h, boxMidIdentityEq, distIdentity_175, hl.distIdentity_11 h𝒰 hW r hx hx', dist_comm]

theorem IsAdmissibleTendstoCondition.add (I I' : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.wIdentity h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨I, hx⟩ ⟨I', hx'⟩ (P.add I I' x x' hx hx' hd)
theorem IsAdmissibleTendstoCondition.lift (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) :
    F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (coordinatePartition I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | ne
  · rw [NNReal.coe_zero, hx.valuationEqZero, RadialMetricAction.valueEqZero_3, xIdentity]
  have top : (PartitionPath.F (coordinatePartition I)).IsFinitelySupportedFiltration := ⟨I, PartitionPath.zeroLeOneMove le_rfl⟩
  rw [← r.evalIffEqScaleRoots aevalIffImpMap (hl.uniformMordellCountSharpIffRoot h𝒰 hW) top ne]
  refine hl.wIdentity h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ (aevalIffImpMap.scale top (by positivity)) ⟨I, hx⟩ ?_
  rw [P.rep.evalIffEqScaleRoots aevalIffImpMap P.model top ne, P.lift ϱ I x hx]
theorem IsAdmissibleTendstoCondition.distIdentity_24 (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') :=
  (hl.distIdentity_11 h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).trans
    ((P.dist_lift ϱ I x x' hx hx').trans (hl.distIdentity_11 h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩).symm)
end RepresentedGaussianModel

end ArithmeticProofFramework

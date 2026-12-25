module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.MonotoneIdIInfCongr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

open RadialMetricAction
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
def L2Filtration.FilterDistCondition (𝒰 : Ultrafilter I) (x : ∀ i, L2Filtration (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε
namespace CompleteRankLattice.UltrafilterSubmoduleSystemProduct
variable (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N)
theorem iioGt_2 {x : ∀ i, L2Filtration (L i)} (h : L2Filtration.FilterDistCondition 𝒰 x) :
    IsL2Filtration fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := AemeasurableMeasurableFstTheory.intMeasurable U h
open Classical in
def mvPolynomialIffHyperfilter (x : ∀ i, L2Filtration (L i)) : L2Filtration N :=
  if h : L2Filtration.FilterDistCondition 𝒰 x then L2Filtration.ofIsL2Filtration (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.iioGt_2 h) else 0
variable {x y : ∀ i, L2Filtration (L i)}
theorem stepEqIio (h : L2Filtration.FilterDistCondition 𝒰 x) (a : ℝ) : (U.mvPolynomialIffHyperfilter x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [mvPolynomialIffHyperfilter, dite_eq_left h]
private theorem lamGtIsomorphic (h : L2Filtration.FilterDistCondition 𝒰 x) : AemeasurableMeasurableFstTheory.StepIciData U x (U.mvPolynomialIffHyperfilter x) := ⟨h, U.stepEqIio h⟩
private theorem limsupENNRealIdentity {z : L2Filtration N} (h : AemeasurableMeasurableFstTheory.StepIciData U x z) : L2Filtration.FilterDistCondition 𝒰 x ∧ U.mvPolynomialIffHyperfilter x = z := ⟨h.lamGt, (U.lamGtIsomorphic h.lamGt).isomorphicImpl h⟩
theorem limsupCongrMonoEq (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : U.mvPolynomialIffHyperfilter x = U.mvPolynomialIffHyperfilter y := by
  by_cases hx : L2Filtration.FilterDistCondition 𝒰 x
  · exact (U.limsupENNRealIdentity ((U.lamGtIsomorphic hx).congr h)).2.symm
  · have hy : ¬ L2Filtration.FilterDistCondition 𝒰 y := fun hy => hx (AemeasurableMeasurableFstTheory.FilterDistCondition.congr hy (h.mono fun _ e => e.symm))
    rw [mvPolynomialIffHyperfilter, mvPolynomialIffHyperfilter, dite_eq_right hx, dite_eq_right hy]
theorem tendstoGtLim (hx : L2Filtration.FilterDistCondition 𝒰 x) (hy : L2Filtration.FilterDistCondition 𝒰 y) :
    Tendsto (fun i => conePairing (x i) (y i)) 𝒰 (𝓝 (conePairing (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter y))) := (U.lamGtIsomorphic hx).tendstoGtLim (U.lamGtIsomorphic hy)
theorem tendstoGtDist (hx : L2Filtration.FilterDistCondition 𝒰 x) (hy : L2Filtration.FilterDistCondition 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter y))) := (U.lamGtIsomorphic hx).tendstoGtDist (U.lamGtIsomorphic hy)
theorem tendstoGtLam (hx : L2Filtration.FilterDistCondition 𝒰 x) : Tendsto (fun i => radius (x i)) 𝒰 (𝓝 (radius (U.mvPolynomialIffHyperfilter x))) :=
  (U.lamGtIsomorphic hx).tendstoGtLam
theorem tendstoGtLim_2 (hx : L2Filtration.FilterDistCondition 𝒰 x) : Tendsto (fun i => (x i).firstMoment) 𝒰 (𝓝 (U.mvPolynomialIffHyperfilter x).firstMoment) :=
  (U.lamGtIsomorphic hx).tendstoGtLim_2
theorem _root_.ArithmeticProofFramework.L2Filtration.FilterDistCondition.lowInt (A : ℝ≥0) (h : ∀ᶠ i in (𝒰 : Filter I), (x i).truncate A = x i) : L2Filtration.FilterDistCondition 𝒰 x :=
  fun _ hε => ⟨A, h.mono fun _ e => by rw [e, dist_self]; exact hε.le⟩
theorem _root_.ArithmeticProofFramework.L2Filtration.FilterDistCondition.rootFilter (h : ∀ ε > 0, ∃ y, L2Filtration.FilterDistCondition 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    L2Filtration.FilterDistCondition 𝒰 x := AemeasurableMeasurableFstTheory.FilterDistCondition.rootFilter h
theorem _root_.ArithmeticProofFramework.L2Filtration.FilterDistCondition.valuationToNNRealCoe {L' : I → Type u} [∀ i, CompleteRankLattice (L' i)] {x' : ∀ i, L2Filtration (L' i)} (hx : L2Filtration.FilterDistCondition 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).rankMeasure = (x i).rankMeasure) : L2Filtration.FilterDistCondition 𝒰 x' := AemeasurableMeasurableFstTheory.FilterDistCondition.valuationToNNRealCoe hx h
theorem _root_.ArithmeticProofFramework.L2Filtration.FilterDistCondition.boxLimIdentity {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).rankMeasure = μ) :
    L2Filtration.FilterDistCondition 𝒰 x := AemeasurableMeasurableFstTheory.FilterDistCondition.boxLimIdentity h
theorem limIdentity (hx : L2Filtration.FilterDistCondition 𝒰 x) (hy : L2Filtration.FilterDistCondition 𝒰 y) :
    L2Filtration.FilterDistCondition 𝒰 (fun i => x i ⊞₂ y i) ∧ U.mvPolynomialIffHyperfilter (fun i => x i ⊞₂ y i) = U.mvPolynomialIffHyperfilter x ⊞₂ U.mvPolynomialIffHyperfilter y :=
  U.limsupENNRealIdentity ((U.lamGtIsomorphic hx).box (U.lamGtIsomorphic hy))
theorem limIdentity_2 (hx : L2Filtration.FilterDistCondition 𝒰 x) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    L2Filtration.FilterDistCondition 𝒰 (fun i => t i • x i) ∧ U.mvPolynomialIffHyperfilter (fun i => t i • x i) = τ • U.mvPolynomialIffHyperfilter x := U.limsupENNRealIdentity ((U.lamGtIsomorphic hx).smul ht)
theorem natAbsIdentity_18 (hx : L2Filtration.FilterDistCondition 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    L2Filtration.FilterDistCondition 𝒰 (fun i => (x i).shift (c i)) ∧
      U.mvPolynomialIffHyperfilter (fun i => (x i).shift (c i)) = (U.mvPolynomialIffHyperfilter x).shift γ := U.limsupENNRealIdentity ((U.lamGtIsomorphic hx).natAbsInProof hc)
theorem clsIdentity_3 (S : ∀ i, L i) :
    L2Filtration.FilterDistCondition 𝒰 (fun i => L2Filtration.ofLatticeElement (S i)) ∧ U.mvPolynomialIffHyperfilter (fun i => L2Filtration.ofLatticeElement (S i)) = L2Filtration.ofLatticeElement (U.cls S) :=
  U.limsupENNRealIdentity (.adjoinEqTop U S)
theorem constIdentity_4 (c : ℝ) : L2Filtration.FilterDistCondition 𝒰 (fun i => (L2Filtration.const c : L2Filtration (L i))) ∧
    U.mvPolynomialIffHyperfilter (fun _ => L2Filtration.const c) = L2Filtration.const c := U.limsupENNRealIdentity (.const U c)
theorem limIdentity_7 (hx : L2Filtration.FilterDistCondition 𝒰 x) (A : ℝ≥0) : U.mvPolynomialIffHyperfilter (fun i => (x i).truncate A) = (U.mvPolynomialIffHyperfilter x).truncate A :=
  (U.limsupENNRealIdentity ((U.lamGtIsomorphic hx).inlConditionLeDist A)).2
theorem clsGt {L' : I → Type u} [∀ i, CompleteRankLattice (L' i)] {N' : Type u} [CompleteRankLattice N'] (U' : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (hvImpl : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : L2Filtration.FilterDistCondition 𝒰 x) : L2Filtration.mapRankPreserving F hV hT (U.mvPolynomialIffHyperfilter x) = U'.mvPolynomialIffHyperfilter fun i => L2Filtration.mapRankPreserving (f i) (hvImpl i) (ht i) (x i) :=
  (U'.limsupENNRealIdentity ((U.lamGtIsomorphic hx).isometryOfDistEq U' f hvImpl ht F hV hT hF)).2.symm
theorem limFilterGt {L₀ : Type*} [CompleteRankLattice L₀] (f : ∀ i, L₀ →o L i) (hvImpl : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : L2Filtration L₀) :
    L2Filtration.mapRankPreserving F hV hT z = U.mvPolynomialIffHyperfilter fun i => L2Filtration.mapRankPreserving (f i) (hvImpl i) (ht i) z :=
  (U.limsupENNRealIdentity (.keyMvPolynomial f hvImpl ht F hV hT hF z)).2.symm
theorem filterEqLim (C : ℝ) (_h : ∀ i, totalRank (L i) ≤ C) : ∃ lim : (∀ i, L2Filtration (L i)) → L2Filtration N,
    ∀ x y, (∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε ∧ dist (y i) ((y i).truncate A) ≤ ε) →
      conePairing (lim x) (lim y) = ultralimit 𝒰 (fun i => conePairing (x i) (y i)) ∧ lim (fun i => x i ⊞₂ y i) = lim x ⊞₂ lim y ∧
      ∀ a, (lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨U.mvPolynomialIffHyperfilter, fun x y h => ?_⟩
  have hx : L2Filtration.FilterDistCondition 𝒰 x := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.1
  have hy : L2Filtration.FilterDistCondition 𝒰 y := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.2
  exact ⟨(subEqZeroAbsNonposIffGt (U.tendstoGtLim hx hy)).symm, (U.limIdentity hx hy).2, U.stepEqIio hx⟩
end CompleteRankLattice.UltrafilterSubmoduleSystemProduct

end ArithmeticProofFramework

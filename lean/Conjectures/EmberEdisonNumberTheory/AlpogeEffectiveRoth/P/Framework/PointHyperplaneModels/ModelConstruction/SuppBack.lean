module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.StarEqLogb
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.SmulNeg
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.OnePointZMod
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.ExistsEqv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 ZeroNeOneOnePointTheory DescentIsClosedRangeTheory

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
namespace SpectralRepresentation
open PointHyperplaneModel
variable [IsAlgClosed K] (hM : M.mass = 1) {X : PointHyperplaneModel a} (B : SpectralRepresentation X)
include hM
private theorem starEqConst (l : ℝ≥0) (s) : X.star l (onePointEmbedding p s) =
    (2 : ℝ≥0) • (B.ofWeight ((BoundedWeight.const l).logbPrimeSmul.add (BoundedWeight.const l).smulLogbPrime)).pointFiltration s := by
  rw [starIdentity_9 hM, ← (B.constEqv l).star hM, B.starEqSmul hM, B.smulEqSetoid]
theorem toLinearMapMembership {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {a : Action (eventuallyFixingGL p) M}
    {b : Action (eventuallyFixingGL p) N} (hN : N.mass = 1) {X : PointHyperplaneModel a} {X' : PointHyperplaneModel b} (B : SpectralRepresentation X) (B' : SpectralRepresentation X')
    (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.pointFiltration s, X'.pointFiltration s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (onePointEmbedding p s), X'.star l (onePointEmbedding p s)) ∈ 𝒦) (γ s) :
    ((B.ofWeight γ).pointFiltration s, (B'.ofWeight γ).pointFiltration s) ∈ 𝒦 := by
  have := B.fin
  have := B'.fin
  replace hs : ∀ (c : ℝ≥0) {x : M.F} {y : N.F}, (x, y) ∈ 𝒦 → (c • x, c • y) ∈ 𝒦 := fun c _ _ h => hs c _ h
  replace hb : ∀ {x x' : M.F} {y y' : N.F}, (x, y) ∈ 𝒦 → (x', y') ∈ 𝒦 → (x ⊞₂ x', y ⊞₂ y') ∈ 𝒦 :=
    fun h h' => by simpa only using hb _ h _ h'
  have mulMemOfReal : ∀ {x : M.F} {y : N.F}, ((2 : ℝ≥0) • x, (2 : ℝ≥0) • y) ∈ 𝒦 → (x, y) ∈ 𝒦 := fun h => by
    simpa [← mul_smul] using hs 2⁻¹ h
  have mem : ∀ {x x' : M.F} {y y' : N.F}, x = x' → y = y' → (x', y') ∈ 𝒦 → (x, y) ∈ 𝒦 := fun e e' h => e ▸ e' ▸ h
  have supp : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
    (Measure.add_apply ..).trans (add_eq_zero.2 ⟨B.supp, B'.supp⟩)
  have all := smulNeg (B.m + B'.m) supp
    (fun γ γ' => ∀ s t, s ≠ t → (B.onePointZMod_31 γ γ' s t, B'.onePointZMod_31 γ γ' s t) ∈ 𝒦)
    (fun γ γ' δ δ' e h s t hst => mem (B.powEqZeroIffTwoNeZeroEq hst e).symm (B'.powEqZeroIffTwoNeZeroEq hst e).symm (h s t hst))
    (fun γ γ' δ δ' h h' s t hst =>
      mem (B.setoidIdentitySetoidEq hst ..) (B'.setoidIdentitySetoidEq hst ..) (hb (h s t hst) (h' s t hst)))
    (fun c γ γ' h s t hst => mem (B.smulIdentity_4 ..) (B'.smulIdentity_4 ..) (hs c (h s t hst)))
    (fun γ γ' h s t hst => mem (B.smulBoxIdentityEq ..) (B'.smulBoxIdentityEq ..) (h t s hst.symm))
    (fun γ γ' h s _ _ => mem (B.constEqSetoid ..) (B'.constEqSetoid ..) (mulMemOfReal ?_)) (fun γ γ' h s t hst => ?_)
    (fun s t _ => mem ((B.constEqSetoid ..).trans (B.one.setoidInProof s)) ((B'.constEqSetoid ..).trans (B'.one.setoidInProof s)) (hl s))
    (fun l _ s t _ => mem (B.constEqSetoid ..) (B'.constEqSetoid ..)
      (mulMemOfReal (mem (B.starEqConst hM l s).symm (B'.starEqConst hN l s).symm (hf l s)))) γ (.const 0)
  · obtain ⟨t, -, hst, -⟩ := sDistinct_2 s
    exact mem (B.constEqSetoid ..).symm (B'.constEqSetoid ..).symm (all s t hst)
  · obtain ⟨t, u, h₁, h₂, h₃⟩ := sDistinct_2 s
    exact mem (B.logbPrimeIdentity_6 h₁ h₂ h₃ ..).symm (B'.logbPrimeIdentity_6 h₁ h₂ h₃ ..).symm
      (hb (h s t h₁) (h s u h₂))
  · refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨δ, δ', hδ, isOpenMemTarget⟩ := h (ε ^ 2) (by positivity)
    exact ⟨_, hδ s t hst, max_lt_iff.2 ⟨B.distStrictBound_2 hst supp (Measure.le_add_right le_rfl) hε isOpenMemTarget,
      B'.distStrictBound_2 hst supp (Measure.le_add_left le_rfl) hε isOpenMemTarget⟩⟩
theorem coneImpl (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.pointFiltration s ∈ 𝒦) (hf : ∀ l s, X.star l (onePointEmbedding p s) ∈ 𝒦) (γ s) :
    (B.ofWeight γ).pointFiltration s ∈ 𝒦 :=
  B.toLinearMapMembership hM hM B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x => hs c x.1)
    (fun x hx y hy => hb x.1 hx y.1 hy) hl hf γ s
private theorem matrixNonneg_45 {u : M.F} (h : ∀ s, 0 ≤ conePairing (X.pointFiltration s) u) (γ s) : 0 ≤ conePairing ((B.ofWeight γ).pointFiltration s) u := by
  refine B.coneImpl hM {z | 0 ≤ conePairing z u} (matrixBound_55 u).1 (matrixMembership_16 u) (matrixMembership_19 u) h (fun l s => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (matrixBound_6 p _ _ _ u)
  exact matrixMembership_16 u l _ (h _)
theorem matrixIdentity_400 (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, IsNonzeroFinitelySupported p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 → L2Filtration.PairingsCancelAt (X.F d) (X.H φ) S) (γ d φ)
    (hφ : IsNonzeroFinitelySupported p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    conePairing (L2Filtration.ofLatticeElement S) ((B.ofWeight γ).F d) = 0 ∧ conePairing (L2Filtration.ofLatticeElement S) ((B.ofWeight γ).H φ) = 0 := by
  obtain ⟨g, hg, hg'⟩ := finsuppLapplyIdentity_10 hφ hd
  obtain ⟨N, hN⟩ := atTopIdentity g (hg' ▸ hn)
  have move : ∀ g z, conePairing z (a.smul g⁻¹ (L2Filtration.ofLatticeElement S)) = conePairing (L2Filtration.ofLatticeElement S) (a.smul g z) := fun g z => by
    rw [← matrixIdentity_145 (a := a) g, ← Action.mulIdentity_47, mul_inv_cancel, Action.xIdentity_9, matrixIdentity]
  have setoidMembership : ∀ l > N, ∀ s, 0 ≤ conePairing (a.smul (subgroupZMod_5 p 1 l) ((B.ofWeight γ).pointFiltration s)) (a.smul g⁻¹ (L2Filtration.ofLatticeElement S)) := by
    intro l hl s
    rw [move, ← Action.mulIdentity_47, ← move]
    refine B.matrixNonneg_45 hM (fun s => ?_) γ s
    rw [move, matrixEqZero_12 X _ fun s t hst => h _ _ ((linearMapZeroApply t).toLinearMapOnePoint _) (hN l hl t) ?_]
    rw [toLinearMapOnePoint, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact iffSubgroupZModAtTop.not.2 hst.symm
  obtain ⟨h₁, h₂⟩ := limTendstoMem (B.ofWeight γ) (matrixBound_55 _).1 (matrixMembership_16 _) (matrixMembership_19 _) N setoidMembership
  rw [Set.mem_ofPred_eq, move, (B.ofWeight γ).smul_F _ _ (valueNeZero_3 0), hg, (B.ofWeight γ).F_smul _ _ (inv_ne_zero hd)] at h₁
  rw [Set.mem_ofPred_eq, move, (B.ofWeight γ).smul_H _ _ (eventuallyGtAtTopMono 0), show _ ∘ₗ _ = φ from hg'] at h₂
  have := ((B.ofWeight γ).valueEqZero_32 hφ hd).matrixNonpos (L2Filtration.ofLatticeElement S)
  constructor <;> linarith
theorem comapBound (S : M.Sub Unit) (h : ∀ d φ, IsNonzeroFinitelySupported p φ → φ d ≠ 0 → L2Filtration.PairingsCancelAt (X.F d) (X.H φ) S) (γ d φ)
    (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) :
    conePairing (L2Filtration.ofLatticeElement S) ((B.ofWeight γ).F d) = 0 ∧ conePairing (L2Filtration.ofLatticeElement S) ((B.ofWeight γ).H φ) = 0 :=
  B.matrixIdentity_400 hM 0 S (fun d φ h₁ _ h₂ => h d φ h₁ h₂) γ d φ hφ (by simp) hd
end SpectralRepresentation
theorem SpectralRepresentation.sizeBound [IsAlgClosed K] (hM : M.mass = 1) (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a)
    (B : SpectralRepresentation (X.topNullCondition i)) : Nonempty (SpectralRepresentation X) := by
  have setoidMembership := B.coneImpl ((subAppEq_2 i.valueNonnegPolynomialLe.toLaxHom).trans hM) _ (isClosedRange i) (rangeMembership_5 i)
    (rangeMembership_7 i) (fun s => ⟨_, (PointHyperplaneModel.setoidIdentity_5 i X s).symm⟩) fun l s => ⟨_, (PointHyperplaneModel.starIdentity_17 hM i X l _).symm⟩
  choose Z hZImpl using fun γ => existsEqv i (setoidMembership γ)
  have hf : ∀ γ, i.linearMapIff ((Z γ).f 0) = (B.ofWeight γ).f 0 := fun γ => (hZImpl γ).1
  have hh : ∀ γ, i.linearMapIff ((Z γ).h 0) = (B.ofWeight γ).h 0 := fun γ => (hZImpl γ).2
  have back : ∀ γ, (B.ofWeight γ).Eqv ((Z γ).topNullCondition i) := fun γ => ⟨(hf γ).symm, (hh γ).symm⟩
  have box : ∀ x y, i.linearMapIff (x ⊞₂ y) = i.linearMapIff x ⊞₂ i.linearMapIff y := coneIdentity _ _
  have smul : ∀ (c : ℝ≥0) x, i.linearMapIff (c • x) = c • i.linearMapIff x := coneIdentity_2 _ _
  have inj := injectiveInProof_59 i
  refine ⟨⟨B.m, B.fin, B.supp, Z, fun γ γ' bsInProof_2 e => ?_, fun c γ γ' e => ?_, fun γ γ' => ?_,
    ⟨inj ((hf _).trans B.one.1), inj ((hh _).trans B.one.2)⟩, fun I γ e => ?_⟩⟩
  · obtain ⟨h₀, h₁, h₂⟩ := B.add γ γ' bsInProof_2 e
    exact ⟨(PointHyperplaneModel.iffSetoidMatrix i).1 (h₀.congr (back γ) (back γ')), inj (by rw [box, hf, hf, hf, h₁]),
      inj (by rw [box, hh, hh, hh, h₂])⟩
  · obtain ⟨h₁, h₂⟩ := B.smul c γ γ' e
    exact ⟨inj ((hf _).trans (h₁.trans (by rw [PointHyperplaneModel.f, PointHyperplaneModel.nullConditionEq, PointHyperplaneModel.f, PointHyperplaneModel.nullConditionEq, smul, hf]))),
      inj ((hh _).trans (h₂.trans (by rw [PointHyperplaneModel.h, PointHyperplaneModel.smulEqEq, PointHyperplaneModel.h, PointHyperplaneModel.smulEqEq, smul, hh])))⟩
  · rw [← B.pairing_ofWeight_eq_integral, PointHyperplaneModel.pairing, PointHyperplaneModel.pairing, ← hf, ← hf]
    exact (matrixIdentity_20 _ _ _ _).symm
  · exact (PointHyperplaneModel.iffSetoidIffSetoidIdentity hM i).1
      ((B.isStarExtremal_indicator I γ e).congr ((subAppEq_2 i.valueNonnegPolynomialLe.toLaxHom).trans hM) (back γ))

end ArithmeticProofFramework.ResidueGeometry

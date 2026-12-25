module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.MeasurableSetEqIoc
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.ArithmeticAction
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.MIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ExistsTopComapBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable (p : ℕ) [Fact p.Prime]

abbrev PrimeFieldClosure : Type := AlgebraicClosure (ZMod p)
def IsBoundedWeight (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)
def logMeasure : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ => ENNReal.ofReal μ⁻¹
def fibZMod {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  frobeniusLimit p (N.map (onePointEmbedding p)) (fun v => z (Function.invFun (onePointEmbedding p) v)) (onePointEmbedding p s)
def IsSupportedBelow (i : ℕ) (d : FpSpace p) : Prop := d.support ⊆ Finset.range i
def FinsuppSingleCondition_2 (i : ℕ) (φ : FpDual p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0
def onePointZMod_9 (d d' : FpSpace p) : OnePoint (ZMod p) → FpSpace p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

structure WeightedProjectiveModel (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) where
  M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)
  mass : M₀.mass = 1
  a : Action (eventuallyFixingGL p) M₀
  X : PointHyperplaneModel a
  B : SpectralRepresentation X
  φ : M₀.toSubmoduleSystem.Hom M.toSubmoduleSystem
  rank_app : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) (φ.app ι S) = FiniteMassSubmoduleSystem.rank S

variable {p} {M M' : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}
structure ConeClosedIsClosedConeData (𝒦 : Set M.F) : Prop where
  cone : SmulBoxSpanDisjointUnionRightData 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → fibZMod p N z s ∈ 𝒦
structure SmulBoxClosedConeData (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (fibZMod p N z s, fibZMod p N z' s) ∈ 𝒦
set_option linter.unusedVariables false in
theorem matrixBound_58 (hM : M.mass = 1) (u : M.F) : ConeClosedIsClosedConeData {x | 0 ≤ conePairing u x} where
  cone := (matrixBound_29 u).1
  closed := (matrixBound_29 u).2
  fib N z s hz := by
    refine le_trans ?_ ((matrixBound_6 p _ _ _ u).trans_eq (matrixIdentity _ _))
    refine Finset.sum_nonneg fun v hvImpl => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
    rw [Function.leftInverse_invFun (onePointEmbedding p).injective, matrixIdentity]
    exact hz w hw
set_option linter.unusedVariables false in
theorem coneSmul (hM : M.mass = 1) {n n' : M.F} (h : L2Filtration.IsOpposite n n') : ConeClosedIsClosedConeData {x | L2Filtration.PairingsCancelOnSteps n n' x} where
  cone := ⟨(h.sEqStep _).2 (evalIff_2 n n'), fun c x hx => (h.sEqStep _).2 (IdealIndRenameBindData.smul ((h.sEqStep x).1 hx) c),
    fun x hx y hy => (h.sEqStep _).2 (IdealIndRenameBindData.box h ((h.sEqStep x).1 hx) ((h.sEqStep y).1 hy))⟩
  closed := (smulStepCondition_2 h).closed
  fib N z s hz := onePointLab p _ _ _ h fun v hvImpl => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
    rw [Function.leftInverse_invFun (onePointEmbedding p).injective]
    exact hz w hw
private theorem ConeClosedIsClosedConeData.computableGt {𝒦 : Set M.F} (h : ConeClosedIsClosedConeData 𝒦) : SmulBoxClosedConeData {x : M.F × M'.F | x.1 ∈ 𝒦} :=
  ⟨h.cone.zero, fun c x _ => h.cone.smul c x, fun _ _ _ _ hx hy => h.cone.box _ hx _ hy,
    h.closed.preimage continuous_fst, fun N z _ s => h.fib N z s⟩
private theorem SmulBoxClosedConeData.closedSmul_2 {𝒦 : Set (M.F × M'.F)} (h : SmulBoxClosedConeData 𝒦) : ClosedIsClosedSmulMemSpanPairData p 𝒦 :=
  ⟨h.closed, fun c x => h.smul c x.1 x.2, fun _ hx _ hy => h.box _ _ _ _ hx hy,
    fun z z' s hz => h.fib Finset.univ z z' s fun v _ => hz v⟩

section flatInProof_16
set_option linter.unusedSectionVars false
theorem IsBoundedWeight.const (c : ℝ≥0) : IsBoundedWeight p fun _ => c := BoundedWeight.measurableGtBddAbove c
theorem IsBoundedWeight.add {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') : IsBoundedWeight p (γ + γ') :=
  BoundedWeight.measurableBddAbove_2 ⟨γ, h⟩ ⟨γ', h'⟩
theorem IsBoundedWeight.mul {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') : IsBoundedWeight p (γ * γ') := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  refine ⟨h.1.mul h'.1, C * C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
theorem IsBoundedWeight.smul {γ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (c : ℝ≥0) : IsBoundedWeight p (c • γ) := BoundedWeight.measurableBddAbove c ⟨γ, h⟩
omit [Fact p.Prime] in
private theorem IsBoundedWeight.lamInProof_2 {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : Measurable γ') (le : ∀ μ, γ' μ ≤ γ μ) :
    IsBoundedWeight p γ' := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h', C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (le μ).trans (hC ⟨μ, hμ, rfl⟩)
theorem IsBoundedWeight.intermediateFieldGt {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : Measurable γ') : IsBoundedWeight p (γ - γ') :=
  h.lamInProof_2 (h.1.sub h') fun _ => tsub_le_self
theorem IsBoundedWeight.min {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : Measurable γ') : IsBoundedWeight p (γ ⊓ γ') :=
  h.lamInProof_2 (h.1.inf h') fun _ => inf_le_left
theorem IsBoundedWeight.indicatorInProof {γ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    IsBoundedWeight p (I.indicator γ) := h.lamInProof_2 (h.1.indicator hI) (Set.indicator_le_self I γ)
theorem IsBoundedWeight.idImpl : IsBoundedWeight p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le
private def IsBoundedWeight.coneInProof_30 {γ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) : BoundedWeight (p := p) := ⟨γ, h⟩
end flatInProof_16

namespace WeightedProjectiveModel
variable (B : WeightedProjectiveModel p M)
open Classical in
def F (γ : ℝ → ℝ≥0) (d : FpSpace p) : M.F :=
  if h : IsBoundedWeight p γ then FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight ⟨γ, h⟩).F d) else 0
open Classical in
def H (γ : ℝ → ℝ≥0) (φ : FpDual p) : M.F :=
  if h : IsBoundedWeight p γ then FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight ⟨γ, h⟩).H φ) else 0
def m : Measure ℝ := B.B.m
instance : IsFiniteMeasure B.m := B.B.fin
theorem icoEqZero : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp
include B in
theorem matrixEqRange : M.mass = 1 := by
  rw [← B.mass, FiniteMassSubmoduleSystem.mass, FiniteMassSubmoduleSystem.mass, ← B.rank_app Unit ⊤]
  exact congrArg FiniteMassSubmoduleSystem.rank (B.φ.app Unit).map_top'.symm
private theorem diteEqLeftConstEq_2 {γ} (hγ : IsBoundedWeight p γ) (d) :
    B.F γ d = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight hγ.coneInProof_30).F d) := dite_eq_left hγ
private theorem diteEqLeftConstEq {γ} (hγ : IsBoundedWeight p γ) (φ) :
    B.H γ φ = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight hγ.coneInProof_30).H φ) := dite_eq_left hγ
theorem allIdentity {d} (hd : d ≠ 0) : B.F 1 d = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) (B.X.F d) :=
  (B.diteEqLeftConstEq_2 (IsBoundedWeight.const 1) d).trans (congrArg _ (B.B.one.F hd))
theorem rangeIdentity_17 {φ} (hφ : IsNonzeroFinitelySupported p φ) : B.H 1 φ = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) (B.X.H φ) :=
  (B.diteEqLeftConstEq (IsBoundedWeight.const 1) φ).trans (congrArg _ (B.B.one.H hφ))
variable {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
include hγ
theorem smulEqSmulEq {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [B.diteEqLeftConstEq_2 hγ, B.diteEqLeftConstEq_2 hγ, PointHyperplaneModel.F_smul _ c d hc]
theorem smulEq (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [B.diteEqLeftConstEq_2 (hγ.smul c), B.diteEqLeftConstEq_2 hγ, (B.B.smul c hγ.coneInProof_30 (hγ.smul c).coneInProof_30 fun _ => rfl).F hd,
    PointHyperplaneModel.nullConditionEq, coneIdentity_2]
theorem smulTopEq (c : ℝ≥0) {φ} (hφ : IsNonzeroFinitelySupported p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [B.diteEqLeftConstEq (hγ.smul c), B.diteEqLeftConstEq hγ, (B.B.smul c hγ.coneInProof_30 (hγ.smul c).coneInProof_30 fun _ => rfl).H hφ,
    PointHyperplaneModel.smulEqEq, coneIdentity_2]
theorem topInProof {d φ} (hφ : IsNonzeroFinitelySupported p φ) (h : φ d ≠ 0) : L2Filtration.IsOpposite (B.F γ d) (B.H γ φ) := by
  rw [B.diteEqLeftConstEq_2 hγ, B.diteEqLeftConstEq hγ, coneInProof_5]
  exact PointHyperplaneModel.valueEqZero_32 _ hφ h
theorem addIdentity_9 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  simp only [B.diteEqLeftConstEq_2 hγ, ← coneIdentity, PointHyperplaneModel.addIdentity_303 _ h]
include hγ'
theorem addIdentity_13 {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [B.diteEqLeftConstEq_2 (hγ.add hγ'), B.diteEqLeftConstEq_2 hγ, B.diteEqLeftConstEq_2 hγ', ← coneIdentity,
    (B.B.add hγ.coneInProof_30 hγ'.coneInProof_30 (hγ.add hγ').coneInProof_30 fun _ => rfl).F hd]
theorem addIdentity_121 {φ} (hφ : IsNonzeroFinitelySupported p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [B.diteEqLeftConstEq (hγ.add hγ'), B.diteEqLeftConstEq hγ, B.diteEqLeftConstEq hγ', ← coneIdentity,
    (B.B.add hγ.coneInProof_30 hγ'.coneInProof_30 (hγ.add hγ').coneInProof_30 fun _ => rfl).H hφ]
theorem matrixEqIntegral {d} (hd : d ≠ 0) : conePairing (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.diteEqLeftConstEq_2 hγ, B.diteEqLeftConstEq_2 hγ', matrixIdentity_20, (B.B.topBoxCondition _ _).matrixEqIntegral hd, B.B.pairing_ofWeight_eq_integral]
  rfl
theorem matrixEqZero_7 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : conePairing (B.F γ d) (B.F γ' d') = 0 := by
  rw [B.diteEqLeftConstEq_2 hγ, B.diteEqLeftConstEq_2 hγ', matrixIdentity_20, (B.B.topBoxCondition _ _).matrixEqZero_26 h]
theorem matrixEqIntegral_2 {d φ} (hφ : IsNonzeroFinitelySupported p φ) (h : φ d ≠ 0) :
    conePairing (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  rw [B.diteEqLeftConstEq_2 hγ, B.diteEqLeftConstEq hγ', matrixIdentity_20, (B.B.topBoxCondition _ _).matrixEqIntegral_2 hφ hd, ite_eq_right h, B.B.pairing_ofWeight_eq_integral]
  rfl
theorem matrixEqZero_13 {d φ} (hφ : IsNonzeroFinitelySupported p φ) (hd : d ≠ 0) (h : φ d = 0) : conePairing (B.F γ d) (B.H γ' φ) = 0 := by
  rw [B.diteEqLeftConstEq_2 hγ, B.diteEqLeftConstEq hγ', matrixIdentity_20, (B.B.topBoxCondition _ _).matrixEqIntegral_2 hφ hd, ite_eq_left h]
theorem matrixEqIntegral_3 {φ} (hφ : IsNonzeroFinitelySupported p φ) : conePairing (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.diteEqLeftConstEq hγ, B.diteEqLeftConstEq hγ', matrixIdentity_20, (B.B.topBoxCondition _ _).matrixEqIntegral_3 hφ, B.B.pairing_ofWeight_eq_integral]
  rfl
theorem matrixEqZero_48 {φ φ'} (hφ : IsNonzeroFinitelySupported p φ) (hφ' : IsNonzeroFinitelySupported p φ') (h : LinearIndependent (ZMod p) ![φ, φ']) :
    conePairing (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [B.diteEqLeftConstEq hγ, B.diteEqLeftConstEq hγ', matrixIdentity_20, (B.B.topBoxCondition _ _).matrixEqZero_29 hφ hφ' h]
theorem monoIcoEq (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [B.diteEqLeftConstEq_2 hγ, B.diteEqLeftConstEq_2 hγ', (B.B.eqvInProof_24 (γ := hγ.coneInProof_30) (γ' := hγ'.coneInProof_30) h).F hd]
omit hγ hγ'
theorem flatIdentity {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → FpSpace p) (φ : σ → FpDual p)
    (hφ : ∀ α, IsNonzeroFinitelySupported p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) : ∃ 𝒦 : Set M.F, SmulBoxMatrixInfixlData 𝒦 ∧
      (∀ γ α, IsBoundedWeight p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, IsBoundedWeight p γ → ∀ x ∈ 𝒦, L2Filtration.PairingsCancelOnSteps (B.F γ (d α)) (B.H γ (φ α)) x := by
  have hd : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : L2Filtration.TopComapBoundConstData (fun q : BoundedWeight (p := p) × σ => B.F q.1.1 (d q.2)) fun q => B.H q.1.1 (φ q.2) := by
    refine ⟨fun q => B.topInProof q.1.2 (hφ _) (hd _), fun ⟨γ, α⟩ ⟨γ', β⟩ => ?_⟩
    simp only [B.diteEqLeftConstEq_2 γ.2, B.diteEqLeftConstEq_2 γ'.2, B.diteEqLeftConstEq γ.2, B.diteEqLeftConstEq γ'.2, coneInProof_4]
    refine ⟨(B.B.topBoxCondition _ _).impTopSmulEq (hφ α) (hd α) (fun h0 => hd β (by rw [h0, map_zero])) ?_,
      (B.B.topBoxCondition _ _).impTopLeftNeZeroOfSmul (hφ α) (hd α) (hφ β) ?_⟩
    all_goals obtain rfl | hNeInProof := eq_or_ne α β
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, hNeInProof])
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, hNeInProof.symm])
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.existsTopComapBound
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩
private def pull (B' : WeightedProjectiveModel p M') (𝒦 : Set (M.F × M'.F)) (g : eventuallyFixingGL p) : Set (B.M₀.F × B'.M₀.F) :=
  {x | (FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) (B.a.smul 1 x.1), FiniteMassSubmoduleSystem.mapFiltration B'.φ (B'.rank_app Unit) (B'.a.smul g x.2)) ∈ 𝒦}
private theorem pullInProof_21 (B' : WeightedProjectiveModel p M') {𝒦 : Set (M.F × M'.F)} (spanInProof_19 : SmulBoxClosedConeData 𝒦) (g : eventuallyFixingGL p) :
    ClosedIsClosedSmulMemSpanPairData p (B.pull B' 𝒦 g) := (spanInProof_19.closedSmul_2.comapSubmodule B.φ (B.rank_app Unit) B'.φ (B'.rank_app Unit)).arithmeticActionImpl 1 g
private theorem pullIff_6 (B' : WeightedProjectiveModel p M') {𝒦 : Set (M.F × M'.F)} (g : eventuallyFixingGL p) {γ} (hγ : IsBoundedWeight p γ) {d}
    (hd : d ≠ 0) : ((B.B.ofWeight hγ.coneInProof_30).F d, (B'.B.ofWeight hγ.coneInProof_30).F d) ∈ B.pull B' 𝒦 g ↔
      (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, Action.xIdentity_9, PointHyperplaneModel.smul_F _ g d hd, diteEqLeftConstEq_2 _ hγ]
private theorem pullIff_5 (B' : WeightedProjectiveModel p M') {𝒦 : Set (M.F × M'.F)} (g : eventuallyFixingGL p) {γ} (hγ : IsBoundedWeight p γ) {φ}
    (hφ : IsNonzeroFinitelySupported p φ) : ((B.B.ofWeight hγ.coneInProof_30).H φ, (B'.B.ofWeight hγ.coneInProof_30).H φ) ∈ B.pull B' 𝒦 g ↔
      (B.H γ φ, B'.H γ (toLinearMapOnePoint g φ)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, Action.xIdentity_9, PointHyperplaneModel.smul_H _ g φ hφ, diteEqLeftConstEq _ hγ]
private theorem pullMembership_2 (B' : WeightedProjectiveModel p M') {𝒦 : Set (M.F × M'.F)} (g : eventuallyFixingGL p) {d} (hd : d ≠ 0)
    (h : (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦) : (B.X.F d, B'.X.F d) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.F hd, ← B'.B.one.F hd]
  exact (B.pullIff_6 B' g (IsBoundedWeight.const 1) hd).2 h
private theorem pullMembership_4 (B' : WeightedProjectiveModel p M') {𝒦 : Set (M.F × M'.F)} (g : eventuallyFixingGL p) {φ} (hφ : IsNonzeroFinitelySupported p φ)
    (h : (B.H 1 φ, B'.H 1 (toLinearMapOnePoint g φ)) ∈ 𝒦) : (B.X.H φ, B'.X.H φ) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.H hφ, ← B'.B.one.H hφ]
  exact (B.pullIff_5 B' g (IsBoundedWeight.const 1) hφ).2 h
private theorem coneInProof_28 (B' : WeightedProjectiveModel p M') {𝒦 : Set (M.F × M'.F)} (spanInProof_19 : SmulBoxClosedConeData 𝒦) (g : eventuallyFixingGL p) (i : ℕ)
    (hF : ∀ d, ¬ IsSupportedBelow p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, IsNonzeroFinitelySupported p φ → FinsuppSingleCondition_2 p i φ → (B.H 1 φ, B'.H 1 (toLinearMapOnePoint g φ)) ∈ 𝒦) {γ} (hγ : IsBoundedWeight p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, IsNonzeroFinitelySupported p φ → FinsuppSingleCondition_2 p i φ → (B.H γ φ, B'.H γ (toLinearMapOnePoint g φ)) ∈ 𝒦 := by
  obtain ⟨h₁, h₂⟩ := (B.pullInProof_21 B' spanInProof_19 g).all B.mass B'.mass B.B B'.B (i := i)
    (fun φ hφ hi => B.pullMembership_4 B' g hφ (hH φ hφ hi))
    (fun d hd => B.pullMembership_2 B' g (fun h0 => hd (by simp [h0])) (hF d hd)) hγ.coneInProof_30
  exact ⟨fun d hd => (B.pullIff_6 B' g hγ hd).1 (h₁ d hd), fun φ hφ hi => (B.pullIff_5 B' g hγ hφ).1 (h₂ φ hφ hi)⟩
theorem coneImpl {𝒦 : Set M.F} (spanInProof_19 : ConeClosedIsClosedConeData 𝒦) (i : ℕ) (hF : ∀ d, ¬ IsSupportedBelow p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, IsNonzeroFinitelySupported p φ → FinsuppSingleCondition_2 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : IsBoundedWeight p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, IsNonzeroFinitelySupported p φ → FinsuppSingleCondition_2 p i φ → B.H γ φ ∈ 𝒦 :=
  B.coneInProof_28 B spanInProof_19.computableGt 1 i hF hH hγ
theorem pullIffPullMem {𝒦 : Set M.F} (spanInProof_19 : ConeClosedIsClosedConeData 𝒦) (i : ℕ) (d₀ : FpSpace p) (h₀ : d₀ ≠ 0) (hi : IsSupportedBelow p i d₀)
    (hF : ∀ (c : ZMod p) (d : FpSpace p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, IsNonzeroFinitelySupported p φ → FinsuppSingleCondition_2 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : IsBoundedWeight p γ) : B.F γ d₀ ∈ 𝒦 := by
  refine (B.pullIff_6 B (𝒦 := {x | x.1 ∈ 𝒦}) 1 hγ h₀).1 ?_
  refine (B.pullInProof_21 B spanInProof_19.computableGt 1).aevalNeIdeal B.mass B.mass B.B B.B (i := i)
    (fun φ hφ hi => B.pullMembership_4 B 1 hφ (hH φ hφ hi)) h₀ hi
    (fun c d hd hd' => B.pullMembership_2 B 1 (fun h0 => ?_) (hF c d hd hd')) hγ.coneInProof_30
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
  have hl₀ : d₀ l = 0 := by
    by_contra h
    exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hd' l hl)
  exact Finsupp.mem_support_iff.1 hl (by simpa [hl₀] using DFunLike.congr_fun h0 l)
theorem toLinearMapMembership (B' : WeightedProjectiveModel p M') {𝒦 : Set (M.F × M'.F)} (spanInProof_19 : SmulBoxClosedConeData 𝒦) (g : eventuallyFixingGL p) (i : ℕ)
    (hF : ∀ d, ¬ IsSupportedBelow p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, IsNonzeroFinitelySupported p φ → FinsuppSingleCondition_2 p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ} (hγ : IsBoundedWeight p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, IsNonzeroFinitelySupported p φ → FinsuppSingleCondition_2 p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 :=
  B.coneInProof_28 B' spanInProof_19 g i hF hH hγ
def SuccCondition (y : M.F) : Prop := ∀ d φ, IsNonzeroFinitelySupported p φ → φ d ≠ 0 → L2Filtration.PairingsCancelOnSteps (B.F 1 d) (B.H 1 φ) y
private theorem succSuccConditionGt (x : ℕ → B.M₀.F) (n : ℕ) :
    succAddIdentity (fun i => FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) (x i)) n = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) (succAddIdentity x n) := by
  induction n with
  | zero => exact (coneEqZero _ _).symm
  | succ n ih => rw [succAddIdentity, succAddIdentity, ih, coneIdentity]
private theorem SuccCondition.ackMembership {B : WeightedProjectiveModel p M} {y : M.F} (h : B.SuccCondition y) :
    (∀ d, d ≠ 0 → conePairing y (B.F 1 d) = 0) ∧ ∀ φ, IsNonzeroFinitelySupported p φ → conePairing y (B.H 1 φ) = 0 := by
  have sum : ∀ d φ, IsNonzeroFinitelySupported p φ → φ d ≠ 0 → conePairing y (B.F 1 d) + conePairing y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((B.topInProof (IsBoundedWeight.const 1) hφ hd).sEqStep y).1 (h d φ hφ hd)
  have diag : ∀ n, conePairing y (B.F 1 (e p n)) + conePairing y (B.H 1 (coordFunctional p n)) = 0 := fun n =>
    sum _ _ (eventuallyGtAtTopMono n) (by simp)
  have statement_eq_proof_type : ∀ n, conePairing y (B.F 1 (e p n)) = conePairing y (B.F 1 (e p 0)) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    have h₀ : (coordFunctional p 0 + coordFunctional p n) (e p 0) ≠ 0 := by simp [hn]
    have hφ : IsNonzeroFinitelySupported p (coordFunctional p 0 + coordFunctional p n) := ⟨fun h0 => h₀ (by simp [h0]), by
      filter_upwards [eventually_gt_atTop n] with m hm
      simp [hm.ne, (Nat.zero_lt_of_lt hm).ne]⟩
    linarith [sum _ _ hφ h₀, sum (e p n) _ hφ (by simp [hn.symm])]
  have normEqPow_5 := B.X.powIdentity_44 (Function.Embedding.refl ℕ)
  have le : conePairing y (B.F 1 (e p 0)) ≤ 0 := by
    refine tNonpos (x := fun i => B.F 1 (e p i)) (ξ := y) (C := radius (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [matrixIdentity _ y, statement_eq_proof_type i]
    simp only [B.allIdentity (valueNeZero_3 _), B.succSuccConditionGt, coneIdentity_4]
    exact (normEqPow_5 n).1.le
  have ge : -conePairing y (B.F 1 (e p 0)) ≤ 0 := by
    refine tNonpos (x := fun i => B.H 1 (coordFunctional p i)) (ξ := y) (C := radius (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [matrixIdentity _ y]; linarith [statement_eq_proof_type i, diag i]
    simp only [B.rangeIdentity_17 (eventuallyGtAtTopMono _), B.succSuccConditionGt, coneIdentity_4]
    exact (normEqPow_5 n).2.le
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    linarith [sum d _ (eventuallyGtAtTopMono l) (Finsupp.mem_support_iff.1 hl), diag l, statement_eq_proof_type l]
  · obtain ⟨l, hl⟩ := hφ.univLeAdd
    linarith [sum _ φ hφ hl, statement_eq_proof_type l]
theorem SuccCondition.coneAckMembershipNe {B : WeightedProjectiveModel p M} {y : M.F} (h : B.SuccCondition y) {γ} (hγ : IsBoundedWeight p γ) :
    (∀ d, d ≠ 0 → conePairing y (B.F γ d) = 0) ∧ (∀ φ, IsNonzeroFinitelySupported p φ → conePairing y (B.H γ φ) = 0) ∧
      ∀ d φ, IsNonzeroFinitelySupported p φ → φ d ≠ 0 → L2Filtration.PairingsCancelOnSteps (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h₁, h₂⟩ := B.coneImpl (matrixBound_58 B.matrixEqRange y) 0 (fun d hd => (h.ackMembership.1 d fun h0 => hd (by simp [IsSupportedBelow, h0])).ge)
    (fun φ hφ _ => (h.ackMembership.2 φ hφ).ge) hγ
  have zero : ∀ d φ, IsNonzeroFinitelySupported p φ → φ d ≠ 0 → conePairing y (B.F γ d) = 0 ∧ conePairing y (B.H γ φ) = 0 := fun d φ hφ hd => by
    have hF : 0 ≤ conePairing y (B.F γ d) := h₁ d fun h0 => hd (by rw [h0, map_zero])
    have hH : 0 ≤ conePairing y (B.H γ φ) := h₂ φ hφ fun l hl => absurd hl l.not_lt_zero
    constructor <;> linarith [(B.topInProof hγ hφ hd).matrixNonpos y]
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => ((B.topInProof hγ hφ hd).sEqStep y).2 ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    exact (zero d _ (eventuallyGtAtTopMono l) (Finsupp.mem_support_iff.1 hl)).1
  · obtain ⟨l, hl⟩ := hφ.univLeAdd
    exact (zero _ φ hφ hl).2
  · rw [(zero d φ hφ hd).1, (zero d φ hφ hd).2, add_zero]
theorem succCondition_4 {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ conePairing y (B.F 1 d)) (hH : ∀ φ, IsNonzeroFinitelySupported p φ → 0 ≤ conePairing y (B.H 1 φ)) :
    B.SuccCondition y := fun d φ hφ hd => by
  have topInProof := B.topInProof (IsBoundedWeight.const 1) hφ hd
  exact (topInProof.sEqStep y).2 (le_antisymm (topInProof.matrixNonpos y)
    (add_nonneg (hF d fun h0 => hd (by rw [h0, map_zero])) (hH φ hφ)))
theorem succCondition : ConeClosedIsClosedConeData {y | B.SuccCondition y} := by
  have h : ∀ d φ, IsNonzeroFinitelySupported p φ → φ d ≠ 0 → ConeClosedIsClosedConeData {y | L2Filtration.PairingsCancelOnSteps (B.F 1 d) (B.H 1 φ) y} := fun d φ hφ hd =>
    coneSmul B.matrixEqRange (B.topInProof (IsBoundedWeight.const 1) hφ hd)
  refine ⟨⟨fun d φ hφ hd => (h d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (h d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx y hy d φ hφ hd => (h d φ hφ hd).cone.box x (hx d φ hφ hd) y (hy d φ hφ hd)⟩, ?_,
    fun N z s hz d φ hφ hd => (h d φ hφ hd).fib N z s fun v hvImpl => hz v hvImpl d φ hφ hd⟩
  simp only [SuccCondition, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hd =>
    (h d φ hφ hd).closed
def univFinsupp (l : ℝ≥0) : ℝ :=
  radius (fibZMod p Finset.univ (fun v => l • B.F 1 (onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2
private theorem univFinsuppEqAevalIdentity (l : ℝ≥0) : B.univFinsupp l = (l • B.X).aevalIdentity_4 := by
  have line : ∀ v, onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = pointVector v := fun v => by
    induction v using OnePoint.rec <;> rfl
  rw [PointHyperplaneModel.aevalIdentity_4, PointHyperplaneModel.onePointInfty_3, ← coneIdentity_4 B.φ (B.rank_app Unit), ← appOnePoint_3]
  simp only [univFinsupp, line, B.allIdentity (valueNeZero_5 _), PointHyperplaneModel.nullConditionEq, coneIdentity_2]
  rfl
theorem univFinsuppEqReal {l : ℝ≥0} (hl : 0 < l) : B.univFinsupp l = (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  have mass : radius (B.X.f 0) ^ 2 = B.m.real Set.univ := by
    rw [← B.B.one.1, ← matrixEqPow]
    simpa [BoundedWeight.const, m] using B.B.pairing_ofWeight_eq_integral (.const 1) (.const 1)
  rw [univFinsuppEqAevalIdentity, PointHyperplaneModel.redIdentity_5 B.mass, ← PointHyperplaneModel.starIdentity_11 B.mass B.X l OnePoint.infty,
    B.B.starEqLogb B.mass l hl, PointHyperplaneModel.f, PointHyperplaneModel.nullConditionEq, valuationIdentity_3, mul_pow, mass, m]
  ring
theorem measureRealEq (B' : WeightedProjectiveModel p M') (hm : B.m Set.univ = B'.m Set.univ) (h : ∀ l, B.univFinsupp l ≤ B'.univFinsupp l) :
    B.m = B'.m := by
  refine mIdentity_3 B.icoEqZero B'.icoEqZero hm fun l hl => ?_
  have le := h l
  rwa [B.univFinsuppEqReal hl, B'.univFinsuppEqReal hl, Measure.real, Measure.real, hm, add_le_add_iff_left] at le
end WeightedProjectiveModel

end ArithmeticProofFramework.ResidueGeometry

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Action
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DistLeCoePosTheory
open RadialMetricAction IsCompleteCAT0

section Lattice
variable {L : Type*} [CompleteRankLattice L]

def StepCondition_7 (z b : L2Filtration L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem stepCondition_12 (A : ℝ≥0) (x : L2Filtration L) : StepCondition_7 (x.truncate A) x := fun a => by
  rw [L2Filtration.stepIdentity]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem StepCondition_7.comapBound {z b n n' : L2Filtration L} (h : StepCondition_7 z b) (hn : L2Filtration.IsOpposite n n') (hb : L2Filtration.PairingsCancelOnSteps n n' b) :
    L2Filtration.PairingsCancelOnSteps n n' z := fun a => by
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [hn.supClosedInclusion.2.1, hn.supClosedInclusion.1, hb t]

theorem infEqLeftSupEqLeft {z z' : L2Filtration L} (h : L2Filtration.IsOpposite z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : L2Filtration.PairingsCancelAt z z' A := by
  refine (h.sEqStep_2 A).2 fun a ha => ?_
  rcases hA a with le | le
  · rw [inf_eq_left.2 le, sup_eq_left.2 inf_le_left]
  · rw [inf_eq_right.2 le, inf_comm A, ← sup_inf_assoc_of_le _ le, (h.isComplLinearMap ha).sup_eq_top, top_inf_eq]

theorem stepBoundInProof_22 {x : L2Filtration L} {B : ℝ} (hx : L2Filtration.LowStepFtopData x B) (y : L2Filtration L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  constructor
  · have := L2Filtration.stepBoundInProof_3 x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at this
  · refine L2Filtration.stepBoundInProof_5 (z := y.shift B) (fun a b => ?_) s
    rcases le_or_gt a B with le | lt
    · exact inf_le_right.trans (y.anti (by linarith))
    · rw [hx.high a lt, bot_inf_eq]
      exact bot_le

theorem wIdentity_10 {z z' w : L2Filtration L} (h : L2Filtration.IsOpposite z z') (hw : L2Filtration.IsOpposite z w) (hk : L2Filtration.PairingsCancelOnSteps z z' w) : w = z' :=
  h.equivEqZero hk h.constSmulConst ((boxMidIdentityEq _ _).trans (hw.trans ((boxMidIdentityEq _ _).trans h).symm))

theorem distIdentity_75 {b b' z z' : L2Filtration L} (hb : L2Filtration.IsOpposite b b') (hz : L2Filtration.IsOpposite z z') (h : L2Filtration.PairingsCancelOnSteps b b' z')
    (h' : L2Filtration.PairingsCancelOnSteps z z' b) : dist z' b' = dist z b := by
  have h₁ := (hb.sEqStep _).1 h
  have h₂ := (hz.sEqStep _).1 h'
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [integrableOnEqIoi, integrableOnEqIoi, (matrixIdentity_21 hb).1, (matrixIdentity_21 hz).1, matrixIdentity z b]
  rw [matrixIdentity b z'] at h₂
  linarith

theorem mulIdentity_191 {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : L2Filtration L) : (k • x).truncate (k * A) = k • x.truncate A := by
  have pos : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  ext a
  rw [L2Filtration.stepBoundInProof hk, L2Filtration.stepIdentity, L2Filtration.stepIdentity, L2Filtration.stepBoundInProof hk]
  exact if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul, mul_neg]) rfl
    (if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul]) rfl rfl)
end Lattice

variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}

theorem StepCondition_7.lawEq (d : FiniteMassSubmoduleSystem.LaxHom M N) {x b z : M.F} (h : StepCondition_7 z b)
    (hx : conePairing (d.mapFiltration x) (d.mapFiltration b) ≤ conePairing x b) : conePairing (d.mapFiltration x) (d.mapFiltration z) = conePairing x z := by
  have law : L2Filtration.jointRankMeasure (d.mapFiltration x) (d.mapFiltration b) = L2Filtration.jointRankMeasure x b := L2Filtration.distEq _ _ _ hx
  have ackMembershipLeCard : L2Filtration.jointRankMeasure (d.mapFiltration x) (d.mapFiltration z) = L2Filtration.jointRankMeasure x z := L2Filtration.measureIdentity _ _ fun s t => by
    rw [L2Filtration.jointRankMeasure_Ici_prod_Ici, d.stepEqApp, d.stepEqApp]
    rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
    · rw [d.app_top, inf_top_eq, inf_top_eq]
      exact (d.rank_app Unit _).symm
    · rw [d.subEqBot_9, inf_bot_eq, inf_bot_eq, CompleteRankLattice.val_bot, CompleteRankLattice.val_bot]
    · rw [← L2Filtration.jointRankMeasure_Ici_prod_Ici, ← law, L2Filtration.jointRankMeasure_Ici_prod_Ici, d.stepEqApp, d.stepEqApp]
  rw [L2Filtration.lowIdentity, L2Filtration.lowIdentity, ackMembershipLeCard]

theorem StepCondition_7.valueNonnegPolynomialLe (d : FiniteMassSubmoduleSystem.LaxHom M N) {b z : M.F} (h : StepCondition_7 z b) : StepCondition_7 (d.mapFiltration z) (d.mapFiltration b) := fun a => by
  rw [d.stepEqApp]
  rcases h a with e | e | ⟨r, e⟩ <;> rw [e]
  exacts [.inl (d.app_top Unit), .inr (.inl d.subEqBot_9), .inr (.inr ⟨r, rfl⟩)]

theorem matrixIdentity_124 (d : FiniteMassSubmoduleSystem.LaxHom M N) {x x' : M.F} (h : L2Filtration.IsOpposite x x') (e : conePairing (d.mapFiltration x) (d.mapFiltration x') ≤ conePairing x x') :
    L2Filtration.IsOpposite (d.mapFiltration x) (d.mapFiltration x') :=
  valueEqZero_68 (by rw [d.matrixIdentityEq_3, d.matrixIdentityEq_3, (matrixIdentity_21 h).1]) (by rw [d.matrixIdentityEq_3, ← (matrixIdentity_21 h).2.1]; exact e)

section StepSubmoduleSystemCondition
variable {c : FiniteMassSubmoduleSystem.LaxHom M N} {V : M.F} {V' : N.F} (h : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c V V')
include h

theorem topDistIdentity {x x' : M.F} (ho : L2Filtration.IsOpposite x x') (hk : L2Filtration.PairingsCancelOnSteps x x' V) : L2Filtration.IsOpposite (c.mapFiltration x) (c.mapFiltration x') ∧
    L2Filtration.PairingsCancelOnSteps (c.mapFiltration x) (c.mapFiltration x') (c.mapFiltration V) ∧ L2Filtration.PairingsCancelOnSteps (c.mapFiltration x) (c.mapFiltration x') V' := by
  have zero : x ⊞₂ x' = 0 := ho
  have topInProof : L2Filtration.IsOpposite (c.mapFiltration x) (c.mapFiltration x') :=
    c.supComm ho (h.distIdentity_6 (by rw [zero, matrixEqZero, (ho.sEqStep _).1 hk]))
  have comapBoundZeroLeOneLe := (matrixIdentity_36 c topInProof hk).1
  refine ⟨topInProof, comapBoundZeroLeOneLe, (topInProof.sEqStep _).2 ?_⟩
  have h₁ := (h.topInProof.sEqStep _).1 (h.comapBound x)
  have h₂ := (h.topInProof.sEqStep _).1 (h.comapBound x')
  have h₃ := (topInProof.sEqStep _).1 comapBoundZeroLeOneLe
  rw [matrixIdentity V', matrixIdentity V']
  rw [matrixIdentity (c.mapFiltration V), matrixIdentity (c.mapFiltration V)] at h₃
  linarith

theorem topComapBoundEq {W : M.F} (ho : L2Filtration.IsOpposite V W) : c.mapFiltration W = V' :=
  wIdentity_10 h.topInProof (topDistIdentity h ho ho.constSmul).1 (h.comapBound W)
end StepSubmoduleSystemCondition

end ArithmeticProofFramework.ResidueGeometry.DistLeCoePosTheory

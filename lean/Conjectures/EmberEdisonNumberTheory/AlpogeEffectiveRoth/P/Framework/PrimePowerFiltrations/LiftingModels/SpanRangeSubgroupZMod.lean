module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.HBInfIdem
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.TagMove

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
open RadialMetricAction IsCompleteCAT0 Module
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {G : PrimePowerFiltrationRule W j} (T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G))

def lowOnePoint (BsImpl : Submodule (ZMod p) (FpSpace p)) : T.N.F := T.low (subspaceFiltration G BsImpl)
def existsIsUnitFactorial (d₀ : ℕ) (BsImpl : Submodule (ZMod p) (FpSpace p)) : T.N.F := T.embed.mapFiltration (subspaceFiltration G BsImpl d₀)
def spanRangeSubgroupZMod (D : PrimeDigitModel W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.embed.mapFiltration (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀)

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
  {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)} {d₀ : ℕ}
include h hG

private theorem rangeRenamingAtTop (d₀ : ℕ) : L2Filtration.IsOpposite (existsIsUnitFactorial T d₀ (coordSubspace p d₀)) (spanRangeSubgroupZMod T D η l d₀) ∧
    (∀ u, L2Filtration.PairingsCancelOnSteps (Vf G d₀) (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) u →
      L2Filtration.PairingsCancelOnSteps (existsIsUnitFactorial T d₀ (coordSubspace p d₀)) (spanRangeSubgroupZMod T D η l d₀) (T.embed.mapFiltration u)) ∧
    ∀ x, UnifSqIntegrableDiff (coordBoxSum G) x → (∀ᶠ d in atTop, L2Filtration.PairingsCancelOnSteps (Vf G d₀) (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) (x d)) →
      L2Filtration.PairingsCancelOnSteps (existsIsUnitFactorial T d₀ (coordSubspace p d₀)) (spanRangeSubgroupZMod T D η l d₀) (T.low x) :=
  T.atTopLow (supportSubsetRange h hG (subgroupSubalgebra_2 d₀)).1 ((eventually_ge_atTop d₀).mono fun _ hd =>
    onePointEqRangeRenaming h hG ▸ eqOrNeElim_2 h hG bot_le hd)
theorem leRfl_11 (d₀ : ℕ) : L2Filtration.IsOpposite (existsIsUnitFactorial T d₀ (coordSubspace p d₀)) (spanRangeSubgroupZMod T D η l d₀) := (rangeRenamingAtTop T h hG d₀).1
theorem leRflEventuallyGeAtTop (hB : BsImpl ≤ coordSubspace p d₀) : L2Filtration.PairingsCancelOnSteps (existsIsUnitFactorial T d₀ (coordSubspace p d₀)) (spanRangeSubgroupZMod T D η l d₀) (existsIsUnitFactorial T d₀ BsImpl) :=
  (rangeRenamingAtTop T h hG d₀).2.1 _ (eqOrNeElim_2 h hG hB le_rfl)
theorem eventuallyGeAtTopMono (hB : BsImpl ≤ coordSubspace p d₀) : L2Filtration.PairingsCancelOnSteps (existsIsUnitFactorial T d₀ (coordSubspace p d₀)) (spanRangeSubgroupZMod T D η l d₀) (lowOnePoint T BsImpl) :=
  (rangeRenamingAtTop T h hG d₀).2.2 _ (rangeRenamingOnePoint h hG hB) ((eventually_ge_atTop d₀).mono fun _ hd => eqOrNeElim_2 h hG hB hd)
private theorem valueEqZero_32 (d₀ : ℕ) : spanRangeSubgroupZMod T D η l d₀ ⊞₂ existsIsUnitFactorial T d₀ (coordSubspace p d₀) = 0 := (boxMidIdentityEq _ _).trans (leRfl_11 T h hG d₀)
private theorem lamInProof_9 {x : T.N.F} (k : L2Filtration.PairingsCancelOnSteps (existsIsUnitFactorial T d₀ (coordSubspace p d₀)) (spanRangeSubgroupZMod T D η l d₀) x) :
    RadialMetricAction.IdealIndRenameBindData (spanRangeSubgroupZMod T D η l d₀) (existsIsUnitFactorial T d₀ (coordSubspace p d₀)) x := RadialMetricAction.IdealIndRenameBindData.symm (((leRfl_11 T h hG d₀).sEqStep _).1 k)

theorem onePointIdentity_31 (hB : BsImpl ≤ coordSubspace p d₀) :
    T.embed.mapFiltration (subspaceFiltration G BsImpl d₀ ⊞₂ hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) = existsIsUnitFactorial T d₀ BsImpl ⊞₂ spanRangeSubgroupZMod T D η l d₀ :=
  (T.distIdentity_27 ((eventually_ge_atTop d₀).mono fun _ hd => onePointEqRangeRenaming h hG ▸ onePointIdentity_9 h hG bot_le hB hd)).2
theorem linearMapIdentity_3 {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.embed.mapFiltration (hyperplaneFiltration D η l G φ) = existsIsUnitFactorial T d₀ (LinearMap.ker φ ⊓ coordSubspace p d₀) ⊞₂ spanRangeSubgroupZMod T D η l d₀ := by
  rw [finsuppSingleIdentity h hG hφ hd, hyperplaneFiltrationAt, onePointIdentity_31 T h hG inf_le_right]

theorem botEqZero_3 : lowOnePoint T ⊥ = 0 := by
  rw [lowOnePoint, show subspaceFiltration G ⊥ = coordBoxSum G from funext fun _ => onePointEqRangeRenaming h hG, T.lowEqZero]
theorem valueEqZero_153 (hB : BsImpl ≤ coordSubspace p d₀) : (lowOnePoint T BsImpl).firstMoment = 0 :=
  T.lowEqR (rangeRenamingOnePoint h hG hB) ((eventually_ge_atTop d₀).mono fun d hd => by
    rw [← onePointEqRangeRenaming h hG, (matrixNonneg_2 h hG (hB.trans (finsuppSupportedMonoLe hd))).1.eNNRealLeBall, (matrixNonneg_2 h hG bot_le).1.eNNRealLeBall, sub_zero])
theorem distEqFinrankZMod_6 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) : dist (lowOnePoint T BsImpl) (lowOnePoint T finrankZModSubmodule) ^ 2 = finrankZMod BsImpl finrankZModSubmodule := by
  rw [lowOnePoint, lowOnePoint, T.distEqMul_2 (rangeRenamingOnePoint h hG hB) (rangeRenamingOnePoint h hG hB') ((eventually_ge_atTop d₀).mono fun d hd =>
    ⟨matrixIdentity_129 h hG (hB.trans (finsuppSupportedMonoLe hd)) (hB'.trans (finsuppSupportedMonoLe hd)),
      distEqFinrankZMod_3 h hG (hB.trans (finsuppSupportedMonoLe hd)) (hB'.trans (finsuppSupportedMonoLe hd))⟩), Real.sq_sqrt (finrankZModNonneg hB hB')]
theorem matrixEqZero_38 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (finSuccEquivGtScalarColumnImage : BsImpl ⊓ finrankZModSubmodule = ⊥) : conePairing (lowOnePoint T BsImpl) (lowOnePoint T finrankZModSubmodule) = 0 := by
  rw [conePairing, radius, radius, ← botEqZero_3 T h hG, distEqFinrankZMod_6 T h hG hB bot_le, distEqFinrankZMod_6 T h hG hB' bot_le, distEqFinrankZMod_6 T h hG hB hB']
  rw [finrankZMod, finrankZMod, finrankZMod, finSuccEquivGtScalarColumnImage, inf_bot_eq, inf_bot_eq, finrank_bot]
  ring
theorem hBSupLeEq (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (finSuccEquivGtScalarColumnImage : BsImpl ⊓ finrankZModSubmodule = ⊥) :
    lowOnePoint T BsImpl ⊞₂ lowOnePoint T finrankZModSubmodule = lowOnePoint T (BsImpl ⊔ finrankZModSubmodule) :=
  T.lowIdentity_6 (rangeRenamingOnePoint h hG hB) (rangeRenamingOnePoint h hG hB') (rangeRenamingOnePoint h hG (sup_le hB hB'))
    ((eventually_ge_atTop d₀).mono fun d hd => ⟨matrixIdentity_129 h hG (hB.trans (finsuppSupportedMonoLe hd)) (hB'.trans (finsuppSupportedMonoLe hd)), by
      rw [(matrixEqFinrank h hG (hB.trans (finsuppSupportedMonoLe hd)) (hB'.trans (finsuppSupportedMonoLe hd))).2, finSuccEquivGtScalarColumnImage, onePointEqRangeRenaming h hG]⟩)

theorem eventuallyGeAtTopMonoEq (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (finSuccEquivGtScalarColumnImage : BsImpl ⊓ finrankZModSubmodule = ⊥) :
    lowOnePoint T BsImpl ⊞₂ existsIsUnitFactorial T d₀ finrankZModSubmodule = existsIsUnitFactorial T d₀ (BsImpl ⊔ finrankZModSubmodule) := by
  have ev := (eventually_ge_atTop d₀).mono fun d hd => onePointIdentity_10 h hG hB hB' finSuccEquivGtScalarColumnImage hd
  have e := ev.mono fun _ hd => hd.1.symm
  rw [lowOnePoint, existsIsUnitFactorial, T.lowIdentity_5 (rangeRenamingOnePoint h hG hB) ((ofForallAtTopGt _ _).congr e) (ev.mono fun _ hd => hd.2), existsIsUnitFactorial, T.embed_eq_low,
    T.lowIdentity_2 (ofForallAtTopGt _ _) e]
theorem elimLam (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (finSuccEquivGtScalarColumnImage : BsImpl ⊓ finrankZModSubmodule = ⊥) (sup : BsImpl ⊔ finrankZModSubmodule = coordSubspace p d₀) :
    L2Filtration.IsOpposite (lowOnePoint T BsImpl) (existsIsUnitFactorial T d₀ finrankZModSubmodule ⊞₂ spanRangeSubgroupZMod T D η l d₀) := by
  rw [L2Filtration.IsOpposite, ← RadialMetricAction.IdealIndRenameBindData.elimInProof (valueEqZero_32 T h hG d₀) (lamInProof_9 T h hG (eventuallyGeAtTopMono T h hG hB))
    (lamInProof_9 T h hG (leRflEventuallyGeAtTop T h hG hB')), eventuallyGeAtTopMonoEq T h hG hB hB' finSuccEquivGtScalarColumnImage, sup]
  exact leRfl_11 T h hG d₀
theorem matrixNonneg_7 (hB : BsImpl ≤ finrankZModSubmodule) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) :
    0 ≤ conePairing (lowOnePoint T BsImpl) (existsIsUnitFactorial T d₀ finrankZModSubmodule ⊞₂ spanRangeSubgroupZMod T D η l d₀) := by
  rw [← onePointIdentity_31 T h hG hB']
  refine T.rLeMatrix (rangeRenamingOnePoint h hG (hB.trans hB')) _ ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  rw [← onePointEqRangeRenaming h hG, onePointEqZero h hG hB hB' hd, onePointEqZero h hG bot_le hB' hd, sub_zero]

private theorem distIdentity_167 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) :
    dist (existsIsUnitFactorial T d₀ BsImpl) (existsIsUnitFactorial T d₀ finrankZModSubmodule) = dist (subspaceFiltration G BsImpl d₀) (subspaceFiltration G finrankZModSubmodule d₀) ∧
      T.embed.mapFiltration (subspaceFiltration G BsImpl d₀ ⊞₂ subspaceFiltration G finrankZModSubmodule d₀) = existsIsUnitFactorial T d₀ BsImpl ⊞₂ existsIsUnitFactorial T d₀ finrankZModSubmodule :=
  T.distIdentity_27 ((eventually_ge_atTop d₀).mono fun _ hd => rangeRenamingIdentity h hG hB hB' hd)
theorem distEqFinrankZMod_5 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) :
    dist (existsIsUnitFactorial T d₀ BsImpl ⊞₂ spanRangeSubgroupZMod T D η l d₀) (existsIsUnitFactorial T d₀ finrankZModSubmodule ⊞₂ spanRangeSubgroupZMod T D η l d₀) ^ 2 = finrankZMod BsImpl finrankZModSubmodule := by
  rw [RadialMetricAction.IdealIndRenameBindData.distBound (valueEqZero_32 T h hG d₀) (lamInProof_9 T h hG (leRflEventuallyGeAtTop T h hG hB)) (lamInProof_9 T h hG (leRflEventuallyGeAtTop T h hG hB')),
    (distIdentity_167 T h hG hB hB').1, distEqFinrankZMod_3 h hG hB hB', Real.sq_sqrt (finrankZModNonneg hB hB')]
theorem matrixIdentity_156 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (sup : BsImpl ⊔ finrankZModSubmodule = coordSubspace p d₀) :
    conePairing (existsIsUnitFactorial T d₀ BsImpl ⊞₂ spanRangeSubgroupZMod T D η l d₀) (existsIsUnitFactorial T d₀ finrankZModSubmodule ⊞₂ spanRangeSubgroupZMod T D η l d₀) = 0 := by
  have : Module.Finite (ZMod p) BsImpl := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) finrankZModSubmodule := Submodule.finiteDimensional_of_le hB'
  have dim := congrArg (Nat.cast : ℕ → ℝ) (Submodule.finrank_sup_add_finrank_inf_eq BsImpl finrankZModSubmodule)
  have zero : existsIsUnitFactorial T d₀ (coordSubspace p d₀) ⊞₂ spanRangeSubgroupZMod T D η l d₀ = 0 := leRfl_11 T h hG d₀
  rw [sup, Nat.cast_add, Nat.cast_add] at dim
  rw [conePairing, radius, radius, ← zero, distEqFinrankZMod_5 T h hG hB le_rfl, distEqFinrankZMod_5 T h hG hB' le_rfl, distEqFinrankZMod_5 T h hG hB hB', finrankZMod, finrankZMod,
    finrankZMod, inf_eq_left.2 hB, inf_eq_left.2 hB']
  linear_combination Real.log p * dim
theorem onePointIdentity_11 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) :
    (existsIsUnitFactorial T d₀ BsImpl ⊞₂ spanRangeSubgroupZMod T D η l d₀) ⊞₂ (existsIsUnitFactorial T d₀ finrankZModSubmodule ⊞₂ spanRangeSubgroupZMod T D η l d₀) =
      T.embed.mapFiltration (subspaceFiltration G (BsImpl ⊔ finrankZModSubmodule) d₀ ⊞₂ subspaceFiltration G (BsImpl ⊓ finrankZModSubmodule) d₀) ⊞₂ spanRangeSubgroupZMod T D η l d₀ ⊞₂ spanRangeSubgroupZMod T D η l d₀ := by
  have o := valueEqZero_32 T h hG d₀
  have k := lamInProof_9 T h hG (leRflEventuallyGeAtTop T h hG hB)
  have k' := lamInProof_9 T h hG (leRflEventuallyGeAtTop T h hG hB')
  rw [← RadialMetricAction.IdealIndRenameBindData.elimInProof o (k.box o (matrixIdentitySmul o)) k', boxMidIdentityEq _ (existsIsUnitFactorial T d₀ finrankZModSubmodule), ← RadialMetricAction.IdealIndRenameBindData.elimInProof o k' k,
    boxMidIdentityEq (existsIsUnitFactorial T d₀ finrankZModSubmodule), ← (distIdentity_167 T h hG hB hB').2, (matrixEqFinrank h hG hB hB').2]

end ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory

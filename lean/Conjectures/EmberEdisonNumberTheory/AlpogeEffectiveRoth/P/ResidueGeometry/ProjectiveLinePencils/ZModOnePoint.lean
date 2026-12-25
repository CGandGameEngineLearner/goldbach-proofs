module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.CardMapLeOfEqGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.MemLabel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.NamedOther
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.Base

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.InftyIsDenseTheory
open RadialMetricAction IsCompleteCAT0 ResidueGeometry OnePointIcoTheory
variable {p : ℕ} [Fact p.Prime]

open Classical in
def onePointZMod_26 (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
open Classical in
def comapEqValuation {α : Type} (a b c : α) (v : OnePoint (PrimeFieldClosure p)) : α :=
  if v = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then a else if v = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then b else c

theorem zModEqOnePoint : onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (PrimeFieldClosure p)))
theorem evalIdentity_34 : onePointEmbedding (K := PrimeFieldClosure p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  congrArg OnePoint.some (map_one (algebraMap (ZMod p) (PrimeFieldClosure p)))
theorem mapInsertMapSingletonEq : onePointZMod_3 p = (onePointZMod_26 p).map (onePointEmbedding p) := by
  classical
  rw [onePointZMod_3, onePointZMod_26, Finset.map_insert, Finset.map_insert, Finset.map_singleton, zModEqOnePoint, evalIdentity_34]
  congr
theorem cardIdentity_21 : (onePointZMod_26 p).card = 3 := by
  classical
  rw [onePointZMod_26, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
theorem zModIdentity_52 {α : Type} [AddCommMonoid α] (a b c : α) : ∑ v ∈ onePointZMod_3 p, comapEqValuation a b c v = a + b + c := by
  classical
  rw [onePointZMod_3, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  simp [comapEqValuation]
abbrev contDiffAtInProof (j : ℕ) (s : OnePoint (ZMod p)) : FpSpace p := OnePointIcoTheory.matrixIdentity_10 (1 : stableGLModPow p j) s

variable {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j} [W.IsDense]

def ComplIsComplStepRevData (O : LiftingModel D η l G) (g : stableGLModPow p j) (γ : ℝ → ℝ≥0) (w : FpSpace p × ℝ≥0 × ℝ≥0) (u : W.M.F) : Prop :=
  w.1 ≠ 0 ∧ AtTopMatrixCondition G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.embed u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (column g 1) ⊞₂ w.2.1 • O.G' (column g 0)

def ComputableIrreducibleCondition (g : stableGLModPow p j) : Prop := LevelLift.submoduleAddSubmonoid g {0, 1} = LevelLift.submoduleAddSubmonoid 1 {0, 1}

variable {O : LiftingModel D η l G} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : PrimePowerFiltrationRule W (j + 1)}
  {g : stableGLModPow p j}
include h hG

theorem zModFinrankIdentity (hq : O.Lift c γ q) (g : stableGLModPow p j) : ComplIsComplStepRevData O g γ (reduceModP (column g 0), c, 0) (q (evenForm (column g 0))) :=
  ⟨IsDenseAtTopTheory.zModNeZero g 0, by simpa using hq.finsuppSingle_2 h hG g 0, by
    rw [hq.submoduleZModEqZMod h hG (IsDenseAtTopTheory.zModNeZero g 0), RadialMetricAction.valueEqZero_3, boxEqTop, boxMidIdentityEq]⟩
theorem zModFinrankIdentity_2 (hq : O.Lift c γ q) (g : stableGLModPow p j) : ComplIsComplStepRevData O g γ (reduceModP (column g 1), 0, c) (q (evenForm (column g 1))) :=
  ⟨IsDenseAtTopTheory.zModNeZero g 1, by simpa using hq.finsuppSingle_2 h hG g 1, by
    rw [hq.submoduleZModEqZMod h hG (IsDenseAtTopTheory.zModNeZero g 1), RadialMetricAction.valueEqZero_3, boxEqTop, boxMidIdentityEq]⟩

theorem zeroNeOneFinsuppSingleEq (hg : ComputableIrreducibleCondition g) : V' O g = V' O 1 := by
  rw [V', V', LevelLift.finrankIdentityIdentity_2 O h hG g zero_ne_one, LevelLift.finrankIdentityIdentity_2 O h hG 1 zero_ne_one, leSuccSubgroupZModEq h hG g 1 _ _ hg]
theorem finsuppSingleIff (hg : ComputableIrreducibleCondition g) {u : W.M.F} : AtTopMatrixCondition G g (finsuppSingle_14 c) u ↔ AtTopMatrixCondition G 1 (finsuppSingle_14 c) u := by
  rw [finsuppSingle_14, ← LevelLift.finsuppSingleEqFinsupp zero_ne_one]
  exact ⟨LevelLift.finsuppSingle_5 h hG hg, LevelLift.finsuppSingle_5 h hG hg.symm⟩

theorem addGt_18 (hq : O.Lift c γ q) (hg : ComputableIrreducibleCondition g) (s) :
    ComplIsComplStepRevData O g γ (contDiffAtInProof j s, c, c) (onePointZMod_11 q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, grImpl⟩ := finsuppSingleEqMatrixIdentity_2 h hG hq 1 s
  have d := matrixIdentityNeZero (1 : stableGLModPow p j) s
  refine ⟨d, (finsuppSingleIff h hG hg).2 mem, ?_⟩
  rw [grImpl, ← zeroNeOneFinsuppSingleEq h hG hg, (starIdentity O h hG g).shift (memInProof O h hG g hq.isBoundedWeight d).1]

def zModOnePoint_2 (O : LiftingModel D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (PrimeFieldClosure p)) : O.T.N.F :=
  frobeniusLimit p (onePointZMod_3 p) (fun v => O.Z.F γ (comapEqValuation (contDiffAtInProof j (0 : ZMod p)) (contDiffAtInProof j (1 : ZMod p)) (contDiffAtInProof j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem aevalIdentityIdentity_23 (s : OnePoint (ZMod p)) : zModOnePoint_2 O γ (onePointEmbedding p s) = aevalIdentity_3 O γ 1 (onePointZMod_26 p) s := by
  rw [zModOnePoint_2, mapInsertMapSingletonEq, memMapLeftInverseInvFunGt]
  refine memMapInvFunEq _ s fun v hvImpl => congrArg _ ?_
  simp only [onePointZMod_26, Finset.mem_insert, Finset.mem_singleton] at hvImpl
  rcases hvImpl with rfl | rfl | rfl
  · simp [comapEqValuation, zModEqOnePoint]
  · simp [comapEqValuation, evalIdentity_34]
  · exact (ite_eq_right (OnePoint.infty_ne_coe _)).trans (ite_eq_right (OnePoint.infty_ne_coe _))

theorem aevalEqAlgebraMap (hγ : IsBoundedWeight p γ) (hg : ComputableIrreducibleCondition g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ lamSubmodule : W.M.F}
    (h₀ : ComplIsComplStepRevData O g γ (contDiffAtInProof j (0 : ZMod p), a₀, b₀) u₀) (h₁ : ComplIsComplStepRevData O g γ (contDiffAtInProof j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : ComplIsComplStepRevData O g γ (contDiffAtInProof j OnePoint.infty, a₂, b₂) lamSubmodule) (ha : a₀ + a₁ + a₂ = e) (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ onePointZMod_3 p ∨ ∃ t, onePointEmbedding p t = s) :
    frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 u₀ u₁ lamSubmodule) s ∈ subInProof_15 G 1 ∧
      O.embed (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 u₀ u₁ lamSubmodule) s) = zModOnePoint_2 O γ s ⊞₂ e • V' O 1 := by
  have T := starIdentity O h hG g
  set d : OnePoint (PrimeFieldClosure p) → FpSpace p := comapEqValuation (contDiffAtInProof j (0 : ZMod p)) (contDiffAtInProof j (1 : ZMod p)) (contDiffAtInProof j OnePoint.infty)
  have all : ∀ v, ComplIsComplStepRevData O g γ (d v, comapEqValuation a₀ a₁ a₂ v, comapEqValuation b₀ b₁ b₂ v) (onePointZMod_8 u₀ u₁ lamSubmodule v) := fun v => by
    simp only [d, comapEqValuation, onePointZMod_8]
    split_ifs <;> assumption
  have mem := fun v (_ : v ∈ onePointZMod_3 p) => (all v).2.1
  have comapBoundZeroLeOneLe := fun v => memInProof O h hG g hγ (all v).1
  constructor
  · have := sumMembership_9 h hG mem s
    rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum, ← NNReal.coe_sum,
      ← NNReal.coe_sum, zModIdentity_52, zModIdentity_52, ha, hb] at this
    exact AtTopMatrixCondition.uMembership ((finsuppSingleIff h hG hg).1 this)
  have bot : O.embed (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 u₀ u₁ lamSubmodule) s) =
      frobeniusLimit p (onePointZMod_3 p) (fun v => O.embed (onePointZMod_8 u₀ u₁ lamSubmodule v)) s := by
    rw [mapInsertMapSingletonEq] at mem hs ⊢
    rcases hs with hs | ⟨t, rfl⟩
    exacts [cardMapLeOfEqGt h hG O cardIdentity_21.ge mem hs, memMapOfMemGt h hG O mem t]
  rw [bot, rangeConditionOnePointEq p _ _ _ s fun v _ => (all v).2.2,
    toNatIdentity T.hValueEqZero_7 fun v _ => RadialMetricAction.IdealIndRenameBindData.box T.hValueEqZero_7 (comapBoundZeroLeOneLe v).1 (T.keep.smul _),
    toNatIdentity T.hValueEqZero_2 fun v _ => (comapBoundZeroLeOneLe v).2, zModIdentity_52, zModIdentity_52, ha, hb, ← zeroNeOneFinsuppSingleEq h hG hg,
    ← T.shift (precInProof T.hValueEqZero_7 (fun v _ => (comapBoundZeroLeOneLe v).1) s)]
  rfl

end ArithmeticProofFramework.PrimePowerModules.InftyIsDenseTheory

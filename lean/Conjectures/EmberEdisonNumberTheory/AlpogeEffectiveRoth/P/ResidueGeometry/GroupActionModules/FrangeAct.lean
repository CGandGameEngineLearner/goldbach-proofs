module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.PrimeZModWittVectorStabData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.TorCell
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.SupportedEqSpanSingleCodisjointIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.FEqSubMembership

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry

section Modules
variable {p m : ℕ}
abbrev aevalIdentity_2 (v : VectorModPow p m) : subringInProof_5 p m := Submodule.span _ {v}
def subringInProof_44 (p m : ℕ) (k : ℕ →₀ ℤ) (c : ℤ) : subringInProof_5 p m := Finsupp.supported _ _ {l | k l = c}
def SubringSubmoduleSubfieldCondition (g : stableGLModPow p m) (k k' : ℕ →₀ ℤ) : Prop := ∀ c, valuationStrictBound g (subringInProof_44 p m k c) = subringInProof_44 p m k' c
def ConstantHAbcStatementCondition (k : ℕ →₀ ℤ) (N : subringInProof_5 p m) : Prop := N = ⨆ c, N ⊓ subringInProof_44 p m k c
def submoduleSubfieldZMod (a : ℕ) (u : VectorModPow p m) : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m :=
  LinearMap.id + (Finsupp.lapply a).smulRight (u.erase a)
theorem eraseIdentity_3 (a : ℕ) (u v : VectorModPow p m) : submoduleSubfieldZMod a u v = v + v a • u.erase a := rfl
theorem vIdentity_21 (a : ℕ) (u v : VectorModPow p m) : submoduleSubfieldZMod a (-u) (submoduleSubfieldZMod a u v) = v := by simp [eraseIdentity_3]
def submoduleInProof_42 (a : ℕ) (u : VectorModPow p m) : stableGLModPow p m :=
  ⟨{ submoduleSubfieldZMod a u with
      invFun := submoduleSubfieldZMod a (-u), left_inv := vIdentity_21 a u, right_inv := fun v => by simpa using vIdentity_21 a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change submoduleSubfieldZMod a u _ = _
      simp [eraseIdentity_3, Finsupp.single_eq_of_ne hl.ne]⟩
theorem submoduleEqErase (a : ℕ) (u v : VectorModPow p m) : (submoduleInProof_42 a u).1 v = v + v a • u.erase a := rfl
theorem submoduleIdentity_21 (a : ℕ) (u u' : VectorModPow p m) : submoduleInProof_42 a (u + u') = submoduleInProof_42 a u * submoduleInProof_42 a u' := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change _ = (submoduleInProof_42 a u).1 ((submoduleInProof_42 a u').1 v)
  simp only [submoduleEqErase, Finsupp.erase_add, smul_add, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_same,
    _root_.smul_zero, add_zero]
  abel
theorem submoduleEqZ (a : ℕ) : submoduleInProof_42 a (0 : VectorModPow p m) = 1 := Subtype.ext (LinearEquiv.ext fun v => by simp [submoduleEqErase])
theorem subgroupZModIff {a : ℕ} {v : VectorModPow p m} : v ∈ hyp (1 : stableGLModPow p m) a ↔ v a = 0 := SupportedIUnionMemFrangeTheory.subgroupZModIff_2
def continuousLinearMapProj (a : ℕ) : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m := LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def primrecGtUnpair_2 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : subringInProof_5 p m := aevalIdentity_2 (p ^ i • (basisVec a + s • basisVec b)) ⊔ aevalIdentity_2 (p ^ (i + 1) • basisVec b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

namespace SubfieldActSubgroupZModModulesData
def a : stableGLModPow p m →* subgroupInProof_17 (Ω.Sub Unit) := subgroupSub_2 X.act
theorem zModSubfieldEq (g : stableGLModPow p m) {N : subringInProof_5 p m} (h : ModulesCondition N) : X.a g • X.ζ N = X.ζ (valuationStrictBound g N) := X.zMod_5 g N h
def subfieldInProof_8 (g : stableGLModPow p m) (N : MatrixZModCondition Ω) : MatrixZModCondition Ω := N.map (X.act.coneStep g)
theorem torEqSubfield (g : stableGLModPow p m) (N : MatrixZModCondition Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.a g * subgroupSub (N.tor p D t) = subgroupSub ((X.subfieldInProof_8 g N).tor p D t) * X.a g := by
  rw [a, subgroupSubIdentity, N.unitsEqTor (X.act.coneStep g)]; rfl
theorem subfieldGt {g : stableGLModPow p m} {N : MatrixZModCondition Ω} {y : ℕ → ι → Ω.F} (h : AtTopOfForallCondition N p y) :
    AtTopOfForallCondition (X.subfieldInProof_8 g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (MatrixZModCondition.TorCondition.isHomogeneousIff_2 (X.act.coneStep g)).2 (hD i)

theorem bGtTop {A A' : subringInProof_5 p m} (hA : A.FG) (hA' : AtTopCondition_4 A') (h : IsCompl A A') : L2Filtration.IsOpposite (X.ζ A) (X.ζ A') :=
  X.bGt.toSubfieldSubringMassModulesData.topInProof (.inl hA) (.inr hA') h
def oneLtLog {A A' : subringInProof_5 p m} (hA : A.FG) (hA' : AtTopCondition_4 A') (h : IsCompl A A') : MatrixZModCondition Ω := ⟨_, _, X.bGtTop hA hA' h⟩
theorem hAInProof {A A' N : subringInProof_5 p m} (hA : A.FG) (hA' : AtTopCondition_4 A') (h : IsCompl A A') (hN : ModulesCondition N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.oneLtLog hA hA' h).DifferentiableOnIccCondition (X.ζ N) := X.bGt.toSubfieldSubringMassModulesData.comapBound hA hA' h hN e
theorem aevalIdentityIdentity_11 {N N' : subringInProof_5 p m} (h : ModulesCondition N) (h' : ModulesCondition N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' := (X.bGt.toSubfieldSubringMassModulesData.modHNEq h h' d).symm
private theorem aevalIdentityIdentity_61 {a : ℕ} {v w : VectorModPow p m} (hvImpl : v a = 1) (hw : w a = 1) :
    (X.ζ (aevalIdentity_2 v)).rankMeasure = (X.ζ (aevalIdentity_2 w)).rankMeasure := by
  have topInProof := fun {v : VectorModPow p m} (h : v a = 1) =>
    X.bGtTop (Submodule.fg_span_singleton v) (SupportedIUnionMemFrangeTheory.subgroupZMod_11 a) (SupportedIUnionMemFrangeTheory.isComplSubmodule h)
  rw [(topInProof hvImpl).symm.castGtNeSec, (topInProof hw).symm.castGtNeSec]
theorem aevalIdentityIdentity_27 {a : ℕ} {v : VectorModPow p m} (h : v a = 1) : (X.ζ (aevalIdentity_2 v)).rankMeasure = (X.ζ (aevalIdentity_2 (basisVec 0))).rankMeasure := by
  rcases eq_or_ne a 0 with rfl | ne
  · exact X.aevalIdentityIdentity_61 h (by simp)
  · exact (X.aevalIdentityIdentity_61 (w := basisVec 0 + basisVec a) h (by simp [ne])).trans (X.aevalIdentityIdentity_61 (a := 0) (by simp [ne]) (by simp))
theorem aevalIdentityEqZero_2 (c : ℝ) : (X.ζ (aevalIdentity_2 (basisVec 0))).rankMeasure {c} = 0 := by
  have fg : (aevalIdentity_2 (basisVec 0 : VectorModPow p m)).FG := Submodule.fg_span_singleton _
  refine X.bGt.subInProof_2 (.inl fg) (fun h0 => ?_) c
  have len : logbToAddSubgroup (aevalIdentity_2 (basisVec 0 : VectorModPow p m)) ⊥ = (m + 1 : ℕ) := by
    rw [aevalIdentity_2, ← addEqSpan]
    exact botEqI (finrankIdentity_4 1 0) le_rfl
  have sq := X.bGt.toSubfieldSubringMassModulesData.powEqBot fg
  rw [h0, len, valueEqZero_8, zero_pow two_ne_zero] at sq
  exact (mul_pos X.bGt.pos (by positivity)).ne sq

theorem cellIff : ∃ C : MeasurableSpaceMeasureFinCellData (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (aevalIdentity_2 (basisVec l))).step c ∧ C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.bGt.toSubfieldSubringMassModulesData.spanGt_3 1).cellIff.imp fun _ h => h.1
def C : MeasurableSpaceMeasureFinCellData (ℕ → ℝ) (Ω.Sub Unit) := X.cellIff.choose
def _root_.ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem cellEqAevalIdentity (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (aevalIdentity_2 (basisVec l))).step c :=
  (X.cellIff.choose_spec l c).1
private theorem cellEqStep_2 (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.cellIff.choose_spec l c).2
private theorem lEqZero : natDegreeNeEval 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem matrixIdentity_396 (a : ℕ) : natDegreeNeEval (Finsupp.single a 1) = fun x => x a := by
  funext x
  simp [natDegreeNeEval]
private theorem addEqBox (k k' : ℕ →₀ ℤ) : natDegreeNeEval (k + k') = natDegreeNeEval k + natDegreeNeEval k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) (by simp [add_mul])
private theorem smulApplyAddApplyEq (c : ℤ) (k : ℕ →₀ ℤ) : natDegreeNeEval (c • k) = fun x => c * natDegreeNeEval k x := by
  funext x
  rw [natDegreeNeEval, Finsupp.sum_smul_index' (by simp), natDegreeNeEval, Finsupp.mul_sum]
  simp [mul_assoc]
private theorem measurableSumMeasurablePiApplyEq (k : ℕ →₀ ℤ) : natDegreeNeEval (-k) = -natDegreeNeEval k := by
  funext x
  simpa using congrFun (smulApplyAddApplyEq (-1) k) x
theorem measurableSumMeasurablePiApply (k : ℕ →₀ ℤ) : SubMeasurableMemCellData X.C (natDegreeNeEval k) :=
  ⟨Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_mul _, memLp_finsetSum _ fun l _ =>
    (MeasurableSetIciMeasureRealComplTheory.memLpInProof_3 X.C (measurable_pi_apply l) (X.cellEqAevalIdentity l)).const_mul _⟩
def powBoundInProof_16 (k : ℕ →₀ ℤ) : MatrixZModCondition Ω := subMembershipMem (X.measurableSumMeasurablePiApply k)
def nlImpl (a : ℕ) : MatrixZModCondition Ω := X.powBoundInProof_16 (Finsupp.single a 1)
private theorem powBoundIdentity_6 {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : natDegreeNeEval k = f) (hf : SubMeasurableMemCellData X.C f) : X.powBoundInProof_16 k = subMembershipMem hf := by
  subst e
  rfl
private theorem submoduleIdentity_134 (a : ℕ) :
    X.nlImpl a = X.oneLtLog (Submodule.fg_span_singleton (basisVec a)) (SupportedIUnionMemFrangeTheory.subgroupZMod_11 a) (SupportedIUnionMemFrangeTheory.isComplSubmodule (by simp)) :=
  (X.powBoundIdentity_6 (matrixIdentity_396 a) (matrixIdentity_396 a ▸ X.measurableSumMeasurablePiApply _)).trans (nIdentity_8 _ (X.cellEqAevalIdentity a) (X.cellEqStep_2 a))
private theorem powBoundIdentity_9 (k k' : ℕ →₀ ℤ) :
    (X.powBoundInProof_16 (k + k')).up = (X.powBoundInProof_16 k).up ⊞₂ (X.powBoundInProof_16 k').up ∧ (X.powBoundInProof_16 (k + k')).totalDegreeIffEval = (X.powBoundInProof_16 k).totalDegreeIffEval ⊞₂ (X.powBoundInProof_16 k').totalDegreeIffEval := by
  rw [X.powBoundIdentity_6 (addEqBox k k') ((X.measurableSumMeasurablePiApply k).add (X.measurableSumMeasurablePiApply k'))]
  have e := (X.measurableSumMeasurablePiApply k).mem.toLp_add (X.measurableSumMeasurablePiApply k').mem
  exact ⟨(congrArg X.C.subMembership e).trans (X.C.subMembershipIdentity _ _),
    (congrArg (fun f => X.C.subMembership (-f)) e).trans ((congrArg X.C.subMembership (neg_add _ _)).trans (X.C.subMembershipIdentity _ _))⟩
private theorem powBoundIdentity_5 : (X.powBoundInProof_16 0).up = 0 ∧ (X.powBoundInProof_16 0).totalDegreeIffEval = 0 := by
  rw [X.powBoundIdentity_6 lEqZero ⟨measurable_zero, .zero⟩]
  exact ⟨X.C.subMembershipEqZero, (congrArg X.C.subMembership neg_zero).trans X.C.subMembershipEqZero⟩
theorem aevalIdentityIdentity_2 (a : ℕ) : (X.nlImpl a).up = X.ζ (aevalIdentity_2 (basisVec a)) := congrArg MatrixZModCondition.up (X.submoduleIdentity_134 a)
theorem submoduleIdentityPowBoundEq (a : ℕ) : (X.nlImpl a).totalDegreeIffEval = X.ζ (hyp 1 a) := congrArg MatrixZModCondition.totalDegreeIffEval (X.submoduleIdentity_134 a)
private theorem powBoundIdentity_10 (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.powBoundInProof_16 k).up = X.ζ (SupportedIUnionMemFrangeTheory.co p m s) ∧ (X.powBoundInProof_16 k).totalDegreeIffEval = X.ζ (SupportedIUnionMemFrangeTheory.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext (by simpa using hk)
    simpa [SupportedIUnionMemFrangeTheory.co, X.bGt.bot, X.bGt.top] using X.powBoundIdentity_5
  | insert a s ha ih =>
    have split : k = Finsupp.single a 1 + k.erase a := by
      rw [← show k a = 1 by simp [hk], Finsupp.single_add_erase]
    obtain ⟨up, totalDegreeIffEval⟩ := ih (k := k.erase a) fun l => by
      rcases eq_or_ne l a with rfl | ne
      · simp [ha]
      · simp [hk, ne]
    have sub : ({a} : Set ℕ) ⊆ (s : Set ℕ)ᶜ := by simpa using ha
    rw [split, (X.powBoundIdentity_9 _ _).1, (X.powBoundIdentity_9 _ _).2, up, totalDegreeIffEval, ← nlImpl, aevalIdentityIdentity_2, submoduleIdentityPowBoundEq, aevalIdentity_2, SupportedIUnionMemFrangeTheory.submoduleIdentity_68, SupportedIUnionMemFrangeTheory.subgroupZModEqFinsupp,
      Finset.coe_insert, Set.insert_eq, Set.compl_union]
    constructor
    · rw [SupportedIUnionMemFrangeTheory.co, SupportedIUnionMemFrangeTheory.co, SupportedIUnionMemFrangeTheory.co, Finsupp.supported_union]
      exact X.bGt.toSubfieldSubringMassModulesData.modHNEq (.inl (by simpa using SupportedIUnionMemFrangeTheory.finsuppSupportedEqSpanSingle {a})) (.inl (SupportedIUnionMemFrangeTheory.finsuppSupportedEqSpanSingle s))
        (Finsupp.disjoint_supported_supported (Set.subset_compl_iff_disjoint_right.1 sub))
    · rw [SupportedIUnionMemFrangeTheory.co, SupportedIUnionMemFrangeTheory.co, SupportedIUnionMemFrangeTheory.co, Finsupp.supported_inter]
      exact X.bGt.toSubfieldSubringMassModulesData.modHNEq_2 (.inr (SupportedIUnionMemFrangeTheory.cofiniteEqAtTopSubset (by simp))) (.inr (SupportedIUnionMemFrangeTheory.cofiniteEqAtTopSubset (by simp)))
        ((SupportedIUnionMemFrangeTheory.isComplInProof_2 {a}).symm.codisjoint.mono_right (Finsupp.supported_mono sub))
theorem powBoundEqSubring (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.powBoundInProof_16 k).up = X.ζ (subringInProof_44 p m k 1) ∧ (X.powBoundInProof_16 k).totalDegreeIffEval = X.ζ (subringInProof_44 p m k 0) := by
  have one : {l | k l = 1} = (s : Set ℕ) := by
    ext l
    simp [hk]
  have zero : {l | k l = 0} = (s : Set ℕ)ᶜ := by
    ext l
    simp [hk]
  rw [subringInProof_44, subringInProof_44, one, zero]
  exact X.powBoundIdentity_10 s hk
theorem mvPolynomialIdentity_33 : X.mvPolynomialInProof_3 0 = X.nlImpl 0 := MatrixZModCondition.ext (by simp [aevalIdentityIdentity_2, mvPolynomialInProof_3]) (X.submoduleIdentityPowBoundEq 0).symm
theorem powBoundIdentity (k : ℕ →₀ ℤ) : X.powBoundInProof_16 (-k) = (X.powBoundInProof_16 k).existsCharZeroIsAlgClosed := by
  rw [X.powBoundIdentity_6 (measurableSumMeasurablePiApplyEq k) ⟨(X.measurableSumMeasurablePiApply k).measurableGtENNReal.neg, (X.measurableSumMeasurablePiApply k).mem.neg⟩]
  have e := (X.measurableSumMeasurablePiApply k).mem.toLp_neg
  exact MatrixZModCondition.ext (congrArg X.C.subMembership e) ((congrArg (fun f => X.C.subMembership (-f)) e).trans (congrArg X.C.subMembership (neg_neg _)))
theorem powBoundInProof_86 (k k' : ℕ →₀ ℤ) : (X.powBoundInProof_16 k).DifferentiableOnIccCondition (X.powBoundInProof_16 k').up ∧ (X.powBoundInProof_16 k).DifferentiableOnIccCondition (X.powBoundInProof_16 k').totalDegreeIffEval :=
  ⟨X.C.subMembership_11 _ _, X.C.subMembership_11 _ _⟩
private theorem powBoundIdentity_11 (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((SupportedIUnionMemFrangeTheory.co p m {l | k l = c}).FG ∧ AtTopCondition_4 (SupportedIUnionMemFrangeTheory.co p m {l | k l = c}ᶜ)) ∧
    (X.powBoundInProof_16 (SupportedIUnionMemFrangeTheory.adjoinEqTop k c)).up = X.ζ (SupportedIUnionMemFrangeTheory.co p m {l | k l = c}) ∧
      (X.powBoundInProof_16 (SupportedIUnionMemFrangeTheory.adjoinEqTop k c)).totalDegreeIffEval = X.ζ (SupportedIUnionMemFrangeTheory.co p m {l | k l = c}ᶜ) := by
  have e : {l | k l = c} = (k.support.filter (k · = c) : Set ℕ) := by
    ext l
    simpa using fun h => h ▸ hc
  have mem : ∀ l, l ∈ k.support.filter (k · = c) ↔ k l = c := fun l => (Set.ext_iff.1 e l).symm
  rw [e]
  exact ⟨⟨SupportedIUnionMemFrangeTheory.finsuppSupportedEqSpanSingle _, SupportedIUnionMemFrangeTheory.cofiniteEqAtTopSubset (by rw [compl_compl]; exact Finset.finite_toSet _)⟩,
    X.powBoundIdentity_10 _ fun l => by simp only [SupportedIUnionMemFrangeTheory.finsuppMapRangeApplyEq k hc, mem]⟩
private def addSubgroupInProof_40 (z : Ω.F) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | (X.powBoundInProof_16 k).DifferentiableOnIccCondition z}
  zero_mem' := by
    change L2Filtration.PairingsCancelOnSteps _ _ z
    rw [X.powBoundIdentity_5.1, X.powBoundIdentity_5.2]
    exact fun a => by simp [L2Filtration.PairingsCancelAt]
  add_mem' {k k'} h h' := by
    change L2Filtration.PairingsCancelOnSteps _ _ z
    rw [(X.powBoundIdentity_9 k k').1, (X.powBoundIdentity_9 k k').2]
    exact (X.powBoundInProof_16 k').topInProof.boxHz (X.powBoundInProof_16 k).topInProof (X.powBoundInProof_86 k' k).1 (X.powBoundInProof_86 k' k).2 h' h
  neg_mem' {k} h := by
    change (X.powBoundInProof_16 (-k)).DifferentiableOnIccCondition z
    rw [powBoundIdentity]
    exact L2Filtration.PairingsCancelOnSteps.symm h
theorem powBoundInProof_24 {k : ℕ →₀ ℤ} {N : subringInProof_5 p m} (h : ModulesCondition N) (e : ConstantHAbcStatementCondition k N) : (X.powBoundInProof_16 k).DifferentiableOnIccCondition (X.ζ N) := by
  have mem : ∑ c ∈ k.frange, c • SupportedIUnionMemFrangeTheory.adjoinEqTop k c ∈ X.addSubgroupInProof_40 (X.ζ N) := sum_mem fun c hc => zsmul_mem (by
    obtain ⟨⟨fg, cof⟩, up, totalDegreeIffEval⟩ := X.powBoundIdentity_11 k (Finsupp.mem_frange.1 hc).1
    change L2Filtration.PairingsCancelOnSteps _ _ _
    rw [up, totalDegreeIffEval]
    exact X.hAInProof fg cof (SupportedIUnionMemFrangeTheory.isComplInProof_2 _) h (SupportedIUnionMemFrangeTheory.nIdentity_14 e c)) c
  rwa [SupportedIUnionMemFrangeTheory.sumEqCountP k subset_rfl] at mem
theorem powBoundInProof_116 (k k' : ℕ →₀ ℤ) (f : ℝ → PrimeFieldClosure p) : (X.powBoundInProof_16 k).CommuteIsHomogeneousCondition ((X.powBoundInProof_16 k').instMulIdentityCard f) :=
  MatrixZModCondition.topStabIff (X.powBoundInProof_86 k k').1 (X.powBoundInProof_86 k k').2 f
private def addSubgroupInProof_37 (g : stableGLModPow p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.subfieldInProof_8 g (X.powBoundInProof_16 q.1) = X.powBoundInProof_16 q.2}
  zero_mem' := MatrixZModCondition.ext ((congrArg (X.act.linearMapIff g) X.powBoundIdentity_5.1).trans ((X.act.valueEqZero_66 g).trans X.powBoundIdentity_5.1.symm))
    ((congrArg (X.act.linearMapIff g) X.powBoundIdentity_5.2).trans ((X.act.valueEqZero_66 g).trans X.powBoundIdentity_5.2.symm))
  add_mem' {q q'} h h' := by
    have up : ∀ {N N'}, X.subfieldInProof_8 g N = N' → X.act.linearMapIff g N.up = N'.up := congrArg MatrixZModCondition.up
    have totalDegreeIffEval : ∀ {N N'}, X.subfieldInProof_8 g N = N' → X.act.linearMapIff g N.totalDegreeIffEval = N'.totalDegreeIffEval := congrArg MatrixZModCondition.totalDegreeIffEval
    refine MatrixZModCondition.ext ?_ ?_
    · change X.act.linearMapIff g (X.powBoundInProof_16 (q.1 + q'.1)).up = (X.powBoundInProof_16 (q.2 + q'.2)).up
      rw [(X.powBoundIdentity_9 _ _).1, (X.powBoundIdentity_9 _ _).1, X.act.continuousContinuousEq, up h, up h']
    · change X.act.linearMapIff g (X.powBoundInProof_16 (q.1 + q'.1)).totalDegreeIffEval = (X.powBoundInProof_16 (q.2 + q'.2)).totalDegreeIffEval
      rw [(X.powBoundIdentity_9 _ _).2, (X.powBoundIdentity_9 _ _).2, X.act.continuousContinuousEq, totalDegreeIffEval h, totalDegreeIffEval h']
  neg_mem' {q} h := by
    change X.subfieldInProof_8 g (X.powBoundInProof_16 (-q.1)) = X.powBoundInProof_16 (-q.2)
    rw [powBoundIdentity, powBoundIdentity]
    exact congrArg MatrixZModCondition.existsCharZeroIsAlgClosed h
private theorem addSubgroupMembership_19 {g : stableGLModPow p m} {k k' : ℕ →₀ ℤ} (h : SubringSubmoduleSubfieldCondition g k k') (c : ℤ) :
    (SupportedIUnionMemFrangeTheory.adjoinEqTop k c, SupportedIUnionMemFrangeTheory.adjoinEqTop k' c) ∈ X.addSubgroupInProof_37 g := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [SupportedIUnionMemFrangeTheory.valueEqZero_113, SupportedIUnionMemFrangeTheory.valueEqZero_113]
    exact zero_mem _
  obtain ⟨⟨fg, cof⟩, up, totalDegreeIffEval⟩ := X.powBoundIdentity_11 k hc
  obtain ⟨-, up', hAddEqCastLe⟩ := X.powBoundIdentity_11 k' hc
  have off : valuationStrictBound g (SupportedIUnionMemFrangeTheory.co p m {l | k l = c}ᶜ) = SupportedIUnionMemFrangeTheory.co p m {l | k' l = c}ᶜ := by
    rw [SupportedIUnionMemFrangeTheory.finsuppSupportedIUnionNe, SupportedIUnionMemFrangeTheory.finsuppSupportedIUnionNe, valuationStrictBound, Submodule.map_iSup]
    exact iSup_congr fun c' => h c'
  refine MatrixZModCondition.ext ?_ ?_
  · change X.act.linearMapIff g (X.powBoundInProof_16 (SupportedIUnionMemFrangeTheory.adjoinEqTop k c)).up = (X.powBoundInProof_16 (SupportedIUnionMemFrangeTheory.adjoinEqTop k' c)).up
    rw [up, up', X.zMod_5 g _ (.inl fg)]
    exact congrArg X.ζ (h c)
  · change X.act.linearMapIff g (X.powBoundInProof_16 (SupportedIUnionMemFrangeTheory.adjoinEqTop k c)).totalDegreeIffEval = (X.powBoundInProof_16 (SupportedIUnionMemFrangeTheory.adjoinEqTop k' c)).totalDegreeIffEval
    rw [totalDegreeIffEval, hAddEqCastLe, X.zMod_5 g _ (.inr cof), off]
theorem subfieldEqPowBound {g : stableGLModPow p m} {k k' : ℕ →₀ ℤ} (h : SubringSubmoduleSubfieldCondition g k k') : X.subfieldInProof_8 g (X.powBoundInProof_16 k) = X.powBoundInProof_16 k' := by
  have mem : ∑ c ∈ k.frange ∪ k'.frange, c • (SupportedIUnionMemFrangeTheory.adjoinEqTop k c, SupportedIUnionMemFrangeTheory.adjoinEqTop k' c) ∈ X.addSubgroupInProof_37 g :=
    sum_mem fun c _ => zsmul_mem (X.addSubgroupMembership_19 h c) c
  have e : ∑ c ∈ k.frange ∪ k'.frange, c • (SupportedIUnionMemFrangeTheory.adjoinEqTop k c, SupportedIUnionMemFrangeTheory.adjoinEqTop k' c) = (k, k') :=
    Prod.ext (Prod.fst_sum.trans (SupportedIUnionMemFrangeTheory.sumEqCountP k Finset.subset_union_left))
      (Prod.snd_sum.trans (SupportedIUnionMemFrangeTheory.sumEqCountP k' Finset.subset_union_right))
  rwa [e] at mem
theorem subfieldEqMvPolynomial_2 {g : stableGLModPow p m} (h : valuationStrictBound g (hyp 1 0) = hyp 1 0) {u : VectorModPow p m} (hu : g.1 (basisVec 0) = basisVec 0 + u.erase 0)
    (v : VectorModPow p m) : X.subfieldInProof_8 g (X.mvPolynomialInProof_3 v) = X.mvPolynomialInProof_3 (u + g.1 (v.erase 0)) := by
  have off : g.1 (v.erase 0) 0 = 0 :=
    subgroupZModIff.1 (h.le (Submodule.mem_map_of_mem (subgroupZModIff.2 Finsupp.erase_same)))
  have e : g.1 (basisVec 0 + v.erase 0) = basisVec 0 + (u + g.1 (v.erase 0)).erase 0 := by
    rw [map_add, hu, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 _) (by simpa using off), add_assoc]
  refine MatrixZModCondition.ext ?_ ?_
  · refine (X.zMod_5 g _ (.inl (Submodule.fg_span_singleton _))).trans (congrArg X.ζ ?_)
    rw [valuationStrictBound, Submodule.map_span, Set.image_singleton]
    exact congrArg aevalIdentity_2 e
  · exact (X.zMod_5 g _ (.inr (SupportedIUnionMemFrangeTheory.subgroupZMod_11 0))).trans (congrArg X.ζ h)
theorem mvPolynomialInProof_196 (v : VectorModPow p m) {N : subringInProof_5 p m} (h : ModulesCondition N) (hN : N ≤ hyp 1 0) : (X.mvPolynomialInProof_3 v).DifferentiableOnIccCondition (X.ζ N) :=
  X.bGt.toSubfieldSubringMassModulesData.comapBoundHA (Submodule.fg_span_singleton _) (SupportedIUnionMemFrangeTheory.subgroupZMod_11 0) (SupportedIUnionMemFrangeTheory.isComplSubmodule (by simp)) h (.inr hN)

variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem powBoundInProof_167 (h : AtTopOfForallCondition (X.powBoundInProof_16 k) p y) (h' : AtTopOfForallCondition (X.powBoundInProof_16 k') p y) : AtTopOfForallCondition (X.powBoundInProof_16 (k + k')) p y := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.powBoundIdentity_6 (addEqBox k k') ((X.measurableSumMeasurablePiApply k).add (X.measurableSumMeasurablePiApply k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i => measurableFstMeasurableSnd _ _ (hD.1 i) (hD.2 i)⟩
theorem powBoundInProof_180 (h : AtTopOfForallCondition (X.powBoundInProof_16 k) p y) : AtTopOfForallCondition (X.powBoundInProof_16 (-k)) p y := X.powBoundIdentity k ▸ h.existsCharZeroIsAlgClosed
theorem powBoundGt (h : AtTopOfForallCondition (X.powBoundInProof_16 k) p y) (h' : AtTopOfForallCondition (X.powBoundInProof_16 k') p y) (t : ι → (PrimeFieldClosure p)ˣ) :
    AtTopCondition p (fun D i => subgroupSub ((X.powBoundInProof_16 (k + k')).tor p D (t i)) • y D i)
      fun D i => subgroupSub ((X.powBoundInProof_16 k).tor p D (t i) * (X.powBoundInProof_16 k').tor p D (t i)) • y D i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.powBoundIdentity_6 (addEqBox k k') ((X.measurableSumMeasurablePiApply k).add (X.measurableSumMeasurablePiApply k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i =>
    torInProof _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem powBoundGtY {y : Ω.F} (e : ℕ) (h : AtTopOfForallCondition (X.powBoundInProof_16 ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    AtTopOfForallCondition (X.powBoundInProof_16 k) p fun _ (_ : Unit) => y := by
  have algebraMapIdentity_21 : natDegreeNeEval ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * natDegreeNeEval k x := by
    rw [smulApplyAddApplyEq]
    norm_cast
  rw [X.powBoundIdentity_6 algebraMapIdentity_21 ((X.measurableSumMeasurablePiApply k).mul _)] at h
  obtain ⟨c, h⟩ := h
  obtain ⟨D₀, h⟩ := eventually_atTop.1 h
  refine ⟨c * (p : ℝ) ^ e, (eventually_ge_atTop (D₀ + e)).mono fun D hD i => ?_⟩
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hD)
  exact powNeZeroMeasurableId _ (Fact.out : p.Prime).ne_zero e (h D (le_of_add_le_add_right hD) i)
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules

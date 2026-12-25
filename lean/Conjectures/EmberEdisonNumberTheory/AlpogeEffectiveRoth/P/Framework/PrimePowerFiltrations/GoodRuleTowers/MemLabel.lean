module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LogMeasureWeights.IntervalIndicatorWeights.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.Shift
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.SubgroupZModOnePointZModPairAddData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

theorem spanIdentity_14 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (u : ℕ → X) :
    boxSum ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  have perm := Finset.toList_insert (a := 0) (s := ({1} : Finset ℕ)) (by simp)
  rw [Finset.toList_singleton] at perm
  rcases List.perm_pair.1 perm with e | e <;> simp [boxSum, e, boxMidIdentityEq]
abbrev finsuppSingle_14 (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)
private theorem finsuppSingleIdentity_11 (ϱ : ℝ≥0) (i : ℕ) : finsuppSingle_14 ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := by
  rcases i with _ | _ | i <;> simp
abbrev matrixIdentity_10 (g : stableGLModPow p j) (s : OnePoint (ZMod p)) : FpSpace p := onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) s
abbrev onePointZMod_11 (q y : PrimePowerFiltrationRule W (j + 1)) (g : stableGLModPow p j) : OnePoint (ZMod p) → W.M.F := lab q y (evenForm (column g 0)) (evenForm (column g 1))
theorem matrixIdentityNeZero (g : stableGLModPow p j) (s) : matrixIdentity_10 g s ≠ 0 := valueNeZero_60 (linearIndependentZMod g) s
theorem AtTopMatrixCondition.uMembership {g : stableGLModPow p j} {β} {u : W.M.F} (hu : AtTopMatrixCondition G g β u) : u ∈ subInProof_15 G g := subset_closure ⟨β, hu⟩

variable [W.IsDense] (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
abbrev V' (g : stableGLModPow p j) : O.T.N.F := O.G' (column g 0) ⊞₂ O.G' (column g 1)
abbrev finrankIdentityLowRange (g : stableGLModPow p j) : O.T.N.F → Prop := KeepCondition (O.G' (column g 0)) (O.lowRange g 0) (O.G' (column g 1)) (O.lowRange g 1)
include h hG
theorem eqvInProof_17 : Eqv (G.up (j + 1)) := (hG.matrixGtIndicatorBase h j.le_succ).1.eqv
theorem starIdentity (g : stableGLModPow p j) : KeepKeepData (O.G' (column g 0)) (O.lowRange g 0) (O.G' (column g 1)) (O.lowRange g 1) :=
  ⟨(O.finrankIdentityEqZero h hG g 0).1, (O.finrankIdentityEqZero h hG g 1).1,
    ((O.finrankIdentityEqZero h hG g 0).1.sEqStep _).1 ((O.finrankIdentityEqZero h hG g 0).2 _ (depDependsOn (eqvInProof_17 h hG) g)).1⟩
theorem memInProof (g : stableGLModPow p j) {γ} (hγ : IsBoundedWeight p γ) {d : FpSpace p} (hd : d ≠ 0) : finrankIdentityLowRange O g (O.Z.F γ d) :=
  ⟨((O.finrankIdentityEqZero h hG g 0).1.sEqStep _).1 (O.finrankIdentityEqZero_2 h hG hγ g 0 hd).1,
    ((O.finrankIdentityEqZero h hG g 1).1.sEqStep _).1 (O.finrankIdentityEqZero_2 h hG hγ g 1 hd).1⟩
theorem topEqMatrix {y : W.M.F} (hy : SubmoduleDependsOnCondition p j y) : finrankIdentityLowRange O 1 (O.embed y) :=
  ⟨((O.finrankIdentityEqZero h hG 1 0).1.sEqStep _).1 ((O.finrankIdentityEqZero h hG 1 0).2 _ (SubmoduleDependsOnCondition.existsMvPolynomialAeval hy 0)).1,
    ((O.finrankIdentityEqZero h hG 1 1).1.sEqStep _).1 ((O.finrankIdentityEqZero h hG 1 1).2 _ (SubmoduleDependsOnCondition.existsMvPolynomialAeval hy 1)).1⟩
theorem liftGtAdd (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.liftInProof_2 h hG).smul h hG ϱ
private theorem setoidEq (g : stableGLModPow p j) : V' O g = O.embed (columnBoxSum G g {0, 1}) := by
  rw [columnBoxSum, spanIdentity_14]
  exact (distIdentity_9 h hG O.T (AtTopMatrixCondition.uMembership ((O.liftInProof_2 h hG).finsuppSingle_2 h hG g 0))
    (AtTopMatrixCondition.uMembership ((O.liftInProof_2 h hG).finsuppSingle_2 h hG g 1))).2.1.symm
theorem powEqMul_25 (g : stableGLModPow p j) : radius (V' O g) ^ 2 = 2 * (j * windowMass η) := by
  have one : ∀ i, radius (O.G' (column g i)) ^ 2 = j * windowMass η := fun i => by
    have mem := AtTopMatrixCondition.uMembership ((O.liftInProof_2 h hG).finsuppSingle_2 h hG g i)
    rw [← matrixEqPow, (distIdentity_9 h hG O.T mem mem).2.2, (O.liftInProof_2 h hG).conePairing_up_eq _ (submoduleZModFinrankIdentity_6 g i), NNReal.coe_one, one_mul]
  rw [powEqMatrix, one, one, ((O.finrankIdentityEqZero h hG g 0).2 _ (depDependsOn (eqvInProof_17 h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltrationRule W (j + 1)}
theorem finsuppSingleEqMatrixIdentity (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (g : stableGLModPow p j) (s) : AtTopMatrixCondition G g (finsuppSingle_14 ϱ) (onePointZMod_11 q q' g s) ∧
    O.embed (onePointZMod_11 q q' g s) = O.Z.F γ (matrixIdentity_10 g s) ⊞₂ O.Z.F γ' (matrixIdentity_10 g (onePointZMod_15 s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', f⟩ := fieldIdentityEqCoord g s
  have m := hq.finsuppSingle_2 h hG g' 0
  have m' := hq'.finsuppSingle_2 h hG g' 1
  have ind := linearIndependentZMod g'
  rw [onePointZMod_11, lab, ← f.line, ← f.hSubmoduleZModIdentity]
  refine ⟨(m.box h hG m').congr h hG (onesFinsuppEq h hG g' g _ _ f.span ϱ _ _ (finsuppSingleIdentity_11 ϱ) (finsuppSingleIdentity_11 ϱ)), ?_⟩
  rw [LiftingModel.embed, (distIdentity_9 h hG O.T (AtTopMatrixCondition.uMembership m) (AtTopMatrixCondition.uMembership m')).2.1]
  refine (congrArg₂ _ (hq.submoduleZModEqZMod h hG (ind.ne_zero 0)) (hq'.submoduleZModEqZMod h hG (ind.ne_zero 1))).trans ?_
  refine ((starIdentity O h hG g').shiftElimEq (memInProof O h hG g' hq.isBoundedWeight (ind.ne_zero 0))
    (memInProof O h hG g' hq'.isBoundedWeight (ind.ne_zero 1)) ϱ).trans ?_
  rw [setoidEq O h hG, ← leSuccSubgroupZModEq h hG g' g _ _ f.span, ← setoidEq O h hG, matrixIdentity_10, matrixIdentity_10, ← f.hZModIdentity_5, ← f.hZModIdentity_4]
  rfl
theorem finsuppSingleEqMatrixIdentity_2 (hq : O.Lift ϱ γ q) (g : stableGLModPow p j) (s) :
    AtTopMatrixCondition G g (finsuppSingle_14 ϱ) (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.embed (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (matrixIdentity_10 g s) ⊞₂ ϱ • V' O g := by
  simpa only [valueEqZero_25 _ (matrixIdentityNeZero g _), boxEqTop] using finsuppSingleEqMatrixIdentity h hG hq (liftGtAdd O h hG ϱ) g s
abbrev aevalIdentity_3 (O : LiftingModel D η l G) (γ : ℝ → ℝ≥0) (g : stableGLModPow p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := fibZMod p C fun v => O.Z.F γ (matrixIdentity_10 g v)
theorem aevalIdentity_75 (hγ : IsBoundedWeight p γ) (g : stableGLModPow p j) (C) (s) : finrankIdentityLowRange O g (aevalIdentity_3 O γ g C s) :=
  (starIdentity O h hG g).boxKeep (fun v _ => memInProof O h hG g hγ (matrixIdentityNeZero g v)) s
theorem addEqAevalIdentity (hq : O.Lift ϱ γ q) (g : stableGLModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    fibZMod p C (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g) s ∈ subInProof_15 G g ∧
    O.embed (fibZMod p C (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g) s) =
      aevalIdentity_3 O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (finsuppSingleEqMatrixIdentity_2 h hG hq g v).1
  refine ⟨AtTopMatrixCondition.uMembership (AtTopMatrixCondition.ringHomBound h hG C mem s), (labEqCard h hG O.T C mem s).trans ?_⟩
  rw [memMapInvFunEq C s fun v _ => (finsuppSingleEqMatrixIdentity_2 h hG hq g v).2]
  exact (starIdentity O h hG g).cardIdentity_31 (fun v _ => memInProof O h hG g hq.isBoundedWeight (matrixIdentityNeZero g v)) ϱ s
theorem split (hq : O.Lift ϱ γ q) (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, SubmoduleDependsOnCondition p j (y v)) (s) :
    fibZMod p C (fun v => onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      fibZMod p C (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ fibZMod p C y s := by
  have T := starIdentity O h hG 1
  have valuationBound := fun v => (finsuppSingleEqMatrixIdentity_2 h hG hq 1 v).1
  have my := fun v hvImpl => subgroupMono h hG 1 (hy v hvImpl)
  have hValuationBoundIdentity_3 := fun v hvImpl => (valuationBound v).box h hG (my v hvImpl)
  have instFintypeInProof := fun v => memInProof O h hG 1 hq.isBoundedWeight (matrixIdentityNeZero (1 : stableGLModPow p j) v)
  have grpOverEqSpan := fun v hvImpl => topEqMatrix O h hG (hy v hvImpl)
  obtain ⟨mem, aevalEqAlgebraMap⟩ := addEqAevalIdentity h hG hq 1 C s
  have mem' := AtTopMatrixCondition.uMembership (AtTopMatrixCondition.ringHomBound h hG C my s)
  have label : ∀ v ∈ C, O.embed (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      O.Z.F γ (matrixIdentity_10 (1 : stableGLModPow p j) v) ⊞₂ O.embed (y v) ⊞₂ ϱ • V' O 1 := fun v hvImpl => by
    rw [LiftingModel.embed, (distIdentity_9 h hG O.T (AtTopMatrixCondition.uMembership (valuationBound v)) (AtTopMatrixCondition.uMembership (my v hvImpl))).2.1, boxMidIdentityEq,
      boxMidIdentityEq (O.Z.F γ _), T.elimInProof (grpOverEqSpan v hvImpl) (instFintypeInProof v)]
    exact congrArg _ (finsuppSingleEqMatrixIdentity_2 h hG hq 1 v).2
  refine dist_eq_zero.1 ((distIdentity_9 h hG O.T (AtTopMatrixCondition.uMembership (AtTopMatrixCondition.ringHomBound h hG C hValuationBoundIdentity_3 s))
    ((isClosedInProof_3 h hG 1).1.box _ mem _ mem')).1.symm.trans (dist_eq_zero.2 ?_))
  rw [labEqCard h hG O.T C hValuationBoundIdentity_3 s, memMapInvFunEq C s label, T.cardIdentity_31 (fun v hvImpl => T.boxOnePoint (instFintypeInProof v) (grpOverEqSpan v hvImpl)),
    (O.Z.indicatorIdentityIdentity (linearIndependentZMod 1) hq.isBoundedWeight C _ (fun v hvImpl => O.succCondition_5 h hG (hy v hvImpl)) s).1,
    (distIdentity_9 h hG O.T mem mem').2.1, labEqCard h hG O.T C my s, boxMidIdentityEq (O.T.embed.mapFiltration (fibZMod p C _ s)),
    boxMidIdentityEq (fibZMod p C _ s),
    T.elimInProof (T.boxKeep grpOverEqSpan s) (aevalIdentity_75 h hG hq.isBoundedWeight 1 C s)]
  exact congrArg _ aevalEqAlgebraMap.symm
private theorem powIdentity_912 {g : stableGLModPow p j} {u : W.M.F} (mem : u ∈ subInProof_15 G g) {x : O.T.N.F} {c : ℝ≥0}
    (e : O.embed u = x ⊞₂ c • V' O g) (hx : finrankIdentityLowRange O g x) (supportIdentity : ∀ i, reduceModP (column g i) ≠ 0 → conePairing x (O.G' (column g i)) = 0) :
    radius u ^ 2 = 2 * c ^ 2 * (j * windowMass η) + radius x ^ 2 := by
  rw [← matrixEqPow, ← (distIdentity_9 h hG O.T mem mem).2.2, matrixEqPow, ← LiftingModel.embed, e, powEqMatrix, matrixIdentity_2,
    (starIdentity O h hG g).topSetoidMembershipEq hx.1, supportIdentity 0 ((linearIndependentZMod g).ne_zero 0), supportIdentity 1 ((linearIndependentZMod g).ne_zero 1), valuationIdentity_3, mul_pow,
    powEqMul_25 O h hG]
  ring
private theorem matrixEqZero_132 (hγ : IsBoundedWeight p γ) {d : FpSpace p} (hd : d ≠ 0) {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    conePairing (O.Z.F γ d) (O.G' a) = 0 := (matrixIdentity _ _).trans (((O.succCondition_2 h hG ha).coneAckMembershipNe hγ).1 _ hd)
theorem powEqMatrixIdentity (hq : O.Lift ϱ γ q) (g : stableGLModPow p j) (s) :
    radius (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 = 2 * ϱ ^ 2 * (j * windowMass η) + radius (O.Z.F γ (matrixIdentity_10 g s)) ^ 2 :=
  powIdentity_912 h hG (AtTopMatrixCondition.uMembership (finsuppSingleEqMatrixIdentity_2 h hG hq g s).1) (finsuppSingleEqMatrixIdentity_2 h hG hq g s).2
    (memInProof O h hG g hq.isBoundedWeight (matrixIdentityNeZero g s)) fun _ => matrixEqZero_132 h hG hq.isBoundedWeight (matrixIdentityNeZero g s)
theorem powEqCard (hq : O.Lift ϱ γ q) (g : stableGLModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    radius (fibZMod p C (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * windowMass η) + radius (aevalIdentity_3 O γ g C s) ^ 2 := by
  obtain ⟨mem, aevalEqAlgebraMap⟩ := addEqAevalIdentity h hG hq g C s
  exact_mod_cast powIdentity_912 h hG mem aevalEqAlgebraMap (aevalIdentity_75 h hG hq.isBoundedWeight g C s) fun i hi =>
    valueEqZero_115 (O.finrankIdentityEqZero h hG g i).1 (fun v _ => ⟨matrixEqZero_132 h hG hq.isBoundedWeight (matrixIdentityNeZero g v) hi,
      (matrixIdentity _ _).trans (O.finrankIdentityEqZero_2 h hG hq.isBoundedWeight g i (matrixIdentityNeZero g v)).2⟩) s
theorem distIdentity_49 (hq : O.Lift ϱ γ q) (g : stableGLModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (fibZMod p C (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (aevalIdentity_3 O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (matrixIdentity_10 g s)) := by
  obtain ⟨mem, aevalEqAlgebraMap⟩ := addEqAevalIdentity h hG hq g C s
  obtain ⟨mem', label⟩ := finsuppSingleEqMatrixIdentity_2 h hG hq g s
  rw [← (distIdentity_9 h hG O.T mem (AtTopMatrixCondition.uMembership (mem'.smul h hG _))).1, O.T.huMatrixEq, ← LiftingModel.embed, ← LiftingModel.embed, aevalEqAlgebraMap, label,
    boxIdentity _ (O.Z.F γ _), smul_smul, ← O.Z.smulEq hq.isBoundedWeight _ (matrixIdentityNeZero g s)]
  exact (starIdentity O h hG g).distBound (aevalIdentity_75 h hG hq.isBoundedWeight g C s)
    (memInProof O h hG g (hq.isBoundedWeight.smul _) (matrixIdentityNeZero g s)) _

end ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory

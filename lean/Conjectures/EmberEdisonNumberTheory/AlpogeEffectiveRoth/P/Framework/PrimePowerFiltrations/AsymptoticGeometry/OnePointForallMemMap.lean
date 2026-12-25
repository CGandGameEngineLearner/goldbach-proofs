module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.CommuteMvPolynomialCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}

section Curves
variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
@[simp] theorem invFunEqU (v : OnePoint (ZMod p)) : Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding p v) = v :=
  Function.leftInverse_invFun (onePointEmbedding p).injective v
theorem memMapInvFunEq (h : ∀ v ∈ N, z v = z' v) : fibZMod p N z s = fibZMod p N z' s :=
  rangeConditionOnePointEq p _ _ _ _ (Finset.forall_mem_map.2 fun v hvImpl => by simpa using h v hvImpl)
theorem distBound_33 : dist (fibZMod p N z s) (fibZMod p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) :=
  (distBound_8 p _ _ _ _).trans_eq (by simp)
theorem valueEqZero_38 : fibZMod p N (fun _ => (0 : M.F)) s = 0 := valueEqZero_45 p _ _
theorem forallMemMapCardIdentityEq (s') : radius (fibZMod p N z s) = radius (fibZMod p N z s') := sqEqSqValueNonnegEq p _ _ _ _
variable {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, IdealIndRenameBindData n n' (z v))
include hn hk
theorem invFunCard : IdealIndRenameBindData n n' (fibZMod p N z s) :=
  (hn.sEqStep _).1 (onePointLab p _ _ _ hn (Finset.forall_mem_map.2 fun v hvImpl => by
    simpa using (hn.sEqStep _).2 (hk v hvImpl)))
theorem cardIdentity_36 (c : ℝ≥0) : fibZMod p N (fun v => z v ⊞₂ c • n) s = fibZMod p N z s ⊞₂ (N.card * c) • n := by
  have := sumIdentity_6 p (N.map (onePointEmbedding p)) (fun v => z (Function.invFun (onePointEmbedding p) v)) (onePointEmbedding p s) hn
    (Finset.forall_mem_map.2 fun v hvImpl => by simpa using (hn.sEqStep _).2 (hk v hvImpl)) fun _ => c
  simpa [fibZMod] using this
end Curves

section PrimeNeZeroCondition
variable {s t : OnePoint (ZMod p)}
theorem valueEqZero_139 (s : OnePoint (ZMod p)) : pointCovector s (pointVector s) = 0 := iffSubgroupZModAtTop.2 rfl
theorem valueNeZero_72 (h : s ≠ t) : pointCovector s (pointVector t) ≠ 0 := mt iffSubgroupZModAtTop.1 h
theorem linearIndependentZMod_5 (h : s ≠ t) : LinearIndependent (ZMod p) ![pointVector s, pointVector t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := congrArg (pointCovector s) e
    have h₂ := congrArg (pointCovector t) e
    simp only [map_add, _root_.map_smul, valueEqZero_139, smul_eq_mul, mul_zero, zero_add, add_zero, map_zero] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (valueNeZero_72 h.symm), (mul_eq_zero.1 h₁).resolve_right (valueNeZero_72 h)⟩
theorem linearIndependentZMod_10 (h : s ≠ t) : LinearIndependent (ZMod p) ![pointCovector s, pointCovector t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := LinearMap.congr_fun e (pointVector s)
    have h₂ := LinearMap.congr_fun e (pointVector t)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, valueEqZero_139, smul_eq_mul, mul_zero, zero_add, add_zero,
      LinearMap.zero_apply] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (valueNeZero_72 h), (mul_eq_zero.1 h₁).resolve_right (valueNeZero_72 h.symm)⟩
end PrimeNeZeroCondition

variable (B : WeightedProjectiveModel p M)
abbrev natDegreeNeEval (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (pointVector s)
abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (pointCovector s)
def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)
def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (coordFunctional p 0) ⊞₂ B.H γ (coordFunctional p 1)
def setoidInProof (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (natDegreeNeEval B γ s ⊞₂ hyp B γ s)
abbrev matrixIdentityMass (x : B.M₀.F) : M.F := FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) x
include B in
theorem matrixIdentity_7 : M.mass = 1 := by
  rw [← B.mass, FiniteMassSubmoduleSystem.mass, FiniteMassSubmoduleSystem.mass, ← B.rank_app Unit ⊤]
  exact congrArg _ (B.φ.app Unit).map_top'.symm

variable {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') {s t : OnePoint (ZMod p)}
include hγ
theorem diteEqLeftConstEq_2 (d) : B.F γ d = matrixIdentityMass B ((B.B.ofWeight ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem diteEqLeftConstEq (φ) : B.H γ φ = matrixIdentityMass B ((B.B.ofWeight ⟨γ, hγ⟩).H φ) := dite_eq_left hγ
theorem submoduleIdentityEqvEq : V B γ = matrixIdentityMass B (B.B.ofWeight ⟨γ, hγ⟩).V := by rw [V, diteEqLeftConstEq_2 B hγ, diteEqLeftConstEq_2 B hγ, ← coneIdentity]; rfl
theorem setoidEq : V' B γ = matrixIdentityMass B (B.B.ofWeight ⟨γ, hγ⟩).V' := by rw [V', diteEqLeftConstEq B hγ, diteEqLeftConstEq B hγ, ← coneIdentity]; rfl
theorem setoidIdentity_16 (s) : setoidInProof B γ s = matrixIdentityMass B ((B.B.ofWeight ⟨γ, hγ⟩).pointFiltration s) := by
  rw [setoidInProof, natDegreeNeEval, hyp, diteEqLeftConstEq_2 B hγ, diteEqLeftConstEq B hγ, ← coneIdentity, ← coneIdentity_2]; rfl
theorem zeroNeOneSub : L2Filtration.IsOpposite (V B γ) (V' B γ) := by
  rw [submoduleIdentityEqvEq B hγ, setoidEq B hγ]
  exact (coneInProof_5 _ _).2 (PointHyperplaneModel.zeroNeOneSub _)
theorem setoidInProof_14 (h : s ≠ t) : L2Filtration.IsOpposite (setoidInProof B γ s) (setoidInProof B γ t) := by
  rw [setoidIdentity_16 B hγ, setoidIdentity_16 B hγ]
  exact (coneInProof_5 _ _).2 (PointHyperplaneModel.setoidInProof_4 _ h)
theorem setoidIdentity_2 (s) : setoidInProof B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = natDegreeNeEval B γ s ∧
    setoidInProof B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [setoidIdentity_16 B hγ, submoduleIdentityEqvEq B hγ, setoidEq B hγ, natDegreeNeEval, hyp, diteEqLeftConstEq_2 B hγ, diteEqLeftConstEq B hγ, ← coneIdentity_2, ← coneIdentity_2, ← coneIdentity,
    ← coneIdentity, (PointHyperplaneModel.setoidIdentity_2 _ s).1, (PointHyperplaneModel.setoidIdentity_2 _ s).2]
  exact ⟨rfl, rfl⟩
include hγ' in
theorem setoidInProof_7 (s) : IdealIndRenameBindData (V B γ) (V' B γ) (setoidInProof B γ' s) ∧ IdealIndRenameBindData (V B γ) (V' B γ) (natDegreeNeEval B γ' s) ∧
    IdealIndRenameBindData (V B γ) (V' B γ) (hyp B γ' s) := by
  have h := (B.B.topBoxCondition ⟨γ', hγ'⟩ ⟨γ, hγ⟩).setoidInProof_5 s
  simp only [IdealIndRenameBindData, ← (zeroNeOneSub B hγ).sEqStep]
  rw [submoduleIdentityEqvEq B hγ, setoidEq B hγ, setoidIdentity_16 B hγ', natDegreeNeEval, hyp, diteEqLeftConstEq_2 B hγ', diteEqLeftConstEq B hγ']
  exact ⟨(coneInProof_4 _ _).2 h.1, (coneInProof_4 _ _).2 h.2.1, (coneInProof_4 _ _).2 h.2.2⟩
theorem setoidMembershipSetoidEq (h : s ≠ t) : V B γ = natDegreeNeEval B γ s ⊞₂ natDegreeNeEval B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have o : V B γ ⊞₂ V' B γ = 0 := zeroNeOneSub B hγ
  have o' : V' B γ ⊞₂ V B γ = 0 := (boxMidIdentityEq _ _).trans o
  have setoidMembership : setoidInProof B γ s ⊞₂ setoidInProof B γ t = 0 := setoidInProof_14 B hγ h
  have flipCondition := (setoidInProof_7 B hγ hγ s).1
  have kt := (setoidInProof_7 B hγ hγ t).1
  rw [← (setoidIdentity_2 B hγ s).1, ← (setoidIdentity_2 B hγ t).1, ← (setoidIdentity_2 B hγ s).2, ← (setoidIdentity_2 B hγ t).2,
    addIdentity_130 _ _ _ (IdealIndRenameBindData.matrixIdentity_15 o flipCondition kt), addIdentity_130 _ _ _ (IdealIndRenameBindData.matrixIdentity_15 o' flipCondition.symm kt.symm), setoidMembership]
  norm_num

section Products
open Classical
include hγ'
theorem matrixEqIntegral_4 (s t) :
    conePairing (natDegreeNeEval B γ s) (natDegreeNeEval B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.matrixEqIntegral hγ hγ' (valueNeZero_5 s), B.matrixEqZero_7 hγ hγ' (linearIndependentZMod_5 h)]
theorem matrixEqIntegral_6 (s t) :
    conePairing (natDegreeNeEval B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with h
  exacts [B.matrixEqZero_13 hγ hγ' (linearMapZeroApply t) (valueNeZero_5 s) (iffSubgroupZModAtTop.2 h.symm),
    B.matrixEqIntegral_2 hγ hγ' (linearMapZeroApply t) (valueNeZero_72 (Ne.symm h))]
theorem matrixEqIntegral_5 (s t) :
    conePairing (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.matrixEqIntegral_3 hγ hγ' (linearMapZeroApply s),
    B.matrixEqZero_48 hγ hγ' (linearMapZeroApply s) (linearMapZeroApply t) (linearIndependentZMod_10 h)]
theorem matrixIdentity_327 (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : conePairing (natDegreeNeEval B γ s) (natDegreeNeEval B γ' t) = 0 ∧
    conePairing (natDegreeNeEval B γ s) (hyp B γ' t) = 0 ∧ conePairing (hyp B γ s) (hyp B γ' t) = 0 := by
  have : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp only [← NNReal.coe_mul, h0, NNReal.coe_zero, integral_zero]
  simp [matrixEqIntegral_4 B hγ hγ', matrixEqIntegral_6 B hγ hγ', matrixEqIntegral_5 B hγ hγ', this]
end Products

omit hγ in
def ElimInrCondition_2 (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ conePairing y (natDegreeNeEval B γ s) ∧ 0 ≤ conePairing y (hyp B γ s)
variable {B} {y y' : M.F}
theorem matrixIdentityBox (h : B.SuccCondition y) : ElimInrCondition_2 B γ y := fun s =>
  ⟨((h.coneAckMembershipNe hγ).1 _ (valueNeZero_5 s)).ge, ((h.coneAckMembershipNe hγ).2.1 _ (linearMapZeroApply s)).ge⟩
include hγ' in
theorem matrixIdentityBox_2 (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : ElimInrCondition_2 B γ' (natDegreeNeEval B γ s) := fun t =>
  ⟨(matrixIdentity_327 B hγ hγ' h0 s t).1.ge, (matrixIdentity_327 B hγ hγ' h0 s t).2.1.ge⟩
omit hγ in
theorem ElimInrCondition_2.box (h : ElimInrCondition_2 B γ y) (h' : ElimInrCondition_2 B γ y') : ElimInrCondition_2 B γ (y ⊞₂ y') := fun s => by
  simp only [matrixIdentity (y ⊞₂ y')]
  exact ⟨matrixNonneg_5 (matrixIdentity y _ ▸ (h s).1) (matrixIdentity y' _ ▸ (h' s).1),
    matrixNonneg_5 (matrixIdentity y _ ▸ (h s).2) (matrixIdentity y' _ ▸ (h' s).2)⟩
theorem ElimInrCondition_2.setoidInProof_7 (h : ElimInrCondition_2 B γ y) : IdealIndRenameBindData (V B γ) (V' B γ) y := by
  have pair := setoidMembershipSetoidEq B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine leAntisymmMatrixNonpos (zeroNeOneSub B hγ) ?_ ?_
  · rw [pair.1]; exact matrixNonneg_5 (h _).1 (h _).1
  · rw [pair.2]; exact matrixNonneg_5 (h _).2 (h _).2
theorem ElimInrCondition_2.topSetoid (h : ElimInrCondition_2 B γ y) (hst : t ≠ s) : IdealIndRenameBindData (natDegreeNeEval B γ s) (hyp B γ t) y :=
  leAntisymmMatrixNonpos (B.topInProof hγ (linearMapZeroApply t) (valueNeZero_72 hst)) (h s).1 (h t).2
theorem ElimInrCondition_2.setoidInProof_9 (h : ElimInrCondition_2 B γ y) (hst : s ≠ t) : L2Filtration.PairingsCancelOnSteps (setoidInProof B γ s) (setoidInProof B γ t) y := by
  have pos : ∀ u, 0 ≤ conePairing y (setoidInProof B γ u) := fun u => by
    rw [setoidInProof, matrixIdentity_2]
    exact mul_nonneg (NNReal.coe_nonneg _) (matrixNonneg_5 (h u).1 (h u).2)
  exact ((setoidInProof_14 B hγ hst).sEqStep y).2 (leAntisymmMatrixNonpos (setoidInProof_14 B hγ hst) (pos s) (pos t))

theorem setoidGt {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    OnePointTopPlaceData p fun v => setoidInProof B γ (Function.invFun (onePointEmbedding p) v) where
  topInProof s s' h := by simpa only [invFunEqU] using setoidInProof_14 B hγ h
  placeInProof s := by
    classical
    let T : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}
    have card : T.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
    have three := (B.B.isStarExtremal_indicator I ⟨γ, hγ⟩ (congrFun hI)).aevalIdentity_8 B.mass T card s
    simp only [invFunEqU, setoidIdentity_16 B hγ]
    rw [appRangeCondition, ← three]
    congr 2
    ext v
    simp [T, onePointEmbedding]
theorem ElimInrCondition_2.setoidGt_2 (h : ElimInrCondition_2 B γ y) : OnePointInftyCondition (fun v => setoidInProof B γ (Function.invFun (onePointEmbedding p) v)) y := by
  have h₀ : ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = onePointEmbedding p (0 : ZMod p) := by simp [onePointEmbedding]
  have h₁ : ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = onePointEmbedding p (1 : ZMod p) := by simp [onePointEmbedding]
  have h₂ : (OnePoint.infty : OnePoint (PrimeFieldClosure p)) = onePointEmbedding p OnePoint.infty := by simp [onePointEmbedding]
  simp only [OnePointInftyCondition, h₀, h₁]
  rw [h₂]
  simp only [invFunEqU]
  exact ⟨h.setoidInProof_9 hγ (by simp), h.setoidInProof_9 hγ (by simp), h.setoidInProof_9 hγ (by simp)⟩

omit hγ in
theorem elimHyEq {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hy : IdealIndRenameBindData n n' y) (hy' : IdealIndRenameBindData n n' y') (c : ℝ≥0) :
    y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [boxMidIdentityEq _ y', boxMidIdentityEq y y', IdealIndRenameBindData.elimInProof (valueEqZero_12 hn c) (hy'.stepCondition c) (hy.stepCondition c)]

theorem cardIdentity_65 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ElimInrCondition_2 B γ (y v)) (s) :
    fibZMod p N (fun v => ω • natDegreeNeEval B γ v ⊞₂ y v) s =
      ((N.card * ω - onePointZMod_10 N ω) / 2) • V B γ ⊞₂ onePointZMod_10 N ω • natDegreeNeEval B γ (existsMatrixTrace N ω s) ⊞₂ fibZMod p N y s := by
  have o := zeroNeOneSub B hγ
  have realInProof_67 := fun v => (setoidInProof_7 B hγ hγ v).1
  have grpOverEqSpan := fun v hvImpl => (hy v hvImpl).setoidInProof_7 hγ
  have split : ∀ (c : ℝ≥0) v, c • natDegreeNeEval B γ v = c • setoidInProof B γ v ⊞₂ (c / 2) • V B γ := fun c v => by
    rw [← (setoidIdentity_2 B hγ v).1, boxIdentity, ← mul_smul, mul_one_div]
  have onePointInfinite : ∀ v ∈ N, ω • natDegreeNeEval B γ v ⊞₂ y v = ω • setoidInProof B γ v ⊞₂ y v ⊞₂ (ω / 2) • V B γ := fun v hvImpl => by
    rw [split, elimHyEq o ((realInProof_67 v).smul ω) (grpOverEqSpan v hvImpl)]
  have S : fibZMod p N (fun v => ω • setoidInProof B γ v ⊞₂ y v) s = onePointZMod_10 N ω • setoidInProof B γ (existsMatrixTrace N ω s) ⊞₂ fibZMod p N y s := by
    have := hLMonoFibreGt p (matrixIdentity_7 B) (setoidGt hγ hI) N (fun v => y (Function.invFun (onePointEmbedding p) v))
      (fun v hvImpl => by simpa using (hy v hvImpl).setoidGt_2 hγ) (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
    simpa only [invFunEqU, fibZMod] using this
  have weights : onePointZMod_10 N ω / 2 + (N.card * ω - onePointZMod_10 N ω) / 2 = N.card * (ω / 2) := by
    rw [← add_div, add_tsub_cancel_of_le (by simpa using sumBound_6 N fun _ => ω), mul_div_assoc]
  rw [memMapInvFunEq N s onePointInfinite, cardIdentity_36 N s o fun v hvImpl => IdealIndRenameBindData.box o ((realInProof_67 v).smul ω) (grpOverEqSpan v hvImpl), S,
    ← elimHyEq o ((realInProof_67 _).smul _) (invFunCard N s o grpOverEqSpan), split, boxMidIdentityEq (_ • V B γ), addIdentity_28, weights]

end ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.IsPointHyperplaneModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.HLMonoFibreGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.AppGtGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointStep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.PowLeCard
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.FinrankBoundEqSetoid

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
open Classical in
def frobeniusLimitFp (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) : M.F :=
  frobeniusLimit p (Finset.univ.map (onePointEmbedding p)) (fun v => z (Function.invFun (onePointEmbedding p) v)) t
def matrixInProof_54 (z : OnePoint (ZMod p) → M.F) : ℝ := radius (frobeniusLimitFp z OnePoint.infty)
namespace PointHyperplaneModel
def star (X : PointHyperplaneModel a) (l : ℝ≥0) (t : OnePoint K) : M.F := frobeniusLimitFp (fun s => l • X.pointFiltration s) t
def S (X : PointHyperplaneModel a) : ℝ := radius (X.star 1 OnePoint.infty)
def IsStarExtremal (X : PointHyperplaneModel a) : Prop :=
  radius (X.star 1 OnePoint.infty) = (p - 1) * radius (X.pointFiltration OnePoint.infty)
def onePointInfty_3 (X : PointHyperplaneModel a) : M.F := frobeniusLimitFp (fun s => X.F (pointVector s)) OnePoint.infty
def aevalIdentity_4 (X : PointHyperplaneModel a) : ℝ := radius X.onePointInfty_3 ^ 2
def completionIdentity (X L : PointHyperplaneModel a) : ℝ :=
  dist (((p : ℝ≥0) + 1) • X.pointFiltration OnePoint.infty) ((2 : ℝ≥0) • L.pointFiltration OnePoint.infty)
structure ExpSymCondition (X P : PointHyperplaneModel a) : Prop where
  compat : Compatible X P
  placeInProof : P.IsStarExtremal
  eq : X.S = completionIdentity X P
end PointHyperplaneModel

section CoprimeCardCondition
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem invFunEqU (s : OnePoint (ZMod p)) : Function.invFun (onePointEmbedding (K := K) p) (onePointEmbedding p s) = s :=
  Function.leftInverse_invFun (onePointEmbedding p).injective s
theorem univInProof_11 : (Finset.univ.map (onePointEmbedding (K := K) p)).card = p + 1 := by
  rw [Finset.card_map, Finset.card_univ, onePointIdentity]
theorem sumMemUniv {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (onePointEmbedding (K := K) p), f (Function.invFun (onePointEmbedding p) v) = ∑ s, f s := by
  simp only [Finset.sum_map, invFunEqU]
private theorem univBound_8 : 3 ≤ (Finset.univ.map (onePointEmbedding (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [univInProof_11]; omega
private theorem rangeBoundEqAdd : ((Finset.univ.map (onePointEmbedding (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [univInProof_11]; push_cast; ring
private theorem univGtInvFun {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → L2Filtration.IsOpposite (z s) (z t)) {n : ℝ}
    (hn : ∀ s, radius (z s) = n) : OnePointTopNormConData (Finset.univ.map (onePointEmbedding p)) (fun v => z (Function.invFun (onePointEmbedding p) v)) n := by
  refine ⟨fun a ha b hb hab => ho _ _ ?_, fun _ _ => hn _⟩
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hb
  rw [invFunEqU, invFunEqU]
  exact fun e => hab (congrArg _ e)
private theorem PointHyperplaneModel.univGtSetoid (X : PointHyperplaneModel a) : OnePointTopNormConData (Finset.univ.map (onePointEmbedding p))
    (fun v => X.pointFiltration (Function.invFun (onePointEmbedding p) v)) (radius (X.pointFiltration OnePoint.infty)) :=
  univGtInvFun (fun _ _ h => X.setoidInProof_4 h) fun s => X.setoidIdentity_4 s _
end CoprimeCardCondition
theorem matrixEqSubmodule_2 (z : OnePoint (ZMod p) → M.F) :
    matrixInProof_54 z = radius (submoduleInProof_34 p (Finset.univ.map (onePointEmbedding p)) fun v => z (Function.invFun (onePointEmbedding p) v)) := (submoduleIdentity_7 p _ _ _).symm
theorem appOnePoint (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (h : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
    (z : OnePoint (ZMod p) → M.F) : matrixInProof_54 (fun s => FiniteMassSubmoduleSystem.mapFiltration φ h (z s)) = matrixInProof_54 z :=
  (congrArg radius (appRangeCondition p _ _ _ φ h)).trans (coneIdentity_4 φ h _)
theorem matrixIdentity_216 (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : matrixInProof_54 (fun s => z (γ • s)) = matrixInProof_54 z := by
  classical
  set γ' : GL (Fin 2) K := γ.map (algebraMap (ZMod p) K) with hγ
  have move : ∀ s, γ' • onePointEmbedding p s = onePointEmbedding p (γ • s) := fun s => (OnePoint.map_smul _ γ s).symm
  have nodes : (Finset.univ.map (onePointEmbedding p)).image (γ' • ·) = Finset.univ.map (onePointEmbedding (K := K) p) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and, exists_exists_eq_and, move]
    exact ⟨fun ⟨s, h⟩ => ⟨_, h⟩, fun ⟨s, h⟩ => ⟨γ⁻¹ • s, by rwa [smul_inv_smul]⟩⟩
  have h := imageIdentity p (Finset.univ.map (onePointEmbedding p)) (fun v => z (γ • Function.invFun (onePointEmbedding p) v)) OnePoint.infty γ'
  rw [nodes, rangeConditionOnePointEq p _ _ (fun v => z (Function.invFun (onePointEmbedding p) v)) _ fun v hvImpl => ?_] at h
  · exact (congrArg radius h).symm.trans (sqEqSqValueNonnegEq p _ _ _ _)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hvImpl
    rw [inv_smul_eq_iff.2 ((move (γ⁻¹ • s)).trans (by rw [smul_inv_smul])).symm, invFunEqU, invFunEqU,
      smul_inv_smul]
theorem matrixIdentity_799 (z : OnePoint (ZMod p) → M.F) : matrixInProof_54 (fun s => (p : ℝ≥0) • z s) = p * matrixInProof_54 z := by
  have h := powIdentity_16 p (fun v : OnePoint K => z (Function.invFun (onePointEmbedding p) v)) OnePoint.infty Finset.univ 1
  rw [pow_one] at h
  exact (sqEqSqValueNonnegEq p _ _ _ _).trans ((congrArg radius h).trans (valuationIdentity_3 _ _))
theorem PointHyperplaneModel.matrixIdentity_178 (X : PointHyperplaneModel a) : X.S = matrixInProof_54 X.pointFiltration := by simp only [S, star, _root_.one_smul, matrixInProof_54]
theorem PointHyperplaneModel.setoidIff_3 (X : PointHyperplaneModel a) : X.IsStarExtremal ↔ X.S = (p - 1) * radius (X.pointFiltration OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem matrixBound_16 (hM : M.mass = 1) (d : FiniteMassSubmoduleSystem.LaxHom M N) (z : OnePoint (ZMod p) → M.F) :
    matrixInProof_54 z ≤ matrixInProof_54 fun s => d.mapFiltration (z s) := smulContLe p _ _ _ d _
theorem matrixBound_82 (hM : M.mass = 1) (z z' : OnePoint (ZMod p) → M.F) :
    matrixInProof_54 z ≤ matrixInProof_54 z' + ∑ s, dist (z s) (z' s) := by
  have h := distBound_8 p (Finset.univ.map (onePointEmbedding p)) (fun v : OnePoint K => z (Function.invFun (onePointEmbedding p) v))
    (fun v => z' (Function.invFun (onePointEmbedding p) v)) OnePoint.infty
  rw [sumMemUniv fun s => dist (z s) (z' s)] at h
  exact (dist_triangle _ (frobeniusLimitFp z' OnePoint.infty) 0).trans ((add_le_add_left h _).trans_eq (add_comm _ _))
theorem matrixLePow_8 (hM : M.mass = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, radius (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → conePairing (z s) (z s') = t) : matrixInProof_54 z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t := by
  refine powBoundInProof_325 univInProof_11 (Fact.out : p.Prime).pos (fun _ _ => hn _) (fun v hvImpl v' hv' h => ht _ _ ?_) _
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hvImpl
  obtain ⟨s', -, rfl⟩ := Finset.mem_map.1 hv'
  rw [invFunEqU, invFunEqU]
  exact fun e => h (congrArg _ e)
theorem matrixIdentity_366 (hM : M.mass = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : L2Filtration.IsOpposite n n')
    (hk : ∀ s, L2Filtration.PairingsCancelOnSteps n n' (z s)) (h0 : ∑ s, conePairing (z s) n = 0) :
    matrixInProof_54 (fun s => z s ⊞₂ n) ^ 2 = matrixInProof_54 z ^ 2 + (p + 1) ^ 2 * radius n ^ 2 := by
  have h₁ := powEqMatrix_6 (p := p) (N := Finset.univ.map (onePointEmbedding p))
    (z := fun v : OnePoint K => z (Function.invFun (onePointEmbedding p) v)) h (fun _ _ => hk _) (fun _ => 1) (fun _ => 0)
    OnePoint.infty
  rw [sumMemUniv fun s => conePairing (z s) n, h0] at h₁
  simpa [onePointIdentity, matrixInProof_54, frobeniusLimitFp] using h₁
theorem matrixEqZero_60 (hM : M.mass = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → L2Filtration.IsOpposite (z s) (z t)) {n : ℝ}
    (hn : ∀ s, radius (z s) = n) (h : (p - 1) * n ≤ matrixInProof_54 z) : matrixInProof_54 (fun s => (2 / ((p : ℝ≥0) + 1)) • z s) = 0 := by
  rw [matrixEqSubmodule_2] at h ⊢
  refine (univGtInvFun ho hn).submoduleEqZero_7 univBound_8 (by rwa [rangeBoundEqAdd]) ?_
  rw [univInProof_11]
  push_cast
  field_simp
namespace PointHyperplaneModel
variable {X Y Z L : PointHyperplaneModel a} (hM : M.mass = 1)
include hM
theorem starIdentity_9 (X : PointHyperplaneModel a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by
  simp only [star, smulEqSetoid, _root_.one_smul]
theorem starIdentity_11 (X : PointHyperplaneModel a) (l : ℝ≥0) (t) : radius (X.star l t) = (l • X).S := by
  rw [starIdentity_9 hM]
  exact sqEqSqValueNonnegEq p _ _ _ _
theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [PointHyperplaneModel.star, h.setoidInProof]
theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := congrArg radius (h.star hM 1 _)
theorem starIdentity_17 (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) (l t) : (X.topNullCondition i).star l t = i.linearMapIff (X.star l t) := by
  simp only [star, frobeniusLimitFp, setoidIdentity_5, SubAppZModLeComapData.linearMapIff, ← coneIdentity_2, appRangeCondition]
theorem starIdentityConeIdentityEq (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) : (X.topNullCondition i).S = X.S :=
  (congrArg radius (starIdentity_17 hM i X 1 _)).trans (coneIdentity_4 _ _ _)
theorem evalIdentityIdentity_16 (X : PointHyperplaneModel a) : X.evalIdentity_3.S = X.S := by
  obtain ⟨γ, h⟩ := evalIdentityEqSetoid (K := K) (p := p)
  rw [matrixIdentity_178, matrixIdentity_178, funext (h X), matrixIdentity_216]
theorem finrankBoundIdentity_9 (X : PointHyperplaneModel a) (ι) : (X.finrankBound ι).S = X.S := by
  obtain ⟨g, h⟩ := finrankBoundEqSetoid (a := a) ι
  rw [matrixIdentity_178, matrixIdentity_178, funext (h X)]
  exact appOnePoint _ _ _
theorem matrixIdentitySetoidLe {d : ZModSubAppLeComapData a b} {X' : PointHyperplaneModel b} (h : d.NullCondition X X') : X.S ≤ X'.S := by
  rw [matrixIdentity_178, matrixIdentity_178, funext h.setoidInProof]
  exact matrixBound_16 hM d.toLaxHom _
theorem redIdentity_5 (X : PointHyperplaneModel a) : X.aevalIdentity_4 = (p + 1) ^ 2 * radius (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have ho : L2Filtration.IsOpposite ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') := valueEqZero_12 X.zeroNeOneSub _
  have h := matrixIdentity_366 hM X.pointFiltration ho (fun s => (iffStepAddComm ho).2
    (((iffStepAddComm X.zeroNeOneSub).1 (X.topConstSmul.setoidInProof_5 s).1).stepCondition _))
    (Finset.sum_eq_zero fun s _ => X.matrixEqZero_28 s)
  simp only [(X.setoidIdentity_2 _).1] at h
  rw [valuationIdentity_3, mul_pow, powIdentity_82, ← matrixIdentity_178] at h
  refine h.trans ?_
  push_cast
  ring
theorem setoidBound (X : PointHyperplaneModel a) : X.S ≤ (p - 1) * radius (X.pointFiltration OnePoint.infty) := by
  rw [matrixIdentity_178, matrixEqSubmodule_2, ← rangeBoundEqAdd (K := K)]
  exact X.univGtSetoid.cardBound_34 (Nat.le_of_succ_le univBound_8)
theorem distBound_116 (X Y : PointHyperplaneModel a) : X.S ≤ Y.S + (p + 1) * dist (X.pointFiltration OnePoint.infty) (Y.pointFiltration OnePoint.infty) := by
  have h := matrixBound_82 hM X.pointFiltration Y.pointFiltration
  rw [Finset.sum_congr rfl fun s _ => distIdentity_45 X Y s OnePoint.infty, Finset.sum_const, Finset.card_univ, onePointIdentity,
    nsmul_eq_mul, Nat.cast_succ] at h
  rwa [matrixIdentity_178, matrixIdentity_178]
theorem mulIdentity_673 (X : PointHyperplaneModel a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [matrixIdentity_178, matrixIdentity_178, funext (smulEqSetoid _ X), matrixIdentity_799]
omit [IsAlgClosed K] hM in
theorem completionIdentityEqPow (h : Compatible X L) : completionIdentity X L ^ 2 =
    ((p + 1) ^ 2 * radius (X.f 0) ^ 2 - 4 * (p + 1) * pairing X L + 4 * radius (L.f 0) ^ 2) / 2 := by
  rw [completionIdentity, integrableOnEqIoi, valuationIdentity_3, valuationIdentity_3, matrixIdentity_9, mul_pow, mul_pow, setoidEqPow, setoidEqPow, h.matrixIdentity_115]
  push_cast
  ring
theorem IsStarExtremal.addEqZero_2 (h : L.IsStarExtremal) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [matrixIdentity_178, funext (smulEqSetoid _ L)]
  exact matrixEqZero_60 hM L.pointFiltration (fun _ _ h => L.setoidInProof_4 h) (fun s => L.setoidIdentity_4 s _) (matrixIdentity_178 L ▸ (setoidIff_3 L).1 h).ge
theorem completionIdentityBound (X : PointHyperplaneModel a) (h : L.IsStarExtremal) : X.S ≤ completionIdentity X L := by
  have h₁ := distBound_116 hM X ((2 / ((p : ℝ≥0) + 1)) • L)
  have h₂ := RadialMetricAction.distIdentity ((p : ℝ≥0) + 1) (X.pointFiltration OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • L.pointFiltration OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rwa [h.addEqZero_2 hM, zero_add, smulEqSetoid, ← h₂] at h₁
omit [IsAlgClosed K] hM in
private theorem IsStarExtremal.submoduleGtSetoid (h : X.IsStarExtremal) : ∃ w : MonotoneCharZeroCondition p M, submoduleInProof_80 (Finset.univ.map (onePointEmbedding p))
    (fun v => X.pointFiltration (Function.invFun (onePointEmbedding p) v)) (radius (X.pointFiltration OnePoint.infty)) w :=
  X.univGtSetoid.submoduleGtSetoid univBound_8 (by rw [rangeBoundEqAdd, ← matrixEqSubmodule_2, ← matrixIdentity_178]; exact ((setoidIff_3 X).1 h).ge)
theorem leAntisymmSetoidBound (h : (p - 1) * radius (X.pointFiltration OnePoint.infty) ≤ X.S) : X.IsStarExtremal := le_antisymm (setoidBound hM X) h
theorem leOfSqLeSqMulPow (h : (p - 1) ^ 2 * radius (X.pointFiltration OnePoint.infty) ^ 2 ≤ X.S ^ 2) : X.IsStarExtremal :=
  leAntisymmSetoidBound hM (le_of_sq_le_sq (by rwa [mul_pow]) (valueNonneg _))
open Classical in
theorem IsStarExtremal.aevalIdentity_8 (h : X.IsStarExtremal) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    frobeniusLimit p (T.map (onePointEmbedding p)) (fun v => X.pointFiltration (Function.invFun (onePointEmbedding p) v)) (onePointEmbedding p s) = X.pointFiltration s := by
  obtain ⟨w, hw⟩ := h.submoduleGtSetoid
  have sub : T.map (onePointEmbedding (K := K) p) ⊆ Finset.univ.map (onePointEmbedding p) := Finset.map_subset_map.2 T.subset_univ
  rw [← submoduleIdentity_2, (hw.mono sub).submoduleEqCard_2 (X.univGtSetoid.mono sub) (by simp [hT]), Finset.card_map, hT,
    show ((3 - 2 : ℕ) : ℝ≥0) = 1 by norm_num, _root_.one_smul,
    hw.ringHomBound (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.setoidIdentity_4 _ _), invFunEqU]
theorem IsStarExtremal.congr (h : X.IsStarExtremal) (e : Eqv X Y) : Y.IsStarExtremal := by
  rwa [setoidIff_3, ← e.S hM, ← e.setoidInProof]
theorem iffCastNeZeroOut : ((p : ℝ≥0) • X).IsStarExtremal ↔ X.IsStarExtremal := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [setoidIff_3, setoidIff_3, mulIdentity_673 hM, smulEqSetoid, valuationIdentity_3, NNReal.coe_natCast, mul_left_comm,
    mul_right_inj' hp]
theorem IsStarExtremal.powGe_2 (h : X.IsStarExtremal) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).IsStarExtremal := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have step : ∀ n : ℤ, (((p : ℝ≥0) ^ (n + 1)) • X).IsStarExtremal ↔ (((p : ℝ≥0) ^ n) • X).IsStarExtremal := fun n => by
    rw [zpow_add_one₀ hp, mul_comm, ← PointHyperplaneModel.mulIdentity_29, iffCastNeZeroOut hM]
  induction n using Int.induction_on with
  | zero => rwa [zpow_zero, PointHyperplaneModel.xIdentity_5]
  | succ n ih => exact (step n).2 ih
  | pred n ih => exact (step _).1 (by rwa [sub_add_cancel])
theorem mulZeroValueNonnegGe (X : PointHyperplaneModel a) : ((0 : ℝ≥0) • X).IsStarExtremal := leAntisymmSetoidBound hM <| by
  rw [smulEqSetoid, RadialMetricAction.valueEqZero_3, valueEqZero_8, mul_zero]
  exact valueNonneg _
theorem IsStarExtremal.ecInProof {X : ℕ → PointHyperplaneModel a} (h : ∀ n, (X n).IsStarExtremal)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0))) :
    Y.IsStarExtremal := by
  have lim : Tendsto (fun n => dist ((X n).pointFiltration OnePoint.infty) (Y.pointFiltration OnePoint.infty)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => distBound_115 (X n) Y _) ?_
    simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1 hh)).div_const 2
  have h₁ := ((tendsto_iff_dist_tendsto_zero.2 lim).dist (tendsto_const_nhds (x := (0 : M.F)))).const_mul ((p : ℝ) - 1)
  have h₂ := (lim.const_mul ((p : ℝ) + 1)).const_add Y.S
  rw [mul_zero, add_zero] at h₂
  exact leAntisymmSetoidBound hM (le_of_tendsto_of_tendsto' h₁ h₂ fun n =>
    ((setoidIff_3 _).1 (h n)).ge.trans (distBound_116 hM (X n) Y))
theorem IsStarExtremal.nullCondition {d : ZModSubAppLeComapData a b} {X' : PointHyperplaneModel b} (h : X.IsStarExtremal) (hd : d.NullCondition X X') :
    X'.IsStarExtremal := by
  have hN : N.mass = 1 := (subAppEq_2 d.toLaxHom).trans hM
  refine leAntisymmSetoidBound hN (le_trans ?_ (matrixIdentitySetoidLe hM hd))
  rw [hd.setoidInProof, ZModSubAppLeComapData.linearMapIff, matrixIdentityLipschitzWithEq, (setoidIff_3 X).1 h]
theorem iffSetoidIffSetoidIdentity (i : SubAppZModLeComapData a b) : (X.topNullCondition i).IsStarExtremal ↔ X.IsStarExtremal := by
  rw [setoidIff_3, setoidIff_3, starIdentityConeIdentityEq hM, setoidIdentity_5, SubAppZModLeComapData.linearMapIff, coneIdentity_4]
theorem IsStarExtremal.evalIdentity_3 (h : X.IsStarExtremal) : X.evalIdentity_3.IsStarExtremal := by
  obtain ⟨γ, hγ⟩ := evalIdentityEqSetoid (K := K) (p := p)
  rwa [setoidIff_3, evalIdentityIdentity_16 hM, hγ, setoidIdentity_4 X _ OnePoint.infty]
theorem IsStarExtremal.finrankBound (h : X.IsStarExtremal) (ι) : (X.finrankBound ι).IsStarExtremal := by
  obtain ⟨g, hg⟩ := finrankBoundEqSetoid (a := a) ι
  rwa [setoidIff_3, finrankBoundIdentity_9 hM, hg, Action.smul, coneIdentity_4]
omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem IsBoxSum.setoidEqPow (h : IsBoxSum X Y Z) (h0 : PointHyperplaneModel.pairing X Y = 0) (s) :
    radius (Z.pointFiltration s) ^ 2 = radius (X.pointFiltration s) ^ 2 + radius (Y.pointFiltration s) ^ 2 := by
  rw [h.setoidInProof, powEqMatrix, h.1.matrixEqZero_12 h0, mul_zero, add_zero]
theorem IsStarExtremal.mprInProof (h : IsBoxSum X Y Z) (h0 : pairing X Y = 0) (hX : X.IsStarExtremal) (hY : Y.IsStarExtremal) :
    Z.IsStarExtremal := by
  obtain ⟨w, hw⟩ := hX.submoduleGtSetoid
  obtain ⟨w', hw'⟩ := hY.submoduleGtSetoid
  refine leOfSqLeSqMulPow hM ?_
  rw [h.setoidEqPow h0, matrixIdentity_178, funext h.setoidInProof, matrixEqSubmodule_2, ← rangeBoundEqAdd (K := K)]
  exact hw.cardLeSubmodule_2 hw' X.univGtSetoid Y.univGtSetoid univBound_8 fun _ _ _ _ => h.1.matrixEqZero_12 h0 _ _
theorem IsStarExtremal.zMemRange (h : IsBoxSum X Y Z) (h0 : pairing X Y = 0) (hZImpl : Z.IsStarExtremal) : X.IsStarExtremal := by
  have h₁ : matrixInProof_54 (fun s => X.pointFiltration s ⊞₂ Y.pointFiltration s) ^ 2 ≤ matrixInProof_54 X.pointFiltration ^ 2 + _ :=
    powLeCard_4 hM Y.univGtSetoid (Nat.le_of_succ_le univBound_8) (fun _ _ _ _ => h.1.matrixEqZero_12 h0 _ _) _
  rw [← funext h.setoidInProof, ← matrixIdentity_178, ← matrixIdentity_178, (setoidIff_3 Z).1 hZImpl, mul_pow, h.setoidEqPow h0, rangeBoundEqAdd] at h₁
  exact leOfSqLeSqMulPow hM (by linarith)
theorem redIdentityNullCondition (h : (p ^ 2 + 1) * radius (X.f 0) ^ 2 ≤ X.aevalIdentity_4) : X.IsStarExtremal := by
  rw [redIdentity_5 hM] at h
  refine leOfSqLeSqMulPow hM ?_
  rw [setoidEqPow]
  linarith
theorem ExpSymCondition.nullCondition {d : ZModSubAppLeComapData a b} {P : PointHyperplaneModel a} {X' P' : PointHyperplaneModel b} (h : ExpSymCondition X P) (hX : d.NullCondition X X')
    (hP : d.NullCondition P P') : ExpSymCondition X' P' := by
  have hN : N.mass = 1 := (subAppEq_2 d.toLaxHom).trans hM
  obtain ⟨hc, hip⟩ := hX.topBoxCondition hP h.compat
  have hu := h.placeInProof.nullCondition hM hP
  have hg : completionIdentity X' P' = completionIdentity X P := (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    change completionIdentity X' P' ^ 2 = completionIdentity X P ^ 2
    rw [completionIdentityEqPow hc, completionIdentityEqPow h.compat, hip, hX.1, hP.1, ZModSubAppLeComapData.linearMapIff, ZModSubAppLeComapData.linearMapIff, matrixIdentityLipschitzWithEq, matrixIdentityLipschitzWithEq]
  exact ⟨hc, hu, le_antisymm (completionIdentityBound hN X' hu) (by rw [hg, ← h.eq]; exact matrixIdentitySetoidLe hM hX)⟩
end PointHyperplaneModel

end ArithmeticProofFramework.ResidueGeometry

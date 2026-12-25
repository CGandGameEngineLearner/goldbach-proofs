module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.AtTopMeasureCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Count

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
open PointHyperplaneModel
namespace PerfectRingInftyTheory
variable (X : PointHyperplaneModel a)

def zModOnePoint_6 (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (zMod_14 succSuccInjective (pointVector i) + r • e p 0)
def elimZMod_2 (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F := t.elim y (zModOnePoint_6 X i)
def elimOnePoint_2 (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (zModOnePoint_6 X OnePoint.infty r') fun s => zModOnePoint_6 X s (r + s * r')

section OnePointZModCondition
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem powIdentityInftyEq (i r) : radius (zModOnePoint_6 X i r) = radius (X.f 0) := by
  refine X.powIdentity_12 fun h => ?_
  cases i with
  | infty => simpa [pointVector] using congrArg (coordFunctional p 2) h
  | coe s => simpa [pointVector] using congrArg (coordFunctional p 1) h
theorem onePointEqZMod_4 : ∃ γ : GL (Fin 2) (ZMod p), γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, elimZMod_2 X (X.f 0) i = fun t => X.F (onePointZMod_17 (pointVector i) (γ • t)) := by
  obtain ⟨γ, h₁, h₂, h₃⟩ := onePointEqZMod_3 (p := p)
  refine ⟨γ, h₁, fun i => funext fun t => ?_⟩
  cases t with
  | infty => simp [h₁, elimZMod_2, onePointZMod_17]
  | coe t =>
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h₂, elimZMod_2, onePointZMod_17, zModOnePoint_6]
    · rw [h₃ t ht, ← X.F_smul t _ ht]
      simp [elimZMod_2, onePointZMod_17, zModOnePoint_6, smul_inv_smul₀ ht, add_comm]
theorem adjoinIdentityIdentity_8 (r r' : ZMod p) :
    elimOnePoint_2 X r r' = fun t => X.F (adjoinIdentity (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  cases t with
  | infty => simp [elimOnePoint_2, zModOnePoint_6, adjoinIdentity, pointVector]
  | coe t =>
    simp only [elimOnePoint_2, zModOnePoint_6, adjoinIdentity, pointVector, OnePoint.elim_some, map_add, _root_.map_smul, zModIdentity_10, addIdentity_72]
    congr 1
    module
theorem distIdentity_147 (y y' : M.F) (i) : ∑ t, dist (elimZMod_2 X y i t) (elimZMod_2 X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty _ (by simp)]
  · rfl
  · intro t _ ht
    cases t with
    | infty => exact absurd rfl ht
    | coe t => exact dist_self _
end OnePointZModCondition

theorem matrixIdentity_692 (g : eventuallyFixingGL p) : matrixInProof_54 (fun s => X.F (adjoinIdentity (g.1 (e p 0)) (g.1 (e p 1)) s)) = radius X.onePointInfty_3 := by
  rw [matrixIdentity_427, ← appMatrix (fun s => X.F (pointVector s)) (a.hom g) (a.rank_hom_app g Unit)]
  refine congrArg matrixInProof_54 (funext fun s => ?_)
  rw [← adjoinIdentityIdentity_3, ← repIdentity_8, ← X.smul_F g _ (valueNeZero_5 s), Action.smul]
theorem matrixIdentity_677 (r r' : ZMod p) : matrixInProof_54 (elimOnePoint_2 X r r') = radius X.onePointInfty_3 := by
  obtain ⟨g, h₁, h₂⟩ := existsDerivationIdentity (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0) (i := 1) (k := 2)
    (by simp) (by simp) (by simp) (by simp)
  rw [adjoinIdentityIdentity_8, ← h₁, ← h₂, matrixIdentity_692]

namespace AtTopMeasureCondition
variable {X} {j : ℕ} {c : TopIntSmulSubData M} {η : ℝ} (h : AtTopMeasureCondition X j c η)
include h
theorem matrixElimZModEq (i) : radius (arithmeticAllDegreesForm_2 X j c (pointVector i)) = radius X.onePointInfty_3 := by
  obtain ⟨g, hg⟩ := existsInftyUIdentity i
  rw [← hg, ← h.appHzAIdentityEq g (valueNeZero_3 0), Action.smul, coneIdentity_4, matrixIdentitySumIdentityEq]
theorem subLeMatrix_8 (i) : radius X.onePointInfty_3 - η ≤ matrixInProof_54 (elimZMod_2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, eq⟩ := onePointEqZMod_4 X
  have evalBoundInProof := matrixBound_36 (elimZMod_2 X (X.f 0) i) (elimZMod_2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i)
  rw [distIdentity_147, dist_comm, eq, matrixIdentity_216 fun s => X.F (onePointZMod_17 (pointVector i) s), ← matrixIdentity_211 _ j (0 : K) c,
    ← arithmeticAllDegreesForm_2, h.matrixElimZModEq] at evalBoundInProof
  linarith [h.isOpenMemTarget]
theorem distBound_229 (i) : dist ((univInvFun_2 (elimZMod_2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i)).subInProof_12 j OnePoint.infty c)
    (arithmeticAllDegreesForm_2 X j c (pointVector i)) ≤ η := by
  obtain ⟨γ, hγ, eq⟩ := onePointEqZMod_4 X
  have fib : arithmeticAllDegreesForm_2 X j c (pointVector i) = (univInvFun_2 (elimZMod_2 X (X.f 0) i)).subInProof_12 j OnePoint.infty c := by
    rw [eq, ← onePointIdentity_4 (p := p), subAppGt fun s => X.F (onePointZMod_17 (pointVector i) s), hγ, zModEqOnePoint, arithmeticAllDegreesForm_2]
  rw [fib]
  exact (submonoidEnd.distBound_68 ..).trans ((distBound_118 ..).trans ((distIdentity_147 ..).trans_le h.isOpenMemTarget))
theorem logHeightLeBound : radius (frobeniusLimitFp (fun i => (univInvFun_2 (elimZMod_2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i)).subInProof_12 j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z') ≤
    matrixInProof_54 (fun s => arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set δ := ((Frobenius.ofPerfectRing K p).Q j)⁻¹
  set t : ℝ≥0 := p / (p + 1)
  set H := fun i => (univInvFun_2 (elimZMod_2 X (δ • c.z) i)).subInProof_12 j OnePoint.infty c
  have ht : (p + 1) * t = p := mul_div_cancel₀ _ (by positivity)
  have ht' : ((p : ℝ) + 1) * t = p := by exact_mod_cast ht
  have topInProof : L2Filtration.IsOpposite (δ • c.z') (δ • c.z) := valueEqZero_12 ((boxMidIdentityEq _ _).trans c.topInProof) δ
  have comapBound (i) : L2Filtration.PairingsCancelOnSteps (δ • c.z') (δ • c.z) (H i) :=
    (topInProof.sEqStep _).2 (IdealIndRenameBindData.stepCondition (IdealIndRenameBindData.symm ((c.topInProof.sEqStep _).1 (submonoidEnd.submonoidEndComapBound _ _ _ _))) δ)
  have isOpenMemTarget (i) : dist (H i ⊞₂ t • δ • c.z') (arithmeticAllDegreesForm_2 X j c (pointVector i) ⊞₂ t • X.h 0) ≤ η + t * η := by
    refine (distBound ..).trans (add_le_add (h.distBound_229 i) ?_)
    rw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left h.valuationIff_2 t.2
  have keep := addIdentity_201 H topInProof comapBound t OnePoint.infty
  rw [ht] at keep
  rw [← keep, ← matrixInProof_54]
  refine (matrixBound_36 _ _).trans (add_le_add le_rfl ((Finset.sum_le_sum fun i _ => isOpenMemTarget i).trans_eq ?_))
  rw [onePointEqAdd, mul_add, ← mul_assoc, ht']; ring
theorem matrixBound_34 : matrixInProof_54 (fun s => arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * radius X.onePointInfty_3 + p * radius (X.f 0) := by
  have label (s) : radius (arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
      radius X.onePointInfty_3 + p / (p + 1) * radius (X.f 0) := by
    have := distBound (arithmeticAllDegreesForm_2 X j c (pointVector s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [boxEqTop, ← radius, ← radius, ← radius, h.matrixElimZModEq, valuationIdentity_3, X.matrixEqMatrixEq (eventuallyGtAtTopMono 0)] at this
    exact_mod_cast this
  refine (matrixLeSum_2 _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq ?_)
  rw [onePointEqAdd]; field_simp
theorem finsuppEqAdd : (p ^ 2 + p + 1) * (X.aevalIdentity_4 - p * radius (X.f 0) ^ 2) ≤
    matrixInProof_54 (fun s => arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * radius X.onePointInfty_3) + p * (2 * η * radius (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * radius X.onePointInfty_3 + p * radius (X.f 0)) + ((2 * p + 1) * η) ^ 2) := by
  set δ := ((Frobenius.ofPerfectRing K p).Q j)⁻¹
  have count : ∑ i, radius (univInvFun_2 (elimZMod_2 X (δ • c.z) i)) ^ 2 + ∑ r, ∑ r', radius (univInvFun_2 (elimOnePoint_2 X r r')) ^ 2 -
      p * (radius (δ • c.z) ^ 2 + ∑ i, ∑ r, radius (zModOnePoint_6 X i r) ^ 2) ≤
      radius (frobeniusLimitFp (fun i => (univInvFun_2 (elimZMod_2 X (δ • c.z) i)).subInProof_12 j OnePoint.infty c) OnePoint.infty ⊞₂
        (p : ℝ≥0) • δ • c.z') ^ 2 := ResidueGeometry.finsuppEqAdd j c (zModOnePoint_6 X) OnePoint.infty
  have hη := h.valueNonneg_3
  have hS := valueNonneg X.onePointInfty_3
  have hf := valueNonneg (X.f 0)
  have hp : (0 : ℝ) ≤ p := by positivity
  have star (i) : radius X.onePointInfty_3 ^ 2 - 2 * η * radius X.onePointInfty_3 ≤ radius (univInvFun_2 (elimZMod_2 X (δ • c.z) i)) ^ 2 := by
    have h₁ := h.subLeMatrix_8 i
    rw [← matrixIdentity_188] at h₁
    nlinarith [valueNonneg (univInvFun_2 (elimZMod_2 X (δ • c.z) i)), sq_nonneg (radius X.onePointInfty_3 - radius (univInvFun_2 (elimZMod_2 X (δ • c.z) i)))]
  have stars := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => star i
  have label : radius (δ • c.z) ^ 2 ≤ (radius (X.f 0) + η) ^ 2 := by
    refine pow_le_pow_left₀ (valueNonneg _) ?_ 2
    unfold radius
    linarith [dist_triangle (δ • c.z) (X.f 0) 0, h.isOpenMemTarget]
  have upper := pow_le_pow_left₀ (valueNonneg _) h.logHeightLeBound 2
  have bound := mul_le_mul_of_nonneg_left h.matrixBound_34 (show 0 ≤ 2 * ((2 * p + 1) * η) by positivity)
  simp only [matrixIdentity_188 (elimOnePoint_2 X _ _), matrixIdentity_677, powIdentityInftyEq, onePointEqAdd] at count stars
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at count
  rw [aevalIdentity_4]
  nlinarith [mul_le_mul_of_nonneg_left label hp]
end AtTopMeasureCondition

end PerfectRingInftyTheory
end ArithmeticProofFramework.ResidueGeometry

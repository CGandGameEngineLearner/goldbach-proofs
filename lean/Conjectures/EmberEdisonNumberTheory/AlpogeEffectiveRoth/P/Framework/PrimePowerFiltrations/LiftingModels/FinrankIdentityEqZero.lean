module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.XLeExp
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.RangeRenamingOnePoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

namespace IsDenseAtTopTheory
variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ] (a : Action Γ M) (g : Γ)

theorem matrixIdentity_111 (x y : M.F) : conePairing (a.smul g x) (a.smul g y) = conePairing x y := matrixIdentity_20 _ _ x y

theorem rangeGt_3 : SmulBoxClosedConeData {x : M.F × M.F | a.smul g x.1 = x.2} where
  zero := coneEqZero _ _
  smul := by
    rintro c x _ (rfl : a.smul g x = _)
    exact coneIdentity_2 _ _ c x
  box := by
    rintro x _ y _ (rfl : a.smul g x = _) (rfl : a.smul g y = _)
    exact coneIdentity _ _ x y
  closed := isClosed_eq ((isometryCone_2 (a.hom g) (a.rank_hom_app g Unit)).continuous.comp continuous_fst) continuous_snd
  fib N z z' s hz := by
    refine ((appRangeCondition p _ _ _ (a.hom g) (a.rank_hom_app g Unit)).symm.trans (rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_) :)
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 hvImpl
    rw [Function.leftInverse_invFun (onePointEmbedding p).injective v]
    exact hz v hv'

end IsDenseAtTopTheory

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

namespace LiftingModel
variable (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
open IsDenseAtTopTheory
include h hG

theorem atTopOnePointEq (g : stableGLModPow p j) {c : eventuallyFixingGL p} (hc : ∀ a, c.1 (reduceModP a) = reduceModP (g.1 a)) {d : FpSpace p} (hd : d ≠ 0) :
    O.T.b.smul g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have e : ∀ᶠ n in atTop, subspaceFiltration G (Submodule.span (ZMod p) {c.1 d}) n =
      (stableGLAction W j).smul g (subspaceFiltration G (Submodule.span (ZMod p) {d}) n) := by
    filter_upwards [stableGL.atTopSubgroup g, submoduleBound_6 d] with n hn hB
    rw [subgroupZModEqMatrixZMod, matrixZModEqOnePoint h hG hB hn fun a => ?_]
    simp only [← hc, Submodule.mem_span_singleton, ← c.1.map_smul, c.1.injective.eq_iff]
  rw [O.F_one_eq_low d hd, O.F_one_eq_low _ (by simpa using hd), O.T.act_low g _ (rangeRenamingOnePoint_2 h hG d), O.T.lowIdentity_2 (rangeRenamingOnePoint_2 h hG _) e]

theorem stepEqPowBoundEq {g : stableGLModPow p j} {i : ℕ} (hg : stableGL.ActsBelow g i) {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hi : FinsuppSingleCondition_2 p i φ) :
    O.T.b.smul g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, on⟩ := existsDisjointRangeImage h hG hφ hi
  rw [O.H_one_eq_embed φ hφ, O.T.stepEq, subgroupZModEqMatrixZMod, on _ _ (renamingMatrixZMod evenEmbedding powBoundInProof_21 hg) hI.symm]

theorem matrixNonneg_26 (g : stableGLModPow p j) (i : ℕ) {d : FpSpace p} (hd : d ≠ 0) : 0 ≤ conePairing (O.lowRange g i) (O.Z.F 1 d) := by
  have hG' := matrixConditionSubmoduleZMod h hG (zModNeZero g i)
  have realInProof_41 := powEqMul_5 h hG (zModNeZero g i)
  have hLowRangeEqMatrixIdentity : radius (O.lowRange g i) ^ 2 = j * windowMass η := by rw [(matrixIdentity_21 (O.finrankIdentityLowRange_2 h hG g i)).1, O.matrixIdentityEq_2, realInProof_41]
  have hLamEqLamSubmodule := O.powEqLog_2 h hG hd
  have pos : 0 ≤ Real.log p + j * windowMass η := by rw [← hLowRangeEqMatrixIdentity, ← hLamEqLamSubmodule]; positivity
  have le : dist (O.lowRange g i) (O.Z.F 1 d) ≤ √(Real.log p + j * windowMass η) := by
    rw [O.F_one_eq_low d hd]
    refine O.T.distLeR_4 (rangeRenamingGtRange h hG g i) (rangeRenamingOnePoint_2 h hG d) ?_
    filter_upwards [rangeRenamingEqSubmoduleZMod h hG g i, submoduleBound_6 d, stableGL.atTopSubgroup g, eventually_gt_atTop i]
      with n hV hB hg hi
    have e₁ := matrixEqMul_4 h hG n
    rw [matrixEqPow, hV, powEqMatrix, realInProof_41, matrixEqZero_8 hG'.1 (subringInProof_62 hG'.2) (eraseInProof h hG g i _)] at e₁
    have e₂ := matrixBound_2 (subspaceFiltration G (Submodule.span (ZMod p) {d}) n) ((Finset.range n).erase i)
      fun k => G.up (j + 1) (evenForm (column g k))
    rw [Finset.sum_congr rfl fun k hk => matrixEqMul_3 h hG hB (zModNeZero g k)
      (hg.2 k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
      Nat.cast_pred (by omega), matrixIdentity] at e₂
    refine Real.le_sqrt_of_sq_le ?_
    rw [integrableOnEqIoi, onePointEqLog h hG hd hB, columnBoxSum]
    rw [columnBoxSum] at e₁
    linarith
  have := (Real.le_sqrt dist_nonneg pos).1 le
  rw [integrableOnEqIoi, hLowRangeEqMatrixIdentity, hLamEqLamSubmodule] at this
  linarith

include hγ
theorem actEqMove (g : stableGLModPow p j) {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    O.T.b.smul g (O.Z.F γ (reduceModP a)) = O.Z.F γ (reduceModP (g.1 a)) := by
  obtain ⟨c, hc⟩ := filterIdentity_2 g
  obtain ⟨i, hi⟩ := (stableGL.atTopSubgroup g).exists
  rw [← hc]
  refine (O.Z.toLinearMapMembership O.Z (rangeGt_3 O.T.b g) c i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 _ ha
  · exact O.atTopOnePointEq h hG g hc (dNeZero_2 hd)
  · rw [toLinearMapIdentity_2 hi hc hφ']
    exact O.stepEqPowBoundEq h hG hi hφ hφ'

theorem matrixNonneg_25 {i : ℕ} {u : W.M.F} (hu : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding i) u)
    (hz : ∀ d, ¬ IsSupportedBelow p i d → ∀ᶠ n in atTop, conePairing (coordBoxSum G n) u ≤ conePairing (subspaceFiltration G (Submodule.span (ZMod p) {d}) n) u)
    {d : FpSpace p} (hd : d ≠ 0) : 0 ≤ conePairing (O.Z.F γ d) (O.embed u) := by
  rw [matrixIdentity]
  refine (O.Z.coneImpl (matrixBound_58 O.T.mass (O.embed u)) i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
  · exact O.matrixNonneg_6 h hG (dNeZero_2 hd) (hz d hd)
  · obtain ⟨I, hI, on⟩ := existsDisjointRangeImage h hG hφ hφ'
    rw [Set.mem_ofPred_eq, O.H_one_eq_embed φ hφ, matrixIdentity]
    exact (matrixEqZero_6 hI.symm (matrixConditionEqImage h hG hφ).1 on hu).ge.trans (O.matrixBound_8 _ _)

theorem aIdentity {i : ℕ} {u : W.M.F} (hu : IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding i)) u) {d : FpSpace p} (hd : d ≠ 0) :
    0 ≤ conePairing (O.Z.F γ d) (O.embed u) := by
  refine O.matrixNonneg_25 h hG hγ (hu.renamingZIdentity (dependsOnSubmoduleSize _)) (fun d hd => ?_) hd
  obtain ⟨a, rfl⟩ := zModEqD (j := j) d
  obtain ⟨g, rfl, hg⟩ := finrankIdentityIdentity_4 hd
  exact (matrixIdentity_132 h hG (monoSetoid hg hu)).mono fun _ hn => hn.1.ge

theorem matrixNonneg_8 {g : stableGLModPow p j} {i : ℕ} {u : W.M.F} (hu : (matrixZModSubgroupZMod evenEmbedding g i).subringInProof_3 u)
    (hz : ∀ᶠ n in atTop, ∀ BsImpl ≤ coordSubspace p n, conePairing (subspaceFiltration G BsImpl n) u = 0) {d : FpSpace p} (hd : d ≠ 0) :
    0 ≤ conePairing (O.Z.F γ d) (O.embed u) := by
  obtain ⟨n, hn, hi⟩ := ((stableGL.atTopSubgroup g).and (eventually_gt_atTop i)).exists
  refine O.matrixNonneg_25 h hG hγ (rangeImage_3 hn hi hu) (fun d _ => ?_) hd
  filter_upwards [hz, submoduleBound_6 d] with m hm hB
  rw [← onePointEqRangeRenaming h hG, hm _ hB, hm _ bot_le]

theorem finrankIdentityEqZero_2 (g : stableGLModPow p j) (i : ℕ) {d : FpSpace p} (hd : d ≠ 0) :
    L2Filtration.PairingsCancelOnSteps (O.G' (column g i)) (O.lowRange g i) (O.Z.F γ d) ∧ conePairing (O.lowRange g i) (O.Z.F γ d) = 0 := by
  obtain ⟨topInProof, off⟩ := O.finrankIdentityEqZero h hG g i
  obtain ⟨n, hn, hi⟩ := ((stableGL.atTopSubgroup g).and (eventually_gt_atTop i)).exists
  have h₁ : 0 ≤ conePairing (O.lowRange g i) (O.Z.F γ d) := by
    refine (O.Z.coneImpl (matrixBound_58 O.T.mass (O.lowRange g i)) n (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
    · exact O.matrixNonneg_26 h hG g i (dNeZero_2 hd)
    · obtain ⟨I, hI, on⟩ := existsDisjointRangeImage h hG hφ hφ'
      obtain ⟨k, e⟩ := off _ (fixMatrixZMod hn hi hI on)
      rw [topInProof.sEqStep, matrixIdentity, e, zero_add] at k
      rw [Set.mem_ofPred_eq, O.H_one_eq_embed φ hφ, matrixIdentity]
      exact k.ge
  have h₂ := ((O.succCondition_2 h hG (zModNeZero g i)).coneAckMembershipNe hγ).1 d hd
  have h₃ := topInProof.matrixNonpos (O.Z.F γ d)
  rw [topInProof.sEqStep]
  rw [matrixIdentity] at h₁ h₂
  rw [matrixIdentity (O.lowRange g i)]
  constructor <;> linarith
end LiftingModel

end ArithmeticProofFramework.ResidueGeometry

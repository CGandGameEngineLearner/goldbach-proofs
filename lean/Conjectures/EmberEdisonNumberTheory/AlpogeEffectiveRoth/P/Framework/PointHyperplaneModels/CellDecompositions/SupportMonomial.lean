module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.SumMemSubmodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}

structure SupportMonomialTopRangeKyData (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : BinaryForms.TopIntSmulSubData M) : Prop where
  topInProof : L2Filtration.IsOpposite n n'
  range : c.R = R
  z : c.z = roundedTruncation R ((κ • n).shift θ)
  appInProof_2 : ∀ S, L2Filtration.PairingsCancelAt n n' S → L2Filtration.PairingsCancelAt c.z c.z' S

theorem existsCellIffInvNeZero {n n' : M.F} (h : L2Filtration.IsOpposite n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, SupportMonomialTopRangeKyData n n' κ θ R c := by
  obtain ⟨c, h₁, h₂, h₃⟩ := cellIff h (inv_ne_zero hκ) θ R
  exact ⟨c, h, h₁, by rwa [inv_inv] at h₂, h₃⟩

theorem supportMonomialGe (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : L2Filtration.IsOpposite n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) :
    SupportMonomialTopRangeKyData n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (supportMonomial_3 p h j θ ϱ) := by
  obtain ⟨h₁, h₂, h₃⟩ := (cellIff h (powNeZero_3 p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, h₁, h₂.trans (by rw [inv_inv]), h₃⟩

theorem zIdentityIdentity (f : M.Sub Unit →o N.Sub Unit) (hvImpl ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ) (n : M.F) :
    L2Filtration.mapRankPreserving f hvImpl ht (roundedTruncation R ((κ • n).shift θ)) = roundedTruncation R ((κ • L2Filtration.mapRankPreserving f hvImpl ht n).shift θ) := by
  rw [← L2Filtration.lipschitzWithMkOneEq]
  exact congrArg (L2Filtration.discretize 1 0 one_pos) (L2Filtration.stepIdentityApplyIteEq_2 f hvImpl ht R ((κ • n).shift θ))

namespace SupportMonomialTopRangeKyData
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : BinaryForms.TopIntSmulSubData M} (h : SupportMonomialTopRangeKyData n n' κ θ R c)
include h
theorem comapBound {x} (hx : L2Filtration.PairingsCancelOnSteps n n' x) : L2Filtration.PairingsCancelOnSteps c.z c.z' x := fun a => h.appInProof_2 _ (hx a)

theorem comapBoundZeroLeOneLe : L2Filtration.PairingsCancelOnSteps n n' c.z ∧ L2Filtration.PairingsCancelOnSteps n n' c.z' :=
  h.topInProof.matrixNonposMatrixIdentity_2 c.topInProof (h.comapBound h.topInProof.constSmul) (h.comapBound h.topInProof.constSmulConst)

theorem topComapBound {u u'} (hu : L2Filtration.IsOpposite u u') (h₁ : L2Filtration.PairingsCancelOnSteps u u' n) (h₂ : L2Filtration.PairingsCancelOnSteps u u' n') :
    L2Filtration.PairingsCancelOnSteps u u' c.z ∧ L2Filtration.PairingsCancelOnSteps u u' c.z' :=
  have := h.topInProof.matrixNonposMatrixIdentity_2 hu h₁ h₂
  hu.matrixNonposMatrixIdentity_2 c.topInProof (h.comapBound this.1) (h.comapBound this.2)

theorem yIdentity_9 {y} (hy : L2Filtration.IsOpposite c.z y) (hk : L2Filtration.PairingsCancelOnSteps n n' y) : c.z' = y := (c.topInProof.yIdentity_14 hy (h.comapBound hk)).symm

theorem stepIdentity_45 (hκ : κ ≠ 0) (a : ℝ) : c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, L2Filtration.stepBoundInProof hκ _ _⟩), .inr (.inl rfl)]

theorem filterLeDist (hM : M.mass = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.truncate ϱ) + 2 / κ ∧ dist (κ⁻¹ • c.z') n' ≤ dist n (n.truncate ϱ) + 2 / κ := by
  have hM' : totalRank (M.Sub Unit) = 1 := hM
  have e : dist (κ⁻¹ • c.z') n' = dist (κ⁻¹ • c.z) n := by
    refine L2Filtration.IsOpposite.distIdentity_11 (valueEqZero_12 c.topInProof _) h.topInProof ((h.topInProof.sEqStep _).2 ?_) fun a => ?_
    · exact IdealIndRenameBindData.smul ((h.topInProof.sEqStep _).1 h.comapBoundZeroLeOneLe.2) _
    · exact (h.comapBound h.topInProof.constSmul a).smul _
  rw [e, and_self]
  have h₁ : dist c.z (((κ • n).shift θ).truncate R) ≤ 1 := by
    simpa only [h.z, roundedTruncation, hM', Real.sqrt_one, mul_one, dist_comm] using
      L2Filtration.distLeMul (θ := 0) one_pos (((κ • n).shift θ).truncate R)
  have h₂ : dist (((κ • n).shift θ).truncate R) ((κ • n).truncate R) ≤ 1 := by
    refine ((L2Filtration.lipschitzWithGtLam _).dist_le_mul _ _).trans ?_
    rwa [L2Filtration.distIdentity_14 hM', NNReal.coe_one, one_mul]
  have h₃ : dist ((κ • n).truncate R) (κ • n) = κ * dist n (n.truncate ϱ) := by
    rw [hR, L2Filtration.mulIdentity_66 hκ, RadialMetricAction.distIdentity, dist_comm]
  have h₄ := dist_triangle4 c.z (((κ • n).shift θ).truncate R) ((κ • n).truncate R) (κ • n)
  have hκ' : (0 : ℝ) < κ := by positivity
  calc dist (κ⁻¹ • c.z) n = dist (κ⁻¹ • c.z) (κ⁻¹ • κ • n) := by rw [← mul_smul, inv_mul_cancel₀ hκ, one_smul]
    _ = dist c.z (κ • n) / κ := by rw [RadialMetricAction.distIdentity, NNReal.coe_inv, inv_mul_eq_div]
    _ ≤ (κ * dist n (n.truncate ϱ) + 2) / κ := by gcongr; linarith
    _ = _ := by field_simp
end SupportMonomialTopRangeKyData

section hGInProof_12
variable (e : BinaryForms.TopIntSmulSubData M) {x : ℤ → M.F} {R : ℕ}

private theorem affineEqSpecMap (hx : ∀ m, IsIntegerStepWithin (x m) R) : ∃ y : M.F, IsIntegerStepWithin y R ∧ L2Filtration.PairingsCancelOnSteps e.z e.z' y ∧
    ∀ m t, y.step t ⊓ iteratedPreimage e m = (x m).step t ⊓ iteratedPreimage e m := by
  have int : ∀ a : ℝ, ((mulMemLinearMap e).sup fun m => (x m).step a ⊓ iteratedPreimage e m) =
      (mulMemLinearMap e).sup fun m => (x m).step (⌈a⌉ : ℤ) ⊓ iteratedPreimage e m := fun a => by simp only [← (hx _).1 a]
  have low : ((mulMemLinearMap e).sup fun m => (x m).step (-R) ⊓ iteratedPreimage e m) = ⊤ := by
    simp only [(hx _).2.1, top_inf_eq]
    exact supEqTop e
  have high : ((mulMemLinearMap e).sup fun m => (x m).step (R + 1) ⊓ iteratedPreimage e m) = ⊥ := by simp [(hx _).2.2]
  have linearMapIff : IsL2Filtration fun a : ℝ => (mulMemLinearMap e).sup fun m => (x m).step a ⊓ iteratedPreimage e m := by
    refine .lowInt (fun a b h => Finset.sup_mono_fun fun m _ => inf_le_inf_right _ ((x m).anti h))
      (fun a => ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩) ⟨-R, low⟩ ⟨R + 1, high⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    rw [int s, int a, this]
  refine ⟨linearMapIff.toL2Filtration, ⟨int, low, high⟩, fun a => ?_, fun m t => ?_⟩
  · rw [IsL2Filtration.stepEqApp]
    exact supInProof_2 _ fun m => inf_le_right
  rw [IsL2Filtration.stepEqApp, supEqBot _ fun m => inf_le_right]
  split_ifs with hm
  · rfl
  · rw [iteratedPreimageEqBot hm, inf_bot_eq]

theorem existsIntMono (cs : ℤ → BinaryForms.TopIntSmulSubData M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, L2Filtration.PairingsCancelOnSteps e.z e.z' (cs m).z ∧ L2Filtration.PairingsCancelOnSteps e.z e.z' (cs m).z') : ∃ c, SupportMonomialComapBoundStepStep e c cs := by
  obtain ⟨y, int, grpOverEqSpan, hy⟩ := affineEqSpecMap e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hy'⟩ := affineEqSpecMap e fun m => (cs m).isIntegralIff.mono (hR m)
  refine ⟨⟨y, y', R, L2Filtration.leOrGtConstIdentity (fun a b hab => ?_) ?_, int⟩, ⟨grpOverEqSpan, ky'⟩, fun m t => ⟨hy m t, hy' m t⟩⟩
  · refine sEqT (e.topInProof.unfoldMatrixNonpos (grpOverEqSpan a) (ky' b)).2 (L2Filtration.mapInProof_2 _ _) fun m _ => ?_
    rw [inf_inf_distrib_right, hy, hy', ← inf_inf_distrib_right, (cs m).topInProof.stepIdentity_11 hab]
  · have mean : ∀ {u : M.F}, L2Filtration.PairingsCancelOnSteps e.z e.z' u → u.firstMoment = ∑ m ∈ mulMemLinearMap e, conePairing (L2Filtration.ofLatticeElement (iteratedPreimage e m)) u := fun hu => by
      simpa [L2Filtration.topEqConst, L2Filtration.matrixEqMul] using matrixIdentity_189 e.topInProof.mapInProof hu
    rw [mean grpOverEqSpan, mean ky', ← Finset.sum_add_distrib]
    refine (Finset.sum_eq_zero fun m _ => ?_).ge
    have swap := (cs m).topInProof.matrixNonposMatrixIdentity_2 e.topInProof (hk m).1 (hk m).2
    rw [matrixIdentity_393 (hy m), matrixIdentity_393 (hy' m)]
    exact iteratedPreimage_3 (cs m).topInProof swap.1 swap.2 m
end hGInProof_12

def supportMonomial_11 (c : BinaryForms.TopIntSmulSubData M) (k : ℤ) : BinaryForms.TopIntSmulSubData M :=
  ⟨c.z.shift k, c.z'.shift (-k), c.R + k.natAbs, c.topInProof.natAbsInProof k, c.int.natAbsInProof k⟩

theorem supportMonomial_12 {c : BinaryForms.TopIntSmulSubData M} {n n' : M.F} (h : L2Filtration.PairingsCancelOnSteps n n' c.z ∧ L2Filtration.PairingsCancelOnSteps n n' c.z') (k : ℤ) :
    L2Filtration.PairingsCancelOnSteps n n' (supportMonomial_11 c k).z ∧ L2Filtration.PairingsCancelOnSteps n n' (supportMonomial_11 c k).z' :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩

end ArithmeticProofFramework.ResidueGeometry

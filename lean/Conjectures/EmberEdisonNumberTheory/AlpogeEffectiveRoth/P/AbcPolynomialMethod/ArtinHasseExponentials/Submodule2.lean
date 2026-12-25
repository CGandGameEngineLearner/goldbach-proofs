module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.SubalgebraSubalgebraEnd
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.RestrictSupportUnivSpanRightTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} (G : SubalgebraEndIdemSupportIdentityData M ι)

theorem emptyEqZero : G.degreeOfEqMinpoly ∅ = 0 := by simp [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly]

theorem mulIdentity_552 {s : Set ι} {i : ι} (h : i ∈ s) : G.degreeOfEqMinpoly s * G.π i = G.π i := by
  rw [← G.inlIdentitySumEqSingleEq, G.mulEqInter, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]

theorem mulEqZero_45 {s : Set ι} {i : ι} (h : i ∉ s) : G.degreeOfEqMinpoly s * G.π i = 0 := by
  rw [← G.inlIdentitySumEqSingleEq, G.mulEqInter, Set.inter_singleton_eq_empty.2 h, emptyEqZero G]

theorem mulIdentity_713 {f g : M.toSubmoduleSystem.subalgebraEnd} {s : Set ι} (h : ∀ i ∈ s, f * G.π i = g * G.π i) :
    f * G.degreeOfEqMinpoly s = g * G.degreeOfEqMinpoly s := by
  simp only [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · rw [mul_zero, mul_zero]

theorem fEqZero_5 {f : M.toSubmoduleSystem.subalgebraEnd} (h : ∀ i, f * G.π i = 0) : f = 0 := by
  rw [← mul_one f, ← G.univEqOne_2, mulIdentity_713 G (g := 0) fun i _ => by rw [h, zero_mul], zero_mul]

section shift
variable {f : M.toSubmoduleSystem.subalgebraEnd} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h

theorem mulIdentity_1364 (i : ι) : f * G.π i = G.π (φ i) * f * G.π i := by
  rw [← h, mul_assoc, G.idem]

theorem mulIdentity_224 (hs : ∀ i ∈ s, φ i ∈ s') : G.degreeOfEqMinpoly s' * f * G.degreeOfEqMinpoly s = f * G.degreeOfEqMinpoly s :=
  mulIdentity_713 G fun i hi => by rw [mul_assoc, h, ← mul_assoc, mulIdentity_552 G (hs i hi)]

theorem mulEqZero_13 (hs : ∀ i ∈ s, φ i ∉ s') : G.degreeOfEqMinpoly s' * f * G.degreeOfEqMinpoly s = 0 := by
  rw [mulIdentity_713 G (g := 0) fun i hi => by
    rw [mul_assoc, h, ← mul_assoc, mulEqZero_45 G (hs i hi), zero_mul, zero_mul], zero_mul]

theorem hneSupportLe (hs : ∀ i ∈ s, φ i ∈ s') : (G.intermediateFieldGt s).subInProof_3 f ≤ G.intermediateFieldGt s' :=
  (G.sBoundSubIdentityLe (mulIdentity_1364 G h) s).trans (G.sBoundSubLe fun _ ⟨i, hi, e⟩ _ => e ▸ hs i hi)

end shift

def submoduleSubalgebraEnd (A B : M.Sub Unit) : Submodule K M.toSubmoduleSystem.subalgebraEnd where
  carrier := {f | A.subInProof_3 f ≤ B}
  add_mem' {f g} hf hg := (Sub.addBound_11 f g A).trans (sup_le hf hg)
  zero_mem' := (Sub.botIdentity A).trans_le bot_le
  smul_mem' c f hf := (Sub.smulMemLe c f A).trans hf

def submoduleInProof_89 (e' e : M.toSubmoduleSystem.subalgebraEnd) : Submodule K M.toSubmoduleSystem.subalgebraEnd where
  carrier := {f | e' * f * e = 0}
  add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
  zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
  smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]

theorem submoduleIffMul_2 {e' e f : M.toSubmoduleSystem.subalgebraEnd} : f ∈ submoduleInProof_89 e' e ↔ e' * f * e = 0 := .rfl

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.RestrictSupportUnivSpanRightTheory

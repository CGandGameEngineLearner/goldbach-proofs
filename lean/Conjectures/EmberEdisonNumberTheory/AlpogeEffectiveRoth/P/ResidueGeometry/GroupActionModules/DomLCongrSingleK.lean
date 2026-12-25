module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.FrangeAct
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.Low
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.LinearEquivDilatransvection

@[expose] public section

open Filter
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} {k k' : ℕ →₀ ℤ} {g : stableGLModPow p m}

theorem valueEqZero_110 {c : ℤ} {v : VectorModPow p m} : v ∈ subringInProof_44 p m k c ↔ ∀ l, k l ≠ c → v l = 0 := Finsupp.mem_supported' _ _

theorem iffSubmoduleMemMapEquiv {N : subringInProof_5 p m} {v : VectorModPow p m} : v ∈ valuationStrictBound g N ↔ g.1.symm v ∈ N := Submodule.mem_map_equiv _

theorem submoduleLinearEquivEq {N N' : subringInProof_5 p m} (h : ∀ v, g.1 v ∈ N' ↔ v ∈ N) : valuationStrictBound g N = N' :=
  Submodule.ext fun v => by rw [iffSubmoduleMemMapEquiv, ← h, LinearEquiv.apply_symm_apply]

theorem aevalIdentityIdentity_3 (g : stableGLModPow p m) (v : VectorModPow p m) : valuationStrictBound g (aevalIdentity_2 v) = aevalIdentity_2 (g.1 v) := by
  rw [valuationStrictBound, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]

theorem finrankLeTotalDegree (l : ℕ) : ResidueGeometry.column (1 : stableGLModPow p m) l = basisVec l := rfl
theorem subgroupZMod.mulIdentity_106 (g g' : stableGLModPow p m) (v : VectorModPow p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem SubringSubmoduleSubfieldCondition.mul {g' : stableGLModPow p m} {k'' : ℕ →₀ ℤ} (h : SubringSubmoduleSubfieldCondition g k' k'') (h' : SubringSubmoduleSubfieldCondition g' k k') : SubringSubmoduleSubfieldCondition (g * g') k k'' :=
  fun c => by rw [← h c, ← h' c, valuationStrictBound, valuationStrictBound, valuationStrictBound, ← Submodule.map_comp]; rfl
theorem leAntisymmLeISupOfLe {N : subringInProof_5 p m} {c : ℤ} (h : N ≤ subringInProof_44 p m k c) : ConstantHAbcStatementCondition k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem submoduleEqErase_2 (a : ℕ) (u : VectorModPow p m) : (submoduleInProof_42 a u).1 (basisVec a) = basisVec a + u.erase a := by
  rw [submoduleEqErase, Finsupp.single_eq_same, one_smul]
theorem submoduleEqV_5 {a : ℕ} (u : VectorModPow p m) {v : VectorModPow p m} (h : v a = 0) : (submoduleInProof_42 a u).1 v = v := by
  rw [submoduleEqErase, h, zero_smul, add_zero]
theorem submoduleIdentity_25 {a l : ℕ} (u : VectorModPow p m) (h : l ≠ a) : (submoduleInProof_42 a u).1 (basisVec l) = basisVec l :=
  submoduleEqV_5 u (Finsupp.single_eq_of_ne h.symm)
theorem submoduleIdentity_228 (a : ℕ) (u v : VectorModPow p m) : (submoduleInProof_42 a u).1 v a = v a := by simp [submoduleEqErase]
theorem submoduleInProof_133 {a : ℕ} {u : VectorModPow p m} (h : u.erase a ∈ subringInProof_44 p m k (k a)) : SubringSubmoduleSubfieldCondition (submoduleInProof_42 a u) k k := fun c =>
  submoduleLinearEquivEq fun v => by
    rcases eq_or_ne (k a) c with rfl | ne
    · rw [submoduleEqErase, Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)]
    · refine ⟨fun H => ?_, fun H => ?_⟩
      · rwa [submoduleEqV_5 u ((submoduleIdentity_228 a u v).symm.trans (valueEqZero_110.1 H a ne))] at H
      · rwa [submoduleEqV_5 u (valueEqZero_110.1 H a ne)]

def finsuppLapply_3 (b : ℕ) (u : (ZMod (p ^ (m + 1)))ˣ) : stableGLModPow p m :=
  SupportSingleSubsetIsDenseTheory.linearEquivDilatransvection (Finsupp.lapply b) ((u.1 - 1) • basisVec b) (by simp)
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l : ℕ} (u : (ZMod (p ^ (m + 1)))ˣ)
theorem finsuppLapplyEqAdd (v : VectorModPow p m) : (finsuppLapply_3 b u).1 v = v + v b • (u.1 - 1) • basisVec b := SupportSingleSubsetIsDenseTheory.addIdentity_81 _ _ v
theorem finsuppLapplyEqMul_2 (v : VectorModPow p m) : (finsuppLapply_3 b u).1 v b = u * v b := by
  simp [finsuppLapplyEqAdd, sub_mul, mul_comm (v b)]
theorem finsuppLapplyIdentity_13 (h : l ≠ b) (v : VectorModPow p m) : (finsuppLapply_3 b u).1 v l = v l := by
  simp [finsuppLapplyEqAdd, Finsupp.single_eq_of_ne h]
theorem finsuppLapplyIdentity_7 : (finsuppLapply_3 b u).1 (basisVec b) = u.1 • basisVec b := by
  rw [finsuppLapplyEqAdd, Finsupp.single_eq_same, one_smul, sub_smul, one_smul, add_sub_cancel]
theorem finsuppLapplyIdentity_9 (h : l ≠ b) : (finsuppLapply_3 b u).1 (basisVec l) = basisVec l := by
  rw [finsuppLapplyEqAdd, Finsupp.single_eq_of_ne h.symm, zero_smul, add_zero]
theorem finsuppLapplyIff (v : VectorModPow p m) (l : ℕ) : (finsuppLapply_3 b u).1 v l = 0 ↔ v l = 0 := by
  rcases eq_or_ne l b with rfl | h
  · rw [finsuppLapplyEqMul_2, Units.mul_right_eq_zero]
  · rw [finsuppLapplyIdentity_13 u h]
theorem finsuppLapply_5 (b : ℕ) (k : ℕ →₀ ℤ) : SubringSubmoduleSubfieldCondition (finsuppLapply_3 b u) k k := fun _ =>
  submoduleLinearEquivEq fun v => by simp only [valueEqZero_110, finsuppLapplyIff]

def finsuppDomLCongr (p m a b : ℕ) : stableGLModPow p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), ((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
theorem equivIdentity (a b l : ℕ) : (finsuppDomLCongr p m a b).1 (basisVec l) = basisVec (Equiv.swap a b l) := Finsupp.domLCongr_single ..

theorem finrankIdentityIdentity_6 (h : a ≠ b) : ∃ g : stableGLModPow p m, ResidueGeometry.column g 0 = basisVec a ∧ ResidueGeometry.column g 1 = basisVec b := by
  refine ⟨finsuppDomLCongr p m 0 a * finsuppDomLCongr p m 1 (Equiv.swap 0 a b), ?_, ?_⟩
  · have : Equiv.swap 0 a b ≠ 0 := fun e => h (by simpa using (Equiv.swap_apply_eq_iff.1 e).symm)
    rw [ResidueGeometry.column, subgroupZMod.mulIdentity_106, equivIdentity, Equiv.swap_apply_of_ne_of_ne zero_ne_one this.symm, equivIdentity,
      Equiv.swap_apply_left]
  · rw [ResidueGeometry.column, subgroupZMod.mulIdentity_106, equivIdentity, Equiv.swap_apply_left, equivIdentity, Equiv.swap_apply_self]

end ArithmeticProofFramework.PrimePowerModules

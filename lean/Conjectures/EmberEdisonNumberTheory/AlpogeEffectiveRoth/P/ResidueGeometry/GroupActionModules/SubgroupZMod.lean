module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.DomLCongrSingleK

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory
open ArithmeticProofFramework.ResidueGeometry
variable {p m a b : ℕ}

def submatrixEqMul (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem finsuppAddApplyMem (h : a ≠ b) (l : ℕ) : submatrixEqMul a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [submatrixEqMul, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  grind
theorem spanIdentity_74 (h : a ≠ b) : subringInProof_44 p m (submatrixEqMul a b) 1 = .span _ {basisVec a, basisVec b} := by
  have : {l | submatrixEqMul a b l = 1} = {a, b} := Set.ext fun l => by
    simp only [Set.mem_ofPred_eq, finsuppAddApplyMem h, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    grind
  rw [subringInProof_44, this, Finsupp.supported_eq_span_single, Set.image_pair]

theorem aevalIdentityIdentity_43 (v : VectorModPow p m) : aevalIdentity_2 (-v) = aevalIdentity_2 v := by
  rw [← neg_one_smul (ZMod (p ^ (m + 1))) v]
  exact Submodule.span_singleton_smul_eq isUnit_neg_one v
theorem aevalIdentityIdentity_118 {u : ZMod (p ^ (m + 1))} (hu : IsUnit u) (n : ℕ) (v : VectorModPow p m) : aevalIdentity_2 (n • u • v) = aevalIdentity_2 (n • v) := by
  rw [smul_comm]
  exact Submodule.span_singleton_smul_eq hu _
theorem aevalIdentitySup (i : ℕ) (s : ZMod (p ^ (m + 1))) : (primrecGtUnpair_2 i a b s).FG :=
  (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem submoduleSpanInProof_11 (v w : VectorModPow p m) : (Submodule.span _ {v, w} : subringInProof_5 p m).FG := Submodule.fg_span (Set.toFinite _)
theorem spanBound_12 (i : ℕ) (s : ZMod (p ^ (m + 1))) : primrecGtUnpair_2 i a b s ≤ .span _ {basisVec a, basisVec b} := by
  have ha : basisVec a ∈ (.span _ {basisVec a, basisVec b} : subringInProof_5 p m) := Submodule.subset_span (by simp)
  have hb : basisVec b ∈ (.span _ {basisVec a, basisVec b} : subringInProof_5 p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem hb _))
theorem subringIdentity_7 {g : stableGLModPow p m} (h₀ : ResidueGeometry.column g 0 = basisVec a) (h₁ : ResidueGeometry.column g 1 = basisVec b) (s : ZMod (p ^ (m + 1))) :
    subringInProof_63 g s = primrecGtUnpair_2 0 a b s := by
  rw [subringInProof_63, primrecGtUnpair_2, h₀, h₁, Submodule.span_insert, pow_zero, one_smul, zero_add, pow_one, Nat.cast_smul_eq_nsmul]

theorem spanEqSubring [Fact p.Prime] : hyp 1 a ⊔ .span _ {basisVec a, basisVec b} = (⊤ : subringInProof_5 p m) :=
  top_le_iff.1 ((isComplSpan (1 : stableGLModPow p m) a).symm.sup_eq_top.ge.trans
    (sup_le_sup_left (Submodule.span_mono (by simp [finrankLeTotalDegree])) _))
theorem spanEqAevalIdentity [Fact p.Prime] (h : a ≠ b) : hyp 1 a ⊓ .span _ {basisVec a, basisVec b} = (aevalIdentity_2 (basisVec b) : subringInProof_5 p m) := by
  have le : (aevalIdentity_2 (basisVec b) : subringInProof_5 p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem ..).2 (subgroupZModIff.2 (Finsupp.single_eq_of_ne h))
  rw [Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    ← finrankLeTotalDegree a, (isComplSpan (1 : stableGLModPow p m) a).inf_eq_bot, sup_bot_eq]

theorem finsuppLapplyEqMul (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    valuationStrictBound (finsuppLapply_3 b u) (primrecGtUnpair_2 i a b s) = primrecGtUnpair_2 i a b (s * u.1) := by
  rw [primrecGtUnpair_2, primrecGtUnpair_2, valuationStrictBound, Submodule.map_sup, ← valuationStrictBound, ← valuationStrictBound, aevalIdentityIdentity_3, aevalIdentityIdentity_3, map_nsmul, map_nsmul, map_add, map_smul, finsuppLapplyIdentity_7,
    finsuppLapplyIdentity_9 u h, aevalIdentityIdentity_118 u.isUnit, smul_smul]

def subgroupZMod_26 (p m a b : ℕ) : stableGLModPow p m := submoduleInProof_42 a (basisVec b) * finsuppLapply_3 b (-1)
theorem subgroupZModEqSubmoduleSubfield_2 (h : a ≠ b) : (subgroupZMod_26 p m a b).1 (basisVec a) = basisVec a + basisVec b := by
  rw [subgroupZMod_26, subgroupZMod.mulIdentity_106, finsuppLapplyIdentity_9 _ h, submoduleEqErase_2, Finsupp.erase_single_ne h]
theorem subgroupZModEqSubmoduleSubfield (h : a ≠ b) : (subgroupZMod_26 p m a b).1 (basisVec b) = -basisVec b := by
  rw [subgroupZMod_26, subgroupZMod.mulIdentity_106, finsuppLapplyIdentity_7, map_smul, submoduleIdentity_25 _ h.symm, Units.val_neg, Units.val_one, neg_one_smul]
theorem subgroupZModIdentity_3 (h : a ≠ b) : valuationStrictBound (subgroupZMod_26 p m a b) (primrecGtUnpair_2 0 a b 1) = primrecGtUnpair_2 0 a b 0 := by
  rw [primrecGtUnpair_2, primrecGtUnpair_2, valuationStrictBound, Submodule.map_sup, ← valuationStrictBound, ← valuationStrictBound, aevalIdentityIdentity_3, aevalIdentityIdentity_3, map_nsmul, map_nsmul, map_add, map_smul, subgroupZModEqSubmoduleSubfield_2 h,
    subgroupZModEqSubmoduleSubfield h, smul_neg (p ^ (0 + 1)), aevalIdentityIdentity_43, one_smul, zero_smul, add_neg_cancel_right, add_zero]
theorem subgroupZMod_39 (h : a ≠ b) : SubringSubmoduleSubfieldCondition (subgroupZMod_26 p m a b) (submatrixEqMul a b) (submatrixEqMul a b) := by
  refine (submoduleInProof_133 ?_).mul (finsuppLapply_5 _ b _)
  rw [Finsupp.erase_single_ne h, finsuppAddApplyMem h a, ite_eq_left (by simp), spanIdentity_74 h]
  exact Submodule.subset_span (by simp)

end ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory

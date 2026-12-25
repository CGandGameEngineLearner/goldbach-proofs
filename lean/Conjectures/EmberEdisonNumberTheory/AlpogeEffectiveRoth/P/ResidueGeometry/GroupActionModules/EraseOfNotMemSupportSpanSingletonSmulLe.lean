module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.FrangeAct
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.Low

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.DisjointEraseApplyTheory
open ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : subringInProof_5 p m} {u v : VectorModPow p m}
  {s q : ZMod (p ^ (m + 1))}

theorem mulIdentity_106 (g g' : stableGLModPow p m) (v : VectorModPow p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem aevalIdentityIdentity_3 (g : stableGLModPow p m) (v : VectorModPow p m) : valuationStrictBound g (aevalIdentity_2 v) = aevalIdentity_2 (g.1 v) := by
  rw [aevalIdentity_2, spanIdentity_21, Set.image_singleton]

theorem submoduleEqV_6 (u : VectorModPow p m) (h : v a = 0) : (submoduleInProof_42 a u).1 v = v := by rw [submoduleEqErase, h, zero_smul, add_zero]

theorem submoduleEqN (u : VectorModPow p m) (h : N ≤ hyp 1 a) : valuationStrictBound (submoduleInProof_42 a u) N = N := by
  ext v
  refine ⟨?_, fun hvImpl => ⟨v, hvImpl, submoduleEqV_6 u (subgroupZModIff.1 (h hvImpl))⟩⟩
  rintro ⟨w, hw, rfl⟩
  exact (submoduleEqV_6 u (subgroupZModIff.1 (h hw))).symm ▸ hw

theorem submoduleIdentity_203 (a : ℕ) (u : VectorModPow p m) : submoduleInProof_42 a (-u) = (submoduleInProof_42 a u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← submoduleIdentity_21, neg_add_cancel, submoduleEqZ])

theorem submoduleEqN_3 (h : ∀ v ∈ N, v a • u.erase a ∈ N) : valuationStrictBound (submoduleInProof_42 a u) N = N := by
  refine le_antisymm ?_ fun v hvImpl => ⟨(submoduleInProof_42 a (-u)).1 v, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact N.add_mem hw (h w hw)
  · rw [submoduleEqErase, Finsupp.erase_neg, smul_neg]
    exact N.add_mem hvImpl (N.neg_mem (h v hvImpl))
  · change (submoduleInProof_42 a u * submoduleInProof_42 a (-u)).1 v = v
    rw [submoduleIdentity_203, mul_inv_cancel]; rfl

theorem valueEqZero_110 {w : ℤ} : v ∈ subringInProof_44 p m k w ↔ ∀ l, k l ≠ w → v l = 0 := Finsupp.mem_supported' _ _

theorem submoduleInProof_133 (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    SubringSubmoduleSubfieldCondition (submoduleInProof_42 a (q • basisVec b : VectorModPow p m)) k k := fun w => by
  refine submoduleEqN_3 fun v hvImpl => valueEqZero_110.2 fun l hl => ?_
  by_cases ha : k a = w
  · have : l ≠ b := fun e => hl (by rw [e, h, ha])
    simp [Finsupp.erase_apply, this]
  · simp [valueEqZero_110.1 hvImpl a ha]

theorem leAntisymmLeISupOfLe {w : ℤ} (h : N ≤ subringInProof_44 p m k w) : ConstantHAbcStatementCondition k N :=
  le_antisymm (le_iSup_of_le w (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem leAntisymmSupLe_2 (h : ConstantHAbcStatementCondition k N) (h' : ConstantHAbcStatementCondition k N') : ConstantHAbcStatementCondition k (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · exact h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left)
  · exact h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)

theorem finsuppSingle_15 (h : N ≤ hyp 1 a) : ConstantHAbcStatementCondition (Finsupp.single a 1) N := by
  refine leAntisymmLeISupOfLe (w := 0) fun v hvImpl => valueEqZero_110.2 fun l hl => ?_
  obtain rfl : a = l := by_contra fun e => hl (Finsupp.single_eq_of_ne (Ne.symm e))
  exact subgroupZModIff.1 (h hvImpl)

theorem finsuppSingle_20 (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) : ConstantHAbcStatementCondition k (aevalIdentity_2 (q • basisVec a : VectorModPow p m)) := by
  refine leAntisymmLeISupOfLe (w := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (valueEqZero_110.2 fun l hl => ?_))
  have : l ≠ a := fun e => hl (by rw [e])
  simp [this]

theorem inlIdentity_26 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : primrecGtUnpair_2 i a b s =
    aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) ^ i • (basisVec a + s • basisVec b)) ⊔ aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • basisVec b) := by
  simp only [primrecGtUnpair_2, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem aevalIdentity_141 (v : VectorModPow p m) : (aevalIdentity_2 v).FG := Submodule.fg_span_singleton v
theorem aevalIdentitySup (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (primrecGtUnpair_2 i a b s).FG := (aevalIdentity_141 _).sup (aevalIdentity_141 _)
theorem aevalIdentityBound (h : v c = 0) : aevalIdentity_2 v ≤ hyp 1 c := (Submodule.span_singleton_le_iff_mem _ _).2 (subgroupZModIff.2 h)
theorem supLeLe_2 (ha : c ≠ a) (hb : c ≠ b) : primrecGtUnpair_2 i a b s ≤ hyp 1 c :=
  sup_le (aevalIdentityBound (by simp [ha, hb])) (aevalIdentityBound (by simp [hb]))

theorem zMod_93 (k : ℕ →₀ ℤ) : ConstantHAbcStatementCondition k (primrecGtUnpair_2 i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [inlIdentity_26, zero_smul, add_zero]
  exact leAntisymmSupLe_2 (finsuppSingle_20 _ _ _) (finsuppSingle_20 _ _ _)

theorem submoduleEqAdd (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    valuationStrictBound (submoduleInProof_42 a (q • basisVec b)) (primrecGtUnpair_2 i a b s) = primrecGtUnpair_2 i a b (s + q) := by
  have e : (basisVec a + s • basisVec b : VectorModPow p m) a = 1 := by simp [h]
  rw [inlIdentity_26, inlIdentity_26, submoduleMapSupEq, aevalIdentityIdentity_3, aevalIdentityIdentity_3, map_smul, map_smul, submoduleEqV_6 (v := basisVec b) _ (by simp [h]), submoduleEqErase, e,
    one_smul, Finsupp.erase_of_notMem_support (by simp [h]), add_smul, add_assoc]

def natDegreeNeEval_2 (q : ZMod (p ^ (m + 1))) (c d : ℕ) : subringInProof_5 p m := aevalIdentity_2 (q • basisVec c) ⊔ aevalIdentity_2 (q • basisVec d)

theorem aevalIdentitySup_2 : (natDegreeNeEval_2 q c d).FG := (aevalIdentity_141 _).sup (aevalIdentity_141 _)
theorem finsuppSingleSupLe (k : ℕ →₀ ℤ) : ConstantHAbcStatementCondition k (natDegreeNeEval_2 q c d) := leAntisymmSupLe_2 (finsuppSingle_20 _ _ _) (finsuppSingle_20 _ _ _)
theorem supLeSubmoduleSubfieldLe (hc : a ≠ c) (hd : a ≠ d) : natDegreeNeEval_2 q c d ≤ hyp 1 a :=
  sup_le (aevalIdentityBound (by simp [hc])) (aevalIdentityBound (by simp [hd]))
theorem aevalIdentityIffZMod {w : VectorModPow p m} : w ∈ aevalIdentity_2 u ⊔ aevalIdentity_2 v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.span_insert, Submodule.mem_span_pair]
theorem oneSmulSupLeSupLe : natDegreeNeEval_2 q c d ≤ natDegreeNeEval_2 1 c d := by
  simp only [natDegreeNeEval_2, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem submoduleSubfieldIff (h : c ≠ d) : v ∈ natDegreeNeEval_2 1 c d ↔ v c • basisVec c + v d • basisVec d = v := by
  simp only [natDegreeNeEval_2, one_smul, aevalIdentityIffZMod]
  refine ⟨?_, fun e => ⟨_, _, e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [h, h.symm]

theorem isComplSubring (h : c ≠ d) : IsCompl (natDegreeNeEval_2 1 c d : subringInProof_5 p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v hvImpl hv' => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rw [← (submoduleSubfieldIff h).1 hvImpl, subgroupZModIff.1 hv'.1, subgroupZModIff.1 hv'.2, zero_smul, zero_smul, add_zero]
  · refine Submodule.mem_sup.2 ⟨v c • basisVec c + v d • basisVec d, ?_, v - (v c • basisVec c + v d • basisVec d), ⟨?_, ?_⟩, by abel⟩
    · exact (submoduleSubfieldIff h).2 (by simp [h, h.symm])
    · exact subgroupZModIff.2 (by simp [h])
    · exact subgroupZModIff.2 (by simp [h.symm])

theorem zModEqFinrankIdentity (c d i : ℕ) : (natDegreeNeEval_2 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : subringInProof_5 p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), isHomogeneousMemAlgebraMap (ResidueGeometry.column 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]; rfl

theorem submoduleIdentity_64 (h : c ≠ d) : valuationStrictBound (submoduleInProof_42 c (basisVec d)) (natDegreeNeEval_2 q c d) = natDegreeNeEval_2 q c d := by
  refine submoduleEqN_3 fun v hvImpl => ?_
  obtain ⟨x, y, rfl⟩ := aevalIdentityIffZMod.1 hvImpl
  exact aevalIdentityIffZMod.2 ⟨0, x, by simp [h]⟩

structure SubIffFamCondition (a b c d : ℕ) : Prop where
  differentiableOnIdentity : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  toAffinePoint : b ≠ c
  valuationLePow : b ≠ d
  cd : c ≠ d

theorem SubIffFamCondition.symm (h : SubIffFamCondition a b c d) : SubIffFamCondition c d a b := ⟨h.cd, h.ac.symm, h.toAffinePoint.symm, h.ad.symm, h.valuationLePow.symm, h.differentiableOnIdentity⟩
theorem existsEraseOfNotMemSupport (h : a ≠ b) : ∃ c d, SubIffFamCondition a b c d :=
  ⟨a + b + 1, a + b + 2, h, by omega, by omega, by omega, by omega, by omega⟩

def subgroupZMod_16 (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : stableGLModPow p m := submoduleInProof_42 c (q • basisVec a) * submoduleInProof_42 d (q • basisVec b)

theorem subgroupZModEqSubmoduleSubfield_3 (h : SubIffFamCondition a b c d) (v : VectorModPow p m) :
    (subgroupZMod_16 q a b c d).1 v = v + (v c * q) • basisVec a + (v d * q) • basisVec b := by
  obtain ⟨differentiableOnIdentity, ac, ad, toAffinePoint, valuationLePow, cd⟩ := h
  rw [subgroupZMod_16, mulIdentity_106, submoduleEqErase, submoduleEqErase, Finsupp.erase_of_notMem_support (by simp [valuationLePow.symm]),
    Finsupp.erase_of_notMem_support (by simp [ac.symm])]
  have e : (v + v d • q • basisVec b : VectorModPow p m) c = v c := by simp [toAffinePoint.symm]
  rw [e, mul_smul, mul_smul, add_right_comm]

theorem submoduleEqSubgroupZMod (h : SubIffFamCondition a b c d) :
    submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d) * subgroupZMod_16 q a b c d = subgroupZMod_16 q a b c d * (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [mulIdentity_106, subgroupZModEqSubmoduleSubfield_3 h, submoduleEqErase]
  obtain ⟨differentiableOnIdentity, ac, ad, toAffinePoint, valuationLePow, cd⟩ := h
  rw [Finsupp.erase_of_notMem_support (f := basisVec b) (by simp [differentiableOnIdentity]),
    Finsupp.erase_of_notMem_support (f := basisVec d) (by simp [cd])]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, ac, toAffinePoint, valuationLePow, differentiableOnIdentity.symm,
    ad.symm, cd.symm, ite_true, ite_false, smul_eq_mul]
  module

theorem subgroupZModEqAevalIdentity (h : SubIffFamCondition a b c d) : valuationStrictBound (subgroupZMod_16 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (primrecGtUnpair_2 0 c d s) =
    aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) ^ i • (basisVec a + s • basisVec b) + (basisVec c + s • basisVec d)) ⊔
      aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • basisVec b + (p : ZMod (p ^ (m + 1))) • basisVec d) := by
  rw [inlIdentity_26, submoduleMapSupEq, aevalIdentityIdentity_3, aevalIdentityIdentity_3, subgroupZModEqSubmoduleSubfield_3 h, subgroupZModEqSubmoduleSubfield_3 h]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, h.cd, h.cd.symm, ite_true, ite_false,
    smul_eq_mul]
  congr 2 <;> module

theorem subgroupZModIdentity_2 (h : SubIffFamCondition a b c d) :
    ((valuationStrictBound (subgroupZMod_16 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (primrecGtUnpair_2 0 c d s)).map (continuousLinearMapProj c)).map (continuousLinearMapProj d) = primrecGtUnpair_2 i a b s := by
  rw [subgroupZModEqAevalIdentity h, inlIdentity_26]
  simp only [Submodule.map_sup, aevalIdentity_2, Submodule.map_span, Set.image_singleton]
  obtain ⟨differentiableOnIdentity, ac, ad, toAffinePoint, valuationLePow, cd⟩ := h
  congr 3 <;> simp [continuousLinearMapProj, ac.symm, ad.symm, toAffinePoint.symm, valuationLePow.symm, cd, cd.symm]
  abel

theorem aevalIdentityIdentity_39 (h : v ∈ N) : aevalIdentity_2 (u + v) ⊔ N = aevalIdentity_2 u ⊔ N := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) h
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (u + v)) (N.neg_mem h)

theorem subgroupZModIdentity_4 (h : SubIffFamCondition a b c d) :
    valuationStrictBound (subgroupZMod_16 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (primrecGtUnpair_2 0 c d s) ⊔ natDegreeNeEval_2 1 c d = primrecGtUnpair_2 i a b s ⊔ natDegreeNeEval_2 1 c d := by
  rw [subgroupZModEqAevalIdentity h, inlIdentity_26, sup_sup_distrib_right, sup_sup_distrib_right (c := natDegreeNeEval_2 1 c d), aevalIdentityIdentity_39, aevalIdentityIdentity_39]
  · exact aevalIdentityIffZMod.2 ⟨0, p, by simp⟩
  · exact aevalIdentityIffZMod.2 ⟨1, s, by simp⟩

theorem zModDvdQ (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective q
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← Nat.sub_add_cancel hi, pow_add,
    Nat.mul_dvd_mul_iff_right (pow_pos hp.pos i)] at h
  exact_mod_cast Nat.cast_dvd_cast (α := ZMod (p ^ (m + 1))) h

theorem zModEqZero_18 (hi : i ≤ m + 1) : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * p ^ i = 0 := by
  rw [← pow_add, Nat.sub_add_cancel hi, ← Nat.cast_pow, ZMod.natCast_self]

theorem subgroupZModEqZMod (h : SubIffFamCondition a b c d) (hi : i ≤ m) :
    valuationStrictBound (subgroupZMod_16 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (primrecGtUnpair_2 0 c d s) ⊓ natDegreeNeEval_2 1 c d =
      natDegreeNeEval_2 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have z := zModEqZero_18 (p := p) (hi.trans m.le_succ)
  have e : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = p ^ (m - i) * p := by rw [← pow_succ, Nat.sub_add_comm hi]
  rw [subgroupZModEqAevalIdentity h]
  refine le_antisymm ?_ (le_inf (sup_le ?_ ?_) oneSmulSupLeSupLe)
  · rintro v ⟨hvImpl, hC⟩
    obtain ⟨x, y, rfl⟩ := aevalIdentityIffZMod.1 hvImpl
    have ha := subgroupZModIff.1 (supLeSubmoduleSubfieldLe h.ac h.ad hC)
    have hb := subgroupZModIff.1 (supLeSubmoduleSubfieldLe h.toAffinePoint h.valuationLePow hC)
    obtain ⟨differentiableOnIdentity, ac, ad, toAffinePoint, valuationLePow, cd⟩ := h
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, differentiableOnIdentity, differentiableOnIdentity.symm, ac.symm,
      ad.symm, toAffinePoint.symm, valuationLePow.symm, ite_true, ite_false, smul_eq_mul] at ha hb
    have ha' : x * p ^ i = 0 := by linear_combination ha
    have hb' : (x * s + y * p) * p ^ i = 0 := by linear_combination hb
    obtain ⟨x', hx⟩ := zModDvdQ (hi.trans m.le_succ) ha'
    obtain ⟨y', hy⟩ := zModDvdQ (hi.trans m.le_succ) hb'
    refine aevalIdentityIffZMod.2 ⟨x', y', ?_⟩
    linear_combination (norm := module) -hx • basisVec c - hy • basisVec d - ha' • basisVec a - hb' • basisVec b
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (aevalIdentityIffZMod.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • basisVec a
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (aevalIdentityIffZMod.2 ⟨0, p ^ (m - i), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • basisVec b

theorem disjointMonoLeftEq (h : SubIffFamCondition a b c d) : (primrecGtUnpair_2 i a b s ⊔ natDegreeNeEval_2 q c d) ⊓ natDegreeNeEval_2 1 c d = natDegreeNeEval_2 q c d := by
  have e : primrecGtUnpair_2 i a b s ⊓ natDegreeNeEval_2 1 c d = ⊥ := ((isComplSubring h.cd).disjoint.symm.mono_left
    (le_inf (supLeLe_2 h.ac.symm h.toAffinePoint.symm) (supLeLe_2 h.ad.symm h.valuationLePow.symm))).eq_bot
  rw [sup_comm, sup_inf_assoc_of_le _ oneSmulSupLeSupLe, e, sup_bot_eq]

end ArithmeticProofFramework.PrimePowerModules.DisjointEraseApplyTheory

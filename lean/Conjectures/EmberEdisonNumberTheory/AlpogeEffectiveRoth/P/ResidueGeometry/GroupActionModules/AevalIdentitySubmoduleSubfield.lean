module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.FrangeAct
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.Low

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.SpanSingletonEqRangeMapComapEqSelfTheory
open ArithmeticProofFramework.ResidueGeometry

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A') (B : α)
include c

theorem supAssocSupEqRightEq : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem supCommSupInfAssocOfLeEq : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, c.symm.inf_eq_bot, inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : subringInProof_5 p m} {a : ℕ}

theorem iEqSpan {n : ℕ} (I : Ideal (ZMod (p ^ n))) : ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  have gEqInl : Function.Surjective (Int.castRingHom (ZMod (p ^ n))) := ZMod.ringHom_surjective _
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (I.comap (Int.castRingHom (ZMod (p ^ n))))).principal
  have dvd : d ∣ (p : ℤ) ^ n := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hd, Ideal.mem_comap, ← Nat.cast_pow, map_natCast,
      ZMod.natCast_self]
    exact I.zero_mem
  obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow (Nat.prime_iff_prime_int.1 Fact.out) n).1 dvd
  refine ⟨i, hi, ?_⟩
  rw [← I.map_comap_of_surjective _ gEqInl, hd, Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton.2 assoc,
    Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

theorem nIdentity_15 {v : VectorModPow p m} (h : N ≤ aevalIdentity_2 v) : ∃ j ≤ m + 1, N = isHomogeneousMemAlgebraMap v j := by
  obtain ⟨i, hi, e⟩ := iEqSpan (N.comap (LinearMap.toSpanSingleton _ _ v))
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, isHomogeneousMemAlgebraMap,
    Nat.sub_sub_self hi, ← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton]
  rfl

theorem aevalIdentityBound_2 (v : VectorModPow p m) (j : ℕ) : isHomogeneousMemAlgebraMap v j ≤ aevalIdentity_2 v :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

theorem disjointInProof_6 {g : stableGLModPow p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) : Disjoint N (isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) j) :=
  (isComplSpan g l).disjoint.symm.mono h (aevalIdentityBound_2 _ j)

theorem aevalIdentityBound (g : stableGLModPow p m) {l l' : ℕ} (h : l' ≠ l) : aevalIdentity_2 (ResidueGeometry.column g l') ≤ hyp g l :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨l', h, rfl⟩)

theorem isComplAevalIdentity (a : ℕ) : IsCompl (aevalIdentity_2 (basisVec a) : subringInProof_5 p m) (hyp 1 a) := isComplSpan 1 a

theorem aevalIdentityIdentity_46 (B : subringInProof_5 p m) (a : ℕ) : B.map (continuousLinearMapProj a) = (B ⊔ aevalIdentity_2 (basisVec a)) ⊓ hyp 1 a := by
  have hSubmoduleSubfieldIdentity_6 : ∀ v : VectorModPow p m, continuousLinearMapProj a v = v - v a • basisVec a := fun v => by simp [continuousLinearMapProj]
  have line : ∀ r : ZMod (p ^ (m + 1)), r • basisVec a ∈ (aevalIdentity_2 (basisVec a) : subringInProof_5 p m) :=
    fun r => Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  ext w
  rw [Submodule.mem_map, Submodule.mem_inf, subgroupZModIff]
  constructor
  · rintro ⟨v, hvImpl, rfl⟩
    rw [hSubmoduleSubfieldIdentity_6]
    exact ⟨Submodule.sub_mem _ (Submodule.mem_sup_left hvImpl) (Submodule.mem_sup_right (line _)), by simp⟩
  · rintro ⟨hw, h0⟩
    obtain ⟨v, hvImpl, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hr : r = -v a := eq_neg_of_add_eq_zero_right (by simpa using h0)
    exact ⟨v, hvImpl, by rw [hSubmoduleSubfieldIdentity_6, hr, neg_smul, sub_eq_add_neg]⟩

theorem finsuppSingle_8 (h : N ≤ hyp 1 a) (h' : N' ≤ aevalIdentity_2 (basisVec a)) (c : ℤ) : ConstantHAbcStatementCondition (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · refine le_iSup_of_le 0 (le_inf le_sup_left fun v hvImpl => ?_)
    refine (Finsupp.mem_supported' _ _).2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun ne => hl (Finsupp.single_eq_of_ne ne)
    exact subgroupZModIff.1 (h hvImpl)
  · refine le_iSup_of_le c (le_inf le_sup_right (h'.trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)))
    exact Finsupp.single_mem_supported _ _ Finsupp.single_eq_same

theorem aevalIdentitySubmoduleSubfield {l : ℕ} (h : l ≠ a) : FinrankIdentityCondition 1 a (aevalIdentity_2 (basisVec l) : subringInProof_5 p m) ∧ FinrankIdentityCondition 1 a (hyp 1 l : subringInProof_5 p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, aevalIdentityBound 1 h⟩, .inr ⟨filterUpwardsEventuallyNeAtTop 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end ArithmeticProofFramework.PrimePowerModules.SpanSingletonEqRangeMapComapEqSelfTheory

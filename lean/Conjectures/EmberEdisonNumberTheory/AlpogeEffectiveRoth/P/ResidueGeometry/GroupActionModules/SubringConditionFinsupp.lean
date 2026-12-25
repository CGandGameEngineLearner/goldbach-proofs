module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.GroupWithZeroEqZeroOrUnit
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.MapSupLapply

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

private def zModSubmoduleSubfield_2 (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] VectorModPow p m := (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem polynomialIdentity_83 (l : ℕ) : zModSubmoduleSubfield_2 p m (Polynomial.X ^ l) = basisVec l := by
  rw [← monomial_one_right_eq_X_pow]
  exact (basisMonomials _).repr_self l

omit [Fact p.Prime] in
private theorem polynomialEqAdd (f : (ZMod (p ^ (m + 1)))[X]) :
    zModSubmoduleSubfield_2 p m (Polynomial.X * f) = supportEqAlgebraMap p m (· + 1) (zModSubmoduleSubfield_2 p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, map_add, map_add, hf, hg]
  | monomial l c =>
    simp only [← smul_X_eq_monomial, mul_smul_comm, ← pow_succ', _root_.map_smul, polynomialIdentity_83, finsuppMapDomainSingleEq]

private def colLeSpan (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem polynomialMembership_4 : Polynomial.X - 1 ∈ colLeSpan p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem zModMembership : (p : (ZMod (p ^ (m + 1)))[X]) ∈ colLeSpan p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem polynomialMemPow_2 : Polynomial.X ^ p ^ m - 1 ∈ colLeSpan p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 (SModEq.pow_pow_add_one zModMembership (SModEq.sub_mem.2 polynomialMembership_4) m)

omit [Fact p.Prime] in
private theorem evalEqZero_81 {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ colLeSpan p m ^ (m + 1)) : f.eval 1 = 0 := by
  have le : (colLeSpan p m).map (evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [colLeSpan, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩ <;> simp
  have hm := Ideal.mem_map_of_mem (evalRingHom 1) h
  rw [Ideal.map_pow] at hm
  have h0 := Ideal.pow_right_mono le (m + 1) hm
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.span_singleton_zero, Ideal.mem_bot] at h0

private theorem castMemPow (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ colLeSpan p m ^ n) :
    ∃ G : subringInProof_5 p m, X.submoduleInProof_72 Nat.cast G ∧ zModSubmoduleSubfield_2 p m f ∈ G ∧ ∀ v ∈ G, (zModSubmoduleSubfield_2 p m).symm v ∈ colLeSpan p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨_, .submoduleInProof_241 (zModSubmoduleSubfield_2 p m f).support, (Finsupp.mem_supported _ _).2 subset_rfl, fun _ _ => by simp⟩
  | succ n ih =>
    have hX : ∀ g, (supportEqAlgebraMap p m (· + 1) - LinearMap.id : VectorModPow p m →ₗ[_] _) (zModSubmoduleSubfield_2 p m g) =
        zModSubmoduleSubfield_2 p m ((Polynomial.X - 1) * g) := fun g => by
      rw [sub_mul, one_mul, map_sub, polynomialEqAdd]; rfl
    have hp : ∀ g, ((p : ZMod (p ^ (m + 1))) • LinearMap.id (R := ZMod (p ^ (m + 1)))) (zModSubmoduleSubfield_2 p m g) =
        zModSubmoduleSubfield_2 p m (p * g) := fun g => by
      rw [← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]
    rw [pow_succ' (colLeSpan p m)] at hf
    conv at hf => enter [1, 1]; rw [colLeSpan, Ideal.span_insert]
    rw [Ideal.sup_mul] at hf
    obtain ⟨_, h₁, _, h₂, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₁
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₂
    obtain ⟨G, hG, hSModEq, subfieldOneMem⟩ := ih hy
    obtain ⟨G', hG', evalAlgebraMapInProof_6, hHGInProof_3⟩ := ih hz
    have sub : ∀ v ∈ G ⊔ G', (zModSubmoduleSubfield_2 p m).symm v ∈ colLeSpan p m ^ n := fun v hvImpl => by
      obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 hvImpl
      exact map_add (zModSubmoduleSubfield_2 p m).symm u u' ▸ add_mem (subfieldOneMem u hu) (hHGInProof_3 u' hu')
    refine ⟨_, (hG.submoduleEqTop hG').polynomialIdentity_2, ?_, fun v hvImpl => ?_⟩
    · rw [map_add, ← hX, ← hp]
      exact Submodule.add_mem_sup ⟨_, Submodule.mem_sup_left hSModEq, rfl⟩ ⟨_, Submodule.mem_sup_right evalAlgebraMapInProof_6, rfl⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hvImpl
      rw [← (zModSubmoduleSubfield_2 p m).apply_symm_apply u, ← (zModSubmoduleSubfield_2 p m).apply_symm_apply u', hX, hp, ← map_add,
        LinearEquiv.symm_apply_apply, pow_succ' (colLeSpan p m)]
      exact add_mem (Ideal.mul_mem_mul polynomialMembership_4 (sub u hu)) (Ideal.mul_mem_mul zModMembership (sub u' hu'))

private theorem castAevalIdentity : X.submoduleInProof_72 Nat.cast (aevalIdentity_2 (basisVec (p ^ m) - basisVec 0)) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h0 : (zModSubmoduleSubfield_2 p m).symm (basisVec 0) = 1 := by rw [← polynomialIdentity_83, LinearEquiv.symm_apply_apply, pow_zero]
  have h1 : (zModSubmoduleSubfield_2 p m).symm (basisVec (p ^ m)) = Polynomial.X ^ p ^ m := by
    rw [← polynomialIdentity_83, LinearEquiv.symm_apply_apply]
  obtain ⟨G, hG, mem, sub⟩ := castMemPow X (m + 1) polynomialMemPow_2
  rw [← h0, ← h1, ← map_sub, LinearEquiv.apply_symm_apply] at mem
  convert hG.aevalEqRange {p ^ m, 0}
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨mem, sub_mem (submoduleSubfieldMemSubring (by simp)) (submoduleSubfieldMemSubring (by simp))⟩) fun v hvImpl => ?_
  obtain ⟨hvImpl, hs⟩ := hvImpl
  rw [subringInProof_85, Finsupp.supported_eq_span_single, Set.image_pair] at hs
  obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 hs
  have e : b + c = 0 := by
    have h := evalEqZero_81 (sub _ hvImpl)
    rw [map_add, _root_.map_smul, _root_.map_smul, h0, h1] at h
    simpa using h
  exact Submodule.mem_span_singleton.2 ⟨b, by rw [eq_neg_of_add_eq_zero_right e, smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem SubfieldActSubgroupZModModulesData.subringConditionFinsupp {a : ℕ} {v : VectorModPow p m} (h : v a = 1) : X.SubringCondition_6 (Finsupp.single a 1) (aevalIdentity_2 v) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h₁ : X.SubringCondition_6 (Finsupp.single (p ^ m) 1) (aevalIdentity_2 (basisVec (p ^ m) - basisVec 0)) := by
    refine .squareAlt m ((castAevalIdentity X).2 _ ((Submodule.span_singleton_le_iff_mem _ _).2 (sub_mem ?_ ?_)))
    · exact submoduleSubfieldMemSubring (by simp)
    · exact submoduleSubfieldMemSubring (by simp [hq.symm])
  let f : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m :=
    (Finsupp.lapply (p ^ m)).smulRight (basisVec a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have hEraseIdentity_3 : ∀ u, f u = u (p ^ m) • basisVec a - u 0 • v.erase a := fun _ => rfl
  have hf : SubalgebraEndIdemSupportIdentityData f (Finsupp.single (p ^ m) (1 : ℤ)) (Finsupp.single a (1 : ℤ)) := fun l => by
    rw [hEraseIdentity_3]
    by_cases hl : l = p ^ m
    · subst hl
      simpa [hq.symm] using submoduleSubfieldMemSubring (show a ∈ {l' | Finsupp.single a (1 : ℤ) l' = 1} by simp)
    · refine valueEqZero_135.2 fun l' hl' => ?_
      have : l' = a := by
        by_contra hNeInProof
        exact hl' (by simp [hl, hNeInProof])
      simp [this, Finsupp.single_eq_of_ne' hl]
  have e : f (basisVec (p ^ m) - basisVec 0) = v := by
    rw [hEraseIdentity_3]
    conv_rhs => rw [← Finsupp.single_add_erase a v, h]
    simp [hq.symm]
  have key := ((submoduleInProof_72.submoduleInProof_207 (Submodule.fg_span_singleton _) h₁).map hf).subringCondition
  rwa [Submodule.map_span, Set.image_singleton, e] at key

end ArithmeticProofFramework.PrimePowerModules

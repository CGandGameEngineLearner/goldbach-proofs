import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.NumberFieldEqOne
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace DvdSubModModLeTheory

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

def depMvPolynomial_2 : idealMvPowerSeries K dep →ₐ[K] MvPolynomial (elimInr dep) (idealMvPowerSeries K dep) := aeval fun v => C (X v) + X v

omit [Fact p.Prime] in
theorem coeffEqF_5 (F : idealMvPowerSeries K dep) : (depMvPolynomial_2 F).coeff 0 = F := by
  rw [← constantCoeff_eq]
  induction F using MvPolynomial.induction_on with
  | C k => simp [depMvPolynomial_2]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f v hf => rw [map_mul, map_mul, hf]; simp [depMvPolynomial_2]

theorem depIdentity_74 {G : idealMvPowerSeries K dep} (hG : G ∈ supported K {v : elimInr dep | v.1.2 = 0}) :
    isRelPrimeBind p dep K G = depMvPolynomial_2 G := by
  obtain ⟨G', rfl⟩ := (AlgHom.mem_range _).1
    (show G ∈ (rename ((↑) : {v : elimInr dep | v.1.2 = 0} → elimInr dep)).range by rwa [← supported_eq_range_rename])
  suffices e : (isRelPrimeBind p dep K).comp (rename Subtype.val) = depMvPolynomial_2.comp (rename Subtype.val) from
    DFunLike.congr_fun e G'
  refine algHom_ext fun v => ?_
  obtain ⟨v, hvImpl⟩ := v
  have hv' : v.1.2 = 0 := hvImpl
  have hu := DepWittVectorTheory.aevalIdentityEqZero (p := p) (K := K) v
  have hu' := DepWittVectorTheory.aevalIdentityEqZero (p := p) (K := idealMvPowerSeries K dep) v
  rw [hv'] at hu hu'
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, DepWittVectorTheory.depEqWittVector, hv', WittVector.add_coeff_zero,
    WittVector.map_coeff, hu, hu', depMvPolynomial_2, aeval_X]

omit [Fact p.Prime] in
theorem monomialEqOne_3 (β : ProjectiveVarietiesCondition dep) :
    (∀ j, (depMvPolynomial_2 (monomial β (1 : K))).coeff j ≠ 0 → j ≤ β) ∧ (depMvPolynomial_2 (monomial β (1 : K))).coeff β = 1 := by
  classical
  have step : ∀ (γ : ProjectiveVarietiesCondition dep) (a : elimInr dep),
      ((∀ j, (depMvPolynomial_2 (monomial γ (1 : K))).coeff j ≠ 0 → j ≤ γ) ∧ (depMvPolynomial_2 (monomial γ (1 : K))).coeff γ = 1) →
      ((∀ j, (depMvPolynomial_2 (monomial (γ + single a 1) (1 : K))).coeff j ≠ 0 → j ≤ γ + single a 1) ∧
        (depMvPolynomial_2 (monomial (γ + single a 1) (1 : K))).coeff (γ + single a 1) = 1) := by
    intro γ a ⟨hs, ht⟩
    have hc : ∀ j, (depMvPolynomial_2 (monomial (γ + single a 1) (1 : K))).coeff j =
        (depMvPolynomial_2 (monomial γ (1 : K))).coeff j * X a +
          if a ∈ j.support then (depMvPolynomial_2 (monomial γ (1 : K))).coeff (j - single a 1) else 0 := by
      intro j
      rw [monomial_add_single, pow_one, map_mul, depMvPolynomial_2, aeval_X, ← depMvPolynomial_2, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm,
        coeff_C_mul, mul_comm, coeff_mul_X']
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hc] at hj
      by_cases h1 : (depMvPolynomial_2 (monomial γ (1 : K))).coeff j = 0
      · rw [h1, zero_mul, zero_add] at hj
        split_ifs at hj with ha
        · have := hs _ hj
          rw [tsub_le_iff_right] at this
          exact this
        · exact absurd rfl hj
      · exact (hs j h1).trans le_self_add
    · have hn : ¬ γ + single a 1 ≤ γ := fun h => by
        have := h a
        simp at this
      have ha : a ∈ (γ + single a 1).support := by simp
      rw [hc, add_tsub_cancel_right, by_contra fun h => hn (hs _ h), zero_mul, zero_add]
      simp only [ha, ite_true, ht]
  induction β using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one]
    refine ⟨fun j hj => ?_, AddMonoidAlgebra.coeff_one_zero⟩
    rw [coeff_one] at hj
    split_ifs at hj with h
    · exact h ▸ le_rfl
    · exact absurd rfl hj
  | single_add a b f _ hb ih =>
    clear hb
    rw [add_comm]
    induction b with
    | zero => simpa using ih
    | succ b ihb =>
      rw [single_add, ← add_assoc]
      exact step _ a ihb

omit [Fact p.Prime] in
theorem coeffIdentity_189 {σ A : Type} [CommSemiring A] {q : ℕ} {β : σ →₀ ℕ} (hβ : ∀ v, β v < q)
    (P Q : MvPolynomial σ A) (hQ : ∀ k ∈ Q.support, ∀ v, q ∣ k v) : (P * Q).coeff β = P.coeff β * Q.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (β, 0)]
  · rintro ⟨j, k⟩ hjk hNeInProof
    have hjk : j + k = β := by simpa using hjk
    by_cases hk : k = 0
    · subst hk
      exact absurd (by simpa using hjk) hNeInProof
    by_cases hc : Q.coeff k = 0
    · rw [hc, mul_zero]
    obtain ⟨v, hvImpl⟩ := Finsupp.ne_iff.1 hk
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hvImpl) (hQ k (MvPolynomial.mem_support_iff.2 hc) v)
    have h2 : k v ≤ β v := by rw [← hjk]; simp
    exact absurd (hβ v) (by omega)
  · intro h
    simp at h

theorem powDivisibility_12 [CharP K p] (i : ℕ) (b : ProjectiveVarietiesCondition dep) (c : K) {k : ProjectiveVarietiesCondition dep}
    (hk : k ∈ (depMvPolynomial_2 (monomial (FinsuppWeightTheory.up id (fun _ => p ^ i) b) c)).support) (v : elimInr dep) :
    p ^ i ∣ k v := by
  let φK : idealMvPowerSeries K dep →ₐ[K] idealMvPowerSeries K dep := aeval fun v => X v ^ p ^ i
  let mvPolynomialElimInr_13 : MvPolynomial (elimInr dep) (idealMvPowerSeries K dep) →ₐ[idealMvPowerSeries K dep] MvPolynomial (elimInr dep) (idealMvPowerSeries K dep) :=
    aeval fun v => X v ^ p ^ i
  let χ : idealMvPowerSeries K dep →ₐ[K] MvPolynomial (elimInr dep) (idealMvPowerSeries K dep) := aeval fun v => C (X v ^ p ^ i) + X v
  have hK : monomial (FinsuppWeightTheory.up id (fun _ => p ^ i) b) c = φK (monomial b c) :=
    (FinsuppWeightTheory.monomialIdentity_2 (f := id) (fun v => aeval_X _ _) b c).symm
  have hc : depMvPolynomial_2.comp φK = (mvPolynomialElimInr_13.restrictScalars K).comp χ := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, φK, mvPolynomialElimInr_13, χ, aeval_X, map_pow, depMvPolynomial_2, map_add,
      aeval_C, algebraMap_eq]
    rw [add_pow_char_pow, ← map_pow]
  rw [hK, ← AlgHom.comp_apply, hc, AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hk
  obtain ⟨a, -, rfl⟩ := FinsuppWeightTheory.bMemMonomial (f := id) (e := fun _ => p ^ i) (φ := mvPolynomialElimInr_13)
    (fun v => aeval_X _ _) hk
  rw [show v = id v from rfl, FinsuppWeightTheory.mulIdentity_229 Function.injective_id]
  exact dvd_mul_right _ _

def depInProof_86 (q : ℕ) (a : ProjectiveVarietiesCondition dep) : ProjectiveVarietiesCondition dep := a.mapRange (· % q) (Nat.zero_mod q)

omit [Fact p.Prime] in
theorem depLeA (q : ℕ) (a : ProjectiveVarietiesCondition dep) : depInProof_86 q a ≤ a := fun v => by
  simp only [depInProof_86, mapRange_apply]
  exact Nat.mod_le _ _

theorem monomialIdentity_23 [Finite ι] [CharP K p] {m : ℕ} {β : ProjectiveVarietiesCondition dep} (hβ : ∀ v, β v < p ^ m)
    (a : ProjectiveVarietiesCondition dep) (c : K) :
    (depMvPolynomial_2 (monomial a c)).coeff β =
      (depMvPolynomial_2 (monomial (depInProof_86 (p ^ m) a) (1 : K))).coeff β * monomial (a - depInProof_86 (p ^ m) a) c := by
  obtain ⟨b, hb⟩ := FinsuppWeightTheory.neZeroLeLog (f := id) (e := fun _ => p ^ m) (b := a - depInProof_86 (p ^ m) a)
    Function.injective_id (fun w hw => absurd ⟨w, rfl⟩ hw) fun v => by
      simp only [id, tsub_apply, depInProof_86, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hm : monomial a c = monomial (depInProof_86 (p ^ m) a) (1 : K) * monomial (a - depInProof_86 (p ^ m) a) c := by
    rw [monomial_mul_monomial, add_tsub_cancel_of_le (depLeA _ a), one_mul]
  rw [hm, map_mul, ← hb, coeffIdentity_189 hβ _ _ fun k hk v => powDivisibility_12 m b c hk v,
    coeffEqF_5]

end DvdSubModModLeTheory

open DvdSubModModLeTheory in
theorem polynomialMvPolynomial_13 : PrimeCharPCondition_26 := by
  classical
  intro p _ K _ _ r m G γ hG hs hγ
  have hq0Impl : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hlowImpl : ∀ a ∈ G.support, ∀ w : elimInr (depInProof r (m + 1)), w.1.2 ≠ 0 → a w = 0 := fun a ha w hw =>
    by_contra fun h => hw (mem_supported.1 hs (Finset.mem_coe.2 ((mem_vars_iff_mem_support w).2 ⟨a, ha, Finsupp.mem_support_iff.2 h⟩)))
  obtain ⟨β, hWittVectorIdentity, hExistsMaximalSupportNonempty⟩ := Finset.exists_maximal ((support_nonempty.2 hG).image (depInProof_86 (p ^ m)))
  obtain ⟨a₀, ha₀, hLeMulOfOneLeRightIdentity_3⟩ := Finset.mem_image.1 hWittVectorIdentity
  have hLtOfMulLtMulLeftIdentity : ∀ v, β v < p ^ m := fun v => by
    rw [← hLeMulOfOneLeRightIdentity_3]
    simp only [depInProof_86, mapRange_apply]
    exact Nat.mod_lt _ hq0Impl
  have hValuationIdentity_6 : ∀ {a}, depInProof_86 (p ^ m) a = β → β ≤ a := fun h => h ▸ depLeA _ _
  set H := ∑ a ∈ G.support.filter (fun a => depInProof_86 (p ^ m) a = β), monomial (a - β) (G.coeff a) with hPInProof_3
  have hD : D p K β G = H := by
    rw [pderivIdentity_2, depIdentity_74 hs]
    conv_lhs => rw [G.as_sum]
    rw [map_sum, coeff_sum, hPInProof_3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomialIdentity_23 hLtOfMulLtMulLeftIdentity]
    split_ifs with h
    · rw [h, (monomialEqOne_3 β).2, one_mul]
    · rw [by_contra fun h' => h ((hExistsMaximalSupportNonempty (Finset.mem_image_of_mem _ ha) ((monomialEqOne_3 _).1 β h')).antisymm
        ((monomialEqOne_3 _).1 β h')), zero_mul]
  have hHs : ∀ b ∈ H.support, ∃ a ∈ G.support, depInProof_86 (p ^ m) a = β ∧ b = a - β := fun b hb => by
    obtain ⟨a, ha, hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2,
      Finset.mem_singleton.1 (support_monomial_subset hb')⟩
  have hH0 : H ≠ 0 := by
    have hc : H.coeff (a₀ - β) = G.coeff a₀ := by
      rw [hPInProof_3, coeff_sum, Finset.sum_eq_single a₀]
      · exact (coeff_monomial _ _ _).trans (ite_eq_left rfl)
      · intro a ha hNeInProof
        refine (coeff_monomial _ _ _).trans (ite_eq_right fun he => hNeInProof ?_)
        rw [← tsub_add_cancel_of_le (hValuationIdentity_6 (Finset.mem_filter.1 ha).2), he, tsub_add_cancel_of_le (hValuationIdentity_6 hLeMulOfOneLeRightIdentity_3)]
      · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, hLeMulOfOneLeRightIdentity_3⟩) h
    exact fun h => MvPolynomial.mem_support_iff.1 ha₀ (by rw [← hc, h]; simp)
  have h0 : ∀ l, 1 ≤ depInProof r (m + 1) l := fun _ => Nat.le_add_left 1 m
  have hEqInProof_34 : ∀ l, grpOver p (depInProof r (m + 1)) K (X l) =
      X (FinsuppWeightTheory.numberFieldEqOne h0 l) ^ (fun l => p ^ (depInProof r (m + 1) l - 1)) l := fun l => by
    rw [grpOver, aeval_X, ← FinsuppWeightTheory.aevalIdentityEqZero (p := p) (FinsuppWeightTheory.numberFieldEqOne h0 l)]
    rfl
  obtain ⟨h, hh, hsupp⟩ := FinsuppWeightTheory.supportIdentity_3 hEqInProof_34 (R := H) fun b hb => by
    obtain ⟨a, ha, charZeroSubEqZero, rfl⟩ := hHs b hb
    refine FinsuppWeightTheory.neZeroLeLog (fun l l' hl => congrArg (fun w : elimInr (depInProof r (m + 1)) => w.1.1) hl)
      (fun w hw => ?_) fun l => ?_
    · have hw0 : w.1.2 ≠ 0 := fun h => hw ⟨w.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
      rw [tsub_apply, hlowImpl a ha w hw0, zero_tsub]
    · rw [tsub_apply, ← charZeroSubEqZero]
      simp only [depInProof, Nat.add_sub_cancel, depInProof_86, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hdegImpl : ∀ b ∈ H.support, asIdealEqP p 1 b = γ - asIdealEqP p 1 β := fun b hb => by
    obtain ⟨a, ha, charZeroSubEqZero, rfl⟩ := hHs b hb
    have e : asIdealEqP p 1 a = asIdealEqP p 1 (a - β) + asIdealEqP p 1 β := by
      conv_lhs => rw [← tsub_add_cancel_of_le (hValuationIdentity_6 charZeroSubEqZero)]
      exact map_add _ _ _
    have := depIffSupport_2.1 hγ a ha
    linarith
  have hSubIdentity_23 : ∀ a ∈ h.support, (Finsupp.weight (1 : Fin r → ℕ) a : ℝ) = γ - asIdealEqP p 1 β := fun a ha => by
    rw [← FinsuppWeightTheory.depFinsupp (p := p) h0]
    exact hdegImpl _ (hsupp a ha)
  have hNeInProof : h ≠ 0 := by
    rintro rfl
    exact hH0 (by rw [← hh, map_zero])
  obtain ⟨a₁, ha₁⟩ := support_nonempty.2 hNeInProof
  refine ⟨β, h, Finsupp.weight (1 : Fin r → ℕ) a₁, ?_, hNeInProof, fun b hb => ?_, ?_, hh.trans hD.symm⟩
  ·
    have hSupport_2 : ∀ v ∈ β.support, v.1.2 = 0 := fun v hvImpl => by_contra fun h =>
      Finsupp.mem_support_iff.1 hvImpl (Nat.eq_zero_of_le_zero ((hValuationIdentity_6 hLeMulOfOneLeRightIdentity_3 v).trans (hlowImpl a₀ ha₀ v h).le))
    have htermImpl : ∀ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * natDegreeBound p v) ≤ 1 := fun v hvImpl => by
      have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
      have hle : (β v : ℝ) * p ≤ (p : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        exact_mod_cast Nat.mul_le_mul_right p (hLtOfMulLtMulLeftIdentity v).le
      simp only [Pi.one_apply, one_mul, natDegreeBound, hSupport_2 v hvImpl, zero_add, pow_one, depInProof]
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact hle
    have hcard : β.support.card ≤ r := by
      refine (Finset.card_le_card_of_injOn (fun v => v.1.1) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2
        (Finset.mem_univ _)) fun v hvImpl v' hv' he => Subtype.ext (Prod.ext he ?_)).trans (by simp)
      rw [hSupport_2 v (Finset.mem_coe.1 hvImpl), hSupport_2 v' (Finset.mem_coe.1 hv')]
    calc asIdealEqP p 1 β = ∑ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * natDegreeBound p v) := by
          rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
          exact Finset.sum_congr rfl fun v _ => nsmul_eq_mul _ _
      _ ≤ ∑ _v ∈ β.support, (1 : ℝ) := Finset.sum_le_sum htermImpl
      _ ≤ r := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard
  · exact_mod_cast (hSubIdentity_23 b (MvPolynomial.mem_support_iff.2 hb)).trans (hSubIdentity_23 a₁ ha₁).symm
  · rw [hSubIdentity_23 a₁ ha₁]
    linarith [FinsuppWeightTheory.valueNonneg_32 (p := p) β]

end Arithmetic.WittCoordinateVanishing

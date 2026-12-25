import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.Comp

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem cardEqDep (r n : ℕ) : Fintype.card (elimInr (depInProof r n)) = r * n := by
  let e : elimInr (depInProof r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem weightEqPow (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : ProjectiveVarietiesCondition (depInProof r (m + 1))) :
    (weight (fun v : elimInr (depInProof r (m + 1)) => p ^ v.1.2) a : ℝ) = asIdealEqP p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, natDegreeBound, Pi.one_apply, one_mul, depInProof]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem evalGtLow : FactorialConditionMonicCondition_5 := by
  intro evalGt traceEqSum low p _ K _ _ _ r m N Q γ hN hp hQ hγ hExpLeN
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hkeyImpl : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold factorialInProof_5
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) := (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hleInProof : Q ∈ submoduleDep p _ K 1 (N : ℕ) := depIffSupport.2 fun a ha => (depIffSupport_2.1 hγ a ha).le.trans hExpLeN
  obtain ⟨ρ, R, hρ, hR0Impl, hRs, hIdealEqSubmonoid, factorialInProof_189⟩ :=
    evalGt p K r m Q N 1 (N + 1) hQ hleInProof Nat.one_pos hN (by rw [mul_one]) hkeyImpl
  set w : elimInr (depInProof r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have hIsWeightedHomogeneousGtOne : ExpCardCondition w R (c * ρ) := by
    intro a ha
    have h1 := depIffSupport.1 factorialInProof_189 a ha
    have h2 := weightEqPow p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, hG0Impl, hMvPolynomialEqZero, hGLeJ, submoduleInProof_679⟩ := traceEqSum p (elimInr (depInProof r (m + 1))) K w _ _ R ρ c hρ hR0Impl hRs hIdealEqSubmonoid hIsWeightedHomogeneousGtOne
  have hRenameIdentity : ∀ a ∈ G.support, asIdealEqP p 1 a ≤ factorialInProof_5 r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (elimInr (depInProof r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (submoduleInProof_679 a ha)
    rw [weightEqPow p a, cardEqDep, hc] at h1
    unfold factorialInProof_5
    push_cast at h1 ⊢
    have h2 : asIdealEqP p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 hG0Impl
  set G' := FinsuppWeightTheory.comp p _ K (asIdealEqP p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if asIdealEqP p 1 a = asIdealEqP p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', FinsuppWeightTheory.comp, coeff_weightedHomogeneousComponent]
    rfl
  have hMulZeroDistinct : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have hSubmoduleDepEqBy_5 : G' ∈ submoduleDep_2 p _ K 1 (asIdealEqP p 1 a₀) := by
    refine depIffSupport_2.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have hSupportedEqBy_2 : G' ∈ supported K {v : elimInr (depInProof r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at hMvPolynomialEqZero ⊢
    intro v hvImpl
    obtain ⟨d, hd, hValuationPolynomial⟩ := (mem_vars_iff_mem_support v).1 hvImpl
    exact hMvPolynomialEqZero ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, hValuationPolynomial⟩)
  have hIdealDepEqBy : G' ∈ idealDep p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := FinsuppWeightTheory.depMemSubmodule (δ := asIdealEqP p 1 a₀) hγ hGLeJ 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (idealDep p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (FinsuppWeightTheory.supportedMembership_3 hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, hEqInProof_34⟩ := low p K r m G' (asIdealEqP p 1 a₀) hMulZeroDistinct hSupportedEqBy_2 hSubmoduleDepEqBy_5
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (hRenameIdentity a₀ ha₀)
  · rw [hEqInProof_34]
    refine FinsuppWeightTheory.idealDepBound ?_ Q (FinsuppWeightTheory.idealDepMembership hIdealDepEqBy I)
    push_cast
    linarith

end Arithmetic.WittCoordinateVanishing

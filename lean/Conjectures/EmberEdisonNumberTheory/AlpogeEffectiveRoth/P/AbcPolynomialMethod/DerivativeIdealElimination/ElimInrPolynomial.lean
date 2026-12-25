import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private def elimInr_35 (m : ℕ) : elimInr (depInProof 1 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

private theorem vEqElimInr {m : ℕ} {v : elimInr (depInProof 1 (m + 1))} (h : v.1.2 = 0) : v = elimInr_35 m := by
  obtain ⟨⟨l, j⟩, hvImpl⟩ := v
  simp only at h
  subst h
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rfl

private theorem polynomialEqCoeff_9 {K : Type} [Field K] (m : ℕ) (g : Polynomial K) (k : ℕ) :
    (Polynomial.aeval (X (elimInr_35 m) : idealMvPowerSeries K (depInProof 1 (m + 1))) g).coeff (single (elimInr_35 m) k) = g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Pi.add_apply, Finsupp.coe_add, hf, hg, Polynomial.coeff_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
      Polynomial.coeff_monomial, mul_one]
    simp only [(Finsupp.single_injective (M := ℕ) (elimInr_35 m)).eq_iff, Finsupp.single_apply]

private theorem singleEqPow_5 (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    asIdealEqP p 1 (single (elimInr_35 m) k) = k / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [asIdealEqP, weight_single, natDegreeBound, nsmul_eq_mul, Pi.one_apply, one_mul]
  simp only [elimInr_35, depInProof, zero_add, pow_succ]
  field_simp

theorem elimInrPolynomial : PrimeCharPCondition_64 := by
  intro p _ K _ _ m B θ R hB hθ hR hdegImpl hind
  set v0 := elimInr_35 m
  set f : Polynomial K := MvPolynomial.aeval (fun _ => Polynomial.X) R with eNNReal_17
  have hSubalgebraEndMembership : Polynomial.aeval (X v0 : idealMvPowerSeries K (depInProof 1 (m + 1))) f = R := by
    have := hom_congr_vars (f₁ := ((Polynomial.aeval (X v0 : idealMvPowerSeries K (depInProof 1 (m + 1)))).comp
      (MvPolynomial.aeval fun _ => Polynomial.X) : idealMvPowerSeries K (depInProof 1 (m + 1)) →ₐ[K] idealMvPowerSeries K (depInProof 1 (m + 1))).toRingHom)
      (f₂ := RingHom.id _) (p₁ := R) (p₂ := R) (by ext; simp) (fun i hi _ => ?_) rfl
    · simpa [eNNReal_17] using this
    · have hi' : i.1.2 = 0 := (mem_supported.1 hR) hi
      rw [vEqElimInr hi']
      simp [v0]
  by_contra hNeInProof
  have hf : f ≠ 0 := fun h => hNeInProof (by rw [← hSubalgebraEndMembership, h, map_zero])
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  have hNatDegreeEqBy : (f.natDegree : ℝ) ≤ (p : ℝ) ^ m * (B * θ) := by
    have hmem : single v0 f.natDegree ∈ R.support := by
      rw [MvPolynomial.mem_support_iff, ← hSubalgebraEndMembership, polynomialEqCoeff_9]
      exact Polynomial.leadingCoeff_ne_zero.2 hf
    have := ((mem_restrictSupport_iff _).1 hdegImpl) hmem
    rw [Set.mem_ofPred_eq, singleEqPow_5, div_le_iff₀ hq] at this
    linarith
  set k : ℕ := ⌊(p : ℝ) ^ m * θ⌋₊ + 1 with taylorInProof
  have hk : (p : ℝ) ^ m * θ < k := by rw [taylorInProof, Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  have hdvd : ∀ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    intro i
    have hi := hind (fun _ => ((i : ℕ) : ℤ)) fun _ => ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
    rw [submoduleDep_4, Submodule.mem_comap] at hi
    have htrImpl : algebraicIndependentEqZero _ K (wittVector_2 p K fun _ => ((i : ℕ) : ℤ)) R =
        Polynomial.aeval (X v0 : idealMvPowerSeries K (depInProof 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f) := by
      rw [← hSubalgebraEndMembership, ← Polynomial.aeval_algHom_apply, Polynomial.taylor_apply, Polynomial.aeval_comp]
      refine congrArg (Polynomial.aeval · f) ?_
      have hc : (wittVector_2 p K (fun _ : Fin 1 => ((i : ℕ) : ℤ)) 0).coeff 0 = ((i : ℕ) : K) := by
        rw [wittVector_2]
        exact (map_intCast (WittVector.constantCoeff (p := p) (R := K)) _).trans (by push_cast; rfl)
      rw [algebraicIndependentEqZero, ev, aeval_X]
      change ((Pt.map (C : K →+* idealMvPowerSeries K (depInProof 1 (m + 1))) (wittVector_2 p K fun _ => ((i : ℕ) : ℤ)) +
        aevalIdentity p (depInProof 1 (m + 1)) K : Pt p (Fin 1) (idealMvPowerSeries K (depInProof 1 (m + 1)))) 0).coeff 0 = _
      rw [Pi.add_apply, WittVector.add_coeff_zero, Pt.map, WittVector.map_coeff, hc, Polynomial.aeval_add,
        Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
        add_comm (C ((i : ℕ) : K))]
      rfl
    rw [AlgHom.toLinearMap_apply, htrImpl] at hi
    have hT : Polynomial.taylor ((i : ℕ) : K) f ≠ 0 := mt (Polynomial.taylor_eq_zero _ _).1 hf
    have hmult : k ≤ f.rootMultiplicity ((i : ℕ) : K) := by
      rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
      have hmem : single v0 (Polynomial.taylor ((i : ℕ) : K) f).natTrailingDegree ∈
          (Polynomial.aeval (X v0 : idealMvPowerSeries K (depInProof 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f)).support := by
        rw [MvPolynomial.mem_support_iff, polynomialEqCoeff_9]
        exact mt Polynomial.trailingCoeff_eq_zero.1 hT
      have := ((mem_restrictSupport_iff _).1 hi) hmem
      rw [Set.mem_ofPred_eq, singleEqPow_5, lt_div_iff₀ hq] at this
      exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 (by linarith))
    exact (pow_dvd_pow _ hmult).trans (Polynomial.pow_rootMultiplicity_dvd f _)
  have hprodImpl : ∏ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    refine Fintype.prod_dvd_of_coprime (fun a b hab => ?_) hdvd
    refine IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C (s := fun i : Fin (B + 1) => ((i : ℕ) : K))
      (fun a b h => ?_) hab)
    have := (CharP.natCast_eq_natCast K p).1 h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega))
  have hle := Polynomial.natDegree_le_of_dvd hprodImpl hf
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow k] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hle' : ((B + 1 : ℕ) : ℝ) * k ≤ f.natDegree := by exact_mod_cast hle
  have hPolynomialAeval : 0 ≤ (p : ℝ) ^ m * θ := by positivity
  push_cast at hle'
  nlinarith

end Arithmetic.WittCoordinateVanishing

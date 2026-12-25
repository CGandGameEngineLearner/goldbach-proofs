import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.Comp

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem fMemSupported {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem mulBoundInProof_249 {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : elimInr (depInProof r n)} (hvImpl : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * natDegreeBound p v ≤ natDegreeBound p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [natDegreeBound, depInProof, hvImpl, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem finsuppSingleLe {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : elimInr (depInProof r n)} {a : ProjectiveVarietiesCondition (depInProof r n)}
    (ha : a y ≠ 0) : natDegreeBound p y ≤ asIdealEqP p 1 a := by
  have h := mLeAdd (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, FinsuppWeightTheory.finsuppEqMul] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := FinsuppWeightTheory.valueNonneg_32 (p := p) (a.erase y)
  have h3 := valuePos_16 (p := p) y
  nlinarith

theorem dvdTwo : ArithmeticCondition_87 := by
  intro aevalEqPolynomial dvd two ext pow supportedInProof_3 arithmeticCondition_169 mulIdentity_16 p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ hLe_74 he hp rangeInProof_117
  classical
  by_contra hnot
  let M : Submonoid (idealMvPowerSeries K (depInProof r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (idealDep p (c + 2 * δ) Q : Set (idealMvPowerSeries K (depInProof r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx hAevalEqRange => hnot ⟨x, hx, hAevalEqRange.2, hAevalEqRange.1⟩
  obtain ⟨q, hq, hJq, hMStrictBound⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 hMStrictBound hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, hR0Impl, hRS, hSupported, hDegreeLeMul⟩ := pow p K r m S Q c γ δ e hS hQ hδ hLe_74 he rangeInProof_117
  have hArithmeticConditionEqBy : ArithmeticCondition_40 p q (ρ * δ) R := by
    refine supportedInProof_3 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ hSupported
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact hJq
  have factorialInProof_189 : R ∈ submoduleDep p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have keyImpl : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have hFactorialEqKey : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast keyImpl
    exact depIffSupport.2 fun a ha => (depIffSupport.1 hDegreeLeMul a ha).trans hFactorialEqKey
  obtain ⟨F, hFirrImpl, hSubMemIdeal, hHFirr⟩ := arithmeticCondition_169 p K r (m + 1) q R (ρ * δ) hq hR0Impl factorialInProof_189 hArithmeticConditionEqBy
  have hF0 : F ≠ 0 := hFirrImpl.ne_zero
  have flatAlgebraMap : F ∈ supported K S := dvd _ K S F R hR0Impl hRS hSubMemIdeal
  have hNeInProof : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hIdealIdentity_2 : F ∈ q := by
    obtain ⟨a, ha⟩ := hNeInProof
    have h := hHFirr a ha 0 (by
      rw [FinsuppWeightTheory.depEqZero_3]
      exact div_nonneg (FinsuppWeightTheory.valueNonneg_32 a) hp0.le)
    rwa [depEqOne, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F hIdealIdentity_2 (fMemSupported flatAlgebraMap h))
  obtain ⟨v, hv0Impl, hG0Impl⟩ := mulIdentity_16 p K r (m + 1) F hFirrImpl
  set G := D p K (Finsupp.single v 1) F with hG
  have hRangeNotMem : asIdealEqP p 1 (Finsupp.single v 1) = natDegreeBound p v := by
    rw [FinsuppWeightTheory.finsuppEqMul, Nat.cast_one, one_mul]
  have hGLeMul_2 : G ∈ q := by
    refine hHFirr a ha _ ?_
    rw [hRangeNotMem, le_div_iff₀ hp0, mul_comm]
    exact (mulBoundInProof_249 hv0Impl hy).trans (finsuppSingleLe hay)
  have hBallMembership_3 : G ∈ supported K S := aevalEqPolynomial p K r (m + 1) S hS _ F flatAlgebraMap
  have errInProof_15 : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' hNeInProof (asIdealEqP p 1)
    have hIntermediateFieldIdentity_3 : F ∈ submoduleDep p _ K 1 (F.support.sup' hNeInProof (asIdealEqP p 1)) :=
      depIffSupport.2 fun b hb => Finset.le_sup' (asIdealEqP p 1) hb
    have hDetEqBy := depMembership (Finsupp.single v 1) hIntermediateFieldIdentity_3
    have hH0 : H ≠ 0 := by
      rintro rfl
      exact hG0Impl (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hH0)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * natDegreeBound p u) F H a₁ ha₁ b hb).2
    change asIdealEqP p 1 a₁ + asIdealEqP p 1 b ≤ asIdealEqP p 1 d at hle
    rw [← hH] at hd
    have hdle := depIffSupport.1 hDetEqBy d hd
    rw [hRangeNotMem, ht] at hdle
    have := FinsuppWeightTheory.valueNonneg_32 (p := p) b
    have := valuePos_16 (p := p) v
    linarith
  obtain ⟨H, hHspan, hH0, hdropHyp⟩ := two _ K S y F G hFirrImpl flatAlgebraMap hBallMembership_3 errInProof_15
  have mvPolynomialEval_43 : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hIdealIdentity_2, hGLeMul_2⟩)) hHspan
  exact hH0 (hout H mvPolynomialEval_43 hdropHyp)

end Arithmetic.WittCoordinateVanishing

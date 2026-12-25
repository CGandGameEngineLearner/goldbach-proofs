module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.TendstoGtAtTop

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
namespace IndepCondition

theorem primeFactorsIff_2 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ valueEqZero_7 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem primeFactorsMemSingletonEq (ℓ : Nat.Primes) : valueEqZero_7 ℓ = {ℓ} := by
  ext hMap_8
  rw [primeFactorsIff_2, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm

theorem logIdentity_132 {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree h]

theorem squarefreeMembership {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree

variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

abbrev factorizationInProof (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.MvPolynomialAevalCondition :=
  fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendstoFactorization {u : ℕ → ℕ} (h : (valuationSubringInProof.fin u).SubringLamCondition R) {x z : S.X} {y y'} (hy : S.InlCondition y x.1)
    (hy' : S.InlCondition y' z.1) : Tendsto (S.logFactorization u (S.factorizationInProof u y) (S.factorizationInProof u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.surjectiveIffValuation (.fin u)).ν x) ((S.surjectiveIffValuation (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.finInProof_3 h).inlCondition_2 x y hy
  obtain ⟨b', e'⟩ := (S.finInProof_3 h).inlCondition_2 z y' hy'
  rw [e, e']
  exact (S.finInProof_3 h).distEqPow _ _ b b'

theorem factorizationEqLog {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.logFactorization u (S.factorizationInProof u y) (S.factorizationInProof u y') i =
      (∑ ℓ ∈ valueEqZero_7 (u i), Real.log ℓ * dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [logFactorization]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [factorizationInProof, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (primeFactorsIff_2.1 hℓ)),
    Nat.cast_one, div_one, one_smul]

theorem factorizationBound_3 {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {primesInProof_25 : Nat.Primes} (hP : P i = primesInProof_25) (matrixInr : ∀ ℓ ∈ valueEqZero_7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ≤ dist ((S.A.pl primesInProof_25).isUnitIffEval (y i)) ((S.A.pl primesInProof_25).isUnitIffEval (y' i))) :
    S.logFactorization u (S.factorizationInProof u y) (S.factorizationInProof u y') i ≤ S.logFactorization P (S.factorizationInProof P y) (S.factorizationInProof P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log primesInProof_25 := Real.log_pos (by exact_mod_cast primesInProof_25.2.one_lt)
  rw [S.factorizationEqLog h, S.factorizationEqLog (hP ▸ primesInProof_25.2.squarefree), hP, primeFactorsMemSingletonEq, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← logIdentity_132 h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (matrixInr ℓ hℓ) 2) (Real.log_natCast_nonneg _)

theorem finGt_2 {u : ℕ → ℕ} (h : (valuationSubringInProof.fin u).SubringLamCondition R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valueEqZero_7 (u i)) : (valuationSubringInProof.fin fun i => (ℓ i : ℕ)).SubringLamCondition R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [valuationSubringInProof.u, coeffEqSupport, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (primeFactorsIff_2.1 mem)

theorem filterLeDist_3 {u : ℕ → ℕ} (h : (valuationSubringInProof.fin u).SubringLamCondition R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.surjectiveIffValuation (.fin u)).ν x) ((S.surjectiveIffValuation (.fin u)).ν z) ≤
        dist ((S.surjectiveIffValuation (.fin P)).ν x) ((S.surjectiveIffValuation (.fin P)).ν z) := by
  have pick : ∀ i, ∃ primesInProof_25 : Nat.Primes, 2 ≤ u i → primesInProof_25 ∈ valueEqZero_7 (u i) ∧ ∀ ℓ ∈ valueEqZero_7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i)) ≤
        dist ((S.A.pl primesInProof_25).isUnitIffEval (S.rep x i)) ((S.A.pl primesInProof_25).isUnitIffEval (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨primesInProof_25, h₀⟩ := (valueEqZero_7 (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, primeFactorsIff_2.2 hp⟩
      exact ⟨primesInProof_25, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valueEqZero_7 (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => primeFactorsIff_2.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.tendstoFactorization h (S.inlConditionRep x) (S.inlConditionRep z))
    (S.tendstoFactorization (finGt_2 h mem) (S.inlConditionRep x) (S.inlConditionRep z)) ?_)
  exact h.1.mono fun i hi => S.factorizationBound_3 (sq i) hi rfl (hℓ i hi).2

end IndepCondition
end ArithmeticProofFramework.Ultralimits

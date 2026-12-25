import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CardRootAckLamSizesData

noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

def PrimesCondition_5 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.PrimesCardCondition_2 m q → m ≤ m' → (∀ P ∈ S.idealNeZero, q P → q' P) →
  S.PrimesCardCondition_2 m' q'

def PrimesCondition_7 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.PrimesCardCondition_2 m q → S.PrimesCardCondition_2 m' q' →
  S.PrimesCardCondition_2 (m + m') fun P => q P ∧ q' P

def PrimesCardCondition_9 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n)
  {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.PrimesCardCondition_2 m (r i)) →
  S.PrimesCardCondition_2 (s.card * m) fun P => ∀ i ∈ s, r i P

def PrimesCardCondition_8 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) (m : ℝ)
  (q : Nat.Primes → Prop), S.PrimesCardCondition_2 m q → m < S.idealNeZero.card → ∃ P ∈ S.idealNeZero, q P

def PrimesCondition_6 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n)
  (q : Nat.Primes → Prop), (∀ P ∈ S.idealNeZero, q P) → S.PrimesCardCondition_2 0 q

def PrimesLogCondition_10 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n)
  (f : Nat.Primes → ℝ) (T ε : ℝ), (∀ P, 0 ≤ f P) → 0 < ε →
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.PrimesCardCondition_2 (2 * T / ε) fun P => f P ≤ ε

def ExpIsUnitCondition_2 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) (u : ℤ)
  (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.PrimesCardCondition_2 (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

theorem primesCondition_3 : PrimesCondition_5 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ hm hqqImpl
  exact ⟨B, hB.trans hm, fun P hP logHeightInProof_8 => hqqImpl P hP (hq P hP logHeightInProof_8)⟩

theorem primesCondition : PrimesCondition_7 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ ⟨B', hB', hq'⟩
  refine ⟨B ∪ B', ?_, fun P hP logHeightInProof_8 => ?_⟩
  · have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at logHeightInProof_8
    exact ⟨hq P hP logHeightInProof_8.1, hq' P hP logHeightInProof_8.2⟩

theorem biUnionMemBiUnion : PrimesCardCondition_9 := by
  intro A d n S ι s m r h
  choose! B hB hr using h
  refine ⟨s.biUnion B, ?_, fun P hP logHeightInProof_8 i hi =>
    hr i hi P hP fun hPi => logHeightInProof_8 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ∑ i ∈ s, ((B i).card : ℝ) := mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

theorem cardModCast : PrimesCardCondition_8 := by
  rintro A d n S m q ⟨B, hB, hq⟩ hm
  have hlt : B.card < S.idealNeZero.card := mod_cast hB.trans_lt hm
  obtain ⟨P, hP, logHeightInProof_8⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨P, hP, hq P hP logHeightInProof_8⟩

theorem primesCondition_4 : PrimesCondition_6 :=
  fun _S _q h => ⟨∅, by simp, fun P hP _ => h P hP⟩

private theorem filterLeMul_7 (s : Finset Nat.Primes) (f : Nat.Primes → ℝ)
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (hε : 0 < ε)
    (h : ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) :
    ((s.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  rw [le_div_iff₀ hε]
  have hsum : (s.filter fun P => ε < f P).card • (ε / 2) ≤
      ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) :=
    Finset.card_nsmul_le_sum _ _ _ fun P hP => by
      have := ArithmeticProofFramework.Ultralimits.PrimesCardCondition_2.logBound_26 P.2
      have hP := (Finset.mem_filter.1 hP).2
      nlinarith
  have hsub : ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) ≤
      ∑ P ∈ s, f P * Real.log (P : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (hf P) (Real.log_natCast_nonneg _)
  rw [nsmul_eq_mul] at hsum
  linarith

theorem filterNotLt : PrimesLogCondition_10 := by
  intro A d n S f T ε hf hε hT
  exact ⟨S.idealNeZero.filter fun P => ε < f P,
    filterLeMul_7 S.idealNeZero f hf hε (hT S.idealNeZero),
    fun P hP logHeightInProof_8 => not_lt.1 fun h => logHeightInProof_8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩

theorem filterPrimes_4 : ExpIsUnitCondition_2 := by
  intro A d n S u T hu logNumberField_3
  refine ⟨S.idealNeZero.filter fun P => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP logHeightInProof_8 => ?_⟩
  · have hc : (S.idealNeZero.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤
        u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        fun _ _ _ _ h => Subtype.ext h
      exact Nat.mem_primeFactors.2 ⟨P.2, Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2,
        Int.natAbs_ne_zero.2 hu⟩
    exact (Nat.cast_le.2 hc).trans (ArithmeticProofFramework.Ultralimits.PrimesCardCondition_2.primeFactorsBound hu logNumberField_3)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => logHeightInProof_8 (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left

end ExplicitBounds

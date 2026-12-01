import New.UpperBound.Size.ClassCount

/-!
# Numerical inequalities between the parameters of the data

This file proves explicit identities and inequalities between the parameters of the data `D`,
which are used to bound heights and indices. It groups the von Mangoldt sum prime by prime,
bounds the rows of the diagrams and the size of jets, computes the norm of `D.piMBar`, bounds the
number of classes at levels that contain a principal level, and bounds the sum of the allowed
losses. Here `s_p(y, σ)` is `New.Data.localPrimeSum p y σ`, and `κ(τ)` is the weight `D.weight τ`
of an infinite place `τ` (not the column count `D.columnCount τ h`).

## Main definitions and results

* `New.Data.localPrimeSum_eq_tsum`, `New.Data.primeSum_eq_sum_localPrimeSum`: the local sum at `p`
  as a sum over the powers of `p`, and the von Mangoldt sum `New.Data.primeSum` grouped prime by
  prime.
* `New.Data.card_stdClasses_le_exp_mul_log`, `New.Data.card_stdClasses_le_exp`: bounds for the
  number of classes of the definite unitary group at a level `K` that contains a given principal
  level.
* `New.Data.sum_allowedLoss_mul_log_le`: the losses `New.Data.allowedLoss p`, weighted by `log p`,
  add up to at most `New.Data.errorUnit`.

Notions from other files:
* `New.StdClasses K`: the double cosets `Γ \ G_f / K` of the finite adelic unitary group `G_f` of
  the form `∑ x_i \bar x_i` by its rational points `Γ` and a subgroup `K`.
* `New.Data`: the parameters `x`, `x₁`, `a`, `b`, `m`, `N`, … of the construction; `D.E` is its CM
  field, with `D.f` infinite places.
* `New.Data.loss`: `f a (log b)² / p`, times `m` if `p ≡ ±1` mod `m`.

## Relation to the literature

See `Lib.Adelic.Reduction.FiniteVolume` for sources. See
`New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

noncomputable section

section SizeEstimates

namespace New.Data

open Nat ArithmeticFunction Finset Real NumberField Space NeZero Subgroup

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-! ### The von Mangoldt sum, prime by prime -/

open scoped Classical in
/-- The set of primes `p < x₁` that do not split completely in the intrinsic CM host
`P.F = kBase(√−δ)`. At `kBase = ℚ`, this coincides with `{p < x₁ | p.Prime ∧ chiK P.d p ≠ 1}`. -/
abbrev smallNonsplitPrimes : Finset ℕ :=
  {p ∈ range ⌈D.x₁⌉₊ | Nat.Prime p ∧ ¬SplitsCompletely P.F p}

/-- For a prime `p`, prime ideal `q` of `kBase`, real `y`, and place `σ`, the local term
`D.localPrimeSumAtPlace p q y σ` equals
`∑_{e ≥ 1} P.localWeight q e · (y / p ^ e - partnerWeightAtDeg f(q) (p ^ e) σ)₊`. -/
lemma localPrimeSumAtPlace_eq_tsum (p : ℕ) (q : FinPlace kBase) (y : ℝ) (σ : D.Φ) :
    D.localPrimeSumAtPlace p q y σ = ∑' e : ℕ, P.localWeight q (e + 1) *
      (y / (p : ℝ) ^ (e + 1) - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) (p ^ (e + 1)) σ)⁺ := by
  have h_shift (g : ℕ → ℝ) (hg : g 0 = 0) : ∑' e, g e = ∑' e, g (e + 1) :=
    (succ_injective.tsum_eq fun e he ↦ by cases e <;> simp_all).symm
  rw [localPrimeSumAtPlace, h_shift _ (by simp)]

/-- For `y ≤ a` and `x₁ ≤ t` we have `(y / t - κ(τ))₊ = 0`, since the weight `κ(τ)` of every
infinite place `τ` is at least `a / x₁`. -/
lemma posPart_div_sub_weight_eq_zero {y t : ℝ} (hy : y ≤ D.a) (ht : D.x₁ ≤ t) (τ : D.Φ) :
    (y / t - D.weight τ)⁺ = 0 := by
  have ht_pos : 0 < t := (exp_pos _).trans_le ht
  refine posPart_eq_zero.2 (sub_nonpos.2 ?_)
  calc y / t ≤ D.a / t := by gcongr
    _ ≤ D.a / D.x₁ := by gcongr
    _ ≤ D.weight τ := (D.weight_mem_Icc τ).1

/-- For `y ≤ a` and `x₁ ≤ t`, `(y / t - partnerWeightAtDeg f ν σ)₊ = 0`, since `partnerWeightAtDeg`
is either `D.natB` or `D.offWeight`, both at least `a / x₁`. -/
lemma posPart_div_sub_partnerWeightAtDeg_eq_zero {y t : ℝ} (hy : y ≤ D.a) (ht : D.x₁ ≤ t)
    (f ν : ℕ) (σ : D.Φ) :
    (y / t - D.partnerWeightAtDeg f ν σ)⁺ = 0 := by
  have ht_pos : 0 < t := (exp_pos _).trans_le ht
  have h_w : D.a / D.x₁ ≤ (D.partnerWeightAtDeg f ν σ : ℝ) := by
    unfold partnerWeightAtDeg
    split_ifs
    · rw [D.cast_natB]
      exact D.le_of_hasLogBound
    · rw [D.cast_offWeight]
  refine posPart_eq_zero.2 (sub_nonpos.2 ?_)
  calc y / t ≤ D.a / t := by gcongr
    _ ≤ D.a / D.x₁ := by gcongr
    _ ≤ D.partnerWeightAtDeg f ν σ := h_w

/-- For a natural number `p ≥ x₁` and `y ≤ a`, `D.localPrimeSumAtPlace p q y σ = 0`. -/
lemma localPrimeSumAtPlace_eq_zero {p : ℕ} (hp : D.x₁ ≤ p) (q : FinPlace kBase) {y : ℝ}
    (hy : y ≤ D.a) (σ : D.Φ) :
    D.localPrimeSumAtPlace p q y σ = 0 := by
  rw [localPrimeSumAtPlace]
  refine (tsum_congr fun e ↦ ?_).trans tsum_zero
  rcases e.eq_zero_or_pos with rfl | he
  · simp
  · rw [D.posPart_div_sub_partnerWeightAtDeg_eq_zero hy
      (hp.trans (le_self_pow₀ (le_trans D.le_of_hasLogBound hp) he.ne')), mul_zero]

/-- The averaged gain `D.avgGain p` is zero if `p` splits completely in `P.F` or if `p ≥ x₁`. -/
lemma avgGain_eq_zero {p : ℕ} (hp : SplitsCompletely P.F p ∨ D.x₁ ≤ p) : D.avgGain p = 0 := by
  rcases hp with h_split | h_large
  · by_cases hpr : p.Prime
    · simp only [avgGain, avgOverPrimesAbove]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have h_l0 {y : ℝ} (σ : D.Φ) : D.localPrimeSumAtPlace p q y σ = 0 := by
        rw [localPrimeSumAtPlace]
        refine (tsum_congr fun e ↦ ?_).trans tsum_zero
        rw [P.localWeight_eq_zero_of_splitsCompletely hpr h_split hq e, zero_mul]
      simp [gainAtPlace, h_l0]
    · simp [avgGain, avgOverPrimesAbove, finPlacesAbove, hpr]
  · have h_l0 (q : FinPlace kBase) {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) :
        D.localPrimeSumAtPlace p q y σ = 0 :=
      D.localPrimeSumAtPlace_eq_zero h_large q hy σ
    have h_g0 (q : FinPlace kBase) : D.gainAtPlace p q = 0 := by
      simp [gainAtPlace, h_l0 q le_rfl,
        fun σ : D.Φ ↦ h_l0 q (y := D.weight σ) D.le_of_hasLogBound σ]
    simp [avgGain, avgOverPrimesAbove, h_g0]

/-- For a natural number `p ≥ x₁` and `y ≤ a`, the reading-level local prime sum
`D.localPrimeSumAtReading p w y σ` vanishes. -/
lemma localPrimeSumAtReading_eq_zero {p : ℕ} (hp : D.x₁ ≤ p)
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F))) {y : ℝ}
    (hy : y ≤ D.a) (σ : D.Φ) :
    D.localPrimeSumAtReading p w y σ = 0 := by
  rw [localPrimeSumAtReading]
  refine (tsum_congr fun e ↦ ?_).trans tsum_zero
  rcases e.eq_zero_or_pos with rfl | he
  · simp [P.frobPartnerWeight_zero]
  · rw [D.posPart_div_sub_partnerWeightAtDeg_eq_zero hy
      (hp.trans (le_self_pow₀ (le_trans D.le_of_hasLogBound hp) he.ne')), mul_zero]

/-- The reading-level gain `D.gainAtReading p w` vanishes whenever `p` splits completely in `P.F`
(at any `w ∣ p`) or `p ≥ x₁`. -/
lemma gainAtReading_eq_zero {p : ℕ}
    {w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F))}
    (hp : SplitsCompletely P.F p ∨ D.x₁ ≤ p)
    (hw : p.Prime → w ∈ finPlacesAbove (NumberField.maximalRealSubfield (galoisClosureC P.F)) p) :
    D.gainAtReading p w = 0 := by
  rcases hp with h_split | h_large
  · by_cases hpr : p.Prime
    · have h_l0 {y : ℝ} (σ : D.Φ) : D.localPrimeSumAtReading p w y σ = 0 := by
        rw [localPrimeSumAtReading]
        refine (tsum_congr fun e ↦ ?_).trans tsum_zero
        rw [P.frobPartnerWeight_eq_zero_of_splitsCompletely hpr h_split (hw hpr) e P.basePlace,
          zero_mul]
      simp [gainAtReading, h_l0]
    · have h_l0 {y : ℝ} (σ : D.Φ) : D.localPrimeSumAtReading p w y σ = 0 := by
        rw [localPrimeSumAtReading]
        refine (tsum_congr fun e ↦ ?_).trans tsum_zero
        simp [Parameters.frobPartnerWeight, hpr]
      simp [gainAtReading, h_l0]
  · simp [gainAtReading, D.localPrimeSumAtReading_eq_zero h_large w le_rfl,
      fun σ : D.Φ ↦ D.localPrimeSumAtReading_eq_zero h_large w (y := D.weight σ) D.le_of_hasLogBound σ]

/-- **All-reading local prime sum averaging:** for every `p : ℕ`, `y ≤ D.a`, and `σ : D.Φ`,
averaging `D.localPrimeSumAtReading p w y σ` over `w ∣ p` in
`L⁺ = maximalRealSubfield (galoisClosureC P.F)` equals `D.avgLocalPrimeSum p y σ`. -/
lemma avgOverPrimesAbove_localPrimeSumAtReading (p : ℕ) {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) :
    avgOverPrimesAbove (NumberField.maximalRealSubfield (galoisClosureC P.F)) p
        (fun w ↦ D.localPrimeSumAtReading p w y σ) =
      D.avgLocalPrimeSum p y σ := by
  by_cases hp : p.Prime
  · let g : FinPlace kBase → ℕ → ℝ := fun q e ↦
      (y / (p : ℝ) ^ e - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) (p ^ e) σ)⁺
    have hg (q : FinPlace kBase) (_ : q ∈ finPlacesAbove kBase p) :
        Summable (fun e : ℕ ↦ ‖g q e‖) := by
      refine summable_of_ne_finset_zero (s := range ⌈D.x₁⌉₊) fun e he ↦ ?_
      have he' : ⌈D.x₁⌉₊ ≤ e := by simpa using he
      have h_ge : D.x₁ ≤ (p ^ e : ℕ) :=
        (Nat.le_ceil D.x₁).trans (by exact_mod_cast he'.trans (Nat.lt_pow_self hp.one_lt).le)
      simp [g, D.posPart_div_sub_partnerWeightAtDeg_eq_zero hy (by simpa using h_ge)]
    exact P.avgOverPrimesAbove_tsum_frobPartnerWeight_mul p P.basePlace g hg
  · simp [avgLocalPrimeSum, avgOverPrimesAbove, finPlacesAbove, hp]

/-- **All-reading gain averaging:** for every `p : ℕ`, averaging `D.gainAtReading p w` over
`w ∣ p` in `L⁺ = maximalRealSubfield (galoisClosureC P.F)` equals `D.avgGain p` identically. -/
lemma avgOverPrimesAbove_gainAtReading (p : ℕ) :
    avgOverPrimesAbove (NumberField.maximalRealSubfield (galoisClosureC P.F)) p
        (D.gainAtReading p) =
      D.avgGain p := by
  set Lplus := NumberField.maximalRealSubfield (galoisClosureC P.F)
  have h_sum_a :
      avgOverPrimesAbove Lplus p (fun w ↦ ∑ τ ∈ D.aPlaces, D.localPrimeSumAtReading p w D.a τ) =
        avgOverPrimesAbove kBase p (fun q ↦ ∑ τ ∈ D.aPlaces, D.localPrimeSumAtPlace p q D.a τ) := by
    have hL : avgOverPrimesAbove Lplus p
          (fun w ↦ ∑ τ ∈ D.aPlaces, D.localPrimeSumAtReading p w D.a τ) =
        ∑ τ ∈ D.aPlaces, avgOverPrimesAbove Lplus p (fun w ↦ D.localPrimeSumAtReading p w D.a τ) := by
      simp only [avgOverPrimesAbove, Finset.mul_sum]
      exact Finset.sum_comm
    have hK : avgOverPrimesAbove kBase p
          (fun q ↦ ∑ τ ∈ D.aPlaces, D.localPrimeSumAtPlace p q D.a τ) =
        ∑ τ ∈ D.aPlaces, D.avgLocalPrimeSum p D.a τ := by
      simp only [avgLocalPrimeSum, avgOverPrimesAbove, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hL, hK]
    exact Finset.sum_congr rfl fun τ _ ↦ D.avgOverPrimesAbove_localPrimeSumAtReading p le_rfl τ
  have h_sum_w :
      avgOverPrimesAbove Lplus p
          (fun w ↦ ∑ σ : D.Φ, D.localPrimeSumAtReading p w (D.weight σ) σ) =
        avgOverPrimesAbove kBase p
          (fun q ↦ ∑ σ : D.Φ, D.localPrimeSumAtPlace p q (D.weight σ) σ) := by
    have hL : avgOverPrimesAbove Lplus p
          (fun w ↦ ∑ σ : D.Φ, D.localPrimeSumAtReading p w (D.weight σ) σ) =
        ∑ σ : D.Φ, avgOverPrimesAbove Lplus p
          (fun w ↦ D.localPrimeSumAtReading p w (D.weight σ) σ) := by
      simp only [avgOverPrimesAbove, Finset.mul_sum]
      exact Finset.sum_comm
    have hK : avgOverPrimesAbove kBase p
          (fun q ↦ ∑ σ : D.Φ, D.localPrimeSumAtPlace p q (D.weight σ) σ) =
        ∑ σ : D.Φ, D.avgLocalPrimeSum p (D.weight σ) σ := by
      simp only [avgLocalPrimeSum, avgOverPrimesAbove, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hL, hK]
    exact Finset.sum_congr rfl fun σ _ ↦
      D.avgOverPrimesAbove_localPrimeSumAtReading p D.le_of_hasLogBound σ
  change avgOverPrimesAbove Lplus p (fun w ↦ D.gainAtReading p w) = D.avgGain p
  simp only [gainAtReading, avgGain, gainAtPlace]
  rw [avgOverPrimesAbove_const_mul, avgOverPrimesAbove_const_mul]
  congr 1
  change avgOverPrimesAbove Lplus p
      ((fun w ↦ ∑ τ ∈ D.aPlaces, D.localPrimeSumAtReading p w D.a τ) +
        fun w ↦ D.k * ∑ σ : D.Φ, D.localPrimeSumAtReading p w (D.weight σ) σ) =
    avgOverPrimesAbove kBase p
      ((fun q ↦ ∑ τ ∈ D.aPlaces, D.localPrimeSumAtPlace p q D.a τ) +
        fun q ↦ D.k * ∑ σ : D.Φ, D.localPrimeSumAtPlace p q (D.weight σ) σ)
  rw [avgOverPrimesAbove_add, avgOverPrimesAbove_add, avgOverPrimesAbove_const_mul,
    avgOverPrimesAbove_const_mul, h_sum_a, h_sum_w]

/-- The averaged intrinsic prime sum `D.primeSum y σ` grouped by primes: for `y ≤ a` and `U ≥ ⌈x₁⌉₊`,
it equals `∑_{p < U} 2 * D.avgLocalPrimeSum p y σ * log p`. -/
lemma primeSum_eq_sum_avgLocalPrimeSum {U : ℕ} (hU : ⌈D.x₁⌉₊ ≤ U) {y : ℝ} (σ : D.Φ)
    (hy : y ≤ D.a) :
    D.primeSum y σ = ∑ p ∈ range U with p.Prime, 2 * D.avgLocalPrimeSum p y σ * Real.log p := by
  let G (ν : ℕ) : ℝ :=
    avgOverPrimesAbove kBase ν.minFac fun q ↦
      (if IsPrimePow ν then
        2 * P.localWeight q (padicValNat ν.minFac ν) * Real.log ν.minFac
      else 0) *
        (y / ν - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) ν σ)⁺
  have h_large (ν : ℕ) (hν : ⌈D.x₁⌉₊ ≤ ν) : G ν = 0 := by
    simp only [G, avgOverPrimesAbove]
    have h0 (q : FinPlace kBase) :
        (y / ν - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) ν σ)⁺ = 0 :=
      D.posPart_div_sub_partnerWeightAtDeg_eq_zero hy (ceil_le.1 hν) _ _ _
    simp [h0]
  have h_summable : Summable G :=
    summable_of_ne_finset_zero (s := range ⌈D.x₁⌉₊) fun ν hν ↦ h_large ν (by simpa using hν)
  have h_outside (ν : ℕ) (hν : ν ∉ Finset.Icc 1 D.a) : G ν = 0 := by
    obtain rfl | h_pos := ν.eq_zero_or_pos
    exacts [by simp [G, avgOverPrimesAbove],
      h_large ν (by grind [(D.nat_le_of_hasLogBound : ⌈D.x₁⌉₊ ≤ D.a)])]
  have h_support : Function.support G ⊆ {ν | IsPrimePow ν} := fun ν hν ↦ by
    by_contra hnot
    have hnot' : ¬IsPrimePow ν := hnot
    exact hν (by simp [G, hnot', avgOverPrimesAbove])
  have h_prime (p : ℕ) (hp : p.Prime) :
      2 * D.avgLocalPrimeSum p y σ * Real.log p = ∑' e : ℕ, G (p ^ (e + 1)) := by
    have : Fact p.Prime := ⟨hp⟩
    have h_summ (q : FinPlace kBase) :
        Summable fun e : ℕ ↦ P.localWeight q (e + 1) *
          (y / (p : ℝ) ^ (e + 1) - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) (p ^ (e + 1)) σ)⁺ := by
      refine summable_of_ne_finset_zero (s := range ⌈D.x₁⌉₊) fun e he ↦ ?_
      have h_ge : D.x₁ ≤ (p ^ (e + 1) : ℕ) := by
        have he' : ⌈D.x₁⌉₊ ≤ e := by simpa using he
        have h_pow : e + 1 ≤ p ^ (e + 1) := (Nat.lt_pow_self hp.one_lt).le
        exact (Nat.le_ceil D.x₁).trans (by exact_mod_cast (he'.trans (Nat.le_succ e)).trans h_pow)
      simp [D.posPart_div_sub_partnerWeightAtDeg_eq_zero hy (by simpa using h_ge)]
    rw [avgLocalPrimeSum, avgOverPrimesAbove, mul_sum, sum_mul]
    simp_rw [D.localPrimeSumAtPlace_eq_tsum p, ← tsum_mul_left, ← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun q _ ↦ (((h_summ q).mul_left _).mul_left _).mul_right _]
    refine tsum_congr fun e ↦ ?_
    have hpp : IsPrimePow (p ^ (e + 1)) := ⟨p, e + 1, hp.prime, Nat.succ_pos e, rfl⟩
    have h_mf : (p ^ (e + 1)).minFac = p := hp.pow_minFac e.succ_ne_zero
    have h_val : padicValNat p (p ^ (e + 1)) = e + 1 := by
      rw [Nat.padicValNat_def]
      exact Nat.multiplicity_prime_pow (p := p) (e + 1)
    simp only [G, avgOverPrimesAbove, hpp, ite_true, h_mf, h_val, cast_pow]
    refine sum_congr rfl fun q _ ↦ ?_
    ring
  calc
    D.primeSum y σ = ∑ ν ∈ .Icc 1 D.a, G ν := D.primeSum_eq_avg_localWeight y σ
    _ = ∑' ν, G ν := (tsum_eq_sum h_outside).symm
    _ = ∑' (p : Primes) (e : ℕ), G (p ^ (e + 1)) :=
      tsum_eq_tsum_primes_of_support_subset_prime_powers h_summable h_support
    _ = ∑ p ∈ range U with p.Prime, ∑' e, G (p ^ (e + 1)) := by
      rw [← sum_subtype_eq_sum_filter]
      refine tsum_eq_sum fun p hp ↦ (tsum_congr fun e ↦ h_large _ ?_).trans tsum_zero
      exact (hU.trans (not_lt.1 fun h ↦ hp (mem_subtype.2 (mem_range.2 h)))).trans
        (Nat.le_self_pow e.succ_ne_zero _)
    _ = ∑ p ∈ range U with p.Prime, 2 * D.avgLocalPrimeSum p y σ * Real.log p :=
      sum_congr rfl fun p hp ↦ (h_prime p (mem_filter.1 hp).2).symm

/-- The number `D.localPrimeSumTotal p` at `[PadicPlace p]` is nonnegative. -/
lemma localPrimeSumTotal_nonneg (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    0 ≤ D.localPrimeSumTotal p := by
  refine sum_nonneg fun σ _ ↦ tsum_nonneg fun e ↦
    mul_nonneg (P.localWeight_nonneg _ e) (posPart_nonneg _)

/-- For every finite set `T` of primes, the sum over `p ∈ T` of `2 • (⟨F(p)⟩ * log p)` is at most
`∑_τ D.primeSum (D.weight τ) τ`. -/
lemma sum_avgLocalPrimeSumTotal_mul_log_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, 2 • ((∑ σ : D.Φ, D.avgLocalPrimeSum p (D.weight σ) σ) * Real.log p) ≤
      ∑ τ : D.Φ, D.primeSum (D.weight τ) τ := by
  obtain ⟨U, hU⟩ : ∃ U : ℕ, T.sup id ⊔ ⌈D.x₁⌉₊ < U := exists_gt _
  have h_subset : T ⊆ {p ∈ range U | p.Prime} := fun p hp ↦ by
    simpa [hT p hp] using (le_sup (f := id) hp).trans_lt (le_sup_left.trans_lt hU)
  have h_nonneg (p : ℕ) : 0 ≤ ∑ σ : D.Φ, D.avgLocalPrimeSum p (D.weight σ) σ := by
    refine sum_nonneg fun σ _ ↦ avgOverPrimesAbove_nonneg kBase p fun q ↦ ?_
    exact tsum_nonneg fun e ↦ mul_nonneg (P.localWeight_nonneg q e) (posPart_nonneg _)
  have h_prime_sum (τ : D.Φ) : D.primeSum (D.weight τ) τ =
      ∑ p ∈ range U with p.Prime, 2 * D.avgLocalPrimeSum p (D.weight τ) τ * Real.log p :=
    D.primeSum_eq_sum_avgLocalPrimeSum (le_sup_right.trans hU.le) τ D.le_of_hasLogBound
  calc ∑ p ∈ T, 2 • ((∑ σ : D.Φ, D.avgLocalPrimeSum p (D.weight σ) σ) * Real.log p)
      ≤ ∑ p ∈ range U with p.Prime,
          2 • ((∑ σ : D.Φ, D.avgLocalPrimeSum p (D.weight σ) σ) * Real.log p) :=
        sum_le_sum_of_subset_of_nonneg h_subset fun p _ _ ↦
          nsmul_nonneg (mul_nonneg (h_nonneg p) (Real.log_natCast_nonneg p)) 2
    _ = ∑ τ : D.Φ, D.primeSum (D.weight τ) τ := by
        simp only [h_prime_sum, sum_mul, smul_sum, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
        exact sum_comm

/-! ### Rows of the diagrams, the norm of `piMBar` and the size of jets -/

/-- The main length of row `i` of a lift diagram at the place `τ`: the number `D.columnCount τ 1` of
columns of height `1` for the first row (`i = 0`), the weight `κ(τ) = D.weight τ` for the next
`k - 1` rows, and `0` for the others. -/
def rowMainLength (τ : D.Φ) (i : ℕ) : ℕ :=
  if i = 0 then D.columnCount τ 1 else if i < D.k then D.weight τ else 0

/-- The number of boxes by which row `i` of a lift diagram may exceed its main length:
`b + offWeight + halfGap ^ 2` for the first row (`i = 0`) and `halfGap ^ 2` for the others. Here
`b = D.natB`, `offWeight = ⌊a / ⌊x₁⌋⌋` and `halfGap = D.r ^ 8` is half the gap `D.gap`. -/
def rowSlack (i : ℕ) : ℕ :=
  (if i = 0 then D.natB + D.offWeight else 0) + D.halfGap ^ 2

/-- The admissible data `D` give the number `m` of lifts, the rank `k` of the first space, index
sets `D.X j` of sizes `n_j = k + j (t + 1)`, and a weight `κ = D.weight` on the set `D.Φ` of
infinite places of the field `D.E`, with values at least `a / x₁`. For a place `τ` the number
`D.columnCount τ h` is the number of columns of height `h` in the highest weight at `τ` of the forms
on the definite space of rank `n_j`. Let `j < m`, and take the Young diagram at `τ` with these
columns for all `h < n_{j+1}`. Then row `i`, counted from `0`, has length at most
`D.rowMainLength τ i + D.rowSlack i`. -/
lemma diagramWeight_le_rowMainLength_add_rowSlack {j : ℕ} (hj : j < D.m) (τ : D.Φ) (i : ℕ) :
    diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) ≤
      D.rowMainLength τ i + D.rowSlack i := by
  have h_rows : (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) : ℤ) ≤
      if i = 0 then (D.columnCount τ 1 + D.liftWeight (j + 1) τ : ℤ)
      else if i < D.k then (D.liftWeight (j + 1) τ : ℤ) else (D.m * D.gap : ℕ) := by
    rw [cast_diagramWeight_columnCount, columnCount_one, Nat.cast_mul]
    exact D.liftDiagram_le τ hj i
  have h_weight : D.liftWeight (j + 1) τ ≤ D.weight τ + D.m * D.gap + D.halfGap := by
    grw [liftWeight_eq, show j + 1 ≤ D.m from hj]
  have h_weight_le_natB : D.weight τ ≤ D.natB + D.offWeight := D.weight_le_natB_add_offWeight τ
  have h_gap_le : D.m * D.gap + D.halfGap ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  rw [rowMainLength, rowSlack]
  -- In each of the three ranges of `i` the bound is linear in the four facts above.
  split_ifs at h_rows ⊢ <;> omega

/-- The integer `D.piMBar` has norm `M = D.M`, so the image of its conjugate under any
automorphism `σ` of `ℂ` has squared absolute value `M`. -/
lemma norm_map_star_piMBar_sq (σ : ℂ ≃+* ℂ) : ‖σ (star (D.piMBar : ℂ))‖ ^ 2 = D.M := by
  let ι : P.F →+* ℂ := σ.toRingHom.comp P.F.val.toRingHom
  have h_norm : (D.piMBar : P.F) * star (D.piMBar : P.F) = D.M := by
    simpa [Data.M, ← coe_star_ringOfIntegers] using congrArg ((↑) : 𝓞 P.F → P.F) D.piMBar_mul_star
  have h_img : ι (star (D.piMBar : P.F)) = σ (star (D.piMBar : ℂ)) := by
    change σ ((star (D.piMBar : P.F) : P.F) : ℂ) = σ (star (D.piMBar : ℂ))
    congr 1
    exact map_star_complex P.F.val.toRingHom (D.piMBar : P.F)
  have h_star : ι (star (D.piMBar : P.F)) = star (ι (D.piMBar : P.F)) := map_star_complex ι _
  calc ‖σ (star (D.piMBar : ℂ))‖ ^ 2
    _ = ‖ι (D.piMBar : P.F)‖ * ‖ι (star (D.piMBar : P.F))‖ := by
        rw [← h_img, h_star, norm_star, sq]
    _ = D.M := by rw [← norm_mul, ← map_mul, h_norm, map_natCast, Complex.norm_natCast]

/-- Let `M = D.M = p₀ p₁` be the product of the two level primes of the data, let `E = D.E` and let
`Ω = P.bigOmega D.towerExp = exp P.colmezConst · 2π / rd_E`, with `P.colmezConst` the
intrinsic Colmez constant of `P.F / kBase` and `rd_E` the root discriminant of `E`. For `l ≤ r + e`
the jet size `D.jetSize l = log l! + l log (M / Ω)`, which measures a derivative of order `l`, is at
most `D.jetSize r + e (log (r + e + 1) + log (M / Ω))`. -/
lemma jetSize_le_add {l r e : ℕ} (hl : l ≤ r + e) :
    D.jetSize l ≤
      D.jetSize r + (Real.log (↑(r + e) + 1) + Real.log (D.M / P.bigOmega D.towerExp)) * e := by
  -- `(r + e)!` is `r!` times `e` factors, each at most `r + e + 1`.
  have h_fact : l ! ≤ r ! * (r + e + 1) ^ e := calc
    l ! ≤ (r + e)! := factorial_le hl
    _ = r ! * (r + 1).ascFactorial e := (factorial_mul_ascFactorial r e).symm
    _ ≤ _ := by grw [ascFactorial_le_pow_add, (r + e).le_succ]
  have h_log_fact : Real.log l ! ≤ Real.log r ! + e * Real.log (↑(r + e) + 1) := by
    simpa (disch := positivity) [log_mul] using log_le_log (by positivity) (cast_le.2 h_fact)
  have h_linear : l * Real.log (D.M / P.bigOmega D.towerExp) ≤
      (r + e) * Real.log (D.M / P.bigOmega D.towerExp) :=
    mul_le_mul_of_nonneg_right (mod_cast hl) (log_nonneg D.le_of_hasLogBound)
  rw [jetSize, jetSize]
  linarith

/-! ### Class counts -/

/-- The admissible data `D` give a CM field `E = D.E`, the length `x = D.x` of the prime sum, the
number `m = D.m` of lifts and the rank `n_m = D.n D.m` of the last lift. Let `G ≥ 1` be an integer,
`n` an index set of size at most `2 n_m`, and `G_f` the finite adelic unitary group over `E` of the
form `∑_{i ∈ n} z_i \bar z_i`. If a subgroup `K` of `G_f` contains the principal congruence subgroup
of level `G`, then there are at most `exp (x ^ 29 (1 + log G))` double cosets `Γ \ G_f / K`. -/
lemma card_stdClasses_le_exp_mul_log {n : Type} [Fintype n] [DecidableEq n]
    {K : Subgroup (Gf D.E n)} (G : ℕ) [NeZero G] (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : principalLevel n (G : 𝓞 D.E) ≤ K) :
    Nat.card (StdClasses K) ≤ exp (D.x ^ 29 * (1 + Real.log G)) := by
  -- The number of classes is at most the class number of the maximal level `K₀ = stdLevel` times
  -- the index of `K ∩ K₀` in `K₀`; both are bounded explicitly.
  have : Fact ((G : 𝓞 D.E) ≠ 0) := ⟨NeZero.out⟩
  have h_index_ne : (principalLevel n (G : 𝓞 D.E)).relIndex (stdLevel D.E n) ≠ 0 :=
    relIndex_ne_zero_of_isLevel _
  have : (K.subgroupOf (stdLevel D.E n)).FiniteIndex :=
    ⟨fun h_zero ↦ h_index_ne (relIndex_eq_zero_of_le_left hK h_zero)⟩
  let f : ℕ := Core.numInfPlaces D.E
  let r : ℕ := 2 * D.n D.m
  have h_index : K.relIndex (stdLevel D.E n) ≤ G ^ (2 * f * r ^ 2) := calc
    _ ≤ (principalLevel n (G : 𝓞 D.E)).relIndex (stdLevel D.E n) :=
      relIndex_le_of_le_left hK h_index_ne
    _ ≤ Ideal.absNorm (Ideal.span {(G : 𝓞 D.E)}) ^ Fintype.card n ^ 2 :=
      relIndex_principalLevel_le NeZero.out
    _ = G ^ (2 * f * Fintype.card n ^ 2) := by
      rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace,
        ← pow_mul]
    _ ≤ G ^ (2 * f * r ^ 2) := by
      gcongr
      exact NeZero.one_le
  -- Apply `Space.card_stdClasses_le` to `P.diffBound D.towerExp`, which lies in the different of `E`.
  let c : ℕ := 1 + 2 * (r * (2 * P.diffBound D.towerExp * (f * r)) ^ 3)
  have h_class : Nat.card (StdClasses (stdLevel D.E n)) ≤ c ^ (4 * f * r ^ 2) := by
    refine (card_stdClasses_le P.diffBound_mem_differentIdeal).trans ?_
    simp only [shortBasisConst, c, f, r]
    gcongr
    simp
  have h_log_c : 4 * f * (r : ℝ) ^ 2 * Real.log c ≤ D.x ^ 29 := by
    have : D.HasLogUpper ((NumberField.discr kBase).natAbs : ℝ) (Real.log D.logB) :=
      D.hasLogUpper_of_le_of_nonneg (le_constantBound (P := P)).2.2.2.2.2.1 (Nat.cast_nonneg _)
    simpa only [r, c, f, Parameters.diffBound, cast_mul, cast_ofNat] using D.le_of_hasLogBound
  have h_exponent : 2 * f * (r : ℝ) ^ 2 ≤ D.x ^ 29 := by
    simpa only [r, f, cast_mul, cast_ofNat] using D.le_of_hasLogBound
  calc (Nat.card (StdClasses K) : ℝ)
    _ ≤ ↑(Nat.card (StdClasses (stdLevel D.E n)) * K.relIndex (stdLevel D.E n)) := by
      -- Every class for `K` is a class for the maximal level times a coset of `K ∩ K₀` in `K₀`.
      grw [card_le_card_of_surjective _ (surjective_doubleCoset_mk_mul _ (stdLevel D.E n) K),
        card_prod, ← index, ← relIndex]
    _ ≤ c ^ (4 * f * r ^ 2) * G ^ (2 * f * r ^ 2) := mod_cast mul_le_mul' h_class h_index
    _ = exp ((4 * f * r ^ 2 : ℕ) * Real.log c + (2 * f * r ^ 2 : ℕ) * Real.log G) := by
      rw [exp_add, exp_nat_mul, exp_nat_mul, exp_log (by positivity),
        exp_log (cast_pos.2 (NeZero.pos G))]
    _ ≤ exp (D.x ^ 29 * (1 + .log G)) := by
      push_cast
      grw [h_log_c, h_exponent, mul_add, mul_one]

/-- The admissible data `D` give a CM field `E = D.E`, the length `x = D.x` of the prime sum, the
level primes with product `M = D.M`, a further prime level `N = D.N`, and integers `D.piM`, `D.piN`
of `E` whose products with their conjugates are `M` and `N`. Let `n` be an index set with at most
`n_m = D.n D.m` elements and `G_f` the finite adelic unitary group over `E` of the form
`∑_{i ∈ n} z_i \bar z_i`, with group `Γ` of rational points. If a subgroup `K` of `G_f` contains the
principal congruence subgroup of level `D.piM * D.piN`, then there are at most `exp (x ^ 30)` double
cosets `Γ \ G_f / K`. -/
lemma card_stdClasses_le_exp {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf D.E n)}
    (hK : principalLevel n (D.piM * D.piN) ≤ K) (hn : Fintype.card n ≤ D.n D.m) :
    Nat.card (StdClasses K) ≤ exp (D.x ^ 30) := by
  -- `K` contains the principal level of `M * N`, which is `piM * piN` times its conjugate.
  have h_dvd : D.piM * D.piN ∣ ↑(D.M * D.N) := by
    simp [← piM_mul_star, ← piN_mul_star, mul_dvd_mul]
  calc (Nat.card (StdClasses K) : ℝ)
    _ ≤ exp (D.x ^ 29 * (1 + .log ↑(D.M * D.N))) := D.card_stdClasses_le_exp_mul_log _
      (by lia) ((principalLevel_le_of_dvd h_dvd).trans hK)
    _ ≤ exp (D.x ^ 30) := by simpa using D.le_of_hasLogBound

/-! ### The sum of the allowed losses -/

/-- The allowed loss at `p`: it is `2 · D.loss p` for a non-split prime `p < x₁`, else `2 m f b` if
`p` is the level `N`, and `0` otherwise. -/
def allowedLoss (p : ℕ) : ℝ :=
  if p ∈ D.smallNonsplitPrimes then 2 * D.loss p else if p = D.N then (2 * D.m * D.f * D.b : ℝ) else
    0

lemma allowedLoss_nonneg (p : ℕ) : 0 ≤ D.allowedLoss p := by
  unfold allowedLoss loss
  positivity

/-- If `p ≥ 2` satisfies `D.IsPlusMinusOneModLifts p`, that is `p ≡ ±1` modulo the number `m = D.m`
of lifts, then `p = m c ± 1` for some `c` with `1 ≤ c ≤ p` and `m ≤ 2 p / c`. -/
lemma exists_mul_sub_one_eq_or_mul_add_one_eq {p : ℕ} (hp : 2 ≤ p)
    (hp_mod : D.IsPlusMinusOneModLifts p) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ p ∧ D.m ≤ 2 * p / c ∧ (D.m * c - 1 = p ∨ D.m * c + 1 = p) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, D.m * c = p + 1 ∨ D.m * c + 1 = p := by
    obtain ⟨c, hc⟩ | ⟨c, hc⟩ := hp_mod <;> exact ⟨c, by omega⟩
  have hc_pos : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have h_two : 2 * c ≤ D.m * c := Nat.mul_le_mul_right c
    (le_trans (by norm_num) D.ten_thousand_le_m)
  exact ⟨c, hc_pos, by omega, (Nat.le_div_iff_mul_le hc_pos).2 (by omega), by omega⟩

/-- The admissible data `D` give a real number `x₁`, integers `x`, `b`, `a = x b`, `m`, a prime `N`
and a field `D.E` with `f` infinite places that contains the intrinsic CM host `P.F = kBase(√−δ)`. For
every finite set `U` of natural numbers, the sum over `p ∈ U` of the allowed loss at `p` times
`log p` is at most `D.errorUnit / 4 = f a (log b)³ / 4` (leaving `D.errorUnit / 2` for
`ERH.AuxPrimeUpperContract` at the auxiliary ramified prime and `D.errorUnit / 4` for the R1
split-wild support). -/
lemma sum_allowedLoss_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U, D.allowedLoss p * Real.log p ≤ D.errorUnit / 4 := by
  classical
  -- Each term is at most `T / c` for some `1 ≤ c ≤ x₁`, and each `c` serves at most the four
  -- numbers `N`, `m c - 1`, `c`, `m c + 1`. So the sum is at most `4 T` times a harmonic sum.
  -- The last factor `2` of `T` comes from `m ≤ 2 p / c` for `p = m c ± 1`.
  let T : ℝ := 2 * D.f * D.a * D.logB ^ 2 * D.logX₁ * 2
  let J : Finset (ℕ × ℕ) := Icc 1 ⌊D.x₁⌋₊ ×ˢ range 4
  -- `served (c, r)` is the `r`-th of the four numbers served by `c`.
  let served : ℕ × ℕ → ℕ := fun (c, r) ↦ [D.N, D.m * c - 1, c, D.m * c + 1][r]!
  have h_logX₁_nonneg : 0 ≤ D.logX₁ := (HasLogBound.pos D).le
  have h_single {p c r : ℕ} (hc_pos : 1 ≤ c) (hc_le : c ≤ ⌊D.x₁⌋₊) (hr : r < 4)
      (h_served : served (c, r) = p) : T / c ≤ ∑ u ∈ J with served u = p, T / u.1 :=
    single_le_sum (f := fun u : ℕ × ℕ ↦ T / u.1) (a := (c, r)) (fun u _ ↦ by positivity)
      (by simp [J, hc_pos, hc_le, hr, h_served])
  have h_term (p : ℕ) : D.allowedLoss p * .log p ≤ ∑ u ∈ J with served u = p, T / u.1 := by
    rw [allowedLoss]
    split_ifs with hp hN
    · -- A non-split prime `p < x₁`: take `c = p`, or `c` with `p = m c ± 1` if `p ≡ ±1` mod `m`.
      obtain ⟨hp_lt, hp_prime, -⟩ : p < D.x₁ ∧ p.Prime ∧ ¬SplitsCompletely P.F p := by
        simpa [lt_ceil] using hp
      obtain ⟨c, r, hc_pos, hc_le, hr, h_served, h_factor⟩ : ∃ c r : ℕ, 1 ≤ c ∧ c ≤ p ∧ r < 4 ∧
          served (c, r) = p ∧ (if D.IsPlusMinusOneModLifts p then D.m else 1) ≤ 2 * p / c := by
        split_ifs with hp_mod
        · obtain ⟨c, hc_pos, hc_le, h_factor, h_eq | h_eq⟩ :=
            D.exists_mul_sub_one_eq_or_mul_add_one_eq hp_prime.two_le hp_mod
          exacts [⟨c, 1, hc_pos, hc_le, by norm_num, h_eq, h_factor⟩,
            ⟨c, 3, hc_pos, hc_le, by norm_num, h_eq, h_factor⟩]
        · exact ⟨p, 2, hp_prime.pos, le_rfl, by norm_num, rfl, by simp [hp_prime.pos]⟩
      have hp_pos : (0 : ℝ) < p := cast_pos.2 hp_prime.pos
      have h_log_p : Real.log p ≤ D.logX₁ := by grw [hp_lt, log_exp]
      calc 2 * D.loss p * Real.log p
        _ ≤ 2 * (D.f * D.logB ^ 2 * (D.a / p * (↑(2 * p) / c))) * D.logX₁ := by
          grw [loss, h_factor, h_log_p, cast_div_le]
        _ = T / c := by simp [T, field]
        _ ≤ _ := h_single hc_pos (hc_le.trans (le_floor hp_lt.le)) hr h_served
    · -- The level `N` takes `c = 1`.
      calc 2 * D.m * D.f * D.b * Real.log p
        _ ≤ T / (1 : ℕ) := by
          rw [hN]
          exact D.le_of_hasLogBound (by
            have := D.scale_inequalities; have := le_constantBound (P := P)
            have : 0 ≤ Real.log D.logX₁ := Real.log_nonneg (by linarith)
            simp only [ite_true, ite_false, Bool.false_eq_true, add_zero]
            linarith)
        _ ≤ _ := h_single (r := 0) le_rfl (le_floor (by simpa)) (by norm_num) hN.symm
    · exact (zero_mul _).trans_le (by positivity)
  have h_harmonic : ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹ ≤ 1 + D.logX₁ := by
    simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log D.x₁ D.le_of_hasLogBound
  calc ∑ p ∈ U, D.allowedLoss p * .log p
    _ ≤ ∑ u ∈ J, T / u.1 := by grw [sum_le_sum fun p _ ↦ h_term p,
      sum_fiberwise_eq_sum_filter, filter_subset]
    _ = T * (4 * ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹) := by
      simp [J, sum_product, division_def, ← mul_sum]
    _ ≤ T * (4 * (1 + D.logX₁)) := by gcongr
    _ ≤ D.errorUnit / 4 := D.le_of_hasLogBound

/-! ### The sharp source-index colength cost for exceptional cycles and the terminal level -/

/-- Per-source-dimension colength cost at a prime `p` (PR `#1258` `determinant-next-obstacle.md`
§§1, 5 eq. (10), sharpened 2× via `HeckeEdges.isOntoUpToColength_prod_scaledHeckeOperator_of_cycles`):
* at primes `p < D.x₁`, the sharp exceptional-cycle source-index cost `4 * D.f * D.a / p + 1 / D.m`;
* at the terminal level `p = D.N`, the level colength `D.m * D.f * D.b`;
* `0` elsewhere (host-independent: zero `chiK` / `P.K` dependence). -/
def sourceColengthCost (p : ℕ) : ℝ :=
  if p.Prime ∧ (p : ℝ) < D.x₁ then
    4 * D.f * D.a / p + 1 / D.m
  else if p = D.N then
    (D.m * D.f * D.b : ℝ)
  else
    0

lemma sourceColengthCost_nonneg (p : ℕ) : 0 ≤ D.sourceColengthCost p := by
  unfold sourceColengthCost
  split_ifs <;> positivity

lemma sourceColengthCost_of_prime_lt {p : ℕ} (hp : p.Prime) (hp_lt : (p : ℝ) < D.x₁) :
    D.sourceColengthCost p = 4 * D.f * D.a / p + 1 / D.m := by
  simp [sourceColengthCost, hp, hp_lt]

lemma sourceColengthCost_N : D.sourceColengthCost D.N = (D.m * D.f * D.b : ℝ) := by
  have hN : ¬(D.N : ℝ) < D.x₁ := not_lt.2 D.le_of_hasLogBound
  simp [sourceColengthCost, hN]

/-- Explicit per-source-dimension logarithmic colength budget across all primes (PR `#1258`
§§1, 5 eq. (10), sharpened 2× via `HeckeEdges` to `4`): `4 * f * a * (log x₁ + 1) + x₁ * log x₁ / m`
from exceptional cycles below `x₁`, plus `120 * f * a * log b` from the terminal level `p = N`. -/
abbrev sourceColengthBudget : ℝ :=
  4 * D.f * D.a * (D.logX₁ + 1) + D.x₁ * D.logX₁ / D.m + 120 * D.f * D.a * D.logB

/-- **Weighted exceptional-cycle source-index sum (PR `#1258` §5 eq. (10), sharpened to `4`).**
For every finite set `U` of natural numbers, summing the per-source-dimension exceptional-cycle
colength cost `(4 * f * a / p + 1 / m) * log p` over all primes `p ∈ U` with `p < D.x₁` yields
at most `4 * f * a * (log x₁ + 1) + x₁ * log x₁ / m` (using only `sum_vonMangoldt_div_le`, with
zero `chiK` / `P.K` or scale-ratio assumptions). -/
theorem sum_exceptionalCycleColength_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U.filter (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) < D.x₁),
        (4 * D.f * D.a / p + 1 / D.m) * Real.log p ≤
      4 * D.f * D.a * (D.logX₁ + 1) + D.x₁ * D.logX₁ / D.m := by
  let S : Finset ℕ := U.filter fun p : ℕ ↦ p.Prime ∧ (p : ℝ) < D.x₁
  have h_sub_Ioc : S ⊆ Ioc 0 ⌊D.x₁⌋₊ := fun p hp ↦ by
    obtain ⟨-, hp_prime, hp_lt⟩ := mem_filter.1 hp
    exact mem_Ioc.2 ⟨hp_prime.pos, Nat.le_floor hp_lt.le⟩
  have h_term (p : ℕ) (hp : p ∈ S) :
      (4 * D.f * D.a / p + 1 / D.m) * Real.log p =
        4 * D.f * D.a * (Λ p / p) + (1 / D.m) * Real.log p := by
    rw [← ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.1 hp).2.1]
    ring
  have h_log_floor : Real.log ⌊D.x₁⌋₊ ≤ D.logX₁ :=
    (Real.log_le_iff_le_exp (mod_cast Nat.floor_pos.2 (D.le_of_hasLogBound : 1 ≤ D.x₁))).2
      (Nat.floor_le (exp_nonneg _))
  have h_div : ∑ p ∈ S, Λ p / p ≤ D.logX₁ + 1 :=
    calc ∑ p ∈ S, Λ p / p
        ≤ ∑ n ∈ Ioc 0 ⌊D.x₁⌋₊, Λ n / n :=
          sum_le_sum_of_subset_of_nonneg h_sub_Ioc fun n _ _ ↦
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
      _ ≤ Real.log ⌊D.x₁⌋₊ + 1 := sum_vonMangoldt_div_le ⌊D.x₁⌋₊
      _ ≤ D.logX₁ + 1 := by linarith
  have h_card : (#S : ℝ) ≤ D.x₁ :=
    calc (#S : ℝ) ≤ (#(Ioc 0 ⌊D.x₁⌋₊) : ℝ) := mod_cast card_le_card h_sub_Ioc
      _ = (⌊D.x₁⌋₊ : ℝ) := by simp
      _ ≤ D.x₁ := Nat.floor_le (exp_nonneg _)
  have h_log_sum : ∑ p ∈ S, Real.log p ≤ D.x₁ * D.logX₁ :=
    calc ∑ p ∈ S, Real.log p
        ≤ ∑ _p ∈ S, D.logX₁ := sum_le_sum fun p hp ↦ by
          obtain ⟨-, hp_prime, hp_lt⟩ := mem_filter.1 hp
          exact (Real.log_le_iff_le_exp (mod_cast hp_prime.pos)).2 hp_lt.le
      _ = (#S : ℝ) * D.logX₁ := by simp
      _ ≤ D.x₁ * D.logX₁ := mul_le_mul_of_nonneg_right h_card (HasLogBound.pos D).le
  calc ∑ p ∈ S, (4 * D.f * D.a / p + 1 / D.m) * Real.log p
      = ∑ p ∈ S, (4 * D.f * D.a * (Λ p / p) + (1 / D.m) * Real.log p) := sum_congr rfl h_term
    _ = 4 * D.f * D.a * ∑ p ∈ S, Λ p / p + (1 / D.m) * ∑ p ∈ S, Real.log p := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 4 * D.f * D.a * (D.logX₁ + 1) + (1 / D.m) * (D.x₁ * D.logX₁) := by gcongr
    _ = 4 * D.f * D.a * (D.logX₁ + 1) + D.x₁ * D.logX₁ / D.m := by ring

/-- **Terminal-level colength contribution at `p = D.N` (PR `#1258` §1):**
`m * f * b * log N ≤ 120 * f * a * log b`, directly from `log N ≤ 30 m log b`, `m² ≤ 4 x`, and
`a = x b`. -/
lemma terminalColength_mul_log_le :
    (D.m * D.f * D.b : ℝ) * Real.log D.N ≤ 120 * D.f * D.a * D.logB := by
  have hlogN : Real.log D.N ≤ 30 * D.m * D.logB := D.log_N_mem_Icc.2
  have hm_sq : (D.m : ℝ) ^ 2 ≤ 4 * D.x := D.m_sq_mem_Icc.2
  have hlogB : 0 ≤ D.logB := (HasLogBound.pos D).le
  calc (D.m * D.f * D.b : ℝ) * Real.log D.N
      ≤ (D.m * D.f * D.b : ℝ) * (30 * D.m * D.logB) := by gcongr
    _ = 30 * D.f * (D.m : ℝ) ^ 2 * D.b * D.logB := by ring
    _ ≤ 30 * D.f * (4 * D.x) * D.b * D.logB := by gcongr
    _ = 120 * D.f * D.a * D.logB := by rw [D.cast_a]; ring

/-- **Total per-source-dimension logarithmic colength budget across all primes (PR `#1258` §§1, 5
eq. (10), sharpened to `4`).** For every finite set `U` of natural numbers,
`∑ p ∈ U, D.sourceColengthCost p * log p ≤ D.sourceColengthBudget`. -/
theorem sum_sourceColengthCost_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U, D.sourceColengthCost p * Real.log p ≤ D.sourceColengthBudget := by
  classical
  rw [← sum_filter_add_sum_filter_not U (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) < D.x₁)]
  have h_small :
      ∑ p ∈ U.filter (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) < D.x₁),
          D.sourceColengthCost p * Real.log p ≤
        4 * D.f * D.a * (D.logX₁ + 1) + D.x₁ * D.logX₁ / D.m := by
    have h_eq :
        ∑ p ∈ U.filter (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) < D.x₁),
            D.sourceColengthCost p * Real.log p =
          ∑ p ∈ U.filter (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) < D.x₁),
            (4 * D.f * D.a / p + 1 / D.m) * Real.log p :=
      sum_congr rfl fun p hp ↦ by
        obtain ⟨-, hp_prime, hp_lt⟩ := mem_filter.1 hp
        rw [D.sourceColengthCost_of_prime_lt hp_prime hp_lt]
    rw [h_eq]
    exact D.sum_exceptionalCycleColength_mul_log_le U
  have h_rest :
      ∑ p ∈ U.filter (fun p : ℕ ↦ ¬(p.Prime ∧ (p : ℝ) < D.x₁)),
          D.sourceColengthCost p * Real.log p ≤
        120 * D.f * D.a * D.logB := by
    have h_eq :
        ∑ p ∈ U.filter (fun p : ℕ ↦ ¬(p.Prime ∧ (p : ℝ) < D.x₁)),
            D.sourceColengthCost p * Real.log p =
          ∑ p ∈ U.filter (fun p : ℕ ↦ ¬(p.Prime ∧ (p : ℝ) < D.x₁)),
            if p = D.N then (D.m * D.f * D.b : ℝ) * Real.log p else 0 :=
      sum_congr rfl fun p hp ↦ by
        rw [sourceColengthCost, ite_eq_right (mem_filter.1 hp).2]
        split_ifs <;> simp
    rw [h_eq, sum_ite_eq']
    split_ifs
    · exact D.terminalColength_mul_log_le
    · have hlogB : 0 ≤ D.logB := (HasLogBound.pos D).le
      positivity
  rw [sourceColengthBudget]
  linarith

end New.Data

end SizeEstimates

end

import New.Derivatives.Sharpness.H1Allocation
import New.Derivatives.Sharpness.FiveCopyFromCube
import New.Derivatives.Sharpness.H1FromCharts
import New.Derivatives.Sharpness.ExitFractionCarryRadius
import New.Derivatives.Sharpness.MarkedStageCubicalFrame
import New.Derivatives.Sharpness.ScaledLogDerivIntegral
import New.Derivatives.Sharpness.RaynaudOccupiedMark
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.IntegralCMStageRaynaud
import New.Derivatives.Vacuum.ExponentialScalarParameters
import New.Derivatives.Vacuum.ConjugateAssembly
import New.Derivatives.Vacuum.StageMarkedTangentDescent

/-!
# Complete off-level H.1 formal-module attainment (`h1-full-proof-audit.md` §7, eqs. (12)–(14))

This module closes the entire combinatorial, arithmetic, and allocation layer of the H.1
formal-module bound (`ERH.GeometricSuppliers.H1FormalModuleAttainment` /
`ERH.GeometricSuppliers.AllDataH1LocalFormalModuleBound`) off the level primes on ONE
`ERH.ThetaModel P D.towerExp`, directly consuming:

* `ERH.GeometricSuppliers.exists_mem_powerOneMarginalImage_ge_of_character` (eq. (6),
  `GeometricSuppliers.lean` §10);
* `ERH.GeometricSuppliers.exists_mem_powerOneMarginalImage_ge_of_coupling_add_lowestTerm` &
  `exists_mem_powerOneMarginalImage_ge_of_exitRates` (eq. (10)–(11) combined with lowest-term and
  character elements, `H1Allocation.lean`);
* `New.Data.isExitWeight_exitFraction` (`ExitFractionAverage.lean`, unconditional all-prime
  inertia-averaged exit fraction `P.exitFraction`, including `p ∣ discr kBase`, `p = 2`, `p = P.d`);
* `ERH.GeometricSuppliers.h1ErrorEnvelope`, `H1FormalModuleAttainment.of_h1ErrorEnvelope`, and
  `H1LocalFormalModuleBound.of_h1ErrorEnvelope_offLevel` (`GeometricSuppliers.lean` §§7, 9,
  unconditional level-prime discharge, Chebyshev summation eq. (15), and budget eq. (16)).

## Main results

* `h1BadPrimes P := insert P.d P.q₀.primeFactors`: the fixed stage-independent bad prime support,
  proved unconditionally to satisfy `2 ∈ h1BadPrimes P`, `P.d ∈ h1BadPrimes P`,
  `∑ p ∈ h1BadPrimes P, log p + card ≤ P.constantBound` (`sum_log_add_card_h1BadPrimes_le`), and
  `D.partnerWeightAtDeg f (p ^ e) σ = D.offWeight` for every `p ∈ h1BadPrimes P`, `e ≥ 1`, and
  `σ ∈ D.bPlaces` (`partnerWeightAtDeg_eq_offWeight_of_mem_h1BadPrimes`).
* `exitRateAt_firstExit_add`: unconditional unramified first-exit identity
  `p * G(ς₀) + G(frobPlace 1 ς₀) = 1 + 1 / (p - 1)` (equivalently `p * ρ(ς₀) + ρ(ς₁) = 1 / (p - 1)`).
* `exists_mem_powerOneMarginalImage_ge_of_exitRates_onStarts`: start-restricted Poincaré coupling
  theorem, deriving `IsLeastDegUnitModMax` on active starts `S_start` from literal eq. (9).
* `H1LocalFormalData`: the exact minimal local formal-group interface (frame normalization,
  5-copy all-prime character element of eq. (5)–(6), unramified diagonal linear part, and
  unramified 5-copy Poincaré coupling element of eq. (9)) required from Team E T8 (`erh-17`/`erh-13`).
* `H1LocalFormalData.attained_offLevel`, `H1FormalModuleAttainment.ofLocalFormalData`,
  `H1LocalFormalModuleBound.ofLocalFormalData`, and
  `allDataH1LocalFormalModuleBound_of_localFormalData`: complete four-regime discharge
  (`p ∈ h1BadPrimes P`, `p ≤ D.k`, `D.k < p ≤ 2 * D.natB`, `2 * D.natB < p`) supplying `hH1`
  directly to `ERH.lowerWitness_of_thetaModel_geometricSuppliers`.
-/

noncomputable section

namespace ERH.GeometricSuppliers

open Finset MvPowerSeries New NumberField
open scoped Classical

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-! ## §1. Fixed stage-independent bad prime support `h1BadPrimes P` -/

section BadPrimes

/-- The fixed bad prime support `S_bad := {P.d} ∪ P.q₀.primeFactors`: independent of the tower
stage `s`, contains `2`, `3`, every prime dividing `discr kBase`, every prime dividing `P.q₁ s`,
and the auxiliary prime `P.d`. -/
def h1BadPrimes (P : New.Parameters kBase) : Finset ℕ :=
  insert P.d P.q₀.primeFactors

lemma h1BadPrimes_prime (P : New.Parameters kBase) :
    ∀ p ∈ h1BadPrimes P, p.Prime := by
  intro p hp
  rcases Finset.mem_insert.1 hp with rfl | hp'
  · exact P.d_prime
  · exact Nat.prime_of_mem_primeFactors hp'

lemma two_mem_h1BadPrimes (P : New.Parameters kBase) : 2 ∈ h1BadPrimes P :=
  Finset.mem_insert_of_mem (Nat.mem_primeFactors.2 ⟨Nat.prime_two, P.two_dvd_q₀, NeZero.ne P.q₀⟩)

lemma three_mem_h1BadPrimes (P : New.Parameters kBase) : 3 ∈ h1BadPrimes P :=
  Finset.mem_insert_of_mem
    (Nat.mem_primeFactors.2 ⟨Nat.prime_three, P.three_dvd_q₀, NeZero.ne P.q₀⟩)

lemma d_mem_h1BadPrimes (P : New.Parameters kBase) : P.d ∈ h1BadPrimes P :=
  Finset.mem_insert_self _ _

/-- `P.d` is coprime to `P.q₀`, hence not in `P.q₀.primeFactors`. -/
lemma d_notMem_q₀_primeFactors (P : New.Parameters kBase) : P.d ∉ P.q₀.primeFactors := by
  intro hd
  have hdvd : P.d ∣ P.q₀ := Nat.dvd_of_mem_primeFactors hd
  have hdvd1 : P.d ∣ P.q₁ 0 := hdvd.trans (P.q₀.dvd_mul_right (New.towerDeg 0))
  have hcop : (P.q₁ 0).Coprime P.d := P.coprime_q₁_d 0
  exact P.d_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 dvd_rfl)

lemma coprime_q₁_of_notMem_h1BadPrimes (P : New.Parameters kBase) (s : ℕ) {p : ℕ}
    (hp : p.Prime) (hnot : p ∉ h1BadPrimes P) : p.Coprime (P.q₁ s) := by
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  apply hnot
  refine Finset.mem_insert_of_mem (Nat.mem_primeFactors.2 ⟨hp, ?_, NeZero.ne P.q₀⟩)
  rw [New.Parameters.q₁, New.towerDeg] at hdvd
  rcases hp.dvd_mul.1 hdvd with hq₀ | hdeg
  · exact hq₀
  · rcases hp.dvd_mul.1 hdeg with h3 | h2
    · have hEq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h3)
      exact hEq ▸ P.three_dvd_q₀
    · have hEq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2)
      exact hEq ▸ P.two_dvd_q₀

lemma three_le_of_notMem_h1BadPrimes (P : New.Parameters kBase) {p : ℕ}
    (hp : p.Prime) (hnot : p ∉ h1BadPrimes P) : 3 ≤ p := by
  have hne2 : p ≠ 2 := fun h ↦ hnot (h ▸ two_mem_h1BadPrimes P)
  have := hp.two_le
  omega

lemma ne_d_of_notMem_h1BadPrimes (P : New.Parameters kBase) {p : ℕ}
    (hnot : p ∉ h1BadPrimes P) : p ≠ P.d :=
  fun h ↦ hnot (h ▸ d_mem_h1BadPrimes P)

lemma not_dvd_discr_kBase_of_notMem_h1BadPrimes (P : New.Parameters kBase) {p : ℕ}
    (hp : p.Prime) (hnot : p ∉ h1BadPrimes P) : ¬(p : ℤ) ∣ NumberField.discr kBase := by
  intro hdvd
  have hrad : p ∣ New.discrRad kBase := (New.prime_dvd_discrRad_iff kBase hp).2 hdvd
  exact hnot (Finset.mem_insert_of_mem
    (Nat.mem_primeFactors.2 ⟨hp, hrad.trans P.discrRad_dvd_q₀, NeZero.ne P.q₀⟩))

lemma not_dvd_discr_F_of_notMem_h1BadPrimes (P : New.Parameters kBase) {p : ℕ}
    (hp : p.Prime) (hnot : p ∉ h1BadPrimes P) : ¬(p : ℤ) ∣ NumberField.discr P.F :=
  P.not_dvd_discr_F hp (not_dvd_discr_kBase_of_notMem_h1BadPrimes P hp hnot)
    (ne_d_of_notMem_h1BadPrimes P hnot)

/-- For any finite set of natural numbers `≥ 2`, their sum is at most their product. -/
private lemma sum_le_prod_of_two_le (s : Finset ℕ) (hs : ∀ x ∈ s, 2 ≤ x) :
    ∑ x ∈ s, x ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha2 : 2 ≤ a := hs a (Finset.mem_insert_self a s)
    have hs2 : ∀ x ∈ s, 2 ≤ x := fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    have hprod_ge1 : 1 ≤ ∏ x ∈ s, x :=
      Finset.one_le_prod fun x hx ↦ le_trans (by norm_num) (hs2 x hx)
    rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have hprod_ge2 : 2 ≤ ∏ x ∈ s, x := by
        have hb2 : 2 ≤ b := hs2 b hb
        have h1 : 1 ≤ ∏ x ∈ s.erase b, x :=
          Finset.one_le_prod fun x hx ↦ le_trans (by norm_num) (hs2 x (Finset.mem_of_mem_erase hx))
        rw [← Finset.mul_prod_erase s (fun x ↦ x) hb]
        nlinarith
      have ih' := ih hs2
      nlinarith

/-- **Unconditional bad-support budget (`h1-full-proof-audit.md` §8):**
`∑ p ∈ h1BadPrimes P, log p + (h1BadPrimes P).card ≤ P.constantBound` for every totally real `kBase`
and every `P : Parameters kBase`. -/
theorem sum_log_add_card_h1BadPrimes_le (P : New.Parameters kBase) :
    ∑ p ∈ h1BadPrimes P, Real.log (p : ℝ) + ((h1BadPrimes P).card : ℝ) ≤ P.constantBound := by
  have hterm (p : ℕ) (hp : p.Prime) : Real.log (p : ℝ) + 1 ≤ (p : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 hp.pos : (0 : ℝ) < p)
    linarith
  have hsum_q0 : ∑ p ∈ P.q₀.primeFactors, (Real.log (p : ℝ) + 1) ≤ (P.q₀ : ℝ) := by
    have h1 : ∑ p ∈ P.q₀.primeFactors, (Real.log (p : ℝ) + 1) ≤
        ∑ p ∈ P.q₀.primeFactors, (p : ℝ) :=
      Finset.sum_le_sum fun p hp ↦ hterm p (Nat.prime_of_mem_primeFactors hp)
    have h2 : ∑ p ∈ P.q₀.primeFactors, p ≤ ∏ p ∈ P.q₀.primeFactors, p :=
      sum_le_prod_of_two_le P.q₀.primeFactors fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    have h3 : ∏ p ∈ P.q₀.primeFactors, p ≤ P.q₀ :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne P.q₀)) (Nat.prod_primeFactors_dvd P.q₀)
    have h23 : (∑ p ∈ P.q₀.primeFactors, (p : ℝ)) ≤ (P.q₀ : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast h2.trans h3
    exact h1.trans h23
  have hd_le : Real.log (P.d : ℝ) + 1 ≤ (P.d : ℝ) := hterm P.d P.d_prime
  have h_sum_add : ∑ p ∈ h1BadPrimes P, Real.log (p : ℝ) + ((h1BadPrimes P).card : ℝ) =
      ∑ p ∈ h1BadPrimes P, (Real.log (p : ℝ) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h_ins : ∑ p ∈ h1BadPrimes P, (Real.log (p : ℝ) + 1) ≤
      (Real.log (P.d : ℝ) + 1) + ∑ p ∈ P.q₀.primeFactors, (Real.log (p : ℝ) + 1) := by
    unfold h1BadPrimes
    by_cases hd : P.d ∈ P.q₀.primeFactors
    · rw [Finset.insert_eq_of_mem hd]
      have : 0 ≤ Real.log (P.d : ℝ) + 1 := by
        have := Real.log_nonneg (mod_cast P.d_prime.one_le : (1 : ℝ) ≤ P.d); linarith
      linarith
    · rw [Finset.sum_insert hd]
  have h_cb : (P.q₀ : ℝ) + (P.d : ℝ) ≤ P.constantBound := by
    have h1 := P.baseAndCyclotomic_le_constantBound
    have h_sum_nn : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
        |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [(Module.finrank ℚ kBase).cast_nonneg (α := ℝ),
      (NumberField.discr kBase).natAbs.cast_nonneg (α := ℝ),
      (New.minkowskiNormBound kBase).cast_nonneg (α := ℝ),
      New.gainScalarConst_nonneg kBase]
  linarith

/-- **Unconditional discharge of `C/END-27` (bad-prime support within `P.constantBound`):**
`S := P.q₀.primeFactors` and `P_aux := P.d` satisfy every support/primality/budget requirement of
`ERH.main_of_thetaModel_cubicalSections`'s `hH1_charts` unconditionally for every totally real
number field `kBase` and every `P : New.Parameters kBase`. -/
theorem exists_h1BadSupport (P : New.Parameters kBase) :
    (∀ q ∈ P.q₀.primeFactors, q.Prime) ∧
    2 ∈ P.q₀.primeFactors ∧
    P.d.Prime ∧
    P.d ∉ P.q₀.primeFactors ∧
    ∑ p ∈ insert P.d P.q₀.primeFactors, Real.log (p : ℝ) +
      ((insert P.d P.q₀.primeFactors).card : ℝ) ≤ P.constantBound :=
  ⟨fun _ hq ↦ Nat.prime_of_mem_primeFactors hq,
   Nat.mem_primeFactors.2 ⟨Nat.prime_two, P.two_dvd_q₀, NeZero.ne P.q₀⟩,
   P.d_prime,
   d_notMem_q₀_primeFactors P,
   by simpa only [h1BadPrimes] using sum_log_add_card_h1BadPrimes_le P⟩

/-- **No heavy-to-heavy exits at any prime `p ∈ h1BadPrimes P` (`h1-full-proof-audit.md` §7,
eq. (14)):** for every `p ∈ h1BadPrimes P` (including `p = 2`, `p ∣ discr kBase`, `p ∣ P.q₀`, and
`p = P.d`), every `e ≥ 1`, every `f : ℕ`, and every heavy place `σ ∈ D.bPlaces`,
`D.partnerWeightAtDeg f (p ^ e) σ = D.offWeight`. -/
theorem partnerWeightAtDeg_eq_offWeight_of_mem_h1BadPrimes (D : New.Data P)
    {p : ℕ} (hp : p ∈ h1BadPrimes P) {e : ℕ} (he : 0 < e) (f : ℕ)
    {σ : D.Φ} (hσ : σ ∈ D.bPlaces) :
    D.partnerWeightAtDeg f (p ^ e) σ = D.offWeight := by
  unfold New.Data.partnerWeightAtDeg
  rw [ite_eq_right]
  rintro ⟨_, _, τ, hτ, hcoord⟩
  rcases Finset.mem_insert.1 hp with rfl | hp'
  · -- Case `p = P.d`: reduce `coord τ = -(P.d ^ e) * coord σ` modulo `P.q₀`.
    have hdvd : P.q₀ ∣ D.q₁ := P.q₀.dvd_mul_right (New.towerDeg D.towerExp)
    have hmap := congrArg (ZMod.castHom hdvd (ZMod P.q₀)) hcoord
    have h_cast_unit (u : D.Φ) (hu : u ∈ D.bPlaces) :
        ZMod.castHom hdvd (ZMod P.q₀) (P.placeCoord D.towerExp u : ZMod D.q₁) = (-1 : ZMod P.q₀) := by
      have hcl := D.placeClass_of_mem_bPlaces u hu
      have hval := congrArg (Units.val : (ZMod P.q₀)ˣ → ZMod P.q₀) hcl
      simpa [New.Parameters.placeClass, ZMod.unitsMap_val] using hval
    rw [h_cast_unit τ hτ, map_mul, map_neg, map_natCast, h_cast_unit σ hσ, Nat.cast_pow] at hmap
    have hpow : (P.d : ZMod P.q₀) ^ e = -1 := by
      have : (-1 : ZMod P.q₀) = (P.d : ZMod P.q₀) ^ e := by
        simpa [neg_mul, mul_neg, neg_neg, mul_one] using hmap
      exact this.symm
    exact P.d_pow_ne_neg_one e hpow
  · -- Case `p ∣ P.q₀`: `p ∣ D.q₁`, so `p ^ e` is not a unit in `ZMod D.q₁`, contradicting `coord τ`.
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp'
    have hp_q₀ : p ∣ P.q₀ := Nat.dvd_of_mem_primeFactors hp'
    have hp_q₁ : p ∣ D.q₁ := hp_q₀.trans (P.q₀.dvd_mul_right (New.towerDeg D.towerExp))
    have hu_τ : IsUnit ((P.placeCoord D.towerExp τ : ZMod D.q₁)) :=
      (P.placeCoord D.towerExp τ).isUnit
    rw [hcoord] at hu_τ
    have hu_pe : IsUnit ((p ^ e : ℕ) : ZMod D.q₁) := by
      have h1 : IsUnit (-((p ^ e : ℕ) : ZMod D.q₁)) := isUnit_of_mul_isUnit_left hu_τ
      exact (IsUnit.neg_iff _).1 h1
    rw [Nat.cast_pow] at hu_pe
    have hu_p : IsUnit (p : ZMod D.q₁) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      rw [pow_succ'] at hu_pe
      exact isUnit_of_mul_isUnit_left hu_pe
    have hcop : p.Coprime D.q₁ := (ZMod.isUnit_iff_coprime p D.q₁).1 hu_p
    exact hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_q₁)

end BadPrimes

/-! ## §2. Exit-sum & exit-rate identities for `P.exitFraction` -/

section ExitRates

/-- The exact all-prime exit rate `G_ς(p, w) := ∑_{e ≥ 1} P.exitFractionAt p e ς w / p ^ e`
(`h1-full-proof-audit.md` §3 eq. (2), `G_s = 1/(p - 1) - ρ_s`). -/
def exitRateAt (P : New.Parameters kBase) (p : ℕ) (ς : InfinitePlace kBase)
    (w : New.FinPlace (NumberField.maximalRealSubfield (New.galoisClosureC P.F))) : ℝ :=
  ∑' e : ℕ, P.exitFractionAt p e ς w / (p : ℝ) ^ e

/-- The base-place exit rate `G_base(p, w) := exitRateAt P p P.basePlace w`. -/
def baseExitRate (P : New.Parameters kBase) (p : ℕ)
    (w : New.FinPlace (NumberField.maximalRealSubfield (New.galoisClosureC P.F))) : ℝ :=
  exitRateAt P p P.basePlace w

lemma summable_exitFractionAt_div_pow (P : New.Parameters kBase) {p : ℕ} [hp : Fact p.Prime]
    (ς : InfinitePlace kBase)
    (w : New.FinPlace (NumberField.maximalRealSubfield (New.galoisClosureC P.F))) :
    Summable fun e : ℕ ↦ P.exitFractionAt p e ς w / (p : ℝ) ^ e := by
  have hgeom : Summable fun e : ℕ ↦ ((p : ℝ)⁻¹) ^ e :=
    summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
  refine hgeom.of_nonneg_of_le (fun e ↦ div_nonneg (P.exitFractionAt_nonneg p e ς w) (by positivity))
    fun e ↦ ?_
  rw [inv_pow, ← one_div]
  exact div_le_div_of_nonneg_right (P.exitFractionAt_le_one p e ς w) (by positivity)

lemma exitRateAt_nonneg (P : New.Parameters kBase) (p : ℕ) (ς : InfinitePlace kBase)
    (w : New.FinPlace (NumberField.maximalRealSubfield (New.galoisClosureC P.F))) :
    0 ≤ exitRateAt P p ς w :=
  tsum_nonneg fun e ↦ div_nonneg (P.exitFractionAt_nonneg p e ς w) (by positivity)

lemma tsum_inv_pow_succ {p : ℕ} [hp : Fact p.Prime] :
    (∑' e : ℕ, ((p : ℝ) ^ (e + 1))⁻¹) = 1 / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := mod_cast hp.out.one_lt
  have h0 : (∑' e : ℕ, ((p : ℝ)⁻¹) ^ e) = (1 - (p : ℝ)⁻¹)⁻¹ :=
    tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have hmul : (∑' e : ℕ, ((p : ℝ) ^ (e + 1))⁻¹) = (p : ℝ)⁻¹ * ∑' e : ℕ, ((p : ℝ)⁻¹) ^ e := by
    rw [← tsum_mul_left]
    refine tsum_congr fun e ↦ ?_
    rw [pow_succ', mul_inv, inv_pow]
  rw [hmul, h0]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1']

lemma exitRateAt_le_inv_sub_one (P : New.Parameters kBase) {p : ℕ} [hp : Fact p.Prime]
    (ς : InfinitePlace kBase)
    (w : New.FinPlace (NumberField.maximalRealSubfield (New.galoisClosureC P.F))) :
    exitRateAt P p ς w ≤ 1 / ((p : ℝ) - 1) := by
  have hsum := summable_exitFractionAt_div_pow P (p := p) ς w
  have hgeom : Summable fun e : ℕ ↦ ((p : ℝ) ^ (e + 1))⁻¹ := by
    have h0 : Summable fun e : ℕ ↦ ((p : ℝ)⁻¹) ^ e :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
    simpa only [pow_succ', mul_inv, inv_pow] using h0.mul_left ((p : ℝ)⁻¹)
  rw [exitRateAt, hsum.tsum_eq_zero_add, P.exitFractionAt_zero, zero_div, zero_add,
    ← tsum_inv_pow_succ (p := p)]
  refine (hsum.comp_injective (add_left_injective 1)).tsum_le_tsum (fun e ↦ ?_) hgeom
  rw [← one_div]
  exact div_le_div_of_nonneg_right (P.exitFractionAt_le_one p (e + 1) ς w) (by positivity)

lemma exitRateAt_le_inv_mul_sub_one_of_first_eq_zero (P : New.Parameters kBase) {p : ℕ}
    [hp : Fact p.Prime] (ς : InfinitePlace kBase)
    (w : New.FinPlace (NumberField.maximalRealSubfield (New.galoisClosureC P.F)))
    (h1 : P.exitFractionAt p 1 ς w = 0) :
    exitRateAt P p ς w ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hsum := summable_exitFractionAt_div_pow P (p := p) ς w
  have hgeom : Summable fun e : ℕ ↦ ((p : ℝ) ^ (e + 2))⁻¹ := by
    have h0 : Summable fun e : ℕ ↦ ((p : ℝ)⁻¹) ^ e :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
    simpa only [pow_add, mul_inv, inv_pow] using h0.mul_right (((p : ℝ) ^ 2)⁻¹)
  have hsum1 : Summable fun e : ℕ ↦ P.exitFractionAt p (e + 1) ς w / (p : ℝ) ^ (e + 1) :=
    hsum.comp_injective (add_left_injective 1)
  rw [exitRateAt, hsum.tsum_eq_zero_add, P.exitFractionAt_zero, zero_div, zero_add]
  rw [hsum1.tsum_eq_zero_add]
  simp only [zero_add, h1, zero_div]
  have hsum2 : (∑' e : ℕ, ((p : ℝ) ^ (e + 2))⁻¹) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hmul : (∑' e : ℕ, ((p : ℝ) ^ (e + 2))⁻¹) =
        (p : ℝ)⁻¹ * ∑' e : ℕ, ((p : ℝ) ^ (e + 1))⁻¹ := by
      rw [← tsum_mul_left]
      refine tsum_congr fun e ↦ ?_
      rw [show e + 2 = (e + 1) + 1 by omega, pow_succ', mul_inv]
    rw [hmul, tsum_inv_pow_succ (p := p)]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (p : ℝ) := mod_cast hp.out.one_lt
      linarith
    field_simp [hp_ne, hp1_ne]
  rw [← hsum2]
  refine ((hsum.comp_injective (add_left_injective 1)).comp_injective
    (add_left_injective 1)).tsum_le_tsum (fun e ↦ ?_) hgeom
  rw [← one_div]
  exact div_le_div_of_nonneg_right (P.exitFractionAt_le_one p (e + 1 + 1) ς w) (by positivity)

/-- For `e` with `D.a < p ^ e`, every clipped exit term at `p ^ e` vanishes. -/
private lemma posPart_weight_div_pow_sub_partnerWeightAtDeg_eq_zero (D : New.Data P) {p : ℕ}
    [hp : Fact p.Prime] {f e : ℕ} (hgt : D.a < p ^ e) (σ : D.Φ) :
    ((D.weight σ : ℝ) / (p : ℝ) ^ e - (D.partnerWeightAtDeg f (p ^ e) σ : ℝ))⁺ = 0 := by
  rw [posPart_eq_zero]
  have h_w_le : (D.weight σ : ℝ) ≤ (D.a : ℝ) := by
    have h1 : (D.weight σ : ℝ) ≤ D.b := D.weight_le_b σ
    have h2 : D.b ≤ D.a := by
      rw [D.cast_a]
      have hx : (1 : ℝ) ≤ D.x := D.le_of_hasLogBound
      have hb : 0 ≤ D.b := (Real.exp_pos D.logB).le
      nlinarith
    exact h1.trans h2
  have h_pe_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 hp.out.pos) e
  have h_div_lt : (D.weight σ : ℝ) / (p : ℝ) ^ e < 1 := by
    rw [div_lt_one h_pe_pos]
    exact h_w_le.trans_lt (mod_cast hgt)
  have h_off_ge1 : (1 : ℝ) ≤ (D.offWeight : ℝ) := by
    have h1 : (1 : ℝ) ≤ D.a / D.x₁ := D.le_of_hasLogBound
    have hoff_eq : (D.offWeight : ℝ) = D.a / D.x₁ := by
      rw [New.Data.offWeight]
      have hdvd : D.natX₁ ∣ D.a := by
        rw [New.Data.a]
        exact dvd_mul_of_dvd_right ((dvd_mul_left D.natX₁ _).trans D.dvd_natB) D.natX
      rw [Nat.cast_div hdvd (Nat.cast_ne_zero.2 (by
        have : (0 : ℝ) < D.natX₁ := by rw [← D.exp_logX₁]; exact Real.exp_pos _
        exact_mod_cast this.ne')), D.cast_a, ← D.exp_logX₁]
    linarith
  have h_ptn_ge : (1 : ℝ) ≤ (D.partnerWeightAtDeg f (p ^ e) σ : ℝ) := by
    unfold New.Data.partnerWeightAtDeg
    split_ifs
    · have : (1 : ℝ) ≤ D.b := D.le_of_hasLogBound
      rwa [D.cast_natB]
    · exact h_off_ge1
  linarith

/-- **Exact infinite-series expansion of `D.exitSum P.exitFraction` at every reading `ι`:**
valid at EVERY prime `p = (ι.prime : ℕ)` (including `p = 2`, `p ∣ discr kBase`, `p ∣ P.q₀`, and
`p = P.d`). -/
theorem exitSum_exitFraction_eq_sum_tsum (D : New.Data P) (ι : New.PrimePadicIso) :
    let p : ℕ := ι.prime
    let incl := IsScalarTower.toAlgHom ℚ
      (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F)
    let w := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F))
    let f := (New.FinPlace.comap (P.toMaxReal P.basePlace) w).asIdeal.inertiaDeg ℤ
    D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) =
      ∑ σ : D.Φ, ∑' e : ℕ, P.exitFraction p e w *
        ((D.weight σ : ℝ) / (p : ℝ) ^ e - (D.partnerWeightAtDeg f (p ^ e) σ : ℝ))⁺ := by
  intro p incl w f
  have : Fact p.Prime := ⟨ι.prime.prop⟩
  have hp_mem_w : (p : 𝓞 (NumberField.maximalRealSubfield (New.galoisClosureC P.F))) ∈ w.asIdeal := by
    rw [New.FinPlace.mem_comap, New.PrimePadicIso.placeBelow]
    exact New.natCast_mem_placeOfEmb _
  have h_fin_eq (σ : D.Φ) :
      ∑ ν ∈ Finset.Icc 1 D.a, D.exitTerm P.exitFraction w ν σ =
        ∑' e : ℕ, P.exitFraction p e w *
          ((D.weight σ : ℝ) / (p : ℝ) ^ e - (D.partnerWeightAtDeg f (p ^ e) σ : ℝ))⁺ := by
    have hp_pr : p.Prime := ι.prime.prop
    have hw_mem : w ∈ New.finPlacesAbove (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) p :=
      (New.mem_finPlacesAbove_iff hp_pr).2 hp_mem_w
    let S_n : Finset ℕ := (Finset.Icc 1 D.a).filter fun e ↦ p ^ e ≤ D.a
    have h_tsum_fin :
        (∑' e : ℕ, P.exitFraction p e w *
          ((D.weight σ : ℝ) / (p : ℝ) ^ e - (D.partnerWeightAtDeg f (p ^ e) σ : ℝ))⁺) =
        ∑ e ∈ S_n, P.exitFraction p e w *
          ((D.weight σ : ℝ) / (p : ℝ) ^ e - (D.partnerWeightAtDeg f (p ^ e) σ : ℝ))⁺ := by
      refine tsum_eq_sum fun e he ↦ ?_
      by_cases he0 : e = 0
      · subst he0; simp [New.Parameters.exitFraction, P.exitFractionAt_zero]
      · have hgt : D.a < p ^ e := by
          by_contra hle
          push Not at hle
          have he_le_a : e ≤ D.a := (Nat.lt_pow_self hp_pr.one_lt).le.trans hle
          exact he (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, he_le_a⟩, hle⟩)
        rw [posPart_weight_div_pow_sub_partnerWeightAtDeg_eq_zero D hgt σ, mul_zero]
    rw [h_tsum_fin]
    have h_inj : Set.InjOn (fun e : ℕ ↦ p ^ e) (S_n : Set ℕ) := fun a _ b _ hab ↦
      Nat.pow_right_injective hp_pr.one_lt hab
    have h_img_sub : S_n.image (fun e ↦ p ^ e) ⊆ Finset.Icc 1 D.a := by
      intro ν hν
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hν
      exact Finset.mem_Icc.2 ⟨pow_pos hp_pr.pos e, (Finset.mem_filter.1 he).2⟩
    have h_lhs_sub : ∑ ν ∈ Finset.Icc 1 D.a, D.exitTerm P.exitFraction w ν σ =
        ∑ ν ∈ S_n.image (fun e ↦ p ^ e), D.exitTerm P.exitFraction w ν σ := by
      symm
      refine Finset.sum_subset h_img_sub fun ν hν hnot ↦ ?_
      unfold New.Data.exitTerm
      by_cases hcond : IsPrimePow ν ∧
          (ν.minFac : 𝓞 (NumberField.maximalRealSubfield (New.galoisClosureC P.F))) ∈ w.asIdeal
      · exfalso
        have hq : ν.minFac.Prime := Nat.minFac_prime hcond.1.ne_one
        have hmin_eq : ν.minFac = p :=
          New.eq_of_mem_finPlacesAbove_of_natCast_mem hp_pr hq hw_mem hcond.2
        obtain ⟨q, k, hq_pr, hk_pos, hqk⟩ := hcond.1
        have hq_nat : q.Prime := Nat.prime_iff.2 hq_pr
        have hq_eq : q = p := by
          rw [← hmin_eq, ← hqk]
          have hpow_ne : q ^ k ≠ 1 := (one_lt_pow₀ hq_nat.one_lt hk_pos.ne').ne'
          have h_pr : (q ^ k).minFac.Prime := Nat.minFac_prime hpow_ne
          exact ((Nat.prime_dvd_prime_iff_eq h_pr hq_nat).1
            (h_pr.dvd_of_dvd_pow (Nat.minFac_dvd _))).symm
        subst hq_eq
        have hpk_le : p ^ k ≤ D.a := hqk ▸ (Finset.mem_Icc.1 hν).2
        have hk_le_a : k ≤ D.a := (Nat.lt_pow_self hp_pr.one_lt).le.trans hpk_le
        exact hnot (Finset.mem_image.2 ⟨k, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨hk_pos, hk_le_a⟩, hpk_le⟩, hqk⟩)
      · rw [ite_eq_right hcond, zero_mul]
    rw [h_lhs_sub, Finset.sum_image (fun a ha b hb hab ↦ h_inj ha hb hab)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he1 : 1 ≤ e := (Finset.mem_Icc.1 (Finset.mem_filter.1 he).1).1
    have hpp : IsPrimePow (p ^ e) := hp_pr.isPrimePow.pow (by omega)
    have hmin : (p ^ e).minFac = p := by
      have hpow_ne : p ^ e ≠ 1 := (one_lt_pow₀ hp_pr.one_lt (by omega)).ne'
      have h_pr : (p ^ e).minFac.Prime := Nat.minFac_prime hpow_ne
      exact (Nat.prime_dvd_prime_iff_eq h_pr hp_pr).1 (h_pr.dvd_of_dvd_pow (Nat.minFac_dvd _))
    have hmem_w : ((p ^ e).minFac :
        𝓞 (NumberField.maximalRealSubfield (New.galoisClosureC P.F))) ∈ w.asIdeal := by
      rw [hmin]; exact hp_mem_w
    have hval : padicValNat p (p ^ e) = e := by
      rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow]
    unfold New.Data.exitTerm
    rw [ite_eq_left ⟨hpp, hmem_w⟩, hmin, hval, Nat.cast_pow]
  change ∑ σ : D.Φ, ∑ ν ∈ Finset.Icc 1 D.a, D.exitTerm P.exitFraction w ν σ = _
  exact Finset.sum_congr rfl fun σ _ ↦ h_fin_eq σ

/-- At any unramified prime `p ∉ h1BadPrimes P` with reading `ι`, the native CM-word exit rate
`1 / (p - 1) - ρ τ` coincides with `exitRateAt P p (P.placeRow D.towerExp τ) w` and with
`∑' n, (P.frobExitSet D.towerExp p τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n` for EVERY `τ : D.Φ`. -/
theorem exitRateAt_eq_one_div_sub_radius (D : New.Data P) (ι : New.PrimePadicIso)
    [New.PadicPlace ι.prime] (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (hnot : (ι.prime : ℕ) ∉ h1BadPrimes P) (τ : D.Φ) :
    let p : ℕ := ι.prime
    let incl := IsScalarTower.toAlgHom ℚ
      (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F)
    let w := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F))
    exitRateAt P p (P.placeRow D.towerExp τ) w =
      1 / ((p : ℝ) - 1) -
        (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ) := by
  intro p incl w
  have : Fact p.Prime := ⟨ι.prime.prop⟩
  have hp_pr : p.Prime := ι.prime.prop
  have hcop : p.Coprime (P.q₁ D.towerExp) := coprime_q₁_of_notMem_h1BadPrimes P D.towerExp hp_pr hnot
  have hp_q1 : ¬p ∣ P.q₁ D.towerExp := hp_pr.coprime_iff_not_dvd.1 hcop
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase :=
    not_dvd_discr_kBase_of_notMem_h1BadPrimes P hp_pr hnot
  have hp_d : p ≠ P.d := ne_d_of_notMem_h1BadPrimes P hnot
  have hw_eq : w = New.primeBelow (New.realPlaceGaloisClosureC P.F) (p := p) :=
    New.comap_placeBelow_galoisClosureC_eq_primeBelow P ι hι
  have hS_eq : (ERH.cmFieldWord D.E p).exitTimes ((ERH.cmFieldWord_markEquiv D.E p).symm τ) =
      P.frobExitSet D.towerExp p τ :=
    ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ
  rw [(ERH.cmFieldWord D.E p).one_div_sub_radius_eq_tsum_exitTimes (p := p)]
  unfold exitRateAt
  refine tsum_congr fun e ↦ ?_
  rw [hS_eq]
  rcases eq_or_ne e 0 with rfl | he0
  · simp [P.exitFractionAt_zero]
  · have he_pos : 0 < e := Nat.pos_of_ne_zero he0
    rw [hw_eq, ← P.frobPartnerWeight_eq_exitFractionAt,
      ← P.frobPatternWeight_eq_frobPartnerWeight hp_q1 hp_discr he_pos τ,
      ERH.frobPatternWeight_eq_indicator_of_ne_d P hp_d τ e]
    by_cases hmem : e ∈ P.frobExitSet D.towerExp p τ
    · rw [ite_eq_left hmem, ite_eq_left ⟨hmem, he_pos⟩, one_div, inv_pow]
    · rw [ite_eq_right hmem, ite_eq_right fun h ↦ hmem h.1, zero_div]

/-- At any unramified prime `p ∉ h1BadPrimes P`, `1 / (p - 1) - ρ τ` is the geometric sum over
`P.frobExitSet D.towerExp p τ`. -/
lemma one_div_sub_radius_eq_tsum_frobExitSet (D : New.Data P) {p : ℕ} [hp : Fact p.Prime]
    [New.PadicPlace p] (hnot : p ∉ h1BadPrimes P) (τ : D.Φ) :
    1 / ((p : ℝ) - 1) -
        (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ) =
      ∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n := by
  have hp_q1 : ¬p ∣ P.q₁ D.towerExp :=
    hp.out.coprime_iff_not_dvd.1 (coprime_q₁_of_notMem_h1BadPrimes P D.towerExp hp.out hnot)
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase :=
    not_dvd_discr_kBase_of_notMem_h1BadPrimes P hp.out hnot
  have hp_d : p ≠ P.d := ne_d_of_notMem_h1BadPrimes P hnot
  have hS_eq : (ERH.cmFieldWord D.E p).exitTimes ((ERH.cmFieldWord_markEquiv D.E p).symm τ) =
      P.frobExitSet D.towerExp p τ :=
    ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ
  have hS0 : 0 ∉ P.frobExitSet D.towerExp p τ := fun h0 ↦ by
    rw [← hS_eq] at h0; exact lt_irrefl 0 h0.1
  rw [(ERH.cmFieldWord D.E p).one_div_sub_radius_eq_tsum_exitTimes (p := p)]
  refine tsum_congr fun n ↦ ?_
  rw [hS_eq]
  by_cases hn : n ∈ P.frobExitSet D.towerExp p τ
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hS0 (h0 ▸ hn)
    rw [ite_eq_left ⟨hn, hn_pos⟩, Set.indicator_of_mem hn]
  · rw [ite_eq_right fun h ↦ hn h.1, Set.indicator_of_notMem hn]

/-- **Unconditional first-exit radius identity (`p * ρ_τ + ρ_{partner 1 τ} = 1 / (p - 1)`):**
for any unramified CM word `W`, prime `p`, and mark `m` with `1 ∈ W.exitTimes m`,
`p * W.radius p m + W.radius p (W.partner 1 m) = 1 / (p - 1)`. -/
theorem nativeCMWord_firstExit_radius_add {R : Type} (W : ERH.NativeCMWord R)
    {p : ℕ} [hp : Fact p.Prime] (m : W.Mark) (h1 : 1 ∈ W.exitTimes m) :
    (p : ℝ) * W.radius p m + W.radius p (W.partner 1 m) = 1 / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h_geom : Summable fun j : ℕ ↦ ((p : ℝ)⁻¹) ^ j :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have h_summ_m :
      Summable fun j : ℕ ↦ if 0 < j ∧ W.mark (W.g^[j] m.1) then ((p : ℝ)⁻¹) ^ j else 0 :=
    h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs; exact le_rfl; positivity)
  have h_summ_p :
      Summable fun j : ℕ ↦
        if 0 < j ∧ W.mark (W.g^[j] (W.partner 1 m).1) then ((p : ℝ)⁻¹) ^ j else 0 :=
    h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs; exact le_rfl; positivity)
  have h_p_mul :
      (p : ℝ) * W.radius p m =
        ∑' k : ℕ, if 0 < k ∧ W.mark (W.g^[k] (W.g m.1)) then ((p : ℝ)⁻¹) ^ k else 0 := by
    have h_summ_m1 :
        Summable fun j : ℕ ↦
          if 0 < j + 1 ∧ W.mark (W.g^[j + 1] m.1) then ((p : ℝ)⁻¹) ^ (j + 1) else 0 :=
      h_summ_m.comp_injective (add_left_injective 1)
    rw [ERH.NativeCMWord.radius, h_summ_m.tsum_eq_zero_add]
    simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add]
    rw [h_summ_m1.tsum_eq_zero_add]
    have hm1 : ¬W.mark (W.g m.1) := by simpa using h1.2
    simp only [zero_add, Function.iterate_one, hm1, and_false, ↓reduceIte]
    rw [← tsum_mul_left]
    have h_shift :
        (∑' k : ℕ, if 0 < k ∧ W.mark (W.g^[k] (W.g m.1)) then ((p : ℝ)⁻¹) ^ k else 0) =
        ∑' k : ℕ, if 0 < k + 1 ∧ W.mark (W.g^[k + 1] (W.g m.1)) then ((p : ℝ)⁻¹) ^ (k + 1) else 0 := by
      have h_s : Summable fun k : ℕ ↦
          if 0 < k ∧ W.mark (W.g^[k] (W.g m.1)) then ((p : ℝ)⁻¹) ^ k else 0 :=
        h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs; exact le_rfl; positivity)
      rw [h_s.tsum_eq_zero_add]
      simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add]
    rw [h_shift]
    refine tsum_congr fun k ↦ ?_
    have hiter : W.g^[k + 1 + 1] m.1 = W.g^[k + 1] (W.g m.1) := by
      rw [show k + 1 + 1 = (k + 1) + 1 by omega, Function.iterate_succ_apply]
    rw [hiter]
    by_cases hm : W.mark (W.g^[k + 1] (W.g m.1))
    · rw [ite_eq_left ⟨by omega, hm⟩, ite_eq_left ⟨by omega, hm⟩, pow_succ', ← mul_assoc,
        mul_inv_cancel₀ hp_pos.ne', one_mul]
    · rw [ite_eq_right fun h ↦ hm h.2, ite_eq_right fun h ↦ hm h.2, mul_zero]
  have h_summ_g :
      Summable fun k : ℕ ↦ if 0 < k ∧ W.mark (W.g^[k] (W.g m.1)) then ((p : ℝ)⁻¹) ^ k else 0 :=
    h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs; exact le_rfl; positivity)
  have h_comm (k : ℕ) (r : R) : W.g^[k] (W.c r) = W.c (W.g^[k] r) := by
    induction k generalizing r with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← W.comm.eq, ih]
  rw [h_p_mul, ERH.NativeCMWord.radius, ← h_summ_g.tsum_add h_summ_p]
  have h_combine :
      (∑' k : ℕ, ((if 0 < k ∧ W.mark (W.g^[k] (W.g m.1)) then ((p : ℝ)⁻¹) ^ k else 0) +
        (if 0 < k ∧ W.mark (W.g^[k] (W.partner 1 m).1) then ((p : ℝ)⁻¹) ^ k else 0))) =
      ∑' k : ℕ, if 0 < k then ((p : ℝ)⁻¹) ^ k else 0 := by
    refine tsum_congr fun k ↦ ?_
    rw [W.partner_val_of_mem_exitTimes h1, Function.iterate_one, h_comm, W.cm]
    by_cases hk : 0 < k <;> by_cases hm : W.mark (W.g^[k] (W.g m.1)) <;> simp [hk, hm]
  rw [h_combine]
  have h_spos : Summable fun k : ℕ ↦ if 0 < k then ((p : ℝ)⁻¹) ^ k else 0 :=
    h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs; exact le_rfl; positivity)
  rw [h_spos.tsum_eq_zero_add]
  simp only [lt_self_iff_false, ↓reduceIte, zero_add]
  have h_inv : (∑' k : ℕ, if 0 < k + 1 then ((p : ℝ)⁻¹) ^ (k + 1) else 0) =
      ∑' k : ℕ, ((p : ℝ) ^ (k + 1))⁻¹ := by
    refine tsum_congr fun k ↦ ?_
    rw [ite_eq_left (Nat.succ_pos k), inv_pow]
  rw [h_inv, tsum_inv_pow_succ (p := p)]

/-- **First-exit radius identity on `ERH.cmFieldWord D.E p`:** when `p ∉ h1BadPrimes P` and
`1 ∈ P.frobExitSet D.towerExp p τ`,
`p * ρ τ + ρ (P.partner D.towerExp p 1 τ) = 1 / (p - 1)`. -/
theorem cmFieldWord_firstExit_radius_add (D : New.Data P) {p : ℕ} [hp : Fact p.Prime]
    [New.PadicPlace p] (hnot : p ∉ h1BadPrimes P) {τ : D.Φ}
    (h1 : 1 ∈ P.frobExitSet D.towerExp p τ) :
    let W := ERH.cmFieldWord D.E p
    let eMark := ERH.cmFieldWord_markEquiv D.E p
    (p : ℝ) * W.radius p (eMark.symm τ) + W.radius p (eMark.symm (P.partner D.towerExp p 1 τ)) =
      1 / ((p : ℝ) - 1) := by
  intro W eMark
  have hp_q1 : ¬p ∣ P.q₁ D.towerExp :=
    hp.out.coprime_iff_not_dvd.1 (coprime_q₁_of_notMem_h1BadPrimes P D.towerExp hp.out hnot)
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase :=
    not_dvd_discr_kBase_of_notMem_h1BadPrimes P hp.out hnot
  have hp_d : p ≠ P.d := ne_d_of_notMem_h1BadPrimes P hnot
  have h1W : 1 ∈ W.exitTimes (eMark.symm τ) := by
    rwa [ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ]
  have hptn : eMark.symm (P.partner D.towerExp p 1 τ) = W.partner 1 (eMark.symm τ) := by
    rw [← ERH.cmFieldWord_partner_eq_partner_of_mem_frobExitSet P hp_d τ h1,
      Equiv.symm_apply_apply]
  rw [hptn]
  exact nativeCMWord_firstExit_radius_add W (eMark.symm τ) h1W

/-- Whether `1 ∈ P.frobExitSet D.towerExp p τ` is constant across all heavy places `τ ∈ D.bPlaces`
at any unramified prime `p ∉ h1BadPrimes P`. -/
lemma mem_frobExitSet_one_iff_of_mem_bPlaces (D : New.Data P) {p : ℕ} [hp : Fact p.Prime]
    [New.PadicPlace p] (hnot : p ∉ h1BadPrimes P) {τ₁ τ₂ : D.Φ}
    (hτ₁ : τ₁ ∈ D.bPlaces) (hτ₂ : τ₂ ∈ D.bPlaces) :
    1 ∈ P.frobExitSet D.towerExp p τ₁ ↔ 1 ∈ P.frobExitSet D.towerExp p τ₂ := by
  have hp_q1 : ¬p ∣ P.q₁ D.towerExp :=
    hp.out.coprime_iff_not_dvd.1 (coprime_q₁_of_notMem_h1BadPrimes P D.towerExp hp.out hnot)
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase :=
    not_dvd_discr_kBase_of_notMem_h1BadPrimes P hp.out hnot
  have hp_d : p ≠ P.d := ne_d_of_notMem_h1BadPrimes P hnot
  have h_eq : P.frobPatternWeight D.towerExp p τ₁ 1 = P.frobPatternWeight D.towerExp p τ₂ 1 := by
    rw [P.frobPatternWeight_eq_frobPartnerWeight hp_q1 hp_discr one_pos τ₁,
      P.frobPatternWeight_eq_frobPartnerWeight hp_q1 hp_discr one_pos τ₂,
      D.placeRow_of_mem_bPlaces τ₁ hτ₁, D.placeRow_of_mem_bPlaces τ₂ hτ₂]
  rw [ERH.frobPatternWeight_eq_indicator_of_ne_d P hp_d τ₁ 1,
    ERH.frobPatternWeight_eq_indicator_of_ne_d P hp_d τ₂ 1] at h_eq
  by_cases h1 : 1 ∈ P.frobExitSet D.towerExp p τ₁ <;>
    by_cases h2 : 1 ∈ P.frobExitSet D.towerExp p τ₂ <;> simp_all

end ExitRates

/-! ## §3. Start-restricted Poincaré coupling & arithmetic bounds (Kummer, reserve) -/

section StartRestrictedCoupling

/-- Rescaling the `X`-block by an indicator `1_I` commutes with `Y`-partial derivatives. -/
private lemma pderiv_inr_rescale_mask {Φ R : Type} [Fintype Φ] [DecidableEq Φ] [CommRing R]
    (s : Φ → R) (j : Φ) (F : MvPowerSeries (Φ ⊕ Φ) R) :
    MvPowerSeries.pderiv (Sum.inr j) (F.rescale (Sum.elim s (fun _ ↦ (1 : R)))) =
      (MvPowerSeries.pderiv (Sum.inr j) F).rescale (Sum.elim s (fun _ ↦ (1 : R))) := by
  ext γ
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rescale,
    MvPowerSeries.coeff_pderiv]
  have hprod : (γ + Finsupp.single (Sum.inr j) 1).prod (fun x n ↦ Sum.elim s (fun _ ↦ (1 : R)) x ^ n) =
      γ.prod (fun x n ↦ Sum.elim s (fun _ ↦ (1 : R)) x ^ n) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Finsupp.prod_of_support_subset γ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    cases x with
    | inl i => simp
    | inr i => simp
  rw [hprod]
  ring

/-- `evalYZero` of an `X`-mask rescale equals the `X`-rescale of `evalYZero`. -/
private lemma evalYZero_rescale_mask {Φ R : Type} [Fintype Φ] [DecidableEq Φ] [CommRing R]
    (s : Φ → R) (F : MvPowerSeries (Φ ⊕ Φ) R) :
    evalYZero (F.rescale (Sum.elim s (fun _ ↦ (1 : R)))) = (evalYZero F).rescale s := by
  ext β
  rw [coeff_evalYZero, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rescale, coeff_evalYZero]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fintype.prod_sum_type]
  have hright : ∏ j : Φ, Sum.elim s (fun _ ↦ (1 : R)) (Sum.inr j) ^ (Finsupp.sumElim β 0 (Sum.inr j)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by simp
  rw [hright, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Rescaling commutes with `MvPowerSeries.map`. -/
private lemma map_rescale_mask {Φ R S : Type} [Fintype Φ] [DecidableEq Φ] [CommRing R] [CommRing S]
    (f : R →+* S) (s : Φ → R) (F : MvPowerSeries (Φ ⊕ Φ) R) :
    (F.rescale (Sum.elim s (fun _ ↦ (1 : R)))).map f =
      (F.map f).rescale (Sum.elim (f ∘ s) (fun _ ↦ (1 : S))) := by
  ext γ
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rescale,
    MvPowerSeries.coeff_map, map_mul]
  congr 1
  rw [Finsupp.prod_of_support_subset γ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Finsupp.prod_of_support_subset γ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    map_prod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  cases x <;> simp

/-- **Start-restricted exact Poincaré coefficient theorem (Lemma 5.1 of
`lower-witness-complete-proof-erh-25.md`):**
same exact formula as `norm_coeff_poincare_eq_of_unitCoupling`, requiring `IsLeastDegUnitModMax`
only AFTER setting `X_i = 0` for `i ∉ I` (where `I` contains the supports of all `α j`, `j ∈ V.support`). -/
theorem norm_coeff_poincare_eq_of_unitCoupling_onStarts {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {p : ℕ} [Fact p.Prime]
    {P : MvPowerSeries (Φ ⊕ Φ) ℂ_[p]} {t : Φ → ℂ_[p]} (ht : ∀ i : Φ, t i ≠ 0)
    (hP0 : evalYZero (P.rescale (Sum.elim t t)) = 1)
    {κ₀ : ℂ_[p]} (hκ : 1 < ‖κ₀‖)
    {A : Φ → MvPowerSeries (Φ ⊕ Φ) (New.valRingCp p)}
    (hderiv : ∀ j : Φ,
      MvPowerSeries.pderiv (Sum.inr j) (P.rescale (Sum.elim t t)) =
        κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) * P.rescale (Sum.elim t t)))
    (I : Finset Φ) (V : Φ →₀ ℕ) (α : Φ → Φ →₀ ℕ)
    (hsupp : ∀ j ∈ V.support, ∀ i ∈ (α j).support, i ∈ I)
    (hα : ∀ j ∈ V.support,
      IsLeastDegUnitModMax
        ((evalYZero (A j)).rescale (fun i ↦ if i ∈ I then (1 : New.valRingCp p) else 0)) (α j)) :
    let U : Φ →₀ ℕ := ∑ j ∈ V.support, V j • α j
    ‖MvPowerSeries.coeff (Finsupp.sumElim U V) P‖ =
      ‖κ₀‖ ^ V.degree /
        (‖((∏ j : Φ, (V j).factorial : ℕ) : ℂ_[p])‖ * ∏ i : Φ, ‖t i‖ ^ (U i + V i)) := by
  intro U
  let sO : Φ → New.valRingCp p := fun i ↦ if i ∈ I then 1 else 0
  let sC : Φ → ℂ_[p] := fun i ↦ if i ∈ I then 1 else 0
  have hsC_eq : (algebraMap (New.valRingCp p) ℂ_[p]) ∘ sO = sC := by
    funext i; dsimp [sO, sC]; split_ifs <;> simp
  let K : MvPowerSeries (Φ ⊕ Φ) ℂ_[p] := P.rescale (Sum.elim t t)
  let K' : MvPowerSeries (Φ ⊕ Φ) ℂ_[p] := K.rescale (Sum.elim sC (fun _ ↦ 1))
  let A' : Φ → MvPowerSeries (Φ ⊕ Φ) (New.valRingCp p) :=
    fun j ↦ (A j).rescale (Sum.elim sO (fun _ ↦ 1))
  have hK'0 : evalYZero K' = 1 := by
    rw [evalYZero_rescale_mask, hP0, map_one]
  have hderiv' : ∀ j : Φ,
      MvPowerSeries.pderiv (Sum.inr j) K' =
        κ₀ • ((A' j).map (algebraMap (New.valRingCp p) ℂ_[p]) * K') := fun j ↦ by
    dsimp only [K', A']
    have hC : (MvPowerSeries.rescale (Sum.elim sC fun _ : Φ ↦ (1 : ℂ_[p]))) (MvPowerSeries.C κ₀) =
        MvPowerSeries.C κ₀ := by
      ext γ
      rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C]
      split_ifs with h
      · subst h; simp
      · simp
    rw [pderiv_inr_rescale_mask, hderiv j, map_rescale_mask, hsC_eq,
      MvPowerSeries.smul_eq_C_mul, map_mul, map_mul, hC, ← MvPowerSeries.smul_eq_C_mul]
  have hα' : ∀ j ∈ V.support, IsLeastDegUnitModMax (evalYZero (A' j)) (α j) := fun j hj ↦ by
    dsimp only [A']
    rw [evalYZero_rescale_mask]
    exact hα j hj
  have hK' := norm_coeff_scaledPoincare_eq_of_unitCoupling hK'0 hκ hderiv' V α hα'
  dsimp only at hK'
  have hU_supp : ∀ i : Φ, i ∉ I → U i = 0 := by
    intro i hi
    have hsum : ∀ s : Finset Φ, (∑ j ∈ s, V j • α j) i = ∑ j ∈ s, V j * (α j) i := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    change (∑ j ∈ V.support, V j • α j) i = 0
    rw [hsum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have : (α j) i = 0 := by
      by_contra hne
      exact hi (hsupp j hj i (Finsupp.mem_support_iff.2 hne))
    simp [this]
  have hcoeff_K' : MvPowerSeries.coeff (Finsupp.sumElim U V) K' =
      MvPowerSeries.coeff (Finsupp.sumElim U V) K := by
    dsimp only [K']
    rw [MvPowerSeries.coeff_rescale]
    have h1 : (Finsupp.sumElim U V).prod (fun x n ↦ Sum.elim sC (fun _ ↦ (1 : ℂ_[p])) x ^ n) = 1 := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fintype.prod_sum_type]
      have hL : ∏ i : Φ, sC i ^ U i = 1 := Finset.prod_eq_one fun i _ ↦ by
        by_cases hi : i ∈ I
        · simp [sC, hi]
        · rw [hU_supp i hi, pow_zero]
      have hR : ∏ j : Φ, (1 : ℂ_[p]) ^ V j = 1 := Finset.prod_eq_one fun _ _ ↦ one_pow _
      simpa using congrArg₂ (· * ·) hL hR
    rw [h1, one_mul]
  rw [hcoeff_K'] at hK'
  have hresc :
      MvPowerSeries.coeff (Finsupp.sumElim U V) K =
        (∏ i : Φ, t i ^ (U i + V i)) * MvPowerSeries.coeff (Finsupp.sumElim U V) P := by
    dsimp only [K]
    rw [MvPowerSeries.coeff_rescale]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Finsupp.sumElim, pow_add]
  rw [hresc, norm_mul, norm_prod] at hK'
  simp_rw [norm_pow] at hK'
  have ht_pos : 0 < ∏ i : Φ, ‖t i‖ ^ (U i + V i) :=
    Finset.prod_pos fun i _ ↦ pow_pos (norm_pos_iff.2 (ht i)) _
  have hfact_pos : 0 < ‖((∏ j : Φ, (V j).factorial : ℕ) : ℂ_[p])‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _).ne')
  rw [eq_div_iff_mul_eq (mul_ne_zero hfact_pos.ne' ht_pos.ne')]
  have hK'' := (eq_div_iff hfact_pos.ne').1 hK'
  linarith [show ‖MvPowerSeries.coeff (Finsupp.sumElim U V) P‖ *
      (‖((∏ j : Φ, (V j).factorial : ℕ) : ℂ_[p])‖ * ∏ i : Φ, ‖t i‖ ^ (U i + V i)) =
      (∏ i : Φ, ‖t i‖ ^ (U i + V i)) * ‖MvPowerSeries.coeff (Finsupp.sumElim U V) P‖ *
      ‖((∏ j : Φ, (V j).factorial : ℕ) : ℂ_[p])‖ by ring]

/-- Start-restricted version of `exists_mem_powerOneMarginalImage_ge_of_coupling_add_rest`. -/
theorem exists_mem_powerOneMarginalImage_ge_of_coupling_add_rest_onStarts {D : New.Data P}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (hp3 : 3 ≤ p)
    (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    {Ψ₁ Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]}
    (hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁) (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂)
    {c₁ c₂ b : Fin 5 → ℂ_[p]} (hc₁ : ∀ r : Fin 5, ‖c₁ r‖ ≤ 1) (hc₂ : ∀ r : Fin 5, ‖c₂ r‖ ≤ 1)
    (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    {t : D.Φ → ℂ_[p]} {ρ : D.Φ → ℝ} (ht_norm : ∀ i : D.Φ, ‖t i‖ = (p : ℝ) ^ (-ρ i))
    {κ₀ : ℂ_[p]} (hκ_norm : ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    {A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp p)}
    (hP0 :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1)
    (hderiv :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      ∀ j : D.Φ,
        MvPowerSeries.pderiv (Sum.inr j) ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) *
            (Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))
    (l : D.Φ → ℕ) (I : Finset D.Φ) (V l₂ : D.Φ →₀ ℕ) (α : D.Φ → D.Φ →₀ ℕ)
    (hsupp : ∀ j ∈ V.support, ∀ i ∈ (α j).support, i ∈ I)
    (hα : ∀ j ∈ V.support,
      IsLeastDegUnitModMax
        ((evalYZero (A j)).rescale (fun i ↦ if i ∈ I then (1 : New.valRingCp p) else 0)) (α j))
    (hl_split : ∀ τ : D.Φ, (∑ j ∈ V.support, V j • α j) τ + V τ + l₂ τ = l τ)
    {e₂ : ℝ}
    (hrest :
      let diagSubst : D.Φ × Fin 5 → MvPowerSeries D.Φ ℂ_[p] :=
        fun y ↦ b y.2 • MvPowerSeries.X y.1
      (p : ℝ) ^ (-e₂) ≤ ‖MvPowerSeries.coeff l₂ (Ψ₂.subst diagSubst)‖) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[p]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      (p : ℝ) ^ (-(∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
          (1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ) -
          ∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ) + e₂)) ≤ ‖v α'‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.out.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := mod_cast hp.out.one_lt
  have hp3_r : (3 : ℝ) ≤ (p : ℝ) := mod_cast hp3
  have hκ_gt1 : 1 < ‖κ₀‖ := by
    rw [hκ_norm]
    refine Real.one_lt_rpow hp_gt1 ?_
    have hp1_gt1 : (1 : ℝ) < (p : ℝ) - 1 := by linarith
    have : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).2 hp1_gt1
    linarith
  have ht_ne : ∀ i : D.Φ, t i ≠ 0 := fun i ↦
    norm_pos_iff.1 (by rw [ht_norm i]; exact Real.rpow_pos_of_pos hp_pos _)
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_fivePlusFive TM l
    (∑ j ∈ V.support, V j • α j) V l₂ hl_split hΨ₁ hΨ₂ hc₁ hc₂ hb
  have hP := norm_coeff_poincare_eq_of_unitCoupling_onStarts ht_ne hP0 hκ_gt1 hderiv I V α hsupp hα
  dsimp only at hP hrest hge
  have h_t : ∏ i : D.Φ, ‖t i‖ ^ ((∑ j ∈ V.support, V j • α j) i + V i) =
      (p : ℝ) ^ (-∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp_pos]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ht_norm i, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have h_κ : ‖κ₀‖ ^ V.degree = (p : ℝ) ^ ((1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ)) := by
    rw [hκ_norm, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
  rw [hU0, one_pow, one_mul, hP, h_t, h_κ, norm_natCast_prod_factorial,
    norm_natCast_prod_factorial] at hge
  refine ⟨v, α', hv, le_trans ?_ hge⟩
  have h_main : (p : ℝ) ^ (-(∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
        ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
        (1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ) -
        ∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ) + e₂)) =
      (p : ℝ) ^ (-∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ)) *
        ((p : ℝ) ^ ((1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ)) /
          ((p : ℝ) ^ (-∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ)) *
            (p : ℝ) ^ (-∑ i : D.Φ,
              ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ)))) *
        (p : ℝ) ^ (-e₂) := by
    simp only [← Real.rpow_add hp_pos, ← Real.rpow_sub hp_pos]
    congr 1; ring
  rw [h_main]
  exact mul_le_mul_of_nonneg_left hrest (by positivity)

/-- Start-restricted version of `exists_mem_powerOneMarginalImage_ge_of_exitRates`. -/
theorem exists_mem_powerOneMarginalImage_ge_of_exitRates_onStarts {D : New.Data P}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (hp3 : 3 ≤ p)
    (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    {Ψ₁ Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]}
    (hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁) (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂)
    {c₁ c₂ b : Fin 5 → ℂ_[p]} (hc₁ : ∀ r : Fin 5, ‖c₁ r‖ ≤ 1) (hc₂ : ∀ r : Fin 5, ‖c₂ r‖ ≤ 1)
    (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    {t : D.Φ → ℂ_[p]} {ρ : D.Φ → ℝ} (ht_norm : ∀ i : D.Φ, ‖t i‖ = (p : ℝ) ^ (-ρ i))
    {κ₀ : ℂ_[p]} (hκ_norm : ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    {A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp p)}
    (hP0 :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1)
    (hderiv :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      ∀ j : D.Φ,
        MvPowerSeries.pderiv (Sum.inr j) ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) *
            (Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))
    {a : D.Φ → ℂ_[p]} {G : D.Φ → ℝ} (ha_norm : ∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^ (-G τ))
    (hGρ : ∀ τ : D.Φ, G τ = 1 / ((p : ℝ) - 1) - ρ τ)
    (hchar :
      let diagSubst : D.Φ × Fin 5 → MvPowerSeries D.Φ ℂ_[p] :=
        fun y ↦ b y.2 • MvPowerSeries.X y.1
      ∀ l₂ : D.Φ →₀ ℕ, MvPowerSeries.coeff l₂ (Ψ₂.subst diagSubst) =
        (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]))
    (l : D.Φ → ℕ) (I : Finset D.Φ) (V l₂ : D.Φ →₀ ℕ) (α : D.Φ → D.Φ →₀ ℕ)
    (hsupp : ∀ j ∈ V.support, ∀ i ∈ (α j).support, i ∈ I)
    (hα : ∀ j ∈ V.support,
      IsLeastDegUnitModMax
        ((evalYZero (A j)).rescale (fun i ↦ if i ∈ I then (1 : New.valRingCp p) else 0)) (α j))
    (hl_split : ∀ τ : D.Φ, (∑ j ∈ V.support, V j • α j) τ + V τ + l₂ τ = l τ) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[p]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      (p : ℝ) ^ (-(∑ τ : D.Φ, G τ * (l τ : ℝ) +
          ∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (l₂ τ).factorial : ℝ) -
          ∑ τ : D.Φ, (V τ : ℝ) -
          (∑ i : D.Φ, ((∑ j ∈ V.support, V j • α j) i : ℝ)) / ((p : ℝ) - 1))) ≤ ‖v α'‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.out.pos
  have hC := hchar l₂
  have h_a : ∏ τ : D.Φ, ‖a τ‖ ^ l₂ τ = (p : ℝ) ^ (-∑ τ : D.Φ, G τ * (l₂ τ : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp_pos]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [ha_norm τ, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have hrest : (p : ℝ) ^ (-(∑ τ : D.Φ, G τ * (l₂ τ : ℝ) -
        ∑ τ : D.Φ, (padicValNat p (l₂ τ).factorial : ℝ))) ≤
      ‖MvPowerSeries.coeff l₂
        (Ψ₂.subst fun y : D.Φ × Fin 5 ↦ b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖ := by
    rw [hC, norm_div, norm_prod]
    simp_rw [norm_pow]
    rw [h_a, norm_natCast_prod_factorial, ← Real.rpow_sub hp_pos]
    exact le_of_eq (by congr 1; ring)
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_coupling_add_rest_onStarts hp3 TM
    hU0 hΨ₁ hΨ₂ hc₁ hc₂ hb ht_norm hκ_norm hP0 hderiv l I V l₂ α hsupp hα hl_split hrest
  refine ⟨v, α', hv, le_trans (le_of_eq ?_) hge⟩
  congr 2
  have h_deg : (V.degree : ℝ) = ∑ τ : D.Φ, (V τ : ℝ) := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  have h_l (τ : D.Φ) : (l τ : ℝ) =
      ((∑ j ∈ V.support, V j • α j) τ : ℝ) + (V τ : ℝ) + (l₂ τ : ℝ) := by
    rw [← hl_split τ]; push_cast; ring
  have h_ρ : ∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ) =
      (∑ i : D.Φ, ((∑ j ∈ V.support, V j • α j) i : ℝ) + ∑ i : D.Φ, (V i : ℝ)) /
          ((p : ℝ) - 1) -
        (∑ i : D.Φ, G i * ((∑ j ∈ V.support, V j • α j) i : ℝ) + ∑ i : D.Φ, G i * (V i : ℝ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hGρ i]; push_cast; ring
  have h_G : ∑ τ : D.Φ, G τ * (l τ : ℝ) =
      ∑ i : D.Φ, G i * ((∑ j ∈ V.support, V j • α j) i : ℝ) + ∑ i : D.Φ, G i * (V i : ℝ) +
        ∑ τ : D.Φ, G τ * (l₂ τ : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [h_l τ]; ring
  rw [h_deg, h_ρ, h_G]; ring

/-- Start-restricted version of `exists_mem_powerOneMarginalImage_ge_of_coupling_add_lowestTerm`. -/
theorem exists_mem_powerOneMarginalImage_ge_of_coupling_add_lowestTerm_onStarts {D : New.Data P}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (hp3 : 3 ≤ p)
    (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1)
    {Ψ₁ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]} (hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁)
    {c₁ c₂ : Fin 5 → ℂ_[p]} (hc₁ : ∀ r : Fin 5, ‖c₁ r‖ ≤ 1) (hc₂ : ∀ r : Fin 5, ‖c₂ r‖ ≤ 1)
    {t : D.Φ → ℂ_[p]} {ρ : D.Φ → ℝ} (ht_norm : ∀ i : D.Φ, ‖t i‖ = (p : ℝ) ^ (-ρ i))
    {κ₀ : ℂ_[p]} (hκ_norm : ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    {A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp p)}
    (hP0 :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1)
    (hderiv :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      ∀ j : D.Φ,
        MvPowerSeries.pderiv (Sum.inr j) ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) *
            (Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))
    (l : D.Φ → ℕ) (I : Finset D.Φ) (V l₂ : D.Φ →₀ ℕ) (α : D.Φ → D.Φ →₀ ℕ)
    (hsupp : ∀ j ∈ V.support, ∀ i ∈ (α j).support, i ∈ I)
    (hα : ∀ j ∈ V.support,
      IsLeastDegUnitModMax
        ((evalYZero (A j)).rescale (fun i ↦ if i ∈ I then (1 : New.valRingCp p) else 0)) (α j))
    (hl_split : ∀ τ : D.Φ, (∑ j ∈ V.support, V j • α j) τ + V τ + l₂ τ = l τ) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[p]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      (p : ℝ) ^ (-(∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
          (1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ) -
          ∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ))) ≤ ‖v α'‖ := by
  obtain ⟨Ψ₂, hΨ₂, h_one⟩ := exists_fiveCopyFormalElem_lowestTerm TM hU0 hX_int hX_det l₂
  have hrest : (p : ℝ) ^ (-(0 : ℝ)) ≤ ‖MvPowerSeries.coeff l₂ (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
      (1 : ℂ_[p]) • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖ := by
    rw [neg_zero, Real.rpow_zero, h_one]
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_coupling_add_rest_onStarts hp3 TM
    hU0 hΨ₁ hΨ₂ hc₁ hc₂ (b := fun _ ↦ 1) (fun _ ↦ norm_one.le) ht_norm hκ_norm hP0 hderiv l I V l₂
    α hsupp hα hl_split hrest
  exact ⟨v, α', hv, le_trans (le_of_eq (by rw [add_zero])) hge⟩

/-- **Kummer bound on factorial valuation difference:** for any prime `p` and `a, b : ℕ`,
`v_p((a + b)!) - v_p(a!) - v_p(b!) ≤ Nat.log p (a + b)`. -/
lemma padicValNat_factorial_add_sub_le_log {p : ℕ} [hp : Fact p.Prime] (a b : ℕ) :
    padicValNat p (a + b).factorial - padicValNat p a.factorial - padicValNat p b.factorial ≤
      Nat.log p (a + b) := by
  have hlt : Nat.log p (a + b) < Nat.log p (a + b) + 1 := Nat.lt_succ_self _
  have hlt_a : Nat.log p a < Nat.log p (a + b) + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_add_right a b))
  have hlt_b : Nat.log p b < Nat.log p (a + b) + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_add_left b a))
  simp only [Nat.padicValNat_def]
  rw [multiplicity_factorial hlt, multiplicity_factorial hlt_a,
    multiplicity_factorial hlt_b]
  have h_le_sum :
      ∑ i ∈ Finset.Ico 1 (Nat.log p (a + b) + 1), (a + b) / p ^ i ≤
        ∑ i ∈ Finset.Ico 1 (Nat.log p (a + b) + 1), (a / p ^ i + b / p ^ i + 1) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd : 0 < p ^ i := pow_pos hp.out.pos i
    have h1 := Nat.add_div hd (a := a) (b := b)
    split_ifs at h1 <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    smul_eq_mul, mul_one, Nat.add_sub_cancel] at h_le_sum
  omega

/-- **No-carry factorial identity for `q * p ^ e + r` with `r < p ^ e`:**
`v_p((q * p ^ e + r)!) = v_p((q * p ^ e)!) + v_p(r!)`. -/
lemma padicValNat_factorial_mul_pow_add_eq {p : ℕ} [hp : Fact p.Prime] (q e r : ℕ)
    (hr : r < p ^ e) :
    padicValNat p (q * p ^ e + r).factorial =
      padicValNat p (q * p ^ e).factorial + padicValNat p r.factorial := by
  set M := Nat.log p (q * p ^ e + r) + 1
  have hM : Nat.log p (q * p ^ e + r) < M := Nat.lt_succ_self _
  have hM1 : Nat.log p (q * p ^ e) < M :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_add_right _ _))
  have hM2 : Nat.log p r < M :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_add_left _ _))
  simp only [Nat.padicValNat_def]
  rw [multiplicity_factorial hM, multiplicity_factorial hM1,
    multiplicity_factorial hM2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ≤ e
  · have hdvd : p ^ i ∣ p ^ e := Nat.pow_dvd_pow p hi
    obtain ⟨c, hc⟩ := hdvd
    have hq_eq : q * p ^ e = p ^ i * (q * c) := by rw [hc]; ring
    rw [hq_eq, Nat.mul_add_div (pow_pos hp.out.pos i),
      Nat.mul_div_right _ (pow_pos hp.out.pos i)]
  · have hlt_r : r < p ^ i := hr.trans (Nat.pow_lt_pow_right hp.out.one_lt (by omega))
    have hdiv_r : r / p ^ i = 0 := Nat.div_eq_of_lt hlt_r
    rw [hdiv_r, add_zero]
    have h_eq : (q * p ^ e + r) / p ^ i = (q * p ^ e) / p ^ i := by
      obtain ⟨k, hk⟩ : ∃ k, i = e + k := ⟨i - e, by omega⟩
      rw [hk, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        mul_comm q (p ^ e), Nat.mul_add_div (pow_pos hp.out.pos e),
        Nat.div_eq_of_lt hr, add_zero, Nat.mul_div_right q (pow_pos hp.out.pos e)]
    exact h_eq

/-- `h1ReserveProd D l τ` equals `D.lossProduct (l τ)`. -/
lemma h1ReserveProd_eq_lossProduct (D : New.Data P) (l : D.Φ → ℕ) (τ : D.Φ) :
    h1ReserveProd D l τ = D.lossProduct (l τ) := by
  unfold h1ReserveProd New.Data.lossProduct h1ReserveCount New.Data.lossFactorCount
  rw [Nat.ascFactorial_eq_prod_range]
  refine Finset.prod_nbij (fun a ↦ a - 1) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_range]
    omega
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    dsimp only at hab
    omega
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_range] at hi
    exact ⟨i + 1, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩), by dsimp only; omega⟩
  · intro a ha
    rw [Finset.mem_Icc] at ha
    omega

/-- Geometric tail bound above `Nat.log p (2 * D.natB)`:
for any prime `p`, `1 ≤ D.offWeight`, and `w ≤ D.natB`,
`∑' e, (if e ≤ Nat.log p (2 * D.natB) then 0 else w / p^e) ≤ 2 * D.offWeight`. -/
lemma tsum_tail_above_log_two_mul_natB (D : New.Data P) {p : ℕ} [hp : Fact p.Prime]
    {w : ℝ} (hw_le : w ≤ D.b) :
    let E₀ := Nat.log p (2 * D.natB)
    (∑' k : ℕ, w / (p : ℝ) ^ (k + (E₀ + 1))) ≤ 2 * (D.offWeight : ℝ) := by
  intro E₀
  have hp1 : (1 : ℝ) < (p : ℝ) := mod_cast hp.out.one_lt
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := mod_cast hp.out.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h2b_pos : 0 < 2 * D.natB := by
    have : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
    have : (2 : ℝ) ≤ (D.natB : ℝ) := by rwa [D.cast_natB]
    have : 2 ≤ D.natB := by exact_mod_cast this
    omega
  have hpow_gt : (2 * D.natB : ℝ) < (p : ℝ) ^ (E₀ + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self hp.out.one_lt (2 * D.natB)
  have h_w_div : w / (p : ℝ) ^ (E₀ + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hb_le : D.b ≤ (2 * D.natB : ℝ) := by
      rw [← D.cast_natB]
      have : (0 : ℝ) ≤ (D.natB : ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  have h_eq : (∑' k : ℕ, w / (p : ℝ) ^ (k + (E₀ + 1))) =
      (w / (p : ℝ) ^ (E₀ + 1)) * ∑' k : ℕ, ((p : ℝ)⁻¹) ^ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [pow_add, inv_pow]
    ring
  rw [h_eq, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)]
  have h_inv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hp2
  have h_geom_nn : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := inv_nonneg.2 (by linarith)
  have h_geom_le : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by linarith
    have := inv_anti₀ (by norm_num) h1
    norm_num at this
    exact this
  have hoff_ge1 : (1 : ℝ) ≤ (D.offWeight : ℝ) := by
    have h1 : (1 : ℝ) ≤ D.a / D.x₁ := D.le_of_hasLogBound
    have hoff_eq : (D.offWeight : ℝ) = D.a / D.x₁ := by
      rw [New.Data.offWeight]
      have hdvd : D.natX₁ ∣ D.a := by
        rw [New.Data.a]
        exact dvd_mul_of_dvd_right ((dvd_mul_left D.natX₁ _).trans D.dvd_natB) D.natX
      rw [Nat.cast_div hdvd (Nat.cast_ne_zero.2 (by
        have : (0 : ℝ) < D.natX₁ := by rw [← D.exp_logX₁]; exact Real.exp_pos _
        exact_mod_cast this.ne')), D.cast_a, ← D.exp_logX₁]
    linarith
  have h1 : (w / (p : ℝ) ^ (E₀ + 1)) * (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 * 2 :=
    mul_le_mul h_w_div h_geom_le h_geom_nn zero_le_one
  linarith

end StartRestrictedCoupling

/-! ## §4. Bad-prime regime (`p ∈ h1BadPrimes P`): direct character discharge (eq. (14)) -/

section BadPrimeRegime

/-- Upper bound `Nat.log p (2 * D.natB) ≤ Real.log (2 * D.b) / Real.log p` for any prime `p`. -/
private lemma natLog_two_mul_natB_le_div_log (D : New.Data P) {p : ℕ} [hp : Fact p.Prime] :
    (Nat.log p (2 * D.natB) : ℝ) ≤ Real.log (2 * D.b) / Real.log (p : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := mod_cast hp.out.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  rw [le_div_iff₀ hlogp_pos]
  have h2b_pos : 0 < 2 * D.natB := by
    have h1 : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
    have h2 : (2 : ℝ) ≤ (D.natB : ℝ) := by rwa [D.cast_natB]
    have h3 : 2 ≤ D.natB := by exact_mod_cast h2
    omega
  have hpow_le : (p : ℝ) ^ Nat.log p (2 * D.natB) ≤ 2 * D.b := by
    have hnat : p ^ Nat.log p (2 * D.natB) ≤ 2 * D.natB :=
      Nat.pow_log_le_self p h2b_pos.ne'
    have hcast : ((p ^ Nat.log p (2 * D.natB) : ℕ) : ℝ) ≤ ((2 * D.natB : ℕ) : ℝ) :=
      Nat.cast_le.2 hnat
    simpa [Nat.cast_pow, Nat.cast_mul, D.cast_natB] using hcast
  have hlog := Real.log_le_log (pow_pos (by linarith) _) hpow_le
  rwa [Real.log_pow] at hlog

/-- **Bad-prime exit-rate vs. exit-sum + `h1ErrorEnvelope` inequality (`h1-full-proof-audit.md`
§7, eq. (14)):** for EVERY `D : New.Data P`, near-weight profile `l`, and EVERY bad prime reading
`ι` (`(ι.prime : ℕ) ∈ h1BadPrimes P`, including `p = 2`, `p = 3`, `p ∣ discr kBase`, `p ∣ P.q₀`,
and `p = P.d`),
`∑ τ : D.Φ, exitRateAt P p (P.placeRow D.towerExp τ) w * l τ ≤ D.exitSum P.exitFraction + h1ErrorEnvelope`. -/
theorem sum_exitRateAt_mul_le_exitSum_add_badEnvelope (D : New.Data P) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (ι : New.PrimePadicIso) (hbad : (ι.prime : ℕ) ∈ h1BadPrimes P) :
    let p : ℕ := ι.prime
    let incl := IsScalarTower.toAlgHom ℚ
      (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F)
    let w := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F))
    ∑ τ : D.Φ, exitRateAt P p (P.placeRow D.towerExp τ) w * (l τ : ℝ) ≤
      D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D (h1BadPrimes P) l p := by
  intro p incl w
  have : Fact p.Prime := ⟨ι.prime.prop⟩
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := mod_cast ι.prime.prop.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hf_card : (Fintype.card D.Φ : ℝ) = (D.f : ℝ) := rfl
  let f_deg : ℕ := (New.FinPlace.comap (P.toMaxReal P.basePlace) w).asIdeal.inertiaDeg ℤ
  -- Rewrite `D.exitSum` via its exact infinite series `exitSum_exitFraction_eq_sum_tsum`.
  rw [exitSum_exitFraction_eq_sum_tsum D ι]
  -- Unfold `h1ErrorEnvelope` at `p ∈ h1BadPrimes P`.
  have henv : h1ErrorEnvelope D (h1BadPrimes P) l p =
      (D.f : ℝ) * (D.x ^ 42 + (D.offWeight : ℝ)) / ((p : ℝ) - 1) +
        (D.f : ℝ) * (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) := by
    unfold h1ErrorEnvelope
    rw [ite_eq_left hbad]
  rw [henv]
  -- Step 1: peel off the `l τ - D.weight τ ≤ D.x ^ 42` perturbation.
  have hstep1 :
      ∑ τ : D.Φ, exitRateAt P p (P.placeRow D.towerExp τ) w * (l τ : ℝ) ≤
        (∑ τ : D.Φ, exitRateAt P p (P.placeRow D.towerExp τ) w * (D.weight τ : ℝ)) +
          (D.f : ℝ) * D.x ^ 42 / ((p : ℝ) - 1) := by
    have hsplit : ∑ τ : D.Φ, exitRateAt P p (P.placeRow D.towerExp τ) w * (l τ : ℝ) =
        (∑ τ : D.Φ, exitRateAt P p (P.placeRow D.towerExp τ) w * (D.weight τ : ℝ)) +
          ∑ τ : D.Φ, exitRateAt P p (P.placeRow D.towerExp τ) w * ((l τ : ℝ) - (D.weight τ : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_; ring
    rw [hsplit]
    gcongr
    calc ∑ τ : D.Φ, exitRateAt P p (P.placeRow D.towerExp τ) w * ((l τ : ℝ) - (D.weight τ : ℝ))
        ≤ ∑ _τ : D.Φ, (1 / ((p : ℝ) - 1)) * D.x ^ 42 := by
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          exact mul_le_mul (exitRateAt_le_inv_sub_one P _ w) (by linarith [(hl τ).2])
            (by linarith [(hl τ).1]) (by positivity)
      _ = (D.f : ℝ) * D.x ^ 42 / ((p : ℝ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hf_card]; ring
  -- Step 2: pointwise bound on each `τ : D.Φ`.
  have hpoint (τ : D.Φ) :
      exitRateAt P p (P.placeRow D.towerExp τ) w * (D.weight τ : ℝ) ≤
        (∑' e : ℕ, P.exitFraction p e w *
            ((D.weight τ : ℝ) / (p : ℝ) ^ e - (D.partnerWeightAtDeg f_deg (p ^ e) τ : ℝ))⁺) +
          (if τ ∈ D.bPlaces then
            (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2)
          else (D.offWeight : ℝ) / ((p : ℝ) - 1)) := by
    by_cases hτ : τ ∈ D.bPlaces
    · rw [ite_eq_left hτ]
      rw [D.placeRow_of_mem_bPlaces τ hτ]
      -- Expand `exitRateAt P p P.basePlace w * D.weight τ` as a `tsum`.
      have hsumm : Summable fun e : ℕ ↦ P.exitFraction p e w * ((D.weight τ : ℝ) / (p : ℝ) ^ e) := by
        have h1 := (summable_exitFractionAt_div_pow P (p := p) P.basePlace w).mul_right (D.weight τ : ℝ)
        refine h1.congr fun e ↦ ?_
        rw [New.Parameters.exitFraction]; ring
      have hlhs : exitRateAt P p P.basePlace w * (D.weight τ : ℝ) =
          ∑' e : ℕ, P.exitFraction p e w * ((D.weight τ : ℝ) / (p : ℝ) ^ e) := by
        rw [exitRateAt, ← tsum_mul_right]
        refine tsum_congr fun e ↦ ?_
        rw [New.Parameters.exitFraction]; ring
      rw [hlhs]
      let E₀ : ℕ := Nat.log p (2 * D.natB)
      rw [← hsumm.sum_add_tsum_nat_add (E₀ + 1)]
      -- Bound head `e ∈ range (E₀ + 1)` by the clipped sum + `E₀ * D.offWeight`.
      have hsumm_clip : Summable fun e : ℕ ↦ P.exitFraction p e w *
          ((D.weight τ : ℝ) / (p : ℝ) ^ e - (D.partnerWeightAtDeg f_deg (p ^ e) τ : ℝ))⁺ := by
        refine hsumm.of_nonneg_of_le (fun e ↦ mul_nonneg (P.exitFractionAt_nonneg p e P.basePlace w)
          (posPart_nonneg _)) fun e ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (P.exitFractionAt_nonneg p e P.basePlace w)
        rw [posPart_def]
        exact sup_le (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
      have hhead :
          ∑ e ∈ Finset.range (E₀ + 1), P.exitFraction p e w * ((D.weight τ : ℝ) / (p : ℝ) ^ e) ≤
            (∑' e : ℕ, P.exitFraction p e w *
              ((D.weight τ : ℝ) / (p : ℝ) ^ e - (D.partnerWeightAtDeg f_deg (p ^ e) τ : ℝ))⁺) +
              (E₀ : ℝ) * (D.offWeight : ℝ) := by
        have h_term (e : ℕ) :
            P.exitFraction p e w * ((D.weight τ : ℝ) / (p : ℝ) ^ e) ≤
              P.exitFraction p e w *
                ((D.weight τ : ℝ) / (p : ℝ) ^ e - (D.partnerWeightAtDeg f_deg (p ^ e) τ : ℝ))⁺ +
                if e = 0 then 0 else (D.offWeight : ℝ) := by
          by_cases he0 : e = 0
          · subst he0; simp [New.Parameters.exitFraction, P.exitFractionAt_zero]
          · rw [ite_eq_right he0, partnerWeightAtDeg_eq_offWeight_of_mem_h1BadPrimes D hbad
              (Nat.pos_of_ne_zero he0) f_deg hτ]
            have hfrac_nn : 0 ≤ P.exitFraction p e w := P.exitFractionAt_nonneg p e P.basePlace w
            have hfrac_le1 : P.exitFraction p e w ≤ 1 := P.exitFractionAt_le_one p e P.basePlace w
            have h1 : (D.weight τ : ℝ) / (p : ℝ) ^ e ≤
                ((D.weight τ : ℝ) / (p : ℝ) ^ e - (D.offWeight : ℝ))⁺ + (D.offWeight : ℝ) := by
              have := le_max_left ((D.weight τ : ℝ) / (p : ℝ) ^ e - (D.offWeight : ℝ)) 0
              rw [← posPart_def] at this; linarith
            calc P.exitFraction p e w * ((D.weight τ : ℝ) / (p : ℝ) ^ e)
                ≤ P.exitFraction p e w *
                    (((D.weight τ : ℝ) / (p : ℝ) ^ e - (D.offWeight : ℝ))⁺ + (D.offWeight : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1 hfrac_nn
              _ = P.exitFraction p e w * ((D.weight τ : ℝ) / (p : ℝ) ^ e - (D.offWeight : ℝ))⁺ +
                    P.exitFraction p e w * (D.offWeight : ℝ) := by ring
              _ ≤ P.exitFraction p e w * ((D.weight τ : ℝ) / (p : ℝ) ^ e - (D.offWeight : ℝ))⁺ +
                    (D.offWeight : ℝ) := by
                  gcongr; exact mul_le_of_le_one_left (Nat.cast_nonneg _) hfrac_le1
        have hsum_le := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (E₀ + 1)) ↦ h_term e
        rw [Finset.sum_add_distrib] at hsum_le
        have hsum_clip_le :
            ∑ e ∈ Finset.range (E₀ + 1), P.exitFraction p e w *
              ((D.weight τ : ℝ) / (p : ℝ) ^ e - (D.partnerWeightAtDeg f_deg (p ^ e) τ : ℝ))⁺ ≤
            ∑' e : ℕ, P.exitFraction p e w *
              ((D.weight τ : ℝ) / (p : ℝ) ^ e - (D.partnerWeightAtDeg f_deg (p ^ e) τ : ℝ))⁺ :=
          hsumm_clip.sum_le_tsum (Finset.range (E₀ + 1)) fun e _ ↦
            mul_nonneg (P.exitFractionAt_nonneg p e P.basePlace w) (posPart_nonneg _)
        have hsum_off : ∑ e ∈ Finset.range (E₀ + 1), (if e = 0 then (0 : ℝ) else (D.offWeight : ℝ)) =
            (E₀ : ℝ) * (D.offWeight : ℝ) := by
          rw [Finset.sum_range_succ']
          simp
        linarith
      -- Bound tail `e ≥ E₀ + 1` by `2 * D.offWeight`.
      have htail :
          (∑' k : ℕ, P.exitFraction p (k + (E₀ + 1)) w *
              ((D.weight τ : ℝ) / (p : ℝ) ^ (k + (E₀ + 1)))) ≤ 2 * (D.offWeight : ℝ) := by
        have hgeom : Summable fun k : ℕ ↦ (D.weight τ : ℝ) / (p : ℝ) ^ (k + (E₀ + 1)) := by
          have h0 : Summable fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k :=
            summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
          refine (h0.mul_left ((D.weight τ : ℝ) / (p : ℝ) ^ (E₀ + 1))).congr fun k ↦ ?_
          rw [pow_add, inv_pow]; ring
        have hle := (hsumm.comp_injective (add_left_injective (E₀ + 1))).tsum_le_tsum (fun k ↦ by
          exact mul_le_of_le_one_left (by positivity) (P.exitFractionAt_le_one p _ P.basePlace w))
          hgeom
        exact hle.trans (tsum_tail_above_log_two_mul_natB D (D.weight_le_b τ))
      have hlog_le : (E₀ : ℝ) * (D.offWeight : ℝ) ≤
          (Real.log (2 * D.b) / Real.log (p : ℝ)) * (D.offWeight : ℝ) :=
        mul_le_mul_of_nonneg_right (natLog_two_mul_natB_le_div_log D (p := p)) (Nat.cast_nonneg _)
      linarith [hhead, htail, hlog_le]
    · rw [ite_eq_right hτ]
      have htsum_nn : 0 ≤ ∑' e : ℕ, P.exitFraction p e w *
          ((D.weight τ : ℝ) / (p : ℝ) ^ e - (D.partnerWeightAtDeg f_deg (p ^ e) τ : ℝ))⁺ :=
        tsum_nonneg fun e ↦ mul_nonneg (P.exitFractionAt_nonneg p e P.basePlace w) (posPart_nonneg _)
      have hwt : D.weight τ = D.offWeight := by rw [D.weight_eq, ite_eq_right hτ]; rfl
      have hle : exitRateAt P p (P.placeRow D.towerExp τ) w * (D.weight τ : ℝ) ≤
          (D.offWeight : ℝ) / ((p : ℝ) - 1) := by
        rw [hwt]
        calc exitRateAt P p (P.placeRow D.towerExp τ) w * (D.offWeight : ℝ)
            ≤ (1 / ((p : ℝ) - 1)) * (D.offWeight : ℝ) :=
              mul_le_mul_of_nonneg_right (exitRateAt_le_inv_sub_one P _ w) (Nat.cast_nonneg _)
          _ = (D.offWeight : ℝ) / ((p : ℝ) - 1) := by ring
      linarith [htsum_nn, hle]
  -- Step 3: sum `hpoint` over all `τ : D.Φ`.
  have hsum_pt := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦ hpoint τ
  rw [Finset.sum_add_distrib] at hsum_pt
  have hsum_err :
      ∑ τ : D.Φ, (if τ ∈ D.bPlaces then
          (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2)
        else (D.offWeight : ℝ) / ((p : ℝ) - 1)) ≤
      (D.f : ℝ) * (D.offWeight : ℝ) / ((p : ℝ) - 1) +
        (D.f : ℝ) * (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) := by
    have hlog_nn : 0 ≤ Real.log (2 * D.b) / Real.log (p : ℝ) + 2 := by
      have hb2 : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
      have : 0 ≤ Real.log (2 * D.b) := Real.log_nonneg (by linarith)
      have : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
      positivity
    calc ∑ τ : D.Φ, (if τ ∈ D.bPlaces then
            (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2)
          else (D.offWeight : ℝ) / ((p : ℝ) - 1))
        ≤ ∑ _τ : D.Φ, ((D.offWeight : ℝ) / ((p : ℝ) - 1) +
            (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2)) := by
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          split_ifs
          · linarith [show (0 : ℝ) ≤ (D.offWeight : ℝ) / ((p : ℝ) - 1) by positivity]
          · linarith [show (0 : ℝ) ≤ (D.offWeight : ℝ) *
                (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) by positivity]
      _ = (D.f : ℝ) * (D.offWeight : ℝ) / ((p : ℝ) - 1) +
            (D.f : ℝ) * (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hf_card]; ring
  have hadd_eq : (D.f : ℝ) * (D.x ^ 42 + (D.offWeight : ℝ)) / ((p : ℝ) - 1) =
      (D.f : ℝ) * D.x ^ 42 / ((p : ℝ) - 1) + (D.f : ℝ) * (D.offWeight : ℝ) / ((p : ℝ) - 1) := by
    ring
  linarith [hstep1, hsum_pt, hsum_err, hadd_eq]

/-- **Direct bad-prime H.1 attainment from a 5-copy character element at `exitRateAt`:**
for EVERY bad prime reading `ι` (`(ι.prime : ℕ) ∈ h1BadPrimes P`, including `p = 2`, `p = 3`,
`p ∣ discr kBase`, `p ∣ P.q₀`, and `p = P.d`), a 5-copy character element realizing `exitRateAt`
directly attains `p ^ (-(D.exitSum P.exitFraction + h1ErrorEnvelope))` on `powerOneMarginalImage TM l`,
completely eliminating `FixedSupportChartData` and `AuxPrimeChartData`. -/
theorem exists_mem_powerOneMarginalImage_ge_of_badPrime_exitRate {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hbad : (ι.prime : ℕ) ∈ h1BadPrimes P)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[ι.prime])‖ = 1)
    {Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[ι.prime]}
    (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂)
    {b : Fin 5 → ℂ_[ι.prime]} (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    {a : D.Φ → ℂ_[ι.prime]}
    (ha_norm :
      let incl := IsScalarTower.toAlgHom ℚ
        (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F)
      let w := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F))
      ∀ τ : D.Φ, ‖a τ‖ = ((ι.prime : ℕ) : ℝ) ^ (-exitRateAt P ι.prime (P.placeRow D.towerExp τ) w))
    (hchar :
      let diagSubst : D.Φ × Fin 5 → MvPowerSeries D.Φ ℂ_[ι.prime] :=
        fun y ↦ b y.2 • MvPowerSeries.X y.1
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l) (Ψ₂.subst diagSubst) =
        (∏ τ : D.Φ, a τ ^ l τ) / ((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[ι.prime])) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D (h1BadPrimes P) l ι.prime)) ≤ ‖v α‖ := by
  have hp_pos : (0 : ℝ) < (ι.prime : ℕ) := Nat.cast_pos.2 ι.prime.prop.pos
  have hp_gt1 : (1 : ℝ) < (ι.prime : ℕ) := mod_cast ι.prime.prop.one_lt
  obtain ⟨v, α, hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_character TM l hU0 hΨ₂ hb a hchar
  refine ⟨v, α, hv, le_trans ?_ hge⟩
  let incl := IsScalarTower.toAlgHom ℚ
    (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F)
  let w := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F))
  have hprod : ∏ τ : D.Φ, ‖a τ‖ ^ l τ =
      ((ι.prime : ℕ) : ℝ) ^
        (-∑ τ : D.Φ, exitRateAt P ι.prime (P.placeRow D.towerExp τ) w * (l τ : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp_pos]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [ha_norm τ, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  rw [hprod]
  exact Real.rpow_le_rpow_of_exponent_le hp_gt1.le
    (neg_le_neg (sum_exitRateAt_mul_le_exitSum_add_badEnvelope D hl ι hbad))

/-- **Direct bad-prime H.1 attainment from the physical `CarryWeight.radius` norm of
`PhysicalCharacterValuation.lean` + `ExitFractionCarryRadius.lean`:**
joins eq. (5) (`HasPhysicalCharacterValuation`), the exact all-prime carry-radius identity
(`one_div_sub_carryWeightRadius_eq_tsum_exitFractionAt`), and eq. (6) (`exists_mem_powerOneMarginalImage_ge_of_character`)
to discharge EVERY bad prime `p ∈ h1BadPrimes P` directly against `D.exitSum P.exitFraction + h1ErrorEnvelope`. -/
theorem exists_mem_powerOneMarginalImage_ge_of_badPrime_carryRadius {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (hbad : (ι.prime : ℕ) ∈ h1BadPrimes P)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[ι.prime])‖ = 1)
    {Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[ι.prime]}
    (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂)
    {b : Fin 5 → ℂ_[ι.prime]} (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    {a : D.Φ → ℂ_[ι.prime]}
    (ha_norm : ∀ τ : D.Φ,
      let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
      let r : ℕ := wE.asIdeal.inertiaDeg ℤ
      let ram : ℕ := wE.asIdeal.ramificationIdx ℤ
      ‖a τ‖ = ((ι.prime : ℕ) : ℝ) ^
        (-(1 / (((ι.prime : ℕ) : ℝ) - 1) -
          ((New.CarryWeight.radius ι.prime r
            (Tate.CarryWeightMinimum.rowCost (cmRowOccupancy P D.towerExp ι.prime τ) ram) 0 : ℚ) :
            ℝ))))
    (hchar :
      let diagSubst : D.Φ × Fin 5 → MvPowerSeries D.Φ ℂ_[ι.prime] :=
        fun y ↦ b y.2 • MvPowerSeries.X y.1
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l) (Ψ₂.subst diagSubst) =
        (∏ τ : D.Φ, a τ ^ l τ) / ((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[ι.prime])) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D (h1BadPrimes P) l ι.prime)) ≤ ‖v α‖ := by
  refine exists_mem_powerOneMarginalImage_ge_of_badPrime_exitRate TM hl ι hbad hU0 hΨ₂ hb ?_ hchar
  intro incl w τ
  have hrad := one_div_sub_carryWeightRadius_eq_tsum_exitFractionAt P D.towerExp ι hι τ
  dsimp only at hrad
  simpa only [hrad, exitRateAt] using ha_norm τ

end BadPrimeRegime

/-! ## §5. Small odd unramified prime regime (`3 ≤ p ≤ D.k`, `p ∉ h1BadPrimes P`, eqs. (12)–(13)) -/

section SmallPrimeRegime

/-- Active near-pair starts `I ⊆ D.bPlaces` at a small unramified prime `p`: `b`-places having a
heavy-to-heavy Frobenius exit `0 < e < l₀ / 2`. -/
def smallPrimeNearStarts (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] : Finset D.Φ :=
  D.bPlaces.filter fun τ ↦ ∃ e : ℕ, D.IsNearPair p (P.frobExitSet D.towerExp p) τ e

/-- The unique near-pair exponent `e(τ) < l₀ / 2` at `τ ∈ smallPrimeNearStarts D p`. -/
def smallPrimeNearExp (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (τ : D.Φ) : ℕ :=
  D.nearPairExponent p (P.frobExitSet D.towerExp p) τ

/-- The near-pair target `j(τ) = P.partner D.towerExp p (e(τ)) τ` of `τ ∈ smallPrimeNearStarts D p`. -/
def smallPrimeNearTarget (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (τ : D.Φ) :
    D.Φ :=
  P.partner D.towerExp p (smallPrimeNearExp D p τ) τ

/-- The near-pair target set `J = image target I ⊆ D.bPlaces`. -/
def smallPrimeNearTargets (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] : Finset D.Φ :=
  (smallPrimeNearStarts D p).image (smallPrimeNearTarget D p)

lemma smallPrimeNearStarts_subset_bPlaces (D : New.Data P) (p : ℕ) [Fact p.Prime]
    [New.PadicPlace p] : smallPrimeNearStarts D p ⊆ D.bPlaces :=
  Finset.filter_subset _ _

lemma isNearPair_of_mem_smallPrimeNearStarts (D : New.Data P) (p : ℕ) [Fact p.Prime]
    [New.PadicPlace p] {τ : D.Φ} (hτ : τ ∈ smallPrimeNearStarts D p) :
    D.IsNearPair p (P.frobExitSet D.towerExp p) τ (smallPrimeNearExp D p τ) :=
  D.isNearPair_nearPairExponent (Finset.mem_filter.1 hτ).2

lemma smallPrimeNearTargets_subset_bPlaces (D : New.Data P) (p : ℕ) [Fact p.Prime]
    [New.PadicPlace p] : smallPrimeNearTargets D p ⊆ D.bPlaces := by
  intro j hj
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hj
  exact (isNearPair_of_mem_smallPrimeNearStarts D p hτ).end_mem

lemma smallPrimeNearTarget_injOn (D : New.Data P) {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k) :
    Set.InjOn (smallPrimeNearTarget D p) (smallPrimeNearStarts D p : Set D.Φ) := by
  intro τ₁ hτ₁ τ₂ hτ₂ heq
  exact ((isNearPair_of_mem_smallPrimeNearStarts D p hτ₁).eq_and_eq_of_partner_eq hcop hk
    (isNearPair_of_mem_smallPrimeNearStarts D p hτ₂) heq).1

lemma disjoint_smallPrimeNearStarts_targets (D : New.Data P) {p : ℕ} [Fact p.Prime]
    [New.PadicPlace p] (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k) :
    Disjoint (smallPrimeNearStarts D p) (smallPrimeNearTargets D p) := by
  rw [Finset.disjoint_left]
  intro τ hτ_start hτ_tgt
  obtain ⟨σ, hσ, hσ_eq⟩ := Finset.mem_image.1 hτ_tgt
  exact (isNearPair_of_mem_smallPrimeNearStarts D p hσ).end_ne_start hcop hk
    (isNearPair_of_mem_smallPrimeNearStarts D p hτ_start) hσ_eq

lemma two_mul_card_smallPrimeNearStarts_le_f (D : New.Data P) {p : ℕ} [Fact p.Prime]
    [New.PadicPlace p] (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k) :
    2 * (smallPrimeNearStarts D p).card ≤ D.f := by
  have hdisj := disjoint_smallPrimeNearStarts_targets D hcop hk
  have hcard_tgt : (smallPrimeNearTargets D p).card = (smallPrimeNearStarts D p).card :=
    Finset.card_image_of_injOn (smallPrimeNearTarget_injOn D hcop hk)
  have hunion : (smallPrimeNearStarts D p ∪ smallPrimeNearTargets D p).card ≤ D.f := by
    have h1 : (smallPrimeNearStarts D p ∪ smallPrimeNearTargets D p).card ≤ Fintype.card D.Φ :=
      Finset.card_le_univ _
    exact h1
  rw [Finset.card_union_of_disjoint hdisj, hcard_tgt, ← two_mul] at hunion
  exact hunion

/-- Pointwise bound on `D.partnerMinSum p S τ` for a `b`-place `τ ∈ D.bPlaces` at a small
unramified prime `3 ≤ p ≤ D.k` (`p ∉ h1BadPrimes P`): separating the unique near-pair term (if
`τ ∈ smallPrimeNearStarts D p`) leaves at most `D.offWeight * (log(2b)/log p + 2) + 2 b / (k p)`. -/
private lemma partnerMinSum_sub_near_le (D : New.Data P) {p : ℕ} [hp : Fact p.Prime]
    [New.PadicPlace p] (hcop : p.Coprime (P.q₁ D.towerExp)) (hpk : p ≤ D.k)
    (hS0 : ∀ τ : D.Φ, 0 ∉ P.frobExitSet D.towerExp p τ)
    {l : D.Φ → ℕ} (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    {τ : D.Φ} (hτ : τ ∈ D.bPlaces) :
    D.partnerMinSum p (P.frobExitSet D.towerExp p) τ -
        (if τ ∈ smallPrimeNearStarts D p then
          ((l τ / p ^ smallPrimeNearExp D p τ : ℕ) : ℝ)
        else 0) ≤
      (if τ ∈ smallPrimeNearStarts D p then (1 : ℝ) else 0) +
        (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) +
        2 * D.b / ((D.k : ℝ) * (p : ℝ)) := by
  let S := P.frobExitSet D.towerExp p
  let n : ℕ := (New.l₀ D.towerExp + 1) / 2
  let E₀ : ℕ := Nat.log p (2 * D.natB)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (D.k : ℝ) := mod_cast D.k_pos
  have hn_lower : New.l₀ D.towerExp ≤ 2 * n := by omega
  have h_off_eq : (D.offWeight : ℝ) = D.a / D.x₁ := by
    rw [D.cast_offWeight]
  rw [New.Data.partnerMinSum, ← (D.summable_partnerMinTerm S τ).sum_add_tsum_nat_add n]
  -- Tail `e ≥ n`: bounded by `2 * D.b / (D.k * p)`.
  have htail : (∑' e : ℕ, D.partnerMinTerm p S τ (e + n)) ≤ 2 * D.b / ((D.k : ℝ) * (p : ℝ)) := by
    refine (D.tsum_partnerMinTerm_add_le_pow S τ n).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (D.k_mul_prime_le_pow_of_l₀_le hn_lower)
  -- For any `e ∈ range n` that is NOT a near pair, `partnerMinTerm ≤ if e = 0 then 0 else if e ≤ E₀ then offWeight else weight / p^e`.
  have hnot_near_bound (e : ℕ) (he : e ∈ Finset.range n) (hnot : ¬D.IsNearPair p S τ e) :
      D.partnerMinTerm p S τ e ≤
        (if e = 0 then (0 : ℝ) else if e ≤ E₀ then (D.offWeight : ℝ) else
          (D.weight τ : ℝ) / (p : ℝ) ^ e) := by
    have he2 : 2 * e < New.l₀ D.towerExp := by
      have := Finset.mem_range.1 he
      have hl₀_odd : Odd (New.l₀ D.towerExp) := by
        rw [New.l₀]; exact Odd.pow (by decide)
      rcases hl₀_odd with ⟨m, hm⟩
      omega
    by_cases he0 : e = 0
    · subst he0
      simp only [↓reduceIte, New.Data.partnerMinTerm, S, Set.indicator_of_notMem (hS0 τ), le_rfl]
    · rw [ite_eq_right he0]
      by_cases hle : e ≤ E₀
      · rw [ite_eq_left hle, h_off_eq]
        exact D.partnerMinTerm_le_of_not_isNearPair (hS0 τ) he2 hnot
      · rw [ite_eq_right hle]
        exact D.partnerMinTerm_le_div p S τ e
  -- Sum of the non-near-pair upper envelope over `e ∈ range n` is `≤ D.offWeight * (log(2b)/log p + 2)`.
  have hsum_nonNear :
      ∑ e ∈ Finset.range n, (if e = 0 then (0 : ℝ) else if e ≤ E₀ then (D.offWeight : ℝ) else
          (D.weight τ : ℝ) / (p : ℝ) ^ e) ≤
        (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) := by
    have hsplit_term (e : ℕ) :
        (if e = 0 then (0 : ℝ) else if e ≤ E₀ then (D.offWeight : ℝ) else
            (D.weight τ : ℝ) / (p : ℝ) ^ e) =
          (if 1 ≤ e ∧ e ≤ E₀ then (D.offWeight : ℝ) else 0) +
            (if E₀ + 1 ≤ e then (D.weight τ : ℝ) / (p : ℝ) ^ e else 0) := by
      by_cases he0 : e = 0
      · subst he0; simp
      · by_cases hle : e ≤ E₀
        · have h1 : 1 ≤ e ∧ e ≤ E₀ := ⟨by omega, hle⟩
          have h2 : ¬(E₀ + 1 ≤ e) := by omega
          simp [he0, hle, h1, h2]
        · have h2 : E₀ + 1 ≤ e := by omega
          simp [he0, hle, h2]
    simp_rw [hsplit_term, Finset.sum_add_distrib]
    have hpart1 :
        ∑ e ∈ Finset.range n, (if 1 ≤ e ∧ e ≤ E₀ then (D.offWeight : ℝ) else 0) ≤
          (E₀ : ℝ) * (D.offWeight : ℝ) := by
      have h1 : ∑ e ∈ Finset.range n, (if 1 ≤ e ∧ e ≤ E₀ then (D.offWeight : ℝ) else 0) =
          ∑ e ∈ (Finset.range n).filter (fun e ↦ 1 ≤ e ∧ e ≤ E₀), (D.offWeight : ℝ) := by
        rw [Finset.sum_filter]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range n).filter (fun e ↦ 1 ≤ e ∧ e ≤ E₀)).card ≤ E₀ := by
        have hsub : (Finset.range n).filter (fun e ↦ 1 ≤ e ∧ e ≤ E₀) ⊆ Finset.Icc 1 E₀ := by
          intro e he; exact Finset.mem_Icc.2 (Finset.mem_filter.1 he).2
        exact (Finset.card_le_card hsub).trans (by simp)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (Nat.cast_nonneg _)
    have hpart2 :
        ∑ e ∈ Finset.range n, (if E₀ + 1 ≤ e then (D.weight τ : ℝ) / (p : ℝ) ^ e else 0) ≤
          2 * (D.offWeight : ℝ) := by
      have hgeom : Summable fun k : ℕ ↦ (D.weight τ : ℝ) / (p : ℝ) ^ (k + (E₀ + 1)) := by
        have h0 : Summable fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k :=
          summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
        refine (h0.mul_left ((D.weight τ : ℝ) / (p : ℝ) ^ (E₀ + 1))).congr fun k ↦ ?_
        rw [pow_add, inv_pow]; ring
      have hsub_sum :
          ∑ e ∈ Finset.range n, (if E₀ + 1 ≤ e then (D.weight τ : ℝ) / (p : ℝ) ^ e else 0) ≤
            ∑ k ∈ Finset.range n, (D.weight τ : ℝ) / (p : ℝ) ^ (k + (E₀ + 1)) := by
        rw [← Finset.sum_filter]
        have himg_eq :
            ∑ e ∈ (Finset.range n).filter (fun e ↦ E₀ + 1 ≤ e), (D.weight τ : ℝ) / (p : ℝ) ^ e =
              ∑ k ∈ ((Finset.range n).filter (fun e ↦ E₀ + 1 ≤ e)).image (fun e ↦ e - (E₀ + 1)),
                (D.weight τ : ℝ) / (p : ℝ) ^ (k + (E₀ + 1)) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun e he ↦ ?_
            have hle := (Finset.mem_filter.1 he).2
            rw [Nat.sub_add_cancel hle]
          · intro a ha b hb hab
            have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
            have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
            dsimp only at hab
            omega
        rw [himg_eq]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
        intro k hk
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hk
        have he_lt := Finset.mem_range.1 (Finset.mem_filter.1 he).1
        exact Finset.mem_range.2 (by omega)
      exact hsub_sum.trans ((hgeom.sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity).trans
        (tsum_tail_above_log_two_mul_natB D (D.weight_le_b τ)))
    have hlog := mul_le_mul_of_nonneg_right (natLog_two_mul_natB_le_div_log D (p := p))
      (Nat.cast_nonneg (α := ℝ) D.offWeight)
    linarith [hpart1, hpart2, hlog]
  -- Now split on `τ ∈ smallPrimeNearStarts D p`.
  by_cases hI : τ ∈ smallPrimeNearStarts D p
  · rw [ite_eq_left hI, ite_eq_left hI]
    let e₀ := smallPrimeNearExp D p τ
    have hnp := isNearPair_of_mem_smallPrimeNearStarts D p hI
    have he₀_mem : e₀ ∈ Finset.range n := Finset.mem_range.2 (by have := hnp.two_mul_lt; omega)
    have hnear_term :
        D.partnerMinTerm p S τ e₀ - ((l τ / p ^ e₀ : ℕ) : ℝ) ≤ 1 := by
      have h1 : D.partnerMinTerm p S τ e₀ ≤ (D.weight τ : ℝ) / (p : ℝ) ^ e₀ :=
        D.partnerMinTerm_le_div p S τ e₀
      have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e₀ := pow_pos hp_pos e₀
      have hdiv_lt : (D.weight τ : ℝ) / (p : ℝ) ^ e₀ < ((l τ / p ^ e₀ : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hpe_pos]
        have hnat : l τ < (l τ / p ^ e₀ + 1) * p ^ e₀ := by
          have := Nat.div_add_mod (l τ) (p ^ e₀)
          have hmod := Nat.mod_lt (l τ) (pow_pos hp.out.pos e₀)
          nlinarith
        have hreal : (l τ : ℝ) < (((l τ / p ^ e₀ : ℕ) : ℝ) + 1) * (p : ℝ) ^ e₀ := by
          exact_mod_cast hnat
        linarith [(hl τ).1]
      linarith
    have hhead :
        ∑ e ∈ Finset.range n, D.partnerMinTerm p S τ e - ((l τ / p ^ e₀ : ℕ) : ℝ) ≤
          1 + (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) := by
      have hpeel :
          ∑ e ∈ Finset.range n, D.partnerMinTerm p S τ e =
            D.partnerMinTerm p S τ e₀ +
              ∑ e ∈ (Finset.range n).erase e₀, D.partnerMinTerm p S τ e :=
        (Finset.add_sum_erase _ _ he₀_mem).symm
      rw [hpeel]
      have hrest :
          ∑ e ∈ (Finset.range n).erase e₀, D.partnerMinTerm p S τ e ≤
            ∑ e ∈ Finset.range n, (if e = 0 then (0 : ℝ) else if e ≤ E₀ then (D.offWeight : ℝ) else
              (D.weight τ : ℝ) / (p : ℝ) ^ e) := by
        refine le_trans (Finset.sum_le_sum fun e he ↦ ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset e₀ (Finset.range n))
            fun e _ _ ↦ by split_ifs <;> positivity)
        have hne : e ≠ e₀ := (Finset.mem_erase.1 he).1
        have hnot : ¬D.IsNearPair p S τ e := fun hpair ↦
          hne (hpair.eq_nearPairExponent hcop hpk)
        exact hnot_near_bound e (Finset.mem_of_mem_erase he) hnot
      linarith [hnear_term, hrest, hsum_nonNear]
    linarith [hhead, htail]
  · rw [ite_eq_right hI, ite_eq_right hI, sub_zero, zero_add]
    have hhead :
        ∑ e ∈ Finset.range n, D.partnerMinTerm p S τ e ≤
          (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) := by
      refine le_trans (Finset.sum_le_sum fun e he ↦ hnot_near_bound e he fun hpair ↦
        hI (Finset.mem_filter.2 ⟨hτ, e, hpair⟩)) hsum_nonNear
    linarith [hhead, htail]

/-- Pure arithmetic/combinatorial exponent inequality for the small-prime near-pair coupling
allocation `(V, U, l₂)` (`3 ≤ p ≤ D.k`, `p ∉ h1BadPrimes P`): keeps `(V, U, l₂)` abstract so the
kernel never unfolds `srcOf` or `Finsupp.equivFunOnFinite.symm`. -/
private lemma smallPrime_nearPair_exponent_le {D : New.Data P} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (hnot : (ι.prime : ℕ) ∉ h1BadPrimes P) (hpk : (ι.prime : ℕ) ≤ D.k)
    (V U l₂ : D.Φ →₀ ℕ)
    (hU_apply : ∀ τ : D.Φ, U τ = if τ ∈ smallPrimeNearStarts D ι.prime then
        (l τ / (ι.prime : ℕ) ^ smallPrimeNearExp D ι.prime τ) *
          (ι.prime : ℕ) ^ smallPrimeNearExp D ι.prime τ
      else 0)
    (hV_notMem : ∀ τ : D.Φ, τ ∉ smallPrimeNearTargets D ι.prime → V τ = 0)
    (hV_target : ∀ i ∈ smallPrimeNearStarts D ι.prime,
      V (smallPrimeNearTarget D ι.prime i) =
        l i / (ι.prime : ℕ) ^ smallPrimeNearExp D ι.prime i)
    (hl_split : ∀ τ : D.Φ, U τ + V τ + l₂ τ = l τ) :
    let p : ℕ := ι.prime
    let incl := IsScalarTower.toAlgHom ℚ
      (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F)
    let w := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F))
    let G (τ : D.Φ) : ℝ := exitRateAt P p (P.placeRow D.towerExp τ) w
    ∑ τ : D.Φ, G τ * (l τ : ℝ) +
        ∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
        ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
        ∑ τ : D.Φ, (padicValNat p (l₂ τ).factorial : ℝ) -
        ∑ τ : D.Φ, (V τ : ℝ) -
        (∑ i : D.Φ, (U i : ℝ)) / ((p : ℝ) - 1) ≤
      D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D (h1BadPrimes P) l p := by
  intro p incl w G
  have : Fact p.Prime := ⟨ι.prime.prop⟩
  have hcop : p.Coprime (P.q₁ D.towerExp) :=
    coprime_q₁_of_notMem_h1BadPrimes P D.towerExp ι.prime.prop hnot
  have hp_q1 : ¬p ∣ P.q₁ D.towerExp := ι.prime.prop.coprime_iff_not_dvd.1 hcop
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase :=
    not_dvd_discr_kBase_of_notMem_h1BadPrimes P ι.prime.prop hnot
  have hp_d : p ≠ P.d := ne_d_of_notMem_h1BadPrimes P hnot
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := mod_cast ι.prime.prop.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hf_card : (Fintype.card D.Φ : ℝ) = (D.f : ℝ) := rfl
  have hG_eq_frob (τ : D.Φ) :
      G τ = ∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n := by
    rw [show G τ = 1 / ((p : ℝ) - 1) -
        (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ) from
      exitRateAt_eq_one_div_sub_radius D ι hι hnot τ,
      one_div_sub_radius_eq_tsum_frobExitSet D hnot τ]
  have hS0 (τ : D.Φ) : 0 ∉ P.frobExitSet D.towerExp p τ := fun h0 ↦ by
    rw [← ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ] at h0
    exact lt_irrefl 0 h0.1
  let I : Finset D.Φ := smallPrimeNearStarts D p
  let J : Finset D.Φ := smallPrimeNearTargets D p
  have hdisj : Disjoint I J := disjoint_smallPrimeNearStarts_targets D hcop hpk
  have hinj : Set.InjOn (smallPrimeNearTarget D p) (I : Set D.Φ) :=
    smallPrimeNearTarget_injOn D hcop hpk
  have hl_le_2b (τ : D.Φ) : l τ ≤ 2 * D.natB := by
    have h1 : (D.weight τ : ℝ) ≤ D.b := D.weight_le_b τ
    have h2 : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
    have h3 : (l τ : ℝ) ≤ 2 * (D.natB : ℝ) := by rw [D.cast_natB]; linarith [(hl τ).2]
    exact_mod_cast h3
  have hp_le_2b : p ≤ 2 * D.natB := by
    have hk_le : (D.k : ℝ) ≤ D.b := D.le_of_hasLogBound
    have hk_le_natB : D.k ≤ D.natB := by
      have : (D.k : ℝ) ≤ (D.natB : ℝ) := by rwa [D.cast_natB]
      exact_mod_cast this
    omega
  have hp_mem_Icc : p ∈ (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨ι.prime.prop.two_le, hp_le_2b⟩, ι.prime.prop⟩
  have henv : h1ErrorEnvelope D (h1BadPrimes P) l p =
      (D.f : ℝ) * (D.x ^ 42 + (D.offWeight : ℝ)) / ((p : ℝ) - 1) +
        (D.f : ℝ) * ((D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) +
          2 * D.b / ((D.k : ℝ) * (p : ℝ))) +
        ((D.f : ℝ) / 2) * (2 + Real.log (2 * D.b) / Real.log (p : ℝ)) := by
    unfold h1ErrorEnvelope
    rw [ite_eq_right hnot, ite_eq_left hp_mem_Icc, ite_eq_left hpk]
  rw [henv]
  -- Bound 1: factorial + `U / (p - 1)` term is at most `(D.f / 2) * (log(2b) / log p)`.
  have hfact_bound :
      ∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
        ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
        ∑ τ : D.Φ, (padicValNat p (l₂ τ).factorial : ℝ) -
        (∑ i : D.Φ, (U i : ℝ)) / ((p : ℝ) - 1) ≤
      ((D.f : ℝ) / 2) * (Real.log (2 * D.b) / Real.log (p : ℝ)) := by
    have hcombine :
        ∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (l₂ τ).factorial : ℝ) -
          (∑ i : D.Φ, (U i : ℝ)) / ((p : ℝ) - 1) =
        ∑ τ : D.Φ, ((padicValNat p (l τ).factorial : ℝ) -
          (padicValNat p (V τ).factorial : ℝ) - (padicValNat p (l₂ τ).factorial : ℝ) -
          (U τ : ℝ) / ((p : ℝ) - 1)) := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
    rw [hcombine]
    have hpt (τ : D.Φ) :
        (padicValNat p (l τ).factorial : ℝ) - (padicValNat p (V τ).factorial : ℝ) -
            (padicValNat p (l₂ τ).factorial : ℝ) - (U τ : ℝ) / ((p : ℝ) - 1) ≤
          if τ ∈ J then Real.log (2 * D.b) / Real.log (p : ℝ) else 0 := by
      by_cases hτJ : τ ∈ J
      · rw [ite_eq_left hτJ]
        have hnotI : τ ∉ I := Finset.disjoint_right.1 hdisj hτJ
        have hU0_τ : U τ = 0 := by rw [hU_apply τ, ite_eq_right hnotI]
        have hl_eq : l τ = V τ + l₂ τ := by have := hl_split τ; omega
        have hkummer := padicValNat_factorial_add_sub_le_log (p := p) (V τ) (l₂ τ)
        have hlog_le : Nat.log p (V τ + l₂ τ) ≤ Nat.log p (2 * D.natB) :=
          Nat.log_mono_right (hl_eq ▸ hl_le_2b τ)
        have hnat : padicValNat p (l τ).factorial ≤
            padicValNat p (V τ).factorial + padicValNat p (l₂ τ).factorial + Nat.log p (2 * D.natB) := by
          rw [hl_eq]; omega
        have hreal : (padicValNat p (l τ).factorial : ℝ) ≤
            (padicValNat p (V τ).factorial : ℝ) + (padicValNat p (l₂ τ).factorial : ℝ) +
              (Nat.log p (2 * D.natB) : ℝ) := by exact_mod_cast hnat
        have hlog2 := natLog_two_mul_natB_le_div_log D (p := p)
        rw [hU0_τ, Nat.cast_zero, zero_div, sub_zero]
        linarith only [hreal, hlog2]
      · rw [ite_eq_right hτJ]
        have hV0 : V τ = 0 := hV_notMem τ hτJ
        by_cases hτI : τ ∈ I
        · let e := smallPrimeNearExp D p τ
          have hU_eq : U τ = (l τ / p ^ e) * p ^ e := by rw [hU_apply τ, ite_eq_left hτI]
          have hl2_eq : l₂ τ = l τ % p ^ e := by
            have := hl_split τ
            have hdiv := Nat.div_add_mod (l τ) (p ^ e)
            rw [mul_comm] at hdiv
            rw [hU_eq, hV0, add_zero] at this
            omega
          have hrem : l₂ τ < p ^ e := hl2_eq ▸ Nat.mod_lt (l τ) (pow_pos ι.prime.prop.pos e)
          have hnc := padicValNat_factorial_mul_pow_add_eq (p := p) (l τ / p ^ e) e (l₂ τ) hrem
          have hl_eq : (l τ / p ^ e) * p ^ e + l₂ τ = l τ := by
            have := hl_split τ; rw [hU_eq, hV0, add_zero] at this; exact this
          rw [hl_eq, ← hU_eq] at hnc
          have hleg := padicValNat_factorial_le_div (p := p) (U τ)
          have hnc_r : (padicValNat p (l τ).factorial : ℝ) =
              (padicValNat p (U τ).factorial : ℝ) + (padicValNat p (l₂ τ).factorial : ℝ) := by
            exact_mod_cast hnc
          have hpv1 : padicValNat p 1 = 0 := by simp [Nat.padicValNat_def]
          rw [hV0, Nat.factorial_zero, hpv1, Nat.cast_zero, hnc_r]
          linarith only [hleg]
        · have hU0_τ : U τ = 0 := by rw [hU_apply τ, ite_eq_right hτI]
          have hl2_eq : l₂ τ = l τ := by
            have := hl_split τ; rw [hU0_τ, hV0] at this; omega
          rw [hU0_τ, hV0, hl2_eq, Nat.factorial_zero]
          simp [Nat.padicValNat_def]
    calc ∑ τ : D.Φ, ((padicValNat p (l τ).factorial : ℝ) -
            (padicValNat p (V τ).factorial : ℝ) - (padicValNat p (l₂ τ).factorial : ℝ) -
            (U τ : ℝ) / ((p : ℝ) - 1))
        ≤ ∑ τ : D.Φ, (if τ ∈ J then Real.log (2 * D.b) / Real.log (p : ℝ) else 0) :=
          Finset.sum_le_sum fun τ _ ↦ hpt τ
      _ = (J.card : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ)) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((D.f : ℝ) / 2) * (Real.log (2 * D.b) / Real.log (p : ℝ)) := by
          have hJ_card : (J.card : ℝ) ≤ (D.f : ℝ) / 2 := by
            have h1 : J.card = I.card := Finset.card_image_of_injOn hinj
            have h2 : (2 * I.card : ℝ) ≤ (D.f : ℝ) := by
              exact_mod_cast two_mul_card_smallPrimeNearStarts_le_f D hcop hpk
            rw [h1]; linarith only [h2]
          have hlog_nn : 0 ≤ Real.log (2 * D.b) / Real.log (p : ℝ) := by
            have hb2 : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
            exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos hp_gt1).le
          exact mul_le_mul_of_nonneg_right hJ_card hlog_nn
  -- Bound 2: `∑ G τ * l τ - ∑ V τ - D.exitSum ≤ ...`.
  have hG_step1 :
      ∑ τ : D.Φ, G τ * (l τ : ℝ) ≤
        (∑ τ : D.Φ, G τ * (D.weight τ : ℝ)) + (D.f : ℝ) * D.x ^ 42 / ((p : ℝ) - 1) := by
    have hsplit : ∑ τ : D.Φ, G τ * (l τ : ℝ) =
        (∑ τ : D.Φ, G τ * (D.weight τ : ℝ)) +
          ∑ τ : D.Φ, G τ * ((l τ : ℝ) - (D.weight τ : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_; ring
    rw [hsplit]
    gcongr
    calc ∑ τ : D.Φ, G τ * ((l τ : ℝ) - (D.weight τ : ℝ))
        ≤ ∑ _τ : D.Φ, (1 / ((p : ℝ) - 1)) * D.x ^ 42 :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul (exitRateAt_le_inv_sub_one P _ w)
            (by linarith [(hl τ).2]) (by linarith [(hl τ).1]) (by positivity)
      _ = (D.f : ℝ) * D.x ^ 42 / ((p : ℝ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hf_card]; ring
  have hG_compl :
      ∑ τ : D.Φ, G τ * (D.weight τ : ℝ) -
        D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) =
      ∑ τ : D.Φ, D.partnerMinSum p (P.frobExitSet D.towerExp p) τ := by
    rw [← D.sum_frobExitSet_clipped_eq_exitSum_exitFraction ι hι hcop hp_d]
    have hrew : ∑ τ : D.Φ, G τ * (D.weight τ : ℝ) =
        ∑ τ : D.Φ, (∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator
          (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (D.weight τ : ℝ) :=
      Finset.sum_congr rfl fun τ _ ↦ by rw [hG_eq_frob τ]
    rw [hrew]
    exact D.sum_exitGamma_mul_weight_sub_clippedSum p (P.frobExitSet D.towerExp p)
  have hsum_V :
      ∑ τ : D.Φ, (V τ : ℝ) =
        ∑ τ : D.Φ, if τ ∈ I then ((l τ / p ^ smallPrimeNearExp D p τ : ℕ) : ℝ) else 0 := by
    have hL : ∑ τ : D.Φ, (V τ : ℝ) = ∑ j ∈ J, (V j : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ J)]
      intro j _ hj; rw [hV_notMem j hj, Nat.cast_zero]
    have hR : (∑ τ : D.Φ, if τ ∈ I then ((l τ / p ^ smallPrimeNearExp D p τ : ℕ) : ℝ) else 0) =
        ∑ i ∈ I, ((l i / p ^ smallPrimeNearExp D p i : ℕ) : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hL, hR, show J = I.image (smallPrimeNearTarget D p) from rfl,
      Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hV_target i hi]
  have hpm_bound :
      ∑ τ : D.Φ, D.partnerMinSum p (P.frobExitSet D.towerExp p) τ - ∑ τ : D.Φ, (V τ : ℝ) ≤
        (D.f : ℝ) * (D.offWeight : ℝ) / ((p : ℝ) - 1) +
          (D.f : ℝ) * ((D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) +
            2 * D.b / ((D.k : ℝ) * (p : ℝ))) +
          ((D.f : ℝ) / 2) * 2 := by
    rw [hsum_V, ← Finset.sum_sub_distrib]
    have hpt (τ : D.Φ) :
        D.partnerMinSum p (P.frobExitSet D.towerExp p) τ -
            (if τ ∈ I then ((l τ / p ^ smallPrimeNearExp D p τ : ℕ) : ℝ) else 0) ≤
          (if τ ∈ I then (1 : ℝ) else 0) +
            ((D.offWeight : ℝ) / ((p : ℝ) - 1) +
              (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) +
              2 * D.b / ((D.k : ℝ) * (p : ℝ))) := by
      have hlog_nn : 0 ≤ Real.log (2 * D.b) / Real.log (p : ℝ) + 2 := by
        have hb2 : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
        exact add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos hp_gt1).le)
          zero_le_two
      have hb_nn : 0 ≤ 2 * D.b / ((D.k : ℝ) * (p : ℝ)) := by
        have : (0 : ℝ) < D.b := Real.exp_pos _
        have : (0 : ℝ) < (D.k : ℝ) := mod_cast D.k_pos
        positivity
      by_cases hτ : τ ∈ D.bPlaces
      · have h1 := partnerMinSum_sub_near_le D hcop hpk hS0 hl hτ
        have h2 : 0 ≤ (D.offWeight : ℝ) / ((p : ℝ) - 1) := by positivity
        linarith only [h1, h2]
      · have hnotI : τ ∉ I := fun h ↦ hτ (smallPrimeNearStarts_subset_bPlaces D p h)
        rw [ite_eq_right hnotI, ite_eq_right hnotI, sub_zero, zero_add]
        have hle_G : D.partnerMinSum p (P.frobExitSet D.towerExp p) τ ≤
            G τ * (D.weight τ : ℝ) := by
          have hsumm_G : Summable fun e : ℕ ↦
              (P.frobExitSet D.towerExp p τ).indicator (fun e ↦ ((p : ℝ)⁻¹) ^ e) e *
                (D.weight τ : ℝ) := by
            have h0 : Summable fun e : ℕ ↦ ((p : ℝ)⁻¹) ^ e :=
              summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
            refine (h0.mul_right (D.weight τ : ℝ)).of_nonneg_of_le
              (fun e ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) e)
                (Nat.cast_nonneg _)) fun e ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (Set.indicator_le_self' (fun _ _ ↦ by positivity) e) (Nat.cast_nonneg _)
          rw [hG_eq_frob τ, ← tsum_mul_right]
          refine (D.summable_partnerMinTerm _ τ).tsum_le_tsum (fun e ↦ ?_) hsumm_G
          by_cases he : e ∈ P.frobExitSet D.towerExp p τ
          · rw [Set.indicator_of_mem he, inv_pow]
            calc D.partnerMinTerm p (P.frobExitSet D.towerExp p) τ e
                ≤ (D.weight τ : ℝ) / (p : ℝ) ^ e := D.partnerMinTerm_le_div _ _ τ e
              _ = ((p : ℝ) ^ e)⁻¹ * (D.weight τ : ℝ) := by rw [div_eq_mul_inv, mul_comm]
          · simp [New.Data.partnerMinTerm, Set.indicator_of_notMem he]
        have hwt : D.weight τ = D.offWeight := by rw [D.weight_eq, ite_eq_right hτ]; rfl
        have hG_le : G τ * (D.weight τ : ℝ) ≤ (D.offWeight : ℝ) / ((p : ℝ) - 1) := by
          rw [hwt]
          calc G τ * (D.offWeight : ℝ)
              ≤ (1 / ((p : ℝ) - 1)) * (D.offWeight : ℝ) :=
                mul_le_mul_of_nonneg_right (exitRateAt_le_inv_sub_one P _ w) (Nat.cast_nonneg _)
            _ = (D.offWeight : ℝ) / ((p : ℝ) - 1) := by ring
        have h3 : 0 ≤ (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) :=
          mul_nonneg (Nat.cast_nonneg _) hlog_nn
        linarith only [hle_G, hG_le, h3, hb_nn]
    have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦ hpt τ
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hf_card] at hsum
    have hI_sum : (∑ τ : D.Φ, if τ ∈ I then (1 : ℝ) else 0) ≤ ((D.f : ℝ) / 2) * 2 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : (2 * I.card : ℝ) ≤ (D.f : ℝ) := by
        exact_mod_cast two_mul_card_smallPrimeNearStarts_le_f D hcop hpk
      linarith only [h2]
    have hring1 : (D.f : ℝ) * ((D.offWeight : ℝ) / ((p : ℝ) - 1) +
          (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) +
          2 * D.b / ((D.k : ℝ) * (p : ℝ))) =
        (D.f : ℝ) * (D.offWeight : ℝ) / ((p : ℝ) - 1) +
          (D.f : ℝ) * ((D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) +
            2 * D.b / ((D.k : ℝ) * (p : ℝ))) := by ring
    linarith only [hsum, hI_sum, hring1]
  have hring2 : (D.f : ℝ) * (D.x ^ 42 + (D.offWeight : ℝ)) / ((p : ℝ) - 1) =
      (D.f : ℝ) * D.x ^ 42 / ((p : ℝ) - 1) + (D.f : ℝ) * (D.offWeight : ℝ) / ((p : ℝ) - 1) := by
    ring
  have hring3 : ((D.f : ℝ) / 2) * (2 + Real.log (2 * D.b) / Real.log (p : ℝ)) =
      ((D.f : ℝ) / 2) * 2 + ((D.f : ℝ) / 2) * (Real.log (2 * D.b) / Real.log (p : ℝ)) := by
    ring
  linarith only [hfact_bound, hG_step1, hG_compl, hpm_bound, hring2, hring3]

/-- **Direct small-prime H.1 attainment (`3 ≤ p ≤ D.k`, `p ∉ h1BadPrimes P`, eqs. (12)–(13)):**
using the sparse disjoint matching `(I, J)` from `D.sparse` (`NearPairs.lean`), the start-restricted
Poincaré coupling engine (`exists_mem_powerOneMarginalImage_ge_of_exitRates_onStarts`), and the
no-carry factorial identity (`padicValNat_factorial_mul_pow_add_eq`), directly attains
`p ^ (-(D.exitSum P.exitFraction + h1ErrorEnvelope D (h1BadPrimes P) l p)) ≤ ‖v α‖` on
`powerOneMarginalImage TM l` with ZERO cyclic charts. -/
theorem exists_mem_powerOneMarginalImage_ge_of_smallPrime_coupling {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (hnot : (ι.prime : ℕ) ∉ h1BadPrimes P) (hpk : (ι.prime : ℕ) ≤ D.k)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[ι.prime])‖ = 1)
    {Ψ₁ Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[ι.prime]}
    (hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁) (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂)
    {c₁ c₂ b : Fin 5 → ℂ_[ι.prime]}
    (hc₁ : ∀ r : Fin 5, ‖c₁ r‖ ≤ 1) (hc₂ : ∀ r : Fin 5, ‖c₂ r‖ ≤ 1) (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    {t a : D.Φ → ℂ_[ι.prime]}
    (ht_norm : ∀ i : D.Φ, ‖t i‖ = ((ι.prime : ℕ) : ℝ) ^
      (-(ERH.cmFieldWord D.E ι.prime).radius ι.prime ((ERH.cmFieldWord_markEquiv D.E ι.prime).symm i)))
    (ha_norm :
      let incl := IsScalarTower.toAlgHom ℚ
        (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F)
      let w := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F))
      ∀ τ : D.Φ, ‖a τ‖ = ((ι.prime : ℕ) : ℝ) ^ (-exitRateAt P ι.prime (P.placeRow D.towerExp τ) w))
    {κ₀ : ℂ_[ι.prime]} (hκ_norm : ‖κ₀‖ = ((ι.prime : ℕ) : ℝ) ^ (1 - 1 / (((ι.prime : ℕ) : ℝ) - 1)))
    {A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp ι.prime)}
    (hP0 :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[ι.prime] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1)
    (hderiv :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[ι.prime] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      ∀ j : D.Φ,
        MvPowerSeries.pderiv (Sum.inr j) ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime]) *
            (Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))
    (hchar :
      let diagSubst : D.Φ × Fin 5 → MvPowerSeries D.Φ ℂ_[ι.prime] :=
        fun y ↦ b y.2 • MvPowerSeries.X y.1
      ∀ l₂ : D.Φ →₀ ℕ, MvPowerSeries.coeff l₂ (Ψ₂.subst diagSubst) =
        (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[ι.prime]))
    (hα_near : ∀ i ∈ smallPrimeNearStarts D ι.prime,
      IsLeastDegUnitModMax
        ((evalYZero (A (smallPrimeNearTarget D ι.prime i))).rescale
          (fun x ↦ if x ∈ smallPrimeNearStarts D ι.prime then (1 : New.valRingCp ι.prime) else 0))
        (Finsupp.single i ((ι.prime : ℕ) ^ smallPrimeNearExp D ι.prime i))) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D (h1BadPrimes P) l ι.prime)) ≤ ‖v α‖ := by
  have hp3 : 3 ≤ (ι.prime : ℕ) := three_le_of_notMem_h1BadPrimes P ι.prime.prop hnot
  have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
    coprime_q₁_of_notMem_h1BadPrimes P D.towerExp ι.prime.prop hnot
  have hp_gt1 : (1 : ℝ) < ((ι.prime : ℕ) : ℝ) := mod_cast ι.prime.prop.one_lt
  let incl := IsScalarTower.toAlgHom ℚ
    (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F)
  let w := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F))
  let G (τ : D.Φ) : ℝ := exitRateAt P ι.prime (P.placeRow D.towerExp τ) w
  let ρ (τ : D.Φ) : ℝ :=
    (ERH.cmFieldWord D.E ι.prime).radius ι.prime ((ERH.cmFieldWord_markEquiv D.E ι.prime).symm τ)
  have hGρ (τ : D.Φ) : G τ = 1 / (((ι.prime : ℕ) : ℝ) - 1) - ρ τ :=
    exitRateAt_eq_one_div_sub_radius D ι hι hnot τ
  let I : Finset D.Φ := smallPrimeNearStarts D ι.prime
  let J : Finset D.Φ := smallPrimeNearTargets D ι.prime
  have hdisj : Disjoint I J := disjoint_smallPrimeNearStarts_targets D hcop hpk
  have hinj : Set.InjOn (smallPrimeNearTarget D ι.prime) (I : Set D.Φ) :=
    smallPrimeNearTarget_injOn D hcop hpk
  let srcOf (j : D.Φ) : D.Φ :=
    if hj : j ∈ J then Classical.choose (Finset.mem_image.1 hj) else j
  have hsrc_mem {j : D.Φ} (hj : j ∈ J) : srcOf j ∈ I := by
    simp only [srcOf, hj, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.mem_image.1 hj)).1
  have hsrc_tgt {j : D.Φ} (hj : j ∈ J) : smallPrimeNearTarget D ι.prime (srcOf j) = j := by
    simp only [srcOf, hj, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.mem_image.1 hj)).2
  have hsrc_of_tgt {i : D.Φ} (hi : i ∈ I) : srcOf (smallPrimeNearTarget D ι.prime i) = i := by
    have hj : smallPrimeNearTarget D ι.prime i ∈ J := Finset.mem_image_of_mem _ hi
    exact hinj (hsrc_mem hj) hi (hsrc_tgt hj)
  let V : D.Φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦
    if j ∈ J then l (srcOf j) / (ι.prime : ℕ) ^ smallPrimeNearExp D ι.prime (srcOf j) else 0
  let α : D.Φ → D.Φ →₀ ℕ := fun j ↦
    if j ∈ J then Finsupp.single (srcOf j) ((ι.prime : ℕ) ^ smallPrimeNearExp D ι.prime (srcOf j))
    else 0
  have hV_notMem (τ : D.Φ) (hτ : τ ∉ J) : V τ = 0 := by simp [V, hτ]
  have hV_target (i : D.Φ) (hi : i ∈ I) :
      V (smallPrimeNearTarget D ι.prime i) =
        l i / (ι.prime : ℕ) ^ smallPrimeNearExp D ι.prime i := by
    have hj : smallPrimeNearTarget D ι.prime i ∈ J := Finset.mem_image_of_mem _ hi
    simp only [V, Finsupp.equivFunOnFinite_symm_apply_apply, hj, ↓reduceIte, hsrc_of_tgt hi]
  have hV_supp : V.support ⊆ J := fun j hj ↦ by
    by_contra hnotJ; exact Finsupp.mem_support_iff.1 hj (hV_notMem j hnotJ)
  have hsupp : ∀ j ∈ V.support, ∀ i ∈ (α j).support, i ∈ I := fun j hj i hi ↦ by
    have hjJ : j ∈ J := hV_supp hj
    have hi_eq : i = srcOf j := by
      simp only [α, hjJ, ↓reduceIte] at hi
      exact Finset.mem_singleton.1 (Finsupp.support_single_subset hi)
    exact hi_eq ▸ hsrc_mem hjJ
  have hα_starts : ∀ j ∈ V.support,
      IsLeastDegUnitModMax
        ((evalYZero (A j)).rescale (fun x ↦ if x ∈ I then (1 : New.valRingCp ι.prime) else 0))
        (α j) := by
    intro j hj
    have hjJ : j ∈ J := hV_supp hj
    simp only [α, hjJ, ↓reduceIte]
    have h1 := hα_near (srcOf j) (hsrc_mem hjJ)
    rwa [hsrc_tgt hjJ] at h1
  let U : D.Φ →₀ ℕ := ∑ j ∈ V.support, V j • α j
  have hU_apply (τ : D.Φ) :
      U τ = if τ ∈ I then
        (l τ / (ι.prime : ℕ) ^ smallPrimeNearExp D ι.prime τ) *
          (ι.prime : ℕ) ^ smallPrimeNearExp D ι.prime τ
      else 0 := by
    have hsum_eval : U τ = ∑ j ∈ V.support, V j * (α j) τ := by
      change (∑ j ∈ V.support, V j • α j) τ = _
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hsum_eval]
    by_cases hτI : τ ∈ I
    · rw [ite_eq_left hτI]
      let j₀ := smallPrimeNearTarget D ι.prime τ
      have hj₀J : j₀ ∈ J := Finset.mem_image_of_mem _ hτI
      have hj₀_src : srcOf j₀ = τ := hsrc_of_tgt hτI
      by_cases hj₀V : j₀ ∈ V.support
      · rw [Finset.sum_eq_single j₀]
        · simp only [V, α, Finsupp.equivFunOnFinite_symm_apply_apply, hj₀J, ↓reduceIte,
            hj₀_src, Finsupp.single_eq_same]
        · intro j hj hne
          have hjJ : j ∈ J := hV_supp hj
          have hsrc_ne : srcOf j ≠ τ := fun heq ↦ hne (by rw [← hsrc_tgt hjJ, heq])
          simp [α, hjJ, hsrc_ne]
        · intro hnotV; exact absurd hj₀V hnotV
      · have hV0 : V j₀ = 0 := Finsupp.notMem_support_iff.1 hj₀V
        have hdiv0 : l τ / (ι.prime : ℕ) ^ smallPrimeNearExp D ι.prime τ = 0 :=
          (hV_target τ hτI).symm.trans hV0
        rw [hdiv0, zero_mul]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjJ : j ∈ J := hV_supp hj
        have hne : j ≠ j₀ := fun heq ↦ hj₀V (heq ▸ hj)
        have hsrc_ne : srcOf j ≠ τ := fun heq ↦ hne (by rw [← hsrc_tgt hjJ, heq])
        simp [α, hjJ, hsrc_ne]
    · rw [ite_eq_right hτI]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjJ : j ∈ J := hV_supp hj
      have hsrc_ne : srcOf j ≠ τ := fun heq ↦ hτI (heq ▸ hsrc_mem hjJ)
      simp [α, hjJ, hsrc_ne]
  have hl_le_2b (τ : D.Φ) : l τ ≤ 2 * D.natB := by
    have h1 : (D.weight τ : ℝ) ≤ D.b := D.weight_le_b τ
    have h2 : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
    have h3 : (l τ : ℝ) ≤ 2 * (D.natB : ℝ) := by rw [D.cast_natB]; linarith [(hl τ).2]
    exact_mod_cast h3
  have hUV_le (τ : D.Φ) : U τ + V τ ≤ l τ := by
    by_cases hτI : τ ∈ I
    · have hnotJ : τ ∉ J := Finset.disjoint_left.1 hdisj hτI
      rw [hU_apply τ, ite_eq_left hτI, hV_notMem τ hnotJ, add_zero]
      exact Nat.div_mul_le_self (l τ) _
    · rw [hU_apply τ, ite_eq_right hτI, zero_add]
      by_cases hτJ : τ ∈ J
      · simp only [V, Finsupp.equivFunOnFinite_symm_apply_apply, hτJ, ↓reduceIte]
        have hnp := isNearPair_of_mem_smallPrimeNearStarts D ι.prime (hsrc_mem hτJ)
        have hpe3 : 3 ≤ (ι.prime : ℕ) ^ smallPrimeNearExp D ι.prime (srcOf τ) :=
          le_trans hp3 (Nat.le_self_pow hnp.pos.ne' (ι.prime : ℕ))
        have hdiv_le : l (srcOf τ) / (ι.prime : ℕ) ^ smallPrimeNearExp D ι.prime (srcOf τ) ≤
            D.natB := by
          have h1 := Nat.div_le_div_left hpe3 (by positivity : 0 < 3) (a := l (srcOf τ))
          have h2 : l (srcOf τ) / 3 ≤ (2 * D.natB) / 3 := Nat.div_le_div_right (hl_le_2b (srcOf τ))
          omega
        have hτb : τ ∈ D.bPlaces := smallPrimeNearTargets_subset_bPlaces D ι.prime hτJ
        have hwt : D.weight τ = D.natB := by rw [D.weight_eq, ite_eq_left hτb]
        have hlo : D.natB ≤ l τ := by exact_mod_cast (hwt ▸ (hl τ).1 : (D.natB : ℝ) ≤ l τ)
        exact hdiv_le.trans hlo
      · rw [hV_notMem τ hτJ]; exact Nat.zero_le _
  let l₂ : D.Φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun τ ↦ l τ - (U τ + V τ)
  have hl_split (τ : D.Φ) : U τ + V τ + l₂ τ = l τ := by
    simp only [l₂, Finsupp.equivFunOnFinite_symm_apply_apply]
    exact Nat.add_sub_of_le (hUV_le τ)
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_exitRates_onStarts
    (p := ι.prime) hp3 TM hU0 hΨ₁ hΨ₂ hc₁ hc₂ hb ht_norm hκ_norm hP0 hderiv ha_norm hGρ hchar
    l I V l₂ α hsupp hα_starts hl_split
  exact ⟨v, α', hv, le_trans (Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg
    (smallPrime_nearPair_exponent_le hl ι hι hnot hpk V U l₂ hU_apply hV_notMem hV_target
      hl_split))) hge⟩

end SmallPrimeRegime

/-! ## §6. Unified off-level H.1 attainment & `AllDataH1LocalFormalModuleBound` constructor -/

section UnifiedOffLevel

/-- **Complete minimal off-level local formal-group interface (`H1LocalFormalData`):**
packages the exact minimal 5-copy formal-module inputs required from Team E T8 (`erh-17`/`erh-13`)
on ONE `ERH.ThetaModel P D.towerExp` across all four off-level regimes:
1. `p ∈ h1BadPrimes P = insert P.d P.q₀.primeFactors`: 5-copy character element realizing the
   physical `CarryWeight.radius` valuation of `PhysicalCharacterValuation.lean` +
   `ExitFractionCarryRadius.lean`;
2. `3 ≤ p ≤ D.k`, `p ∉ h1BadPrimes P`: 5-copy character + start-restricted Poincaré coupling on
   the sparse near-pair matching `smallPrimeNearStarts D p`;
3. `D.k < p`, `p ∉ h1BadPrimes P` (`D.k < p ≤ 2 * D.natB` and `p > 2 * D.natB`):
   `DirectLargePrimeData D TM l p` (`H1Allocation.lean`). -/
structure H1LocalFormalData (D : New.Data P) (TM : ERH.ThetaModel P D.towerExp)
    (l : D.Φ → ℕ) : Prop where
  /-- Bad primes `p ∈ h1BadPrimes P`: normalized frame + 5-copy character realizing the exact
  all-prime `CarryWeight.radius` norm from `PhysicalCharacterValuation.lean`. -/
  badPrime : ∀ ι : New.PrimePadicIso,
    (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
    (ι.prime : ℕ) ∈ h1BadPrimes P →
    letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[ι.prime])‖ = 1 ∧
    ∃ (Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[ι.prime]) (b : Fin 5 → ℂ_[ι.prime])
      (a : D.Φ → ℂ_[ι.prime]),
      IsFiveCopyFormalElem (D := D) TM Ψ₂ ∧
      (∀ r : Fin 5, ‖b r‖ ≤ 1) ∧
      (∀ τ : D.Φ,
        let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
        let r : ℕ := wE.asIdeal.inertiaDeg ℤ
        let ram : ℕ := wE.asIdeal.ramificationIdx ℤ
        ‖a τ‖ = ((ι.prime : ℕ) : ℝ) ^
          (-(1 / (((ι.prime : ℕ) : ℝ) - 1) -
            ((New.CarryWeight.radius ι.prime r
              (Tate.CarryWeightMinimum.rowCost (cmRowOccupancy P D.towerExp ι.prime τ) ram) 0 : ℚ) :
              ℝ)))) ∧
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l)
        (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
          b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[ι.prime])) =
        (∏ τ : D.Φ, a τ ^ l τ) / ((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[ι.prime])
  /-- Small odd unramified primes `3 ≤ p ≤ D.k`, `p ∉ h1BadPrimes P`: 5-copy character +
  start-restricted Poincaré coupling on `smallPrimeNearStarts D p`. -/
  smallPrime : ∀ ι : New.PrimePadicIso,
    (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
    (ι.prime : ℕ) ∉ h1BadPrimes P → (ι.prime : ℕ) ≤ D.k →
    letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[ι.prime])‖ = 1 ∧
    ∃ (Ψ₁ Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[ι.prime]) (c₁ c₂ b : Fin 5 → ℂ_[ι.prime])
      (t a : D.Φ → ℂ_[ι.prime]) (κ₀ : ℂ_[ι.prime])
      (A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp ι.prime)),
      IsFiveCopyFormalElem (D := D) TM Ψ₁ ∧
      IsFiveCopyFormalElem (D := D) TM Ψ₂ ∧
      (∀ r : Fin 5, ‖c₁ r‖ ≤ 1) ∧ (∀ r : Fin 5, ‖c₂ r‖ ≤ 1) ∧ (∀ r : Fin 5, ‖b r‖ ≤ 1) ∧
      (∀ i : D.Φ, ‖t i‖ = ((ι.prime : ℕ) : ℝ) ^
        (-(ERH.cmFieldWord D.E ι.prime).radius ι.prime
          ((ERH.cmFieldWord_markEquiv D.E ι.prime).symm i))) ∧
      (let incl := IsScalarTower.toAlgHom ℚ
          (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F);
        let w := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F));
        ∀ τ : D.Φ, ‖a τ‖ = ((ι.prime : ℕ) : ℝ) ^
          (-exitRateAt P ι.prime (P.placeRow D.towerExp τ) w)) ∧
      ‖κ₀‖ = ((ι.prime : ℕ) : ℝ) ^ (1 - 1 / (((ι.prime : ℕ) : ℝ) - 1)) ∧
      (let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[ι.prime] :=
          fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1);
        evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1 ∧
        ∀ j : D.Φ, MvPowerSeries.pderiv (Sum.inr j)
            ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime]) *
            ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))) ∧
      (∀ l₂ : D.Φ →₀ ℕ, MvPowerSeries.coeff l₂
          (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
            b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[ι.prime])) =
        (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[ι.prime])) ∧
      (∀ i ∈ smallPrimeNearStarts D ι.prime,
        IsLeastDegUnitModMax
          ((evalYZero (A (smallPrimeNearTarget D ι.prime i))).rescale
            (fun x ↦ if x ∈ smallPrimeNearStarts D ι.prime then (1 : New.valRingCp ι.prime) else 0))
          (Finsupp.single i ((ι.prime : ℕ) ^ smallPrimeNearExp D ι.prime i)))
  /-- Large unramified primes `p > D.k`, `p ∉ h1BadPrimes P`: `DirectLargePrimeData`
  (`H1Allocation.lean`, covering both `D.k < p ≤ 2 * D.natB` and `p > 2 * D.natB`). -/
  largePrime : ∀ ι : New.PrimePadicIso,
    (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
    (ι.prime : ℕ) ∉ h1BadPrimes P → D.k < (ι.prime : ℕ) →
    letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    DirectLargePrimeData D TM l ι.prime

/-- **Complete four-regime off-level attainment theorem:**
from `H1LocalFormalData D TM l`, discharges EVERY off-level reading `ι` against
`D.exitSum P.exitFraction + h1ErrorEnvelope D (h1BadPrimes P) l ι.prime`. -/
theorem H1LocalFormalData.attained_offLevel {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (hdata : H1LocalFormalData D TM l)
    (ι : New.PrimePadicIso) (h0 : (ι.prime : ℕ) ≠ D.levelPrime 0)
    (h1 : (ι.prime : ℕ) ≠ D.levelPrime 1) :
    letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D (h1BadPrimes P) l ι.prime)) ≤ ‖v α‖ := by
  let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
  by_cases hbad : (ι.prime : ℕ) ∈ h1BadPrimes P
  · obtain ⟨hU0, Ψ₂, b, a, hΨ₂, hb, ha, hchar⟩ := hdata.badPrime ι h0 h1 hbad
    exact exists_mem_powerOneMarginalImage_ge_of_badPrime_carryRadius TM hl ι rfl hbad
      hU0 hΨ₂ hb ha hchar
  · by_cases hpk : (ι.prime : ℕ) ≤ D.k
    · obtain ⟨hU0, Ψ₁, Ψ₂, c₁, c₂, b, t, a, κ₀, A, hΨ₁, hΨ₂, hc₁, hc₂, hb, ht, ha, hκ,
        ⟨hP0, hderiv⟩, hchar, hα_near⟩ := hdata.smallPrime ι h0 h1 hbad hpk
      exact exists_mem_powerOneMarginalImage_ge_of_smallPrime_coupling TM hl ι rfl hbad hpk
        hU0 hΨ₁ hΨ₂ hc₁ hc₂ hb ht ha hκ hP0 hderiv hchar hα_near
    · have hkp : D.k < (ι.prime : ℕ) := Nat.lt_of_not_ge hpk
      exact DirectLargePrimeData.exists_marginal hl ι rfl hkp hbad
        (hdata.largePrime ι h0 h1 hbad hkp)

/-- **`H1FormalModuleAttainment` from `H1LocalFormalData`:** discharges level primes
unconditionally, sets `F = galoisClosureC P.F`, `h = D.exitSum P.exitFraction`,
`S_bad = h1BadPrimes P`, and discharges all four off-level regimes via
`H1LocalFormalData.attained_offLevel`. -/
def H1FormalModuleAttainment.ofLocalFormalData {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (hdata : H1LocalFormalData D TM l) :
    H1FormalModuleAttainment (D := D) TM l :=
  H1FormalModuleAttainment.of_h1ErrorEnvelope TM hl (New.galoisClosureC P.F)
    (D.exitSum P.exitFraction)
    (D.exitSum_nonneg (New.Data.isExitWeight_exitFraction P))
    (D.two_mul_sum_avg_exitSum_le (New.Data.isExitWeight_exitFraction P))
    (h1BadPrimes P) (h1BadPrimes_prime P) (sum_log_add_card_h1BadPrimes_le P)
    (hdata.attained_offLevel hl)

/-- **`H1LocalFormalModuleBound` from `H1LocalFormalData`:** complete single-datum H.1 bound
discharging level primes, Chebyshev budget, and all four off-level regimes. -/
def H1LocalFormalModuleBound.ofLocalFormalData {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (hdata : H1LocalFormalData D TM l) :
    H1LocalFormalModuleBound (D := D) TM l :=
  H1LocalFormalModuleBound.of_h1ErrorEnvelope_offLevel TM hl (New.galoisClosureC P.F)
    (D.exitSum P.exitFraction)
    (D.exitSum_nonneg (New.Data.isExitWeight_exitFraction P))
    (D.two_mul_sum_avg_exitSum_le (New.Data.isExitWeight_exitFraction P))
    (h1BadPrimes P) (h1BadPrimes_prime P) (sum_log_add_card_h1BadPrimes_le P)
    (hdata.attained_offLevel hl)

/-- **Endpoint H.1 supplier (`AllDataH1LocalFormalModuleBound TM`) from `H1LocalFormalData`:**
plugs directly into `ERH.lowerWitness_of_thetaModel_geometricSuppliers` (`EndpointInputs.lean`),
eliminating ALL five chart-data structures (`FixedSupportChartData`, `AuxPrimeChartData`,
`SmallPrimeChartData`, `LargePrimeMidChartData`, `LargePrimeHighChartData`)! -/
theorem allDataH1LocalFormalModuleBound_of_localFormalData
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_all : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42) →
      H1LocalFormalData D (TM D.towerExp) l) :
    AllDataH1LocalFormalModuleBound TM := fun D l hl ↦
  ⟨H1LocalFormalModuleBound.ofLocalFormalData (TM D.towerExp) hl (h_all D l hl)⟩

end UnifiedOffLevel

/-! ## §7. Direct all-bad-prime `DirectBadSupportData` bridge from `ExitFractionCarryRadius`
into `H1Allocation` & `H1CubicalCharacterBridge` (all `p ∈ insert P.d P.q₀.primeFactors`,
including `p = 2`, `p = 3`, `p ∣ discr kBase`, `p ∣ P.q₀`, and `p = P.d`, arbitrary `ram ≥ 1`) -/

section BadSupportCarryRadiusBridge

/-- Every admissible datum has at least one light place `τ_off ∉ D.bPlaces`. -/
lemma exists_notMem_bPlaces (D : New.Data P) : ∃ τ : D.Φ, τ ∉ D.bPlaces := by
  have hcard_le : D.bPlaces.card ≤ New.towerDeg D.towerExp := by
    have hq0_pos : 0 < P.q₀ := Nat.pos_of_ne_zero (NeZero.ne P.q₀)
    have hq1_eq : D.q₁ = P.q₀ * New.towerDeg D.towerExp := rfl
    let f : {τ : D.Φ // τ ∈ D.bPlaces} → Fin (New.towerDeg D.towerExp) := fun τ ↦
      ⟨(P.placeCoord D.towerExp τ.1).val.val / P.q₀, by
        have hlt : (P.placeCoord D.towerExp τ.1).val.val < P.q₀ * New.towerDeg D.towerExp :=
          ZMod.val_lt _
        exact (Nat.div_lt_iff_lt_mul hq0_pos).2 (by rw [mul_comm]; exact hlt)⟩
    have hf_inj : Function.Injective f := by
      intro τ₁ τ₂ h
      have hdiv : (P.placeCoord D.towerExp τ₁.1).val.val / P.q₀ =
          (P.placeCoord D.towerExp τ₂.1).val.val / P.q₀ := congrArg Fin.val h
      have hmod : (P.placeCoord D.towerExp τ₁.1).val.val % P.q₀ =
          (P.placeCoord D.towerExp τ₂.1).val.val % P.q₀ := by
        have hcl := (D.placeClass_of_mem_bPlaces τ₁.1 τ₁.2).trans
          (D.placeClass_of_mem_bPlaces τ₂.1 τ₂.2).symm
        have hval := congrArg (fun u : (ZMod P.q₀)ˣ ↦ u.val.val) hcl
        have hred (τ : D.Φ) :
            ((P.placeClass (P.q₀.dvd_mul_right (New.towerDeg D.towerExp)) τ : (ZMod P.q₀)ˣ).val).val =
              (P.placeCoord D.towerExp τ).val.val % P.q₀ := by
          have hx : ((P.placeCoord D.towerExp τ : (ZMod D.q₁)ˣ) : ZMod D.q₁) =
              ((P.placeCoord D.towerExp τ).val.val : ZMod D.q₁) :=
            (ZMod.natCast_zmod_val _).symm
          change (ZMod.castHom (P.q₀.dvd_mul_right (New.towerDeg D.towerExp)) (ZMod P.q₀)
            ((P.placeCoord D.towerExp τ : (ZMod D.q₁)ˣ) : ZMod D.q₁)).val = _
          conv_lhs => rw [hx, map_natCast, ZMod.val_natCast]
        rwa [hred τ₁.1, hred τ₂.1] at hval
      have hval_eq : (P.placeCoord D.towerExp τ₁.1).val.val =
          (P.placeCoord D.towerExp τ₂.1).val.val := by
        rw [← Nat.div_add_mod (P.placeCoord D.towerExp τ₁.1).val.val P.q₀,
          ← Nat.div_add_mod (P.placeCoord D.towerExp τ₂.1).val.val P.q₀, hdiv, hmod]
      have hcoord : P.placeCoord D.towerExp τ₁.1 = P.placeCoord D.towerExp τ₂.1 :=
        Units.ext (ZMod.val_injective _ hval_eq)
      have hrow : P.placeRow D.towerExp τ₁.1 = P.placeRow D.towerExp τ₂.1 :=
        (D.placeRow_of_mem_bPlaces τ₁.1 τ₁.2).trans (D.placeRow_of_mem_bPlaces τ₂.1 τ₂.2).symm
      exact Subtype.ext (P.placeRow_placeCoord_injective D.towerExp (Prod.ext hrow hcoord))
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
  have htot_ge2 : 2 ≤ P.q₀.totient := by
    have h6 : 6 ∣ P.q₀ :=
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) P.two_dvd_q₀ P.three_dvd_q₀)
    have hdiv : Nat.totient 6 ∣ P.q₀.totient := Nat.totient_dvd_of_dvd h6
    have hpos : 0 < P.q₀.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne P.q₀))
    have hle := Nat.le_of_dvd hpos hdiv
    simpa [show Nat.totient 6 = 2 by decide] using hle
  have htd_pos : 0 < New.towerDeg D.towerExp := by
    rw [New.towerDeg_eq, New.l₀]; positivity
  have hfin_pos : 0 < Module.finrank (New.abelianSubfield kBase) kBase := Module.finrank_pos
  have hcard_lt : D.bPlaces.card < Fintype.card D.Φ := by
    have hf : Fintype.card D.Φ =
        Module.finrank (New.abelianSubfield kBase) kBase * (New.towerDeg D.towerExp * P.q₀.totient) :=
      P.numInfPlaces_E D.towerExp
    rw [hf]
    have h1 : New.towerDeg D.towerExp < New.towerDeg D.towerExp * P.q₀.totient :=
      lt_mul_of_one_lt_right htd_pos (by omega)
    have h2 : New.towerDeg D.towerExp * P.q₀.totient ≤
        Module.finrank (New.abelianSubfield kBase) kBase * (New.towerDeg D.towerExp * P.q₀.totient) :=
      Nat.le_mul_of_pos_left _ hfin_pos
    omega
  by_contra h
  push Not at h
  have huniv : D.bPlaces = Finset.univ := Finset.eq_univ_iff_forall.2 h
  rw [huniv, Finset.card_univ] at hcard_lt
  exact lt_irrefl _ hcard_lt

/-- **All-bad-prime `DirectBadSupportData` constructor from a 5-copy character element at the
physical `CarryWeight.radius` norm (`PhysicalCharacterValuation.lean` + `ExitFractionCarryRadius.lean`):**
for EVERY bad prime reading `ι` (`(ι.prime : ℕ) ∈ insert P.d P.q₀.primeFactors`, including `p = 2`,
`p = 3`, `p ∣ discr kBase`, `p ∣ P.q₀`, and `p = P.d`, with ARBITRARY ramification index `ram ≥ 1`),
discharges `w`, `pr`, `hw0`, `hw_nn`, `hw_le`, `h_no_hh`, and `h_exit_le` unconditionally! -/
theorem DirectBadSupportData.of_carryRadius {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ}
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (hbad : (ι.prime : ℕ) ∈ insert P.d P.q₀.primeFactors)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[ι.prime])‖ = 1)
    {Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[ι.prime]}
    (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂)
    {b : Fin 5 → ℂ_[ι.prime]} (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    {a : D.Φ → ℂ_[ι.prime]}
    (ha : ∀ τ : D.Φ,
      let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
      let r : ℕ := wE.asIdeal.inertiaDeg ℤ
      let ram : ℕ := wE.asIdeal.ramificationIdx ℤ
      ‖a τ‖ = ((ι.prime : ℕ) : ℝ) ^
        (-(1 / (((ι.prime : ℕ) : ℝ) - 1) -
          ((New.CarryWeight.radius ι.prime r
            (Tate.CarryWeightMinimum.rowCost (cmRowOccupancy P D.towerExp ι.prime τ) ram) 0 : ℚ) :
            ℝ))))
    (hchar :
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l)
        (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
          b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[ι.prime])) =
        (∏ τ : D.Φ, a τ ^ l τ) / ((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[ι.prime])) :
    DirectBadSupportData D TM l ι.prime
      (D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F))) := by
  let incl := IsScalarTower.toAlgHom ℚ
    (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F)
  let w_place := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F))
  let w_wt (τ : D.Φ) (n : ℕ) : ℝ := P.exitFractionAt ι.prime n (P.placeRow D.towerExp τ) w_place
  obtain ⟨τ_off, hτ_off⟩ := exists_notMem_bPlaces D
  have ha_w (τ : D.Φ) : ‖a τ‖ = ((ι.prime : ℕ) : ℝ) ^
      (-∑' n : ℕ, w_wt τ n * (((ι.prime : ℕ) : ℝ)⁻¹) ^ n) := by
    have hrad := one_div_sub_carryWeightRadius_eq_tsum_exitFractionAt P D.towerExp ι hι τ
    dsimp only at hrad
    have htsum : (∑' n : ℕ, w_wt τ n * (((ι.prime : ℕ) : ℝ)⁻¹) ^ n) =
        ∑' n : ℕ, P.exitFractionAt ι.prime n (P.placeRow D.towerExp τ) w_place /
          ((ι.prime : ℕ) : ℝ) ^ n :=
      tsum_congr fun n ↦ by simp only [w_wt, div_eq_mul_inv, inv_pow]
    rw [htsum, ← hrad]
    exact ha τ
  have hnorm : ((ι.prime : ℕ) : ℝ) ^
      (-∑ τ : D.Φ, (∑' n : ℕ, w_wt τ n * (((ι.prime : ℕ) : ℝ)⁻¹) ^ n) * (l τ : ℝ)) ≤
      ‖((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[ι.prime]) *
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l)
          (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
            b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[ι.prime]))‖ := by
    have hp_pos : (0 : ℝ) < (ι.prime : ℕ) := Nat.cast_pos.2 ι.prime.prop.pos
    have hfact_ne : (((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[ι.prime])) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _).ne'
    rw [hchar, mul_div_cancel₀ _ hfact_ne, norm_prod]
    simp_rw [norm_pow, ha_w]
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp_pos]
    refine le_of_eq (Finset.prod_congr rfl fun τ _ ↦ ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  refine ⟨hU0, w_wt, fun _ _ ↦ τ_off, Ψ₂, b,
    fun τ ↦ P.exitFractionAt_zero ι.prime (P.placeRow D.towerExp τ) w_place,
    fun τ n ↦ P.exitFractionAt_nonneg ι.prime n (P.placeRow D.towerExp τ) w_place,
    fun τ n ↦ P.exitFractionAt_le_one ι.prime n (P.placeRow D.towerExp τ) w_place,
    fun _ _ _ _ ↦ hτ_off, hΨ₂, hb, hnorm, ?_⟩
  rw [exitSum_exitFraction_eq_sum_tsum D ι]
  have hwt_off : D.weight τ_off = D.offWeight := by rw [D.weight_eq, ite_eq_right hτ_off]; rfl
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  by_cases hτ : τ ∈ D.bPlaces
  · refine le_of_eq (tsum_congr fun n ↦ ?_)
    by_cases hn0 : n = 0
    · subst hn0
      simp only [w_wt, New.Parameters.exitFraction, P.exitFractionAt_zero, zero_mul]
    · have hw_eq : w_wt τ n = P.exitFraction ι.prime n w_place := by
        simp only [w_wt, New.Parameters.exitFraction, D.placeRow_of_mem_bPlaces τ hτ]
      have hptn := partnerWeightAtDeg_eq_offWeight_of_mem_h1BadPrimes D hbad
        (Nat.pos_of_ne_zero hn0)
        ((New.FinPlace.comap (P.toMaxReal P.basePlace) w_place).asIdeal.inertiaDeg ℤ) hτ
      rw [hw_eq, hwt_off, hptn]
  · have hzero : (∑' n : ℕ, w_wt τ n *
        ((D.weight τ : ℝ) / ((ι.prime : ℕ) : ℝ) ^ n - (D.weight τ_off : ℝ))⁺) = 0 := by
      have hfn (n : ℕ) : w_wt τ n *
          ((D.weight τ : ℝ) / ((ι.prime : ℕ) : ℝ) ^ n - (D.weight τ_off : ℝ))⁺ = 0 := by
        by_cases hn0 : n = 0
        · subst hn0; simp only [w_wt, P.exitFractionAt_zero, zero_mul]
        · have hwt_τ : D.weight τ = D.offWeight := by rw [D.weight_eq, ite_eq_right hτ]; rfl
          have hpow : (1 : ℝ) ≤ ((ι.prime : ℕ) : ℝ) ^ n :=
            one_le_pow₀ (mod_cast ι.prime.prop.one_le)
          have hle : (D.offWeight : ℝ) / ((ι.prime : ℕ) : ℝ) ^ n ≤ (D.offWeight : ℝ) :=
            div_le_self (Nat.cast_nonneg _) hpow
          have hpos0 : ((D.weight τ : ℝ) / ((ι.prime : ℕ) : ℝ) ^ n - (D.weight τ_off : ℝ))⁺ = 0 := by
            rw [hwt_τ, hwt_off, posPart_eq_zero]; linarith
          rw [hpos0, mul_zero]
      simp only [hfn, tsum_zero]
    rw [hzero]
    exact tsum_nonneg fun n ↦
      mul_nonneg (P.exitFractionAt_nonneg ι.prime n P.basePlace w_place) (posPart_nonneg _)

/-- **All-bad-prime `DirectBadSupportData` constructor from a cubical frame + integral series `G`
realizing the exact `CarryWeight.radius` norm (`FiveCopyFromCube` + `ExitFractionCarryRadius`):**
discharges EVERY bad prime `p ∈ insert P.d P.q₀.primeFactors` (including `p = 2`, `p = 3`,
`p ∣ discr kBase`, `p ∣ P.q₀`, and `p = P.d`, arbitrary `ram ≥ 1`) with ZERO `w`, ZERO `pr`,
ZERO `h_no_hh`, and ZERO `h_exit_le`. -/
theorem DirectBadSupportData.of_cubicalFrame_carryRadius {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ}
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (hbad : (ι.prime : ℕ) ∈ insert P.d P.q₀.primeFactors)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[ι.prime])‖ = 1)
    (H : HasCubicalFrameAt TM ι.prime) (G : MvPowerSeries D.Φ (New.valRingCp ι.prime))
    {a : D.Φ → ℂ_[ι.prime]}
    (ha : ∀ τ : D.Φ,
      let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
      let r : ℕ := wE.asIdeal.inertiaDeg ℤ
      let ram : ℕ := wE.asIdeal.ramificationIdx ℤ
      ‖a τ‖ = ((ι.prime : ℕ) : ℝ) ^
        (-(1 / (((ι.prime : ℕ) : ℝ) - 1) -
          ((New.CarryWeight.radius ι.prime r
            (Tate.CarryWeightMinimum.rowCost (cmRowOccupancy P D.towerExp ι.prime τ) ram) 0 : ℚ) :
            ℝ))))
    (hdiv :
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l)
        ((G.map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime])).subst
          (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))) =
        (∏ τ : D.Φ, a τ ^ l τ) / ((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[ι.prime])) :
    DirectBadSupportData D TM l ι.prime
      (D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F))) := by
  obtain ⟨Ψ₂, b, hΨ₂, hb, hsub⟩ := exists_fiveCopy_of_integral TM hU0 H G
  exact DirectBadSupportData.of_carryRadius ι hι hbad hU0 hΨ₂ hb ha (by rw [hsub]; exact hdiv)

/-- **All-data H.1 supplier (`AllDataH1LocalFormalModuleBound TM`) consuming
`DirectBadSupportData.of_cubicalFrame_carryRadius` at ALL bad primes `p ∈ insert P.d P.q₀.primeFactors`
together with `DirectSmallPrimeData` & `DirectLargePrimeData`:**
plugs directly into `H1Allocation.allDataH1LocalFormalModuleBound_of_fiveCopyEngines`! -/
theorem allDataH1LocalFormalModuleBound_of_cubicalFrame_carryRadius
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_all : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      (∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∈ insert P.d P.q₀.primeFactors →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        ‖(New.ιₚ ((TM D.towerExp).K.val
            (MvPowerSeries.constantCoeff (TM D.towerExp).U)) : ℂ_[ι.prime])‖ = 1 ∧
        HasCubicalFrameAt (TM D.towerExp) ι.prime ∧
        ∃ (G : MvPowerSeries D.Φ (New.valRingCp ι.prime))
          (a : D.Φ → ℂ_[ι.prime]),
          (∀ τ : D.Φ,
            let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
            let r : ℕ := wE.asIdeal.inertiaDeg ℤ
            let ram : ℕ := wE.asIdeal.ramificationIdx ℤ
            ‖a τ‖ = ((ι.prime : ℕ) : ℝ) ^
              (-(1 / (((ι.prime : ℕ) : ℝ) - 1) -
                ((New.CarryWeight.radius ι.prime r
                  (Tate.CarryWeightMinimum.rowCost (cmRowOccupancy P D.towerExp ι.prime τ) ram) 0 :
                  ℚ) : ℝ)))) ∧
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l)
            ((G.map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime])).subst
              (fun τ ↦ ((TM D.towerExp).X τ).map
                (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom))) =
            (∏ τ : D.Φ, a τ ^ l τ) / ((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[ι.prime])) ∧
      (∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → (ι.prime : ℕ) ≤ D.k →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        DirectSmallPrimeData D (TM D.towerExp) l ι.prime) ∧
      (∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → D.k < (ι.prime : ℕ) →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        DirectLargePrimeData D (TM D.towerExp) l ι.prime)) :
    AllDataH1LocalFormalModuleBound TM := by
  refine allDataH1LocalFormalModuleBound_of_fiveCopyEngines TM fun D l hl ↦ ?_
  obtain ⟨h_bad, h_small, h_large⟩ := h_all D l hl
  refine ⟨fun ι h0 h1 hbad ↦ ?_, h_small, h_large⟩
  let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
  obtain ⟨hU0, H, G, a, ha, hdiv⟩ := h_bad ι h0 h1 hbad
  exact DirectBadSupportData.of_cubicalFrame_carryRadius ι rfl hbad hU0 H G ha hdiv

end BadSupportCarryRadiusBridge

/-! ## §8. Joint M1 `ERH.JointStageRealization` All-Prime Character & H.1 Assembly (`EF-PLAN-002` `C-LOWER-H1`) -/

section JointStageRealizationH1

open AlgebraicGeometry CategoryTheory CommRingCat Matrix NumberField New New.Space
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel Tate.CarryWeightMinimum
open scoped Classical

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-- **Unramified `CarryWeight.radius` ↔ `ERH.cmFieldWord.radius` exact identification:**
for every unramified prime `p` (`p.Coprime (P.q₁ D.towerExp)`, `p ≠ P.d`) and every CM mark
`τ : D.Φ`, the all-prime Raynaud carry-weight radius built from `cmRowOccupancy` equals
`(ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ)` identically. -/
theorem carryWeightRadius_cmRowOccupancy_eq_cmFieldWord_radius {D : New.Data P}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d) (τ : D.Φ) :
    let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    let r : ℕ := wE.asIdeal.inertiaDeg ℤ
    let ram : ℕ := wE.asIdeal.ramificationIdx ℤ
    ((New.CarryWeight.radius p r (rowCost (cmRowOccupancy P D.towerExp p τ) ram) 0 : ℚ) : ℝ) =
      (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ) := by
  intro wE r ram
  have hp_q1 : ¬p ∣ P.q₁ D.towerExp := hp.out.coprime_iff_not_dvd.1 hcop
  have hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr kBase :=
    ERH.not_dvd_discr_of_not_dvd_q₁ P hp_q1
  have hr_pos : 0 < r := wE.asIdeal.inertiaDeg_pos ℤ
  have hram : ram = 1 :=
    ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d wE
      (New.natCast_mem_placeOfEmb (σ := New.ιₚ.comp (New.Φ τ)))
  have hcard : Fintype.card (𝓞 (P.E D.towerExp) ⧸ wE.asIdeal) = p ^ r := by
    have hq := wE.q_eq_pow_inertiaDeg (New.natCast_mem_placeOfEmb (σ := New.ιₚ.comp (New.Φ τ)))
    have hnorm : wE.q = Fintype.card (𝓞 (P.E D.towerExp) ⧸ wE.asIdeal) := by
      rw [New.FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    exact hnorm.symm.trans hq
  have hper : (ERH.cmFieldWord (P.E D.towerExp) p).g^[r] (New.Φ τ) = New.Φ τ := by
    refine ERH.eq_of_reducedCMEmbedding_eq P hp_q1 hp_discr hp_d fun a ↦ ?_
    rw [ERH.reducedCMEmbedding_cmFieldWord_g_iterate (New.Φ τ) r a]
    let y : 𝓞 (P.E D.towerExp) ⧸ wE.asIdeal := Ideal.Quotient.mk wE.asIdeal a
    change (cmPrimeResidue p (New.Φ τ) y) ^ p ^ r = cmPrimeResidue p (New.Φ τ) y
    rw [← hcard, ← map_pow, FiniteField.pow_card]
  have hcw := (cmFieldWord_radius_eq_carryWeight_rowCost (P := P) (s := D.towerExp) (p := p) (h := r)
    hr_pos hp_q1 hp_discr hp_d τ hper).1
  rw [hcw, hram]
  congr 1
  unfold New.CarryWeight.radius
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hlt : (0 + j + 1) % r < r := Nat.mod_lt _ hr_pos
  have hocc : cmRowOccupancy P D.towerExp p τ ((0 + j + 1) % r) =
      if (0 + j + 1) % r ∉ P.frobExitSet D.towerExp p τ then 1 else 0 := by
    rw [cmRowOccupancy, ite_eq_left (show (0 + j + 1) % r < wE.asIdeal.inertiaDeg ℤ from hlt)]
    exact card_reducedCMEmbedding_eq_dbar (P := P) (s := D.towerExp) (p := p) hp_q1 hp_discr hp_d τ _
  simp only [rowCost, hocc]

/-- **Matched formal-scalar Lie chart on the frozen M1 `ERH.JointStageRealization P s` at prime `p`
(ALL primes `p ≥ 2`, incl. `p = 2`, `p = P.d`, `p ∣ discr kBase`, wild ramified `ram ≥ 1`):**
records one integral Lie chart `(U, z, m, Y, hY)` on `R.modelStage` over `embValRing (p := p)`
whose formal `[p]`-endomorphism is linearized by `R.model.X` and whose Jacobian columns against
`R.model.X` are `p`-adic unit multiples of primitive integral `m`-eigenvectors `v`. -/
structure HasMatchedFormalLieChartAt {s : ℕ} (R : ERH.JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] : Prop where
  h_chart :
    let G := R.modelStage
    letI := G.action
    letI := geometricChartAlgebra p
    let A := (Over.pullback (integralBase R.model.K.val.toRingHom p)).obj G.principal.group
    let X₁ := fun i : P.Φ s ↦ (R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom)
    ∃ (U : A.left.Opens) (z : P.Φ s → Γ(A.left, U))
      (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (New.embValRing (p := p)))
      (Y : New.specOver (New.embValRing (p := p))
        (MvPowerSeries (P.Φ s) (New.embValRing (p := p))) ⟶ A)
      (hY : New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
      (v : P.Φ s → P.Φ s → New.embValRing (p := p))
      (idx : P.Φ s → P.Φ s) (u : P.Φ s → ℂ_[p]),
      New.IsLieChart A (𝟙 _) U z m ∧
      (∀ l, v l (idx l) = 1) ∧
      (∀ l a, m a *ᵥ v l = integralCMEmbedding p (New.Φ l) a • v l) ∧
      (∀ l, ‖u l‖ = 1) ∧
      (∀ i l, MvPowerSeries.coeff (Finsupp.single l 1) (X₁ i) = u l * New.ιₚ (v l i : ℂ)) ∧
      ∀ i : P.Φ s,
        ((New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E s))
          (MvPowerSeries.X i)).map (algebraMap (New.valRingCp p) ℂ_[p])).subst X₁ =
          (X₁ i).rescale (fun _ : P.Φ s ↦ (p : ℂ_[p]))

/-- **All-Prime Multi-Orbit Formal Character & Exponential Divided-Power Realization on
`ERH.JointStageRealization` (`EF-PLAN-002` `C-LOWER-H1`):**
for **EVERY** prime `p ≥ 2` (including `p = 2`, `p = P.d`, `p ∣ discr kBase`, `p ∣ P.q₀`, wild
ramified `ram ≥ 1`, and ALL good primes including completely split ordinary empty-exit primes!),
`HasMatchedFormalLieChartAt R p` unconditionally supplies ONE single integral formal character
`G_c : MvPowerSeries D.Φ (valRingCp p)` and slopes `a : D.Φ → ℂ_[p]` with exact all-prime
`CarryWeight.radius` norms AND exact `expLinearSeries a` coefficients of `integralCoordPullback R.model G_c`! -/
theorem HasMatchedFormalLieChartAt.exists_allPrime_character_expLinearSeries
    {D : New.Data P} {R : ERH.JointStageRealization P D.towerExp}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hchart : HasMatchedFormalLieChartAt R p) :
    ∃ (G_c : MvPowerSeries D.Φ (New.valRingCp p)) (a : D.Φ → ℂ_[p]),
      (∀ τ : D.Φ,
        let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
        let r : ℕ := wE.asIdeal.inertiaDeg ℤ
        let ram : ℕ := wE.asIdeal.ramificationIdx ℤ
        ‖a τ‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p r
            (rowCost (cmRowOccupancy P D.towerExp p τ) ram) 0 : ℚ) : ℝ)))) ∧
      ∀ l₂ : D.Φ →₀ ℕ,
        MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) R.model G_c) =
          (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]) := by
  let G_st : IntegralCMStage P D.towerExp R.model.K :=
    ⟨R.modelStage, R.modelStage.principal.integralCubeLaw_of_markedThetaPowers P D.towerExp
      R.modelStage.uniformisation R.modelStage.lattice R.modelStage_powers⟩
  let := R.modelStage.action
  let : ModuleObj (𝓞 (P.E D.towerExp))
      (R.modelStage.principal.model R.modelStage.parallelogram).group := R.modelStage.action
  let := geometricChartAlgebra p
  obtain ⟨U, z, m, Y, hY, v, idx, u, chart, hv1, heig, hu_unit, hX_col, hX_p⟩ := hchart.h_chart
  have hmark : ∀ (a : 𝓞 (P.E D.towerExp)) (γ : Unit → P.E D.towerExp),
      G_st.uniformisation.expMap (New.realImage (a.val • γ)) =
        a • G_st.uniformisation.expMap (New.realImage γ) := G_st.expMap_rational_labels
  have hdim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E D.towerExp)))
      (R.modelStage.principal.model R.modelStage.parallelogram).group.hom :=
    G_st.relativeDimension
  obtain ⟨G_c, hG0, hGp_pull, hG_eq5⟩ :=
    exists_allOrbit_physicalCharacter_on_cubicalFibreModel
      (M := R.modelStage.principal.model R.modelStage.parallelogram)
      G_st.uniformisation hmark hdim p rfl chart hY hv1 heig
  let Sp : D.Φ → MvPowerSeries D.Φ (New.valRingCp p) :=
    fun i ↦ New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E D.towerExp))
      (MvPowerSeries.X i)
  have hSp0 : ∀ i, MvPowerSeries.constantCoeff (Sp i) = 0 :=
    fun i ↦ New.Raynaud.formalOrderPullback_center hY (New.valRingCp p) (p : 𝓞 (P.E D.towerExp)) i
  have hGp_subst : G_c.subst Sp = G_c ^ p := by
    have h1 : New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E D.towerExp)) G_c =
        G_c.subst Sp := by
      have hX : Sp = fun i ↦ MvPowerSeries.map (algebraMap (New.embValRing (p := p)) (New.valRingCp p))
          (New.Raynaud.parameterValue z ((p : 𝓞 (P.E D.towerExp)) • Y) i) :=
        funext fun i ↦ New.Raynaud.formalOrderPullback_X hY (New.valRingCp p) (p : 𝓞 (P.E D.towerExp)) i
      rw [hX]
      exact MvPowerSeries.substAlgHom_apply
        ((hY.2.2.2 (p : 𝓞 (P.E D.towerExp))).choose.map
          (algebraMap (New.embValRing (p := p)) (New.valRingCp p))) G_c
    exact h1.symm.trans hGp_pull
  let X₁ : D.Φ → MvPowerSeries D.Φ ℂ_[p] :=
    fun i ↦ (R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom)
  have hX₁0 : ∀ i, MvPowerSeries.constantCoeff (X₁ i) = 0 := fun i ↦ by
    simp only [X₁, MvPowerSeries.constantCoeff_map, R.model.hX₀ i, map_zero]
  have hexp := subst_formalCharacter_eq_expLinearSeries hX₁0 hSp0 hX_p hG0 hGp_subst
  let a : D.Φ → ℂ_[p] := fun τ ↦
    ∑ z : D.Φ, MvPowerSeries.coeff (Finsupp.single z 1)
      (G_c.map (algebraMap (New.valRingCp p) ℂ_[p])) *
      MvPowerSeries.coeff (Finsupp.single τ 1) (X₁ z)
  refine ⟨G_c, a, fun τ ↦ ?_, fun l₂ ↦ ?_⟩
  · have ha_eq : a τ = u τ * ∑ z : D.Φ, MvPowerSeries.coeff (Finsupp.single z 1)
        (G_c.map (algebraMap (New.valRingCp p) ℂ_[p])) * New.ιₚ (v τ z : ℂ) := by
      dsimp only [a]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hX_col z τ]; ring
    rw [ha_eq, norm_mul, hu_unit τ, one_mul]
    exact hG_eq5 τ
  · have hpull : integralCoordPullback (D := D) R.model G_c = expLinearSeries a := hexp
    rw [hpull, coeff_expLinearSeries]

/-- **Unramified Specialization of `exists_allPrime_character_expLinearSeries`:**
at every unramified prime `p` (`p.Coprime (P.q₁ D.towerExp)`, `p ≠ P.d`, incl. EVERY completely
split / ordinary empty-exit prime!), `HasMatchedFormalLieChartAt R p` unconditionally supplies
`(G_c, a)` with exact `(ERH.cmFieldWord D.E p).radius` norms and `expLinearSeries a` coefficients! -/
theorem HasMatchedFormalLieChartAt.exists_unramified_character_expLinearSeries
    {D : New.Data P} {R : ERH.JointStageRealization P D.towerExp}
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hchart : HasMatchedFormalLieChartAt R p) :
    ∃ (G_c : MvPowerSeries D.Φ (New.valRingCp p)) (a : D.Φ → ℂ_[p]),
      (∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^
        (-(1 / ((p : ℝ) - 1) -
          (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ)))) ∧
      ∀ l₂ : D.Φ →₀ ℕ,
        MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) R.model G_c) =
          (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]) := by
  obtain ⟨G_c, a, ha, hdiv⟩ := hchart.exists_allPrime_character_expLinearSeries (D := D)
  refine ⟨G_c, a, fun τ ↦ ?_, hdiv⟩
  rw [ha τ, carryWeightRadius_cmRowOccupancy_eq_cmFieldWord_radius hcop hp_d τ]

/-- **Column primitivity of `jac (R.model.X)` at prime `p` (ALL primes `p ≥ 2`):**
every column `l : P.Φ s` of the `p`-adic linear part of `R.model.X` is integral and has a unit-norm
entry. At good primes where `hX_int` and `hX_det` hold, this is automatic
(`isPrimitiveMarkedJacobianAt_of_hX`); at bad primes `p ∈ insert P.d P.q₀.primeFactors` (incl.
`p = 2` and `p = P.d`), it is strictly weaker than unit determinant and suffices to discharge the
entire all-prime multi-orbit physical character series on `R`'s own fixed origin chart! -/
def IsPrimitiveMarkedJacobianAt {s : ℕ} (R : ERH.JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] : Prop :=
  let X₁ := fun i : P.Φ s ↦ (R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom)
  ∀ l : P.Φ s, (∀ i : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single l 1) (X₁ i)‖ ≤ 1) ∧
    ∃ idx : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single l 1) (X₁ idx)‖ = 1

/-- Unit-determinant integral Jacobian (`hX_int` + `hX_det`) automatically implies column
primitivity `IsPrimitiveMarkedJacobianAt R p`. -/
theorem isPrimitiveMarkedJacobianAt_of_hX {s p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (R : ERH.JointStageRealization P s)
    (hX_int : ∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))).det‖ = 1) :
    IsPrimitiveMarkedJacobianAt R p := by
  intro l
  refine ⟨fun i ↦ hX_int i l, ?_⟩
  by_contra hno
  push Not at hno
  have hlt (i : P.Φ s) : ‖MvPowerSeries.coeff (Finsupp.single l 1)
      ((R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ < 1 :=
    lt_of_le_of_ne (hX_int i l) (hno i)
  let M : Matrix (P.Φ s) (P.Φ s) ℂ_[p] :=
    Matrix.of fun τ τ' ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))
  have hdet_lt : ‖M.det‖ < 1 := by
    rw [Matrix.det_apply]
    have hterm (σ : Equiv.Perm (P.Φ s)) : ‖Equiv.Perm.sign σ • ∏ i : P.Φ s, M (σ i) i‖ < 1 := by
      have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ_[p])‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
        · rw [h1]; simp
        · rw [hm1]; simp
      rw [Units.smul_def, zsmul_eq_mul, norm_mul, hsign, one_mul, norm_prod,
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ ‖M (σ i) i‖) (Finset.mem_univ l)]
      have hprod_le : ∏ i ∈ Finset.univ.erase l, ‖M (σ i) i‖ ≤ 1 := by
        have haux : ∀ S : Finset (P.Φ s), ∏ i ∈ S, ‖M (σ i) i‖ ≤ 1 := fun S ↦ by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih =>
            rw [Finset.prod_insert ha]
            calc ‖M (σ a) a‖ * ∏ i ∈ S, ‖M (σ i) i‖
                ≤ 1 * 1 := mul_le_mul (hX_int (σ a) a) ih
                  (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        exact haux (Finset.univ.erase l)
      calc ‖M (σ l) l‖ * ∏ i ∈ Finset.univ.erase l, ‖M (σ i) i‖
          ≤ ‖M (σ l) l‖ * 1 := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
        _ = ‖M (σ l) l‖ := mul_one _
        _ < 1 := hlt (σ l)
    have hsum_lt : ∀ (S : Finset (Equiv.Perm (P.Φ s))),
        ‖∑ σ ∈ S, Equiv.Perm.sign σ • ∏ i : P.Φ s, M (σ i) i‖ < 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert σ S hσ ih =>
        rw [Finset.sum_insert hσ]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hterm σ) ih)
    exact hsum_lt Finset.univ
  exact hdet_lt.ne hX_det

/-- Reindexing an `IsEtaleChart` along a bijection of index types. -/
private lemma isEtaleChart_comp_equiv {S X : Scheme} {f : X ⟶ S} {V : X.Opens}
    {ι ι' : Type} {z : ι → Γ(X, V)} (e : ι' ≃ ι) (hz : New.IsEtaleChart f V z) :
    New.IsEtaleChart f V (z ∘ e) := by
  intro C C' ψ hψ t y l hy hyt hl
  have hl' : ψ ∘ (l ∘ e.symm) = (PointFn.ofSection · C' y) ∘ z := by
    funext i
    simpa [Function.comp_apply] using congrFun hl (e.symm i)
  obtain ⟨y', ⟨hy'_red, hy'_coord⟩, hy'_uniq⟩ := hz y (l ∘ e.symm) hy hyt hl'
  refine ⟨y', ⟨hy'_red, ?_⟩, fun y'' ⟨hy''_red, hy''_coord⟩ ↦ ?_⟩
  · funext i'
    simpa [Function.comp_apply] using congrFun hy'_coord (e i')
  · refine hy'_uniq y'' ⟨hy''_red, ?_⟩
    funext i
    simpa [Function.comp_apply] using congrFun hy''_coord (e.symm i)

/-- Reindexing an `IsLieChart` along a bijection of index types. -/
private lemma isLieChart_comp_equiv {S : Scheme} {A : Over S} [AddObj A] {O : Type} [Ring O]
    [ModuleObj O A] {B : CommRingCat} {s : Spec B ⟶ S} {V : A.left.Opens}
    {ι ι' : Type} [Fintype ι] [Fintype ι'] {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι B} (e : ι' ≃ ι) (hlie : New.IsLieChart A s V z m) :
    New.IsLieChart A s V (z ∘ e) (fun a ↦ (m a).submatrix e e) := by
  refine New.IsLieChart.of_isEtaleChart (isEtaleChart_comp_equiv e hlie.isEtaleChart)
    (fun _ _ _ ht ↦ hlie.zero_landsIn ht) ?_ ?_
  · intro C φ t ht D ψ _ y hy a
    funext i'
    have h1 := congrFun (hlie.tangentCoords_smul ht hy a) (e i')
    change New.tangentCoords z (a • y) (e i') = _
    rw [h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e fun k ↦ φ (m a (e i') k) * New.tangentCoords z y k).symm
  · intro C φ t ht D ψ _ y x hy hx
    funext i'
    exact congrFun (hlie.tangentCoords_add ht hy hx) (e i')

/-- Linear coefficient of a substitution `F.subst S` when every `S i` has zero constant term. -/
private lemma coeff_single_subst_of_zero {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    {S : ι → MvPowerSeries ι R} (hS0 : ∀ i, MvPowerSeries.constantCoeff (S i) = 0)
    (F : MvPowerSeries ι R) (l : ι) :
    MvPowerSeries.coeff (Finsupp.single l 1) (F.subst S) =
      ∑ j : ι, MvPowerSeries.coeff (Finsupp.single j 1) F *
        MvPowerSeries.coeff (Finsupp.single l 1) (S j) := by
  have hpow0 : ∀ (j : ι) (n : ℕ) (γ : ι →₀ ℕ), γ.degree < n →
      MvPowerSeries.coeff γ (S j ^ n) = 0 := by
    intro j n
    induction n with
    | zero => intro γ hγ; omega
    | succ n ih =>
      intro γ hγ
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1.degree + x.2.degree = γ.degree := by
        rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      by_cases hx2 : x.2 = 0
      · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff, hS0 j, mul_zero]
      · have hx2_pos : 0 < x.2.degree := Nat.pos_of_ne_zero fun h0 ↦
          hx2 ((Finsupp.degree_eq_zero_iff x.2).1 h0)
        rw [ih x.1 (by omega), zero_mul]
  have hprod0 : ∀ (β γ : ι →₀ ℕ), γ.degree < β.degree →
      MvPowerSeries.coeff γ (β.prod fun j e ↦ S j ^ e) = 0 := by
    intro β
    induction β using Finsupp.induction with
    | zero => intro γ hγ; simp at hγ
    | single_add s' e b' hs' he ihb =>
      intro γ hγ
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun j e' ↦ S j ^ e') (pow_zero _), MvPowerSeries.coeff_mul]
      have hdeg_add : (Finsupp.single s' e + b').degree = e + b'.degree := by
        rw [map_add, Finsupp.degree_single]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1.degree + x.2.degree = γ.degree := by
        rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      by_cases hx1 : x.1.degree < e
      · rw [hpow0 s' e x.1 hx1, zero_mul]
      · rw [ihb x.2 (by omega), mul_zero]
  rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hS0),
    finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun j : ι ↦ Finsupp.single j 1)]
  · rw [Finset.sum_image (fun a _ b _ h ↦ Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finsupp.prod_single_index (h := fun s' e ↦ S s' ^ e) (pow_zero _), pow_one, smul_eq_mul]
  · intro β hβ
    rw [Function.mem_support] at hβ
    by_cases hβ0 : β = 0
    · exfalso; subst hβ0
      rw [Finsupp.prod_zero_index, MvPowerSeries.coeff_one,
        ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), smul_zero] at hβ
      exact hβ rfl
    · by_cases hgt : 1 < β.degree
      · exfalso
        exact hβ (by rw [hprod0 β (Finsupp.single l 1) (by simpa using hgt), smul_zero])
      · have hdeg1 : β.degree = 1 := by
          have hpos : 0 < β.degree := Nat.pos_of_ne_zero fun h0 ↦
            hβ0 ((Finsupp.degree_eq_zero_iff β).1 h0)
          omega
        obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff β).mp (show β.sum (fun _ n ↦ n) = 1 from hdeg1)
        exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)

/-- **Abstract-stage All-`a : 𝓞 (P.E s)` Formal-Order Lie Chart & CM Dilation Law:**
for ANY `G : IntegralCMStage P s K₀` and ANY étale origin chart `(U, z)` on `G.principal.group`
with `X_C` reading `z` along `G.chart.point (s_upper * ·)`, pulling back `(U, z)` to `embValRing p`
produces a Lie chart `(U_p, z_p, m_p)` and formal scalar chart `(Y, hY)` on which EVERY
`a : 𝓞 (P.E s)` acts on `X_C` by diagonal CM rescaling `Φ l a`. -/
theorem exists_originLieChart_dilation_of_stage {s : ℕ}
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (G : IntegralCMStage P s K₀)
    (s_upper : P.Φ s → ℂ)
    (U : G.principal.group.left.Opens)
    (z : P.Φ s → Γ(G.principal.group.left, U))
    (hz : New.IsEtaleChart G.principal.group.hom U z)
    (h0 : New.LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ G.principal.group).left U)
    (X_C : P.Φ s → MvPowerSeries (P.Φ s) ℂ)
    (hX_reads : ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
      MvPowerSeries.rename (fun _ : P.Φ s ↦ ()) (MvPowerSeries.rescale v (X_C j)) =
        New.taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z j) _
            (G.chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
          PointFn.ofSection (z j) _ (G.chart.point 0)))
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    letI := G.action
    let R_p := New.embValRing (p := p)
    let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj G.principal.group
    ∃ (U_p : A.left.Opens) (z_p : P.Φ s → Γ(A.left, U_p))
      (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) R_p)
      (Y : New.specOver R_p (MvPowerSeries (P.Φ s) R_p) ⟶ A),
      New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z_p Y ∧
      New.IsLieChart A (𝟙 _) U_p z_p m ∧
      ∀ (a : 𝓞 (P.E s)) (j : P.Φ s),
        MvPowerSeries.rescale (fun l : P.Φ s ↦ New.Φ l (a : P.E s)) (X_C j) =
          ((New.Raynaud.parameterValue z_p (a • Y) j).map (algebraMap R_p ℂ)).subst X_C := by
  let := G.action
  let R_p := New.embValRing (p := p)
  let b := integralBase K₀.val.toRingHom p
  let A_int := G.principal.group
  let A := (Over.pullback b).obj A_int
  let π := (Over.mapPullbackAdj b).counit.app A_int
  let eΦ : Fin (Fintype.card (P.Φ s)) ≃ P.Φ s := (Fintype.equivFin (P.Φ s)).symm
  have hz_fin : New.IsEtaleChart A_int.hom U (z ∘ eΦ) :=
    isEtaleChart_comp_equiv eΦ hz
  obtain ⟨m_fin, hm_fin⟩ :=
    hz_fin.exists_isLieChart_on_base (O := 𝓞 (P.E s))
      (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))) h0
  let φ_b : 𝓞 K₀ →+* R_p :=
    (K₀.val.toRingHom.comp (algebraMap (𝓞 K₀) K₀)).codRestrict
      New.embValRing.toSubring (norm_ringOfIntegers_le (New.ιₚ.comp K₀.val.toRingHom))
  have hb_eq : Spec.map (CommRingCat.ofHom φ_b) ≫ 𝟙 (Spec (CommRingCat.of (𝓞 K₀))) = b :=
    Category.comp_id b
  have hlie_fin_b : New.IsLieChart A_int b U (z ∘ eΦ)
      (fun a ↦ (m_fin a).map (CommRingCat.ofHom φ_b)) :=
    hm_fin hb_eq
  let m_p : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) R_p :=
    fun a ↦ ((m_fin a).map (CommRingCat.ofHom φ_b)).submatrix eΦ.symm eΦ.symm
  have hlie_b : New.IsLieChart A_int b U z m_p := by
    have h1 := isLieChart_comp_equiv eΦ.symm hlie_fin_b
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using h1
  have hlie_b' : New.IsLieChart A_int (𝟙 _ ≫ b) U z m_p := by
    rw [Category.id_comp]; exact hlie_b
  have loc : New.IsLieChart A (𝟙 _) (π.left ⁻¹ᵁ U) (New.pullChart π z) m_p :=
    New.IsLieChart.baseChange (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_int) b) hlie_b'
  obtain ⟨Y, hY⟩ := New.Raynaud.exists_formalScalarChart loc
  obtain ⟨T, _, hproj, hT_cm, _⟩ := G.overPlace p
  let Q : (P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun j : P.Φ s × Unit ↦ s_upper j.1 • ContinuousLinearMap.proj j.1
  let e : (P.Φ s → ℂ) →+ (New.specOver R_p ℂ ⟶ A) :=
    { toFun := fun v ↦ CartesianMonoidalCategory.toUnit (New.specOver R_p ℂ) ≫ T.expMap (Q v)
      map_zero' := by rw [Q.map_zero, T.expMap.map_zero, comp_zero]
      map_add' := fun v w ↦ by rw [Q.map_add, T.expMap.map_add, comp_add] }
  have hhol : New.HolomorphicAt (fun w ↦ (e w).left) 0 :=
    (show New.HolomorphicAt (New.atGeneric T.expMap) (Q 0) by
      simpa using T.holomorphicAt 0).comp (Q.analyticAt 0)
  obtain ⟨y, hy⟩ := New.MarkedFrame.exists_isTaylorPoint _ hhol
  have hland0 : New.LandsIn (e 0).left (π.left ⁻¹ᵁ U) := by
    rw [map_zero]
    exact loc.zero_landsIn (φ := CommRingCat.ofHom (algebraMap R_p ℂ)) (Category.comp_id _)
  let Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ := fun j ↦
    PointFn.ofSection (New.pullChart π z j) _ y -
      MvPowerSeries.C (MvPowerSeries.constantCoeff (PointFn.ofSection (New.pullChart π z j) _ y))
  have hZ_eq_XC (j : P.Φ s) : Z j = X_C j := by
    refine New.MarkedFrame.eq_of_forall_alongLine fun v ↦ ?_
    have hread_v := (hy hland0).2 (PointFn.ofSection (New.pullChart π z j))
      (PointFn.isRegularOn_ofSection _) v
    have hconst_y : MvPowerSeries.constantCoeff (PointFn.ofSection (New.pullChart π z j) _ y) =
        PointFn.ofSection (New.pullChart π z j) _ (e 0).left := by
      have h0 := congrArg PowerSeries.constantCoeff ((hy hland0).2
        (PointFn.ofSection (New.pullChart π z j)) (PointFn.isRegularOn_ofSection _) 0)
      have hconst_line : PowerSeries.constantCoeff (New.MarkedFrame.alongLine (0 : P.Φ s → ℂ)
          (PointFn.ofSection (New.pullChart π z j) _ y)) =
          MvPowerSeries.constantCoeff (PointFn.ofSection (New.pullChart π z j) _ y) := by
        simp [New.MarkedFrame.alongLine, PowerSeries.constantCoeff]
      rw [hconst_line] at h0
      have hr0 : PowerSeries.constantCoeff (New.taylorAtZero fun c : ℂ ↦
          PointFn.ofSection (New.pullChart π z j) _ (e (c • (0 : P.Φ s → ℂ))).left) =
          PointFn.ofSection (New.pullChart π z j) _ (e 0).left := by
        have hfeq : (fun c : ℂ ↦ PointFn.ofSection (New.pullChart π z j) _ (e (c • (0 : P.Φ s → ℂ))).left) =
            fun _ ↦ PointFn.ofSection (New.pullChart π z j) _ (e 0).left := by
          funext c; simp
        rw [hfeq]; simp
      exact h0.trans hr0
    have hC_line : New.MarkedFrame.alongLine v (MvPowerSeries.C (MvPowerSeries.constantCoeff
        (PointFn.ofSection (New.pullChart π z j) _ y))) =
        PowerSeries.C (PointFn.ofSection (New.pullChart π z j) _ (e 0).left) := by
      rw [hconst_y]
      simp [New.MarkedFrame.alongLine, MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_C]
      rfl
    have hZ_line : New.MarkedFrame.alongLine v (Z j) =
        New.taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (New.pullChart π z j) _ (e (c • v)).left -
            PointFn.ofSection (New.pullChart π z j) _ (e 0).left) := by
      dsimp only [Z]
      rw [map_sub, hread_v, hC_line]
      ext n
      cases n with
      | zero => simp [New.taylorAtZero]
      | succ n =>
        simp only [map_sub, PowerSeries.coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, sub_zero, New.taylorAtZero, PowerSeries.coeff_mk]
        congr 1
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        congr 1
        funext c
        exact (deriv_sub_const _).symm
    have hpt_eq (w : P.Φ s → ℂ) :
        PointFn.ofSection (New.pullChart π z j) _ (e w).left =
          PointFn.ofSection (z j) _ (G.chart.point (fun y' ↦ s_upper y'.1 * w y'.1)) := by
      rw [New.ofSection_pull (p := π) (z j) _ (e w).left]
      exact congrArg (PointFn.ofSection (z j) _) (hproj (Q w))
    rw [hZ_line]
    have hfn_eq : (fun c : ℂ ↦
        PointFn.ofSection (New.pullChart π z j) _ (e (c • v)).left -
          PointFn.ofSection (New.pullChart π z j) _ (e 0).left) =
        (fun c : ℂ ↦
          PointFn.ofSection (z j) _ (G.chart.point (fun y' ↦ s_upper y'.1 * (c * v y'.1))) -
          PointFn.ofSection (z j) _ (G.chart.point 0)) := by
      funext c
      rw [hpt_eq (c • v), hpt_eq 0]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero]
      rw [show (fun _ : P.Φ s × Unit ↦ (0 : ℂ)) = 0 from rfl]
    rw [hfn_eq]
    exact (hX_reads j v).symm
  have hby : y ≫ A.hom = (New.specOver R_p (MvPowerSeries (P.Φ s) ℂ)).hom := by
    have bx := hy.comp_eq_of_forall (f := A.hom) (b := New.specMap (algebraMap R_p ℂ)) (fun v ↦ (e v).w)
    rw [bx, ← Spec.map_comp]
    exact congrArg Spec.map
      (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R_p ℂ (MvPowerSeries (P.Φ s) ℂ)).symm)
  let Y₀ : New.specOver R_p (MvPowerSeries (P.Φ s) ℂ) ⟶ A := Over.homMk y hby
  have hY₀_base : New.specOver.map ((New.Raynaud.seriesOrigin (ι := P.Φ s) (R := ℂ)).restrictScalars R_p) ≫ Y₀ = 0 := by
    apply Over.OverMorphism.ext
    exact hy.constantCoeff_comp.trans (congrArg CommaMorphism.left (map_zero e))
  refine ⟨π.left ⁻¹ᵁ U, New.pullChart π z, m_p, Y, hY, loc, fun a j ↦ ?_⟩
  let t_a : P.Φ s → ℂ := fun l ↦ New.Φ l (a : P.E s)
  have hact (v : P.Φ s → ℂ) : (e (t_a * v)).left = (e v).left ≫ (a • 𝟙 A).left := by
    have hQ : Q (t_a * v) = cmActionFock (P.E s) Unit a (Q v) := by
      ext j'
      change s_upper j'.1 * (New.Φ j'.1 (a : P.E s) * v j'.1) =
        New.Φ j'.1 (a : P.E s) * (s_upper j'.1 * v j'.1)
      ring
    have he_eq : e (t_a * v) = a • e v := by
      change CartesianMonoidalCategory.toUnit _ ≫ T.expMap (Q (t_a * v)) =
        a • (CartesianMonoidalCategory.toUnit _ ≫ T.expMap (Q v))
      rw [hQ, hT_cm a (Q v), ModuleObj.comp_smul]
    rw [he_eq]
    change (a • e v).left = (e v ≫ (a • 𝟙 A)).left
    rw [ModuleObj.comp_smul, Category.comp_id]
  have hy_law : New.specMap (MvPowerSeries.rescale t_a) ≫ y = y ≫ (a • 𝟙 A).left := by
    apply New.MarkedFrame.IsTaylorPoint.unique (hy.rescale t_a)
    simpa only [hact] using hy.comp_hom (a • 𝟙 A).left
  have hY₀_law : New.specOver.map ((MvPowerSeries.rescaleAlgHom t_a).restrictScalars R_p) ≫ Y₀ =
      a • Y₀ := by
    apply Over.OverMorphism.ext
    rw [← Category.comp_id Y₀, ← ModuleObj.comp_smul]
    change New.specMap (MvPowerSeries.rescaleAlgHom t_a).toRingHom ≫ y = y ≫ (a • 𝟙 A).left
    have heq : (MvPowerSeries.rescaleAlgHom t_a).toRingHom = MvPowerSeries.rescale t_a :=
      RingHom.ext fun g ↦ MvPowerSeries.rescaleAlgHom_apply _ _
    rwa [heq]
  have hdp := hY.dilation_parameters loc.isEtaleChart Y₀ (hy hland0).1 hY₀_base a t_a hY₀_law j
  have hZ_fun : Z = X_C := funext hZ_eq_XC
  rw [← hZ_fun]
  exact hdp

/-- **All-`a : 𝓞 (P.E s)` Formal-Order Lie Chart & CM Dilation Law on `ERH.JointStageRealization`'s
Own Fixed Origin Chart (`EF-PLAN-002` `C-LOWER-H1` / `E-RAYNAUD` M1 contract):**
instantiates `exists_originLieChart_dilation_of_stage` directly on `R.chartStage` and
`(R.originOpen, R.originCoords)` for **EVERY** prime `p ≥ 2`! -/
theorem exists_originLieChart_dilation {s : ℕ} (R : ERH.JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    let G := R.chartStage
    letI := G.action
    let R_p := New.embValRing (p := p)
    let A := (Over.pullback (integralBase R.chartField.val.toRingHom p)).obj G.principal.group
    let X_C := fun j : P.Φ s ↦ (R.model.X j).map R.model.K.val.toRingHom
    ∃ (U : A.left.Opens) (z : P.Φ s → Γ(A.left, U))
      (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) R_p)
      (Y : New.specOver R_p (MvPowerSeries (P.Φ s) R_p) ⟶ A),
      New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z Y ∧
      New.IsLieChart A (𝟙 _) U z m ∧
      ∀ (a : 𝓞 (P.E s)) (j : P.Φ s),
        MvPowerSeries.rescale (fun l : P.Φ s ↦ New.Φ l (a : P.E s)) (X_C j) =
          ((New.Raynaud.parameterValue z (a • Y) j).map (algebraMap R_p ℂ)).subst X_C :=
  exists_originLieChart_dilation_of_stage
    ⟨R.chartStage, R.chartStage.principal.integralCubeLaw_of_markedThetaPowers P s
      R.chartStage.uniformisation R.chartStage.lattice R.chartStage_powers⟩
    R.model.s_upper R.originOpen R.originCoords R.originCoords_isEtale R.origin_landsIn
    (fun j ↦ (R.model.X j).map R.model.K.val.toRingHom) R.X_reads p

/-- **Abstract-stage All-Prime Multi-Orbit Character Realization from Dilation Law + Column
Primitivity:** isolates all power-series, eigenvector, and Raynaud-Tate character work from
`ERH.canonicalCMStageOver`. -/
private theorem exists_allPrime_character_of_dilation_and_primitiveJacobian
    {D : New.Data P} {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (G : IntegralCMStage P D.towerExp K₀)
    (TM : ERH.ThetaModel P D.towerExp)
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hprim :
      let X₁ := fun i : D.Φ ↦ (TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom)
      ∀ l : D.Φ, (∀ i : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single l 1) (X₁ i)‖ ≤ 1) ∧
        ∃ idx : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single l 1) (X₁ idx)‖ = 1)
    (hdil_ex :
      letI := G.action
      let R_p := New.embValRing (p := p)
      let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj G.principal.group
      let X_C := fun j : D.Φ ↦ (TM.X j).map TM.K.val.toRingHom
      ∃ (U : A.left.Opens) (z : D.Φ → Γ(A.left, U))
        (m : 𝓞 (P.E D.towerExp) → Matrix D.Φ D.Φ R_p)
        (Y : New.specOver R_p (MvPowerSeries D.Φ R_p) ⟶ A),
        New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E D.towerExp)) z Y ∧
        New.IsLieChart A (𝟙 _) U z m ∧
        ∀ (a : 𝓞 (P.E D.towerExp)) (j : D.Φ),
          MvPowerSeries.rescale (fun l : D.Φ ↦ New.Φ l (a : P.E D.towerExp)) (X_C j) =
            ((New.Raynaud.parameterValue z (a • Y) j).map (algebraMap R_p ℂ)).subst X_C) :
    ∃ (G_c : MvPowerSeries D.Φ (New.valRingCp p)) (a : D.Φ → ℂ_[p]),
      (∀ τ : D.Φ,
        let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
        let r : ℕ := wE.asIdeal.inertiaDeg ℤ
        let ram : ℕ := wE.asIdeal.ramificationIdx ℤ
        ‖a τ‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p r
            (rowCost (cmRowOccupancy P D.towerExp p τ) ram) 0 : ℚ) : ℝ)))) ∧
      ∀ l₂ : D.Φ →₀ ℕ,
        MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) TM G_c) =
          (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]) := by
  let := G.action
  let : ModuleObj (𝓞 (P.E D.towerExp))
      (G.principal.model G.parallelogram).group := G.action
  let := geometricChartAlgebra p
  let R_p := New.embValRing (p := p)
  obtain ⟨U, z_p, m_p, Y, hY, loc, hdil⟩ := hdil_ex
  let X_C : D.Φ → MvPowerSeries D.Φ ℂ := fun j ↦ (TM.X j).map TM.K.val.toRingHom
  let X₁ : D.Φ → MvPowerSeries D.Φ ℂ_[p] := fun i ↦ (TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom)
  have hX₁_eq (i : D.Φ) : X₁ i = (X_C i).map New.ιₚ := by
    dsimp only [X₁, X_C]; rw [MvPowerSeries.map_map]
  have hXC0 (i : D.Φ) : MvPowerSeries.constantCoeff (X_C i) = 0 := by
    simp only [X_C, MvPowerSeries.constantCoeff_map, TM.hX₀ i, map_zero]
  have hX₁0 (i : D.Φ) : MvPowerSeries.constantCoeff (X₁ i) = 0 := by
    simp only [X₁, MvPowerSeries.constantCoeff_map, TM.hX₀ i, map_zero]
  have hcol_eig_C (l : D.Φ) (a : 𝓞 (P.E D.towerExp)) (i : D.Φ) :
      ∑ j : D.Φ, ((m_p a i j : R_p) : ℂ) * MvPowerSeries.coeff (Finsupp.single l 1) (X_C j) =
        New.Φ l (a : P.E D.towerExp) * MvPowerSeries.coeff (Finsupp.single l 1) (X_C i) := by
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single l 1)) (hdil a i)
    rw [MvPowerSeries.coeff_rescale,
      Finsupp.prod_single_index (h := fun s m ↦ New.Φ s (a : P.E D.towerExp) ^ m) (pow_zero _),
      pow_one, coeff_single_subst_of_zero hXC0] at hc
    change New.Φ l (a : P.E D.towerExp) * MvPowerSeries.coeff (Finsupp.single l 1) (X_C i) = _ at hc
    rw [hc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [MvPowerSeries.coeff_map, New.Raynaud.coeff_scalar_parameter loc hY]
    rfl
  choose idx hidx_norm using fun l ↦ (hprim l).2
  let u_C : D.Φ → ℂ := fun l ↦ MvPowerSeries.coeff (Finsupp.single l 1) (X_C (idx l))
  have hu_norm (l : D.Φ) : ‖New.ιₚ (u_C l)‖ = 1 := by
    have h1 : ‖MvPowerSeries.coeff (Finsupp.single l 1) (X₁ (idx l))‖ = 1 := hidx_norm l
    rwa [hX₁_eq (idx l), MvPowerSeries.coeff_map] at h1
  have hu_ne (l : D.Φ) : u_C l ≠ 0 := fun h0 ↦ by
    have h := hu_norm l; rw [h0, map_zero, norm_zero] at h; exact zero_ne_one h
  let v : D.Φ → D.Φ → R_p := fun l i ↦
    ⟨(u_C l)⁻¹ * MvPowerSeries.coeff (Finsupp.single l 1) (X_C i), by
      change ‖New.ιₚ ((u_C l)⁻¹ * MvPowerSeries.coeff (Finsupp.single l 1) (X_C i))‖ ≤ 1
      rw [map_mul, map_inv₀, norm_mul, norm_inv, hu_norm l, inv_one, one_mul]
      have hle : ‖MvPowerSeries.coeff (Finsupp.single l 1) (X₁ i)‖ ≤ 1 := (hprim l).1 i
      rwa [hX₁_eq i, MvPowerSeries.coeff_map] at hle⟩
  have hv1 (l : D.Φ) : v l (idx l) = 1 := Subtype.ext (inv_mul_cancel₀ (hu_ne l))
  have heig (l : D.Φ) (a : 𝓞 (P.E D.towerExp)) :
      m_p a *ᵥ v l = integralCMEmbedding p (New.Φ l) a • v l := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hcoe_lhs : (((∑ j : D.Φ, m_p a i j * v l j : R_p) : ℂ)) =
        ∑ j : D.Φ, ((m_p a i j : R_p) : ℂ) * ((u_C l)⁻¹ * MvPowerSeries.coeff (Finsupp.single l 1) (X_C j)) := by
      change R_p.subtype (∑ j : D.Φ, m_p a i j * v l j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]; rfl
    have hcoe_rhs : (((integralCMEmbedding p (New.Φ l) a * v l i : R_p) : ℂ)) =
        New.Φ l (a : P.E D.towerExp) * ((u_C l)⁻¹ * MvPowerSeries.coeff (Finsupp.single l 1) (X_C i)) := by
      change R_p.subtype (integralCMEmbedding p (New.Φ l) a * v l i) = _
      rw [map_mul]; rfl
    rw [hcoe_lhs, hcoe_rhs]
    have hsum :
        (∑ j : D.Φ, ((m_p a i j : R_p) : ℂ) * ((u_C l)⁻¹ * MvPowerSeries.coeff (Finsupp.single l 1) (X_C j))) =
          (u_C l)⁻¹ * ∑ j : D.Φ, ((m_p a i j : R_p) : ℂ) * MvPowerSeries.coeff (Finsupp.single l 1) (X_C j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hcol_eig_C l a i]; ring
  have hmark : ∀ (a : 𝓞 (P.E D.towerExp)) (γ : Unit → P.E D.towerExp),
      G.uniformisation.expMap (New.realImage (a.val • γ)) =
        a • G.uniformisation.expMap (New.realImage γ) := G.expMap_rational_labels
  have hdim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E D.towerExp)))
      (G.principal.model G.parallelogram).group.hom :=
    G.relativeDimension
  obtain ⟨G_c, hG0, hGp_pull, hG_eq5⟩ :=
    exists_allOrbit_physicalCharacter_on_cubicalFibreModel
      (M := G.principal.model G.parallelogram)
      G.uniformisation hmark hdim p rfl loc hY hv1 heig
  let Sp : D.Φ → MvPowerSeries D.Φ (New.valRingCp p) :=
    fun i ↦ New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E D.towerExp))
      (MvPowerSeries.X i)
  have hSp0 (i : D.Φ) : MvPowerSeries.constantCoeff (Sp i) = 0 :=
    New.Raynaud.formalOrderPullback_center hY (New.valRingCp p) (p : 𝓞 (P.E D.towerExp)) i
  have hGp_subst : G_c.subst Sp = G_c ^ p := by
    have h1 : New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E D.towerExp)) G_c =
        G_c.subst Sp := by
      have hX : Sp = fun i ↦ MvPowerSeries.map (algebraMap R_p (New.valRingCp p))
          (New.Raynaud.parameterValue z_p ((p : 𝓞 (P.E D.towerExp)) • Y) i) :=
        funext fun i ↦ New.Raynaud.formalOrderPullback_X hY (New.valRingCp p) (p : 𝓞 (P.E D.towerExp)) i
      rw [hX]
      exact MvPowerSeries.substAlgHom_apply
        ((hY.2.2.2 (p : 𝓞 (P.E D.towerExp))).choose.map (algebraMap R_p (New.valRingCp p))) G_c
    exact h1.symm.trans hGp_pull
  have hX_p (i : D.Φ) :
      ((Sp i).map (algebraMap (New.valRingCp p) ℂ_[p])).subst X₁ =
        (X₁ i).rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) := by
    have hd_p := congrArg (MvPowerSeries.map New.ιₚ) (hdil (p : 𝓞 (P.E D.towerExp)) i)
    have hmap_res : (MvPowerSeries.rescale
        (fun l : D.Φ ↦ New.Φ l ((p : 𝓞 (P.E D.towerExp)) : P.E D.towerExp)) (X_C i)).map New.ιₚ =
        MvPowerSeries.rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) ((X_C i).map New.ιₚ) := by
      ext e
      simp only [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul, Finsupp.prod,
        map_prod, map_pow, map_natCast]
    rw [hmap_res,
      MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hXC0),
      MvPowerSeries.map_map, MvPowerSeries.map_map] at hd_p
    have hcomp : New.ιₚ.comp (algebraMap R_p ℂ) =
        (algebraMap (New.valRingCp p) ℂ_[p]).comp (algebraMap R_p (New.valRingCp p)) := rfl
    have hSp_map : (Sp i).map (algebraMap (New.valRingCp p) ℂ_[p]) =
        (New.Raynaud.parameterValue z_p
          ((p : 𝓞 (P.E D.towerExp)) • Y) i).map (New.ιₚ.comp (algebraMap R_p ℂ)) := by
      dsimp only [Sp]
      rw [New.Raynaud.formalOrderPullback_X, MvPowerSeries.map_map, hcomp]
    have hfun_X : (fun j : D.Φ ↦ (X_C j).map New.ιₚ) = X₁ := funext fun j ↦ (hX₁_eq j).symm
    rw [hSp_map, ← hfun_X, ← hd_p]
    exact congrArg (MvPowerSeries.rescale _) (hX₁_eq i)
  have hexp := subst_formalCharacter_eq_expLinearSeries hX₁0 hSp0 hX_p hG0 hGp_subst
  let a : D.Φ → ℂ_[p] := fun τ ↦
    ∑ j : D.Φ, MvPowerSeries.coeff (Finsupp.single j 1)
      (G_c.map (algebraMap (New.valRingCp p) ℂ_[p])) *
      MvPowerSeries.coeff (Finsupp.single τ 1) (X₁ j)
  refine ⟨G_c, a, fun τ ↦ ?_, fun l₂ ↦ ?_⟩
  · have ha_eq : a τ = New.ιₚ (u_C τ) * ∑ j : D.Φ, MvPowerSeries.coeff (Finsupp.single j 1)
        (G_c.map (algebraMap (New.valRingCp p) ℂ_[p])) * New.ιₚ (v τ j : ℂ) := by
      dsimp only [a]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcol_j : MvPowerSeries.coeff (Finsupp.single τ 1) (X₁ j) =
          New.ιₚ (u_C τ) * New.ιₚ (v τ j : ℂ) := by
        rw [hX₁_eq j, MvPowerSeries.coeff_map, ← map_mul]
        congr 1
        change MvPowerSeries.coeff (Finsupp.single τ 1) (X_C j) =
          u_C τ * ((u_C τ)⁻¹ * MvPowerSeries.coeff (Finsupp.single τ 1) (X_C j))
        rw [mul_inv_cancel_left₀ (hu_ne τ)]
      rw [hcol_j]; ring
    rw [ha_eq, norm_mul, hu_norm τ, one_mul]
    exact hG_eq5 τ
  · have hpull : integralCoordPullback (D := D) TM G_c = expLinearSeries a := hexp
    rw [hpull, coeff_expLinearSeries]

/-- **DIRECT ALL-PRIME MULTI-ORBIT CHARACTER REALIZATION ON `ERH.JointStageRealization`'S OWN
FIXED ORIGIN CHART (`EF-PLAN-002` `C-LOWER-H1`):**
for **EVERY** prime `p ≥ 2` (including `p = 2`, `p = P.d`, `p ∣ discr kBase`, `p ∣ P.q₀`, wild
ramified `ram ≥ 1`, and ALL good primes including completely split ordinary empty-exit primes!),
using ONLY `R`'s own fixed origin chart `(R.originOpen, R.originCoords)` + `R.X_reads` + column
primitivity `IsPrimitiveMarkedJacobianAt R p` (NO extra chart hypothesis, NO new model!), constructs
ONE integral formal character `G_c : MvPowerSeries D.Φ (valRingCp p)` and slopes `a : D.Φ → ℂ_[p]`
satisfying exact all-prime `CarryWeight.radius` norms AND exact `expLinearSeries a` coefficients of
`integralCoordPullback R.model G_c`! -/
theorem exists_allPrime_character_expLinearSeries_of_primitiveJacobian
    {D : New.Data P} (R : ERH.JointStageRealization P D.towerExp)
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hprim : IsPrimitiveMarkedJacobianAt R p) :
    ∃ (G_c : MvPowerSeries D.Φ (New.valRingCp p)) (a : D.Φ → ℂ_[p]),
      (∀ τ : D.Φ,
        let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
        let r : ℕ := wE.asIdeal.inertiaDeg ℤ
        let ram : ℕ := wE.asIdeal.ramificationIdx ℤ
        ‖a τ‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p r
            (rowCost (cmRowOccupancy P D.towerExp p τ) ram) 0 : ℚ) : ℝ)))) ∧
      ∀ l₂ : D.Φ →₀ ℕ,
        MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) R.model G_c) =
          (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]) :=
  exists_allPrime_character_of_dilation_and_primitiveJacobian
    ⟨R.chartStage, R.chartStage.principal.integralCubeLaw_of_markedThetaPowers P D.towerExp
      R.chartStage.uniformisation R.chartStage.lattice R.chartStage_powers⟩
    R.model hprim (exists_originLieChart_dilation R p)

/-- **UNCONDITIONAL GOOD-PRIME CHARACTER REALIZATION ON `ERH.JointStageRealization`:**
at EVERY unramified prime `p` (`p.Coprime (P.q₁ D.towerExp)`, `p ≠ P.d`, incl. EVERY completely
split / ordinary empty-exit prime!), `R` + `hX_int` + `hX_det` UNCONDITIONALLY supply `(G_c, a)`
with exact `(ERH.cmFieldWord D.E p).radius` norms and `expLinearSeries a` coefficients — ZERO
character hypothesis and ZERO extra chart hypothesis! -/
theorem exists_unramified_character_expLinearSeries_of_hX
    {D : New.Data P} (R : ERH.JointStageRealization P D.towerExp)
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))).det‖ = 1) :
    ∃ (G_c : MvPowerSeries D.Φ (New.valRingCp p)) (a : D.Φ → ℂ_[p]),
      (∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^
        (-(1 / ((p : ℝ) - 1) -
          (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ)))) ∧
      ∀ l₂ : D.Φ →₀ ℕ,
        MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) R.model G_c) =
          (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]) := by
  obtain ⟨G_c, a, ha, hdiv⟩ :=
    exists_allPrime_character_expLinearSeries_of_primitiveJacobian (D := D) R
      (isPrimitiveMarkedJacobianAt_of_hX R hX_int hX_det)
  refine ⟨G_c, a, fun τ ↦ ?_, hdiv⟩
  rw [ha τ, carryWeightRadius_cmRowOccupancy_eq_cmFieldWord_radius hcop hp_d τ]

/-- **ONE CURRENT-TREE M1 H.1 SUPPLIER ON `ERH.JointStageRealization` (`EF-PLAN-002` `C-LOWER-H1`
for `carbon-9`):**
on the frozen M1 `R : ∀ s, ERH.JointStageRealization P s` (ZERO loose `(TM, hv, F, hKF, G)`, ZERO
re-chosen stage!), discharges **`AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model)`** across
ALL prime regimes — **UNCONDITIONALLY ELIMINATING**:
- `hU0_all` (discharged by `JointStageRealization.norm_constantCoeff_U_eq_one`),
- `h_cubical_two` (discharged by all-prime `MarkedStageCubicalFrame.hasCubicalFrameAt_of_principalOffLevelLocalChart`),
- ALL three character hypotheses (`h_bad_d`, `h_bad_q0`, `h_good_char`),
- ALL `h_matched_lieChart` / extra-chart hypotheses (built directly on `R`'s own fixed origin chart
  `(R.originOpen, R.originCoords)` via `exists_allPrime_character_expLinearSeries_of_primitiveJacobian`!),
- ALL `w`/`pr`/`h_exit_le`/`AuxPrimeMarked` obligations,
- ALL level primes, ALL high primes `p > 2 * D.natB`, and ALL ordinary / completely split /
  empty-exit / no-near-pair small and medium primes! -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hN₀ : ∀ s : ℕ,
      ∃ (J₀ : Type) (_ : Finite J₀) (d₀ : ℕ) (N₀ : LineBundle (R s).modelStage.principal.group.left J₀),
        N₀.IsProjEmbedding (R s).modelStage.principal.group.hom ∧
        N₀.picClass = d₀ • (R s).modelStage.principal.line.picClass)
    (localCharts : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      Nonempty (PrincipalOffLevelLocalChart
        ((R s).model.extendField_of_v_eq_one (R s).v_eq_one (R s).model.K le_rfl)
        (R s).modelStage.principal (R s).modelStage.parallelogram
        (R s).modelStage.uniformisation (R s).modelStage.lattice
        (R s).modelStage_powers p))
    (hX_all : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))).det‖ = 1)
    (h_bad_prim : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors → IsPrimitiveMarkedJacobianAt (R s) p)
    (h_small_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        ∀ τ ∈ D.bPlaces,
          IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) := by
  have h_cubical : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      HasCubicalFrameAt (D := D) (R D.towerExp).model p := by
    intro D p _ _
    obtain ⟨J₀, _, d₀, N₀, hN₀_emb, _⟩ := hN₀ D.towerExp
    have : New.Variety.HasProjEmbedding (R D.towerExp).modelStage.principal.group.hom := ⟨hN₀_emb⟩
    obtain ⟨ch⟩ := localCharts D.towerExp p
    exact hasCubicalFrameAt_of_principalOffLevelLocalChart (R D.towerExp).model
      (R D.towerExp).v_eq_one (R D.towerExp).model.K le_rfl (R D.towerExp).modelStage p ch
  refine allDataH1LocalFormalModuleBound_of_cubicalFrame_carryRadius (fun s ↦ (R s).model)
    fun D l _ ↦ ⟨?_, ?_, ?_⟩
  · -- Regime 1: ALL bad primes `p ∈ insert P.d P.q₀.primeFactors` (incl. `p = 2`, `p = P.d`, wild ramified)
    intro ι _ _ hbad
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨G_c, a, ha, hdiv⟩ :=
      exists_allPrime_character_expLinearSeries_of_primitiveJacobian (D := D) (R D.towerExp)
        (h_bad_prim D.towerExp ι.prime hbad)
    exact ⟨JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime,
      h_cubical D ι.prime, G_c, a, ha, hdiv (Finsupp.equivFunOnFinite.symm l)⟩
  · -- Regime 2: ALL small primes `3 ≤ p ≤ D.k`, `p ∉ insert P.d P.q₀.primeFactors`
    -- (ordinary / completely split / empty-exit / no-near-pair primes discharged automatically!)
    intro ι h0 h1 hnotS hpk
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    have hp_not_q0 : (ι.prime : ℕ) ∉ P.q₀.primeFactors := fun hm ↦ hnotS (Finset.mem_insert_of_mem hm)
    have hp_d : (ι.prime : ℕ) ≠ P.d := fun heq ↦ hnotS (heq ▸ Finset.mem_insert_self _ _)
    have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
      P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hp_not_q0
    obtain ⟨G_c, a, ha, hdiv⟩ :=
      exists_unramified_character_expLinearSeries_of_hX (D := D) (R D.towerExp) hcop hp_d
        (hX_all D.towerExp ι.prime hcop hp_d).1 (hX_all D.towerExp ι.prime hcop hp_d).2
    by_cases hnp : ∃ τ e', D.IsNearPair ι.prime (P.frobExitSet D.towerExp ι.prime) τ e'
    · obtain ⟨Lg, N, hLg, hN, hunit⟩ := h_small_dlog D ι.prime hcop hp_d h0 h1 hnotS hpk hnp
      exact DirectSmallPrimeData.of_cubicalFrame hcop hp_d
        (JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime)
        (h_cubical D ι.prime) G_c ha hdiv hLg hN hunit
    · push Not at hnp
      exact DirectSmallPrimeData.of_cubicalFrame_noNearPairs hcop hp_d
        (JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime)
        (h_cubical D ι.prime) hnp G_c ha hdiv
  · -- Regime 3: ALL large primes `D.k < p`, `p ∉ insert P.d P.q₀.primeFactors`
    -- (high primes `p > 2 * D.natB` AND ordinary / completely split / empty-exit medium primes discharged automatically!)
    intro ι h0 h1 hnotS hkp
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    have hp_not_q0 : (ι.prime : ℕ) ∉ P.q₀.primeFactors := fun hm ↦ hnotS (Finset.mem_insert_of_mem hm)
    have hp_d : (ι.prime : ℕ) ≠ P.d := fun heq ↦ hnotS (heq ▸ Finset.mem_insert_self _ _)
    have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
      P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hp_not_q0
    exact DirectLargePrimeData.of_cubicalFrame hcop hp_d
      (JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime)
      (hX_all D.towerExp ι.prime hcop hp_d).1 (hX_all D.towerExp ι.prime hcop hp_d).2
      (fun _ ↦ h_cubical D ι.prime)
      (fun _ _ ↦ exists_unramified_character_expLinearSeries_of_hX (D := D) (R D.towerExp) hcop hp_d
        (hX_all D.towerExp ι.prime hcop hp_d).1 (hX_all D.towerExp ι.prime hcop hp_d).2)
      (fun hle h1ex ↦ h_large_dlog D ι.prime hcop hp_d h0 h1 hnotS hkp hle h1ex)

/-- **Team E T8 (`erh-17`/`erh-13` v20/`erh-10`/`erh-30`) Direct M1 H.1 Supplier on
`ERH.JointStageRealization` (`EF-PLAN-002` `C-LOWER-H1`):**
consumes `UnramifiedTateFirstExitData` + `erh-13` v20's `ScaledLogDerivIntegral.h_other_int_of_rowData`
(`UnramifiedTateFreeRowsData ∨ UnramifiedTateEtaleCycleData`) directly into
`allDataH1LocalFormalModuleBound_of_jointStageRealization` (ZERO `hU0_all`, ZERO `h_cubical_two`,
ZERO character hypotheses)! -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_tate
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hN₀ : ∀ s : ℕ,
      ∃ (J₀ : Type) (_ : Finite J₀) (d₀ : ℕ) (N₀ : LineBundle (R s).modelStage.principal.group.left J₀),
        N₀.IsProjEmbedding (R s).modelStage.principal.group.hom ∧
        N₀.picClass = d₀ • (R s).modelStage.principal.line.picClass)
    (localCharts : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      Nonempty (PrincipalOffLevelLocalChart
        ((R s).model.extendField_of_v_eq_one (R s).v_eq_one (R s).model.K le_rfl)
        (R s).modelStage.principal (R s).modelStage.parallelogram
        (R s).modelStage.uniformisation (R s).modelStage.lattice
        (R s).modelStage_powers p))
    (hX_all : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))).det‖ = 1)
    (h_bad_prim : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors → IsPrimitiveMarkedJacobianAt (R s) p)
    (h_small_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_tate : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      (∀ τ ∈ D.bPlaces, Nonempty (UnramifiedTateFirstExitData (R D.towerExp).model p hcop hp_d τ)) ∧
      (∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
        Nonempty (UnramifiedTateFreeRowsData (R D.towerExp).model p hcop hp_d j) ∨
          Nonempty (UnramifiedTateEtaleCycleData (R D.towerExp).model p hcop hp_d j))) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) := by
  refine allDataH1LocalFormalModuleBound_of_jointStageRealization R hN₀ localCharts hX_all
    h_bad_prim h_small_dlog fun D p _ _ hcop hp_d h0 h1 hnotS hkp hle h1ex ↦ ?_
  obtain ⟨J₀, _, d₀, N₀, hN₀_emb, _⟩ := hN₀ D.towerExp
  have : New.Variety.HasProjEmbedding (R D.towerExp).modelStage.principal.group.hom := ⟨hN₀_emb⟩
  obtain ⟨ch⟩ := localCharts D.towerExp p
  have H_cub := hasCubicalFrameAt_of_principalOffLevelLocalChart (R D.towerExp).model
    (R D.towerExp).v_eq_one (R D.towerExp).model.K le_rfl (R D.towerExp).modelStage p ch
  have hU0 := JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) p
  obtain ⟨hE, h_row⟩ := h_large_tate D p hcop hp_d h0 h1 hnotS hkp hle h1ex
  exact exists_scaledLogDeriv_isLeastDegUnit_of_unramified_eigenbases (R D.towerExp).model
    hcop hp_d hU0 H_cub (hX_all D.towerExp p hcop hp_d).1 (hX_all D.towerExp p hcop hp_d).2 hE
    (h_other_int_of_rowData (R D.towerExp).model hcop hp_d hU0 H_cub
      (hX_all D.towerExp p hcop hp_d).1 (hX_all D.towerExp p hcop hp_d).2 h_row)

/-- **UNIFIED M1 `ERH.LowerWitness` CALLER ON `ERH.JointStageRealization` (for `carbon-9` / `carbon-7`):**
shares ONE `ERH.JointStageRealization P s` and ONE `PrincipalOffLevelLocalChart` family across BOTH
`C/END-26` (off-level FJ) and `C/END-28` (off-level H.1), with ZERO `hU0_all`, ZERO `h_cubical_two`,
ZERO `h_bad_d`, ZERO `h_bad_q0`, ZERO `h_good_char`, ZERO `h_matched_lieChart`, ZERO `hvac`, and
ZERO `hv`! -/
theorem lowerWitness_of_jointStageRealization
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (h_vac_unit : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ‖(New.ιₚ (P.vacuumScale s / (R P s).model.a) : ℂ_[p])‖ = 1)
    (hN₀ : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (J₀ : Type) (_ : Finite J₀) (d₀ : ℕ) (N₀ : LineBundle (R P s).modelStage.principal.group.left J₀),
        N₀.IsProjEmbedding (R P s).modelStage.principal.group.hom ∧
        N₀.picClass = d₀ • (R P s).modelStage.principal.line.picClass)
    (localCharts : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      Nonempty (PrincipalOffLevelLocalChart
        ((R P s).model.extendField_of_v_eq_one (R P s).v_eq_one (R P s).model.K le_rfl)
        (R P s).modelStage.principal (R P s).modelStage.parallelogram
        (R P s).modelStage.uniformisation (R P s).modelStage.lattice
        (R P s).modelStage_powers p))
    (hX_all : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R P s).model.X τ).map (New.ιₚ.comp (R P s).model.K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R P s).model.X τ).map (New.ιₚ.comp (R P s).model.K.val.toRingHom))).det‖ = 1)
    (h_bad_prim : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors → IsPrimitiveMarkedJacobianAt (R P s) p)
    (h_small_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R P D.towerExp).model.U.map
            (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_tate : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      (∀ τ ∈ D.bPlaces, Nonempty (UnramifiedTateFirstExitData (R P D.towerExp).model p hcop hp_d τ)) ∧
      (∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
        Nonempty (UnramifiedTateFreeRowsData (R P D.towerExp).model p hcop hp_d j) ∨
          Nonempty (UnramifiedTateEtaleCycleData (R P D.towerExp).model p hcop hp_d j))) :
    ERH.LowerWitness (fun P : New.Parameters k ↦ ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) :=
  ERH.lowerWitness_of_fiveRegime_thetaModel k (fun P s ↦ (R P s).model) h_vac_unit
    (fun P s ↦ isPrimitiveSection_of_v_eq_one (R P s).v_eq_one)
    (fun P ↦ fixedMarginalFiniteJetImage_of_offLevel
      (fixedMarginalFiniteJetImageOffLevel_of_markedStage_localCharts_of_globalProjectivePower
        (fun s ↦ (R P s).model) (fun s ↦ (R P s).v_eq_one)
        (fun s ↦ (R P s).model.K) (fun _ ↦ le_rfl)
        (fun s ↦ (R P s).modelStage) (fun s ↦ (R P s).hvac_modelStage)
        (hN₀ P) (localCharts P)))
    (fun P ↦ allDataH1LocalFormalModuleBound_of_jointStageRealization_tate
      (R P) (hN₀ P) (localCharts P) (hX_all P)
      (h_bad_prim P) (h_small_dlog P) (h_large_tate P))

/-- **Zero-`localCharts` M1 H.1 Supplier on `ERH.JointStageRealization` (`carbon-32` `OffLevelPrincipalChart`
§6H + `erh-13` v20):** eliminates `localCharts` completely via
`JointStageRealization.exists_principalOffLevelLocalChart_over`, needing only special-fibre
degree-3 tangent separation `sepTan₃` on `(R s).modelStage`! -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_sepTan3
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hN₀ : ∀ s : ℕ,
      ∃ (J₀ : Type) (_ : Finite J₀) (d₀ : ℕ) (N₀ : LineBundle (R s).modelStage.principal.group.left J₀),
        N₀.IsProjEmbedding (R s).modelStage.principal.group.hom ∧
        N₀.picClass = d₀ • (R s).modelStage.principal.line.picClass)
    (h_sepTan₃ : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      let B := (R s).modelStage
      SeparatesTangentAtZero
        (specialFibre (R s).model.K.val.toRingHom (B.principal.model B.parallelogram) p)
        (((B.principal.model B.parallelogram).line.pull
          (fibreMap (R s).model.K.val.toRingHom (B.principal.model B.parallelogram) p)).pow 3))
    (hX_all : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))).det‖ = 1)
    (h_bad_prim : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors → IsPrimitiveMarkedJacobianAt (R s) p)
    (h_small_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_tate : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      (∀ τ ∈ D.bPlaces, Nonempty (UnramifiedTateFirstExitData (R D.towerExp).model p hcop hp_d τ)) ∧
      (∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
        Nonempty (UnramifiedTateFreeRowsData (R D.towerExp).model p hcop hp_d j) ∨
          Nonempty (UnramifiedTateEtaleCycleData (R D.towerExp).model p hcop hp_d j))) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) :=
  allDataH1LocalFormalModuleBound_of_jointStageRealization_tate R hN₀
    (fun s p _ _ ↦ JointStageRealization.exists_principalOffLevelLocalChart_over (R s)
      (R s).model.K le_rfl p (h_sepTan₃ s p))
    hX_all h_bad_prim h_small_dlog h_large_tate

end JointStageRealizationH1

/-! ## §9. Étale-Cycle `UnramifiedTateEtaleCycleData` Constructor on `ERH.JointStageRealization` (`EF-PLAN-002` `C-LOWER-H1`) -/

section EtaleCycleConstructor

open AlgebraicGeometry CategoryTheory CommRingCat Matrix NumberField New New.Space
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-- Elementary ultrametric `p`-power convergence for `1`-units in `ℂ_[p]`:
if `‖u - 1‖ ≤ c` and `(p : ℝ)⁻¹ ≤ c`, `c < 1`, then `‖u ^ (p ^ n) - 1‖ ≤ c ^ (n + 1)` for all `n`. -/
private lemma norm_pow_prime_pow_sub_one_le {p : ℕ} [hp : Fact p.Prime] {u : ℂ_[p]} {c : ℝ}
    (hp_le : (p : ℝ)⁻¹ ≤ c) (hc1 : c < 1) (hu : ‖u - 1‖ ≤ c) :
    ∀ n : ℕ, ‖u ^ (p ^ n) - 1‖ ≤ c ^ (n + 1) := by
  have hc0 : 0 ≤ c := le_trans (inv_nonneg.2 (Nat.cast_nonneg p)) hp_le
  have hstep : ∀ (x : ℂ_[p]) (r : ℝ), 0 ≤ r → r ≤ c → ‖x - 1‖ ≤ r → ‖x ^ p - 1‖ ≤ c * r := by
    intro x r hr0 hrc hx
    let δ : ℂ_[p] := x - 1
    have hx_eq : x = 1 + δ := by simp [δ]
    have hpow : x ^ p - 1 = ∑ k ∈ Finset.Icc 1 p, ((p.choose k : ℕ) : ℂ_[p]) * δ ^ k := by
      rw [hx_eq, add_comm 1 δ, add_pow, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one, add_sub_cancel_right]
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.2 (by have := Finset.mem_Icc.1 hk; omega),
          by have := Finset.mem_Icc.1 hk; omega⟩)
        (fun k _ ↦ by simp [mul_comm])
    rw [hpow]
    have hterm : ∀ k ∈ Finset.Icc 1 p, ‖((p.choose k : ℕ) : ℂ_[p]) * δ ^ k‖ ≤ c * r := by
      intro k hk
      obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.1 hk
      by_cases hkeq : k = p
      · rw [hkeq, Nat.choose_self, Nat.cast_one, one_mul, norm_pow]
        have hr1 : r ≤ 1 := hrc.trans hc1.le
        have h2p : 2 ≤ p := hp.out.two_le
        calc ‖δ‖ ^ p ≤ r ^ p := pow_le_pow_left₀ (norm_nonneg _) hx p
          _ ≤ r ^ 2 := pow_le_pow_of_le_one hr0 hr1 h2p
          _ = r * r := sq r
          _ ≤ c * r := mul_le_mul_of_nonneg_right hrc hr0
      · have hklt : k < p := lt_of_le_of_ne hkp hkeq
        have hdvd : p ∣ p.choose k := hp.out.dvd_choose_self (by omega) hklt
        obtain ⟨m, hm⟩ := hdvd
        have hm_le : ∀ n : ℕ, ‖(n : ℂ_[p])‖ ≤ 1 := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Nat.cast_succ]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))
        have hch_le : ‖((p.choose k : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
          rw [hm, Nat.cast_mul, norm_mul, New.norm_p_eq_inv]
          exact mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg p)) (hm_le m)
        have hr1 : r ≤ 1 := hrc.trans hc1.le
        have hdk_le : ‖δ ^ k‖ ≤ r := by
          rw [norm_pow]
          calc ‖δ‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg _) hx k
            _ ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1 hk1
            _ = r := pow_one r
        rw [norm_mul]
        exact mul_le_mul (hch_le.trans hp_le) hdk_le (norm_nonneg _) hc0
    have hsum_le : ∀ S : Finset ℕ, (∀ k ∈ S, ‖((p.choose k : ℕ) : ℂ_[p]) * δ ^ k‖ ≤ c * r) →
        ‖∑ k ∈ S, ((p.choose k : ℕ) : ℂ_[p]) * δ ^ k‖ ≤ c * r := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => rw [Finset.sum_empty, norm_zero]; exact mul_nonneg hc0 hr0
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hS a (Finset.mem_insert_self _ _))
            (ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk)))
    exact hsum_le (Finset.Icc 1 p) hterm
  intro n
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ, pow_mul]
    have hcn_le : c ^ (n + 1) ≤ c := by
      calc c ^ (n + 1) ≤ c ^ 1 := pow_le_pow_of_le_one hc0 hc1.le (by omega)
        _ = c := pow_one c
    calc ‖(u ^ p ^ n) ^ p - 1‖ ≤ c * c ^ (n + 1) :=
          hstep (u ^ p ^ n) (c ^ (n + 1)) (pow_nonneg hc0 _) hcn_le ih
      _ = c ^ (n + 2) := by ring

/-- **Power-series convergence to `0` of iterates of a contracting formal endomorphism (`hlim_Sb`):**
if `Xe` has zero constant terms and invertible Jacobian, and `Sb` satisfies
`(Sb i).subst Xe = rescale w (Xe i)` with `∀ l, ‖w l‖ ≤ c_lim < 1`, then for any `2 ≤ q_lim` the
iterates `Tate.LimitEndomorphism.iter Sb (q_lim ^ n)` converge coefficientwise to `0` at rate
`c_lim ^ N` below every degree `m`! -/
private theorem congrBelow_zero_iter_of_rescale_lt_one
    {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Xe Sb : ι → MvPowerSeries ι K}
    (hXe0 : ∀ i, MvPowerSeries.constantCoeff (Xe i) = 0)
    (hX_det : IsUnit (Tate.FormalInverse.jac Xe).det)
    (hSb0 : ∀ i, MvPowerSeries.constantCoeff (Sb i) = 0)
    {w : ι → K} {c_lim : ℝ} (hc0 : 0 < c_lim) (hc1 : c_lim < 1)
    (hw : ∀ l : ι, ‖w l‖ ≤ c_lim)
    (hXSb : ∀ i, (Sb i).subst Xe = MvPowerSeries.rescale w (Xe i))
    {q_lim : ℕ} (hq : 2 ≤ q_lim) :
    ∀ N m : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i : ι,
      Tate.LimitEndomorphism.CongrBelow (c_lim ^ N) m (0 : MvPowerSeries ι K)
        (Tate.LimitEndomorphism.iter Sb (q_lim ^ n) i) := by
  have hinv_mat : ∃ W : Matrix ι ι K,
      Tate.FormalInverse.jac Xe * W = 1 ∧ W * Tate.FormalInverse.jac Xe = 1 :=
    ⟨(Tate.FormalInverse.jac Xe)⁻¹, Matrix.mul_nonsing_inv _ hX_det, Matrix.nonsing_inv_mul _ hX_det⟩
  obtain ⟨W, hJW, hWJ⟩ := hinv_mat
  obtain ⟨Ye, hYe0, _, hXeYe, _⟩ := Tate.FormalInverse.exists_inverse hXe0 hJW hWJ
  have hXe_sub : MvPowerSeries.HasSubst Xe := MvPowerSeries.hasSubst_of_constantCoeff_zero hXe0
  have hYe_sub : MvPowerSeries.HasSubst Ye := MvPowerSeries.hasSubst_of_constantCoeff_zero hYe0
  have hSb_sub : MvPowerSeries.HasSubst Sb := MvPowerSeries.hasSubst_of_constantCoeff_zero hSb0
  have hiter_Xe : ∀ (k : ℕ) (i : ι),
      (Tate.LimitEndomorphism.iter Sb k i).subst Xe =
        MvPowerSeries.rescale (fun l : ι ↦ w l ^ k) (Xe i) := by
    intro k
    induction k with
    | zero =>
      intro i
      rw [Tate.LimitEndomorphism.iter_zero, MvPowerSeries.subst_X hXe_sub]
      ext a; simp [MvPowerSeries.coeff_rescale]
    | succ k ih =>
      intro i
      rw [Tate.LimitEndomorphism.iter_succ,
        MvPowerSeries.subst_comp_subst_apply hSb_sub hXe_sub,
        show (fun j ↦ (Sb j).subst Xe) = fun j ↦ MvPowerSeries.rescale w (Xe j) from funext hXSb]
      have hres_subst : (Tate.LimitEndomorphism.iter Sb k i).subst
            (fun j ↦ MvPowerSeries.rescale w (Xe j)) =
          MvPowerSeries.rescale w ((Tate.LimitEndomorphism.iter Sb k i).subst Xe) := by
        conv_lhs =>
          arg 1
          ext j
          rw [MvPowerSeries.rescale_eq_subst]
        rw [← MvPowerSeries.subst_comp_subst_apply hXe_sub (.smul_X w),
          MvPowerSeries.rescale_eq_subst]
      rw [hres_subst, ih i]
      ext a
      simp only [MvPowerSeries.coeff_rescale, pow_succ, Finsupp.prod, Finset.prod_mul_distrib,
        mul_pow]
      ring
  have hiter_eq (k : ℕ) (i : ι) :
      Tate.LimitEndomorphism.iter Sb k i =
        (MvPowerSeries.rescale (fun l : ι ↦ w l ^ k) (Xe i)).subst Ye := by
    calc Tate.LimitEndomorphism.iter Sb k i
        = (Tate.LimitEndomorphism.iter Sb k i).subst MvPowerSeries.X := by
            rw [MvPowerSeries.subst_self, id_eq]
      _ = (Tate.LimitEndomorphism.iter Sb k i).subst (fun j ↦ (Xe j).subst Ye) := by
            congr 1; funext j; exact (hXeYe j).symm
      _ = ((Tate.LimitEndomorphism.iter Sb k i).subst Xe).subst Ye :=
            (MvPowerSeries.subst_comp_subst_apply hXe_sub hYe_sub _).symm
      _ = (MvPowerSeries.rescale (fun l : ι ↦ w l ^ k) (Xe i)).subst Ye := by
            rw [hiter_Xe k i]
  intro N m
  -- Finite set of all multi-indices `a` with `a.degree < m`
  let B_m : Finset (ι →₀ ℕ) :=
    (Fintype.piFinset fun _ : ι ↦ Finset.range m).image Finsupp.equivFunOnFinite.symm
  have hmem_Bm : ∀ a : ι →₀ ℕ, a.degree < m → a ∈ B_m := by
    intro a ha
    refine Finset.mem_image.2 ⟨fun i ↦ a i, Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_, ?_⟩
    · have hle : a i ≤ a.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (f := fun j ↦ a j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    · ext i; rfl
  let M_m : ℝ := 1 + ∑ i : ι, ∑ a ∈ B_m, ∑ α ∈ B_m,
    ‖MvPowerSeries.coeff α (Xe i)‖ * ‖MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)‖
  have hMm_pos : 0 < M_m := by
    have hnn : 0 ≤ ∑ i : ι, ∑ a ∈ B_m, ∑ α ∈ B_m,
        ‖MvPowerSeries.coeff α (Xe i)‖ * ‖MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  have hbound (k : ℕ) (i : ι) (a : ι →₀ ℕ) (ha : a.degree < m) :
      ‖MvPowerSeries.coeff a (Tate.LimitEndomorphism.iter Sb k i)‖ ≤ M_m * c_lim ^ k := by
    rw [hiter_eq k i, MvPowerSeries.coeff_subst hYe_sub]
    have hsupp : Function.support (fun α : ι →₀ ℕ ↦
        MvPowerSeries.coeff α (MvPowerSeries.rescale (fun l : ι ↦ w l ^ k) (Xe i)) •
          MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)) ⊆ (B_m : Set (ι →₀ ℕ)) := by
      intro α hα
      rw [Function.mem_support] at hα
      have hdeg_le : α.degree ≤ a.degree := by
        by_contra hgt
        push Not at hgt
        have h0 := Tate.LimitEndomorphism.coeff_finsuppProd_eq_zero hYe0 hgt
        exact hα (by rw [h0, smul_zero])
      exact Finset.mem_coe.2 (hmem_Bm α (lt_of_le_of_lt hdeg_le ha))
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hterm (α : ι →₀ ℕ) (_ : α ∈ B_m) :
        ‖MvPowerSeries.coeff α (MvPowerSeries.rescale (fun l : ι ↦ w l ^ k) (Xe i)) •
          MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)‖ ≤
        (‖MvPowerSeries.coeff α (Xe i)‖ * ‖MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)‖) *
          c_lim ^ k := by
      by_cases hα0 : α = 0
      · subst hα0
        have hc0_res : MvPowerSeries.coeff (0 : ι →₀ ℕ)
            (MvPowerSeries.rescale (fun l : ι ↦ w l ^ k) (Xe i)) = 0 := by
          rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_zero_eq_constantCoeff, hXe0 i, mul_zero]
        rw [hc0_res, zero_smul, norm_zero, MvPowerSeries.coeff_zero_eq_constantCoeff, hXe0 i,
          norm_zero, zero_mul, zero_mul]
      · rw [smul_eq_mul, MvPowerSeries.coeff_rescale, norm_mul, norm_mul]
        have hpos_deg : 1 ≤ α.degree := Nat.pos_of_ne_zero fun h0 ↦
          hα0 ((Finsupp.degree_eq_zero_iff α).1 h0)
        have hprod_le : ‖α.prod fun l e ↦ (w l ^ k) ^ e‖ ≤ c_lim ^ k := by
          rw [Finsupp.prod, norm_prod]
          have h1 : ∀ S : Finset ι,
              ∏ l ∈ S, ‖(w l ^ k) ^ α l‖ ≤ ∏ l ∈ S, (c_lim ^ k) ^ α l := fun S ↦ by
            induction S using Finset.induction_on with
            | empty => simp
            | @insert x S hx ih =>
              rw [Finset.prod_insert hx, Finset.prod_insert hx]
              refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                (pow_nonneg (pow_nonneg hc0.le k) _)
              rw [norm_pow, norm_pow]
              exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _)
                (pow_le_pow_left₀ (norm_nonneg _) (hw x) k) _
          have h2 : ∏ l ∈ α.support, (c_lim ^ k) ^ α l = (c_lim ^ k) ^ α.degree := by
            rw [Finset.prod_pow_eq_pow_sum]; rfl
          calc ∏ l ∈ α.support, ‖(w l ^ k) ^ α l‖
              ≤ (c_lim ^ k) ^ α.degree := (h1 α.support).trans_eq h2
            _ ≤ (c_lim ^ k) ^ 1 := pow_le_pow_of_le_one (pow_nonneg hc0.le k)
                (pow_le_one₀ hc0.le hc1.le) hpos_deg
            _ = c_lim ^ k := pow_one _
        calc ‖α.prod fun l e ↦ (w l ^ k) ^ e‖ * ‖MvPowerSeries.coeff α (Xe i)‖ *
              ‖MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)‖
            ≤ c_lim ^ k * ‖MvPowerSeries.coeff α (Xe i)‖ *
              ‖MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)) (norm_nonneg _)
          _ = (‖MvPowerSeries.coeff α (Xe i)‖ *
              ‖MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)‖) * c_lim ^ k := by ring
    have hsum1 := norm_sum_le B_m (fun α ↦
      MvPowerSeries.coeff α (MvPowerSeries.rescale (fun l : ι ↦ w l ^ k) (Xe i)) •
        MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e))
    have hsum2 : (∑ α ∈ B_m, ‖MvPowerSeries.coeff α (Xe i)‖ *
          ‖MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)‖) ≤ M_m := by
      have ha_mem : a ∈ B_m := hmem_Bm a ha
      have h1 : (∑ α ∈ B_m, ‖MvPowerSeries.coeff α (Xe i)‖ *
            ‖MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)‖) ≤
          ∑ a' ∈ B_m, ∑ α ∈ B_m, ‖MvPowerSeries.coeff α (Xe i)‖ *
            ‖MvPowerSeries.coeff a' (α.prod fun j e ↦ Ye j ^ e)‖ :=
        Finset.single_le_sum (f := fun a' ↦ ∑ α ∈ B_m, ‖MvPowerSeries.coeff α (Xe i)‖ *
          ‖MvPowerSeries.coeff a' (α.prod fun j e ↦ Ye j ^ e)‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) ha_mem
      have h2 : (∑ a' ∈ B_m, ∑ α ∈ B_m, ‖MvPowerSeries.coeff α (Xe i)‖ *
            ‖MvPowerSeries.coeff a' (α.prod fun j e ↦ Ye j ^ e)‖) ≤
          ∑ i' : ι, ∑ a' ∈ B_m, ∑ α ∈ B_m, ‖MvPowerSeries.coeff α (Xe i')‖ *
            ‖MvPowerSeries.coeff a' (α.prod fun j e ↦ Ye j ^ e)‖ :=
        Finset.single_le_sum (f := fun i' ↦ ∑ a' ∈ B_m, ∑ α ∈ B_m, ‖MvPowerSeries.coeff α (Xe i')‖ *
          ‖MvPowerSeries.coeff a' (α.prod fun j e ↦ Ye j ^ e)‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
      dsimp only [M_m]
      linarith
    calc ‖∑ α ∈ B_m, MvPowerSeries.coeff α (MvPowerSeries.rescale (fun l : ι ↦ w l ^ k) (Xe i)) •
            MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)‖
        ≤ ∑ α ∈ B_m, ‖MvPowerSeries.coeff α (MvPowerSeries.rescale (fun l : ι ↦ w l ^ k) (Xe i)) •
            MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)‖ := hsum1
      _ ≤ ∑ α ∈ B_m, (‖MvPowerSeries.coeff α (Xe i)‖ *
            ‖MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)‖) * c_lim ^ k :=
          Finset.sum_le_sum hterm
      _ = (∑ α ∈ B_m, ‖MvPowerSeries.coeff α (Xe i)‖ *
            ‖MvPowerSeries.coeff a (α.prod fun j e ↦ Ye j ^ e)‖) * c_lim ^ k :=
          (Finset.sum_mul ..).symm
      _ ≤ M_m * c_lim ^ k := mul_le_mul_of_nonneg_right hsum2 (pow_nonneg hc0.le k)
  have htend : Filter.Tendsto (fun n : ℕ ↦ c_lim ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1
  have hpos_eps : 0 < c_lim ^ N / M_m := div_pos (pow_pos hc0 N) hMm_pos
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.1 htend) (c_lim ^ N / M_m) hpos_eps
  refine ⟨K₀, fun n hn i a ha ↦ ?_⟩
  rw [map_zero, zero_sub, norm_neg]
  have hn_le_q : K₀ ≤ q_lim ^ n := hn.trans (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < q_lim)))
  have hck := hK₀ (q_lim ^ n) hn_le_q
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hc0.le _)] at hck
  calc ‖MvPowerSeries.coeff a (Tate.LimitEndomorphism.iter Sb (q_lim ^ n) i)‖
      ≤ M_m * c_lim ^ (q_lim ^ n) := hbound (q_lim ^ n) i a ha
    _ ≤ M_m * (c_lim ^ N / M_m) := mul_le_mul_of_nonneg_left hck.le hMm_pos.le
    _ = c_lim ^ N := mul_div_cancel₀ _ hMm_pos.ne'

/-- **Étale-Cycle CRT Endomorphism Element:**
at an unramified prime `p` (`hcop`, `hp_d`) and a CM mark `j : D.Φ` whose Frobenius cycle lies
entirely in the CM type (`∀ n, n ∉ P.frobExitSet D.towerExp p j`), there exists `b : 𝓞 (P.E D.towerExp)`
such that `‖ιₚ (Φ l b)‖ < 1` for EVERY `l : D.Φ` AND `‖ιₚ (Φ j (star b)) - 1‖ < 1`! -/
theorem exists_etaleCycle_crt_element {D : New.Data P} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d) (j : D.Φ)
    (h_etale : ∀ n : ℕ, n ∉ P.frobExitSet D.towerExp p j) :
    ∃ b : 𝓞 (P.E D.towerExp),
      (∀ l : D.Φ, ‖New.ιₚ (New.Φ l (b : P.E D.towerExp))‖ < 1) ∧
      ‖New.ιₚ (New.Φ j ((star b : 𝓞 (P.E D.towerExp)) : P.E D.towerExp)) - 1‖ < 1 := by
  have hp_q1 : ¬p ∣ P.q₁ D.towerExp := hp.out.coprime_iff_not_dvd.1 hcop
  have hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr kBase :=
    ERH.not_dvd_discr_of_not_dvd_q₁ P hp_q1
  let W := ERH.cmFieldWord (P.E D.towerExp) p
  let σ_star : P.E D.towerExp →+* ℂ := W.c (New.Φ j)
  let w_star : FinPlace (P.E D.towerExp) := New.placeOfEmb (New.ιₚ.comp σ_star)
  have h_disjoint : ∀ l : D.Φ, New.placeOfEmb (New.ιₚ.comp (New.Φ l)) ≠ w_star := by
    intro l heq
    let F_res := 𝓞 (P.E D.towerExp) ⧸ w_star.asIdeal
    have : Fact (w_star.asIdeal.IsMaximal) := ⟨w_star.isMaximal⟩
    let : Field F_res := Ideal.Quotient.field w_star.asIdeal
    have hp_mem : (p : 𝓞 (P.E D.towerExp)) ∈ w_star.asIdeal :=
      New.natCast_mem_placeOfEmb (σ := New.ιₚ.comp σ_star)
    let r : ℕ := w_star.asIdeal.inertiaDeg ℤ
    have hr_pos : 0 < r := w_star.asIdeal.inertiaDeg_pos ℤ
    have hcard : Fintype.card F_res = p ^ r := by
      have hq := w_star.q_eq_pow_inertiaDeg hp_mem
      have hnorm : w_star.q = Fintype.card F_res := by
        rw [New.FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      exact hnorm.symm.trans hq
    have : CharP F_res p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
      change Ideal.Quotient.mk w_star.asIdeal (p : 𝓞 (P.E D.towerExp)) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.2 hp_mem)
    let g_emb : F_res →+* IsLocalRing.ResidueField (New.embValRing (p := p)) :=
      Ideal.Quotient.lift w_star.asIdeal (reducedCMEmbedding p (New.Φ l)) fun t ht ↦ by
        have ht' : t ∈ (New.placeOfEmb (New.ιₚ.comp (New.Φ l))).asIdeal := heq.symm ▸ ht
        change cmPrimeResidue p (New.Φ l) (Ideal.Quotient.mk _ t) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.2 ht', map_zero]
    obtain ⟨n_fin, hn_eq⟩ := New.Raynaud.exists_frobenius_reading p
      (cmPrimeResidue p σ_star) g_emb hcard
    let m : ℕ := if n_fin.val = 0 then r else n_fin.val
    have hm_pos : 0 < m := by
      dsimp only [m]; split_ifs with h0
      · exact hr_pos
      · omega
    have hred_m (a : 𝓞 (P.E D.towerExp)) :
        reducedCMEmbedding p (New.Φ l) a = reducedCMEmbedding p σ_star a ^ p ^ m := by
      have h1 := hn_eq (Ideal.Quotient.mk w_star.asIdeal a)
      change reducedCMEmbedding p (New.Φ l) a = reducedCMEmbedding p σ_star a ^ p ^ n_fin.val at h1
      dsimp only [m]
      split_ifs with h0
      · rw [h0, pow_zero, pow_one] at h1
        rw [h1]
        let y : F_res := Ideal.Quotient.mk w_star.asIdeal a
        change cmPrimeResidue p σ_star y = (cmPrimeResidue p σ_star y) ^ p ^ r
        rw [← hcard, ← map_pow, FiniteField.pow_card]
      · exact h1
    have hΦ_eq : New.Φ l = W.g^[m] σ_star := by
      refine ERH.eq_of_reducedCMEmbedding_eq P hp_q1 hp_discr hp_d fun a ↦ ?_
      rw [hred_m a, ERH.reducedCMEmbedding_cmFieldWord_g_iterate σ_star m a]
    have hconj_comm : W.g^[m] σ_star = W.c (W.g^[m] (New.Φ j)) :=
      (W.comm.symm.iterate_left m) (New.Φ j)
    have hmark_l : W.mark (New.Φ l) := ((ERH.cmFieldWord_markEquiv (P.E D.towerExp) p).symm l).2
    have hmark_not : ¬W.mark (W.g^[m] (New.Φ j)) := by
      rw [hΦ_eq, hconj_comm] at hmark_l
      exact (W.cm (W.g^[m] (New.Φ j))).1 hmark_l
    have hm_exit : m ∈ P.frobExitSet D.towerExp p j := by
      rw [← ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d j]
      exact ⟨hm_pos, hmark_not⟩
    exact h_etale m hm_exit
  let S_other : Finset (FinPlace (P.E D.towerExp)) :=
    Finset.univ.image fun l : D.Φ ↦ New.placeOfEmb (New.ιₚ.comp (New.Φ l))
  have hcop_ideal : IsCoprime w_star.asIdeal (∏ w ∈ S_other, w.asIdeal) := by
    refine IsCoprime.prod_right fun w hw ↦ ?_
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hw
    have hne : w_star.asIdeal ≠ (New.placeOfEmb (New.ιₚ.comp (New.Φ l))).asIdeal := fun h ↦
      h_disjoint l (IsDedekindDomain.HeightOneSpectrum.ext h.symm)
    exact Ideal.isCoprime_iff_sup_eq.2 (Ideal.IsMaximal.coprime_of_ne w_star.isMaximal
      (New.placeOfEmb (New.ιₚ.comp (New.Φ l))).isMaximal hne)
  have h1_mem : (1 : 𝓞 (P.E D.towerExp)) ∈ w_star.asIdeal ⊔ ∏ w ∈ S_other, w.asIdeal := by
    rw [Ideal.isCoprime_iff_sup_eq.1 hcop_ideal]; exact Submodule.mem_top
  obtain ⟨x, hx, b, hb, hxb⟩ := Submodule.mem_sup.1 h1_mem
  refine ⟨b, fun l ↦ ?_, ?_⟩
  · have hb_l : b ∈ (New.placeOfEmb (New.ιₚ.comp (New.Φ l))).asIdeal :=
      (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_image.2 ⟨l, Finset.mem_univ l, rfl⟩))) hb
    exact (New.mem_placeOfEmb (σ := New.ιₚ.comp (New.Φ l)) b).1 hb_l
  · have hbm1 : b - 1 ∈ w_star.asIdeal := by
      have : b - 1 = -x := by linear_combination hxb
      rw [this]; exact w_star.asIdeal.neg_mem hx
    have hlt := (New.mem_placeOfEmb (σ := New.ιₚ.comp σ_star) (b - 1)).1 hbm1
    have heq : New.Φ j ((star b : 𝓞 (P.E D.towerExp)) : P.E D.towerExp) - 1 =
        σ_star ((b - 1 : 𝓞 (P.E D.towerExp)) : P.E D.towerExp) := by
      have h1 : σ_star ((b - 1 : 𝓞 (P.E D.towerExp)) : P.E D.towerExp) =
          star (New.Φ j (b : P.E D.towerExp)) - 1 := by
        change star (New.Φ j ((b - 1 : 𝓞 (P.E D.towerExp)) : P.E D.towerExp)) = _
        simp [map_sub]
      rw [h1]
      congr 1
      change New.Φ j (star (b : P.E D.towerExp)) = star (New.Φ j (b : P.E D.towerExp))
      exact New.map_star_complex (New.Φ j) (b : P.E D.towerExp)
    have hlt' : ‖New.ιₚ (σ_star ((b - 1 : 𝓞 (P.E D.towerExp)) : P.E D.towerExp))‖ < 1 := hlt
    rw [← heq, map_sub, map_one] at hlt'
    exact hlt'

/-- **DIRECT `UnramifiedTateEtaleCycleData` CONSTRUCTOR ON FROZEN M1 `ERH.JointStageRealization`
(`EF-PLAN-002` `C-LOWER-H1`):**
for ANY frozen M1 `R : ERH.JointStageRealization P D.towerExp`, ANY odd unramified prime `3 ≤ p`
(`hcop`, `hp_d`) with `[HasProjEmbedding R.chartStage.principal.group.hom]` and `(hX_int, hX_det)`,
and ANY étale-cycle mark `j : D.Φ` (`∀ n, n ∉ P.frobExitSet D.towerExp p j`), constructs
`UnramifiedTateEtaleCycleData R.model p hcop hp_d j` directly from `exists_originLieChart_dilation`
+ `exists_etaleCycle_crt_element` + `congrBelow_zero_iter_of_rescale_lt_one` +
`JointStageRealization.norm_coeff_rescale_actualVarpi_X_le_one`, reducing the entire étale-cycle
branch of `erh-13` v20's `h_other_int_of_rowData` to the single Rosati adjoint-unit clause `hAdjUnit`! -/
theorem JointStageRealization.exists_unramifiedTateEtaleCycleData
    {D : New.Data P} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hp3 : 3 ≤ p) (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (R : ERH.JointStageRealization P D.towerExp)
    [New.Variety.HasProjEmbedding R.chartStage.principal.group.hom]
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))).det‖ = 1)
    (j : D.Φ) (h_etale : ∀ n : ℕ, n ∉ P.frobExitSet D.towerExp p j)
    (hAdjUnit_order :
      let X₁ := fun σ : D.Φ ↦ (R.model.X σ).map (New.ιₚ.comp R.model.K.val.toRingHom)
      ∀ (b : 𝓞 (P.E D.towerExp)) (Sp Sb Sb' : D.Φ → MvPowerSeries D.Φ ℂ_[p]),
        (∀ i a, ‖MvPowerSeries.coeff a (Sp i)‖ ≤ 1) → (∀ i, MvPowerSeries.constantCoeff (Sp i) = 0) →
        (∀ i, (Sp i).subst X₁ = MvPowerSeries.rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) (X₁ i)) →
        (∀ i a, ‖MvPowerSeries.coeff a (Sb i)‖ ≤ 1) → (∀ i, MvPowerSeries.constantCoeff (Sb i) = 0) →
        (∀ i, (Sb i).subst X₁ = MvPowerSeries.rescale (fun l ↦ New.ιₚ (New.Φ l (b : P.E D.towerExp))) (X₁ i)) →
        (∀ i a, ‖MvPowerSeries.coeff a (Sb' i)‖ ≤ 1) → (∀ i, MvPowerSeries.constantCoeff (Sb' i) = 0) →
        (∀ i, (Sb' i).subst X₁ =
          MvPowerSeries.rescale (fun l ↦ New.ιₚ (New.Φ l ((star b : 𝓞 (P.E D.towerExp)) : P.E D.towerExp))) (X₁ i)) →
        ∀ P' Vu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p],
          Tate.LogDerivativeUnitOfCube.IsPoincare p
            (MvPowerSeries.C (MvPowerSeries.constantCoeff
              (R.model.U.map (New.ιₚ.comp R.model.K.val.toRingHom)))⁻¹ *
              R.model.U.map (New.ιₚ.comp R.model.K.val.toRingHom))
            X₁ Sp P' Vu →
          ∃ Wu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p], (∀ e, ‖MvPowerSeries.coeff e Wu‖ ≤ 1) ∧
            Wu * P'.subst (Sum.elim (fun x ↦ MvPowerSeries.rename Sum.inl (Sb' x))
              fun y ↦ MvPowerSeries.X (Sum.inr y)) =
              P'.subst (Sum.elim (fun x ↦ MvPowerSeries.X (Sum.inl x))
                fun y ↦ MvPowerSeries.rename Sum.inr (Sb y))) :
    Nonempty (UnramifiedTateEtaleCycleData R.model p hcop hp_d j) := by
  let := R.chartStage.action
  let := geometricChartAlgebra p
  let R_p := New.embValRing (p := p)
  obtain ⟨U, z_p, m_p, Y, hY, loc, hdil⟩ := exists_originLieChart_dilation R p
  obtain ⟨b, hb_lt, hstar_lt⟩ := exists_etaleCycle_crt_element (D := D) hcop hp_d j h_etale
  let X_C : D.Φ → MvPowerSeries D.Φ ℂ := fun i ↦ (R.model.X i).map R.model.K.val.toRingHom
  let X₁ : D.Φ → MvPowerSeries D.Φ ℂ_[p] := fun i ↦ (R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom)
  have hX₁_eq (i : D.Φ) : X₁ i = (X_C i).map New.ιₚ := by
    dsimp only [X₁, X_C]; rw [MvPowerSeries.map_map]
  have hXC0 (i : D.Φ) : MvPowerSeries.constantCoeff (X_C i) = 0 := by
    simp only [X_C, MvPowerSeries.constantCoeff_map, R.model.hX₀ i, map_zero]
  have hX₁0 (i : D.Φ) : MvPowerSeries.constantCoeff (X₁ i) = 0 := by
    simp only [X₁, MvPowerSeries.constantCoeff_map, R.model.hX₀ i, map_zero]
  -- Helper: formal order pullback mapped to `ℂ_[p]` for any `a : 𝓞 (P.E D.towerExp)`
  let S_ord (a : 𝓞 (P.E D.towerExp)) : D.Φ → MvPowerSeries D.Φ ℂ_[p] := fun i ↦
    (New.Raynaud.formalOrderPullback hY (New.valRingCp p) a (MvPowerSeries.X i)).map
      (algebraMap (New.valRingCp p) ℂ_[p])
  have hS_int (a : 𝓞 (P.E D.towerExp)) (i : D.Φ) (e : D.Φ →₀ ℕ) :
      ‖MvPowerSeries.coeff e (S_ord a i)‖ ≤ 1 := by
    dsimp only [S_ord]
    rw [MvPowerSeries.coeff_map]
    exact (MvPowerSeries.coeff e (New.Raynaud.formalOrderPullback hY (New.valRingCp p) a
      (MvPowerSeries.X i))).2
  have hS0 (a : 𝓞 (P.E D.towerExp)) (i : D.Φ) : MvPowerSeries.constantCoeff (S_ord a i) = 0 := by
    dsimp only [S_ord]
    rw [MvPowerSeries.constantCoeff_map,
      New.Raynaud.formalOrderPullback_center hY (New.valRingCp p) a i, map_zero]
  have hS_subst (a : 𝓞 (P.E D.towerExp)) (i : D.Φ) :
      (S_ord a i).subst X₁ =
        MvPowerSeries.rescale (fun l : D.Φ ↦ New.ιₚ (New.Φ l (a : P.E D.towerExp))) (X₁ i) := by
    have hd := congrArg (MvPowerSeries.map New.ιₚ) (hdil a i)
    have hmap_res : (MvPowerSeries.rescale
        (fun l : D.Φ ↦ New.Φ l (a : P.E D.towerExp)) (X_C i)).map New.ιₚ =
        MvPowerSeries.rescale (fun l : D.Φ ↦ New.ιₚ (New.Φ l (a : P.E D.towerExp)))
          ((X_C i).map New.ιₚ) := by
      ext e
      simp only [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul, Finsupp.prod,
        map_prod, map_pow]
    rw [hmap_res,
      MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hXC0),
      MvPowerSeries.map_map, MvPowerSeries.map_map] at hd
    have hcomp : New.ιₚ.comp (algebraMap R_p ℂ) =
        (algebraMap (New.valRingCp p) ℂ_[p]).comp (algebraMap R_p (New.valRingCp p)) := rfl
    have hS_map : S_ord a i =
        (New.Raynaud.parameterValue z_p (a • Y) i).map (New.ιₚ.comp (algebraMap R_p ℂ)) := by
      dsimp only [S_ord]
      rw [New.Raynaud.formalOrderPullback_X, MvPowerSeries.map_map, hcomp]
    have hfun_X : (fun l : D.Φ ↦ (X_C l).map New.ιₚ) = X₁ := funext fun l ↦ (hX₁_eq l).symm
    rw [hS_map, ← hfun_X, ← hd]
    exact congrArg (MvPowerSeries.rescale _) (hX₁_eq i)
  let Sp := S_ord (p : 𝓞 (P.E D.towerExp))
  let Sb := S_ord b
  let Sb' := S_ord (star b)
  have hXp (i : D.Φ) : (Sp i).subst X₁ = MvPowerSeries.rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) (X₁ i) := by
    simpa only [Sp, map_natCast] using hS_subst (p : 𝓞 (P.E D.towerExp)) i
  -- Choose common contraction constant `c_lim ∈ [(p : ℝ)⁻¹, 1)`
  let max_b : ℝ := Finset.univ.sup' ⟨j, Finset.mem_univ j⟩
    (fun l : D.Φ ↦ ‖New.ιₚ (New.Φ l (b : P.E D.towerExp))‖)
  let u₀ : ℂ_[p] := New.ιₚ (New.Φ j ((star b : 𝓞 (P.E D.towerExp)) : P.E D.towerExp))
  let c_lim : ℝ := max ((p : ℝ)⁻¹) (max ‖u₀ - 1‖ max_b)
  have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
  have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
  have hmax_b_lt1 : max_b < 1 :=
    (Finset.sup'_lt_iff (⟨j, Finset.mem_univ j⟩ : Finset.univ.Nonempty)).2 fun l _ ↦ hb_lt l
  have hc_pos : 0 < c_lim := lt_of_lt_of_le hp_inv_pos (le_max_left _ _)
  have hc1 : c_lim < 1 := max_lt hp_inv_lt1 (max_lt hstar_lt hmax_b_lt1)
  have hw_le (l : D.Φ) : ‖New.ιₚ (New.Φ l (b : P.E D.towerExp))‖ ≤ c_lim :=
    (Finset.le_sup' (fun l' : D.Φ ↦ ‖New.ιₚ (New.Φ l' (b : P.E D.towerExp))‖)
      (Finset.mem_univ l)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hdet_u : IsUnit (Tate.FormalInverse.jac X₁).det := by
    refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
    have hd : (Tate.FormalInverse.jac X₁).det =
        (Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1) (X₁ τ)).det := rfl
    rw [hd] at h0
    rw [h0, norm_zero] at hX_det
    exact zero_ne_one hX_det
  have hlim_Sb := congrBelow_zero_iter_of_rescale_lt_one hX₁0 hdet_u (hS0 b) hc_pos hc1 hw_le
    (hS_subst b) hp.out.two_le
  have hu₀_sub_le : ‖u₀ - 1‖ ≤ c_lim := (le_max_left _ _).trans (le_max_right _ _)
  have hu₀_le1 : ‖u₀‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max (u₀ - 1) (1 : ℂ_[p])
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_le (hu₀_sub_le.trans hc1.le) le_rfl)
  have hSb'_eig : Matrix.mulVec (Tate.FormalInverse.jac Sb')
      (fun z ↦ Tate.FormalInverse.jac X₁ z j) = u₀ • (fun z ↦ Tate.FormalInverse.jac X₁ z j) := by
    ext i
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single j 1)) (hS_subst (star b) i)
    rw [coeff_single_subst_of_zero hX₁0, MvPowerSeries.coeff_rescale,
      Finsupp.prod_single_index (h := fun l m ↦ New.ιₚ (New.Φ l ((star b : 𝓞 (P.E D.towerExp)) : P.E D.towerExp)) ^ m) (pow_zero _),
      pow_one] at hc
    simpa only [Matrix.mulVec, dotProduct, Tate.FormalInverse.jac, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Sb', u₀] using hc
  have hu_lim : ∀ N : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ‖(1 : ℂ_[p]) - u₀ ^ p ^ n‖ ≤ c_lim ^ N := by
    intro N
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [norm_sub_rev]
    calc ‖u₀ ^ p ^ n - 1‖ ≤ c_lim ^ (n + 1) :=
          norm_pow_prime_pow_sub_one_le (le_max_left _ _) hc1 hu₀_sub_le n
      _ ≤ c_lim ^ N := pow_le_pow_of_le_one hc_pos.le hc1.le (by omega)
  have hX_int_K (τ τ' : D.Φ) :
      ‖New.ιₚ (R.model.K.val (MvPowerSeries.coeff (Finsupp.single τ' 1) (R.model.X τ)))‖ ≤ 1 := by
    have h := hX_int τ τ'
    rw [MvPowerSeries.coeff_map] at h
    exact h
  have hX_det_K : ‖New.ιₚ (R.model.K.val (Matrix.of fun τ τ' : D.Φ ↦
      MvPowerSeries.coeff (Finsupp.single τ' 1) (R.model.X τ)).det)‖ = 1 := by
    have hdet_map : New.ιₚ (R.model.K.val (Matrix.of fun τ τ' : D.Φ ↦
        MvPowerSeries.coeff (Finsupp.single τ' 1) (R.model.X τ)).det) =
        (Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1) (X₁ τ)).det := by
      change (New.ιₚ.comp R.model.K.val.toRingHom) _ = _
      rw [RingHom.map_det]
      congr 1
    rw [hdet_map]
    exact hX_det
  exact ⟨{
    Sp := Sp
    hSp0 := hS0 (p : 𝓞 (P.E D.towerExp))
    hXp := hXp
    Sb := Sb
    Sb' := Sb'
    hSb_int := hS_int b
    hSb0 := hS0 b
    hSb'0 := hS0 (star b)
    c_lim := c_lim
    hc0 := hc_pos.le
    hc1 := hc1
    q_lim := p
    hlim_Sb := hlim_Sb
    u₀ := u₀
    hu₀ := hu₀_le1
    hSb'_eig := hSb'_eig
    ζ := 1
    hζ := norm_one
    hu_lim := hu_lim
    hAdjUnit := hAdjUnit_order b Sp Sb Sb' (hS_int (p : 𝓞 (P.E D.towerExp)))
      (hS0 (p : 𝓞 (P.E D.towerExp))) hXp (hS_int b) (hS0 b) (hS_subst b)
      (hS_int (star b)) (hS0 (star b)) (hS_subst (star b))
    hXt := JointStageRealization.norm_coeff_rescale_actualVarpi_X_le_one hp3 hcop hp_d R
      hX_int_K hX_det_K }⟩

end EtaleCycleConstructor

/-! ## §10. Unification with `HasPrimitiveJointAxesAt`: Eliminating `h_bad_prim`, `hX_all`, and Good-Prime `localCharts` (`EF-PLAN-002` `C-LOWER-H1`) -/

section PrimitiveJointAxesH1

open AlgebraicGeometry CategoryTheory CommRingCat Matrix NumberField New New.Space
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical nonZeroDivisors

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-- **`HasPrimitiveJointAxesAt` (`carbon-5` / `carbon-8`) implies `IsPrimitiveMarkedJacobianAt` at
EVERY prime `p ≥ 2` (incl. `p = 2`, `p = P.d`, wild ramified `p ∣ P.q₀`):**
eliminates the separate `h_bad_prim` premise completely when `HasPrimitiveJointAxesAt` is present! -/
theorem isPrimitiveMarkedJacobianAt_of_hasPrimitiveJointAxesAt
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (h_axes : ERH.ConjugateAssembly.HasPrimitiveJointAxesAt R)
    (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p] :
    IsPrimitiveMarkedJacobianAt R p := by
  let Rrec := ERH.CanonicalHeightSum.modelStageReciprocity R
  let : NumberField Rrec.field := Rrec.numberField
  let inc := IntermediateField.inclusion Rrec.extendsModel
  obtain ⟨_, hmem_iff⟩ :=
    ERH.CanonicalHeightSum.mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix R
  have hcol_iff (l : P.Φ s) (y : Rrec.field) :
      (∀ i : P.Φ s, inc (ERH.CanonicalHeightSum.xLinearMatrix R i l) * y ∈
        (algebraMap (𝓞 Rrec.field) Rrec.field).range) ↔
      y ∈ (algebraMap (𝓞 Rrec.field) Rrec.field).range := by
    have h1 := h_axes l y
    have h2 := hmem_iff (Pi.single l y)
    have hmv (i : P.Φ s) :
        ((ERH.CanonicalHeightSum.xLinearMatrix R).map inc.toRingHom *ᵥ Pi.single l y) i =
          inc (ERH.CanonicalHeightSum.xLinearMatrix R i l) * y := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    have h2' : _ ↔
        ∀ i : P.Φ s, inc (ERH.CanonicalHeightSum.xLinearMatrix R i l) * y ∈
          (algebraMap (𝓞 Rrec.field) Rrec.field).range :=
      h2.trans (forall_congr' fun i ↦ by rw [hmv i])
    exact h2'.symm.trans h1
  intro l
  have h_int_F (i : P.Φ s) : inc (ERH.CanonicalHeightSum.xLinearMatrix R i l) ∈
      (algebraMap (𝓞 Rrec.field) Rrec.field).range := by
    have h1 := (hcol_iff l 1).2 ⟨1, map_one _⟩ i
    simpa only [mul_one] using h1
  choose v hv using h_int_F
  have hnorm_eq (i : P.Φ s) :
      ‖MvPowerSeries.coeff (Finsupp.single l 1)
        ((R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ =
      ‖New.ιₚ (((v i : 𝓞 Rrec.field) : Rrec.field) : ℂ)‖ := by
    rw [MvPowerSeries.coeff_map]
    congr 1
    change New.ιₚ (R.model.K.val (ERH.CanonicalHeightSum.xLinearMatrix R i l)) =
      New.ιₚ (Rrec.field.val (algebraMap (𝓞 Rrec.field) Rrec.field (v i)))
    rw [hv i]
    rfl
  have hint (i : P.Φ s) :
      ‖MvPowerSeries.coeff (Finsupp.single l 1)
        ((R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ ≤ 1 := by
    rw [hnorm_eq i]
    exact norm_ringOfIntegers_le (New.ιₚ.comp Rrec.field.val.toRingHom) (v i)
  refine ⟨hint, ?_⟩
  by_contra hno
  push Not at hno
  have hlt (i : P.Φ s) : ‖New.ιₚ (((v i : 𝓞 Rrec.field) : Rrec.field) : ℂ)‖ < 1 := by
    rw [← hnorm_eq i]
    exact lt_of_le_of_ne (hint i) (hno i)
  let I : Ideal (𝓞 Rrec.field) := Ideal.span (Set.range v)
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1_mem : (1 : 𝓞 Rrec.field) ∈ I := htop ▸ Submodule.mem_top
    have hlt_all : ∀ x ∈ I, ‖New.ιₚ ((x : Rrec.field) : ℂ)‖ < 1 := by
      intro x hx
      refine Submodule.span_induction (p := fun (x : 𝓞 Rrec.field) _ ↦ ‖New.ιₚ ((x : Rrec.field) : ℂ)‖ < 1)
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩; exact hlt i
      · simp
      · intro a b _ _ ha hb
        have hadd : New.ιₚ (((a + b : 𝓞 Rrec.field) : Rrec.field) : ℂ) =
            New.ιₚ ((a : Rrec.field) : ℂ) + New.ιₚ ((b : Rrec.field) : ℂ) := by
          simp [map_add]
        rw [hadd]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      · intro r a _ ha
        have hmul : New.ιₚ (((r • a : 𝓞 Rrec.field) : Rrec.field) : ℂ) =
            New.ιₚ ((r : Rrec.field) : ℂ) * New.ιₚ ((a : Rrec.field) : ℂ) := by
          simp [smul_eq_mul, map_mul]
        rw [hmul, norm_mul]
        have hr := norm_ringOfIntegers_le (New.ιₚ.comp Rrec.field.val.toRingHom) r
        calc ‖New.ιₚ ((r : Rrec.field) : ℂ)‖ * ‖New.ιₚ ((a : Rrec.field) : ℂ)‖
            ≤ 1 * ‖New.ιₚ ((a : Rrec.field) : ℂ)‖ :=
              mul_le_mul_of_nonneg_right hr (norm_nonneg _)
          _ = ‖New.ιₚ ((a : Rrec.field) : ℂ)‖ := one_mul _
          _ < 1 := ha
    have h1_lt := hlt_all 1 h1_mem
    simp at h1_lt
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    have hv0 (i : P.Φ s) : v i = 0 := by
      have hm : v i ∈ I := Ideal.subset_span ⟨i, rfl⟩
      rw [hbot] at hm
      exact Ideal.mem_bot.1 hm
    have h2inv_mem : ((2 : Rrec.field)⁻¹ : Rrec.field) ∈
        (algebraMap (𝓞 Rrec.field) Rrec.field).range :=
      (hcol_iff l (2 : Rrec.field)⁻¹).1 fun i ↦ by
        rw [← hv i, hv0 i, map_zero, zero_mul]
        exact ⟨0, map_zero _⟩
    obtain ⟨u, hu⟩ := h2inv_mem
    have h2_dvd : (2 : ℤ) ∣ 1 := by
      have h_int : IsIntegral ℤ ((2 : ℚ)⁻¹ : ℚ) := by
        have hu_int : IsIntegral ℤ ((2 : Rrec.field)⁻¹) := hu ▸ u.2
        have hq : algebraMap ℚ Rrec.field (2 : ℚ)⁻¹ = (2 : Rrec.field)⁻¹ := by
          rw [map_inv₀, map_ofNat]
        rw [← hq] at hu_int
        exact (isIntegral_algHom_iff (algebraMap ℚ Rrec.field).toIntAlgHom
          (algebraMap ℚ Rrec.field).injective).1 hu_int
      exact IsIntegrallyClosed.isIntegral_iff.1 h_int |>.elim fun z hz ↦ by
        refine ⟨z, ?_⟩
        have hq : (2 : ℚ) * (z : ℚ) = 1 := by
          have := congrArg ((2 : ℚ) * ·) hz
          simpa using this
        exact_mod_cast hq.symm
    omega
  let If : FractionalIdeal (𝓞 Rrec.field)⁰ Rrec.field := (I : FractionalIdeal (𝓞 Rrec.field)⁰ Rrec.field)
  have hIf_ne0 : If ≠ 0 := by
    intro h0
    apply hI_ne_bot
    exact (FractionalIdeal.coeIdeal_eq_zero).1 h0
  have h_not_le : ¬ (If⁻¹ ≤ (1 : FractionalIdeal (𝓞 Rrec.field)⁰ Rrec.field)) := by
    intro hle
    have h1_le : (1 : FractionalIdeal (𝓞 Rrec.field)⁰ Rrec.field) ≤ If := by
      calc (1 : FractionalIdeal (𝓞 Rrec.field)⁰ Rrec.field)
          = If * If⁻¹ := (mul_inv_cancel₀ hIf_ne0).symm
        _ ≤ If * 1 := mul_le_mul_right hle If
        _ = If := mul_one If
    apply hI_ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : Rrec.field) ∈ If := h1_le (FractionalIdeal.one_mem_one _)
    rw [FractionalIdeal.mem_coeIdeal] at h1
    obtain ⟨a, haI, ha1⟩ := h1
    have ha_eq : a = 1 :=
      FaithfulSMul.algebraMap_injective (𝓞 Rrec.field) Rrec.field (ha1.trans (map_one _).symm)
    exact ha_eq ▸ haI
  obtain ⟨y, hy_inv, hy_not_one⟩ := IsConcreteLE.not_le_iff_exists.1 h_not_le
  have hy_not_int : y ∉ (algebraMap (𝓞 Rrec.field) Rrec.field).range := by
    intro hm
    exact hy_not_one ((FractionalIdeal.mem_one_iff (𝓞 Rrec.field)⁰).2 hm)
  have hy_int : y ∈ (algebraMap (𝓞 Rrec.field) Rrec.field).range := by
    refine (hcol_iff l y).1 fun i ↦ ?_
    rw [← hv i]
    have hprod : algebraMap (𝓞 Rrec.field) Rrec.field (v i) * y ∈
        (If * If⁻¹ : FractionalIdeal (𝓞 Rrec.field)⁰ Rrec.field) :=
      FractionalIdeal.mul_mem_mul
        ((FractionalIdeal.mem_coeIdeal (𝓞 Rrec.field)⁰).2 ⟨v i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩) hy_inv
    rw [mul_inv_cancel₀ hIf_ne0] at hprod
    exact (FractionalIdeal.mem_one_iff (𝓞 Rrec.field)⁰).1 hprod
  exact hy_not_int hy_int

/-- Any prime `p` coprime to `P.q₁ s` and distinct from `P.d` does not divide
`NumberField.discr (P.E s)`. -/
lemma not_dvd_discr_E_of_coprime_q₁_ne_d {s p : ℕ} [hp : Fact p.Prime]
    (hcop : p.Coprime (P.q₁ s)) (hp_d : p ≠ P.d) :
    ¬ (p : ℤ) ∣ NumberField.discr (P.E s) := by
  intro hdvd
  have h_discr_dvd : (NumberField.discr (P.E s)).natAbs ∣
      (P.diffBound s) ^ Module.finrank ℚ (P.E s) := by
    rw [← NumberField.absNorm_differentIdeal (P.E s) (NumberField.RingOfIntegers (P.E s)),
      ← NumberField.RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (P.diffBound_mem_differentIdeal (s := s))))
  have hp_nat : p ∣ (NumberField.discr (P.E s)).natAbs := Int.natCast_dvd.1 hdvd
  have hp_diff : p ∣ P.diffBound s := hp.out.dvd_of_dvd_pow (hp_nat.trans h_discr_dvd)
  rw [New.Parameters.diffBound] at hp_diff
  rcases hp.out.dvd_mul.1 hp_diff with hdk | hqd
  · have hdr : p ∣ New.discrRad kBase :=
      (New.prime_dvd_discrRad_iff kBase hp.out).2 (Int.natCast_dvd.2 hdk)
    have hq₁ : p ∣ P.q₁ s :=
      (hdr.trans P.discrRad_dvd_q₀).trans (by rw [New.Parameters.q₁]; exact dvd_mul_right P.q₀ _)
    exact hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq₁)
  · rcases hp.out.dvd_mul.1 hqd with hq₁ | hd
    · exact hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq₁)
    · exact hp_d ((Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).1 hd)

/-- **Unramified Column Primitivity Implies Unit Determinant (`IsPrimitiveMarkedJacobianAt → hX_det`):**
at every unramified good prime `p.Coprime (P.q₁ s) ∧ p ≠ P.d`, the all-`a : 𝓞 (P.E s)` CM dilation
law (`exists_originLieChart_dilation`) makes the columns of the reduced Jacobian matrix `M̄` over
`ResidueField (valRingCp p)` nonzero simultaneous eigenvectors for pairwise distinct characters
`τ̄ : 𝓞 (P.E s) → ResidueField (valRingCp p)` (by `ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr`),
hence linearly independent, so `‖M.det‖ = 1` AUTOMATICALLY! -/
theorem hX_of_isPrimitiveMarkedJacobianAt_of_coprime_ne_d
    {s p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (R : ERH.JointStageRealization P s)
    (hcop : p.Coprime (P.q₁ s)) (hp_d : p ≠ P.d)
    (hprim : IsPrimitiveMarkedJacobianAt R p) :
    (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ ≤ 1) ∧
    ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))).det‖ = 1 := by
  let X_C : P.Φ s → MvPowerSeries (P.Φ s) ℂ := fun i ↦ (R.model.X i).map R.model.K.val.toRingHom
  let X₁ : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p] :=
    fun i ↦ (R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom)
  have hX₁_eq (i : P.Φ s) : X₁ i = (X_C i).map New.ιₚ := by
    dsimp only [X₁, X_C]; rw [MvPowerSeries.map_map]
  have hXC0 (i : P.Φ s) : MvPowerSeries.constantCoeff (X_C i) = 0 := by
    simp only [X_C, MvPowerSeries.constantCoeff_map, R.model.hX₀ i, map_zero]
  have hX₁0 (i : P.Φ s) : MvPowerSeries.constantCoeff (X₁ i) = 0 := by
    simp only [X₁, MvPowerSeries.constantCoeff_map, R.model.hX₀ i, map_zero]
  have hX_int : ∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1) (X₁ τ)‖ ≤ 1 :=
    fun τ τ' ↦ (hprim τ').1 τ
  refine ⟨hX_int, ?_⟩
  let := R.chartStage.action
  let := geometricChartAlgebra p
  let R_p := New.embValRing (p := p)
  obtain ⟨U, z_p, m_p, Y, hY, loc, hdil⟩ := exists_originLieChart_dilation R p
  let M_int : Matrix (P.Φ s) (P.Φ s) (New.valRingCp p) :=
    Matrix.of fun i τ ↦ ⟨MvPowerSeries.coeff (Finsupp.single τ 1) (X₁ i), hX_int i τ⟩
  let M_Cp : Matrix (P.Φ s) (P.Φ s) ℂ_[p] :=
    Matrix.of fun i τ ↦ MvPowerSeries.coeff (Finsupp.single τ 1) (X₁ i)
  have hM_det_eq : algebraMap (New.valRingCp p) ℂ_[p] M_int.det = M_Cp.det := by
    rw [RingHom.map_det]
    rfl
  let res := IsLocalRing.residue (New.valRingCp p)
  let κ := IsLocalRing.ResidueField (New.valRingCp p)
  let Mbar : Matrix (P.Φ s) (P.Φ s) κ := M_int.map res
  -- For every `a : 𝓞 (P.E s)`, extract the integral Lie matrix `A_a` with `A_a * M_int = M_int * diag(λ_a)`.
  let A_int (a : 𝓞 (P.E s)) : Matrix (P.Φ s) (P.Φ s) (New.valRingCp p) :=
    Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1)
      (New.Raynaud.formalOrderPullback hY (New.valRingCp p) a (MvPowerSeries.X i))
  let eig_int (a : 𝓞 (P.E s)) (τ : P.Φ s) : New.valRingCp p :=
    ⟨New.ιₚ (New.Φ τ (a : P.E s)), norm_ringOfIntegers_le (New.ιₚ.comp (New.Φ τ)) a⟩
  have heig_int (a : 𝓞 (P.E s)) (τ : P.Φ s) (i : P.Φ s) :
      ∑ j : P.Φ s, A_int a i j * M_int j τ = eig_int a τ * M_int i τ := by
    apply Subtype.ext
    have hd := congrArg (MvPowerSeries.map New.ιₚ) (hdil a i)
    have hmap_res : (MvPowerSeries.rescale
        (fun l : P.Φ s ↦ New.Φ l (a : P.E s)) (X_C i)).map New.ιₚ =
        MvPowerSeries.rescale (fun l : P.Φ s ↦ New.ιₚ (New.Φ l (a : P.E s)))
          ((X_C i).map New.ιₚ) := by
      ext e
      simp only [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul, Finsupp.prod,
        map_prod, map_pow]
    rw [hmap_res, MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hXC0),
      MvPowerSeries.map_map, MvPowerSeries.map_map] at hd
    let S_a : MvPowerSeries (P.Φ s) ℂ_[p] :=
      (New.Raynaud.formalOrderPullback hY (New.valRingCp p) a (MvPowerSeries.X i)).map
        (algebraMap (New.valRingCp p) ℂ_[p])
    have hcomp : New.ιₚ.comp (algebraMap R_p ℂ) =
        (algebraMap (New.valRingCp p) ℂ_[p]).comp (algebraMap R_p (New.valRingCp p)) := rfl
    have hS_map : S_a =
        (New.Raynaud.parameterValue z_p (a • Y) i).map (New.ιₚ.comp (algebraMap R_p ℂ)) := by
      dsimp only [S_a]
      rw [New.Raynaud.formalOrderPullback_X, MvPowerSeries.map_map, hcomp]
    have hfun_X : (fun l : P.Φ s ↦ (X_C l).map New.ιₚ) = X₁ := funext fun l ↦ (hX₁_eq l).symm
    have hsubst : S_a.subst X₁ =
        MvPowerSeries.rescale (fun l : P.Φ s ↦ New.ιₚ (New.Φ l (a : P.E s))) (X₁ i) := by
      rw [hS_map, ← hfun_X, ← hd]
      exact congrArg (MvPowerSeries.rescale _) (hX₁_eq i)
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single τ 1)) hsubst
    rw [coeff_single_subst_of_zero hX₁0, MvPowerSeries.coeff_rescale,
      Finsupp.prod_single_index
        (h := fun l m ↦ New.ιₚ (New.Φ l (a : P.E s)) ^ m) (pow_zero _), pow_one] at hc
    have hlhs : ((∑ j : P.Φ s, A_int a i j * M_int j τ : New.valRingCp p) : ℂ_[p]) =
        ∑ j : P.Φ s, MvPowerSeries.coeff (Finsupp.single j 1) S_a *
          MvPowerSeries.coeff (Finsupp.single τ 1) (X₁ j) := by
      change algebraMap (New.valRingCp p) ℂ_[p] (∑ j : P.Φ s, A_int a i j * M_int j τ) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]
      congr 1
    rw [hlhs, hc]
    rfl
  have heig_bar (a : 𝓞 (P.E s)) (τ : P.Φ s) :
      (A_int a).map res *ᵥ (fun i ↦ Mbar i τ) = res (eig_int a τ) • (fun i ↦ Mbar i τ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, Mbar]
    simp_rw [← map_mul]
    rw [← map_sum]
    simpa only [map_mul] using congrArg res (heig_int a τ i)
  -- Each column of `Mbar` is nonzero by `IsPrimitiveMarkedJacobianAt`.
  have hcol_ne (τ : P.Φ s) : (fun i ↦ Mbar i τ) ≠ 0 := by
    obtain ⟨idx, hidx⟩ := (hprim τ).2
    intro h0
    have hidx0 : res (M_int idx τ) = 0 := congrFun h0 idx
    have hu : IsUnit (M_int idx τ) := by
      have hidx' : ‖(M_int idx τ : ℂ_[p])‖ = 1 := hidx
      have hinv_mem : ((M_int idx τ : ℂ_[p])⁻¹) ∈ New.valRingCp p := by
        change ‖(M_int idx τ : ℂ_[p])⁻¹‖ ≤ 1
        rw [norm_inv, hidx', inv_one]
      refine isUnit_iff_exists_inv.2 ⟨⟨(M_int idx τ : ℂ_[p])⁻¹, hinv_mem⟩, Subtype.ext ?_⟩
      have hne : (M_int idx τ : ℂ_[p]) ≠ 0 := by
        intro hz
        rw [hz, norm_zero] at hidx'
        exact zero_ne_one hidx'
      exact mul_inv_cancel₀ hne
    have hres_u : IsUnit (res (M_int idx τ)) := hu.map res
    rw [hidx0] at hres_u
    exact not_isUnit_zero hres_u
  -- Distinct marks `τ₁ ≠ τ₂ : P.Φ s` have distinct reduced CM characters `a ↦ res (eig_int a τ)`!
  have hsep (τ₁ τ₂ : P.Φ s) (hne : τ₁ ≠ τ₂) :
      ∃ a : 𝓞 (P.E s), res (eig_int a τ₁) ≠ res (eig_int a τ₂) := by
    by_contra hall
    push Not at hall
    let A_cp : ValuationSubring ℂ_[p] := (NormedField.valuation (K := ℂ_[p])).valuationSubring
    have hAp : A_cp.valuation (p : ℂ_[p]) < 1 := by
      have hnot_inv : ((p : ℂ_[p])⁻¹) ∉ A_cp := by
        change ¬ ‖(p : ℂ_[p])⁻¹‖ ≤ 1
        rw [norm_inv, New.norm_p_eq_inv, inv_inv]
        exact not_le.2 (mod_cast hp.out.one_lt)
      exact lt_of_not_ge fun hge ↦ hnot_inv <| by
        rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
        exact inv_le_one_of_one_le₀ hge
    have hcong (a : 𝓞 (P.E s)) :
        A_cp.valuation (New.ιₚ (New.Φ τ₁ (a : P.E s)) - New.ιₚ (New.Φ τ₂ (a : P.E s))) < 1 := by
      have hsub0 : res (eig_int a τ₁ - eig_int a τ₂) = 0 := by rw [map_sub, hall a, sub_self]
      have hnot_u : ¬ IsUnit (eig_int a τ₁ - eig_int a τ₂) := fun hu ↦ by
        have := hu.map res; rw [hsub0] at this; exact not_isUnit_zero this
      have hlt1 : ‖((eig_int a τ₁ - eig_int a τ₂ : New.valRingCp p) : ℂ_[p])‖ < 1 := by
        apply lt_of_le_of_ne (eig_int a τ₁ - eig_int a τ₂).2
        intro h1
        apply hnot_u
        have hne0 : ((eig_int a τ₁ - eig_int a τ₂ : New.valRingCp p) : ℂ_[p]) ≠ 0 := by
          intro hz; rw [hz, norm_zero] at h1; exact zero_ne_one h1
        refine isUnit_iff_exists_inv.2 ⟨⟨((eig_int a τ₁ - eig_int a τ₂ : New.valRingCp p) : ℂ_[p])⁻¹, by
          change ‖_‖ ≤ 1; rw [norm_inv, h1, inv_one]⟩, Subtype.ext (mul_inv_cancel₀ hne0)⟩
      by_cases hz : New.ιₚ (New.Φ τ₁ (a : P.E s)) - New.ιₚ (New.Φ τ₂ (a : P.E s)) = 0
      · rw [hz, map_zero]; exact zero_lt_one
      · have hnot_inv : (New.ιₚ (New.Φ τ₁ (a : P.E s)) - New.ιₚ (New.Φ τ₂ (a : P.E s)))⁻¹ ∉ A_cp := by
          change ¬ ‖_‖ ≤ 1
          rw [norm_inv]
          exact not_le.2 ((one_lt_inv₀ (norm_pos_iff.2 hz)).2 hlt1)
        exact lt_of_not_ge fun hge ↦ hnot_inv <| by
          rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
          exact inv_le_one_of_one_le₀ hge
    have heq_hom : New.ιₚ.comp (New.Φ τ₁) = New.ιₚ.comp (New.Φ τ₂) :=
      New.ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr (A := A_cp) hAp
        (not_dvd_discr_E_of_coprime_q₁_ne_d hcop hp_d) hcong
    have hΦ_eq : New.Φ τ₁ = New.Φ τ₂ := by
      ext x
      exact New.ιₚ.injective (RingHom.congr_fun heq_hom x)
    have hτ_eq : τ₁ = τ₂ := by
      rw [← P.mk_embOfPlace s τ₁, ← P.mk_embOfPlace s τ₂]
      exact congrArg NumberField.InfinitePlace.mk hΦ_eq
    exact hne hτ_eq
  -- Linear independence of the columns of `Mbar` over `κ` by induction on support size.
  have hker : ∀ (n : ℕ) (c : P.Φ s → κ),
      (Finset.univ.filter fun τ ↦ c τ ≠ 0).card ≤ n → Mbar *ᵥ c = 0 → c = 0 := by
    intro n
    induction n with
    | zero =>
      intro c hcard _
      ext τ
      by_contra hne
      have hmem : τ ∈ Finset.univ.filter fun τ ↦ c τ ≠ 0 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
      have hpos : 0 < (Finset.univ.filter fun τ ↦ c τ ≠ 0).card := Finset.card_pos.2 ⟨τ, hmem⟩
      omega
    | succ n ih =>
      intro c hcard hMc
      let S := Finset.univ.filter fun τ ↦ c τ ≠ 0
      by_cases hS0 : S = ∅
      · ext τ
        by_contra hne
        have : τ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
        rw [hS0] at this; exact Finset.notMem_empty _ this
      · obtain ⟨τ₁, hτ₁⟩ := Finset.nonempty_iff_ne_empty.2 hS0
        by_cases hS1 : S = {τ₁}
        · have hc_single : Mbar *ᵥ c = c τ₁ • (fun i ↦ Mbar i τ₁) := by
            ext i
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single τ₁]
            · ring
            · intro τ _ hne
              have h0 : c τ = 0 := by
                by_contra hc0
                have hm : τ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hc0⟩
                rw [hS1, Finset.mem_singleton] at hm
                exact hne hm
              rw [h0, mul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hc_single] at hMc
          have hc1 : c τ₁ ≠ 0 := (Finset.mem_filter.1 hτ₁).2
          exact (hcol_ne τ₁ ((smul_eq_zero.1 hMc).resolve_left hc1)).elim
        · have hne_sub : (S.erase τ₁).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            apply hS1
            ext τ
            simp only [Finset.mem_singleton]
            constructor
            · intro hτ
              by_contra hne
              have : τ ∈ S.erase τ₁ := Finset.mem_erase.2 ⟨hne, hτ⟩
              rw [hempty] at this; exact Finset.notMem_empty _ this
            · rintro rfl; exact hτ₁
          obtain ⟨τ₂, hτ₂_er⟩ := hne_sub
          have hτ₂_ne : τ₂ ≠ τ₁ := (Finset.mem_erase.1 hτ₂_er).1
          have hτ₂ : τ₂ ∈ S := (Finset.mem_erase.1 hτ₂_er).2
          obtain ⟨a, ha_ne⟩ := hsep τ₁ τ₂ hτ₂_ne.symm
          let c' : P.Φ s → κ := fun τ ↦ (res (eig_int a τ) - res (eig_int a τ₁)) * c τ
          have hMc' : Mbar *ᵥ c' = 0 := by
            have h1 : Mbar *ᵥ c' = (A_int a).map res *ᵥ (Mbar *ᵥ c) - res (eig_int a τ₁) • (Mbar *ᵥ c) := by
              ext i
              simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c']
              have hAM : ∑ j : P.Φ s, (A_int a).map res i j * ∑ τ : P.Φ s, Mbar j τ * c τ =
                  ∑ τ : P.Φ s, (res (eig_int a τ) * Mbar i τ) * c τ := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun τ _ ↦ ?_
                have hcol := congrFun (heig_bar a τ) i
                simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcol
                calc ∑ j : P.Φ s, (A_int a).map res i j * (Mbar j τ * c τ)
                    = (∑ j : P.Φ s, (A_int a).map res i j * Mbar j τ) * c τ := by
                        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
                  _ = (res (eig_int a τ) * Mbar i τ) * c τ := by rw [hcol]
              rw [hAM, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun τ _ ↦ by ring
            rw [h1, hMc, Matrix.mulVec_zero, smul_zero, sub_self]
          have hsub_er : (Finset.univ.filter fun τ ↦ c' τ ≠ 0) ⊆ S.erase τ₁ := by
            intro τ hτ
            have hc'τ : c' τ ≠ 0 := (Finset.mem_filter.1 hτ).2
            refine Finset.mem_erase.2 ⟨fun hEq ↦ hc'τ ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _,
              fun hc0 ↦ hc'τ (by simp [c', hc0])⟩⟩
            simp [c', hEq]
          have hcard' : (Finset.univ.filter fun τ ↦ c' τ ≠ 0).card ≤ n := by
            have h1 := Finset.card_le_card hsub_er
            have hS_le : S.card ≤ n + 1 := hcard
            have hpos_S : 1 ≤ S.card := Finset.card_pos.2 ⟨τ₁, hτ₁⟩
            rw [Finset.card_erase_of_mem hτ₁] at h1
            omega
          have hc'0 : c' = 0 := ih c' hcard' hMc'
          have h2 : c' τ₂ = 0 := congrFun hc'0 τ₂
          have hc2 : c τ₂ ≠ 0 := (Finset.mem_filter.1 hτ₂).2
          have hdiff_ne : res (eig_int a τ₂) - res (eig_int a τ₁) ≠ 0 :=
            sub_ne_zero.2 ha_ne.symm
          exact (mul_ne_zero hdiff_ne hc2 h2).elim
  have hMbar_det_ne : Mbar.det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    exact hc_ne (hker (Fintype.card (P.Φ s)) c
      (Finset.card_le_univ _) hMc)
  have hres_det_ne : res M_int.det ≠ 0 := by
    have hmap_det : res M_int.det = Mbar.det := RingHom.map_det res M_int
    rw [hmap_det]
    exact hMbar_det_ne
  have hdet_le1 : ‖M_Cp.det‖ ≤ 1 := by
    rw [← hM_det_eq]
    exact M_int.det.2
  refine le_antisymm hdet_le1 ?_
  by_contra hlt
  push Not at hlt
  have hnot_u : ¬ IsUnit M_int.det := fun hu ↦ by
    obtain ⟨u, hu_eq⟩ := hu
    let uinv : New.valRingCp p := (u⁻¹ : (New.valRingCp p)ˣ)
    have hmul : M_Cp.det * (uinv : ℂ_[p]) = 1 := by
      rw [← hM_det_eq]
      change algebraMap (New.valRingCp p) ℂ_[p] M_int.det *
        algebraMap (New.valRingCp p) ℂ_[p] uinv = 1
      rw [← map_mul, show M_int.det * uinv = 1 by rw [← hu_eq]; exact u.mul_inv, map_one]
    have h1 : (1 : ℝ) = ‖M_Cp.det‖ * ‖(uinv : ℂ_[p])‖ := by
      rw [← norm_mul, hmul, norm_one]
    have hle : ‖M_Cp.det‖ * ‖(uinv : ℂ_[p])‖ < 1 := by
      calc ‖M_Cp.det‖ * ‖(uinv : ℂ_[p])‖
          ≤ ‖M_Cp.det‖ * 1 := mul_le_mul_of_nonneg_left uinv.2 (norm_nonneg _)
        _ = ‖M_Cp.det‖ := mul_one _
        _ < 1 := hlt
    linarith
  have hmem_max : M_int.det ∈ IsLocalRing.maximalIdeal (New.valRingCp p) :=
    (IsLocalRing.mem_maximalIdeal M_int.det).2 hnot_u
  exact hres_det_ne ((IsLocalRing.residue_eq_zero_iff M_int.det).2 hmem_max)

/-- **`HasPrimitiveJointAxesAt` (`carbon-5` / `carbon-8`) implies `(hX_int, hX_det)` at EVERY good
unramified prime `p.Coprime (P.q₁ s) ∧ p ≠ P.d`!**
Eliminates the separate `hX_all` premise completely when `HasPrimitiveJointAxesAt` is present! -/
theorem hX_of_hasPrimitiveJointAxesAt_of_coprime_ne_d
    {s p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (R : ERH.JointStageRealization P s)
    (h_axes : ERH.ConjugateAssembly.HasPrimitiveJointAxesAt R)
    (hcop : p.Coprime (P.q₁ s)) (hp_d : p ≠ P.d) :
    (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ ≤ 1) ∧
    ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))).det‖ = 1 :=
  hX_of_isPrimitiveMarkedJacobianAt_of_coprime_ne_d R hcop hp_d
    (isPrimitiveMarkedJacobianAt_of_hasPrimitiveJointAxesAt R h_axes p)

/-- **HYBRID ZERO-`hX_all`, ZERO-`h_bad_prim`, ZERO-GOOD-PRIME-`sepTan₃` M1 H.1 SUPPLIER ON
`ERH.JointStageRealization` (`EF-PLAN-002` `C-LOWER-H1`):**
unifies H.1 with `carbon-5` / `carbon-8`'s single `ERH.ConjugateAssembly.HasPrimitiveJointAxesAt`
premise AND uses `carbon-32`'s `JointStageRealization.hasCubicalFrameAt_of_coprime_ne_d` at ALL
good primes `p ∉ insert P.d P.q₀.primeFactors`, so `HasCubicalFrameAt` is ONLY required at the
fixed stage-independent bad prime support `p ∈ insert P.d P.q₀.primeFactors`! -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_primitiveAxes
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (h_proj_chart : ∀ s : ℕ, New.Variety.HasProjEmbedding (R s).chartStage.principal.group.hom)
    (h_axes : ∀ s : ℕ, ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (R s))
    (h_cubical_bad : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors → HasCubicalFrameAt (D := D) (R D.towerExp).model p)
    (h_small_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_tate : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      (∀ τ ∈ D.bPlaces, Nonempty (UnramifiedTateFirstExitData (R D.towerExp).model p hcop hp_d τ)) ∧
      (∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
        Nonempty (UnramifiedTateFreeRowsData (R D.towerExp).model p hcop hp_d j) ∨
          Nonempty (UnramifiedTateEtaleCycleData (R D.towerExp).model p hcop hp_d j))) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) := by
  refine allDataH1LocalFormalModuleBound_of_cubicalFrame_carryRadius (fun s ↦ (R s).model)
    fun D l _ ↦ ⟨?_, ?_, ?_⟩
  · -- Regime 1: ALL bad primes `p ∈ insert P.d P.q₀.primeFactors`
    intro ι _ _ hbad
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨G_c, a, ha, hdiv⟩ :=
      exists_allPrime_character_expLinearSeries_of_primitiveJacobian (D := D) (R D.towerExp)
        (isPrimitiveMarkedJacobianAt_of_hasPrimitiveJointAxesAt (R D.towerExp)
          (h_axes D.towerExp) ι.prime)
    exact ⟨JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime,
      h_cubical_bad D ι.prime hbad, G_c, a, ha, hdiv (Finsupp.equivFunOnFinite.symm l)⟩
  · -- Regime 2: ALL small good primes `3 ≤ p ≤ D.k`, `p ∉ insert P.d P.q₀.primeFactors`
    intro ι h0 h1 hnotS hpk
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    have : New.Variety.HasProjEmbedding (R D.towerExp).chartStage.principal.group.hom :=
      h_proj_chart D.towerExp
    have hp_not_q0 : (ι.prime : ℕ) ∉ P.q₀.primeFactors := fun hm ↦ hnotS (Finset.mem_insert_of_mem hm)
    have hp_d : (ι.prime : ℕ) ≠ P.d := fun heq ↦ hnotS (heq ▸ Finset.mem_insert_self _ _)
    have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
      P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hp_not_q0
    have hp3 : 3 ≤ (ι.prime : ℕ) := by
      have h2 := ι.prime.prop.two_le
      have hne2 : (ι.prime : ℕ) ≠ 2 := fun h2' ↦ hnotS (h2' ▸ two_mem_h1BadPrimes P)
      omega
    have hX := hX_of_hasPrimitiveJointAxesAt_of_coprime_ne_d (R D.towerExp)
      (h_axes D.towerExp) hcop hp_d
    have H_cub : HasCubicalFrameAt (D := D) (R D.towerExp).model ι.prime :=
      JointStageRealization.hasCubicalFrameAt_of_coprime_ne_d hp3 hcop hp_d
        (R D.towerExp) hX.1 hX.2
    obtain ⟨G_c, a, ha, hdiv⟩ :=
      exists_unramified_character_expLinearSeries_of_hX (D := D) (R D.towerExp) hcop hp_d hX.1 hX.2
    by_cases hnp : ∃ τ e', D.IsNearPair ι.prime (P.frobExitSet D.towerExp ι.prime) τ e'
    · obtain ⟨Lg, N, hLg, hN, hunit⟩ := h_small_dlog D ι.prime hcop hp_d h0 h1 hnotS hpk hnp
      exact DirectSmallPrimeData.of_cubicalFrame hcop hp_d
        (JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime)
        H_cub G_c ha hdiv hLg hN hunit
    · push Not at hnp
      exact DirectSmallPrimeData.of_cubicalFrame_noNearPairs hcop hp_d
        (JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime)
        H_cub hnp G_c ha hdiv
  · -- Regime 3: ALL large good primes `D.k < p`, `p ∉ insert P.d P.q₀.primeFactors`
    intro ι h0 h1 hnotS hkp
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    have : New.Variety.HasProjEmbedding (R D.towerExp).chartStage.principal.group.hom :=
      h_proj_chart D.towerExp
    have hp_not_q0 : (ι.prime : ℕ) ∉ P.q₀.primeFactors := fun hm ↦ hnotS (Finset.mem_insert_of_mem hm)
    have hp_d : (ι.prime : ℕ) ≠ P.d := fun heq ↦ hnotS (heq ▸ Finset.mem_insert_self _ _)
    have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
      P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hp_not_q0
    have hp3 : 3 ≤ (ι.prime : ℕ) := by
      have h2 := ι.prime.prop.two_le
      have hne2 : (ι.prime : ℕ) ≠ 2 := fun h2' ↦ hnotS (h2' ▸ two_mem_h1BadPrimes P)
      omega
    have hX := hX_of_hasPrimitiveJointAxesAt_of_coprime_ne_d (R D.towerExp)
      (h_axes D.towerExp) hcop hp_d
    have H_cub : HasCubicalFrameAt (D := D) (R D.towerExp).model ι.prime :=
      JointStageRealization.hasCubicalFrameAt_of_coprime_ne_d hp3 hcop hp_d
        (R D.towerExp) hX.1 hX.2
    have hU0 := JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime
    exact DirectLargePrimeData.of_cubicalFrame_tate hcop hp_d hU0 hX.1 hX.2 (fun _ ↦ H_cub)
      (fun _ _ ↦ exists_unramified_character_expLinearSeries_of_hX (D := D) (R D.towerExp)
        hcop hp_d hX.1 hX.2)
      (fun hle h1ex ↦ by
        obtain ⟨hE, h_row⟩ := h_large_tate D ι.prime hcop hp_d h0 h1 hnotS hkp hle h1ex
        exact ⟨hE, h_other_int_of_rowData (R D.towerExp).model hcop hp_d hU0 H_cub hX.1 hX.2 h_row⟩)

/-- **Bad-Prime-Only `sepTan₃` Specialization of `allDataH1LocalFormalModuleBound_of_jointStageRealization_primitiveAxes`:**
eliminates `hX_all`, `h_bad_prim`, AND good-prime `sepTan₃` — requiring `SeparatesTangentAtZero`
ONLY at bad primes `p ∈ insert P.d P.q₀.primeFactors`! -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_primitiveAxes_badSepTan3
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (h_proj_chart : ∀ s : ℕ, New.Variety.HasProjEmbedding (R s).chartStage.principal.group.hom)
    (h_proj_model : ∀ s : ℕ, New.Variety.HasProjEmbedding (R s).modelStage.principal.group.hom)
    (h_axes : ∀ s : ℕ, ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (R s))
    (h_sepTan₃_bad : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors →
      let B := (R s).modelStage
      SeparatesTangentAtZero
        (specialFibre (R s).model.K.val.toRingHom (B.principal.model B.parallelogram) p)
        (((B.principal.model B.parallelogram).line.pull
          (fibreMap (R s).model.K.val.toRingHom (B.principal.model B.parallelogram) p)).pow 3))
    (h_small_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_tate : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      (∀ τ ∈ D.bPlaces, Nonempty (UnramifiedTateFirstExitData (R D.towerExp).model p hcop hp_d τ)) ∧
      (∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
        Nonempty (UnramifiedTateFreeRowsData (R D.towerExp).model p hcop hp_d j) ∨
          Nonempty (UnramifiedTateEtaleCycleData (R D.towerExp).model p hcop hp_d j))) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) :=
  allDataH1LocalFormalModuleBound_of_jointStageRealization_primitiveAxes R h_proj_chart h_axes
    (fun D p _ _ hbad ↦ by
      have : New.Variety.HasProjEmbedding (R D.towerExp).modelStage.principal.group.hom :=
        h_proj_model D.towerExp
      obtain ⟨ch⟩ := JointStageRealization.exists_principalOffLevelLocalChart_over (R D.towerExp)
        (R D.towerExp).model.K le_rfl p (h_sepTan₃_bad D.towerExp p hbad)
      exact hasCubicalFrameAt_of_principalOffLevelLocalChart (R D.towerExp).model
        (R D.towerExp).v_eq_one (R D.towerExp).model.K le_rfl (R D.towerExp).modelStage p ch)
    h_small_dlog h_large_tate

/-- **Unified M1 `ERH.LowerWitness` Caller with ZERO `hX_all` and ZERO `h_bad_prim`**
(replacing both with the single already-shared `ERH.ConjugateAssembly.HasPrimitiveJointAxesAt`!). -/
theorem lowerWitness_of_jointStageRealization_primitiveAxes
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (h_vac_unit : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ‖(New.ιₚ (P.vacuumScale s / (R P s).model.a) : ℂ_[p])‖ = 1)
    (hN₀ : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (J₀ : Type) (_ : Finite J₀) (d₀ : ℕ) (N₀ : LineBundle (R P s).modelStage.principal.group.left J₀),
        N₀.IsProjEmbedding (R P s).modelStage.principal.group.hom ∧
        N₀.picClass = d₀ • (R P s).modelStage.principal.line.picClass)
    (localCharts : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      Nonempty (PrincipalOffLevelLocalChart
        ((R P s).model.extendField_of_v_eq_one (R P s).v_eq_one (R P s).model.K le_rfl)
        (R P s).modelStage.principal (R P s).modelStage.parallelogram
        (R P s).modelStage.uniformisation (R P s).modelStage.lattice
        (R P s).modelStage_powers p))
    (h_axes : ∀ (P : New.Parameters k) (s : ℕ),
      ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (R P s))
    (h_small_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R P D.towerExp).model.U.map
            (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_tate : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      (∀ τ ∈ D.bPlaces, Nonempty (UnramifiedTateFirstExitData (R P D.towerExp).model p hcop hp_d τ)) ∧
      (∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
        Nonempty (UnramifiedTateFreeRowsData (R P D.towerExp).model p hcop hp_d j) ∨
          Nonempty (UnramifiedTateEtaleCycleData (R P D.towerExp).model p hcop hp_d j))) :
    ERH.LowerWitness (fun P : New.Parameters k ↦ ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) :=
  lowerWitness_of_jointStageRealization k R h_vac_unit hN₀ localCharts
    (fun P s _ _ _ hcop hp_d ↦
      hX_of_hasPrimitiveJointAxesAt_of_coprime_ne_d (R P s) (h_axes P s) hcop hp_d)
    (fun P s p _ _ _ ↦
      isPrimitiveMarkedJacobianAt_of_hasPrimitiveJointAxesAt (R P s) (h_axes P s) p)
    h_small_dlog h_large_tate

/-- **ONE-SCALE `HasPrimitiveMarkedAxes` -> all-prime `IsPrimitiveMarkedJacobianAt`:**
for EVERY `R : ERH.JointStageRealization P s` satisfying `carbon-8`'s
`ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper` and EVERY prime `p ≥ 2`
(including `p = 2`, `p = P.d`, and wild ramified primes `p ∣ P.q₀`), every column of the
origin-chart linear Jacobian of `R.model.X` is `p`-adically integral and primitive. -/
theorem isPrimitiveMarkedJacobianAt_of_hasPrimitiveMarkedAxes {s : ℕ}
    (R : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    IsPrimitiveMarkedJacobianAt R p := fun j ↦ by
  refine ⟨fun i ↦ ?_, ?_⟩
  · simpa [MvPowerSeries.coeff_map] using
      R.coeff_linear_X_integral_of_hasPrimitiveMarkedAxes hprim p i j
  · obtain ⟨i, hi⟩ := R.exists_col_norm_eq_one_of_hasPrimitiveMarkedAxes hprim p j
    exact ⟨i, by simpa [MvPowerSeries.coeff_map] using hi⟩

/-- **ONE-SCALE `HasPrimitiveMarkedAxes` -> good-prime `(hX_int, hX_det)`:**
at every unramified good prime `p.Coprime (P.q₁ s) ∧ p ≠ P.d`,
`ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper` automatically implies both
entry integrality and unit determinant `‖det jac‖ = 1` of the `p`-adic Jacobian of `R.model.X`. -/
theorem hX_of_hasPrimitiveMarkedAxes_of_coprime_ne_d {s : ℕ}
    (R : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper)
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ s)) (hp_d : p ≠ P.d) :
    (∀ i j, ‖Tate.FormalInverse.jac
        (fun i ↦ (R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom)) i j‖ ≤ 1) ∧
    ‖(Tate.FormalInverse.jac
        (fun i ↦ (R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom))).det‖ = 1 :=
  hX_of_isPrimitiveMarkedJacobianAt_of_coprime_ne_d R hcop hp_d
    (isPrimitiveMarkedJacobianAt_of_hasPrimitiveMarkedAxes R hprim p)

/-- **Zero-`sepTan₃`, Zero-`h_cub_bad`, Zero-`hX_all`, Zero-`h_bad_prim` H.1 Supplier on
`ERH.JointStageRealization` + `HasPrimitiveJointAxesAt`:**
combines `H1OffLevelAttainment` §10 with `carbon-9`'s landed all-prime
`MarkedStageCubicalFrame.hasCubicalFrameAt_of_jointStageRealization` (including `p = 2`,
`p = P.d`, and wild ramified `p ∣ P.q₀`), leaving ONLY good-prime `h_small_dlog` and
`h_large_tate` as H.1-specific premises. -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_primitiveAxes_noBadSepTan3
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (h_proj_chart : ∀ s : ℕ, New.Variety.HasProjEmbedding (R s).chartStage.principal.group.hom)
    (h_axes : ∀ s : ℕ, ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (R s))
    (h_small_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_tate : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      (∀ τ ∈ D.bPlaces, Nonempty (UnramifiedTateFirstExitData (R D.towerExp).model p hcop hp_d τ)) ∧
      (∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
        Nonempty (UnramifiedTateFreeRowsData (R D.towerExp).model p hcop hp_d j) ∨
          Nonempty (UnramifiedTateEtaleCycleData (R D.towerExp).model p hcop hp_d j))) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) :=
  allDataH1LocalFormalModuleBound_of_jointStageRealization_primitiveAxes R h_proj_chart h_axes
    (fun D p _ _ _ ↦ by
      have : New.Variety.HasProjEmbedding (R D.towerExp).chartStage.principal.group.hom :=
        h_proj_chart D.towerExp
      exact hasCubicalFrameAt_of_jointStageRealization (D := D) (R D.towerExp) p)
    h_small_dlog h_large_tate

/-- **ONE-SCALE `HasPrimitiveMarkedAxes` H.1 Supplier on `ERH.JointStageRealization`
(ZERO `h_cub_bad`, ZERO `sepTan₃`, ZERO `localCharts`, ZERO `hX_all`, ZERO `h_bad_prim`):**
directly consumes `carbon-8`/`carbon-24`'s ONE-SCALE `ERH.HasPrimitiveMarkedAxes (R s).chartStage
(R s).model.s_upper` + `carbon-9`'s all-prime `hasCubicalFrameAt_of_jointStageRealization`. -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_hasPrimitiveMarkedAxes
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (h_proj_chart : ∀ s : ℕ, New.Variety.HasProjEmbedding (R s).chartStage.principal.group.hom)
    (hprim : ∀ s : ℕ, ERH.HasPrimitiveMarkedAxes (R s).chartStage (R s).model.s_upper)
    (h_small_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_tate : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      (∀ τ ∈ D.bPlaces, Nonempty (UnramifiedTateFirstExitData (R D.towerExp).model p hcop hp_d τ)) ∧
      (∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
        Nonempty (UnramifiedTateFreeRowsData (R D.towerExp).model p hcop hp_d j) ∨
          Nonempty (UnramifiedTateEtaleCycleData (R D.towerExp).model p hcop hp_d j))) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) := by
  apply allDataH1LocalFormalModuleBound_of_fiveCopyEngines
  intro D l _
  have : New.Variety.HasProjEmbedding (R D.towerExp).chartStage.principal.group.hom :=
    h_proj_chart D.towerExp
  refine ⟨?_, ?_, ?_⟩
  · -- Regime 1: ALL bad primes `p ∈ insert P.d P.q₀.primeFactors` (incl. `p = 2`, `p = P.d`, wild ramified)
    intro ι _ _ hbad
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨G_c, a, ha, hdiv⟩ :=
      exists_allPrime_character_expLinearSeries_of_primitiveJacobian (D := D) (R D.towerExp)
        (isPrimitiveMarkedJacobianAt_of_hasPrimitiveMarkedAxes (R D.towerExp) (hprim D.towerExp) ι.prime)
    exact DirectBadSupportData.of_cubicalFrame_carryRadius ι rfl hbad
      (JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime)
      (hasCubicalFrameAt_of_jointStageRealization (D := D) (R D.towerExp) ι.prime)
      G_c ha (hdiv _)
  · -- Regime 2: ALL small good primes `3 ≤ p ≤ D.k`, `p ∉ insert P.d P.q₀.primeFactors`
    intro ι h0 h1 hnotS hkle
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    have hp_not_q0 : (ι.prime : ℕ) ∉ P.q₀.primeFactors := fun hm ↦ hnotS (Finset.mem_insert_of_mem hm)
    have hp_d : (ι.prime : ℕ) ≠ P.d := fun heq ↦ hnotS (heq ▸ Finset.mem_insert_self _ _)
    have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
      P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hp_not_q0
    have hX := hX_of_hasPrimitiveMarkedAxes_of_coprime_ne_d (R D.towerExp) (hprim D.towerExp) hcop hp_d
    have H_cub : HasCubicalFrameAt (D := D) (R D.towerExp).model ι.prime :=
      hasCubicalFrameAt_of_jointStageRealization (D := D) (R D.towerExp) ι.prime
    obtain ⟨G_c, a, ha, hdiv⟩ :=
      exists_unramified_character_expLinearSeries_of_hX (D := D) (R D.towerExp) hcop hp_d hX.1 hX.2
    by_cases hnp : ∃ τ e', D.IsNearPair ι.prime (P.frobExitSet D.towerExp ι.prime) τ e'
    · obtain ⟨Lg, N, hLg, hN, hunit⟩ :=
        h_small_dlog D ι.prime hcop hp_d h0 h1 hnotS hkle hnp
      exact DirectSmallPrimeData.of_cubicalFrame hcop hp_d
        (JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime)
        H_cub G_c ha hdiv hLg hN hunit
    · push Not at hnp
      exact DirectSmallPrimeData.of_cubicalFrame_noNearPairs hcop hp_d
        (JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime)
        H_cub hnp G_c ha hdiv
  · -- Regime 3: ALL large good primes `D.k < p`, `p ∉ insert P.d P.q₀.primeFactors`
    intro ι h0 h1 hnotS hkp
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    have hp_not_q0 : (ι.prime : ℕ) ∉ P.q₀.primeFactors := fun hm ↦ hnotS (Finset.mem_insert_of_mem hm)
    have hp_d : (ι.prime : ℕ) ≠ P.d := fun heq ↦ hnotS (heq ▸ Finset.mem_insert_self _ _)
    have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
      P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hp_not_q0
    have hX := hX_of_hasPrimitiveMarkedAxes_of_coprime_ne_d (R D.towerExp) (hprim D.towerExp) hcop hp_d
    have H_cub : HasCubicalFrameAt (D := D) (R D.towerExp).model ι.prime :=
      hasCubicalFrameAt_of_jointStageRealization (D := D) (R D.towerExp) ι.prime
    have hU0 := JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime
    exact DirectLargePrimeData.of_cubicalFrame_tate hcop hp_d hU0 hX.1 hX.2 (fun _ ↦ H_cub)
      (fun _ _ ↦ exists_unramified_character_expLinearSeries_of_hX (D := D) (R D.towerExp)
        hcop hp_d hX.1 hX.2)
      (fun hle h1ex ↦ by
        obtain ⟨hE, h_row⟩ := h_large_tate D ι.prime hcop hp_d h0 h1 hnotS hkp hle h1ex
        exact ⟨hE, h_other_int_of_rowData (R D.towerExp).model hcop hp_d hU0 H_cub hX.1 hX.2 h_row⟩)

/-! ## §11. Complete Bare-`ERH.JointStageRealization` H.1 Attainment (ZERO `hH1_charts`, ZERO `[HasProjEmbedding]`, ZERO `exists_physical`) -/

/-- **Complete bare-`ERH.JointStageRealization` H.1 attainment from all-prime 1D column primitivity:**
given ANY `R : ∀ s, ERH.JointStageRealization P s` whose origin-chart `X`-linear matrix has
all-prime 1D primitive columns (`IsPrimitiveMarkedJacobianAt (R s) p`), unconditionally discharges
`AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model)` across EVERY prime regime (bad support
`p ∈ insert P.d P.q₀.primeFactors` incl. `p = 2` and wild ramified `ram ≥ 1`, small odd near-pair
primes `3 ≤ p ≤ D.k`, medium odd first-exit and ordinary/empty-exit primes `D.k < p ≤ 2 * D.natB`,
high primes `p > 2 * D.natB`, and both level primes) with ZERO `[HasProjEmbedding]`, ZERO `sepTan₃`,
and ZERO separate character/Tate/dlog hypotheses. -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_primitiveJacobian
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      IsPrimitiveMarkedJacobianAt (R s) p) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) := by
  apply allDataH1LocalFormalModuleBound_of_fiveCopyEngines
  intro D l _
  let J := R D.towerExp
  have hgood (p : ℕ) [hp : Fact p.Prime] (hnotS : p ∉ insert P.d P.q₀.primeFactors) :
      p.Coprime (P.q₁ D.towerExp) ∧ p ≠ P.d := by
    have hp_not_q0 : p ∉ P.q₀.primeFactors := fun hm ↦ hnotS (Finset.mem_insert_of_mem hm)
    exact ⟨P.coprime_q₁_of_notMem_q₀_primeFactors hp.out hp_not_q0,
      fun heq ↦ hnotS (heq ▸ Finset.mem_insert_self _ _)⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Regime 1: ALL bad primes `p ∈ insert P.d P.q₀.primeFactors` (incl. `p = 2`, `p = P.d`, wild ramified)
    intro ι _ _ hbad
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨G, a, hrates, hdiv⟩ :=
      exists_allPrime_character_expLinearSeries_of_primitiveJacobian (D := D) J
        (h_prim D.towerExp ι.prime)
    exact DirectBadSupportData.of_cubicalFrame_carryRadius ι rfl hbad
      (JointStageRealization.norm_constantCoeff_U_eq_one J ι.prime)
      (hasCubicalFrameAt_of_jointStageRealization (D := D) J ι.prime) G hrates (hdiv _)
  · -- Regime 2: ALL small good odd primes `3 ≤ p ≤ D.k`, `p ∉ insert P.d P.q₀.primeFactors`
    intro ι _ _ hnotS hkle
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨hcop, hp_d⟩ := hgood ι.prime hnotS
    obtain ⟨hint, hdet⟩ :=
      hX_of_isPrimitiveMarkedJacobianAt_of_coprime_ne_d J hcop hp_d (h_prim D.towerExp ι.prime)
    obtain ⟨G, a, hrates, hdiv⟩ :=
      exists_unramified_character_expLinearSeries_of_hX (D := D) J hcop hp_d hint hdet
    exact JointStageRealization.directSmallPrimeData_of_character J hcop hp_d hkle
      hint hdet l G a hrates hdiv
  · -- Regime 3: ALL medium/high good odd primes `D.k < p`, `p ∉ insert P.d P.q₀.primeFactors`
    intro ι _ _ hnotS _
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨hcop, hp_d⟩ := hgood ι.prime hnotS
    obtain ⟨hint, hdet⟩ :=
      hX_of_isPrimitiveMarkedJacobianAt_of_coprime_ne_d J hcop hp_d (h_prim D.towerExp ι.prime)
    have hp3 : 3 ≤ (ι.prime : ℕ) := by
      have h2 := ι.prime.prop.two_le
      have hne2 : (ι.prime : ℕ) ≠ 2 := fun h2' ↦ hnotS (h2' ▸ two_mem_h1BadPrimes P)
      omega
    exact JointStageRealization.directLargePrimeData_of_noFirstExitCharacter J hp3 hcop hp_d
      (Or.inr ⟨hint, hdet⟩) l (fun _ _ ↦
        exists_unramified_character_expLinearSeries_of_hX (D := D) J hcop hp_d hint hdet)

/-- **Complete bare-`ERH.JointStageRealization` H.1 attainment from `HasPrimitiveJointAxesAt`:**
given ANY single joint realization `R : ∀ s, ERH.JointStageRealization P s` satisfying the
already-shared `ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (R s)`, unconditionally discharges
`AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model)` across EVERY prime regime with ZERO
`hH1_charts`, ZERO `[HasProjEmbedding]`, ZERO `sepTan₃`, and ZERO `exists_physical` dependency. -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_hasPrimitiveAxes
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (h_axes : ∀ s : ℕ, ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (R s)) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) :=
  allDataH1LocalFormalModuleBound_of_jointStageRealization_primitiveJacobian R
    (fun s p _ _ ↦ isPrimitiveMarkedJacobianAt_of_hasPrimitiveJointAxesAt (R s) (h_axes s) p)

/-- **Complete ONE-SCALE bare-`ERH.JointStageRealization` H.1 attainment from
`ERH.HasPrimitiveMarkedAxes`:** directly consumes `carbon-8`/`carbon-24`'s ONE-SCALE
`ERH.HasPrimitiveMarkedAxes (R s).chartStage (R s).model.s_upper` to discharge
`AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model)` across EVERY prime regime with ZERO
`hH1_charts`, ZERO `[HasProjEmbedding]`, ZERO `sepTan₃`, and ZERO `exists_physical` dependency. -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_hasPrimitiveMarkedAxes_complete
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hprim : ∀ s : ℕ, ERH.HasPrimitiveMarkedAxes (R s).chartStage (R s).model.s_upper) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) :=
  allDataH1LocalFormalModuleBound_of_jointStageRealization_primitiveJacobian R
    (fun s p _ _ ↦ isPrimitiveMarkedJacobianAt_of_hasPrimitiveMarkedAxes (R s) (hprim s) p)

/-- **Complete bare-`ERH.JointStageRealization` `ERH.LowerWitness` constructor from
`HasPrimitiveJointAxesAt` + off-level `FixedMarginalFiniteJetImageOffLevel`:**
discharges `ERH.LowerWitness` on the single shared `R` with ZERO `hH1_charts`! -/
theorem lowerWitness_of_jointStageRealization_hasPrimitiveAxes
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (h_vac_unit : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ‖(New.ιₚ (P.vacuumScale s / (R P s).model.a) : ℂ_[p])‖ = 1)
    (h_axes : ∀ (P : New.Parameters k) (s : ℕ),
      ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (R P s))
    (hFJ : ∀ P : New.Parameters k,
      FixedMarginalFiniteJetImageOffLevel (fun s ↦ (R P s).model)) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) :=
  ERH.lowerWitness_of_fiveRegime_thetaModel k (fun P s ↦ (R P s).model) h_vac_unit
    (fun P s ↦ (R P s).isPrimitiveSection)
    (fun P ↦ fixedMarginalFiniteJetImage_of_offLevel (hFJ P))
    (fun P ↦ allDataH1LocalFormalModuleBound_of_jointStageRealization_hasPrimitiveAxes
      (R P) (h_axes P))

/-- **Complete ONE-SCALE bare-`ERH.JointStageRealization` `ERH.LowerWitness` constructor from
`ERH.HasPrimitiveMarkedAxes` + off-level `FixedMarginalFiniteJetImageOffLevel`:**
discharges `ERH.LowerWitness` on the single shared `R` with ZERO `hH1_charts`! -/
theorem lowerWitness_of_jointStageRealization_hasPrimitiveMarkedAxes
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (h_vac_unit : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ‖(New.ιₚ (P.vacuumScale s / (R P s).model.a) : ℂ_[p])‖ = 1)
    (hprim : ∀ (P : New.Parameters k) (s : ℕ),
      ERH.HasPrimitiveMarkedAxes (R P s).chartStage (R P s).model.s_upper)
    (hFJ : ∀ P : New.Parameters k,
      FixedMarginalFiniteJetImageOffLevel (fun s ↦ (R P s).model)) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) :=
  ERH.lowerWitness_of_fiveRegime_thetaModel k (fun P s ↦ (R P s).model) h_vac_unit
    (fun P s ↦ (R P s).isPrimitiveSection)
    (fun P ↦ fixedMarginalFiniteJetImage_of_offLevel (hFJ P))
    (fun P ↦ allDataH1LocalFormalModuleBound_of_jointStageRealization_hasPrimitiveMarkedAxes_complete
      (R P) (hprim P))

end PrimitiveJointAxesH1

end ERH.GeometricSuppliers

end

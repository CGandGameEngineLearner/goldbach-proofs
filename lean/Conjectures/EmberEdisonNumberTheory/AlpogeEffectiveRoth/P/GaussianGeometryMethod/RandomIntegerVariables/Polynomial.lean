module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.MeasureProdCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.PairwiseGtDisjoint

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.IndexOfDiscreteTheory
open UltrafilterFilterAtTopUniformOnData

section Index
variable {σ : Type} [Fintype σ]

theorem measureRealMonoSubmoduleLe {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := measureReal_mono fun ω => h ω

theorem valueNonneg_6 (A : MixedSampleSpace → Prop) : 0 ≤ eventProbability A := measureReal_nonneg

theorem measureBound_2 {Z : σ → MixedSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % Q α) (Measure.pi fun α => measureInProof_6 (Q α)) ≤
      fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω) p + fderivEqAdd (p.map fun x α => x α % Q α) (Measure.pi fun α => measureInProof_6 (Q α)) := by
  have := fun α => isProbabilityMeasureMeasure (hQ α)
  exact (addBound_17 _ _ _).trans (add_le_add (discreteMeasurableSpaceLe (ResidueGeometry.Loc.productSubmodules l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem measureIdentity_16 {E : MixedSampleSpace → σ → ZMod q} (h : IsUniformLocal E) :
    productUniformMeasure.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => measureInProof_6 q := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := isProbabilityMeasureMeasure (u := q) (by exact_mod_cast hq)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (measurableInProof l) MeasurableSet.of_discrete]
  have hc : (Set.Ico (0 : ℤ) q).ncard = q := by rw [← Finset.coe_Ico, Set.ncard_coe_finset]; simp
  simp only [← measureReal_def, uniformOnEqNcard_2 (Set.finite_Ico _ _), hc]
  by_cases hinImpl : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (hinImpl α).1 (hinImpl α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [hinImpl]
  · obtain ⟨α, hα⟩ := not_forall.1 hinImpl
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

theorem measureNeZMod {Z : σ → MixedSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → MixedSampleSpace → ZMod q} (h : IsUniformLocal fun ω α => E α ω) :
    fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureInProof_6 q) ≤
      eventProbability fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← measureIdentity_16 h]
  refine (realBound_3 ((ResidueGeometry.Loc.productSubmodules l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun x α => ((x α).val : ℤ))).trans (measureReal_mono fun ω hω => ?_)
  by_contra hcon
  refine hω (funext fun α => ?_)
  have : E α ω = Z α ω := by_contra fun hNeInProof => hcon ⟨α, hNeInProof⟩
  simp only [Function.comp, this, ZMod.val_intCast]

theorem zModLeMeasure {Z : σ → MixedSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → MixedSampleSpace → ZMod q,
    (IsUniformLocal fun ω α => E α ω) ∧ (eventProbability fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureInProof_6 q) := by
  obtain ⟨E₀, -, -, distInProof_12, -⟩ := ResidueGeometry.finsuppIdentity (σ → ZMod q) ∅
  have locInProof_68 : Loc fun ω α => (Z α ω : ZMod q) := (ResidueGeometry.Loc.productSubmodules l).comp fun x α => (x α : ZMod q)
  have mulMemToSubmodule : Loc fun ω α => Z α ω % (q : ℤ) := (ResidueGeometry.Loc.productSubmodules l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := distInProof_12.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨I, hI⟩ := distInProof_12.1
  obtain ⟨I', hI'⟩ := locInProof_68
  obtain ⟨g, -, hg⟩ := ResidueGeometry.renamingBound (I := I ∪ I') (hI.mono (by simp)) (hI'.mono (by simp))
    (ε := fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureInProof_6 q)) fun A => by
      rw [← measureIdentity_16 distInProof_12, absSubCommMeasureEq]
      have h := (abs_sub_le_iff.1 (realBound (productUniformMeasure.map fun ω α => ((E₀ ω α).val : ℤ))
        (productUniformMeasure.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurableInProof lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurableInProof mulMemToSubmodule) MeasurableSet.of_discrete] at h
      simpa [eventProbability] using h
  exact ⟨fun α ω => moveVar g E₀ ω α, distInProof_12.locInProof g, (measureRealMonoSubmoduleLe fun ω hω => Function.ne_iff.2 hω).trans hg⟩
end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def polynomialInProof_8 [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem surjectivePolynomial [DecidableEq σ] {α γ : σ} (hNeInProof : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (polynomialInProof_8 α γ b c) := fun y => by
  obtain ⟨b', hb'⟩ := hb.exists_right_inv
  refine ⟨Function.update y α (b' * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · simp [polynomialInProof_8, hδ, hNeInProof.symm, ← mul_assoc, hb']
  · simp [polynomialInProof_8, hδ]

end Hom

variable {R : UltrafilterFilterAtTopUniformOnData} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem primeInProof_13 : ∀ᶠ p in R.algebraMapGt, p.2.Prime := by
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (tendstoFilter.eventually_ge_atTop 1)] with p h hJImpl
  exact (R.primeLePow h hJImpl).1

theorem primesIff_2 {f g : ℕ × ℕ → ℝ} :
    f =O[R.algebraMapGt] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.filterPrimes] fun p => g (p.1, p.2) := by
  simp only [isBigO_iff, R.filterPrimesIffPrime]
  refine exists_congr fun c => ⟨fun h => h.mono fun p hp _ => hp, fun h => ?_⟩
  filter_upwards [h, primeInProof_13] with p hp hP using hp hP

theorem primesIff {Z : σ → submoduleProjectiveVarieties} : R.MeasureUniformOnCondition_2 Z ↔
    (fun p : ℕ × Nat.Primes => fderivEqAdd (productUniformMeasure.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => measureInProof_6 (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.filterPrimes] fun p => 1 / R.J p.1 := by
  simp only [Nat.cast_pow]
  exact primesIff_2

theorem powLeExp_9 : ∀ᶠ p in R.filterPrimes, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.logInProof_17 p.1) := by
  rw [R.filterPrimesIffPrime]
  have differentiableOnEqExp := (Real.tendsto_log_atTop.comp (tendstoFilter (R := R))).eventually_ge_atTop ((11 * R.n + 1 : ℕ) : ℝ)
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (tendstoFilter.eventually_ge_atTop 2), R.tendstoFilter_4.eventually differentiableOnEqExp]
    with p h hJImpl hl _
  have hP := (R.primeLePow h (by linarith)).2.2.1
  have hJ0Impl : 0 < R.J p.1 := by linarith
  have h11Impl : (p.2 : ℝ) ≤ R.J p.1 ^ 11 := by
    refine hP.trans ?_
    rw [pow_succ' _ 10]
    gcongr
  have hAlgebraMapNeZero : 0 ≤ Real.log (R.J p.1) := Real.log_nonneg (by linarith)
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (R.J p.1 ^ 11) ^ R.n := by
        push_cast
        gcongr
    _ = Real.exp (((11 * R.n + 1 : ℕ) : ℝ) * Real.log (R.J p.1)) := by
        rw [Real.exp_nat_mul, Real.exp_log hJ0Impl]
        ring
    _ ≤ Real.exp (R.logInProof_17 p.1) := by
        rw [logInProof_17, sq]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hAlgebraMapNeZero)

theorem mulLeExp_5 {z : ℕ → ℝ} (hz : R.FilterLogCondition z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.FilterExpCondition_2 (coeffEqSupport Q))
    (h : R.logHeightLeFinrank_2 (fun i => Real.log (Q i)) < R.logHeightLeFinrank_2 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have differentiableOnEqExp : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
  have h₁ := differentiableOnEqExp.add hQ.filterGtLog.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz.tendstoGtAtTop_5 h, valuePos_18] with i hi hJImpl
  have hAevalGtElim : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right hJImpl, ← Real.log_mul hJImpl.ne' hAevalGtElim.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos hJImpl hAevalGtElim)).1 hi).le

theorem filterPrimesIsUnit {u : uniformOnInProof} (hu : R.FilterExpCondition_2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  filter_upwards [R.filterPrimes_2 u hu h0] with p hp
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 hp).pow_left

theorem fIdentityValueNonnegGt [DecidableEq σ] [DecidableEq τ] {Z : σ → submoduleProjectiveVarieties} {E} (h : R.FilterPrimesPrimesCondition Z E) {Z' : τ → submoduleProjectiveVarieties}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.filterPrimes, Function.Surjective (Φ p))
    (hZImpl : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.FilterPrimesPrimesCondition Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨?_, fIdentity_5 h.2 (fun _ => valueNonneg_6 _) (Eventually.of_forall fun p => measureRealMonoSubmoduleLe fun ω hω => ?_)⟩
  · filter_upwards [h.1, hΦ] with p hp hs using hp.comp (ResidueGeometry.cardEqFintypeCardCardSubtype _ hs)
  · by_contra hcon
    have e : (fun α => E p α ω) = fun α => (Z α p.1 ω : ZMod _) :=
      funext fun α => by_contra fun hNeInProof => hcon ⟨α, hNeInProof⟩
    obtain ⟨β, hβ⟩ := hω
    exact hβ (congrFun ((congrArg (Φ p) e).trans (hZImpl p ω)) β)

end ArithmeticProofFramework.Ultralimits.IndexOfDiscreteTheory

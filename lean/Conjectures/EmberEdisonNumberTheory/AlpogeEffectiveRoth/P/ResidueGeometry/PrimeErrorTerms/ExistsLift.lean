module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.LeCeilPrimes
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.IndepCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.AddLeCard

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
open UltrafilterFilterAtTopUniformOnData

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {R : UltrafilterFilterAtTopUniformOnData} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) R.n} {κ : ℝ}

theorem filterInProof_3 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := tendstoFilter.eventually h

theorem powBoundInProof_316 :
    ∀ᶠ p in R.filterPrimes, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.filterPrimesIffPrime]
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (filterInProof_3 (eventually_ge_atTop 1))] with p h hJImpl _
  exact ⟨(R.primeLePow h hJImpl).2.1, (R.primeLePow h hJImpl).2.2.1⟩

theorem filterPrimes_6 : ∀ᶠ p in R.filterPrimes, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [powBoundInProof_316, R.tendstoFilterPrimes.eventually (filterInProof_3 (eventually_ge_atTop 1))] with p h hJImpl
  exact (le_self_pow₀ hJImpl (by norm_num)).trans h.1

theorem filterPrimesSubringMembership (hT : ∀ᶠ J in atTop, PrimesResLargeErrData d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.filterPrimes,
    SubmoduleZModSmulOnePointData (ζ (R.J p.1) p.2) (zilberPinkHeightsIdentity (R.J p.1) (Λ (R.J p.1))) (subringMembership_3 (R.J p.1) (Λ (R.J p.1))) (leCeilPrimes b (R.J p.1)) := by
  filter_upwards [powBoundInProof_316, R.tendstoFilterPrimes.eventually (filterInProof_3 hT)] with p subInProof h
  obtain ⟨𝒥, hζ, -⟩ := h.matrixNeZero
  have := sumMembership_5 (𝒥 p.2 subInProof.1 subInProof.2) (leCeilPrimes b (R.J p.1)) (valueNonneg_19 h.largeImpl)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans logBound_17⟩
  rwa [← (hζ p.2 subInProof.1 subInProof.2).2] at this

theorem subringMembershipLePow (hT : ∀ᶠ J in atTop, PrimesResLargeErrData d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberPinkHeightsIdentity J (Λ J) / (leCeilPrimes b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → subringMembership J * (R.n * zilberPinkHeightsIdentity J (Λ J)) + c * ((Λ J).card + 1) ^ 2 * (leCeilPrimes b J : ℝ) ^ 2 / P ≤
      ε * (leCeilPrimes b J : ℝ) ^ 2 := by
  have small := (tendstoSubringMembership.mul (hκ.const_mul (R.n : ℝ))).add ((tendstoGtLog_17 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le hJImpl P hP
  have lam := oneLePowLogBoundLe (b := b) h.largeImpl
  have ht := h.largeImpl
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (hJImpl.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  linarith

theorem filterPrimes_5 (hT : ∀ᶠ J in atTop, PrimesResLargeErrData d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberPinkHeightsIdentity J (Λ J) / (leCeilPrimes b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (hNeInProof : α ≠ γ)
    (ha : SubMembershipCondition (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.filterPrimes,
      ArithmeticCondition_5 (ζ (R.J p.1) p.2) (zilberPinkHeightsIdentity (R.J p.1) (Λ (R.J p.1))) α γ a k (ε * (leCeilPrimes b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := addLeCard_6 hNeInProof a ha k
  filter_upwards [powBoundInProof_316, filterPrimes_6, R.tendstoFilterPrimes.eventually (filterInProof_3 (hT.and ((subringMembershipLePow hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p subInProof hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.matrixNeZero
  have main := hc p.2 _ _ _ (𝒥 p.2 subInProof.1 subInProof.2) (leCeilPrimes b (R.J p.1)) (hζ _ _ _).1 (valueNonneg_19 h.largeImpl).1
    (valueNonneg_19 h.largeImpl).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans logBound_17⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 subInProof.1 subInProof.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)

theorem zModLePow_3 {z : ℕ → ℝ} (hz : R.FilterLogCondition z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, IsUniformLocal fun ω α => E p α ω) ∧
      ∀ᶠ p in R.filterPrimes, (eventProbability fun ω => ∃ α, E p α ω ≠ (ResidueGeometry.submoduleInProof_60 (z p.1) 0 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E valuationIdentity_2 hE using fun p : ℕ × Nat.Primes => zModLeExp (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, valuationIdentity_2, ?_⟩
  have power : ∀ᶠ p in R.filterPrimes, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.logInProof_17 p.1) :=
    IndexOfDiscreteTheory.powLeExp_9 (R := { R with n := R.n + 1 })
  filter_upwards [power, powBoundInProof_316, R.tendstoFilterPrimes.eventually (hz.1.and (hz.valueNonneg_3.and
    (filterInProof_3 (eventually_ge_atTop 2))))] with p hp subInProof ⟨low, h₀, hJImpl⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans subInProof.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr

theorem fIdentity_30 {ι : Type} {l : Filter ι} {J f : ι → ℝ} (hJImpl : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (leCeilPrimes b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (tendstoGtLog_14.comp hJImpl).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, hJImpl.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le logBound_17 (pow_nonneg (Real.log_nonneg one) b) hε.le)

theorem powBoundInProof_789 {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb

theorem powBoundInProof_856 {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [powBoundInProof_789 ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : submoduleProjectiveVarieties} {y : ℕ → A.M.F} {supportLeLog : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem matrixIdentity_54 {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (elimEtaleLam : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (elimEtaleLam i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩

theorem existsErrPrimes (hA : d.NumberFieldAlgebraMapCondition c) (hT : ∀ᶠ J in atTop, PrimesResLargeErrData d b C J (Λ J) (ζ J)) (hz : R.FilterLogCondition z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (supportLeLog : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.IsFiniteStepGenerated (y i) ∧ BinaryForms.IsIntegerStepWithin (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        PrimesResSubmoduleErrData d c b C (R.J i) (zilberPinkHeightsIdentity (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ResidueGeometry.submoduleInProof_60 (z i) 0) (y i) (supportLeLog i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := matrixIdentity_54 (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.IsFiniteStepGenerated x.1 ∧ BinaryForms.IsIntegerStepWithin x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => PrimesResSubmoduleErrData d c b C (R.J i) (zilberPinkHeightsIdentity (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ResidueGeometry.submoduleInProof_60 (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .aevalIff, BinaryForms.IsIntegerStepWithin.aevalIff.lamInProof_2 (Nat.zero_le _)⟩) (by
    filter_upwards [filterInProof_3 hT, hz.1, high, hz.valueNonneg_3, filterInProof_3 (eventually_ge_atTop 0),
      filterInProof_3 (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ hJImpl hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [logInProof_17, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.largeImpl])).trans low
    obtain ⟨y, supportLeLog, err, hy⟩ := h.existsErrLog hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le hJImpl)) (ResidueGeometry.submoduleInProof_83 hJImpl h₀ 0)
    exact ⟨(y, supportLeLog, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩

theorem exceptionalLeLogHeight (hc : 0 ≤ c) (hκ : Tendsto (fun J => zilberPinkHeightsIdentity J (Λ J) / (leCeilPrimes b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.FilterLogCondition z) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimesResSubmoduleErrData d c b C (R.J i) (zilberPinkHeightsIdentity (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (supportLeLog i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.logHeightLeFinrank_2 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((leCeilPrimes b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.tendstoFilter).mul hz.tendstoGtAtTop_5
  have powLeAdd := (((tendstoGtLog_17 (2 + b + C)).const_mul 2).add
    ((tendstoGtLog_17 (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.tendstoFilter
  have both := main.add powLeAdd
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, filterInProof_3 (Real.tendsto_log_atTop.eventually_ge_atTop 3), filterInProof_3 (eventually_gt_atTop 0)]
    with i hi ht hJImpl T
  refine (hi.height T).trans ?_
  have lam := oneLePowLogBoundLe (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (leCeilPrimes b (R.J i) : ℝ)
  have sumMemSubmodule_2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl sumMemSubmodule_2).trans_eq ?_
  field_simp
  ring

theorem distIdentity_20 (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimesResSubmoduleErrData d c b C (R.J i) (zilberPinkHeightsIdentity (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (supportLeLog i) (err i))
    (polynomialMvPolynomial_2 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)} (valuationIdentity_2 : ∀ p, IsUniformLocal fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.filterPrimes, (eventProbability fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.reduceFiltration p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
      fun p => (leCeilPrimes b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((tendstoGtLog_14.comp R.tendstoFilter).pow 3).const_mul 2
  have good : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∉ supportLeLog p.1 :=
    R.filterPrimesIffPrime.2 ((R.tendstoIffSqueezeZeroNotMem supportLeLog _ share (h.mono fun i hi => hi.hCardLeLog)).mono fun _ hp _ => hp)
  refine fIdentity_30 (R.tendstoFilter.comp R.tendstoFilterPrimes) ?_
  filter_upwards [good, hat, powBoundInProof_316, R.powBoundInProof_58 err (h.mono fun i hi => hi.valueNonneg_13) polynomialMvPolynomial_2,
    R.tendstoFilterPrimes.eventually (h.and (filterInProof_3 ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((logLePow_6 (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat subInProof small ⟨sum, ht, range, hJImpl⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 subInProof.1 subInProof.2 good _ (valuationIdentity_2 p) hat).trans (powBoundInProof_856 ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.valueNonneg_13 p.2
        gcongr
    _ = 1 := by field_simp

theorem exists_liftImpl (hA : d.NumberFieldAlgebraMapCondition c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, PrimesResLargeErrData d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberPinkHeightsIdentity J (Λ J) / (leCeilPrimes b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.FilterLogCondition z) (j : Fin R.n) :
    ∃ (L : submoduleProjectiveVarieties) (y : ℕ → A.M.F) (E : _), R.MeasureUniformOnCondition L z ∧ IntegralIdentityLogCondition d R (fun i => leCeilPrimes b (R.J i)) y ∧
      ultralimit R.U (fun i => d.D (y i) / ((leCeilPrimes b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.logHeightLeFinrank_2 z ∧
      R.FilterPrimesPrimesCondition (fun _ : Unit => L) E ∧
      (fun p => dist (A.reduceFiltration p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
        fun p => (leCeilPrimes b (R.J p.1) : ℝ) := by
  have largeImpl := filterInProof_3 (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, supportLeLog, err, fin, sum⟩ := existsErrPrimes hA hT hz j
  obtain ⟨g, lim, bound⟩ := exceptionalLeLogHeight hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.logHeightLeFinrank_2 z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (leCeilPrimes b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [largeImpl, filterInProof_3 (eventually_gt_atTop 0)] with i ht hJImpl
    exact mul_pos (pow_pos (one_pos.trans_le (oneLePowLogBoundLe ht)) 2) hJImpl
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((leCeilPrimes b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have hPowEqBy_674 : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((leCeilPrimes b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.valueNonneg_4 (fin i).1) h₀.le)).trans_le (hi.trans le)
  have polynomialMvPolynomial_2 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, largeImpl, filterInProof_3 (eventually_ge_atTop K), filterInProof_3 (eventually_ge_atTop 1),
      filterInProof_3 (logLePow_6 ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ hJImpl lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (leCeilPrimes b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (logBound_87 ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((leCeilPrimes b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.valueNonneg_4 (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJImpl (by norm_num)
  obtain ⟨E, valuationIdentity_2, hat⟩ := zModLePow_3 hz
  refine ⟨fun i => ResidueGeometry.submoduleInProof_60 (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (tendstoTendstoGt R.U hPowEqBy_674) lim height, ⟨.of_forall valuationIdentity_2, ?_⟩,
    distIdentity_20 hb sum polynomialMvPolynomial_2 valuationIdentity_2 hat⟩
  · exact monoValueNonneg_4 (fun i => locInProof_9 _) hz
      (zeroGt.mono' (.of_forall fun _ => valueNonneg_27 _ _) (hz.valueNonneg_3.mono fun _ => measureNonpos))
  · refine .of_bound' ?_
    filter_upwards [largeImpl, filterInProof_3 (logLePow_6 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine fIdentity_30 R.tendstoFilter ?_
    filter_upwards [sum, largeImpl] with i hi ht
    linarith [hi.mean, powBoundInProof_789 ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [hPowEqBy_674, pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine IndexOfDiscreteTheory.fIdentity_5 (isBigO_refl _ _) (fun _ => IndexOfDiscreteTheory.valueNonneg_6 _) ?_
    filter_upwards [hat, R.tendstoFilterPrimes.eventually (filterInProof_3 (eventually_ge_atTop 1))] with p hp hJImpl
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJImpl) (by norm_num))
end Lift

end ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition

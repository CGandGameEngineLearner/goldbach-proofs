module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.InfFin
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.FinInf

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
theorem depthBound_5 {ι : Type} [Fintype ι] (𝔭 : ι → valuationSubringInProof) (p : ∀ a, (S.surjectiveIffValuation (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).SubringLamCondition R) (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCondition_2 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.surjectiveIffValuation _).limUnderAtTop x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.surjectiveIffValuation _).limUnderAtTop z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.surjectiveIffValuation _).limUnderAtTop (x ⊞ z) (p a) := by
  have := depthLeAdd h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
theorem distLeE (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (valuationSubringInProof.fin fun i => ∏ P ∈ Ps i, P).SubringLamCondition R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.surjectiveIffValuation (.fin P)).ν x) ((S.surjectiveIffValuation (.fin P)).ν y) ≤ e) :
    dist ((S.surjectiveIffValuation (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.surjectiveIffValuation (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.filterLeDist_3 h (fun i => squarefreeMembership (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))

private theorem tendstoGtLog_30 {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) :=
  (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring

private theorem lamNonneg_5 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.lamBound_22.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)

private theorem tendstoBound_26 {v : ℕ → ℕ} (hvImpl : R.FilterExpCondition_2 (coeffEqSupport v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.InlCondition y x.1) (hw : S.InlCondition w z.1) (hy' : S.InlCondition y' x'.1) (hw' : S.InlCondition w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((valuationSubringInProof.fin v).depth R * (dist x x' * idealEqLog z + idealEqLog x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.mvPolynomialInProof_4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.mvPolynomialInProof_4 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.tendstoGtLog_30 hvImpl.filterGtLog.1 (hy.tendstoGtDist_5 hy') hw.tendstoGtLam_23).add
    (S.tendstoGtLog_30 hvImpl.filterGtLog.1 hy'.tendstoGtLam_23 (hw.tendstoGtDist_5 hw')), ?_⟩
  filter_upwards [S.lamNonneg_5] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (ArithmeticGaussianGeometry.mvPolynomialLeLog_2 _ _ _ _ _) hi

private theorem tendstoBound_29 {v : ℕ → ℕ} (hvImpl : R.FilterExpCondition_2 (coeffEqSupport v)) {x z : S.X} {y w}
    (hy : S.InlCondition y x.1) (hw : S.InlCondition w z.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((valuationSubringInProof.fin v).depth R * (idealEqLog x * idealEqLog z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.mvPolynomialInProof_4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.tendstoGtLog_30 hvImpl.filterGtLog.1 hy.tendstoGtLam_23 hw.tendstoGtLam_23, ?_⟩
  filter_upwards [S.lamNonneg_5] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (ArithmeticGaussianGeometry.mvPolynomialLeLog_4 _ _ _) hi

private theorem tendstoGtMvPolynomial_4 {v : ℕ → ℕ} (hvImpl : R.FilterExpCondition_2 (coeffEqSupport v)) {x z : S.X} {y w}
    (hy : S.InlCondition y x.1) (hw : S.InlCondition w z.1) :
    Tendsto (fun i => S.A.mvPolynomialInProof_4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (ultralimit R.U fun i => S.A.mvPolynomialInProof_4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_29 hvImpl hy hw
  refine tendstoTendstoGt R.U (C := (valuationSubringInProof.fin v).depth R * (idealEqLog x * idealEqLog z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le

theorem tendstoGtMvPolynomial_2 {v : ℕ → ℕ} (hvImpl : R.FilterExpCondition_2 (coeffEqSupport v)) {x z : S.X} {y y'} (h : S.InlCondition y x.1) (h' : S.InlCondition y' z.1) :
    Tendsto (fun i => S.A.mvPolynomialInProof_4 (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.tendstoGtMvPolynomial v x z)) := by
  have lim := S.tendstoGtMvPolynomial_4 hvImpl h h'
  have hTendstoGtSub := S.tendstoGtMvPolynomial_4 hvImpl (S.inlConditionRep x) (S.inlConditionRep z)
  obtain ⟨f, hf, le⟩ := S.tendstoBound_26 hvImpl h h' (S.inlConditionRep x) (S.inlConditionRep z)
  obtain ⟨g, hg, le'⟩ := S.tendstoBound_26 hvImpl (S.inlConditionRep x) (S.inlConditionRep z) h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hf hg
  have up := le_of_tendsto_of_tendsto (lim.sub hTendstoGtSub) hf le
  have low := le_of_tendsto_of_tendsto (hTendstoGtSub.sub lim) hg le'
  exact lim.mono_right (le_of_eq (congrArg 𝓝 (le_antisymm (sub_nonpos.1 up) (sub_nonpos.1 low))))

private theorem valuationSubringIdentity_32 {u : ℕ → ℕ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (y z : S.X) :
    S.tendstoGtMvPolynomial u y z = (valuationSubringInProof.fin u).depth R * (S.surjectiveIffValuation _).limUnderAtTop y ((S.surjectiveIffValuation (.fin u)).ν z) := by
  obtain ⟨b, e⟩ := (S.finInProof_3 hu).inlCondition_2 z _ (S.inlConditionRep z)
  rw [e]
  refine subEqZeroAbsNonposIffGt ((S.tendstoGtLam_14 hu ((S.finInProof_3 hu).hTendstoGt y _ _ (S.inlConditionRep y) b)).congr' ?_)
  filter_upwards [hu.1] with i hi
  have h0 : u i ≠ 0 := fun h => by simp [valuationSubringInProof.u, h] at hi
  rw [ArithmeticGaussianGeometry.mvPolynomialEqSum_2 (Int.natCast_ne_zero.2 h0) _ _ (valueEqZero_7 (u i)) fun ℓ hℓ =>
    primeFactorsIff_2.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, h0⟩)]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [ArithmeticGaussianGeometry.logPadicValInt, padicValInt.of_nat, Nat.factorization_def _ ℓ.2]

theorem valuationSubringIdentity_4 (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (valuationSubringInProof.fin u).SubringLamCondition R)
    (hd : (valuationSubringInProof.fin v').depth R = 0) (hvImpl : R.FilterExpCondition_2 (coeffEqSupport v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.tendstoGtMvPolynomial v y z = (valuationSubringInProof.fin u).depth R * (S.surjectiveIffValuation _).limUnderAtTop y ((S.surjectiveIffValuation (.fin u)).ν ((r : ℝ≥0) • z)) := by
  obtain ⟨w, hw, -, isOpenMemTarget, -⟩ := (S.inlConditionRep z).smul (r : ℝ≥0)
  have lim := S.tendstoGtMvPolynomial_2 hu.2.1 (z := (r : ℝ≥0) • z) (S.inlConditionRep y) hw
  have small : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (fun i => div_le_div_of_nonneg_right (isOpenMemTarget i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.tendstoGtLam_18)
  have depth : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := hd ▸ hvImpl.filterGtLog.1
  have err := (S.tendstoGtLog_30 depth (S.inlConditionRep y).tendstoGtLam_23 (S.inlConditionRep z).tendstoGtLam_23).add
    (S.tendstoGtLog_30 hu.tendstoGtLog (S.inlConditionRep y).tendstoGtLam_23 small)
  simp only [zero_mul, mul_zero, add_zero] at err
  rw [← S.valuationSubringIdentity_32 hu]
  refine subEqZeroAbsNonposIffGt (lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err))
  filter_upwards [S.lamNonneg_5, h0, hu.1] with i hi hv' hi₂
  have hu0 : u i ≠ 0 := fun h => by simp [valuationSubringInProof.u, h] at hi₂
  rw [dist_comm, Real.dist_eq, ← sub_div, ← add_div, abs_div, abs_of_nonneg hi, e, Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (ArithmeticGaussianGeometry.mvPolynomialLog_2 (Int.natCast_ne_zero.2 hv') (Int.natCast_ne_zero.2 hu0) r _ _ _) hi
theorem valueEqZero_252 (v) (y z : S.X) (hd : (valuationSubringInProof.fin v).depth R = 0) (hvImpl : R.FilterExpCondition_2 (coeffEqSupport v)) : S.tendstoGtMvPolynomial v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_29 hvImpl (S.inlConditionRep y) (S.inlConditionRep z)
  rw [hd, zero_mul] at lim
  exact subEqZeroAbsNonposIffGt (squeeze_zero_norm' le lim)
theorem subLeValuationSubring (v) (y z y' z' : S.X) (hvImpl : R.FilterExpCondition_2 (coeffEqSupport v)) : S.tendstoGtMvPolynomial v y z - S.tendstoGtMvPolynomial v y' z' ≤
    (valuationSubringInProof.fin v).depth R * (dist y y' * idealEqLog z + idealEqLog y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_26 hvImpl (S.inlConditionRep y) (S.inlConditionRep z) (S.inlConditionRep y') (S.inlConditionRep z')
  exact le_of_tendsto_of_tendsto ((S.tendstoGtMvPolynomial_2 hvImpl (S.inlConditionRep y) (S.inlConditionRep z)).sub
    (S.tendstoGtMvPolynomial_2 hvImpl (S.inlConditionRep y') (S.inlConditionRep z'))) lim le

private theorem logBound_481 {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i),
    (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

theorem valuationSubringEqOne : (valuationSubringInProof.inf (u₀ R)).SubringLamCondition R ∧ (valuationSubringInProof.inf (u₀ R)).depth R = 1 := by
  have ev := R.tendstoFilter.eventually_ge_atTop 1
  have depth : (valuationSubringInProof.inf (u₀ R)).depth R = 1 := by
    have up : Tendsto (fun i => 1 + 1 / R.J i) (R.U : Filter ℕ) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop R.tendstoFilter (a := 1)).const_add 1
    refine UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_)
    · filter_upwards [ev] with i hi using (one_le_div (by linarith)).2 (logBound_481 hi).2.1
    · filter_upwards [ev] with i hi
      obtain ⟨two, -, le⟩ := logBound_481 hi
      rw [one_add_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_iff_le_exp (by exact_mod_cast two_pos.trans_le two)).2 le) (by linarith)
  refine ⟨⟨ev.mono fun i hi => (logBound_481 hi).1, ⟨2, ev.mono fun i hi => ?_⟩, fun _ _ => depth ▸ one_pos⟩, depth⟩
  rw [valuationSubringInProof.u, coeffEqSupport, Int.cast_natCast, Nat.abs_cast]
  exact (logBound_481 hi).2.2.trans (Real.exp_le_exp.2 (by linarith))

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.FilterExpCondition_2 (coeffEqSupport c))
include hac hc
omit hc in
private theorem oneLeDivLe (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)

private theorem tendstoLeLog : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.logHeightLeFinrank_2 fun i => Real.log (c i / a i))) ∧ 0 ≤ R.logHeightLeFinrank_2 fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧
      Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.tendstoFilter.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i :=
      (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.logHeightLeFinrank_2 fun i => Real.log (c i / a i))) := by
    refine UltrafilterFilterAtTopUniformOnData.tendstoFilter_2 (C := R.logHeightLeFinrank_2 (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.filterGtLog.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩

private theorem tendstoGtLam_13 {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (valuationSubringInProof.inf u).SubringLamCondition R)
    (hξ : R.logHeightLeFinrank_2 (fun i => Real.log (c i / a i)) = ξ * (valuationSubringInProof.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.InlCondition y x.1) (h' : S.InlCondition y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (y i) (ρ i) ∧ BinaryForms.IsIntegerStepWithin (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logBound_16 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valuationSubringInProof.inf u).depth R * (S.surjectiveIffValuation _).limUnderAtTop x ((S.surjectiveIffValuation (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (tendstoLeLog hac hc).1.div hu.tendstoGtLog hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.tendstoGtLam_14 hu (((S.infInProof_3 hu).logBound_16 x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (oneLeDivLe hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.lamBound_22] with i ⟨_, hJImpl⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    rfl

theorem tendstoGtLam_15 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.InlCondition y x.1) (h' : S.InlCondition y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (y i) (ρ i) ∧ BinaryForms.IsIntegerStepWithin (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logBound_16 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.infLog a c x z)) := by
  have lim := S.tendstoGtLam_13 hac hc (ξ := (R.logHeightLeFinrank_2 fun i => Real.log (c i / a i)).toNNReal) valuationSubringEqOne.1
    (by rw [valuationSubringEqOne.2, mul_one, Real.coe_toNNReal _ (tendstoLeLog hac hc).2]) h h' hρ
  rwa [valuationSubringEqOne.2, one_mul] at lim
theorem valuationSubringIdentity_3 (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (valuationSubringInProof.inf u).SubringLamCondition R)
    (hξ : R.logHeightLeFinrank_2 (fun i => Real.log (c i / a i)) = ξ * (valuationSubringInProof.inf u).depth R) :
    S.infLog a c y z = (valuationSubringInProof.inf u).depth R * (S.surjectiveIffValuation _).limUnderAtTop y ((S.surjectiveIffValuation (.inf u)).ν (ξ • z)) := by
  refine tendsto_nhds_unique ((S.bGt valuationSubringEqOne.1).tendstoGtAtTop_24 _ y z)
    ((((S.bGt hu).tendstoGtAtTop_24 ξ y z).const_mul _).congr fun A => ?_)
  obtain ⟨w, hw, -, int⟩ := inlConditionEqSupportMonomial_2 (mulMembership_8 A y) (Nat.le_ceil _)
  obtain ⟨w', hw', -, isIntegralIff⟩ := inlConditionEqSupportMonomial_2 (mulMembership_8 A z) (Nat.le_ceil _)
  have hρ := Eventually.of_forall (f := (R.U : Filter ℕ)) fun i =>
    And.intro (int i) (And.intro (isIntegralIff i) (And.intro (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le
      (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le))
  exact tendsto_nhds_unique (S.tendstoGtLam_13 hac hc hu hξ hw hw' hρ) (S.tendstoGtLam_15 hac hc hw hw' hρ)
end IndepCondition

end ArithmeticProofFramework.Ultralimits

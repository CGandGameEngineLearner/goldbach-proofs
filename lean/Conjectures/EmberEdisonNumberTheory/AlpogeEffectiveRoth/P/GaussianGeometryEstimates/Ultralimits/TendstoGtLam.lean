module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Isomorphic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ExistsIdealMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.PrimesMassTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {k : ℕ} {x z : S.X} {u h w : S.TorCondition} {δ μ : ℕ × Nat.Primes → ℝ} {tendstoGtCoeff m : ℝ}

private theorem powLeMatrix_23 (hk : 0 < k) (hx : S.KillingFormToSubmoduleCondition x u) (hz : S.KillingFormToSubmoduleCondition z w)
    (isOpenMemTarget : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RadialMetricAction.radius (h p) ≤ k * RadialMetricAction.radius (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.filterPrimes, k * RadialMetricAction.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RadialMetricAction.conePairing (h p) (w p)) :
    k * idealEqLog z ^ 2 - (m + ε) - k * tendstoGtCoeff * idealEqLog z ≤ matrixInProof x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * (m + ε) / k) := by
  have powNeZero : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 ∧
      k * RadialMetricAction.radius (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * RadialMetricAction.radius (w p) ≤ RadialMetricAction.conePairing (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [isOpenMemTarget, norm, c2, R.tendstoFilterPrimes.eventually (TransIsBigOCeilLtAddOneTheory.lamBound_3 S)] with p isOpenMemTarget norm c2 one
    exact ⟨by linarith, powLeMatrix_10 hk norm rfl (by rwa [← sub_sub]) isOpenMemTarget⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.tendstoGtLam.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.tendstoGtLam)) (hx.tendstoGtLim hz) (powNeZero.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendstoGtDist hz) bound (powNeZero.mono fun p ⟨pos, _, completionIdentity⟩ => ?_)
    refine (div_le_div_of_nonneg_right completionIdentity pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k =
        2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]

theorem comapSubmoduleIdentity_7 (hk : 0 < k) (hx : S.KillingFormToSubmoduleCondition x u) (hz : S.KillingFormToSubmoduleCondition z w) (isOpenMemTarget : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RadialMetricAction.radius (h p) ≤ k * RadialMetricAction.radius (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.filterPrimes,
      k * RadialMetricAction.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RadialMetricAction.conePairing (h p) (w p)) :
    k * idealEqLog z ^ 2 - m - k * tendstoGtCoeff * idealEqLog z ≤ matrixInProof x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * m / k) := by
  have all := fun ε hε => powLeMatrix_23 hk hx hz isOpenMemTarget hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (tendstoGtCoeff + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)

theorem tendstoGtLam_4 (S : IndepCondition R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => eNNRealLeMetric R.n (S.mvPolynomialIff p.1) a / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (eNNRealLeMetric R.n S.κ a)) := by
  simp only [eNNRealLeMetric, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul _

end ArithmeticProofFramework.Ultralimits.PrimesMassTheory

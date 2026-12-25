module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.PowLeDist
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.PrimesMassTheory
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties}
  (E : ∀ p : ℕ × Nat.Primes, σ → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)

abbrev updateZMod_2 (u : ℤ) : S.TorCondition := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
abbrev updateZMod (s₁ s₂ : uniformOnInProof) : S.TorCondition := fun p =>
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : uniformOnInProof}

theorem updateGt_5 (hE : R.FilterPrimesPrimesCondition Z E) (hNeInProof : α ≠ γ) (u : ℤ) :
    R.FilterPrimesPrimesCondition (Function.update Z α (Z α + (fun _ => u : uniformOnInProof) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.mvPolynomialDvdAeval hNeInProof (β := 1) (χ := fun _ => u) (UltrafilterFilterAtTopUniformOnData.cGt 1) (.of_forall fun _ => one_ne_zero)

theorem distBound_135 (hN : Function.Injective N) (u u' : Fin k → S.TorCondition) (s₁ s₂ : uniformOnInProof) : ∀ᶠ p in R.filterPrimes,
    dist (powLeDist N u s₁ s₂ p) (powLeDist N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      RadialMetricAction.radius (powLeDist N u s₁ s₂ p) ≤ ∑ v, RadialMetricAction.radius (u v p) :=
  (injectiveGtZMod_2 R hN).mono fun p hp =>
    distBound_22 (S.A.res p.2).mass p.2 (injectiveGtZMod.comp hp) (fun v => u v p) (fun v => u' v p) (onePointAlgebraicClosure (valuationIdentity_5 s₁ s₂ p))

theorem univBound_2 (hE : R.FilterPrimesPrimesCondition Z E) (hNeInProof : α ≠ γ) (hN : Function.Injective N) (h₂ : R.FilterExpCondition_2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.filterPrimes,
    RadialMetricAction.radius (powLeDist N (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂ p) ≤ k * RadialMetricAction.radius (updateZMod S E α γ w s₁ s₂ p) := by
  filter_upwards [distBound_135 S hN (fun v => updateZMod_2 S E α γ w (N v)) 0 s₁ s₂, S.lamInProof_3,
    eventually_all.2 fun v => (updateGt_5 hE hNeInProof (N v)).1, (hE.mvPolynomialDvdAeval hNeInProof (χ := s₁) h₂ unit).1] with p evalBoundInProof zeta node point
  refine evalBoundInProof.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => sqEqSqValueNonnegEq_2 zeta (node v) point w, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

theorem updateZModBound (hn : 0 < R.n) (hE : R.FilterPrimesPrimesCondition Z E) (hNeInProof : α ≠ γ) (hN : Function.Injective N)
    (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.FilterExpCondition_2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.filterPrimes,
    k * RadialMetricAction.radius (updateZMod S E α γ w s₁ s₂ p) ^ 2 -
        (eNNRealLeMetric R.n (S.mvPolynomialIff p.1) (fun j => w (α, j)) - eNNRealLeMetric R.n (S.mvPolynomialIff p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤
      RadialMetricAction.conePairing (powLeDist N (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂ p) (updateZMod S E α γ w s₁ s₂ p) := by
  filter_upwards [S.rangeInProof_3 α γ w k ε hNeInProof hw hε, S.lamInProof_3, hE.1, (hE.mvPolynomialDvdAeval hNeInProof (χ := s₁) h₂ unit).1,
    injectiveGtZMod_2 R hN, zModNeZero_3 h₂ unit, R.filterPrimes_2 s₂ h₂ unit] with p c2 zeta valuationIdentity_2 point inj ne oneDivisibility
  have isUnit : IsUnit (s₂ p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 oneDivisibility).pow_left
  have bound := c2 (E p) (fun v => N v) (s₂ p.1) (s₁ p.1) (valuationIdentity_5 s₁ s₂ p) valuationIdentity_2
    (by simpa only [zModIdentity_37 hn] using inj) isUnit
    (by rw [zModIdentity_37 hn, zModIdentity_37 hn, div_mul_cancel₀ _ ne])
  simp only [zModIdentity_37 hn] at bound
  rwa [sqEqSqValueNonnegEq_2 zeta point valuationIdentity_2 w]

end ArithmeticProofFramework.Ultralimits.PrimesMassTheory

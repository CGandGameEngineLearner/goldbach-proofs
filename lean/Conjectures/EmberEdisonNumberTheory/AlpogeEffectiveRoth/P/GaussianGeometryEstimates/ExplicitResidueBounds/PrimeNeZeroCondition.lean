import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.Polynomial

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.TranslationMassTheory

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ExplicitBounds.SubalgebraDifferentiableOnCondition

private theorem updateGt_4 {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) {α γ : σ}
    (hNeInProof : α ≠ γ) {b : ZMod (p ^ n)} (hb : IsUnit b) (c : ZMod (p ^ n)) :
    IsUniformLocal fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  convert hE.comp (ResidueGeometry.cardEqFintypeCardCardSubtype (IndexOfDiscreteTheory.polynomialInProof_8 α γ b c)
    (IndexOfDiscreteTheory.surjectivePolynomial hNeInProof hb c)) using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [IndexOfDiscreteTheory.polynomialInProof_8]
  · simp [IndexOfDiscreteTheory.polynomialInProof_8, hδ]

def PrimeNeZeroCondition_83 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (κ κ₁ : ℝ)
      (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → MixedSampleSpace → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    SubmoduleZModSmulOnePointData ζ κ κ₁ l → ArithmeticCondition_5 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → IsUniformLocal (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v)
        (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (evalIdentity_7 (K := AlgebraicClosure (ZMod p)) p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u
        (onePointAlgebraicClosure ((s₁ : ZMod p) / s₂))) ≤ b →
    let EsImpl := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := radius (ζ E a)
    let δ := k * e₀ + b
    let μ := eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ conePairing x (ζ EsImpl a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ EsImpl a) ≤ δ / k + √(2 * μ / k) ∧
      radius x ≤ k * r + δ

theorem dsimpZMod_2 : PrimeNeZeroCondition_83 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn hNeInProof hk hE hN hs₂ hu hx
  dsimp only
  have hZModDistinct_10 : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hunit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => (N v : ZMod (p ^ n))) (s₂ : ZMod (p ^ n)) (s₁ : ZMod (p ^ n))
    ((s₁ : ZMod p) / s₂) hE (by simpa only [PrimesMassTheory.zModIdentity_37 hn] using hN) hunit
    (by rw [PrimesMassTheory.zModIdentity_37 hn, PrimesMassTheory.zModIdentity_37 hn, div_mul_cancel₀ _ hZModDistinct_10])
  simp only [PrimesMassTheory.zModIdentity_37 hn] at bound
  have hSizeNonneg : ∀ v, IsUniformLocal fun ω δ =>
      Function.update E α (fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using updateGt_4 hE hNeInProof isUnit_one (N v : ZMod (p ^ n))
  have sqrtLog_7 := PrimesMassTheory.sqEqSqValueNonnegEq_2 hζ (updateGt_4 hE hNeInProof hunit (s₁ : ZMod (p ^ n))) hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a
  set s := onePointAlgebraicClosure ((s₁ : ZMod p) / (s₂ : ZMod p))
  set h := evalIdentity_7 (K := AlgebraicClosure (ZMod p)) p (fun v => onePointAlgebraicClosure (N v : ZMod p)) z s
  have hinj : Function.Injective fun v => onePointAlgebraicClosure (N v : ZMod p) :=
    PrimesMassTheory.injectiveGtZMod.comp hN
  have hMulEqDistBound : radius h ≤ k * radius (ζ E a) := (distBound_22 W.mass p hinj z z s).2.trans_eq <| by
    simp [z, PrimesMassTheory.sqEqSqValueNonnegEq_2 hζ (hSizeNonneg _) hE a]
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  have valuationAlgebraMap_5 : dist x h ≤ k * e₀ + b := by
    linarith [(distBound_22 W.mass p hinj u z s).1,
      dist_triangle x (evalIdentity_7 (K := AlgebraicClosure (ZMod p)) p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u s) h]
  have hip : k * radius (ζ E a) ^ 2 - (eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e)
      ≤ conePairing h (ζ (Function.update E α fun ω =>
        (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω) a) := by
    linarith
  have hPolynomialMembership := PrimesMassTheory.powLeMatrix_10 hk hMulEqDistBound sqrtLog_7 hip valuationAlgebraMap_5
  refine ⟨hPolynomialMembership.1, hPolynomialMembership.2, ?_⟩
  have hx₀ : radius x = dist x 0 := rfl
  have hh₀ : radius h = dist h 0 := rfl
  linarith [dist_triangle x h 0]

end ExplicitBounds.TranslationMassTheory

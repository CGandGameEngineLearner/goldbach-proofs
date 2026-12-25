module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.IndepCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.DistLePow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.ExpMemC
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.FilterIdentity

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.SideWindowsTheory
open Ultralimits RadialMetricAction

theorem matrixEqRange (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : Ultralimits.eNNRealLeMetric n κ a = Ultralimits.eNNRealLeMetric n 1 a * κ := by
  simp only [Ultralimits.eNNRealLeMetric, Finset.sum_mul, mul_one]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem zetaEqMul {ζ : BotStepLinesCases W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : σ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    radius (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * cardEqT σ n 1 x y * a y) * κ := by
  rw [← matrixEqPow, h.gram E a a hE]
  simp only [Finset.sum_mul, IsBigOReflAsymptoticsTheory.ofApplyEqRange σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem addGt_67 {ζ ζ' : BotStepLinesCases W n} {κ κ' e δ r : ℝ} {α γ : σ} (hNeInProof : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (isOpenMemTarget : ∀ E : σ → MixedSampleSpace → ZMod (p ^ n), (IsUniformLocal fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → MixedSampleSpace → ZMod (p ^ n), (IsUniformLocal fun ω α => E α ω) → radius (ζ E a) ≤ r)
    (h : ArithmeticCondition_5 ζ κ α γ a k e) :
    ArithmeticCondition_5 ζ' κ' α γ a k (e + (Ultralimits.eNNRealLeMetric n 1 (fun j => a (α, j)) - Ultralimits.eNNRealLeMetric n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, IsUniformLocal fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using CombToNNRealTheory.updateGt hE hNeInProof isUnit_one (N v)
  have test := CombToNNRealTheory.updateGt hE hNeInProof hβ χ
  have inj : Function.Injective fun v => onePointAlgebraicClosure (zMod_32 (N v)) := CombToNNRealTheory.injectiveGtZMod.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (isOpenMemTarget E hE)
  have hr : 0 ≤ r := (valueNonneg _).trans (size E hE)
  have logGt_2 : ∀ E : σ → MixedSampleSpace → ZMod (p ^ n), (IsUniformLocal fun ω α => E α ω) → radius (ζ' E a) ≤ radius (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [isOpenMemTarget E hE, show dist (ζ E a) 0 = radius (ζ E a) from rfl])
  obtain ⟨evalBoundInProof, bound⟩ := distBound_22 W.mass p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (onePointAlgebraicClosure s)
  have hEvalBoundIdentity := evalBoundInProof.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (isOpenMemTarget _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hEvalBoundIdentity bound'
  set h := evalIdentity_7 p (fun v => onePointAlgebraicClosure (zMod_32 (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (onePointAlgebraicClosure s)
  set h' := evalIdentity_7 p (fun v => onePointAlgebraicClosure (zMod_32 (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (onePointAlgebraicClosure s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : conePairing h w - conePairing h w' ≤ k * r * δ := (matrixLeDist h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ isOpenMemTarget _ test) dist_nonneg (by positivity))
  have second : conePairing w' h - conePairing w' h' ≤ (r + δ) * (k * δ) := (matrixLeDist w' h h').trans
    (mul_le_mul ((logGt_2 _ test).trans (by linarith [size _ test])) hEvalBoundIdentity dist_nonneg (by positivity))
  have square : radius (ζ' E a) ^ 2 ≤ radius (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (valueNonneg _) (logGt_2 E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [matrixIdentity w' h, matrixIdentity w' h'] at second
  rw [matrixEqRange n κ, matrixEqRange n κ] at main
  rw [matrixEqRange n κ', matrixEqRange n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime

variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) {ζ : ∀ p : ℕ × Nat.Primes, BotStepLinesCases (p := p.2) (S.A.res p.2) R.n}

abbrev resFilterPrimes (ζ : ∀ p : ℕ × Nat.Primes, BotStepLinesCases (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), IsUniformLocal (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem lamBound_41 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.filterPrimes,
    ∀ E : σ → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n), (IsUniformLocal fun ω α => E α ω) → radius (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul g).eventually_le_const (lt_add_one _), S.lamInProof_3,
    IsBigOReflAsymptoticsTheory.lamStrictBound (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← zetaEqMul hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

variable {S}

theorem filterPrimesLam {mvPolynomialIff : ℕ → ℝ} (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (isOpenMemTarget : resFilterPrimes S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (hNeInProof : α ≠ γ) (ha : SubMembershipCondition (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.filterPrimes, ArithmeticCondition_5 (ζ p) (mvPolynomialIff p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := lamBound_41 S a
  set t := ∑ q, (a q : ℝ)
  set m := Ultralimits.eNNRealLeMetric R.n 1 (fun j => a (α, j)) - Ultralimits.eNNRealLeMetric R.n 1 fun j => a (γ, j)
  have analyticAtEqEval : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const analyticAtEqEval).and self_mem_nhdsWithin).exists
  have logInProof := ((S.hTendstoGtLam.sub lim).const_mul m).comp R.tendstoFilterPrimes
  rw [sub_self, mul_zero] at logInProof
  filter_upwards [S.rangeInProof_3 α γ a k _ hNeInProof ha analyticAtEqEval, isOpenMemTarget x hx, size, logInProof.eventually_le_const analyticAtEqEval, IsBigOReflAsymptoticsTheory.lamStrictBound (S := S)]
    with p toLexIdentity isOpenMemTarget size logInProof pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (addGt_67 hNeInProof (fun E => isOpenMemTarget E a) size toLexIdentity E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at logInProof
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]

theorem distEqFilterPrimes_2 (isOpenMemTarget : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, IsUniformLocal fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [isOpenMemTarget ε hε, hE] with p isOpenMemTarget hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (isOpenMemTarget (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp

theorem distEqFilterPrimes (isOpenMemTarget : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, IsUniformLocal fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (distEqFilterPrimes_2 isOpenMemTarget hE j))

end ArithmeticProofFramework.PrimePowerModules.SideWindowsTheory

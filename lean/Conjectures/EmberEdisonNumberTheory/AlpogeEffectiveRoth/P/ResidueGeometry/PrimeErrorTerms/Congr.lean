module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.LamSubmoduleCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.LeCeilPrimes
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.Count
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.CardBound

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.SideWindowsTheory
open Ultralimits Ultralimits.BoundedDegreeCondition ResidueGeometry

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (existsCongr : η < 1 / 4)
include hη existsCongr

theorem expBound_2 : windowMass η ≤ η := by linarith [Real.add_one_le_exp (windowMass η), CombToNNRealTheory.expLeAdd_2 hη existsCongr]

theorem mulLeSub_2 (hx : 0 < x) : lo η x * windowMass η ≤ hiEnd η x - lo η x := by
  have pos : 0 < 1 - η / 4 := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + η / 2) pos)
  refine (mul_le_mul_of_nonneg_left log (CombToNNRealTheory.valuePos_9 existsCongr hx).le).trans_eq ?_
  rw [lo, hiEnd, mul_sub, mul_assoc, mul_div_cancel₀ _ pos.ne', mul_one]

theorem lamBound_5 (hx : 0 < x) : hiEnd η x ≤ (1 + η) * lo η x := by
  rw [lo, hiEnd, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hx.le

theorem sumBound_56 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * windowMass η ≤ zetaInProof_2 η Λ ∧ zetaInProof_2 η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * windowMass η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => mulLeSub_2 hη existsCongr (hΛ l hl),
    Finset.sum_le_sum fun l hl => (CombToNNRealTheory.subLeAdd_4 hη existsCongr (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem sumBound_18 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * windowMass η ≤ zetaInProof η Λ ∧ zetaInProof η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * windowMass η := by
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun l hl => ?_, Finset.sum_le_sum fun l hl => ?_⟩
  all_goals
    have pos := CombToNNRealTheory.valuePos_9 existsCongr (hΛ l hl)
    have le := CombToNNRealTheory.mulLeMulOfNonnegLeftLe hη (hΛ l hl)
    rw [show (hiEnd η l ^ 2 - lo η l ^ 2) / 2 = (hiEnd η l + lo η l) / 2 * (hiEnd η l - lo η l) by ring]
  · rw [sq, mul_assoc]
    exact mul_le_mul (by linarith) (mulLeSub_2 hη existsCongr (hΛ l hl)) (mul_nonneg pos.le (CombToNNRealTheory.valueNonneg_31 hη existsCongr))
      (by linarith)
  · refine (mul_le_mul (show _ ≤ (1 + η) * lo η l by linarith [lamBound_5 hη existsCongr (hΛ l hl)])
      (CombToNNRealTheory.subLeAdd_4 hη existsCongr (hΛ l hl)) (by linarith) (by positivity)).trans_eq (by ring)
end Windows

theorem tendstoGtAtTop_36 {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ)) (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + subringMembership J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have above := ((tendstoSubringMembership.const_add 1).pow m).mul lim
  rw [add_zero, one_pow, one_mul] at above
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim above (h.mono fun J hJImpl => ?_) (h.mono fun J hJImpl => ?_)
  · exact div_le_div_of_nonneg_right hJImpl.1 (hl J)
  · exact (div_le_div_of_nonneg_right hJImpl.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (existsCongr : η < 1 / 4)
include h0 h1 hη existsCongr

theorem nonemptyIffNeEmptyEmpty (hL : 0 < L) (small : 3 * η < 1 - θ) : (cardFactorialLinearIndependent θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro empty
  have sum := sumLeMul_4 h0 h1 hη existsCongr hL
  rw [empty, Finset.sum_empty, zero_sub, abs_neg] at sum
  exact absurd ((le_abs_self _).trans sum) (not_le.2 (mul_lt_mul_of_pos_right small hL))

theorem lowIooSubsetIooSubset (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) : ∀ l ∈ cardFactorialLinearIndependent θ η L, window η l ⊆ windowRange p := by
  intro l hl
  obtain ⟨low, high⟩ := memImagePosMem h0 h1 hη existsCongr (by linarith) l hl
  refine Set.Ioo_subset_Ioo ?_ (by linarith)
  rw [lo]
  nlinarith

theorem cardBound_21 : (cardFactorialLinearIndependent θ η L).card * windowMass η ≤ 2 :=
  (mul_le_mul (cardBound_16 h0 h1 hη existsCongr) (expBound_2 hη existsCongr) (CombToNNRealTheory.valueNonneg_31 hη existsCongr) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hη.ne')
end Side

structure PrimeNeZeroLamSideData {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0)
    (ζ' ζ : BotStepLinesCases W n) : Prop where
  lamInProof_3 : SubmoduleZModSmulOnePointData ζ' (zetaInProof η Λ) (zetaInProof_2 η Λ) lam
  exact : ValuationSubringMvPolynomial ζ' (zetaInProof η Λ)
  isOpenMemTarget : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    IsUniformLocal (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem PrimeNeZeroLamSideData.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {lam : ℝ≥0}
    {ζ' ζ finiteIndexInProof ξ : BotStepLinesCases W n} (h : PrimeNeZeroLamSideData η Λ lam ζ' ζ) (e' : @finiteIndexInProof = @ζ') (e : @ξ = @ζ) : PrimeNeZeroLamSideData η Λ lam finiteIndexInProof ξ := by
  subst e' e
  exact h

theorem existsLam {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    {𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ} (h : LamSubmoduleCondition 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, window η l ⊆ windowRange p)
    (card : Λ.card * windowMass η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) : ∃ ζ', PrimeNeZeroLamSideData η Λ lam ζ' (tendstoGtElimDistinct 𝒥) := by
  obtain ⟨ζ', lamInProof_3, exact, isOpenMemTarget⟩ := h ne sub lam hl
  refine ⟨ζ', lamInProof_3, exact, fun E a hE => le_of_sq_le_sq ((isOpenMemTarget E a hE).trans ?_) (by positivity)⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

theorem primesRes_3 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} (hB : resAtTop d fun p _ _ _ 𝒥 => LamSubmoduleCondition (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n), 3 ≤ b ∧
      (∀ᶠ J in atTop, PrimesResLargeErrData d b C J (Λ J) (ζ J) ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrimeNeZeroLamSideData (subringMembership J) (Λ J) (leCeilPrimes b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => zilberPinkHeightsIdentity J (Λ J) / (leCeilPrimes b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => subringMembership_3 J (Λ J) / leCeilPrimes b J) atTop (𝓝 (1 - θ)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨C, hC⟩ := hb₀ (max b₀ 3) (le_max_left _ _)
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  set Λ : ℝ → Finset ℝ := fun J => cardFactorialLinearIndependent θ (subringMembership J) (Real.log J ^ b)
  have largeImpl := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have small : ∀ᶠ J in atTop, 3 * subringMembership J < 1 - θ :=
    (tendstoSubringMembership.const_mul 3).eventually_lt_const (by linarith)
  have logInProof_11 : ∀ᶠ J in atTop, ∃ ζ : (∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n, PrimesResLargeErrData d b C J (Λ J) ζ.1 ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrimeNeZeroLamSideData (subringMembership J) (Λ J) (leCeilPrimes b J) (ζ.2 P) (ζ.1 P) := by
    filter_upwards [hC, largeImpl, small, logLePow_6 b one_pos, eventually_ge_atTop 2]
      with J matrixNeZero ht small range hJImpl
    obtain ⟨hη, existsCongr⟩ := valueNonneg_19 ht
    have hL : 0 < Real.log J ^ b := by positivity
    have mem := memImagePosMem h0 h1 hη existsCongr hL
    have pos : ∀ l ∈ Λ J, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
    obtain ⟨𝒥, hKN, lifts⟩ := matrixNeZero (Λ J) (fun l hl => ⟨(mem l hl).1,
      le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (hlMemImageMem h0 hη existsCongr hL)
    have low : 27 ≤ Real.log J ^ b :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
    have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
      rw [Real.rpow_one] at range
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
    choose ζ' comapSubmodule_3 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
      existsLam (hKN P h.1 h.2).2 hη.le (nonemptyIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
        (lowIooSubsetIooSubset h0 h1 hη existsCongr low (high.trans h.1)) (cardBound_21 h0 h1 hη existsCongr) (lam := leCeilPrimes b J)
        fun l hl => (mem l hl).2.trans logBound_17
    refine ⟨(fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then tendstoGtElimDistinct (𝒥 P h.1 h.2) else fun _ _ => 0,
      fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0),
      ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (cardBound_16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥,
        fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
    · rw [subringMembership, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · refine (comapSubmodule_3 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  have : ∀ _ : ℝ, Nonempty ((∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n) := fun _ => ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩
  obtain ⟨ζ, hζ⟩ := logInProof_11.choice
  refine ⟨b, C, Λ, fun J => (ζ J).1, fun J => (ζ J).2, hb, hζ,
    tendstoGtAtTop_51 (by omega) 2 (largeImpl.mono fun J ht => ?_), ?_⟩
  · exact rangeBoundSqNonneg h0 h1 (valueNonneg_19 ht).1 (valueNonneg_19 ht).2 (by positivity)
  · simpa only [pow_one] using tendstoGtAtTop_51 (b := b) (by omega) 1 (f := fun J => subringMembership_3 J (Λ J))
      (largeImpl.mono fun J ht => by
        simpa only [pow_one] using sumLeMul_4 h0 h1 (valueNonneg_19 ht).1 (valueNonneg_19 ht).2 (by positivity))

end ArithmeticProofFramework.PrimePowerModules.SideWindowsTheory

import Conjectures.Goldbach.SurplusAffineHingeMove.HHarmonic
import Conjectures.Goldbach.SurplusAffineHingeMove.HInv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- The wPrime factors and estimates for their two prime sums are adapted from
   Conjectures.Goldbach.AlpogeAquilaIntegratedHingeHighRankTail and its Defs.
   The new bound is for any nonnegative finite measure satisfying EulerCap.
   No rank cutoff, additive shift or von Mangoldt weight is assumed here. -/
namespace NianAffineMove
noncomputable section
open Finset Filter
def SinInput : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ), 2 ≤ N → 1 ≤ m →
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ N).filter Nat.Prime,
        4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / (p : ℝ) ≤
        (2 + 1 / 50 : ℝ) * Real.log (m : ℝ) + C

lemma sinProd_nonneg (N m n : ℕ) : 0 ≤ sinProd N m n := by
  unfold sinProd
  exact Finset.prod_nonneg fun p _ => by positivity

lemma dyadicBlock_nonneg (N j n : ℕ) : 0 ≤ dyadicBlock N j n := by
  unfold dyadicBlock
  exact Finset.sum_nonneg fun m _ => div_nonneg (sinProd_nonneg N m n) (by positivity)

lemma sinProd_le_four_pow (N m n : ℕ) : sinProd N m n ≤ (4 : ℝ) ^ n.primeFactors.card := by
  unfold sinProd
  induction n.primeFactors using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ' (4 : ℝ) s.card]
    have h2 : 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 ≤ 4 := by
      have hs := Real.sin_sq_le_one (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))
      linarith
    have h3 : 0 ≤ ∏ q ∈ s, 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (q : ℝ) / Real.log (N : ℝ))) ^ 2 :=
      Finset.prod_nonneg fun q _ => by positivity
    exact mul_le_mul h2 ih h3 (by norm_num)

private lemma primeFactorsList_length_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 1 := by simpa using hcop
    subst hb
    simp
  · by_cases hb : b = 0
    · subst hb
      have ha1 : a = 1 := by simpa using hcop
      subst ha1
      simp
    · rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private lemma primeFactorsList_length_prime_pow {p e : ℕ} (hp : Nat.Prime p) :
    (p ^ e).primeFactorsList.length = e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, (Nat.perm_primeFactorsList_mul (pow_ne_zero e hp.ne_zero) hp.ne_zero).length_eq,
      List.length_append, ih, Nat.primeFactorsList_prime hp]
    simp

private noncomputable def wPrime (N T p : ℕ) : ℝ :=
  if (p : ℝ) ≤ (N : ℝ) ^ (1 / (T : ℝ)) then
    4 * Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)
  else
    7 / 5

private lemma wPrime_of_le {N T p : ℕ} (hle : (p : ℝ) ≤ (N : ℝ) ^ (1 / (T : ℝ))) :
    wPrime N T p = 4 * Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) := by
  unfold wPrime
  split_ifs
  rfl

private lemma wPrime_of_not_le {N T p : ℕ} (hgt : ¬ ((p : ℝ) ≤ (N : ℝ) ^ (1 / (T : ℝ)))) :
    wPrime N T p = 7 / 5 := by
  unfold wPrime
  split_ifs
  rfl

private lemma wPrime_pos {N T p : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T) (hp : Nat.Prime p) :
    0 < wPrime N T p := by
  unfold wPrime
  split_ifs
  · have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · norm_num

private lemma wPrime_le_16 {N T p : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T) (hp : Nat.Prime p) :
    wPrime N T p ≤ 16 := by
  unfold wPrime
  split_ifs with hle
  · have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hlogp : Real.log (p : ℝ) ≤ (1 / (T : ℝ)) * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log hppos hle
      rwa [Real.log_rpow (by exact_mod_cast (by omega : 0 < N) : (0 : ℝ) < (N : ℝ))] at h1
    have hfrac : (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) ≤ 1 := by
      rw [div_le_one hlogN]
      have hmul := mul_le_mul_of_nonneg_left hlogp hTpos.le
      have hsimp : (T : ℝ) * (1 / (T : ℝ) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
        field_simp
      linarith
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h4pi : 4 * Real.pi * ((T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)) ≤ 4 * Real.pi * 1 :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    linarith [show 4 * Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) =
      4 * Real.pi * ((T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)) by ring]
  · norm_num

private noncomputable def wWeight (N T n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, wPrime N T p

private lemma wWeight_pos {N T n : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T) :
    0 < wWeight N T n := by
  unfold wWeight
  exact Finset.prod_pos fun p hp => wPrime_pos hN hT (Nat.prime_of_mem_primeFactors hp)


private lemma dyadic_first (C_inv : ℝ)
    (hInv : ∀ (N T : ℕ), 2 ≤ N → 1 ≤ T →
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (T : ℝ))⌋₊ N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (T : ℝ) + C_inv)

    {N j : ℕ} (hN : 4 ≤ N) (A : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (K : ℝ) (hK : 0 < K) (hE : EulerCap N A a K) :
    let T := 2^j
    ∑ n ∈ A, a n * wWeight N T n ≤
      K * Real.exp (28 + (357 / 250 : ℝ) * C_inv) * (T : ℝ) ^ (357 / 250 : ℝ) := by
  classical
  intro T
  have hT1 : 1 ≤ T := Nat.one_le_pow j 2 (by omega)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let g1 : ℕ → ℝ := fun n => ((51 / 50 : ℝ) ^ n.primeFactorsList.length) * wWeight N T n
  have hg1_one : g1 1 = 1 := by simp [g1, wWeight]
  have hg1_mul : ∀ a b : ℕ, Nat.Coprime a b → g1 (a * b) = g1 a * g1 b := by
    intro a b hcop
    dsimp only [g1, wWeight]
    rw [primeFactorsList_length_mul_of_coprime hcop, pow_add,
      prod_primeFactors_mul_of_coprime _ hcop]
    ring
  have hg1_pe : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      0 ≤ g1 (p ^ e) ∧ g1 (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e) := by
    intro p e hp he
    dsimp only [g1, wWeight]
    rw [primeFactorsList_length_prime_pow hp, primeFactors_prime_pow hp he, Finset.prod_singleton]
    have hwpos := wPrime_pos (N := N) (T := T) (by omega) hT1 hp
    have hwle := wPrime_le_16 (N := N) (T := T) (by omega) hT1 hp
    exact ⟨mul_nonneg (by positivity) hwpos.le, by nlinarith [show (0 : ℝ) ≤ (51 / 50 : ℝ) ^ e by positivity]⟩

  have hF1_step : (∑ n ∈ A, a n * wWeight N T n) ≤ ∑ n ∈ A, a n * g1 n := by
    refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (ha n)
    exact le_mul_of_one_le_left (wWeight_pos (by omega) hT1).le (one_le_pow₀ (by norm_num))
  set X_T : ℝ := (N : ℝ) ^ (1 / (T : ℝ))
  have hXT_ge1 : 1 ≤ X_T := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by positivity)
  have hXT_leN : X_T ≤ (N : ℝ) := by
    have h1 : 1 / (T : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hT1) hTpos.le
    calc X_T = (N : ℝ) ^ (1 / (T : ℝ)) := rfl
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) h1
      _ = (N : ℝ) := Real.rpow_one _
  have hflXT_leN : ⌊X_T⌋₊ ≤ N := by
    have h := Nat.floor_le_floor hXT_leN
    simpa [Nat.floor_natCast] using h
  have hg1_psum : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g1 p / (p : ℝ) ≤
      (357 / 250 : ℝ) * Real.log (T : ℝ) + (28 + (357 / 250 : ℝ) * C_inv) := by
    rw [split_primes_at N X_T hflXT_leN]
    have hlow : ∑ p ∈ (Finset.Icc 1 ⌊X_T⌋₊).filter Nat.Prime, g1 p / (p : ℝ) ≤ 28 := by
      have h1 : ∑ p ∈ (Finset.Icc 1 ⌊X_T⌋₊).filter Nat.Prime, g1 p / (p : ℝ) =
          ((51 / 50 : ℝ) * 4 * Real.pi * (T : ℝ) / Real.log (N : ℝ)) *
            ∑ p ∈ (Finset.Icc 1 ⌊X_T⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hple : (p : ℝ) ≤ X_T :=
          (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        have hgp : g1 p = (51 / 50 : ℝ) * wPrime N T p := by
          dsimp only [g1, wWeight]
          rw [Nat.primeFactorsList_prime hpr, hpr.primeFactors]
          simp
        rw [hgp, wPrime_of_le hple]
        ring
      rw [h1]
      have h2 := sum_log_div_prime_le_real X_T hXT_ge1
      have hlogXT : Real.log X_T = Real.log (N : ℝ) / (T : ℝ) := by
        dsimp only [X_T]
        rw [Real.log_rpow (by exact_mod_cast (by omega : 0 < N))]
        ring
      rw [hlogXT] at h2
      have h3 := mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ (51 / 50 : ℝ) * 4 * Real.pi * (T : ℝ) / Real.log (N : ℝ))
      have hsimp : (51 / 50 : ℝ) * 4 * Real.pi * (T : ℝ) / Real.log (N : ℝ) *
          (2 * (Real.log (N : ℝ) / (T : ℝ))) = (51 / 50 : ℝ) * 8 * Real.pi := by
        field_simp
        ring
      rw [hsimp] at h3
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      linarith
    have hhigh : ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime, g1 p / (p : ℝ) ≤
        (357 / 250 : ℝ) * (Real.log (T : ℝ) + C_inv) := by
      have h1 : ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime, g1 p / (p : ℝ) =
          (357 / 250 : ℝ) * ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hpgt : ¬ ((p : ℝ) ≤ X_T) := by
          intro hle
          have hfl := Nat.le_floor hle
          have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          omega
        have hgp : g1 p = (51 / 50 : ℝ) * wPrime N T p := by
          dsimp only [g1, wWeight]
          rw [Nat.primeFactorsList_prime hpr, hpr.primeFactors]
          simp
        rw [hgp, wPrime_of_not_le hpgt]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hInv N T (by omega) hT1) (by norm_num)
    linarith

  have hS1 := hE g1 ⟨hg1_one,hg1_mul,hg1_pe⟩
  have hexp : Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g1 p / (p : ℝ)) ≤
      Real.exp (28 + (357 / 250 : ℝ) * C_inv) * (T : ℝ) ^ (357 / 250 : ℝ) := by
    calc
      Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g1 p / (p : ℝ))
        ≤ Real.exp ((357 / 250 : ℝ) * Real.log (T : ℝ) + (28 + (357 / 250 : ℝ) * C_inv)) :=
          Real.exp_le_exp.mpr hg1_psum
      _ = Real.exp (28 + (357 / 250 : ℝ) * C_inv) * Real.exp (Real.log (T : ℝ) * (357 / 250 : ℝ)) := by
          rw [Real.exp_add, mul_comm]; congr 2; ring
      _ = Real.exp (28 + (357 / 250 : ℝ) * C_inv) * (T : ℝ) ^ (357 / 250 : ℝ) := by
          rw [Real.rpow_def_of_pos hTpos]

  rw [mul_assoc K]
  exact (hF1_step.trans hS1).trans (mul_le_mul_of_nonneg_left hexp hK.le)

private lemma sin_sq_div_wPrime_le {N T m p : ℕ} (hN : 4 ≤ N) (hT : 1 ≤ T)
    (hm2T : m < 2 * T) (hp : Nat.Prime p) (hple : (p : ℝ) ≤ (N : ℝ) ^ (1 / (T : ℝ))) :
    4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 /
        wPrime N T p ≤
      4 * Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) := by
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hpi : 0 < Real.pi := Real.pi_pos
  set x : ℝ := Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)
  set y : ℝ := Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hy_pos : 0 < y := by positivity
  have hx_le : x ≤ 2 * y := by
    have hmle : (m : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast hm2T.le
    have hfac : 0 ≤ Real.pi * Real.log (p : ℝ) / Real.log (N : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hmle hfac
    dsimp only [x, y]
    linarith [show Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) =
      (m : ℝ) * (Real.pi * Real.log (p : ℝ) / Real.log (N : ℝ)) by ring,
      show 2 * (Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)) =
      2 * (T : ℝ) * (Real.pi * Real.log (p : ℝ) / Real.log (N : ℝ)) by ring]
  have hsin_abs : |Real.sin x| ≤ 2 * y := by
    calc |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
      _ = x := abs_of_nonneg hx_nn
      _ ≤ 2 * y := hx_le
  have hsin_sq : (Real.sin x) ^ 2 ≤ (2 * y) ^ 2 := by
    rw [← sq_abs (Real.sin x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_abs 2
  have hw_eq : wPrime N T p = 4 * y := by
    rw [wPrime_of_le hple]
    dsimp only [y]
    ring
  rw [hw_eq, show 4 * Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) = 4 * y by
    dsimp only [y]; ring]
  rw [div_le_iff₀ (by positivity)]
  nlinarith


private lemma dyadic_second (C_sin : ℝ)
    (hSin : ∀ (N m : ℕ), 2 ≤ N → 1 ≤ m →
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ N).filter Nat.Prime,
        4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / (p : ℝ) ≤
        (2 + 1 / 50 : ℝ) * Real.log (m : ℝ) + C_sin)

    {N j : ℕ} (hN : 4 ≤ N) (A : Finset ℕ) (a : ℕ → ℝ)
    (K : ℝ) (hK : 0 < K) (hE : EulerCap N A a K) :
    let T := 2^j
    ∑ n ∈ A, a n * (dyadicBlock N j n / wWeight N T n) ≤
      K * Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ ((101 / 70 : ℝ) - 3) := by
  classical
  intro T
  have hT1 : 1 ≤ T := Nat.one_le_pow j 2 (by omega)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set X_T : ℝ := (N : ℝ) ^ (1 / (T : ℝ))
  have hXT_ge1 : 1 ≤ X_T := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by positivity)
  have hXT_leN : X_T ≤ (N : ℝ) := by
    have h1 : 1 / (T : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hT1) hTpos.le
    calc X_T = (N : ℝ) ^ (1 / (T : ℝ)) := rfl
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) h1
      _ = (N : ℝ) := Real.rpow_one _
  have hflXT_leN : ⌊X_T⌋₊ ≤ N := by
    have h := Nat.floor_le_floor hXT_leN
    simpa [Nat.floor_natCast] using h
  let g2 : ℕ → ℕ → ℝ := fun m n =>
    ∏ p ∈ n.primeFactors,
      (4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / wPrime N T p)
  have hF2_swap : ∑ n ∈ A, a n * (dyadicBlock N j n / wWeight N T n) =
      ∑ m ∈ Finset.Ico T (2 * T), (1 / (m : ℝ) ^ 4) *
        ∑ n ∈ A, a n * g2 m n := by
    have hinner : ∀ n ∈ A, a n * (dyadicBlock N j n / wWeight N T n) =
        ∑ m ∈ Finset.Ico T (2 * T), (1 / (m : ℝ) ^ 4) * (a n * g2 m n) := by
      intro n _
      unfold dyadicBlock
      rw [show 2 ^ (j + 1) = 2 * T by simp [T, pow_succ'], Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hdiv : sinProd N m n / wWeight N T n = g2 m n := by
        dsimp only [sinProd, wWeight, g2]
        rw [Finset.prod_div_distrib]
      rw [← hdiv]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  have hF2_m : ∀ m ∈ Finset.Ico T (2 * T),
      ∑ n ∈ A, a n * g2 m n ≤
        K *
          Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ (101 / 70 : ℝ) := by
    intro m hm
    obtain ⟨hTm, hm2T⟩ := Finset.mem_Ico.mp hm
    have hm1 : 1 ≤ m := le_trans hT1 hTm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hg2_one : g2 m 1 = 1 := by simp [g2]
    have hg2_mul : ∀ a b : ℕ, Nat.Coprime a b → g2 m (a * b) = g2 m a * g2 m b := fun a b hcop =>
      prod_primeFactors_mul_of_coprime _ hcop
    have hg2_pe : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
        0 ≤ g2 m (p ^ e) ∧ g2 m (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e) := by
      intro p e hp he
      dsimp only [g2]
      rw [primeFactors_prime_pow hp he, Finset.prod_singleton]
      have hwpos := wPrime_pos (N := N) (T := T) (by omega) hT1 hp
      have hnn : 0 ≤ 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 /
          wPrime N T p := div_nonneg (by positivity) hwpos.le
      refine ⟨hnn, ?_⟩
      have hpow1 : (1 : ℝ) ≤ (51 / 50 : ℝ) ^ e := one_le_pow₀ (by norm_num)
      suffices h16 : 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 /
          wPrime N T p ≤ 16 by linarith
      by_cases hle : (p : ℝ) ≤ X_T
      · have hq := sin_sq_div_wPrime_le hN hT1 hm2T hp hle
        have hw16 := wPrime_le_16 (N := N) (T := T) (by omega) hT1 hp
        rw [wPrime_of_le hle] at hw16
        exact hq.trans hw16
      · rw [wPrime_of_not_le hle]
        have hs1 := Real.sin_sq_le_one (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))
        linarith

    have hS2 := hE (g2 m) ⟨hg2_one,hg2_mul,hg2_pe⟩
    have hg2_psum : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g2 m p / (p : ℝ) ≤
        (101 / 70 : ℝ) * Real.log (T : ℝ) + (28 + (5 / 7 : ℝ) * C_sin) := by
      rw [split_primes_at N X_T hflXT_leN]
      have hlow : ∑ p ∈ (Finset.Icc 1 ⌊X_T⌋₊).filter Nat.Prime, g2 m p / (p : ℝ) ≤ 26 := by
        have h1 : ∑ p ∈ (Finset.Icc 1 ⌊X_T⌋₊).filter Nat.Prime, g2 m p / (p : ℝ) ≤
            (4 * Real.pi * (T : ℝ) / Real.log (N : ℝ)) *
              ∑ p ∈ (Finset.Icc 1 ⌊X_T⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr := (Finset.mem_filter.mp hp).2
          have hple : (p : ℝ) ≤ X_T :=
            (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
          have hgp : g2 m p = 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 /
              wPrime N T p := by
            dsimp only [g2]; rw [hpr.primeFactors, Finset.prod_singleton]
          rw [hgp]
          have hq := sin_sq_div_wPrime_le hN hT1 hm2T hpr hple
          have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          exact (div_le_div_of_nonneg_right hq hppos.le).trans_eq (by ring)
        have h2 := sum_log_div_prime_le_real X_T hXT_ge1
        have hlogXT : Real.log X_T = Real.log (N : ℝ) / (T : ℝ) := by
          dsimp only [X_T]; rw [Real.log_rpow (by exact_mod_cast (by omega : 0 < N))]; ring
        rw [hlogXT] at h2
        have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have hsimp : 4 * Real.pi * (T : ℝ) / Real.log (N : ℝ) * (2 * (Real.log (N : ℝ) / (T : ℝ))) =
            8 * Real.pi := by field_simp; ring
        rw [hsimp] at h3
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        linarith
      have hhigh : ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime, g2 m p / (p : ℝ) ≤
          (101 / 70 : ℝ) * Real.log (T : ℝ) + (2 + (5 / 7 : ℝ) * C_sin) := by
        have h1 : ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime, g2 m p / (p : ℝ) =
            (5 / 7 : ℝ) * ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime,
              4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / (p : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpr := (Finset.mem_filter.mp hp).2
          have hpgt : ¬ ((p : ℝ) ≤ X_T) := by
            intro hle
            have hfl := Nat.le_floor hle
            have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            omega
          have hgp : g2 m p = 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 /
              wPrime N T p := by
            dsimp only [g2]; rw [hpr.primeFactors, Finset.prod_singleton]
          rw [hgp, wPrime_of_not_le hpgt]
          ring
        rw [h1]
        have hsub_Ioc : (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime ⊆
            (Finset.Ioc ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ N).filter Nat.Prime := by
          intro p hp
          obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
          obtain ⟨hgt, hleN⟩ := Finset.mem_Ioc.mp hpI
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hleN⟩, hpr⟩
          have hpow_le : (N : ℝ) ^ (1 / (m : ℝ)) ≤ X_T := by
            dsimp only [X_T]
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) ?_
            exact one_div_le_one_div_of_le hTpos (by exact_mod_cast hTm)
          have hfl_le : ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ ≤ ⌊X_T⌋₊ := Nat.floor_le_floor hpow_le
          omega
        have h2 : ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime,
              4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / (p : ℝ) ≤
            ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ N).filter Nat.Prime,
              4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc fun p _ _ => by positivity
        have h3 := h2.trans (hSin N m (by omega) hm1)
        have hlogm : Real.log (m : ℝ) ≤ Real.log (T : ℝ) + Real.log 2 := by
          have hm2 : (m : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast hm2T.le
          calc Real.log (m : ℝ) ≤ Real.log (2 * (T : ℝ)) := Real.log_le_log hmpos hm2
            _ = Real.log 2 + Real.log (T : ℝ) := Real.log_mul (by norm_num) hTpos.ne'
            _ = Real.log (T : ℝ) + Real.log 2 := add_comm _ _
        have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        have hmul := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 5 / 7)
        linarith
      linarith
    have hexp : Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g2 m p / (p : ℝ)) ≤
        Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ (101 / 70 : ℝ) := by
      calc
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g2 m p / (p : ℝ))
          ≤ Real.exp ((101 / 70 : ℝ) * Real.log (T : ℝ) + (28 + (5 / 7 : ℝ) * C_sin)) :=
            Real.exp_le_exp.mpr hg2_psum
        _ = Real.exp (28 + (5 / 7 : ℝ) * C_sin) * Real.exp (Real.log (T : ℝ) * (101 / 70 : ℝ)) := by
            rw [Real.exp_add, mul_comm]; congr 2; ring
        _ = Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ (101 / 70 : ℝ) := by
            rw [Real.rpow_def_of_pos hTpos]

    rw [mul_assoc K]
    exact hS2.trans (mul_le_mul_of_nonneg_left hexp hK.le)
  rw [hF2_swap]
  set B2 : ℝ := K *
    Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ (101 / 70 : ℝ)
  have hB2_nn : 0 ≤ B2 := by positivity
  have hsum1 : ∑ m ∈ Finset.Ico T (2 * T), (1 / (m : ℝ) ^ 4) *
      ∑ n ∈ A, a n * g2 m n ≤
      (∑ m ∈ Finset.Ico T (2 * T), (1 / (m : ℝ) ^ 4)) * B2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hF2_m m hm) (by positivity)
  have hinv4 : ∑ m ∈ Finset.Ico T (2 * T), (1 / (m : ℝ) ^ 4) ≤ (T : ℝ) ^ (-3 : ℝ) := by
    have h1 : ∑ m ∈ Finset.Ico T (2 * T), (1 / (m : ℝ) ^ 4) ≤
        ∑ _m ∈ Finset.Ico T (2 * T), (1 / (T : ℝ) ^ 4) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hTm : (T : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hTpos.le hTm 4)
    have hcard : (Finset.Ico T (2 * T)).card = T := by
      rw [Nat.card_Ico]
      omega
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h1
    have hsimp : (T : ℝ) * (1 / (T : ℝ) ^ 4) = (T : ℝ) ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hTpos.le, Real.rpow_natCast]
      field_simp
    linarith
  have hmul := hsum1.trans (mul_le_mul_of_nonneg_right hinv4 hB2_nn)
  have hcomb : (T : ℝ) ^ (-3 : ℝ) * B2 =
      K *
        Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ ((101 / 70 : ℝ) - 3) := by
    dsimp only [B2]
    have hTpow : (T : ℝ) ^ ((101 / 70 : ℝ) - 3) = (T : ℝ) ^ (101 / 70 : ℝ) * (T : ℝ) ^ (-3 : ℝ) := by
      rw [← Real.rpow_add hTpos, sub_eq_add_neg]
    rw [hTpow]; ring
  linarith


theorem euler_dyadic (C_inv C_sin : ℝ) (hi : 0 < C_inv) (hc : 0 < C_sin)
    (hInv : ∀ (N T : ℕ), 2 ≤ N → 1 ≤ T →
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (T : ℝ))⌋₊ N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (T : ℝ) + C_inv)
    (hSin : ∀ (N m : ℕ), 2 ≤ N → 1 ≤ m →
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ N).filter Nat.Prime,
        4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / (p : ℝ) ≤
        (2 + 1 / 50 : ℝ) * Real.log (m : ℝ) + C_sin)

    {N j : ℕ} (hN : 4 ≤ N) (A : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (K : ℝ) (hK : 0 < K) (hE : EulerCap N A a K) :
    ∑ n ∈ A, a n * Real.sqrt (dyadicBlock N j n) ≤
      K * Real.exp (28 + C_inv + C_sin) * ((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ j := by
  classical
  set T : ℕ := 2 ^ j
  have hT1 : 1 ≤ T := Nat.one_le_pow j 2 (by omega)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  let u : ℕ → ℝ := fun n => Real.sqrt (a n * wWeight N T n)
  let v : ℕ → ℝ := fun n =>
    Real.sqrt (a n * (dyadicBlock N j n / wWeight N T n))
  have huv : ∀ n ∈ A, a n * Real.sqrt (dyadicBlock N j n) =
      u n * v n := by
    intro n _
    dsimp only [u, v]
    have hL : 0 ≤ a n := (ha n)
    have hw : 0 < wWeight N T n := wWeight_pos (by omega) hT1
    have hd : 0 ≤ dyadicBlock N j n := dyadicBlock_nonneg N j n
    rw [← Real.sqrt_mul (mul_nonneg hL hw.le)]
    have heq : a n * wWeight N T n *
        (a n * (dyadicBlock N j n / wWeight N T n)) =
        (a n) ^ 2 * dyadicBlock N j n := by
      field_simp [hw.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL]
  have hCS_sq : (∑ n ∈ A, a n * Real.sqrt (dyadicBlock N j n)) ^ 2 ≤
      (∑ n ∈ A, a n * wWeight N T n) *
        (∑ n ∈ A, a n * (dyadicBlock N j n / wWeight N T n)) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq A u v
    have hu2 : ∀ n ∈ A, u n ^ 2 = a n * wWeight N T n := fun n _ =>
      Real.sq_sqrt (mul_nonneg (ha n) (wWeight_pos (by omega) hT1).le)
    have hv2 : ∀ n ∈ A, v n ^ 2 =
        a n * (dyadicBlock N j n / wWeight N T n) := fun n _ =>
      Real.sq_sqrt (mul_nonneg (ha n)
        (div_nonneg (dyadicBlock_nonneg N j n) (wWeight_pos (by omega) hT1).le))
    rw [Finset.sum_congr rfl huv]
    simpa only [Finset.sum_congr rfl hu2, Finset.sum_congr rfl hv2] using h1

  have hF1_bd := dyadic_first C_inv hInv (j:=j) hN A a ha K hK hE
  have hF2_bd := dyadic_second C_sin hSin (j:=j) hN A a K hK hE
  have hF2_nn : 0 ≤ ∑ n ∈ A, a n * (dyadicBlock N j n / wWeight N T n) :=
    Finset.sum_nonneg fun n _ =>
      mul_nonneg (ha n)
        (div_nonneg (dyadicBlock_nonneg N j n) (wWeight_pos (by omega) hT1).le)
  have hTexp : (T : ℝ) ^ (357 / 250 : ℝ) * (T : ℝ) ^ ((101 / 70 : ℝ) - 3) ≤
      (((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ j) ^ 2 := by
    rw [← Real.rpow_add hTpos]
    have hbase : (T : ℝ) = (2 : ℝ) ^ (j : ℝ) := by
      dsimp only [T]; rw [Real.rpow_natCast]; norm_cast
    rw [hbase, ← Real.rpow_mul (by norm_num)]
    have hRHS : (((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ j) ^ 2 = (2 : ℝ) ^ ((j : ℝ) * (-(1 / 10 : ℝ))) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 20 : ℝ))) j, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [hRHS]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  have hexp_le : Real.exp (28 + (357 / 250 : ℝ) * C_inv) * Real.exp (28 + (5 / 7 : ℝ) * C_sin) ≤
      (Real.exp (28 + C_inv + C_sin)) ^ 2 := by
    rw [← Real.exp_add, sq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

  have hprod_bd : (∑ n ∈ A, a n * Real.sqrt (dyadicBlock N j n)) ^ 2 ≤
      (K * Real.exp (28 + C_inv + C_sin) * ((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ j)^2 := by
    have h1 := hCS_sq.trans (mul_le_mul hF1_bd hF2_bd hF2_nn (by positivity))
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul hexp_le hTexp (by positivity) (by positivity)) (sq_nonneg K)
    refine h1.trans ?_
    change K * _ * (T:ℝ) ^ (357/250:ℝ) * (K * _ * (T:ℝ) ^ ((101/70:ℝ)-3)) ≤ _
    linarith only [h2]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hprod_bd

theorem harmonic_dyadic (inv : InvInput) (sin : SinInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (s : ℕ) (S : Finset ℕ), 1 ≤ s → (s:ℝ)^2 ≤ Real.log N →
    (∀ w ∈ S, 1 ≤ w ∧ w ≤ N ∧ smooth N s w) →
    ∀ (Q j : ℕ), N ≤ Q → (∑ w ∈ S, harmonic N s w * Real.sqrt (dyadicBlock Q j w)) ≤
      K * ((2:ℝ)^(-(1/20:ℝ)))^j := by
  obtain ⟨ci,hi,hI⟩ := inv
  obtain ⟨cs,hc,hS⟩ := sin
  refine ⟨harmonicCap * Real.exp (28+ci+cs),mul_pos harmonicCap_pos (Real.exp_pos _),?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 100,eventually_ge_atTop 4] with N hL hN
  intro s S hs hs' hA Q j hQ
  have ha (n : ℕ) : 0 ≤ harmonic N s n :=
    mul_nonneg (oddEuler_pos n).le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact euler_dyadic ci cs hi hc hI hS (hN.trans hQ) S (harmonic N s) ha harmonicCap
    harmonicCap_pos (smooth_euler (by omega) hL hQ hs hs' hA)
end
end NianAffineMove

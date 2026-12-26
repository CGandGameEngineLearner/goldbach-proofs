import Mathlib

open Finset ArithmeticFunction Filter
open scoped BigOperators
noncomputable section
namespace DYSeparation

abbrev AF := ArithmeticFunction ℝ
abbrev Z : AF := (zeta : AF)
abbrev li : AF := (liouville : AF)
abbrev mu : AF := (moebius : AF)
abbrev lm : AF := vonMangoldt
abbrev lg (n : ℕ) := Real.log (n : ℝ)
abbrev normL (L : ℝ) (n : ℕ) := lg n / L

lemma zpos {n : ℕ} (hn : 0 < n) : Z n = 1 := by
  simp [Z, natCoe_apply, zeta_apply_ne hn.ne']

lemma mulDiv (f g : AF) (n : ℕ) :
    (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) :=
  by rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)]

lemma li_mul (a b : ℕ) : li (a * b) = li a * li b := by
  simp [li, intCoe_apply, liouville_apply_mul]

lemma li_apply {n : ℕ} (hn : n ≠ 0) : li n = (-1 : ℝ)^n.primeFactorsList.length := by
  simp only [li, intCoe_apply, liouville_apply hn, cardFactors_apply, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

lemma li_abs {n : ℕ} (hn : n ≠ 0) : |li n| = 1 := by
  simp [li_apply hn, abs_pow]

lemma li_sq {n : ℕ} (hn : n ≠ 0) : li n * li n = 1 := by
  rw [← sq, ← sq_abs, li_abs hn, one_pow]

def sf : AF := ⟨fun n => mu n * li n, by simp⟩

lemma sf_apply (n : ℕ) : sf n = mu n * li n := rfl

lemma sf_ind (n : ℕ) : sf n = if Squarefree n then 1 else 0 := by
  rw [sf_apply]
  split
  next hs =>
    have he : mu n = li n := by
      simp only [li, mu, intCoe_apply, moebius_apply_of_squarefree hs, liouville_apply hs.ne_zero]
    exact he ▸ li_sq hs.ne_zero
  next hs => simp [mu, intCoe_apply, moebius_eq_zero_of_not_squarefree hs]

lemma sf_nonneg (n : ℕ) : 0 ≤ sf n := by
  rw [sf_ind]; split <;> norm_num

lemma sf_li : sf * li = 1 := by
  ext n
  calc
    (sf * li) n = li n * (Z * mu) n := by
      rw [mul_comm Z, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
      refine sum_congr rfl fun x hx => ?_
      have h := (Nat.mem_divisorsAntidiagonal.mp hx).1
      rw [sf_apply, zpos (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)),
          ← h, li_mul]
      ring
    _ = (1 : AF) n := by
      rw [show Z * mu = 1 from coe_zeta_mul_coe_moebius, ArithmeticFunction.one_apply]
      split
      next h => subst n; norm_num [li_apply,liouville_apply_one]
      next => simp

abbrev squareK : AF := Z * li

lemma sf_squareK : sf * squareK = Z := by
  unfold squareK
  rw [mul_comm Z, ← mul_assoc, sf_li, one_mul]

lemma squareK_values (n : ℕ) :
    squareK n = 0 ∨ (squareK n = 1 ∧ ∃ r : ℕ, n = r^2) := by
  have hm : IsMultiplicative squareK :=
    (isMultiplicative_zeta.natCast).mul (isMultiplicative_liouville.intCast)
  induction n using Nat.recOnPrimeCoprime with
  | zero => left; simp
  | prime_pow p k hp =>
    have he : squareK (p^k) = ∑ j ∈ range (k+1), (-1 : ℝ)^j := by
      rw [show squareK (p^k) = ∑ i ∈ (p^k).divisors, li i from coe_zeta_mul_apply,
        Nat.sum_divisors_prime_pow hp]
      refine sum_congr rfl fun j _ => ?_
      simp [li, intCoe_apply, liouville_apply (pow_ne_zero j hp.ne_zero), cardFactors_apply_prime_pow hp]
    have hsum := geom_sum_mul (-1:ℝ) (k+1)
    rcases Nat.even_or_odd k with he'|ho
    · right
      rw [pow_succ, he'.neg_one_pow] at hsum
      refine ⟨by linarith, ?_⟩
      obtain ⟨r,hr⟩ := he'
      exact ⟨p^r, by rw [hr, pow_add, sq]⟩
    · left
      rw [pow_succ, ho.neg_one_pow] at hsum
      linarith
  | coprime a b _ _ hc ha hb =>
    rw [hm.map_mul_of_coprime hc]
    rcases ha with ha | ⟨ha,r,hr⟩
    · left; simp [ha]
    rcases hb with hb | ⟨hb,s,hs⟩
    · left; simp [hb]
    · exact Or.inr ⟨by simp [ha,hb], r*s, by rw [hr, hs, mul_pow]⟩

lemma squareK_nonneg (n : ℕ) : 0 ≤ squareK n := by
  rcases squareK_values n with h|⟨h,_⟩ <;> rw [h] <;> norm_num

lemma lg_nonneg (n : ℕ) : 0 ≤ lg n := Real.log_natCast_nonneg n

lemma lg_mono {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : lg m ≤ lg n :=
  Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

lemma lg_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : lg (m*n) = lg m + lg n := by
  simp only [lg, Nat.cast_mul, Real.log_mul (by positivity : (m:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]

lemma lg_pow (m n : ℕ) : lg (m^n) = (n:ℝ) * lg m := by
  simp only [lg, Nat.cast_pow, Real.log_pow]

lemma normL_mul (L : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    normL L (m*n) = normL L m + normL L n := by
  unfold normL; rw [lg_mul hm hn, add_div]

lemma normL_nonneg {L : ℝ} (hl : 0 < L) (n : ℕ) : 0 ≤ normL L n :=
  div_nonneg (lg_nonneg n) hl.le

lemma div_mem {d n : ℕ} (hd : d ∈ n.divisors) : n/d ∈ n.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,(Nat.mem_divisors.mp hd).2⟩

lemma dmem {x n : ℕ} (hx : x ∈ n.divisors) : x * (n / x) = n :=
  Nat.mul_div_cancel' (Nat.mem_divisors.mp hx).1

lemma li_pair {d n : ℕ} (hd : d ∈ n.divisors) : li (n/d) = li n * li d := by
  calc li (n/d) = li (n/d) * (li d * li d) := by
            rw [li_sq (Nat.pos_of_mem_divisors hd).ne', mul_one]
       _ = _ := by rw [← mul_assoc, mul_comm (li (n/d)) (li d), ← li_mul, dmem hd]

lemma lm_nonneg (n : ℕ) : 0 ≤ lm n := vonMangoldt_nonneg

lemma lm_sum (n : ℕ) : ∑ d ∈ n.divisors, lm d = lg n := vonMangoldt_sum

lemma lm_Z : lm * Z = ArithmeticFunction.log := vonMangoldt_mul_zeta

lemma ad_product {n : ℕ} {x : ℕ × ℕ} (h : x ∈ n.divisorsAntidiagonal) :
    0 < x.1 ∧ 0 < x.2 ∧ x.1 * x.2 = n :=
  ⟨Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal h),
    Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal h),
    (Nat.mem_divisorsAntidiagonal.mp h).1⟩

end DYSeparation


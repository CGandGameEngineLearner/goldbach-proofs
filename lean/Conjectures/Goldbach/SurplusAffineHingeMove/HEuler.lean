import Conjectures.Goldbach.SurplusAffineHingeMove.HDefs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The arithmetic ingredients below are adapted from the verified
   Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank.Primes
   and Conjectures.Goldbach.AlpogeAquilaIntegratedHingeHighRankTail.ShiuSelberg.
   The final lemma is uniform for arbitrary finite sets of smooth numbers.
   Its hypotheses put the logarithmic twist inside the Euler bound. -/
namespace NianAffineMove
open Finset
noncomputable section
private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha : (1 : ℝ) ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : (1 : ℝ) ≤ ∏ i ∈ t, f i := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

lemma oddEuler_ge_one (M : ℕ) : 1 ≤ oddEuler M := by
  unfold oddEuler
  refine one_le_prod_real _ _ fun p hp => ?_
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  rw [one_le_div (by linarith)]
  linarith

lemma oddEuler_pos (M : ℕ) : 0 < oddEuler M :=
  lt_of_lt_of_le zero_lt_one (oddEuler_ge_one M)

private lemma prime_pow_div_dvd_factorial {p : ℕ} (_hp : Nat.Prime p) (n : ℕ) :
    p ^ (n / p) ∣ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.succ_div]
    split_ifs with hd
    · rw [pow_succ, mul_comm (n + 1)]
      exact mul_dvd_mul ih hd
    · rw [add_zero]
      exact dvd_mul_of_dvd_right ih (n + 1)

private lemma prod_prime_pow_dvd_of_all_dvd {m : ℕ} (s : Finset ℕ) (e : ℕ → ℕ)
    (hpr : ∀ p ∈ s, Nat.Prime p) (hdvd : ∀ p ∈ s, p ^ e p ∣ m) :
    (∏ p ∈ s, p ^ e p) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha_pr := hpr a (Finset.mem_insert_self a t)
    have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ t, p ^ e p) :=
      Nat.Coprime.prod_right fun q hq =>
        ((Nat.coprime_primes ha_pr (hpr q (Finset.mem_insert_of_mem hq))).mpr
          (fun heq => hat (heq ▸ hq))).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

lemma sum_log_div_prime_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  classical
  let P := (Finset.Icc 1 n).filter Nat.Prime
  have hprP : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hdiv_prod : (∏ p ∈ P, p ^ (n / p)) ∣ n.factorial :=
    prod_prime_pow_dvd_of_all_dvd P (fun p => n / p) hprP
      (fun p hp => prime_pow_div_dvd_factorial (hprP p hp) n)
  have hle_fac : ∏ p ∈ P, p ^ (n / p) ≤ n ^ n :=
    (Nat.le_of_dvd (Nat.factorial_pos n) hdiv_prod).trans (Nat.factorial_le_pow n)
  have hle_facR : ((∏ p ∈ P, p ^ (n / p) : ℕ) : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by exact_mod_cast hle_fac
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ P, p ^ (n / p) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => pow_pos (hprP p hp).pos _)
  have hlog := Real.log_le_log hprod_pos hle_facR
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    exact_mod_cast (pow_pos (hprP p hp).pos _).ne')] at hlog
  simp only [Nat.cast_pow, Real.log_pow] at hlog
  have hstep : ((n : ℝ) / 2) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤
      ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := hprP p hp
    have hpn : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hq1 : 1 ≤ n / p := Nat.div_pos hpn hpp.pos
    have hlt : n < (n / p + 1) * p := by
      have := Nat.mod_lt n hpp.pos
      have := Nat.div_add_mod n p
      nlinarith
    have hle2 : n ≤ 2 * (n / p) * p := by nlinarith
    have hle2R : (n : ℝ) ≤ 2 * ((n / p : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast hle2
    have hqR : (n : ℝ) / (2 * (p : ℝ)) ≤ ((n / p : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    calc
      (n : ℝ) / 2 * (Real.log (p : ℝ) / (p : ℝ))
          = ((n : ℝ) / (2 * (p : ℝ))) * Real.log (p : ℝ) := by ring
      _ ≤ ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hqR hlog_nn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  nlinarith

lemma sum_log_div_prime_le_real (x : ℝ) (hx : 1 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log x := by
  by_cases h2 : 2 ≤ ⌊x⌋₊
  · have h1 := sum_log_div_prime_le ⌊x⌋₊ h2
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊x⌋₊)) hfl
    linarith
  · have hemp : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hle⟩, hpr⟩
      have := hpr.two_le
      omega
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Real.log_nonneg hx)

private lemma mult_prod_prime_pow (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hg_mul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (e : ℕ → ℕ) :
    g (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, g (p ^ e p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hg1]
  | @insert p s hp ih =>
    have hp_pr := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) :=
      Nat.Coprime.prod_right fun q hq =>
        ((Nat.coprime_primes hp_pr (hs' q hq)).mpr fun h => hp (h ▸ hq)).pow _ _
    rw [prod_insert hp, prod_insert hp, hg_mul _ _ hcop, ih hs']

private lemma prod_primeFactors_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h1 := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  rwa [Finsupp.prod, Nat.support_factorization] at h1

private lemma mult_eq_prod_primeFactors (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hg_mul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    {n : ℕ} (hn : 1 ≤ n) :
    g n = ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
  conv_lhs => rw [← prod_primeFactors_pow_eq hn]
  exact mult_prod_prime_pow g hg1 hg_mul n.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) n.factorization

private lemma factorization_pos_of_mem {n p : ℕ} (hp : p ∈ n.primeFactors) :
    1 ≤ n.factorization p := by
  have hmem : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)

private lemma mult_nonneg (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hg_mul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    (hg_pp : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e))
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ g n := by
  rw [mult_eq_prod_primeFactors g hg1 hg_mul hn]
  exact prod_nonneg fun p hp =>
    (hg_pp p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)
      (factorization_pos_of_mem hp)).1

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ range m, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := by linarith
  have hmul : (1 - r) * ∑ k ∈ range m, r ^ k = 1 - r ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih]; ring
  have hrm : 0 ≤ r ^ m := pow_nonneg hr0 m
  rw [← one_div, le_div_iff₀' h1r]
  linarith

private lemma exp_sub_one_le_mul_exp {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp x - 1 ≤ x * Real.exp M := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have h3 : Real.exp x - 1 ≤ x * Real.exp x := by linarith
  exact h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxM) hx0)

private lemma rpow_neg_nine_fifths_le_diff {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ (-9 / 5 : ℝ) ≤
      2 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  set u := Real.sqrt ((k - 1 : ℕ) : ℝ)
  set v := Real.sqrt (k : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hkm1_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hk_pos
  have hu_sq : u ^ 2 = (k : ℝ) - 1 := by
    rw [Real.sq_sqrt hkm1_pos.le, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hv_sq : v ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  have huv : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)
  have hstep1 : (k : ℝ) ^ (-9 / 5 : ℝ) ≤ (k : ℝ) ^ (-3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
  have hstep2 : (k : ℝ) ^ (-3 / 2 : ℝ) = 1 / v ^ 3 := by
    have hv3 : v ^ 3 = (k : ℝ) ^ (3 / 2 : ℝ) := by
      calc
        v ^ 3 = v ^ 2 * v := by ring
        _ = (k : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hv_sq]; dsimp only [v]; rw [Real.sqrt_eq_rpow]
        _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = (k : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
    rw [hv3, one_div, ← Real.rpow_neg hk_pos.le]; norm_num
  have hstep3 : 1 / v ^ 3 ≤ 2 * (1 / u - 1 / v) := by
    have hdiff_sq : (v - u) * (v + u) = 1 := by nlinarith
    have hdiff_eq : 1 / u - 1 / v = (v - u) / (u * v) := by field_simp
    rw [hdiff_eq, div_le_iff₀ (by positivity)]
    have hmul : u * v * (v + u) ≤ 2 * v ^ 3 := by nlinarith
    have hprod : u * v ≤ 2 * (v - u) * v ^ 3 := by
      have : (u * v) * (v + u) ≤ (2 * (v - u) * v ^ 3) * (v + u) := by
        calc
          u * v * (v + u) ≤ 2 * v ^ 3 := hmul
          _ = (2 * (v - u) * v ^ 3) * (v + u) := by
            have := congrArg (fun z => 2 * z * v ^ 3) hdiff_sq; linarith
      nlinarith
    rw [show 2 * ((v - u) / (u * v)) * v ^ 3 = (2 * (v - u) * v ^ 3) / (u * v) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  exact hstep1.trans (hstep2.le.trans hstep3)

private lemma sum_rpow_neg_nine_fifths_le (M : ℕ) :
    ∑ k ∈ Icc 2 M, (k : ℝ) ^ (-9 / 5 : ℝ) ≤ 2 := by
  by_cases hM : M < 2
  · rw [Icc_eq_empty (by omega), sum_empty]; norm_num
  · have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Icc 2 n, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) =
        1 - 1 / Real.sqrt (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; simp
        · rw [sum_Icc_succ_top (by omega : 2 ≤ n + 1), ih (by omega)]
          simp only [Nat.add_sub_cancel]; ring
    calc
      ∑ k ∈ Icc 2 M, (k : ℝ) ^ (-9 / 5 : ℝ)
          ≤ 2 * ∑ k ∈ Icc 2 M, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
            rw [mul_sum]
            exact sum_le_sum fun k hk => rpow_neg_nine_fifths_le_diff (mem_Icc.mp hk).1
      _ = 2 * (1 - 1 / Real.sqrt (M : ℝ)) := by rw [htele M (by omega)]
      _ ≤ 2 := by
            have hnn : 0 ≤ 1 / Real.sqrt (M : ℝ) := by positivity
            linarith

private lemma oddEuler_one : oddEuler 1 = 1 := by simp [oddEuler]

private lemma oddEuler_prime {p : ℕ} (hp : Nat.Prime p) :
    oddEuler p = if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
  unfold oddEuler
  rw [hp.primeFactors, filter_singleton]
  split_ifs <;> simp

private lemma oddEuler_prime_pow {p e : ℕ} (he : 1 ≤ e) :
    oddEuler (p ^ e) = oddEuler p := by
  unfold oddEuler
  rw [Nat.primeFactors_pow p (by omega : e ≠ 0)]

private lemma oddEuler_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    oddEuler (a * b) = oddEuler a * oddEuler b := by
  classical
  unfold oddEuler
  rw [Nat.primeFactors_mul ha hb, filter_union]
  refine prod_union ?_
  rw [disjoint_left]
  intro p hpa hpb
  have hpa' := Nat.mem_primeFactors.mp (mem_filter.mp hpa).1
  have hpb' := Nat.mem_primeFactors.mp (mem_filter.mp hpb).1
  have hdvd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa'.2.1 hpb'.2.1
  rw [hcop.gcd_eq_one] at hdvd
  exact hpa'.1.not_dvd_one hdvd

private lemma oddEuler_prime_le_two {p : ℕ} (hp : Nat.Prime p) : oddEuler p ≤ 2 := by
  rw [oddEuler_prime hp]
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
    rw [div_le_iff₀ (by linarith)]; linarith
  · norm_num

private lemma oddEuler_prime_sub_one_le {p : ℕ} (hp : Nat.Prime p) :
    oddEuler p - 1 ≤ 3 / (p : ℝ) := by
  rw [oddEuler_prime hp]
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
    have hsub : ((p : ℝ) - 1) / ((p : ℝ) - 2) - 1 = 1 / ((p : ℝ) - 2) := by
      field_simp [(by linarith : (p : ℝ) - 2 ≠ 0)]; ring
    rw [hsub, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  · have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have : 0 ≤ 3 / (p : ℝ) := by positivity
    linarith

private lemma factorization_le_self {a p : ℕ} (ha : 1 ≤ a) : a.factorization p ≤ a := by
  by_cases h0 : a.factorization p = 0
  · omega
  · have hp_mem : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h0
    have h1 : a.factorization p < 2 ^ a.factorization p := Nat.lt_two_pow_self
    have h2 : 2 ^ a.factorization p ≤ p ^ a.factorization p :=
      Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp_mem).two_le _
    have h3 : p ^ a.factorization p ≤ a := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a p)
    omega

private lemma sum_mult_le_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (A : ℕ) (F : ℕ → ℝ) (hF1 : F 1 = 1)
    (hF_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → F (a * b) = F a * F b)
    (hF_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ F n)
    (S : Finset ℕ) (hS_pos : ∀ a ∈ S, 1 ≤ a)
    (hS_supp : ∀ a ∈ S, a.primeFactors ⊆ P)
    (hS_exp : ∀ a ∈ S, ∀ p ∈ P, a.factorization p ≤ A) :
    ∑ a ∈ S, F a ≤ ∏ p ∈ P, ∑ e ∈ range (A + 1), F (p ^ e) := by
  classical
  induction P using Finset.induction_on generalizing S with
  | empty =>
    have hsub : S ⊆ {1} := fun a ha => mem_singleton.mpr <| by
      have hpf := subset_empty.mp (hS_supp a ha)
      have := prod_primeFactors_pow_eq (hS_pos a ha)
      rw [hpf, prod_empty] at this
      exact this.symm
    calc
      ∑ a ∈ S, F a ≤ ∑ a ∈ ({1} : Finset ℕ), F a :=
        sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => by
          rw [mem_singleton.mp ha]; exact hF_nn 1 le_rfl
      _ = ∏ p ∈ (∅ : Finset ℕ), ∑ e ∈ range (A + 1), F (p ^ e) := by simp [hF1]
  | @insert p P hp ih =>
    have hp_pr := hP p (mem_insert_self p P)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    have hpart : ∑ a ∈ S, F a =
        ∑ e ∈ range (A + 1), ∑ a ∈ S.filter (fun a => a.factorization p = e), F a :=
      (sum_fiberwise_of_maps_to (fun a ha =>
        mem_range.mpr (Nat.lt_succ_of_le (hS_exp a ha p (mem_insert_self p P)))) F).symm
    rw [hpart, prod_insert hp, sum_mul]
    refine sum_le_sum fun e _ => ?_
    let Se := S.filter (fun a => a.factorization p = e)
    let Te := Se.image (fun a => a / p ^ e)
    have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp_pr.pos
    have hSe_dvd : ∀ a ∈ Se, p ^ e ∣ a := fun a ha =>
      (mem_filter.mp ha).2 ▸ Nat.ordProj_dvd a p
    have hSe_eq : ∀ a ∈ Se, a = p ^ e * (a / p ^ e) := fun a ha =>
      (Nat.mul_div_cancel' (hSe_dvd a ha)).symm
    have hSe_bpos : ∀ a ∈ Se, 1 ≤ a / p ^ e := fun a ha =>
      Nat.div_pos (Nat.le_of_dvd (by have := hS_pos a (mem_filter.mp ha).1; omega) (hSe_dvd a ha))
        hpe_pos
    have hSe_cop : ∀ a ∈ Se, Nat.Coprime (p ^ e) (a / p ^ e) := fun a ha => by
      have ha1 := hS_pos a (mem_filter.mp ha).1
      have hndvd : ¬ p ∣ a / p ^ e := by
        rw [← (mem_filter.mp ha).2]; exact Nat.not_dvd_ordCompl hp_pr (by omega)
      exact (hp_pr.coprime_iff_not_dvd.mpr hndvd).pow_left e
    have hsum_Se : ∑ a ∈ Se, F a = F (p ^ e) * ∑ b ∈ Te, F b := by
      have hstep : ∑ a ∈ Se, F a = ∑ a ∈ Se, F (p ^ e) * F (a / p ^ e) :=
        sum_congr rfl fun a ha => by
          conv_lhs => rw [hSe_eq a ha]
          exact hF_mul _ _ hpe_pos (hSe_bpos a ha) (hSe_cop a ha)
      rw [hstep, ← mul_sum]
      congr 1
      refine (sum_image fun a1 ha1 a2 ha2 hq => ?_).symm
      rw [hSe_eq a1 ha1, hSe_eq a2 ha2, hq]
    rw [hsum_Se]
    refine mul_le_mul_of_nonneg_left (ih hP' Te ?_ ?_ ?_) (hF_nn (p ^ e) hpe_pos)
    · intro b hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hb; exact hSe_bpos a ha
    · intro b hb q hq
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      have haS := (mem_filter.mp ha).1
      have ha1 := hS_pos a haS
      have hndvd : ¬ p ∣ a / p ^ e := by
        rw [← (mem_filter.mp ha).2]; exact Nat.not_dvd_ordCompl hp_pr (by omega)
      have hqm := Nat.mem_primeFactors.mp hq
      have hq_ins := hS_supp a haS
        (Nat.mem_primeFactors.mpr ⟨hqm.1, dvd_trans hqm.2.1 (Nat.div_dvd_of_dvd (hSe_dvd a ha)),
          by omega⟩)
      rcases mem_insert.mp hq_ins with rfl | hqP
      · exact False.elim (hndvd hqm.2.1)
      · exact hqP
    · intro b hb q hq
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      have haS := (mem_filter.mp ha).1
      have ha1 := hS_pos a haS
      have hle := (Nat.factorization_le_iff_dvd (by have := hSe_bpos a ha; omega) (by omega)).mpr
        (Nat.div_dvd_of_dvd (hSe_dvd a ha)) q
      exact hle.trans (hS_exp a haS q (mem_insert_of_mem hq))

private lemma sum_mult_oddEuler_div_le (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hg_mul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    (hg_pp : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e))
    {Y δ M_δ : ℝ} (hY : 1 ≤ Y) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10)
    (hδM : δ * Real.log Y ≤ M_δ)
    (S_a : Finset ℕ) (hpos : ∀ a ∈ S_a, 1 ≤ a)
    (hsmooth : ∀ a ∈ S_a, ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Y) :
    ∑ a ∈ S_a, g a * oddEuler a * (a : ℝ) ^ (δ - 1) ≤
      Real.exp ((∑ p ∈ (Icc 1 ⌊Y⌋₊).filter Nat.Prime, g p / (p : ℝ)) +
        34 * Real.exp M_δ * (δ * Real.log Y) + 1000) := by
  classical
  let P_Y := (Icc 1 ⌊Y⌋₊).filter Nat.Prime
  let A : ℕ := max 1 (S_a.sup id)
  let F : ℕ → ℝ := fun a => g a * oddEuler a * (a : ℝ) ^ (δ - 1)
  have hF1 : F 1 = 1 := by simp [F, hg1, oddEuler_one]
  have hF_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → F (a * b) = F a * F b := by
    intro a b ha hb hcop; dsimp only [F]
    rw [hg_mul a b hcop, oddEuler_mul_coprime (by omega) (by omega) hcop, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hF_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ F n := fun n hn =>
    mul_nonneg (mul_nonneg (mult_nonneg g hg1 hg_mul hg_pp hn) (oddEuler_pos n).le) (by positivity)
  have hP_pr : ∀ p ∈ P_Y, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  have hS_supp : ∀ a ∈ S_a, a.primeFactors ⊆ P_Y := fun a ha p hp =>
    mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
      Nat.le_floor (hsmooth a ha p hp)⟩, Nat.prime_of_mem_primeFactors hp⟩
  have hS_exp : ∀ a ∈ S_a, ∀ p ∈ P_Y, a.factorization p ≤ A := fun a ha _ _ =>
    (factorization_le_self (hpos a ha)).trans ((le_sup (f := id) ha).trans (le_max_right 1 _))
  have heuler := sum_mult_le_prod_primes P_Y hP_pr A F hF1 hF_mul hF_nn S_a hpos hS_supp hS_exp
  have hfactor : ∀ p ∈ P_Y,
      ∑ e ∈ range (A + 1), F (p ^ e) ≤
        Real.exp (g p / (p : ℝ) +
          (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) +
          191 * (p : ℝ) ^ (-9 / 5 : ℝ)) := by
    intro p hp
    have hp_pr := (mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
    have hp_leY : (p : ℝ) ≤ Y :=
      (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hp).1).2).trans (Nat.floor_le (by linarith))
    have hA1 : 1 ≤ A := le_max_left 1 _
    have hsplit : ∑ e ∈ range (A + 1), F (p ^ e) = 1 + F p + ∑ e ∈ Icc 2 A, F (p ^ e) := by
      have hr : range (A + 1) = insert 0 (insert 1 (Icc 2 A)) := by
        ext e; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hr, sum_insert (by simp), sum_insert (by simp)]
      simp [pow_zero, pow_one, hF1, add_assoc]
    have hgp_nn : 0 ≤ g p := by simpa using (hg_pp p 1 hp_pr le_rfl).1
    have hgp_le : g p ≤ 17 := by
      have h := (hg_pp p 1 hp_pr le_rfl).2; rw [pow_one, pow_one] at h; linarith
    have hFp_le : F p ≤ g p / (p : ℝ) +
        (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) +
        51 * (p : ℝ) ^ (-9 / 5 : ℝ) := by
      have hdecomp : F p = g p / (p : ℝ) +
          g p * ((p : ℝ) ^ δ - 1) / (p : ℝ) +
          g p * (oddEuler p - 1) * (p : ℝ) ^ (δ - 1) := by
        dsimp only [F]; rw [Real.rpow_sub hp_pos, Real.rpow_one]; ring
      rw [hdecomp]
      have hterm2 : g p * ((p : ℝ) ^ δ - 1) / (p : ℝ) ≤
          (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) := by
        have hxM : δ * Real.log (p : ℝ) ≤ M_δ :=
          (mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos hp_leY) hδ0).trans hδM
        have hexp_b : (p : ℝ) ^ δ - 1 ≤ (δ * Real.log (p : ℝ)) * Real.exp M_δ := by
          rw [Real.rpow_def_of_pos hp_pos, mul_comm]
          exact exp_sub_one_le_mul_exp (mul_nonneg hδ0 (Real.log_nonneg hp_ge1)) hxM
        have hnn_d : 0 ≤ (p : ℝ) ^ δ - 1 := by linarith [Real.one_le_rpow hp_ge1 hδ0]
        calc
          g p * ((p : ℝ) ^ δ - 1) / (p : ℝ)
              ≤ 17 * ((δ * Real.log (p : ℝ)) * Real.exp M_δ) / (p : ℝ) := by gcongr
          _ = (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      have hterm3 : g p * (oddEuler p - 1) * (p : ℝ) ^ (δ - 1) ≤
          51 * (p : ℝ) ^ (-9 / 5 : ℝ) := by
        have hoe_nn : 0 ≤ oddEuler p - 1 := by linarith [oddEuler_ge_one p]
        have hoe_le := oddEuler_prime_sub_one_le hp_pr
        have hrpow_le : (p : ℝ) ^ (δ - 1) ≤ (p : ℝ) ^ (-9 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
        have hprod_le : (3 / (p : ℝ)) * (p : ℝ) ^ (-9 / 10 : ℝ) ≤ 3 * (p : ℝ) ^ (-9 / 5 : ℝ) := by
          calc
            (3 / (p : ℝ)) * (p : ℝ) ^ (-9 / 10 : ℝ)
                = 3 * (p : ℝ) ^ (-19 / 10 : ℝ) := by
                  rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hp_pos]
                  norm_num
            _ ≤ 3 * (p : ℝ) ^ (-9 / 5 : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)) (by norm_num)
        calc
          g p * (oddEuler p - 1) * (p : ℝ) ^ (δ - 1)
              ≤ 17 * (3 / (p : ℝ)) * (p : ℝ) ^ (-9 / 10 : ℝ) := by gcongr
          _ = 17 * ((3 / (p : ℝ)) * (p : ℝ) ^ (-9 / 10 : ℝ)) := by ring
          _ ≤ 17 * (3 * (p : ℝ) ^ (-9 / 5 : ℝ)) :=
                mul_le_mul_of_nonneg_left hprod_le (by norm_num)
          _ = 51 * (p : ℝ) ^ (-9 / 5 : ℝ) := by ring
      linarith
    have hge2_le : ∑ e ∈ Icc 2 A, F (p ^ e) ≤ 140 * (p : ℝ) ^ (-9 / 5 : ℝ) := by
      let r : ℝ := (51 / 50 : ℝ) * (p : ℝ) ^ (-9 / 10 : ℝ)
      have hr0 : 0 ≤ r := by positivity
      have hr_le : r ≤ 3 / 4 := by
        have h2pow : (p : ℝ) ^ (-9 / 10 : ℝ) ≤ (2 : ℝ) ^ (-9 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
        have h34 : (34 / 25 : ℝ) ≤ (2 : ℝ) ^ (9 / 10 : ℝ) := by
          refine le_of_pow_le_pow_left₀ (by norm_num : (10 : ℕ) ≠ 0) (by positivity) ?_
          have hrhs : ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ (10 : ℕ) = 512 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
          rw [hrhs]
          have hsq : (34 / 25 : ℝ) ^ (2 : ℕ) ≤ 2 := by norm_num
          calc
            (34 / 25 : ℝ) ^ (10 : ℕ) = ((34 / 25 : ℝ) ^ (2 : ℕ)) ^ (5 : ℕ) := by ring
            _ ≤ (2 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) hsq 5
            _ ≤ 512 := by norm_num
        have hstep : (51 / 50 : ℝ) * (2 : ℝ) ^ (-9 / 10 : ℝ) ≤ 3 / 4 := by
          rw [show (-9 / 10 : ℝ) = -(9 / 10 : ℝ) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          linarith
        exact (mul_le_mul_of_nonneg_left h2pow (by positivity)).trans hstep
      have hterm : ∀ e ∈ Icc 2 A, F (p ^ e) ≤ 32 * r ^ e := by
        intro e he
        have he1 : 1 ≤ e := le_trans (by norm_num) (mem_Icc.mp he).1
        dsimp only [F]
        have hgpe := hg_pp p e hp_pr he1
        have hoe2 : oddEuler (p ^ e) ≤ 2 := by
          rw [oddEuler_prime_pow he1]; exact oddEuler_prime_le_two hp_pr
        have hrpow : ((p ^ e : ℕ) : ℝ) ^ (δ - 1) ≤ ((p : ℝ) ^ (-9 / 10 : ℝ)) ^ e := by
          calc
            ((p ^ e : ℕ) : ℝ) ^ (δ - 1) = ((p : ℝ) ^ (δ - 1)) ^ e := by
              rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
                mul_comm, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
            _ ≤ ((p : ℝ) ^ (-9 / 10 : ℝ)) ^ e :=
              pow_le_pow_left₀ (by positivity)
                (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)) e
        calc
          g (p ^ e) * oddEuler (p ^ e) * ((p ^ e : ℕ) : ℝ) ^ (δ - 1)
              ≤ (16 * (51 / 50 : ℝ) ^ e) * 2 * ((p : ℝ) ^ (-9 / 10 : ℝ)) ^ e :=
                mul_le_mul
                  (mul_le_mul hgpe.2 hoe2 (oddEuler_pos _).le (by positivity))
                  hrpow (by positivity) (by positivity)
          _ = 32 * r ^ e := by dsimp only [r]; rw [mul_pow]; ring
      have hsum_r : ∑ e ∈ Icc 2 A, r ^ e ≤ 4 * r ^ 2 := by
        by_cases hA2 : A < 2
        · rw [Icc_eq_empty (by omega), sum_empty]; positivity
        · have himg : Icc 2 A = (range (A - 1)).image (fun k => k + 2) := by
            ext e; simp only [mem_Icc, mem_image, mem_range]
            exact ⟨fun ⟨h2, hle⟩ => ⟨e - 2, by omega, by omega⟩, fun ⟨k, _, hk⟩ => by omega⟩
          rw [himg, sum_image (fun _ _ _ _ h => by omega)]
          have hshift : ∑ k ∈ range (A - 1), r ^ (k + 2) = r ^ 2 * ∑ k ∈ range (A - 1), r ^ k := by
            rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [pow_add, mul_comm]
          rw [hshift]
          have hinv4 : (1 - r)⁻¹ ≤ 4 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          calc
            r ^ 2 * ∑ k ∈ range (A - 1), r ^ k
                ≤ r ^ 2 * 4 :=
                  mul_le_mul_of_nonneg_left ((geom_sum_le_inv hr0 (by linarith) _).trans hinv4)
                    (by positivity)
            _ = 4 * r ^ 2 := by ring
      have hr2 : 128 * r ^ 2 ≤ 140 * (p : ℝ) ^ (-9 / 5 : ℝ) := by
        have hp_sq : ((p : ℝ) ^ (-9 / 10 : ℝ)) ^ 2 = (p : ℝ) ^ (-9 / 5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
        dsimp only [r]; rw [mul_pow, hp_sq]
        have : 0 ≤ (p : ℝ) ^ (-9 / 5 : ℝ) := by positivity
        nlinarith
      calc
        ∑ e ∈ Icc 2 A, F (p ^ e) ≤ 32 * ∑ e ∈ Icc 2 A, r ^ e := by
          rw [mul_sum]; exact sum_le_sum hterm
        _ ≤ 32 * (4 * r ^ 2) := mul_le_mul_of_nonneg_left hsum_r (by norm_num)
        _ = 128 * r ^ 2 := by ring
        _ ≤ 140 * (p : ℝ) ^ (-9 / 5 : ℝ) := hr2
    rw [hsplit]
    exact (by linarith : 1 + F p + ∑ e ∈ Icc 2 A, F (p ^ e) ≤
      (g p / (p : ℝ) + (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) +
        191 * (p : ℝ) ^ (-9 / 5 : ℝ)) + 1).trans (Real.add_one_le_exp _)
  have hprod_le : ∏ p ∈ P_Y, ∑ e ∈ range (A + 1), F (p ^ e) ≤
      Real.exp (∑ p ∈ P_Y,
        (g p / (p : ℝ) + (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) +
          191 * (p : ℝ) ^ (-9 / 5 : ℝ))) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀
      (fun p hp => sum_nonneg fun e _ => hF_nn (p ^ e) (Nat.one_le_pow e p (hP_pr p hp).pos))
      hfactor
  have hexp_sum :
      ∑ p ∈ P_Y, (g p / (p : ℝ) + (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) +
          191 * (p : ℝ) ^ (-9 / 5 : ℝ)) ≤
      (∑ p ∈ P_Y, g p / (p : ℝ)) + 34 * Real.exp M_δ * (δ * Real.log Y) + 1000 := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hlog_term : (17 * Real.exp M_δ * δ) *
        ∑ p ∈ P_Y, Real.log (p : ℝ) / (p : ℝ) ≤ 34 * Real.exp M_δ * (δ * Real.log Y) :=
      (mul_le_mul_of_nonneg_left (sum_log_div_prime_le_real Y hY) (by positivity)).trans
        (by ring_nf; rfl)
    have hrpow_sum : ∑ p ∈ P_Y, (p : ℝ) ^ (-9 / 5 : ℝ) ≤ 2 := by
      have hsub : P_Y ⊆ Icc 2 ⌊Y⌋₊ := fun p hp =>
        mem_Icc.mpr ⟨(mem_filter.mp hp).2.two_le, (mem_Icc.mp (mem_filter.mp hp).1).2⟩
      exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_rpow_neg_nine_fifths_le ⌊Y⌋₊)
    linarith
  exact heuler.trans (hprod_le.trans (Real.exp_le_exp.mpr hexp_sum))


def AdmissibleEuler (g : ℕ → ℝ) := g 1 = 1 ∧
    (∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b) ∧
    (∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e))

def primeCost (g : ℕ → ℝ) (N : ℕ) :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g p / (p : ℝ)

theorem euler_on_smooth {N : ℕ} {Y δ : ℝ} (hY : 1 ≤ Y) (hy : Y ≤ (N:ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10) (hd : δ * Real.log Y ≤ 1)
    (A : Finset ℕ) (hpos : ∀ n ∈ A, 1 ≤ n)
    (hsmooth : ∀ n ∈ A, ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Y)
    (g : ℕ → ℝ) (hg : AdmissibleEuler g) :
    ∑ n ∈ A, (oddEuler n * (n : ℝ) ^ (δ - 1)) * g n ≤
      Real.exp (34 * Real.exp 1 + 1000) * Real.exp (primeCost g N) := by
  obtain ⟨hg1,hgm,hge⟩ := hg
  have hb := sum_mult_oddEuler_div_le g hg1 hgm hge hY hδ0 hδ1 hd A hpos hsmooth
  have hcut : ⌊Y⌋₊ ≤ N := by simpa using Nat.floor_mono hy
  have hm : primeCost g ⌊Y⌋₊ ≤ primeCost g N := by
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
    · obtain ⟨h,hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hcut⟩,hp⟩
    · exact div_nonneg (mult_nonneg g hg1 hgm hge (mem_Icc.mp (mem_filter.mp hp).1).1) (Nat.cast_nonneg _)
  refine (le_of_eq (sum_congr rfl fun n _ => ?_)).trans (hb.trans ?_)
  · ring
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold primeCost at *
    linarith only [hm,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 34 * Real.exp 1)]
end
end NianAffineMove

import Lib.Analytic.PrimeNumberTheorem.Tauberian
import New.Reduction.Zeros.HeckeConvexity
import New.Reduction.Zeros.PrimeError

/-!
# The prime ideal theorem for the intrinsic ray-class and mixed remainders (Roadmap §3.2, `thm:pnt`)

Let `k` be a number field, `q ≥ 1`, and `η : DedekindZetaZeroFree.RayClassCharacter k m` (`m ≠ ⊥`) a
real-valued ray-class character. The remainders `R_{k,η,q}(y) = primeRemainderRay k η q y` and
`R_0(y) = primeRemainderMixed k η y` are integrals of the weighted ideal count errors
(`primeRemainderRay_eq_integral_countErrorRay_sub`, `primeRemainderMixed_eq_integral_countErrorMixed_sub`),
so they vary slowly (`abs_primeRemainderRay_sub_le`, `abs_primeRemainderRay_exp_sub_le`,
`abs_primeRemainderMixed_exp_sub_le`). Using Cureton–Thorner half-plane nonvanishing
(`Re s > 31 / 32`), vertical-strip convexity (`HeckeConvexity.lean`), and Borel–Carathéodory
(`HeckeLogDeriv.lean`), we obtain unconditional power-saving `|R(y)| ≤ y ^ (-c)` for every
`c < 1 / 32` (`eventually_abs_primeRemainderRay_le_rpow`,
`eventually_abs_primeRemainderMixed_le_rpow`, Theorem `thm:pnt`, strictly superseding the former
log-power corollaries `eventually_abs_primeRemainderRay_le` and
`eventually_abs_primeRemainderMixed_le`).

## Relation to the literature

Known result: Prime ideal theorem in norm residue classes saving every power of the logarithm
(Cureton–Thorner + explicit formula / Siegel–Walfisz; Montgomery and Vaughan, Multiplicative
Number Theory I, 2007, Cor. 11.19; Roadmap §3.2).
-/

open ArithmeticFunction.vonMangoldt Complex Filter Finset MeasureTheory Nat Real Topology
  NumberField
open scoped Nat

namespace New

variable {k : Type} [Field k] [NumberField k] {q : ℕ} [NeZero q]

/-- Helper: `log (n!) = ∑_{d=1}^n ⌊n/d⌋ Λ(d)`. -/
private lemma log_factorial_eq_sum_div_mul_vonMangoldt (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ d ∈ Ioc 0 n, ((n / d : ℕ) : ℝ) * Λ d := by
  have hfac : (n ! : ℝ) = ∏ m ∈ Ioc 0 n, (m : ℝ) := by
    induction n with
    | zero => simp [Finset.Ioc_eq_empty_of_le]
    | succ k ih =>
      rw [Finset.prod_Ioc_succ_top (Nat.zero_le k), ← ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]
  rw [hfac, Real.log_prod fun m hm ↦ Nat.cast_ne_zero.2 (mem_Ioc.1 hm).1.ne']
  have hlog (m : ℕ) (_ : m ∈ Ioc 0 n) : Real.log (m : ℝ) = ∑ d ∈ m.divisors, Λ d := by
    simp [ArithmeticFunction.vonMangoldt_sum]
  rw [Finset.sum_congr rfl hlog]
  have hswap : ∑ m ∈ Ioc 0 n, ∑ d ∈ m.divisors, Λ d =
      ∑ d ∈ Ioc 0 n, ∑ m ∈ (Ioc 0 n).filter (d ∣ ·), Λ d := by
    refine Finset.sum_comm' fun m d ↦ ?_
    simp only [Finset.mem_Ioc, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm0, hmn⟩, hd, -⟩
      exact ⟨⟨⟨hm0, hmn⟩, hd⟩, Nat.pos_of_dvd_of_pos hd hm0, (Nat.le_of_dvd hm0 hd).trans hmn⟩
    · rintro ⟨⟨⟨hm0, hmn⟩, hd⟩, -, -⟩
      exact ⟨⟨hm0, hmn⟩, hd, hm0.ne'⟩
  rw [hswap]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hd_pos : 0 < d := (mem_Ioc.1 hd).1
  have hcard : ((Ioc 0 n).filter (d ∣ ·)).card = n / d := by
    have hbij : ((Ioc 0 n).filter (d ∣ ·)) = (Ioc 0 (n / d)).image (d * ·) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm0, hmn⟩, k, rfl⟩
        refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hd_pos).2 (by simpa [mul_comm] using hmn)⟩, rfl⟩
        by_contra hk
        simp [Nat.le_zero.1 (not_lt.1 hk)] at hm0
      · rintro ⟨k, ⟨hk0, hkd⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hd_pos hk0,
          by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd_pos).1 hkd⟩, dvd_mul_right d k⟩
    rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hd_pos.ne'), Nat.card_Ioc,
      Nat.sub_zero]
  exact_mod_cast hcard

/-- Helper: for `b ≤ a ≤ 2 b`, `∑_{b < d ≤ a} Λ(d) ≤ log (a.choose b)`. -/
private lemma sum_Ioc_vonMangoldt_le_log_choose (a b : ℕ) (hba : b ≤ a) (hab : a ≤ 2 * b) :
    ∑ d ∈ Ioc b a, Λ d ≤ Real.log (a.choose b : ℝ) := by
  have hchoose_pos : (0 : ℝ) < a.choose b := Nat.cast_pos.2 (Nat.choose_pos hba)
  have hmul : (a.choose b : ℝ) * (b ! : ℝ) * ((a - b)! : ℝ) = (a ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hba
  have hlog : Real.log (a.choose b : ℝ) =
      Real.log (a ! : ℝ) - Real.log (b ! : ℝ) - Real.log ((a - b)! : ℝ) := by
    have hb_ne : (b ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero b)
    have hab_ne : ((a - b)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (a - b))
    have h1 := congrArg Real.log hmul
    rw [Real.log_mul (mul_ne_zero hchoose_pos.ne' hb_ne) hab_ne,
      Real.log_mul hchoose_pos.ne' hb_ne] at h1
    linarith
  rw [hlog, log_factorial_eq_sum_div_mul_vonMangoldt a, log_factorial_eq_sum_div_mul_vonMangoldt b,
    log_factorial_eq_sum_div_mul_vonMangoldt (a - b)]
  have hsub_b : ∑ d ∈ Ioc 0 b, ((b / d : ℕ) : ℝ) * Λ d =
      ∑ d ∈ Ioc 0 a, ((b / d : ℕ) : ℝ) * Λ d := by
    refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hba) fun d hd hdb ↦ ?_
    have hlt : b < d := by
      simp only [Finset.mem_Ioc] at hd hdb
      omega
    simp [Nat.div_eq_of_lt hlt]
  have hsub_ab : ∑ d ∈ Ioc 0 (a - b), (((a - b) / d : ℕ) : ℝ) * Λ d =
      ∑ d ∈ Ioc 0 a, (((a - b) / d : ℕ) : ℝ) * Λ d := by
    refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right (Nat.sub_le a b)) fun d hd hdab ↦ ?_
    have hlt : a - b < d := by
      simp only [Finset.mem_Ioc] at hd hdab
      omega
    simp [Nat.div_eq_of_lt hlt]
  rw [hsub_b, hsub_ab, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hle_sub : ∑ d ∈ Ioc b a, Λ d ≤
      ∑ d ∈ Ioc b a, (((a / d : ℕ) : ℝ) * Λ d - ((b / d : ℕ) : ℝ) * Λ d -
        (((a - b) / d : ℕ) : ℝ) * Λ d) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    obtain ⟨hbd, hda⟩ := Finset.mem_Ioc.1 hd
    have h1 : 1 ≤ a / d := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have h2 : b / d = 0 := Nat.div_eq_of_lt hbd
    have h3 : (a - b) / d = 0 := Nat.div_eq_of_lt (by omega)
    rw [h2, h3]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    exact le_mul_of_one_le_left ArithmeticFunction.vonMangoldt_nonneg (mod_cast h1)
  refine hle_sub.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (Nat.zero_le b)) ?_)
  intro d _ _
  have hdiv : b / d + (a - b) / d ≤ a / d := by
    have := Nat.div_add_div_le_add_div (x := b) (y := a - b) (z := d)
    rwa [Nat.add_sub_of_le hba] at this
  have hdivR : ((b / d : ℕ) : ℝ) + (((a - b) / d : ℕ) : ℝ) ≤ ((a / d : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  nlinarith

/-- Sharp elementary Chebyshev bound on natural numbers: `∑_{n ≤ N} Λ(n) ≤ 2 log 2 * N`. -/
private lemma sum_Icc_vonMangoldt_le_two_mul_log_two_nat (N : ℕ) :
    ∑ n ∈ Icc 0 N, Λ n ≤ 2 * Real.log 2 * N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    match N with
    | 0 => simp
    | 1 =>
      have : ∑ n ∈ Icc 0 1, Λ n = 0 := by simp [Finset.sum_Icc_succ_top]
      rw [this]
      positivity
    | n + 2 =>
      rcases Nat.even_or_odd (n + 2) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h2m : n + 2 = 2 * m := by omega
        have hm_lt : m < n + 2 := by omega
        have hchoose : (2 * m).choose m ≤ 2 ^ (2 * m) := by
          calc (2 * m).choose m ≤ ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (by omega))
            _ = 2 ^ (2 * m) := Nat.sum_range_choose (2 * m)
        have hlog : Real.log ((2 * m).choose m : ℝ) ≤ 2 * Real.log 2 * m := by
          calc Real.log ((2 * m).choose m : ℝ) ≤ Real.log ((2 ^ (2 * m) : ℕ) : ℝ) :=
                Real.log_le_log (Nat.cast_pos.2 (Nat.choose_pos (by omega))) (mod_cast hchoose)
            _ = 2 * Real.log 2 * m := by
                rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
        have hsplit : ∑ k ∈ Icc 0 (2 * m), Λ k =
            (∑ k ∈ Icc 0 m, Λ k) + ∑ k ∈ Ioc m (2 * m), Λ k := by
          rw [← Finset.sum_union (Finset.disjoint_left.2 fun k hk1 hk2 ↦ by
              simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega)]
          congr 1
          ext k
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
          omega
        rw [h2m, hsplit]
        have h1 := ih m hm_lt
        have h2 := (sum_Ioc_vonMangoldt_le_log_choose (a := 2 * m) (b := m) (by omega) (by omega)).trans hlog
        push_cast
        linarith
      · have h2m1 : n + 2 = 2 * m + 1 := by omega
        have hm1_lt : m + 1 < n + 2 := by omega
        have hchoose : (2 * m + 1).choose (m + 1) ≤ 2 ^ (2 * m) := by
          have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
            simpa [show 2 * m + 1 - m = m + 1 by omega] using
              (Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)).symm
          have hsum : (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) ≤
              ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k := by
            have := Finset.add_le_sum (s := Finset.range (2 * m + 2))
              (f := fun k ↦ (2 * m + 1).choose k) (i := m) (j := m + 1)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (by omega))
              (Finset.mem_range.2 (by omega)) (by omega)
            exact this
          rw [Nat.sum_range_choose, hsym, pow_succ] at hsum
          omega
        have hlog : Real.log ((2 * m + 1).choose (m + 1) : ℝ) ≤ 2 * Real.log 2 * m := by
          calc Real.log ((2 * m + 1).choose (m + 1) : ℝ) ≤ Real.log ((2 ^ (2 * m) : ℕ) : ℝ) :=
                Real.log_le_log (Nat.cast_pos.2 (Nat.choose_pos (by omega))) (mod_cast hchoose)
            _ = 2 * Real.log 2 * m := by
                rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
        have hsplit : ∑ k ∈ Icc 0 (2 * m + 1), Λ k =
            (∑ k ∈ Icc 0 (m + 1), Λ k) + ∑ k ∈ Ioc (m + 1) (2 * m + 1), Λ k := by
          rw [← Finset.sum_union (Finset.disjoint_left.2 fun k hk1 hk2 ↦ by
              simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega)]
          congr 1
          ext k
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
          omega
        rw [h2m1, hsplit]
        have h1 := ih (m + 1) hm1_lt
        have h2 := (sum_Ioc_vonMangoldt_le_log_choose (a := 2 * m + 1) (b := m + 1)
          (by omega) (by omega)).trans hlog
        push_cast at h1 ⊢
        linarith

/-- Sharp elementary Chebyshev bound: `∑_{n ≤ z} Λ(n) ≤ 2 log 2 * z` for `z ≥ 0`. -/
lemma sum_Icc_vonMangoldt_le_two_mul_log_two {z : ℝ} (hz : 0 ≤ z) :
    ∑ n ∈ Icc 0 ⌊z⌋₊, Λ n ≤ 2 * Real.log 2 * z :=
  (sum_Icc_vonMangoldt_le_two_mul_log_two_nat ⌊z⌋₊).trans <| by
    gcongr
    exact Nat.floor_le hz

section IntrinsicRayPNT

variable {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
  {η : DedekindZetaZeroFree.RayClassCharacter k m} {q : ℕ} [NeZero q]

variable (k η q) in
/-- The error `𝓔_{k,η,q}(t) = ∑_{n ≤ t} λ_{k,η,q}(n) - t / h_q` in the intrinsic weighted ideal
count with `λ_{k,η,q} = lambdaRayResidueClass k η q` and `h_q = cycloRelDeg k q`. -/
noncomputable def countErrorRay (t : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaRayResidueClass k η q n - t / cycloRelDeg k q

/-- Sharp Chebyshev bound over `k` for any unit-bounded `RayClassCharacter k m`:
`|𝓔_{k,η,q}(t)| ≤ (4 log 2 * [k : ℚ] - (cycloRelDeg k q)⁻¹) * t` for `t ≥ 0`. -/
lemma abs_countErrorRay_le (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    |countErrorRay k η q t| ≤
      (4 * Real.log 2 * Module.finrank ℚ k - (cycloRelDeg k q : ℝ)⁻¹) * t := by
  have h_sum_nonneg : 0 ≤ ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaRayResidueClass k η q n :=
    sum_nonneg fun n _ ↦ lambdaRayResidueClass_nonneg hη_le n
  have h_sum : ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaRayResidueClass k η q n ≤
      4 * Real.log 2 * Module.finrank ℚ k * t := by
    calc ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaRayResidueClass k η q n
        ≤ 2 * Module.finrank ℚ k * ∑ n ∈ Icc 0 ⌊t⌋₊, Λ n := by
          grw [lambdaRayResidueClass_le_two_mul_finrank_mul_vonMangoldt hη_le, ← mul_sum]
      _ ≤ 2 * Module.finrank ℚ k * (2 * Real.log 2 * t) := by
          grw [sum_Icc_vonMangoldt_le_two_mul_log_two ht]
      _ = 4 * Real.log 2 * Module.finrank ℚ k * t := by ring
  have h_inv_le : (cycloRelDeg k q : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (mod_cast cycloRelDeg_pos k q)
  have h_deg : (1 : ℝ) ≤ Module.finrank ℚ k := mod_cast Module.finrank_pos (R := ℚ) (M := k)
  have h_main : t / cycloRelDeg k q ≤
      (4 * Real.log 2 * Module.finrank ℚ k - (cycloRelDeg k q : ℝ)⁻¹) * t := by
    have h2 : (2 : ℝ) ≤ 4 * Real.log 2 * Module.finrank ℚ k := by
      have : (2 : ℝ) ≤ 4 * Real.log 2 := by linarith [log_two_gt_d9]
      nlinarith
    rw [div_eq_mul_inv, mul_comm]
    nlinarith
  rw [countErrorRay, abs_le]
  have h_div : t / cycloRelDeg k q = (cycloRelDeg k q : ℝ)⁻¹ * t := by rw [div_eq_inv_mul]
  constructor <;> linarith

/-- For the intrinsic error `𝓔_{k,η,q}(t) = countErrorRay k η q t`, the function
`𝓔_{k,η,q}(t) t⁻²` is integrable on every interval `[y, z]` with `1 ≤ y ≤ z`. -/
lemma intervalIntegrable_countErrorRay_div_sq {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    IntervalIntegrable (fun t : ℝ ↦ countErrorRay k η q t / t ^ 2) volume y z := by
  have h_ne (t : ℝ) (ht : t ∈ Set.Icc y z) : t ^ 2 ≠ 0 := by positivity [hy.trans ht.1]
  have h_sum : IntegrableOn
      (fun t : ℝ ↦ (t ^ 2)⁻¹ * ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaRayResidueClass k η q n)
      (Set.Icc y z) := integrableOn_mul_sum_Icc _ (zero_le_one.trans hy)
    (ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption)))
  have h_main : IntegrableOn (fun t : ℝ ↦ t / cycloRelDeg k q / t ^ 2) (Set.Icc y z) :=
    ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyz]
  exact (h_sum.sub h_main).congr (.of_forall fun t ↦ by simp [countErrorRay, field])

/-- For `y ≥ 1`, the intrinsic remainder `primeRemainderRay k η q y` equals
`∫₁^y 𝓔_{k,η,q}(t) t⁻² dt - re G_{k,η,q}(1)`. -/
lemma primeRemainderRay_eq_integral_countErrorRay_sub {y : ℝ} (hy : 1 ≤ y) :
    primeRemainderRay k η q y =
      (∫ t in 1..y, countErrorRay k η q t / t ^ 2) - re (logDerivMeanRay k η q 1) := by
  have h_sq_ne (t : ℝ) (ht : t ∈ Set.Icc 1 y) : t ^ 2 ≠ 0 := by positivity [ht.1]
  have h_zero : lambdaRayResidueClass k η q 0 = 0 := by
    simp [lambdaRayResidueClass, vonMangoldtRay_zero]
  have h_abel : ∑ n ∈ Icc 0 ⌊y⌋₊, lambdaRayResidueClass k η q n / n =
      (∑ n ∈ Icc 0 ⌊y⌋₊, lambdaRayResidueClass k η q n) / y +
        ∫ t in Set.Ioc 1 y, (∑ n ∈ Icc 0 ⌊t⌋₊, lambdaRayResidueClass k η q n) / t ^ 2 := by
    have h_int : IntegrableOn (deriv fun t : ℝ ↦ t⁻¹) (Set.Icc 1 y) := by
      rw [deriv_inv']
      exact ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption))
    simpa only [deriv_inv', neg_mul, integral_neg, sub_neg_eq_add, ← div_eq_inv_mul] using
      sum_mul_eq_sub_integral_mul₀ (lambdaRayResidueClass k η q) h_zero y
        (fun t ht ↦ differentiableAt_inv (by positivity [ht.1])) h_int
  have h_log : ∫ t in 1..y, t / cycloRelDeg k q / t ^ 2 = y.log / cycloRelDeg k q := by
    rw [← div_one y, ← integral_one_div_of_pos one_pos (by linarith), div_one,
      ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun t _ ↦ by field
  have h_count : ∫ t in 1..y, countErrorRay k η q t / t ^ 2 =
      (∫ t in 1..y, (∑ n ∈ Icc 0 ⌊t⌋₊, lambdaRayResidueClass k η q n) / t ^ 2) -
        y.log / cycloRelDeg k q := by
    rw [← h_log, eq_sub_iff_add_eq,
      ← intervalIntegral.integral_add (intervalIntegrable_countErrorRay_div_sq le_rfl hy)
        (ContinuousOn.intervalIntegrable_of_Icc hy (by fun_prop (disch := assumption)))]
    simp only [countErrorRay, sub_div, sub_add_cancel]
  have h_sum (r : ℕ) : lambdaRaySum k η q r y =
      (∑ n ∈ Icc 0 ⌊y⌋₊, lambdaRayResidueClass k η q n / n * n ^ r) / y ^ r := by
    simp [lambdaRaySum, Icc_eq_cons_Ioc (Nat.zero_le _), ← Icc_add_one_left_eq_Ioc, h_zero]
  have h_div_mul_cancel (n : ℕ) :
      lambdaRayResidueClass k η q n / n * n = lambdaRayResidueClass k η q n :=
    div_mul_cancel_of_imp (by simp +contextual [h_zero])
  rw [primeRemainderRay, h_count, intervalIntegral.integral_of_le hy, h_sum, h_sum]
  simp only [pow_zero, mul_one, div_one, pow_one, h_div_mul_cancel, h_abel]
  ring

/-- The intrinsic remainder `primeRemainderRay k η q` varies slowly:
`|R_{k,η,q}(z) - R_{k,η,q}(y)| ≤ (4 log 2 * [k : ℚ] - (cycloRelDeg k q)⁻¹) * log (z / y)`
for `1 ≤ y ≤ z`. -/
lemma abs_primeRemainderRay_sub_le (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1)
    {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    |primeRemainderRay k η q z - primeRemainderRay k η q y| ≤
      (4 * Real.log 2 * Module.finrank ℚ k - (cycloRelDeg k q : ℝ)⁻¹) * Real.log (z / y) := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hz_pos : 0 < z := hy_pos.trans_le hyz
  set L_lip : ℝ := 4 * Real.log 2 * Module.finrank ℚ k - (cycloRelDeg k q : ℝ)⁻¹
  have h_bound (t : ℝ) (ht : t ∈ Set.Ioc y z) :
      ‖countErrorRay k η q t / t ^ 2‖ ≤ L_lip * (1 / t) := by
    have ht_pos : 0 < t := hy_pos.trans ht.1
    calc ‖countErrorRay k η q t / t ^ 2‖
        ≤ L_lip * t / t ^ 2 := by
          grw [norm_eq_abs, abs_div, abs_countErrorRay_le hη_le ht_pos.le,
            abs_of_pos (pow_pos ht_pos 2)]
      _ = L_lip * (1 / t) := by field
  have h_int_rhs : IntervalIntegrable (fun t : ℝ ↦ L_lip * (1 / t)) volume y z :=
    (ContinuousOn.intervalIntegrable_of_Icc hyz
      (by fun_prop (disch := intro t ht; exact (hy_pos.trans_le ht.1).ne')))
  calc |primeRemainderRay k η q z - primeRemainderRay k η q y|
      = ‖∫ t in y..z, countErrorRay k η q t / t ^ 2‖ := by
        rw [primeRemainderRay_eq_integral_countErrorRay_sub hy,
          primeRemainderRay_eq_integral_countErrorRay_sub (hy.trans hyz),
          sub_sub_sub_cancel_right, intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_countErrorRay_div_sq le_rfl (hy.trans hyz))
            (intervalIntegrable_countErrorRay_div_sq le_rfl hy), norm_eq_abs]
    _ ≤ ∫ t in y..z, L_lip * (1 / t) :=
        intervalIntegral.norm_integral_le_of_norm_le hyz
          (Filter.Eventually.of_forall h_bound) h_int_rhs
    _ = L_lip * Real.log (z / y) := by
        rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hy_pos hz_pos]

/-- In the variable `v = log y`, `primeRemainderRay k η q` is globally Lipschitz on `[0, ∞)`:
`|R_{k,η,q}(e^v) - R_{k,η,q}(e^u)| ≤ (4 log 2 * [k : ℚ] - (cycloRelDeg k q)⁻¹) * (v - u)`
for `0 ≤ u ≤ v`. -/
lemma abs_primeRemainderRay_exp_sub_le (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |primeRemainderRay k η q (rexp v) - primeRemainderRay k η q (rexp u)| ≤
      (4 * Real.log 2 * Module.finrank ℚ k - (cycloRelDeg k q : ℝ)⁻¹) * (v - u) := by
  simpa [← Real.exp_sub, Real.log_exp] using
    abs_primeRemainderRay_sub_le (k := k) (η := η) (q := q) hη_le
      (one_le_exp hu) (exp_le_exp.2 huv)

/-- `logDerivMeanRay k η q` is analytic at every point where no `entireRayHeckeL k (normRayClassChar k ψ)`
and no `entireRayHeckeL k ((normRayClassChar k ψ).mul η)` vanishes. -/
lemma analyticAt_logDerivMeanRay {s : ℂ}
    (h_char : ∀ ψ : DirichletCharacter ℂ q, entireRayHeckeL k (normRayClassChar k ψ) s ≠ 0)
    (h_twist : ∀ ψ : DirichletCharacter ℂ q,
      entireRayHeckeL k
        (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η) s ≠ 0) :
    AnalyticAt ℂ (logDerivMeanRay k η q) s := by
  unfold logDerivMeanRay
  fun_prop (disch := simp only [h_char, h_twist, ne_eq, not_false_eq_true]) [logDeriv]

/-- If all untwisted and `η`-twisted `logDeriv (entireRayHeckeL k ·)` have norm at most `C` at `s`,
then `‖logDerivMeanRay k η q s‖ ≤ 2 * C + (cycloRelDeg k q : ℝ)⁻¹`. -/
lemma norm_logDerivMeanRay_le {s : ℂ} {C : ℝ}
    (h_char : ∀ ψ : DirichletCharacter ℂ q,
      ‖logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) s‖ ≤ C)
    (h_twist : ∀ ψ : DirichletCharacter ℂ q,
      ‖logDeriv (entireRayHeckeL k
        (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) s‖ ≤ C) :
    ‖logDerivMeanRay k η q s‖ ≤ 2 * C + (cycloRelDeg k q : ℝ)⁻¹ := by
  have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = φ q := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have h_sum : ‖∑ ψ : DirichletCharacter ℂ q,
      (logDeriv (entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) s -
        logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) s)‖ ≤
      φ q * (2 * C) :=
    (norm_sum_le_of_le univ fun ψ _ ↦ norm_sub_le_of_le (h_twist ψ) (h_char ψ)).trans_eq
      (by simp [← two_mul, hcard])
  have h_phi_pos : (0 : ℝ) < φ q := mod_cast totient_pos.2 (NeZero.pos q)
  have h_rel : (Module.finrank ℚ (cycloSubfield k q) : ℝ) / φ q = (cycloRelDeg k q : ℝ)⁻¹ := by
    have h_mul : (cycloRelDeg k q : ℝ) * Module.finrank ℚ (cycloSubfield k q) = φ q := by
      exact_mod_cast Nat.div_mul_cancel (finrank_cycloSubfield_dvd_totient k q)
    have h_rel_pos : (0 : ℝ) < cycloRelDeg k q := mod_cast cycloRelDeg_pos k q
    rw [div_eq_iff h_phi_pos.ne', ← h_mul, inv_mul_cancel_left₀ h_rel_pos.ne']
  rw [logDerivMeanRay, norm_div, Complex.norm_natCast]
  calc ‖(∑ ψ : DirichletCharacter ℂ q,
          (logDeriv (entireRayHeckeL k
              (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) s -
            logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) s)) -
          (Module.finrank ℚ (cycloSubfield k q) : ℂ)‖ / φ q
      ≤ (‖∑ ψ : DirichletCharacter ℂ q,
          (logDeriv (entireRayHeckeL k
              (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) s -
            logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) s)‖ +
          ‖(Module.finrank ℚ (cycloSubfield k q) : ℂ)‖) / φ q :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) h_phi_pos.le
    _ = ‖∑ ψ : DirichletCharacter ℂ q,
          (logDeriv (entireRayHeckeL k
              (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) s -
            logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) s)‖ / φ q +
          (Module.finrank ℚ (cycloSubfield k q) : ℝ) / φ q := by
        rw [Complex.norm_natCast, add_div]
    _ ≤ φ q * (2 * C) / φ q + (cycloRelDeg k q : ℝ)⁻¹ := by
        rw [h_rel]
        gcongr
    _ = 2 * C + (cycloRelDeg k q : ℝ)⁻¹ := by field

/-- **Power-saving prime ideal theorem on a fixed nonvanishing half-plane for any real-valued
`RayClassCharacter k m`.** -/
theorem eventually_abs_primeRemainderRay_le_rpow_of_halfPlane
    (hm : m ≠ ⊥)
    (hη_le : ∀ I : Ideal (𝓞 k), ‖η I‖ ≤ 1)
    (hη_im : ∀ v : FinPlace k, (η v.asIdeal).im = 0)
    (hη_nonprin : ∀ ψ : DirichletCharacter ℂ q,
      ¬(DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η).IsPrincipal)
    {σ₀ C : ℝ} (hσ₀_lo : 1 / 2 < σ₀) (hσ₀_hi : σ₀ < 1)
    (h_char : ∀ (ψ : DirichletCharacter ℂ q) {s : ℂ}, σ₀ ≤ s.re →
      entireRayHeckeL k (normRayClassChar k ψ) s ≠ 0 ∧
        ‖logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) s‖ ≤ C * Real.log (|s.im| + 2))
    (h_twist : ∀ (ψ : DirichletCharacter ℂ q) {s : ℂ}, σ₀ ≤ s.re →
      entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η) s ≠ 0 ∧
        ‖logDeriv (entireRayHeckeL k
            (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) s‖ ≤
          C * Real.log (|s.im| + 2))
    {c : ℝ} (hc : c < 1 - σ₀) :
    ∀ᶠ y : ℝ in atTop, |primeRemainderRay k η q y| ≤ y ^ (-c) := by
  have hC : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans
      (h_char (1 : DirichletCharacter ℂ q) (s := 1) (by simpa using hσ₀_hi.le)).2
    have hlog2 : 0 < Real.log (|(1 : ℂ).im| + 2) := by
      simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)
    exact nonneg_of_mul_nonneg_left h1 hlog2
  let F : ℂ → ℂ := fun s ↦ logDerivMeanRay k η q s / s
  have h_transform (s : ℂ) (hs : 2 < s.re) : (F s - F 1) / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, (primeRemainderRay k η q (rexp v) : ℂ) * cexp ((1 - s) * v) := by
    simp [F, integral_primeRemainderRay hm hη_le hη_im hη_nonprin (by linarith),
      ofReal_re_logDerivMeanRay_one hm hη_le hη_im hη_nonprin]
  set M : ℝ := 8 * C + 2
  have hF_half (s : ℂ) (hs : 1 - (1 - σ₀) ≤ s.re) : DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M := by
    have hs_ge : σ₀ ≤ s.re := by linarith
    have hs_half : 1 / 2 ≤ s.re := by linarith
    have h_norm_ge : 1 / 2 ≤ ‖s‖ := hs_half.trans (re_le_norm s)
    have h_im_le : |s.im| ≤ ‖s‖ := abs_im_le_norm s
    have h_log_div : Real.log (|s.im| + 2) / ‖s‖ ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : Real.log (|s.im| + 2) ≤ |s.im| + 1 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |s.im| + 2)]
      linarith
    have h_c (ψ : DirichletCharacter ℂ q) := h_char ψ hs_ge
    have h_t (ψ : DirichletCharacter ℂ q) := h_twist ψ hs_ge
    refine ⟨(analyticAt_logDerivMeanRay (fun ψ ↦ (h_c ψ).1) (fun ψ ↦ (h_t ψ).1)).differentiableAt.fun_div
      differentiableAt_id (ne_zero_of_re_pos (by linarith)), ?_⟩
    rw [norm_div]
    have h_rel_inv : (cycloRelDeg k q : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (mod_cast cycloRelDeg_pos k q)
    have h_num : ‖logDerivMeanRay k η q s‖ ≤ 2 * (C * Real.log (|s.im| + 2)) + 1 :=
      (norm_logDerivMeanRay_le (fun ψ ↦ (h_c ψ).2) (fun ψ ↦ (h_t ψ).2)).trans (by linarith)
    calc ‖logDerivMeanRay k η q s‖ / ‖s‖
        ≤ (2 * (C * Real.log (|s.im| + 2)) + 1) / ‖s‖ :=
          div_le_div_of_nonneg_right h_num (by linarith)
      _ = 2 * C * (Real.log (|s.im| + 2) / ‖s‖) + 1 / ‖s‖ := by ring
      _ ≤ 2 * C * 4 + 1 / (1 / 2) := by
          gcongr
      _ = M := by dsimp only [M]; ring
  have h_bound : ∀ᶠ v : ℝ in atTop, |primeRemainderRay k η q (rexp v)| ≤ rexp (-c * v) :=
    eventually_abs_le_exp_neg_of_transform (by fun_prop [primeRemainderRay, lambdaRaySum])
      (fun u v hu huv _ ↦ abs_primeRemainderRay_exp_sub_le (fun w ↦ hη_le w.asIdeal) hu huv)
      h_transform (by linarith : 0 < 1 - σ₀) hF_half hc
  filter_upwards [tendsto_log_atTop.eventually h_bound, eventually_gt_atTop 0] with y hy hy_pos
  rw [Real.exp_log hy_pos] at hy
  rwa [Real.rpow_def_of_pos hy_pos, mul_comm (y.log) (-c)]

/-- **Unconditional power-saving prime ideal theorem for `primeRemainderRay k η q` over every
number field `k` and every real-valued non-principal `RayClassCharacter k m`:**
`|primeRemainderRay k η q y| ≤ y ^ (-c)` for every `c < 1 / 32` (the full Cureton–Thorner
half-plane width `1 - 31 / 32`) and all large `y`. -/
theorem eventually_abs_primeRemainderRay_le_rpow
    (hm : m ≠ ⊥)
    (hη_le : ∀ I : Ideal (𝓞 k), ‖η I‖ ≤ 1)
    (hη_im : ∀ v : FinPlace k, (η v.asIdeal).im = 0)
    (hη_nonprin : ∀ ψ : DirichletCharacter ℂ q,
      ¬(DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η).IsPrincipal)
    {c : ℝ} (hc : c < 1 / 32) :
    ∀ᶠ y : ℝ in atTop, |primeRemainderRay k η q y| ≤ y ^ (-c) := by
  let σ₀ : ℝ := (31 / 32 + min 1 (1 - c)) / 2
  have hσ₀_gt : 31 / 32 < σ₀ := by
    dsimp only [σ₀]
    have : 31 / 32 < min 1 (1 - c) := lt_min (by norm_num) (by linarith)
    linarith
  have hσ₀_lt : σ₀ < 1 := by
    dsimp only [σ₀]
    have : min 1 (1 - c) ≤ 1 := min_le_left _ _
    linarith
  have hc_lt : c < 1 - σ₀ := by
    dsimp only [σ₀]
    have : min 1 (1 - c) ≤ 1 - c := min_le_right _ _
    linarith
  obtain ⟨A₀, hA₀⟩ := norm_entireRayHeckeL_le_poly_uniform k
  have h_each {m₀ : Ideal (𝓞 k)} (hm₀ : m₀ ≠ ⊥)
      (χ : DedekindZetaZeroFree.RayClassCharacter k m₀)
      (hχ_le : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1) :
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ₀ ≤ s.re →
        entireRayHeckeL k χ s ≠ 0 ∧
          ‖logDeriv (entireRayHeckeL k χ) s‖ ≤ C * Real.log (|s.im| + 2) := by
    obtain ⟨L, hL, hnz⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt k hm₀ χ
    have h_poly : ∃ (C₀ : ℝ) (A : ℕ), 0 < C₀ ∧
        ∀ w : ℂ, 31 / 32 ≤ w.re → w.re ≤ 4 → ‖L w‖ ≤ C₀ * (2 + |w.im|) ^ A := by
      refine ⟨((m₀.absNorm : ℝ) + 2) ^ A₀, A₀, by positivity, fun w hw1 hw2 ↦ ?_⟩
      calc ‖L w‖ ≤ ((m₀.absNorm : ℝ) + 3 + |w.im|) ^ A₀ := hA₀ m₀ hm₀ χ L hL w (by linarith) hw2
        _ ≤ (((m₀.absNorm : ℝ) + 2) * (2 + |w.im|)) ^ A₀ := by
            refine pow_le_pow_left₀ (by positivity) ?_ A₀
            nlinarith [abs_nonneg w.im, Nat.cast_nonneg (α := ℝ) m₀.absNorm]
        _ = ((m₀.absNorm : ℝ) + 2) ^ A₀ * (2 + |w.im|) ^ A₀ := mul_pow _ _ _
    obtain ⟨C, hC_pos, hC⟩ :=
      norm_logDeriv_entireRayHeckeL_le_of_re_ge hχ_le hL (by norm_num) (by norm_num) hnz h_poly hσ₀_gt
    refine ⟨C, hC_pos, fun s hs ↦ ?_⟩
    rw [entireRayHeckeL_eq_of_isEntireRayHeckeL hL, add_comm |s.im| 2]
    exact hC s hs
  have hm_q : Ideal.span {(q : 𝓞 k)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 (NeZero.ne q))
  have hm_mul : Ideal.span {(q : 𝓞 k)} * m ≠ ⊥ := mul_ne_zero hm_q hm
  have h_norm_le (ψ : DirichletCharacter ℂ q) (I : Ideal (𝓞 k)) :
      ‖normRayClassChar k ψ I‖ ≤ 1 := by
    rw [normRayClassChar_apply]; split_ifs <;> [simp; exact ψ.norm_le_one _]
  choose C₀ hC₀_pos hC₀ using fun ψ : DirichletCharacter ℂ q ↦
    h_each hm_q (normRayClassChar k ψ) (h_norm_le ψ)
  choose C₁ hC₁_pos hC₁ using fun ψ : DirichletCharacter ℂ q ↦
    h_each hm_mul (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)
      fun I ↦ by
        rw [DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply, norm_mul]
        nlinarith [h_norm_le ψ I, hη_le I, norm_nonneg (normRayClassChar k ψ I), norm_nonneg (η I)]
  let C : ℝ := max 1 ((∑ ψ : DirichletCharacter ℂ q, C₀ ψ) + ∑ ψ : DirichletCharacter ℂ q, C₁ ψ)
  have hC₀_le (ψ : DirichletCharacter ℂ q) : C₀ ψ ≤ C :=
    ((Finset.single_le_sum (fun χ _ ↦ (hC₀_pos χ).le) (Finset.mem_univ ψ)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun χ _ ↦ (hC₁_pos χ).le))).trans (le_max_right _ _)
  have hC₁_le (ψ : DirichletCharacter ℂ q) : C₁ ψ ≤ C :=
    ((Finset.single_le_sum (fun χ _ ↦ (hC₁_pos χ).le) (Finset.mem_univ ψ)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun χ _ ↦ (hC₀_pos χ).le))).trans (le_max_right _ _)
  have hlog_nonneg (s : ℂ) : 0 ≤ Real.log (|s.im| + 2) :=
    Real.log_nonneg (by linarith [abs_nonneg s.im])
  exact eventually_abs_primeRemainderRay_le_rpow_of_halfPlane (k := k) (η := η) (q := q)
    hm hη_le hη_im hη_nonprin (σ₀ := σ₀) (C := C) (by linarith) hσ₀_lt
    (fun ψ s hs ↦ ⟨(hC₀ ψ s hs).1, (hC₀ ψ s hs).2.trans
      (mul_le_mul_of_nonneg_right (hC₀_le ψ) (hlog_nonneg s))⟩)
    (fun ψ s hs ↦ ⟨(hC₁ ψ s hs).1, (hC₁ ψ s hs).2.trans
      (mul_le_mul_of_nonneg_right (hC₁_le ψ) (hlog_nonneg s))⟩)
    hc_lt

end IntrinsicRayPNT

section IntrinsicMixedPNT

variable {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
  {η : DedekindZetaZeroFree.RayClassCharacter k m}

variable (k η) in
/-- The Stage-2 Seam-2 mixed prime-counting error `𝓔_{mix}(k, η, t) = ∑_{n ≤ t} lambdaMixed k η n - t`. -/
noncomputable def countErrorMixed (t : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaMixed k η n - t

/-- Sharp Chebyshev bound for `countErrorMixed`: `|𝓔_{mix}(k, η, t)| ≤ (4 log 2 - 1) * t` for
`t ≥ 0` (independent of `[k : ℚ]`). -/
lemma abs_countErrorMixed_le (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    |countErrorMixed k η t| ≤ (4 * Real.log 2 - 1) * t := by
  have h_sum_nonneg : 0 ≤ ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaMixed k η n :=
    sum_nonneg fun n _ ↦ lambdaMixed_nonneg hη_le n
  have h_sum : ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaMixed k η n ≤ 4 * Real.log 2 * t := by
    calc ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaMixed k η n
        ≤ 2 * ∑ n ∈ Icc 0 ⌊t⌋₊, Λ n := by
          grw [lambdaMixed_le_two_mul_vonMangoldt hη_le, ← mul_sum]
      _ ≤ 2 * (2 * Real.log 2 * t) := by grw [sum_Icc_vonMangoldt_le_two_mul_log_two ht]
      _ = 4 * Real.log 2 * t := by ring
  have h_main : t ≤ (4 * Real.log 2 - 1) * t := by
    have : (2 : ℝ) ≤ 4 * Real.log 2 := by linarith [log_two_gt_d9]
    nlinarith
  rw [countErrorMixed, abs_le]
  constructor <;> linarith

lemma intervalIntegrable_countErrorMixed_div_sq {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    IntervalIntegrable (fun t : ℝ ↦ countErrorMixed k η t / t ^ 2) volume y z := by
  have h_ne (t : ℝ) (ht : t ∈ Set.Icc y z) : t ^ 2 ≠ 0 := by positivity [hy.trans ht.1]
  have h_sum : IntegrableOn
      (fun t : ℝ ↦ (t ^ 2)⁻¹ * ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaMixed k η n)
      (Set.Icc y z) := integrableOn_mul_sum_Icc _ (zero_le_one.trans hy)
    (ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption)))
  have h_main : IntegrableOn (fun t : ℝ ↦ t / t ^ 2) (Set.Icc y z) :=
    ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyz]
  exact (h_sum.sub h_main).congr (.of_forall fun t ↦ by simp [countErrorMixed, field])

lemma primeRemainderMixed_eq_integral_countErrorMixed_sub {y : ℝ} (hy : 1 ≤ y) :
    primeRemainderMixed k η y =
      (∫ t in 1..y, countErrorMixed k η t / t ^ 2) - re (logDerivMixed k η 1) := by
  have h_sq_ne (t : ℝ) (ht : t ∈ Set.Icc 1 y) : t ^ 2 ≠ 0 := by positivity [ht.1]
  have h_zero : lambdaMixed k η 0 = 0 := by simp [lambdaMixed, vonMangoldtRay_zero]
  have h_abel : ∑ n ∈ Icc 0 ⌊y⌋₊, lambdaMixed k η n / n =
      (∑ n ∈ Icc 0 ⌊y⌋₊, lambdaMixed k η n) / y +
        ∫ t in Set.Ioc 1 y, (∑ n ∈ Icc 0 ⌊t⌋₊, lambdaMixed k η n) / t ^ 2 := by
    have h_int : IntegrableOn (deriv fun t : ℝ ↦ t⁻¹) (Set.Icc 1 y) := by
      rw [deriv_inv']
      exact ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption))
    simpa only [deriv_inv', neg_mul, integral_neg, sub_neg_eq_add, ← div_eq_inv_mul] using
      sum_mul_eq_sub_integral_mul₀ (lambdaMixed k η) h_zero y
        (fun t ht ↦ differentiableAt_inv (by positivity [ht.1])) h_int
  have h_log : ∫ t in 1..y, t / t ^ 2 = y.log := by
    rw [← div_one y, ← integral_one_div_of_pos one_pos (by linarith), div_one]
    exact intervalIntegral.integral_congr fun t _ ↦ by field
  have h_count : ∫ t in 1..y, countErrorMixed k η t / t ^ 2 =
      (∫ t in 1..y, (∑ n ∈ Icc 0 ⌊t⌋₊, lambdaMixed k η n) / t ^ 2) - y.log := by
    rw [← h_log, eq_sub_iff_add_eq,
      ← intervalIntegral.integral_add (intervalIntegrable_countErrorMixed_div_sq le_rfl hy)
        (ContinuousOn.intervalIntegrable_of_Icc hy (by fun_prop (disch := assumption)))]
    simp only [countErrorMixed, sub_div, sub_add_cancel]
  have h_sum (r : ℕ) : lambdaMixedSum k η r y =
      (∑ n ∈ Icc 0 ⌊y⌋₊, lambdaMixed k η n / n * n ^ r) / y ^ r := by
    simp [lambdaMixedSum, Icc_eq_cons_Ioc (Nat.zero_le _), ← Icc_add_one_left_eq_Ioc, h_zero]
  have h_div_mul_cancel (n : ℕ) : lambdaMixed k η n / n * n = lambdaMixed k η n :=
    div_mul_cancel_of_imp (by simp +contextual [h_zero])
  rw [primeRemainderMixed, h_count, intervalIntegral.integral_of_le hy, h_sum, h_sum]
  simp only [pow_zero, mul_one, div_one, pow_one, h_div_mul_cancel, h_abel]
  ring

lemma abs_primeRemainderMixed_exp_sub_le (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |primeRemainderMixed k η (rexp v) - primeRemainderMixed k η (rexp u)| ≤
      (4 * Real.log 2 - 1) * (v - u) := by
  have hy : 1 ≤ rexp u := one_le_exp hu
  have hyz : rexp u ≤ rexp v := exp_le_exp.2 huv
  have hy_pos : 0 < rexp u := exp_pos u
  have hz_pos : 0 < rexp v := exp_pos v
  have h_bound (t : ℝ) (ht : t ∈ Set.Ioc (rexp u) (rexp v)) :
      ‖countErrorMixed k η t / t ^ 2‖ ≤ (4 * Real.log 2 - 1) * (1 / t) := by
    have ht_pos : 0 < t := hy_pos.trans ht.1
    calc ‖countErrorMixed k η t / t ^ 2‖
        ≤ (4 * Real.log 2 - 1) * t / t ^ 2 := by
          grw [norm_eq_abs, abs_div, abs_countErrorMixed_le hη_le ht_pos.le,
            abs_of_pos (pow_pos ht_pos 2)]
      _ = (4 * Real.log 2 - 1) * (1 / t) := by field
  have h_int_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (4 * Real.log 2 - 1) * (1 / t)) volume (rexp u) (rexp v) :=
    (ContinuousOn.intervalIntegrable_of_Icc hyz
      (by fun_prop (disch := intro t ht; exact (hy_pos.trans_le ht.1).ne')))
  calc |primeRemainderMixed k η (rexp v) - primeRemainderMixed k η (rexp u)|
      = ‖∫ t in rexp u..rexp v, countErrorMixed k η t / t ^ 2‖ := by
        rw [primeRemainderMixed_eq_integral_countErrorMixed_sub hy,
          primeRemainderMixed_eq_integral_countErrorMixed_sub (hy.trans hyz),
          sub_sub_sub_cancel_right, intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_countErrorMixed_div_sq le_rfl (hy.trans hyz))
            (intervalIntegrable_countErrorMixed_div_sq le_rfl hy), norm_eq_abs]
    _ ≤ ∫ t in rexp u..rexp v, (4 * Real.log 2 - 1) * (1 / t) :=
        intervalIntegral.norm_integral_le_of_norm_le hyz
          (Filter.Eventually.of_forall h_bound) h_int_rhs
    _ = (4 * Real.log 2 - 1) * Real.log (rexp v / rexp u) := by
        rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hy_pos hz_pos]
    _ = (4 * Real.log 2 - 1) * (v - u) := by rw [← Real.exp_sub, Real.log_exp]

/-- **Unconditional power-saving Stage-2 Seam-2 mixed prime ideal theorem (`primeRemainderMixed`):**
for every number field `k`, every real-valued non-principal `η : RayClassCharacter k m`, and every
`c < 1 / 32` (the full Cureton–Thorner half-plane width `1 - 31 / 32`),
`|primeRemainderMixed k η y| ≤ y ^ (-c)` for all large `y`. -/
theorem eventually_abs_primeRemainderMixed_le_rpow
    (hm : m ≠ ⊥)
    (hη_le : ∀ I : Ideal (𝓞 k), ‖η I‖ ≤ 1)
    (hη_im : ∀ v : FinPlace k, (η v.asIdeal).im = 0)
    (hη_nonprin : ¬η.IsPrincipal)
    {c : ℝ} (hc : c < 1 / 32) :
    ∀ᶠ y : ℝ in atTop, |primeRemainderMixed k η y| ≤ y ^ (-c) := by
  let σ₀ : ℝ := (31 / 32 + min 1 (1 - c)) / 2
  have hσ₀_gt : 31 / 32 < σ₀ := by
    dsimp only [σ₀]
    have : 31 / 32 < min 1 (1 - c) := lt_min (by norm_num) (by linarith)
    linarith
  have hσ₀_lt : σ₀ < 1 := by
    dsimp only [σ₀]
    have : min 1 (1 - c) ≤ 1 := min_le_left _ _
    linarith
  have hc_lt : c < 1 - σ₀ := by
    dsimp only [σ₀]
    have : min 1 (1 - c) ≤ 1 - c := min_le_right _ _
    linarith
  have h_each {F : Type} [Field F] [NumberField F] {m₀ : Ideal (𝓞 F)} (hm₀ : m₀ ≠ ⊥)
      (χ : DedekindZetaZeroFree.RayClassCharacter F m₀)
      (hχ_le : ∀ I : Ideal (𝓞 F), ‖χ I‖ ≤ 1) :
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ₀ ≤ s.re →
        entireRayHeckeL F χ s ≠ 0 ∧
          ‖logDeriv (entireRayHeckeL F χ) s‖ ≤ C * Real.log (|s.im| + 2) := by
    obtain ⟨A₀, hA₀⟩ := norm_entireRayHeckeL_le_poly_uniform F
    obtain ⟨L, hL, hnz⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt F hm₀ χ
    have h_poly : ∃ (C₀ : ℝ) (A : ℕ), 0 < C₀ ∧
        ∀ w : ℂ, 31 / 32 ≤ w.re → w.re ≤ 4 → ‖L w‖ ≤ C₀ * (2 + |w.im|) ^ A := by
      refine ⟨((m₀.absNorm : ℝ) + 2) ^ A₀, A₀, by positivity, fun w hw1 hw2 ↦ ?_⟩
      calc ‖L w‖ ≤ ((m₀.absNorm : ℝ) + 3 + |w.im|) ^ A₀ := hA₀ m₀ hm₀ χ L hL w (by linarith) hw2
        _ ≤ (((m₀.absNorm : ℝ) + 2) * (2 + |w.im|)) ^ A₀ := by
            refine pow_le_pow_left₀ (by positivity) ?_ A₀
            nlinarith [abs_nonneg w.im, Nat.cast_nonneg (α := ℝ) m₀.absNorm]
        _ = ((m₀.absNorm : ℝ) + 2) ^ A₀ * (2 + |w.im|) ^ A₀ := mul_pow _ _ _
    obtain ⟨C, hC_pos, hC⟩ :=
      norm_logDeriv_entireRayHeckeL_le_of_re_ge hχ_le hL (by norm_num) (by norm_num) hnz h_poly hσ₀_gt
    refine ⟨C, hC_pos, fun s hs ↦ ?_⟩
    rw [entireRayHeckeL_eq_of_isEntireRayHeckeL hL, add_comm |s.im| 2]
    exact hC s hs
  have hm_1 : Ideal.span {((1 : ℕ) : 𝓞 ℚ)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 one_ne_zero)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := h_each hm_1
    (normRayClassChar ℚ (1 : DirichletCharacter ℂ 1))
    (fun I ↦ by rw [normRayClassChar_apply]; split_ifs <;> [simp; exact (1 : DirichletCharacter ℂ 1).norm_le_one _])
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := h_each hm η hη_le
  let C : ℝ := max C₀ C₁
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  let F : ℂ → ℂ := fun s ↦ logDerivMixed k η s / s
  have h_transform (s : ℂ) (hs : 2 < s.re) : (F s - F 1) / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, (primeRemainderMixed k η (rexp v) : ℂ) * cexp ((1 - s) * v) := by
    simp [F, integral_primeRemainderMixed hm hη_le hη_im hη_nonprin (by linarith),
      ofReal_re_logDerivMixed_one hm hη_le hη_im hη_nonprin]
  set M : ℝ := 8 * C + 2
  have hF_half (s : ℂ) (hs : 1 - (1 - σ₀) ≤ s.re) : DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M := by
    have hs_ge : σ₀ ≤ s.re := by linarith
    have hs_half : 1 / 2 ≤ s.re := by linarith
    have h_norm_ge : 1 / 2 ≤ ‖s‖ := hs_half.trans (re_le_norm s)
    have h_im_le : |s.im| ≤ ‖s‖ := abs_im_le_norm s
    have h_log_nonneg : 0 ≤ Real.log (|s.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have h_log_div : Real.log (|s.im| + 2) / ‖s‖ ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : Real.log (|s.im| + 2) ≤ |s.im| + 1 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |s.im| + 2)]
      linarith
    obtain ⟨h0_ne, h0_le⟩ := hC₀ s hs_ge
    obtain ⟨h1_ne, h1_le⟩ := hC₁ s hs_ge
    have h_an : AnalyticAt ℂ (logDerivMixed k η) s := by
      unfold logDerivMixed
      exact (((analyticAt_entireRayHeckeL k η s).deriv.div
        (analyticAt_entireRayHeckeL k η s) h1_ne).div analyticAt_const
        (Nat.cast_ne_zero.2 Module.finrank_pos.ne')).sub
        ((analyticAt_entireRayHeckeL ℚ _ s).deriv.div
          (analyticAt_entireRayHeckeL ℚ _ s) h0_ne) |>.sub analyticAt_const
    refine ⟨h_an.differentiableAt.fun_div differentiableAt_id (ne_zero_of_re_pos (by linarith)), ?_⟩
    rw [norm_div]
    have h_fin_ge : (1 : ℝ) ≤ Module.finrank ℚ k := mod_cast Module.finrank_pos (R := ℚ) (M := k)
    have h_div_le : ‖logDeriv (entireRayHeckeL k η) s / (Module.finrank ℚ k : ℂ)‖ ≤
        C * Real.log (|s.im| + 2) := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) h_fin_ge).trans
        (h1_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h_log_nonneg))
    have h_num : ‖logDerivMixed k η s‖ ≤ 2 * (C * Real.log (|s.im| + 2)) + 1 := by
      rw [logDerivMixed]
      have h0' : ‖logDeriv (entireRayHeckeL ℚ (normRayClassChar ℚ (1 : DirichletCharacter ℂ 1))) s‖ ≤
          C * Real.log (|s.im| + 2) :=
        h0_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_log_nonneg)
      calc ‖logDeriv (entireRayHeckeL k η) s / (Module.finrank ℚ k : ℂ) -
              logDeriv (entireRayHeckeL ℚ (normRayClassChar ℚ (1 : DirichletCharacter ℂ 1))) s - 1‖
          ≤ ‖logDeriv (entireRayHeckeL k η) s / (Module.finrank ℚ k : ℂ) -
              logDeriv (entireRayHeckeL ℚ (normRayClassChar ℚ (1 : DirichletCharacter ℂ 1))) s‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ ≤ (‖logDeriv (entireRayHeckeL k η) s / (Module.finrank ℚ k : ℂ)‖ +
              ‖logDeriv (entireRayHeckeL ℚ (normRayClassChar ℚ (1 : DirichletCharacter ℂ 1))) s‖) + 1 := by
            rw [norm_one]; gcongr; exact norm_sub_le _ _
        _ ≤ 2 * (C * Real.log (|s.im| + 2)) + 1 := by linarith
    calc ‖logDerivMixed k η s‖ / ‖s‖
        ≤ (2 * (C * Real.log (|s.im| + 2)) + 1) / ‖s‖ :=
          div_le_div_of_nonneg_right h_num (by linarith)
      _ = 2 * C * (Real.log (|s.im| + 2) / ‖s‖) + 1 / ‖s‖ := by ring
      _ ≤ 2 * C * 4 + 1 / (1 / 2) := by gcongr
      _ = M := by dsimp only [M]; ring
  have h_bound : ∀ᶠ v : ℝ in atTop, |primeRemainderMixed k η (rexp v)| ≤ rexp (-c * v) :=
    eventually_abs_le_exp_neg_of_transform (by fun_prop [primeRemainderMixed, lambdaMixedSum])
      (fun u v hu huv _ ↦ abs_primeRemainderMixed_exp_sub_le (fun w ↦ hη_le w.asIdeal) hu huv)
      h_transform (by linarith : 0 < 1 - σ₀) hF_half hc_lt
  filter_upwards [tendsto_log_atTop.eventually h_bound, eventually_gt_atTop 0] with y hy hy_pos
  rw [Real.exp_log hy_pos] at hy
  rwa [Real.rpow_def_of_pos hy_pos, mul_comm (y.log) (-c)]

end IntrinsicMixedPNT

end New

import Mathlib
import Conjectures.TriangleLogSaving.Fb10.Defs
import Conjectures.TriangleLogSaving.Fb10.GrhPrimes
import Conjectures.TriangleLogSaving.Fb10.PrimeAsymp
import Conjectures.TriangleLogSaving.Fb10.Freezing
import Conjectures.TriangleLogSaving.Fb10.MinorArcs
import Conjectures.TriangleLogSaving.Fb10.MajorArcs

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open Finset MeasureTheory Filter
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open LixiangAnalyticNumberTheory.PrimeDistribution

/-- Concrete numerical bounds for `log (4/3)` and `log 2`. -/
lemma log_four_thirds_bounds : (28 / 100 : ℝ) < Real.log (4 / 3) ∧ Real.log (4 / 3) < (29 / 100 : ℝ) := by
  constructor
  · have h1 : ((4 / 3 : ℝ))⁻¹ < (1 - (28 / 100 : ℝ) / 6) ^ 6 := by norm_num
    have h2 : (1 - (28 / 100 : ℝ) / 6) ^ 6 ≤ Real.exp (-(28 / 100 : ℝ)) := by
      calc (1 - (28 / 100 : ℝ) / 6) ^ 6
          ≤ (Real.exp (-((28 / 100 : ℝ) / 6))) ^ 6 := by
            gcongr; linarith [Real.add_one_le_exp (-((28 / 100 : ℝ) / 6))]
        _ = Real.exp (6 * -((28 / 100 : ℝ) / 6)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
        _ = Real.exp (-(28 / 100 : ℝ)) := by ring_nf
    have h3 : ((4 / 3 : ℝ))⁻¹ < Real.exp (-(28 / 100 : ℝ)) := h1.trans_le h2
    rw [Real.exp_neg, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)] at h3
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h3
  · have h1 : (4 / 3 : ℝ) < 1 + (29 / 100 : ℝ) + (29 / 100 : ℝ) ^ 2 / 2 + (29 / 100 : ℝ) ^ 3 / 6 := by
      norm_num
    have h2 : 1 + (29 / 100 : ℝ) + (29 / 100 : ℝ) ^ 2 / 2 + (29 / 100 : ℝ) ^ 3 / 6 ≤
        Real.exp (29 / 100 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 29 / 100 by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_mul] at hsum
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (h1.trans_le h2)

lemma log_two_bounds : (69 / 100 : ℝ) < Real.log 2 ∧ Real.log 2 < (70 / 100 : ℝ) := by
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

set_option maxHeartbeats 400000 in
/-- Singular-series tail bound: `|S(n) - ∑_{q ≤ M} singularTermBinary q n| ≤ 1024 * M^(-1/4) * τ(n)`. -/
theorem abs_singular_tail_le {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) :
    |goldbachBinarySingularSeries n - ∑ q ∈ Finset.Icc 1 M, singularTermBinary q n| ≤
      1024 * (M : ℝ) ^ (-(1 / 4 : ℝ)) * (n.divisors.card : ℝ) := by
  have hsumm : Summable fun q : ℕ => singularTermBinary q n := summable_singularTermBinary hn
  have hsumm_abs : Summable fun q : ℕ => |singularTermBinary q n| := summable_abs_singularTermBinary hn
  have htail_eq : goldbachBinarySingularSeries n - ∑ q ∈ Finset.Icc 1 M, singularTermBinary q n =
      ∑' q : ℕ, (if M < q then singularTermBinary q n else 0) := by
    unfold goldbachBinarySingularSeries
    have hrange : ∑ q ∈ Finset.range (M + 1), singularTermBinary q n =
        ∑ q ∈ Finset.Icc 1 M, singularTermBinary q n := by
      have hu : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext q; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hu, Finset.sum_insert (by simp), singularTermBinary_zero, zero_add]
    rw [← hrange]
    have hsplit := (hsumm.sum_add_tsum_nat_add (M + 1)).symm
    have hshift : ∑' k : ℕ, singularTermBinary (k + (M + 1)) n =
        ∑' q : ℕ, (if M < q then singularTermBinary q n else 0) := by
      have hsumm_if : Summable fun q : ℕ => if M < q then singularTermBinary q n else 0 :=
        hsumm_abs.of_nonneg_of_le (fun q => by split_ifs <;> positivity)
          (fun q => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) |>.of_abs
      have h2 := hsumm_if.sum_add_tsum_nat_add (M + 1)
      have hpre0 : ∑ q ∈ Finset.range (M + 1), (if M < q then singularTermBinary q n else 0) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have : q ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hq)
        simp [not_lt.mpr this]
      rw [hpre0, zero_add] at h2
      rw [← h2]
      refine tsum_congr fun k => ?_
      simp [show M < k + (M + 1) by omega]
    linarith
  rw [htail_eq]
  have hsumm_if_abs : Summable fun q : ℕ => if M < q then |singularTermBinary q n| else 0 :=
    hsumm_abs.of_nonneg_of_le (fun q => by split_ifs <;> positivity)
      (fun q => by split_ifs <;> [exact le_rfl; exact abs_nonneg _])
  have hsumm_if : Summable fun q : ℕ => if M < q then singularTermBinary q n else 0 :=
    hsumm_if_abs.of_norm_bounded (fun q => by split_ifs <;> simp)
  have hnorm_tsum : |∑' q : ℕ, (if M < q then singularTermBinary q n else 0)| ≤
      ∑' q : ℕ, (if M < q then |singularTermBinary q n| else 0) := by
    have h := norm_tsum_le_tsum_norm hsumm_if.norm
    simpa only [Real.norm_eq_abs, apply_ite abs, abs_zero] using h
  refine hnorm_tsum.trans (hsumm_if_abs.tsum_le_of_sum_le fun s => ?_)
  let K := max M (s.sup id)
  have hsub : s ⊆ Finset.Iic K := fun q hq =>
    mem_Iic.mpr (le_max_of_le_right (Finset.le_sup (f := id) hq))
  have hs_le : ∑ q ∈ s, (if M < q then |singularTermBinary q n| else 0) ≤
      ∑ q ∈ (Finset.Ioc M K).filter Squarefree, |singularTermBinary q n| := by
    calc ∑ q ∈ s, (if M < q then |singularTermBinary q n| else 0)
        ≤ ∑ q ∈ Finset.Iic K, (if M < q then |singularTermBinary q n| else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity
      _ = ∑ q ∈ Finset.Ioc M K, |singularTermBinary q n| := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext q; simp only [mem_filter, mem_Iic, mem_Ioc]; tauto
      _ = ∑ q ∈ (Finset.Ioc M K).filter Squarefree, |singularTermBinary q n| := by
          symm
          refine Finset.sum_subset (filter_subset _ _) fun q hq hnsq => ?_
          have hns : ¬ Squarefree q := fun hs => hnsq (mem_filter.mpr ⟨hq, hs⟩)
          have hqne : q ≠ 0 := by have := (mem_Ioc.mp hq).1; omega
          have hmu0 : μ q = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns
          simp [singularTermBinary, hqne, hmu0]
  refine hs_le.trans ?_
  have hsqf_bd : ∀ q ∈ (Finset.Ioc M K).filter Squarefree,
      |singularTermBinary q n| ≤
        256 * ((Nat.gcd q n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((q / Nat.gcd q n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro q hq
    rcases mem_filter.mp hq with ⟨hqI, hsqf⟩
    have hq1 : 1 ≤ q := by have := (mem_Ioc.mp hqI).1; omega
    have hqne : q ≠ 0 := by omega
    set d := Nat.gcd q n
    set m := q / d
    have hd_dvd : d ∣ q := Nat.gcd_dvd_left q n
    have hdm : d * m = q := Nat.mul_div_cancel' hd_dvd
    have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left n hq1
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hq1 hd_dvd) hd1
    have hcop_dm : Nat.Coprime d m := by
      by_contra hnc
      obtain ⟨p, hp, hpd, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      exact absurd (hsqf p (hdm ▸ Nat.mul_dvd_mul hpd hpm)) hp.not_isUnit
    have htot_q : q.totient = d.totient * m.totient := by rw [← hdm, Nat.totient_mul hcop_dm]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hdt_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hmt_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm1
    have hinv_d : 1 / (d.totient : ℝ) ^ 2 ≤ 16 * (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have h1 := rpow_three_quarters_le_four_mul_totient hd1
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      have hpow : ((d : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (d : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      rw [Real.rpow_neg hd_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hpow]
    have hinv_m : 1 / (m.totient : ℝ) ^ 2 ≤ 16 * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have h1 := rpow_three_quarters_le_four_mul_totient hm1
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      have hpow : ((m : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (m : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      rw [Real.rpow_neg hm_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hpow]
    have hram : |(ramanujanSum q (-(n : ℤ))).re| ≤ (d : ℝ) := by
      have h1 := (Complex.abs_re_le_norm _).trans (norm_ramanujanSum_le_gcd hq1 (-(n : ℤ)))
      simpa [d, Int.natAbs_neg, Int.natAbs_natCast, Nat.gcd_comm] using h1
    have hmu : |(μ q : ℝ) ^ 2| ≤ 1 := by
      have : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
      rw [abs_pow]; nlinarith [abs_nonneg (μ q : ℝ)]
    rw [singularTermBinary, ite_eq_right hqne, abs_mul, abs_div, htot_q, Nat.cast_mul, mul_pow,
      abs_of_pos (by positivity : 0 < (d.totient : ℝ) ^ 2 * (m.totient : ℝ) ^ 2)]
    have hd_pow : (d : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ) = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc (d : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ)
          = (d : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (d : ℝ) ^ (-(3 / 2 : ℝ) + 1) := (Real.rpow_add hd_pos _ _).symm
        _ = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
    calc |(μ q : ℝ) ^ 2| / ((d.totient : ℝ) ^ 2 * (m.totient : ℝ) ^ 2) * |(ramanujanSum q (-(n : ℤ))).re|
        ≤ (1 / ((d.totient : ℝ) ^ 2 * (m.totient : ℝ) ^ 2)) * (d : ℝ) :=
          mul_le_mul (div_le_div_of_nonneg_right hmu (by positivity)) hram (abs_nonneg _) (by positivity)
      _ = (1 / (d.totient : ℝ) ^ 2) * (1 / (m.totient : ℝ) ^ 2) * (d : ℝ) := by ring
      _ ≤ (16 * (d : ℝ) ^ (-(3 / 2 : ℝ))) * (16 * (m : ℝ) ^ (-(3 / 2 : ℝ))) * (d : ℝ) := by gcongr
      _ = 256 * ((d : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ)) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
      _ = 256 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hd_pow]
  have hreindex : ∑ q ∈ (Finset.Ioc M K).filter Squarefree,
        256 * ((Nat.gcd q n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((q / Nat.gcd q n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      ∑ d ∈ n.divisors, 256 * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑ m ∈ Finset.Ioc (M / d) K, (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
    let pairSet : Finset (ℕ × ℕ) :=
      n.divisors.biUnion fun d => (Finset.Ioc (M / d) K).image fun m => (d, m)
    have hsum_pair : ∑ x ∈ pairSet, 256 * (x.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (x.2 : ℝ) ^ (-(3 / 2 : ℝ)) =
        ∑ d ∈ n.divisors, 256 * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ m ∈ Finset.Ioc (M / d) K, (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), Finset.mul_sum]
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases mem_image.mp hx2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    rw [← hsum_pair]
    have himg_sub : ((Finset.Ioc M K).filter Squarefree).image (fun q => (Nat.gcd q n, q / Nat.gcd q n)) ⊆
        pairSet := by
      intro x hx
      rcases mem_image.mp hx with ⟨q, hq, rfl⟩
      rcases mem_filter.mp hq with ⟨hqI, _⟩
      obtain ⟨hqM, hqK⟩ := mem_Ioc.mp hqI
      set d := Nat.gcd q n
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n (by omega)
      have hd_mem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q n, by omega⟩
      have hm_gt : M / d < q / d := by
        rw [Nat.div_lt_iff_lt_mul hd_pos]
        have hdm : q / d * d = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q n)
        rw [hdm]; exact hqM
      have hm_le : q / d ≤ K := (Nat.div_le_self q d).trans hqK
      exact mem_biUnion.mpr ⟨d, hd_mem, mem_image.mpr ⟨q / d, mem_Ioc.mpr ⟨hm_gt, hm_le⟩, rfl⟩⟩
    have hinj : Set.InjOn (fun q => (Nat.gcd q n, q / Nat.gcd q n))
        (((Finset.Ioc M K).filter Squarefree) : Set ℕ) := by
      intro q₁ _ q₂ _ heq
      have h1 : Nat.gcd q₁ n = Nat.gcd q₂ n := congrArg Prod.fst heq
      have h2 : q₁ / Nat.gcd q₁ n = q₂ / Nat.gcd q₂ n := congrArg Prod.snd heq
      have hm1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left q₁ n)
      have hm2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left q₂ n)
      rw [← hm1, ← hm2, h2, h1]
    calc ∑ q ∈ (Finset.Ioc M K).filter Squarefree, _
        = ∑ x ∈ ((Finset.Ioc M K).filter Squarefree).image (fun q => (Nat.gcd q n, q / Nat.gcd q n)),
            256 * (x.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (x.2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ x ∈ pairSet, 256 * (x.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (x.2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h32 : (-3 / 2 : ℝ) = -(3 / 2 : ℝ) := by norm_num
  have h12 : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
  have hd_term : ∀ d ∈ n.divisors,
      256 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ m ∈ Finset.Ioc (M / d) K, (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        1024 * (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    by_cases hsmall : (d : ℝ) ≤ Real.sqrt (M : ℝ)
    · have hd_le_M : d ≤ M := by
        have hsqM : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
          rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
        exact_mod_cast hsmall.trans hsqM
      have hMd1 : 1 ≤ M / d := Nat.div_pos hd_le_M hd1
      have htail := sum_Ioc_rpow_neg_three_halves_le hMd1 K
      rw [h32, h12] at htail
      have hMd_ge : (M : ℝ) / (2 * (d : ℝ)) ≤ ((M / d : ℕ) : ℝ) := by
        have h1 : M < (M / d + 1) * d := by
          have := Nat.lt_div_mul_add (a := M) (b := d) hd1
          linarith [show (M / d + 1) * d = M / d * d + d by ring]
        have h2 : M ≤ 2 * (M / d) * d := by
          have : M / d + 1 ≤ 2 * (M / d) := by omega
          have : (M / d + 1) * d ≤ 2 * (M / d) * d := Nat.mul_le_mul_right d this
          omega
        rw [div_le_iff₀ (by positivity)]
        have h2R : (M : ℝ) ≤ 2 * ((M / d : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast h2
        linarith
      have hinv_Md : ((M / d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (d : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h1 : ((M / d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((M : ℝ) / (2 * (d : ℝ))) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hMd_ge (by norm_num))
        have h2 : ((M : ℝ) / (2 * (d : ℝ))) ^ (-(1 / 2 : ℝ)) =
            (2 : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.div_rpow hM_pos.le (by positivity), inv_div,
            Real.mul_rpow (by norm_num) hd_pos.le, Real.rpow_neg hM_pos.le, div_eq_mul_inv]
        have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        calc ((M / d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := h1.trans_eq h2
          _ ≤ 2 * (d : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
      have hd_cancel : (d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hd_pos]; norm_num
      have hM_mono : (M : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      calc 256 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ m ∈ Finset.Ioc (M / d) K, (m : ℝ) ^ (-(3 / 2 : ℝ))
          ≤ 256 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * ((M / d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by gcongr
        _ ≤ 256 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * (2 * (d : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-(1 / 2 : ℝ)))) := by
            gcongr
        _ = 1024 * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 2 : ℝ)) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
        _ = 1024 * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hd_cancel, mul_one]
        _ ≤ 1024 * (M : ℝ) ^ (-(1 / 4 : ℝ)) := by gcongr
    · push Not at hsmall
      have hsum3 : ∑ m ∈ Finset.Ioc (M / d) K, (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
        have hsubK : Finset.Ioc (M / d) K ⊆ insert 1 (Finset.Ioc 1 K) := by
          intro m hm
          obtain ⟨h1, h2⟩ := mem_Ioc.mp hm
          by_cases hm1 : m = 1
          · rw [hm1]; exact mem_insert_self 1 _
          · have hm_pos : 0 < m := (Nat.zero_le (M / d)).trans_lt h1
            exact mem_insert_of_mem (mem_Ioc.mpr ⟨by omega, h2⟩)
        have htail1 := sum_Ioc_rpow_neg_three_halves_le le_rfl K
        rw [h32, h12] at htail1
        calc ∑ m ∈ Finset.Ioc (M / d) K, (m : ℝ) ^ (-(3 / 2 : ℝ))
            ≤ ∑ m ∈ insert 1 (Finset.Ioc 1 K), (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubK fun _ _ _ => by positivity
          _ = 1 + ∑ m ∈ Finset.Ioc 1 K, (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [Finset.sum_insert (by simp)]; simp
          _ ≤ 1 + 2 * ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
          _ = 3 := by norm_num
      have hd_bd : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg hd_pos.le, Real.rpow_neg hM_pos.le]
        refine inv_anti₀ (by positivity) ?_
        calc (M : ℝ) ^ (1 / 4 : ℝ) = (Real.sqrt (M : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le]; norm_num
          _ ≤ (d : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (Real.sqrt_nonneg _) hsmall.le (by norm_num)
      calc 256 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ m ∈ Finset.Ioc (M / d) K, (m : ℝ) ^ (-(3 / 2 : ℝ))
          ≤ 256 * (M : ℝ) ^ (-(1 / 4 : ℝ)) * 3 := by gcongr
        _ ≤ 1024 * (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
            have : 0 ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
            linarith
  calc ∑ q ∈ (Finset.Ioc M K).filter Squarefree, |singularTermBinary q n|
      ≤ ∑ q ∈ (Finset.Ioc M K).filter Squarefree,
          256 * ((Nat.gcd q n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((q / Nat.gcd q n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum hsqf_bd
    _ ≤ ∑ d ∈ n.divisors, 256 * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ m ∈ Finset.Ioc (M / d) K, (m : ℝ) ^ (-(3 / 2 : ℝ)) := hreindex
    _ ≤ ∑ _d ∈ n.divisors, 1024 * (M : ℝ) ^ (-(1 / 4 : ℝ)) := Finset.sum_le_sum hd_term
    _ = (n.divisors.card : ℝ) * (1024 * (M : ℝ) ^ (-(1 / 4 : ℝ))) := by simp [nsmul_eq_mul]
    _ = 1024 * (M : ℝ) ^ (-(1 / 4 : ℝ)) * (n.divisors.card : ℝ) := by ring

end
end Fb10

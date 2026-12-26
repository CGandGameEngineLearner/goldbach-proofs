import Mathlib
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Upper09
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.TotientBound
import Conjectures.Oeis.A002145.Mod4Singular
import Conjectures.Oeis.A002145.PoissonZeroSum
import Conjectures.Oeis.A002145.TailPoissonBound

/- Mod-4 ternary Goldbach analytic circle method for all N >= 10^18 with N % 4 = 3,
   using wave1(α) = (wave(α) - I * wave(α + 1/4)) / 2, Poisson-Fubini χ/χ̄ pairing
   (PoissonZeroSum + TailPoissonBound), and Helfgott2013CompleteTernaryGoldbachAndFourPrimes
   (Upper01..09, TotientBound). Apache License 2.0. -/

noncomputable section
open Real MeasureTheory Finset Filter ArithmeticFunction TernaryGoldbach GoldbachEnergy GoldbachSingular
open scoped ArithmeticFunction Topology Interval ArithmeticFunction.Moebius

namespace A002145Analytic

open A002145Poisson TernaryGoldbach.Explicit

def Triple1 (n : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ,
    p₁.Prime ∧ p₁ % 4 = 1 ∧
    p₂.Prime ∧ p₂ % 4 = 1 ∧
    p₃.Prime ∧ p₃ % 4 = 1 ∧
    n = p₁ + p₂ + p₃

def amp1 (N : ℝ) (n : ℕ) : ℝ := if n % 4 = 1 then amp N n else 0
def waveMod1 (N α : ℝ) : ℂ := ∑' n : ℕ, (amp1 N n : ℂ) * e (n * α)
def wave1 (N α : ℝ) : ℂ := (wave N α - Complex.I * wave N (α + 1 / 4)) / 2

def Qmaj1 (N : ℝ) : ℝ := 6 * (Real.log N) ^ 2
def rad1 (N : ℝ) (q : ℕ) : ℝ := 20 * Real.log N / ((q.totient : ℝ) * N)

def centralArcs1 (N : ℝ) : Set ℝ :=
  ⋃ r : {r : ℚ // (r.den : ℝ) ≤ Qmaj1 N},
    Set.Icc ((r.val : ℝ) - rad1 N r.val.den) ((r.val : ℝ) + rad1 N r.val.den)

def minorArcs1 (N : ℝ) : Set ℝ := Set.Ioc (0 : ℝ) 1 \ centralArcs1 N

theorem measurable_minorArcs1 (N : ℝ) : MeasurableSet (minorArcs1 N) :=
  measurableSet_Ioc.diff (MeasurableSet.iUnion fun _ => measurableSet_Icc)

theorem log_1e18 {N : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N) : (41.44 : ℝ) ≤ Real.log N := by
  have h18 : (41.44 : ℝ) ≤ Real.log ((10 : ℝ) ^ 18) := by
    rw [Real.log_pow]
    have h1 : (41.44 / 18 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact exp_le_pow_taylor (41.44 / 18) 2 (41.44 / 18 - 2) 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact h18.trans (Real.log_le_log (by positivity) hn)

theorem amp1_nonneg (N : ℝ) (n : ℕ) : 0 ≤ amp1 N n := by
  unfold amp1; split_ifs
  · exact mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
  · exact le_rfl

theorem amp1_le_amp (N : ℝ) (n : ℕ) : amp1 N n ≤ amp N n := by
  unfold amp1; split_ifs
  · exact le_rfl
  · exact mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le

theorem amp1_summable (N : ℝ) (hn : 0 < N) : Summable (amp1 N) :=
  (amp_summable N hn).of_nonneg_of_le (amp1_nonneg N) (amp1_le_amp N)

theorem continuous_waveMod1 (N : ℝ) (hn : 0 < N) : Continuous (waveMod1 N) := by
  apply continuous_tsum (u := amp1 N)
  · intro n; exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  · exact amp1_summable N hn
  · intro n α; simp [norm_e, Real.norm_eq_abs, abs_of_nonneg (amp1_nonneg N n)]

theorem waveMod1_add_int (N α : ℝ) (k : ℤ) : waveMod1 N (α + k) = waveMod1 N α := by
  unfold waveMod1; congr 1; ext n
  have hk : e ((n : ℝ) * (k : ℝ)) = 1 := by
    rw [e, show 2 * (π : ℂ) * Complex.I * (((n : ℝ) * (k : ℝ) : ℝ) : ℂ) = (n * k : ℤ) * (2 * π * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (n * k)
  rw [mul_add, e_add, hk, mul_one]

theorem wave1_add_int (N α : ℝ) (k : ℤ) : wave1 N (α + k) = wave1 N α := by
  unfold wave1
  rw [wave_add_int N α k, show α + (k : ℝ) + 1 / 4 = (α + 1 / 4) + (k : ℝ) by ring, wave_add_int N _ k]

theorem continuous_wave1 (N : ℝ) (hn : 0 < N) : Continuous (wave1 N) := by
  have hc : Continuous (wave N) := by
    apply continuous_tsum (u := amp N)
    · intro n; exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
    · exact amp_summable N hn
    · intro n α; simp [norm_e, Real.norm_eq_abs]
      exact le_of_eq (abs_of_nonneg (mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le))
  exact (hc.sub (continuous_const.mul (hc.comp (continuous_id.add continuous_const)))).div_const 2

private theorem e_quarter_pow (n : ℕ) :
    (1 - Complex.I * e ((n : ℝ) / 4)) / 2 =
      if n % 4 = 1 then 1
      else if n % 4 = 3 then 0
      else if n % 4 = 0 then (1 - Complex.I) / 2
      else (1 + Complex.I) / 2 := by
  have h4 : e ((n : ℝ) / 4) = Complex.I ^ n := by
    have hi : Complex.I = e (1 / 4 : ℝ) := by
      rw [e, show 2 * (π : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) = ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hi]; unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h4]
  have hcyc : Complex.I ^ n = Complex.I ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4]
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [hcyc]
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> simp [h, pow_succ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem norm_waveMod1_sub_wave1 {N : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N) (α : ℝ) :
    ‖waveMod1 N α - wave1 N α‖ ≤ 2 * Real.log N := by
  have hN0 : 0 < N := by linarith
  have hs : Summable fun n : ℕ => (amp N n : ℂ) * e (n * α) :=
    Summable.of_norm_bounded (amp_summable N hN0) fun n => by
      simp [norm_e, Real.norm_eq_abs]
      exact le_of_eq (abs_of_nonneg (mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le))
  have hs4 : Summable fun n : ℕ => (amp N n : ℂ) * e (n * (α + 1 / 4)) :=
    Summable.of_norm_bounded (amp_summable N hN0) fun n => by
      simp [norm_e, Real.norm_eq_abs]
      exact le_of_eq (abs_of_nonneg (mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le))
  have hs1 : Summable fun n : ℕ => (amp1 N n : ℂ) * e (n * α) :=
    Summable.of_norm_bounded (amp1_summable N hN0) fun n => by
      simp [norm_e, Real.norm_eq_abs, abs_of_nonneg (amp1_nonneg N n)]
  have hw1 : wave1 N α = ∑' n : ℕ, ((amp N n : ℂ) * ((1 - Complex.I * e ((n : ℝ) / 4)) / 2)) * e (n * α) := by
    unfold wave1 wave
    rw [← tsum_mul_left, ← hs.tsum_sub (hs4.mul_left Complex.I), ← tsum_div_const]
    congr 1; ext n; rw [mul_add, e_add]; ring
  rw [waveMod1, hw1, ← hs1.tsum_sub]
  · let evenAmp (n : ℕ) : ℝ := if 2 ∣ n then amp N n else 0
    have hpt (n : ℕ) :
        ‖(amp1 N n : ℂ) * e (n * α) -
          (amp N n : ℂ) * ((1 - Complex.I * e ((n : ℝ) / 4)) / 2) * e (n * α)‖ ≤ evenAmp n := by
      rw [← sub_mul, norm_mul, norm_e, mul_one, e_quarter_pow]
      by_cases h1 : n % 4 = 1
      · have hnd : ¬ 2 ∣ n := by omega
        simp [amp1, evenAmp, h1, hnd]
      by_cases h3 : n % 4 = 3
      · have hnd : ¬ 2 ∣ n := by omega
        simp [amp1, evenAmp, h3, hnd]
      · have h2 : 2 ∣ n := by omega
        have ha0 : 0 ≤ amp N n := mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
        have hb : ‖(1 - Complex.I) / 2‖ ≤ 1 ∧ ‖(1 + Complex.I) / 2‖ ≤ 1 := by
          constructor <;> apply le_of_sq_le_sq _ (by norm_num) <;>
            (rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num)
        simp only [amp1, h1, ↓reduceIte, Complex.ofReal_zero, zero_sub, norm_neg, evenAmp, h2,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
        split_ifs
        · exact mul_le_of_le_one_right ha0 hb.1
        · exact mul_le_of_le_one_right ha0 hb.2
    have hamp_nn : ∀ n : ℕ, 0 ≤ amp N n := fun n => mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
    have hsE : Summable evenAmp :=
      (amp_summable N hN0).of_nonneg_of_le
        (fun n => by dsimp only [evenAmp]; split_ifs <;> [exact hamp_nn n; exact le_rfl])
        (fun n => by dsimp only [evenAmp]; split_ifs <;> [exact le_rfl; exact hamp_nn n])
    have hsub : ∀ n : ℕ, evenAmp n ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
      intro n hn; unfold evenAmp amp at hn; split_ifs at hn with h2
      · have hL : Λ n ≠ 0 := by intro h0; simp [h0] at hn
        obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hL)
        have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)).symm
        exact ⟨k, hk, by rw [hp2]⟩
      · exact absurd rfl hn
    have hbound : Summable (fun k : ℕ => amp N (2 ^ (k + 1))) :=
      (amp_summable N hN0).comp_injective fun a b h => by
        have := Nat.pow_right_injective (by decide : 1 < 2) h; omega
    have hle_tsum : ∑' n : ℕ, evenAmp n ≤ ∑' k : ℕ, amp N (2 ^ (k + 1)) := by
      refine hsE.tsum_le_of_sum_range_le fun M => ?_
      have heq_f : ∑ n ∈ range M, evenAmp n =
          ∑ n ∈ (range M).filter (fun n => ∃ k < M, n = 2 ^ (k + 1)), evenAmp n := by
        symm; apply sum_subset (filter_subset _ _); intro n hn hnf; by_contra hne
        obtain ⟨k, hk, rfl⟩ := hsub n hne
        exact hnf (mem_filter.mpr ⟨hn, k - 1, by have := Nat.lt_two_pow_self (n := k); have := mem_range.mp hn; omega,
          by congr 1; omega⟩)
      rw [heq_f]
      have hinj : Set.InjOn (fun k : ℕ => 2 ^ (k + 1)) (range M) := fun a _ b _ h => by
        have := Nat.pow_right_injective (by decide : 1 < 2) h; omega
      calc ∑ n ∈ (range M).filter (fun n => ∃ k < M, n = 2 ^ (k + 1)), evenAmp n
          ≤ ∑ n ∈ (range M).filter (fun n => ∃ k < M, n = 2 ^ (k + 1)), amp N n :=
            sum_le_sum fun n _ => by unfold evenAmp; split_ifs <;> [exact le_rfl; exact hamp_nn n]
        _ ≤ ∑ n ∈ (range M).image (fun k => 2 ^ (k + 1)), amp N n :=
            sum_le_sum_of_subset_of_nonneg (fun n hn => by
              rcases (mem_filter.mp hn).2 with ⟨k, hk, rfl⟩
              exact mem_image.mpr ⟨k, mem_range.mpr hk, rfl⟩)
              (fun _ _ _ => hamp_nn _)
        _ = ∑ k ∈ range M, amp N (2 ^ (k + 1)) := sum_image hinj
        _ ≤ ∑' k : ℕ, amp N (2 ^ (k + 1)) := hbound.sum_le_tsum _ (fun _ _ => hamp_nn _)
    have htsum_pow2 : ∑' k : ℕ, amp N (2 ^ (k + 1)) ≤ 2 * Real.log N := by
      refine hbound.tsum_le_of_sum_range_le fun M => ?_
      have hterm (k : ℕ) : amp N (2 ^ (k + 1)) = Real.log 2 * Real.exp (-((2 : ℝ) ^ (k + 1) / N)) := by
        unfold amp; rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k + 1 ≠ 0),
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]; push_cast; ring
      simp_rw [hterm, ← mul_sum]
      rw [← sum_filter_add_sum_filter_not (range M) (fun k => (2 : ℝ) ^ (k + 1) ≤ N)]
      have h1 : ∑ k ∈ (range M).filter (fun k => (2 : ℝ) ^ (k + 1) ≤ N),
            Real.exp (-((2 : ℝ) ^ (k + 1) / N)) ≤ Real.log N / Real.log 2 := by
        have hc : ((range M).filter (fun k => (2 : ℝ) ^ (k + 1) ≤ N)).card ≤ Nat.log 2 ⌊N⌋₊ := by
          calc _ ≤ (range (Nat.log 2 ⌊N⌋₊)).card := card_le_card fun k hk =>
                mem_range.mpr (by
                  have hpk : 2 ^ (k + 1) ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast (mem_filter.mp hk).2)
                  have := Nat.le_log_of_pow_le (by decide) hpk
                  omega)
            _ = _ := card_range _
        calc _ ≤ (((range M).filter (fun k => (2 : ℝ) ^ (k + 1) ≤ N)).card : ℝ) := by
              calc _ ≤ ∑ _k ∈ (range M).filter (fun k => (2 : ℝ) ^ (k + 1) ≤ N), (1 : ℝ) :=
                    sum_le_sum fun _ _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
                _ = _ := by simp
          _ ≤ (Nat.log 2 ⌊N⌋₊ : ℝ) := by exact_mod_cast hc
          _ ≤ Real.log N / Real.log 2 := by
              rw [le_div_iff₀ (Real.log_pos (by norm_num))]
              have hp1 : (2 : ℝ) ^ Nat.log 2 ⌊N⌋₊ ≤ (⌊N⌋₊ : ℝ) := by
                exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne'
              have hp : (2 : ℝ) ^ Nat.log 2 ⌊N⌋₊ ≤ N := hp1.trans (Nat.floor_le hN0.le)
              have hl := Real.log_le_log (by positivity) hp; rwa [Real.log_pow] at hl
      have h2 : ∑ k ∈ (range M).filter (fun k => ¬((2 : ℝ) ^ (k + 1) ≤ N)),
            Real.exp (-((2 : ℝ) ^ (k + 1) / N)) ≤ 2 := by
        let k₀ := Nat.log 2 ⌊N⌋₊
        have hge (k : ℕ) (hk : ¬((2 : ℝ) ^ (k + 1) ≤ N)) : k₀ ≤ k := by
          by_contra hlt
          have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ k₀ :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k + 1 ≤ k₀)
          have hp1 : (2 : ℝ) ^ k₀ ≤ (⌊N⌋₊ : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne'
          exact hk (hpow.trans (hp1.trans (Nat.floor_le hN0.le)))
        have hterm' (k : ℕ) (hk : ¬((2 : ℝ) ^ (k + 1) ≤ N)) :
            Real.exp (-((2 : ℝ) ^ (k + 1) / N)) ≤ (1 / 2 : ℝ) ^ (k - k₀) := by
          have hlt : N < (2 : ℝ) ^ (k₀ + 1) :=
            (Nat.lt_floor_add_one N).trans_le (by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) _)
          have hbig : (2 : ℝ) ^ (k - k₀) ≤ (2 : ℝ) ^ (k + 1) / N := by
            rw [le_div_iff₀ hN0]
            calc (2 : ℝ) ^ (k - k₀) * N ≤ (2 : ℝ) ^ (k - k₀) * (2 : ℝ) ^ (k₀ + 1) := by gcongr
              _ = (2 : ℝ) ^ (k + 1) := by rw [← pow_add]; congr 1; have := hge k hk; omega
          calc _ ≤ Real.exp (-((2 : ℝ) ^ (k - k₀))) := Real.exp_le_exp.mpr (neg_le_neg hbig)
            _ ≤ Real.exp (-((k - k₀ : ℕ) : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast (Nat.lt_two_pow_self (n := k - k₀)).le))
            _ = (Real.exp (-1)) ^ (k - k₀) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ (1 / 2 : ℝ) ^ (k - k₀) := pow_le_pow_left₀ (Real.exp_pos _).le
                (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])) _
        have hinj : Set.InjOn (fun k => k - k₀) ((range M).filter (fun k => ¬((2 : ℝ) ^ (k + 1) ≤ N))) :=
          fun a ha b hb h => by
            dsimp only at h
            have ha' := hge a (mem_filter.mp ha).2
            have hb' := hge b (mem_filter.mp hb).2
            omega
        calc _ ≤ ∑ k ∈ (range M).filter (fun k => ¬((2 : ℝ) ^ (k + 1) ≤ N)), (1 / 2 : ℝ) ^ (k - k₀) :=
              sum_le_sum fun k hk => hterm' k (mem_filter.mp hk).2
          _ = ∑ j ∈ ((range M).filter (fun k => ¬((2 : ℝ) ^ (k + 1) ≤ N))).image (fun k => k - k₀), (1 / 2 : ℝ) ^ j := (sum_image hinj).symm
          _ ≤ ∑ j ∈ range M, (1 / 2 : ℝ) ^ j := sum_le_sum_of_subset_of_nonneg (fun j hj => by
              obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; exact mem_range.mpr (by have := mem_range.mp (mem_filter.mp hk).1; omega))
              (fun _ _ _ => by positivity)
          _ ≤ 2 := by
              rw [geom_sum_eq (by norm_num), show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
              linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M by positivity]
      have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have hlogN : (41.44 : ℝ) ≤ Real.log N := log_1e18 hn
      have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hlog2.le
      have hmul : Real.log 2 * (Real.log N / Real.log 2 + 2) = Real.log N + 2 * Real.log 2 := by field_simp [hlog2.ne']
      rw [hmul] at this; linarith [Real.log_two_lt_d9]
    have hns : Summable fun n : ℕ =>
        ‖(amp1 N n : ℂ) * e (n * α) - (amp N n : ℂ) * ((1 - Complex.I * e ((n : ℝ) / 4)) / 2) * e (n * α)‖ :=
      hsE.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
    exact (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum hpt hsE).trans (hle_tsum.trans htsum_pow2))
  · exact Summable.of_norm_bounded (amp_summable N hN0) fun n => by
      have hamp0 : 0 ≤ amp N n := mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
      rw [norm_mul, norm_e, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hamp0]
      apply mul_le_of_le_one_right hamp0
      rw [norm_div, Complex.norm_ofNat, div_le_one (by norm_num)]
      calc ‖1 - Complex.I * e ((n : ℝ) / 4)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * e ((n : ℝ) / 4)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_mul, Complex.norm_I, norm_e]; norm_num

/-- Elementary prime-power factor lower bound: `2 * φ(p^k)^2 ≥ p^k` for every prime `p` and `k ≥ 1`. -/
private theorem phi_sq_prime_pow_ge_half {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ^ k ≤ 2 * (p ^ k).totient ^ 2 := by
  rw [Nat.totient_prime_pow hp hk]
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : (p - 1) ^ 2 * 2 ≥ p := by zify [show 1 ≤ p by omega]; nlinarith
  have h2 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := by
    rw [sq]; exact Nat.le_mul_self _
  have hpk : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ]; congr 1; omega
  calc p ^ k = p ^ (k - 1) * p := hpk
    _ ≤ (p ^ (k - 1)) ^ 2 * (2 * (p - 1) ^ 2) := Nat.mul_le_mul h2 (by linarith)
    _ = 2 * (p ^ (k - 1) * (p - 1)) ^ 2 := by ring

private theorem totient_2357_bounds :
    (∀ k : ℕ, 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 ∧ (2 ≤ k → 2 ^ k ≤ (2 ^ k).totient ^ 2) ∧
      (3 ≤ k → 2 * 2 ^ k ≤ (2 ^ k).totient ^ 2) ∧ (4 ≤ k → 4 * 2 ^ k ≤ (2 ^ k).totient ^ 2) ∧
      (5 ≤ k → 8 * 2 ^ k ≤ (2 ^ k).totient ^ 2) ∧ (6 ≤ k → 16 * 2 ^ k ≤ (2 ^ k).totient ^ 2)) ∧
    (∀ k : ℕ, 3 ^ k ≤ (3 ^ k).totient ^ 2 ∧ (1 ≤ k → 4 * 3 ^ k ≤ 3 * (3 ^ k).totient ^ 2) ∧
      (2 ≤ k → 4 * 3 ^ k ≤ (3 ^ k).totient ^ 2) ∧ (3 ≤ k → 12 * 3 ^ k ≤ (3 ^ k).totient ^ 2) ∧
      (4 ≤ k → 36 * 3 ^ k ≤ (3 ^ k).totient ^ 2)) ∧
    (∀ k : ℕ, 5 ^ k ≤ (5 ^ k).totient ^ 2 ∧ (1 ≤ k → 16 * 5 ^ k ≤ 5 * (5 ^ k).totient ^ 2) ∧
      (2 ≤ k → 16 * 5 ^ k ≤ (5 ^ k).totient ^ 2)) ∧
    (∀ k : ℕ, 7 ^ k ≤ (7 ^ k).totient ^ 2 ∧ (1 ≤ k → 36 * 7 ^ k ≤ 7 * (7 ^ k).totient ^ 2) ∧
      (2 ≤ k → 36 * 7 ^ k ≤ (7 ^ k).totient ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases k with | zero => simp | succ k => exact phi_sq_prime_pow_ge_half Nat.prime_two (by omega)
    · intro hk; rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; norm_num
      rw [show (2 : ℕ) ^ k = 2 ^ (k - 2) * 2 ^ 2 by rw [← pow_add, Nat.sub_add_cancel hk] ]
      have : 2 ^ (k - 2) ≤ (2 ^ (k - 2)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      have : (2 : ℕ) ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
      nlinarith
    · intro hk; rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; norm_num
      rw [show (2 : ℕ) ^ k = 2 ^ (k - 3) * 2 ^ 3 by rw [← pow_add, Nat.sub_add_cancel hk] ]
      have : 2 ^ (k - 3) ≤ (2 ^ (k - 3)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      have : (2 : ℕ) ^ (k - 1) = 4 * 2 ^ (k - 3) := by rw [show 4 = 2^2 by decide, ← pow_add]; congr 1; omega
      nlinarith
    · intro hk; rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; norm_num
      rw [show (2 : ℕ) ^ k = 2 ^ (k - 4) * 2 ^ 4 by rw [← pow_add, Nat.sub_add_cancel hk] ]
      have : 2 ^ (k - 4) ≤ (2 ^ (k - 4)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      have : (2 : ℕ) ^ (k - 1) = 8 * 2 ^ (k - 4) := by rw [show 8 = 2^3 by decide, ← pow_add]; congr 1; omega
      nlinarith
    · intro hk; rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; norm_num
      rw [show (2 : ℕ) ^ k = 2 ^ (k - 5) * 2 ^ 5 by rw [← pow_add, Nat.sub_add_cancel hk] ]
      have : 2 ^ (k - 5) ≤ (2 ^ (k - 5)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      have : (2 : ℕ) ^ (k - 1) = 16 * 2 ^ (k - 5) := by rw [show 16 = 2^4 by decide, ← pow_add]; congr 1; omega
      nlinarith
    · intro hk; rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; norm_num
      rw [show (2 : ℕ) ^ k = 2 ^ (k - 6) * 2 ^ 6 by rw [← pow_add, Nat.sub_add_cancel hk] ]
      have : 2 ^ (k - 6) ≤ (2 ^ (k - 6)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      have : (2 : ℕ) ^ (k - 1) = 32 * 2 ^ (k - 6) := by rw [show 32 = 2^5 by decide, ← pow_add]; congr 1; omega
      nlinarith
  · intro k; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases k with
      | zero => simp
      | succ k =>
        rw [Nat.totient_prime_pow (by decide) (by omega)]; norm_num
        have h1 : 3 ^ k ≤ (3 ^ k) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
        rw [pow_succ]; nlinarith
    · intro hk; rw [Nat.totient_prime_pow (by decide) hk]; norm_num
      rw [show (3 : ℕ) ^ k = 3 * 3 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk] ]
      have : 3 ^ (k - 1) ≤ (3 ^ (k - 1)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      nlinarith
    · intro hk; rw [Nat.totient_prime_pow (by decide) (by omega)]; norm_num
      rw [show (3 : ℕ) ^ k = 9 * 3 ^ (k - 2) by rw [show 9 = 3^2 by decide, ← pow_add]; congr 1; omega]
      have : (3 : ℕ) ^ (k - 1) = 3 * 3 ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
      have : 3 ^ (k - 2) ≤ (3 ^ (k - 2)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      nlinarith
    · intro hk; rw [Nat.totient_prime_pow (by decide) (by omega)]; norm_num
      rw [show (3 : ℕ) ^ k = 27 * 3 ^ (k - 3) by rw [show 27 = 3^3 by decide, ← pow_add]; congr 1; omega]
      have : (3 : ℕ) ^ (k - 1) = 9 * 3 ^ (k - 3) := by rw [show 9 = 3^2 by decide, ← pow_add]; congr 1; omega
      have : 3 ^ (k - 3) ≤ (3 ^ (k - 3)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      nlinarith
    · intro hk; rw [Nat.totient_prime_pow (by decide) (by omega)]; norm_num
      rw [show (3 : ℕ) ^ k = 81 * 3 ^ (k - 4) by rw [show 81 = 3^4 by decide, ← pow_add]; congr 1; omega]
      have : (3 : ℕ) ^ (k - 1) = 27 * 3 ^ (k - 4) := by rw [show 27 = 3^3 by decide, ← pow_add]; congr 1; omega
      have : 3 ^ (k - 4) ≤ (3 ^ (k - 4)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      nlinarith
  · intro k; refine ⟨?_, ?_, ?_⟩
    · cases k with
      | zero => simp
      | succ k =>
        rw [Nat.totient_prime_pow (by decide) (by omega)]; norm_num
        have h1 : 5 ^ k ≤ (5 ^ k) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
        rw [pow_succ]; nlinarith
    · intro hk; rw [Nat.totient_prime_pow (by decide) hk]; norm_num
      rw [show (5 : ℕ) ^ k = 5 * 5 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk] ]
      have : 5 ^ (k - 1) ≤ (5 ^ (k - 1)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      nlinarith
    · intro hk; rw [Nat.totient_prime_pow (by decide) (by omega)]; norm_num
      rw [show (5 : ℕ) ^ k = 25 * 5 ^ (k - 2) by rw [show 25 = 5^2 by decide, ← pow_add]; congr 1; omega]
      have : (5 : ℕ) ^ (k - 1) = 5 * 5 ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
      have : 5 ^ (k - 2) ≤ (5 ^ (k - 2)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      nlinarith
  · intro k; refine ⟨?_, ?_, ?_⟩
    · cases k with
      | zero => simp
      | succ k =>
        rw [Nat.totient_prime_pow (by decide) (by omega)]; norm_num
        have h1 : 7 ^ k ≤ (7 ^ k) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
        rw [pow_succ]; nlinarith
    · intro hk; rw [Nat.totient_prime_pow (by decide) hk]; norm_num
      rw [show (7 : ℕ) ^ k = 7 * 7 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk] ]
      have : 7 ^ (k - 1) ≤ (7 ^ (k - 1)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      nlinarith
    · intro hk; rw [Nat.totient_prime_pow (by decide) (by omega)]; norm_num
      rw [show (7 : ℕ) ^ k = 49 * 7 ^ (k - 2) by rw [show 49 = 7^2 by decide, ← pow_add]; congr 1; omega]
      have : (7 : ℕ) ^ (k - 1) = 7 * 7 ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
      have : 7 ^ (k - 2) ≤ (7 ^ (k - 2)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      nlinarith

/-- Elementary bound `9 * q ≤ 2 * q.totient^2` for all `q ≥ 61` (only 20 exceptions ≤ 60). -/
theorem phi_sq_ge_nine_halves {q : ℕ} (hq : 61 ≤ q) : 9 * q ≤ 2 * q.totient ^ 2 := by
  by_cases hbig : 2331 ≤ q
  · have := phi_ratio q hbig; omega
  · have hodd_sq : ∀ n : ℕ, 0 < n → Odd n → n ≤ n.totient ^ 2 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn0 hodd
        by_cases h1 : n = 1
        · subst h1; simp
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
        have hp3 : 3 ≤ p := by
          have := hp.two_le; by_contra h; have hp2 : p = 2 := by omega
          subst hp2
          have := Nat.odd_iff.mp hodd; omega
        set k := n.factorization p
        have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp hn0.ne' hpd
        set m := n / p ^ k
        have hnm : n = p ^ k * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
        have hm0 : 0 < m := Nat.div_pos (Nat.le_of_dvd hn0 (Nat.ordProj_dvd n p)) (pow_pos hp.pos k)
        have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn0.ne').pow_left k
        have hpk : p ^ k ≤ (p ^ k).totient ^ 2 := by
          rw [Nat.totient_prime_pow hp hk]
          have h1' : p ≤ (p - 1) ^ 2 := by zify [show 1 ≤ p by omega]; nlinarith
          have h2' : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
          calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ]; congr 1; omega
            _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul h2' h1'
            _ = _ := by ring
        have hmo : Odd m := by
          have := Nat.odd_iff.mp hodd; rw [hnm] at this
          rw [Nat.odd_iff]; by_contra he; have : 2 ∣ p ^ k * m := dvd_mul_of_dvd_right (by omega) _; omega
        have hm_lt : m < n := by have : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega); nlinarith
        rw [hnm, Nat.totient_mul hcop, mul_pow]
        exact Nat.mul_le_mul hpk (ih m hm_lt hm0 hmo)
    have h2_all : ∀ n : ℕ, 0 < n → n ≤ 2 * n.totient ^ 2 := by
      intro n hn0
      set a := n.factorization 2; set m := n / 2 ^ a
      have hnm : n = 2 ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)).symm
      have hm0 : 0 < m := Nat.div_pos (Nat.le_of_dvd hn0 (Nat.ordProj_dvd n 2)) (pow_pos (by decide) a)
      have hcop : Nat.Coprime (2 ^ a) m := (Nat.coprime_ordCompl Nat.prime_two hn0.ne').pow_left a
      have hmo : Odd m := by
        rw [Nat.odd_iff]; by_contra he
        have h2m : 2 ∣ m := by omega
        have hne : 2 ^ (a + 1) ∣ n := by rw [hnm, pow_succ]; exact mul_dvd_mul_left _ h2m
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0.ne').mp hne
        omega
      rw [hnm, Nat.totient_mul hcop, mul_pow]
      by_cases ha : a = 0
      · rw [ha]; simp; linarith [hodd_sq m hm0 hmo]
      · have h1 := phi_sq_prime_pow_ge_half Nat.prime_two (by omega : 1 ≤ a)
        have h2 := hodd_sq m hm0 hmo
        nlinarith
    by_cases h11 : ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ∣ q
    · obtain ⟨p, hp, hp11, hpq⟩ := h11
      set k := q.factorization p
      have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpq
      set r := q / p ^ k
      have hqr : q = p ^ k * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd q p)).symm
      have hr0 : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd q p)) (pow_pos hp.pos k)
      have hcop : Nat.Coprime (p ^ k) r := (Nat.coprime_ordCompl hp (by omega)).pow_left k
      have hpk : 9 * p ^ k ≤ (p ^ k).totient ^ 2 := by
        rw [Nat.totient_prime_pow hp hk]
        have h1' : 9 * p ≤ (p - 1) ^ 2 := by zify [show 1 ≤ p by omega]; nlinarith
        have h2' : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
        have hpk_eq : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
        calc 9 * p ^ k = p ^ (k - 1) * (9 * p) := by rw [hpk_eq]; ring
          _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul h2' h1'
          _ = (p ^ (k - 1) * (p - 1)) ^ 2 := (mul_pow _ _ 2).symm
      rw [hqr, Nat.totient_mul hcop, mul_pow]
      calc 9 * (p ^ k * r) = (9 * p ^ k) * r := by ring
        _ ≤ (p ^ k).totient ^ 2 * (2 * r.totient ^ 2) := Nat.mul_le_mul hpk (h2_all r hr0)
        _ = 2 * ((p ^ k).totient ^ 2 * r.totient ^ 2) := by ring
    · -- Only prime factors 2, 3, 5, 7! Direct case analysis on exponents a, b, c, d!
      push_neg at h11
      set a := q.factorization 2
      set b := q.factorization 3
      set c := q.factorization 5
      set d := q.factorization 7
      have hfac : q = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
        have hprod := Nat.prod_factorization_pow_eq_self (show q ≠ 0 by omega)
        have hsub : q.primeFactors ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
          intro p hp
          obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
          have hp2 : 2 ≤ p := hpr.two_le
          have hp11 : p < 11 := by by_contra h; exact h11 p hpr (by omega) hpd
          interval_cases p <;> (try norm_num at hpr) <;> simp_all
        have hsupp : q.factorization.support ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
          rwa [Nat.support_factorization]
        have hpeq : q.factorization.prod (· ^ ·) = ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), p ^ q.factorization p :=
          Finset.prod_subset hsupp (fun p _ hp => by
            dsimp; rw [Finsupp.notMem_support_iff.mp hp, pow_zero])
        have hfin : ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), p ^ q.factorization p =
            2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
          simp [Finset.prod_insert, a, b, c, d, mul_assoc]
        exact hprod.symm.trans (hpeq.trans hfin)
      have hcop2357 : (2 ^ a).Coprime (3 ^ b) ∧ (2 ^ a * 3 ^ b).Coprime (5 ^ c) ∧
          (2 ^ a * 3 ^ b * 5 ^ c).Coprime (7 ^ d) := by
        refine ⟨(by decide : Nat.Coprime 2 3).pow _ _,
          ((by decide : Nat.Coprime 2 5).pow _ _).mul_left ((by decide : Nat.Coprime 3 5).pow _ _),
          (((by decide : Nat.Coprime 2 7).pow _ _).mul_left ((by decide : Nat.Coprime 3 7).pow _ _)).mul_left
            ((by decide : Nat.Coprime 5 7).pow _ _)⟩
      have hphi : q.totient = (2 ^ a).totient * (3 ^ b).totient * (5 ^ c).totient * (7 ^ d).totient := by
        rw [hfac, Nat.totient_mul hcop2357.2.2, Nat.totient_mul hcop2357.2.1, Nat.totient_mul hcop2357.1]
      obtain ⟨hf2, hf3, hf5, hf7⟩ := totient_2357_bounds
      rw [hphi, hfac]
      have ha_lt : a ≤ 11 := by
        by_contra h; push Not at h
        have : 2 ^ 12 ≤ q := by
          calc 2 ^ 12 ≤ 2 ^ a := pow_le_pow_right₀ (by decide) h
            _ ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_right _ (by positivity)
            _ ≤ 2 ^ a * 3 ^ b * 5 ^ c := Nat.le_mul_of_pos_right _ (by positivity)
            _ ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := Nat.le_mul_of_pos_right _ (by positivity)
            _ = q := hfac.symm
        omega
      have hb_lt : b ≤ 7 := by
        by_contra h; push Not at h; have : 3 ^ 8 ≤ q := by rw [hfac]; calc 3 ^ 8 ≤ 3 ^ b := pow_le_pow_right₀ (by decide) h
          _ ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_left _ (by positivity)
          _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity) |> fun h' => h'.trans (Nat.le_mul_of_pos_right _ (by positivity))
        omega
      have hc_lt : c ≤ 4 := by
        by_contra h; push Not at h; have : 5 ^ 5 ≤ q := by rw [hfac]; calc 5 ^ 5 ≤ 5 ^ c := pow_le_pow_right₀ (by decide) h
          _ ≤ 2 ^ a * 3 ^ b * 5 ^ c := Nat.le_mul_of_pos_left _ (by positivity)
          _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      have hd_lt : d ≤ 3 := by
        by_contra h; push Not at h; have : 7 ^ 4 ≤ q := by rw [hfac]; calc 7 ^ 4 ≤ 7 ^ d := pow_le_pow_right₀ (by decide) h
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
        omega
      -- Clean multiplicative split!
      by_cases hd2 : 2 ≤ d
      · have m1 := Nat.mul_le_mul (hf2 a).1 (hf3 b).1
        have m2 := Nat.mul_le_mul m1 (hf5 c).1
        have m3 := Nat.mul_le_mul m2 ((hf7 d).2.2 hd2)
        have heq1 : (2 * (2 ^ a).totient ^ 2 * (3 ^ b).totient ^ 2) * (5 ^ c).totient ^ 2 * (7 ^ d).totient ^ 2 =
            2 * ((2 ^ a).totient * (3 ^ b).totient * (5 ^ c).totient * (7 ^ d).totient) ^ 2 := by ring
        have heq2 : 2 ^ a * 3 ^ b * 5 ^ c * (36 * 7 ^ d) = 36 * (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) := by ring
        omega
      by_cases hc2 : 2 ≤ c
      · have m1 := Nat.mul_le_mul (hf2 a).1 (hf3 b).1
        have m2 := Nat.mul_le_mul m1 ((hf5 c).2.2 hc2)
        have m3 := Nat.mul_le_mul m2 (hf7 d).1
        have heq1 : (2 * (2 ^ a).totient ^ 2 * (3 ^ b).totient ^ 2) * (5 ^ c).totient ^ 2 * (7 ^ d).totient ^ 2 =
            2 * ((2 ^ a).totient * (3 ^ b).totient * (5 ^ c).totient * (7 ^ d).totient) ^ 2 := by ring
        have heq2 : 2 ^ a * 3 ^ b * (16 * 5 ^ c) * 7 ^ d = 16 * (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) := by ring
        omega
      by_cases ha5 : 5 ≤ a
      · have m1 := Nat.mul_le_mul ((hf2 a).2.2.2.2.1 ha5) (hf3 b).1
        have m2 := Nat.mul_le_mul m1 (hf5 c).1
        have m3 := Nat.mul_le_mul m2 (hf7 d).1
        have heq1 : ((2 ^ a).totient ^ 2 * (3 ^ b).totient ^ 2) * (5 ^ c).totient ^ 2 * (7 ^ d).totient ^ 2 =
            ((2 ^ a).totient * (3 ^ b).totient * (5 ^ c).totient * (7 ^ d).totient) ^ 2 := by ring
        have heq2 : (8 * 2 ^ a) * 3 ^ b * 5 ^ c * 7 ^ d = 8 * (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) := by ring
        omega
      by_cases hb3 : 3 ≤ b
      · have m1 := Nat.mul_le_mul (hf2 a).1 ((hf3 b).2.2.2.1 hb3)
        have m2 := Nat.mul_le_mul m1 (hf5 c).1
        have m3 := Nat.mul_le_mul m2 (hf7 d).1
        have heq1 : (2 * (2 ^ a).totient ^ 2 * (3 ^ b).totient ^ 2) * (5 ^ c).totient ^ 2 * (7 ^ d).totient ^ 2 =
            2 * ((2 ^ a).totient * (3 ^ b).totient * (5 ^ c).totient * (7 ^ d).totient) ^ 2 := by ring
        have heq2 : 2 ^ a * (12 * 3 ^ b) * 5 ^ c * 7 ^ d = 12 * (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) := by ring
        omega
      -- Remaining finite box: a ≤ 4, b ≤ 2, c ≤ 1, d ≤ 1 (only 5*3*2*2 = 60 cases!!)!
      interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
        (try (norm_num at hfac; omega)) <;> decide +kernel

theorem norm_ratAmp1_le {q b : ℕ} (hq : 0 < q) (hcop : Nat.Coprime b q) :
    ‖ratAmp1 q b‖ ≤ 1 / (q.totient : ℝ) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hmu : ∀ k : ℕ, ‖(μ k : ℂ)‖ ≤ 1 := fun k => by
    have : |μ k| ≤ 1 := by
      by_cases h : Squarefree k
      · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; norm_num
    rw [Complex.norm_intCast]; exact_mod_cast this
  have hmu4 : ∀ k : ℕ, μ (4 * k) = 0 := fun k => by
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree; intro hs; have := hs 2 ⟨k, by ring⟩; norm_num at this
  rcases shiftDen_cases hq hcop with ⟨_, hd, _⟩ | ⟨hq2, hd, _⟩ | ⟨hq8, hd, _⟩ | ⟨hq4, _, hd, hφq⟩ | ⟨hq4, _, hd, hφq⟩
  · unfold ratAmp1; dsimp only; rw [hd, hmu4]; simp only [Int.cast_zero, zero_div, mul_zero, sub_zero, norm_div, Complex.norm_ofNat, Complex.norm_natCast]
    calc ‖(μ q : ℂ)‖ / (q.totient : ℝ) / 2 ≤ 1 / (q.totient : ℝ) / 2 := by gcongr; exact hmu q
      _ ≤ 1 / (q.totient : ℝ) := by linarith [one_div_pos.mpr hφ]
  · unfold ratAmp1; dsimp only; rw [hd, show 2 * q = 4 * (q / 2) by omega, hmu4]; simp only [Int.cast_zero, zero_div, mul_zero, sub_zero, norm_div, Complex.norm_ofNat, Complex.norm_natCast]
    calc ‖(μ q : ℂ)‖ / (q.totient : ℝ) / 2 ≤ 1 / (q.totient : ℝ) / 2 := by gcongr; exact hmu q
      _ ≤ 1 / (q.totient : ℝ) := by linarith [one_div_pos.mpr hφ]
  · unfold ratAmp1; dsimp only; rw [hd, show q = 4 * (q / 4) by omega, hmu4]; simp
  · unfold ratAmp1; dsimp only; rw [show q = 4 * (q / 4) by omega, hmu4]; simp only [Int.cast_zero, zero_div, zero_sub, norm_div, Complex.norm_ofNat, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
    have hφ' : ((shiftDen (4 * (q / 4)) b).totient : ℝ) = ((4 * (q / 4)).totient : ℝ) / 2 := by
      have heq : 4 * (q / 4) = q := by omega
      rw [heq]
      have hcast : (q.totient : ℝ) = 2 * ((shiftDen q b).totient : ℝ) := by exact_mod_cast hφq
      linarith
    have hφ_ne : ((4 * (q / 4)).totient : ℝ) ≠ 0 := by rw [show 4 * (q / 4) = q by omega]; exact hφ.ne'
    rw [hφ']
    calc ‖(μ (shiftDen (4 * (q / 4)) b) : ℂ)‖ / (((4 * (q / 4)).totient : ℝ) / 2) / 2
        = ‖(μ (shiftDen (4 * (q / 4)) b) : ℂ)‖ / ((4 * (q / 4)).totient : ℝ) := by field_simp [hφ_ne]
      _ ≤ 1 / ((4 * (q / 4)).totient : ℝ) := by gcongr; exact hmu _
  · unfold ratAmp1; dsimp only; rw [show q = 4 * (q / 4) by omega, hmu4]; simp only [Int.cast_zero, zero_div, zero_sub, norm_div, Complex.norm_ofNat, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
    have hφ' : ((shiftDen (4 * (q / 4)) b).totient : ℝ) = ((4 * (q / 4)).totient : ℝ) / 2 := by
      have heq : 4 * (q / 4) = q := by omega
      rw [heq]
      have hcast : (q.totient : ℝ) = 2 * ((shiftDen q b).totient : ℝ) := by exact_mod_cast hφq
      linarith
    have hφ_ne : ((4 * (q / 4)).totient : ℝ) ≠ 0 := by rw [show 4 * (q / 4) = q by omega]; exact hφ.ne'
    rw [hφ']
    calc ‖(μ (shiftDen (4 * (q / 4)) b) : ℂ)‖ / (((4 * (q / 4)).totient : ℝ) / 2) / 2
        = ‖(μ (shiftDen (4 * (q / 4)) b) : ℂ)‖ / ((4 * (q / 4)).totient : ℝ) := by field_simp [hφ_ne]
      _ ≤ 1 / ((4 * (q / 4)).totient : ℝ) := by gcongr; exact hmu _

def principalWave1 (N : ℝ) (q b : ℕ) (β : ℝ) : ℂ :=
  ratAmp1 q b * ((1 : ℂ) / centralDen (1 / N) β)

theorem principalWave1_eq_pair {N : ℝ} {q b : ℕ} (β : ℝ) :
    principalWave1 N q b β =
      (principalWave N q β - Complex.I * principalWave N (shiftDen q b) β) / 2 := by
  unfold principalWave1 ratAmp1 principalWave centralDen; push_cast; simp only [div_eq_mul_inv]; ring

theorem norm_principalWave1_le {N : ℝ} (hn : 0 < N) {q b : ℕ} (hq : 0 < q) (hcop : Nat.Coprime b q) (β : ℝ) :
    ‖principalWave1 N q b β‖ ≤ (N / (q.totient : ℝ)) / ‖twistRate (N * β)‖ := by
  unfold principalWave1
  have hv : twistRate (N * β) = centralDen (1 / N) β * (N : ℂ) := by
    unfold twistRate centralDen
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp [hNC]
  have hden : ‖centralDen (1 / N) β‖ = ‖twistRate (N * β)‖ / N := by
    rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, mul_div_cancel_right₀ _ hn.ne']
  rw [norm_mul, norm_div, norm_one, hden]
  have htw : 0 < ‖twistRate (N * β)‖ := lt_of_lt_of_le zero_lt_one (twist_norm_bounds _).1
  calc ‖ratAmp1 q b‖ * (1 / (‖twistRate (N * β)‖ / N))
      ≤ (1 / (q.totient : ℝ)) * (1 / (‖twistRate (N * β)‖ / N)) := by gcongr; exact norm_ratAmp1_le hq hcop
    _ = _ := by field_simp [hn.ne', htw.ne', (show (q.totient : ℝ) ≠ 0 by exact_mod_cast (Nat.totient_pos.mpr hq).ne')]

theorem disjoint_windows1 {N : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N) {r s : ℚ} (hrs : r ≠ s)
    (hr : (r.den : ℝ) ≤ Qmaj1 N) (hs : (s.den : ℝ) ≤ Qmaj1 N) :
    Disjoint (Set.Icc ((r : ℝ) - rad1 N r.den) ((r : ℝ) + rad1 N r.den))
             (Set.Icc ((s : ℝ) - rad1 N s.den) ((s : ℝ) + rad1 N s.den)) := by
  have hN0 : 0 < N := by linarith
  have hL := log_1e18 hn
  have hdist : 1 / ((r.den : ℝ) * s.den) ≤ |(r : ℝ) - s| := GoldbachEnergy.rat_distance_lower hrs
  have hgap (q : ℕ) (hq : 0 < q) (hql : (q : ℝ) ≤ Qmaj1 N) :
      rad1 N q < 1 / (2 * (q : ℝ) * Qmaj1 N) := by
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hq_rat : (q : ℝ) / (q.totient : ℝ) ≤ 60 * Real.log N := by
      by_cases h61 : 61 ≤ q
      · have hsq : (9 : ℝ) * q ≤ 2 * (q.totient : ℝ) ^ 2 := by exact_mod_cast phi_sq_ge_nine_halves h61
        have h1 : (q : ℝ) ^ 2 ≤ (60 * Real.log N * q.totient) ^ 2 := by
          unfold Qmaj1 at hql; nlinarith
        exact (div_le_iff₀ hφ).mpr (le_of_sq_le_sq h1 (by positivity))
      · have h1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
        rw [div_le_iff₀ hφ]; nlinarith [show (q : ℝ) ≤ 60 by exact_mod_cast (by omega : q ≤ 60)]
    have hprod : 40 * Real.log N * ((q : ℝ) / q.totient) * Qmaj1 N ≤ 14400 * (Real.log N) ^ 4 := by
      unfold Qmaj1
      calc _ ≤ 40 * Real.log N * (60 * Real.log N) * (6 * (Real.log N) ^ 2) := by gcongr
        _ = _ := by ring
    have hN_big : 14400 * (Real.log N) ^ 4 < N := by
      have hsc : (Real.log N) ^ 3 / Real.exp (Real.log N / 2) ≤ 41.44 ^ 3 / Real.exp (41.44 / 2) :=
        l3_exp_anti (by norm_num) hL
      have he : (996000000 : ℝ) ≤ Real.exp (41.44 / 2) :=
        exp_ge_pow_taylor _ 20 0.72 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h1 : (Real.log N) ^ 3 ≤ Real.exp (Real.log N / 2) := by
        have := (div_le_iff₀ (Real.exp_pos _)).mp (hsc.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he))
        nlinarith [Real.exp_pos (Real.log N / 2)]
      have h2 : 14400 * Real.log N < Real.exp (Real.log N / 2) := by
        have hl : Real.log (14400 * Real.log N) < Real.log N / 2 := by
          have hsub := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < Real.log N) (by norm_num : (0 : ℝ) < 41.44))
          have hc : Real.log (14400 * 41.44 : ℝ) ≤ 14 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            exact exp_ge_pow_taylor 14 14 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hmul : Real.log (14400 * Real.log N) = Real.log (14400 * 41.44) + Real.log (Real.log N / 41.44) := by
            rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
          have hdiv_step : Real.log N / 41.44 + 13 < Real.log N / 2 := by
            have hL41' : (41.44 : ℝ) ≤ Real.log N := hL
            linarith [show Real.log N / 41.44 ≤ Real.log N / 40 by
              exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)]
          rw [hmul]; linarith
        have he' := Real.exp_lt_exp.mpr hl; rwa [Real.exp_log (by positivity)] at he'
      have hNeq : Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2) = N := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_log hN0
      calc 14400 * (Real.log N) ^ 4 = (14400 * Real.log N) * (Real.log N) ^ 3 := by ring
        _ ≤ (14400 * Real.log N) * Real.exp (Real.log N / 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ < Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2) := mul_lt_mul_of_pos_right h2 (Real.exp_pos _)
        _ = N := hNeq
    have hQ0 : 0 < Qmaj1 N := by unfold Qmaj1; positivity
    have hq0R : (0 : ℝ) < q := by exact_mod_cast hq
    unfold rad1; rw [div_lt_div_iff₀ (mul_pos hφ hN0) (by positivity)]
    have hmul := mul_lt_mul_of_pos_left (hprod.trans_lt hN_big) hφ
    have hqeq : (q.totient : ℝ) * (40 * Real.log N * ((q : ℝ) / q.totient) * Qmaj1 N) =
        20 * Real.log N * (2 * (q : ℝ) * Qmaj1 N) := by field_simp [hφ.ne']; ring
    linarith
  have hsum : rad1 N r.den + rad1 N s.den < 1 / ((r.den : ℝ) * s.den) := by
    have hrp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have hsp : (0 : ℝ) < s.den := by exact_mod_cast s.pos
    have hQ1 : 1 / (2 * (r.den : ℝ) * Qmaj1 N) ≤ 1 / (2 * (r.den : ℝ) * s.den) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hQ2 : 1 / (2 * (s.den : ℝ) * Qmaj1 N) ≤ 1 / (2 * (r.den : ℝ) * s.den) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    linarith [hgap r.den r.pos hr, hgap s.den s.pos hs,
      show 1 / (2 * (r.den : ℝ) * s.den) + 1 / (2 * (r.den : ℝ) * s.den) = 1 / ((r.den : ℝ) * s.den) by ring]
  rw [Set.disjoint_left]; intro x hx hy
  have : |(r : ℝ) - s| ≤ rad1 N r.den + rad1 N s.den := abs_le.mpr ⟨by linarith [hx.1, hx.2, hy.1, hy.2], by linarith [hx.1, hx.2, hy.1, hy.2]⟩
  linarith

theorem principal1_on_minor {N α : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N) (hα : α ∈ minorArcs1 N) (r : ℚ) :
    let q := r.den
    let b := (r.num.emod q).toNat
    ‖principalWave1 N q b (α - r)‖ ≤ 0.0375 * N / Real.log N := by
  have hn0 : 0 < N := by linarith
  have hL := log_1e18 hn
  have hL0 : 0 < Real.log N := by linarith
  set q := r.den; set b := (r.num.emod q).toNat
  have hq : 0 < q := r.pos
  have hcop : Nat.Coprime b q := by
    have hb_eq : (b : ℤ) = r.num % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))
    have h1 : b.gcd q = r.num.natAbs.gcd q := by
      have hg := Int.gcd_emod r.num (q : ℤ)
      rw [← hb_eq] at hg
      simpa [Int.gcd] using hg
    rw [Nat.coprime_iff_gcd_eq_one, h1]
    exact r.reduced
  by_cases hqsmall : (q : ℝ) ≤ Qmaj1 N
  · have hfar : rad1 N q < |α - r| := by
      by_contra hle; push Not at hle
      exact hα.2 (Set.mem_iUnion.mpr ⟨⟨r, hqsmall⟩, by rw [abs_le] at hle; constructor <;> linarith⟩)
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hδ : 20 * Real.log N / q.totient < |N * (α - r)| := by
      rw [abs_mul, abs_of_pos hn0]
      exact (show 20 * Real.log N / q.totient = N * rad1 N q by unfold rad1; field_simp [hn0.ne', hφ.ne']) ▸
        mul_lt_mul_of_pos_left hfar hn0
    have htw : 2 * π * (20 * Real.log N / q.totient) ≤ ‖twistRate (N * (α - r))‖ := by
      have h := Complex.abs_im_le_norm (twistRate (N * (α - r)))
      have him : |(twistRate (N * (α - r))).im| = 2 * π * |N * (α - r)| := by
        simp [twistRate, abs_mul, abs_of_pos Real.pi_pos]
      rw [him] at h
      exact (mul_le_mul_of_nonneg_left hδ.le (by positivity)).trans h
    refine (norm_principalWave1_le hn0 hq hcop (α - r)).trans ?_
    calc (N / q.totient) / ‖twistRate (N * (α - r))‖
        ≤ (N / q.totient) / (2 * π * (20 * Real.log N / q.totient)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) htw
      _ = (1 / (40 * π)) * N / Real.log N := by field_simp [hφ.ne']; ring
      _ ≤ 0.0375 * N / Real.log N := by gcongr; rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_d6]
  · have hqbig : 6 * (Real.log N) ^ 2 < (q : ℝ) := lt_of_not_ge hqsmall
    have hq_ge : 2331 ≤ q := by exact_mod_cast (show (2331 : ℝ) ≤ q by nlinarith)
    have hφq : 26.8 * Real.log N ≤ (q.totient : ℝ) := by
      have h := (show (120 : ℝ) * q < (q.totient : ℝ) ^ 2 by exact_mod_cast phi_ratio q hq_ge)
      nlinarith [show (0 : ℝ) < q.totient by exact_mod_cast Nat.totient_pos.mpr hq]
    have htw1 : 1 ≤ ‖twistRate (N * (α - r))‖ := (twist_norm_bounds _).1
    refine (norm_principalWave1_le hn0 hq hcop (α - r)).trans ((div_le_self (by positivity) htw1).trans ?_)
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq) hL0]; nlinarith

/-- Extra non-critical-line error budget per primitive conductor `d` (s=0, u=1, left line, unit). -/
def extraBudget (d : ℕ) (N δ : ℝ) : ℝ :=
  (Real.log (BP d 0 / 0.355) / Real.log 5) * ‖Complex.log (N : ℂ) - Complex.log (twistRate δ)‖ +
  contourBudget (DN d) N δ / (2 * π) + 7 +
  (3.0 * Real.log (max 1 d : ℝ) + 16.0)

/-- Conjugation symmetry of Dirichlet L-functions: `χ⁻¹.LFunction (conj s) = conj (χ.LFunction s)`. -/
private theorem LFunction_inv_conj {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) (s : ℂ) :
    (χ⁻¹).LFunction (starRingEnd ℂ s) = starRingEnd ℂ (χ.LFunction s) := by
  have hχi : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
  have hdiff1 : Differentiable ℂ (fun z : ℂ => (χ⁻¹).LFunction (starRingEnd ℂ (starRingEnd ℂ z))) := by
    simpa using DirichletCharacter.differentiable_LFunction hχi
  have hdiff2 : Differentiable ℂ (fun z : ℂ => starRingEnd ℂ ((χ⁻¹).LFunction (starRingEnd ℂ z))) := by
    intro z
    have h := (DirichletCharacter.differentiable_LFunction hχi (starRingEnd ℂ z)).conj_conj
    simpa [Function.comp_def, starRingEnd_self_apply] using h
  have heq_right : ∀ z : ℂ, 1 < z.re → starRingEnd ℂ ((χ⁻¹).LFunction (starRingEnd ℂ z)) = χ.LFunction z := by
    intro z hz
    have hzc : 1 < (starRingEnd ℂ z).re := by simpa using hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hzc, DirichletCharacter.LFunction_eq_LSeries χ hz,
      LSeries, LSeries, Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    rw [LSeries.term_def, LSeries.term_def]; split_ifs with h0
    · simp
    · have harg : (n : ℂ).arg ≠ π := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
        exact Real.pi_ne_zero.symm
      have hpow_c : starRingEnd ℂ ((n : ℂ) ^ starRingEnd ℂ z) = (n : ℂ) ^ z := by
        have := (Complex.cpow_conj (n : ℂ) (starRingEnd ℂ z) harg).symm
        simpa [starRingEnd_self_apply] using this
      rw [map_div₀, hpow_c]
      congr 1
      · by_cases hu : IsUnit (n : ZMod d)
        · have hn : ‖χ (n : ZMod d)‖ = 1 := by
            have h1 := DirichletCharacter.norm_le_one χ (n : ZMod d)
            have h2 := DirichletCharacter.norm_le_one χ⁻¹ (n : ZMod d)
            have hm : χ (n : ZMod d) * χ⁻¹ (n : ZMod d) = 1 := by
              rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
            have : ‖χ (n : ZMod d)‖ * ‖χ⁻¹ (n : ZMod d)‖ = 1 := by rw [← norm_mul, hm, norm_one]
            nlinarith [norm_nonneg (χ (n : ZMod d)), norm_nonneg (χ⁻¹ (n : ZMod d))]
          have hmul : χ (n : ZMod d) * starRingEnd ℂ (χ (n : ZMod d)) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
          have hinv : χ⁻¹ (n : ZMod d) = starRingEnd ℂ (χ (n : ZMod d)) := by
            have h1 : χ (n : ZMod d) * χ⁻¹ (n : ZMod d) = 1 := by
              rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
            have hne : χ (n : ZMod d) ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
            exact mul_left_cancel₀ hne (h1.trans hmul.symm)
          rw [hinv, starRingEnd_self_apply]
        · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, RingHom.map_zero]
  have hall : (fun z : ℂ => starRingEnd ℂ ((χ⁻¹).LFunction (starRingEnd ℂ z))) = χ.LFunction := by
    have ha1 : AnalyticOnNhd ℂ (fun z : ℂ => starRingEnd ℂ ((χ⁻¹).LFunction (starRingEnd ℂ z))) Set.univ :=
      fun z _ => hdiff2.analyticAt z
    have ha2 : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
      fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
    have hev : (fun z : ℂ => starRingEnd ℂ ((χ⁻¹).LFunction (starRingEnd ℂ z))) =ᶠ[𝓝 (2 : ℂ)] χ.LFunction := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (2 : ℂ) ∈ {b : ℂ | 1 < b.re} by norm_num)]
        with z hz using heq_right z hz
    exact funext fun z => ha1.eqOn_of_preconnected_of_eventuallyEq ha2 isPreconnected_univ (Set.mem_univ 2) hev (Set.mem_univ z)
  have h1 := congrArg (fun f : ℂ → ℂ => starRingEnd ℂ (f s)) hall
  simpa using h1

private theorem critical_pair_gamma_le {u z : ℂ} (hre : u.re = 1 / 2) (hz : z ≠ 0) :
    ‖Complex.Gamma u * z ^ (-u)‖ + ‖Complex.Gamma (starRingEnd ℂ u) * z ^ (-(starRingEnd ℂ u))‖ ≤
      (Real.sqrt (2 * π) / Real.sqrt ‖z‖) *
        (Real.exp (-(π * |u.im| / 2) + z.arg * u.im) + Real.exp (-(π * |u.im| / 2) - z.arg * u.im)) := by
  let t : ℝ := u.im
  have hu1 : u = critical t := by apply Complex.ext <;> simp [critical, hre, t]
  have hu2 : starRingEnd ℂ u = critical (-t) := by apply Complex.ext <;> simp [critical, hre, t]
  have g1 : ‖Complex.Gamma u * z ^ (-u)‖ ≤
      (Real.sqrt (2 * π) / Real.sqrt ‖z‖) * Real.exp (-(π * |t| / 2) + z.arg * t) := by
    rw [hu1]; exact critical_gamma_signed t hz
  have g2 : ‖Complex.Gamma (starRingEnd ℂ u) * z ^ (-(starRingEnd ℂ u))‖ ≤
      (Real.sqrt (2 * π) / Real.sqrt ‖z‖) * Real.exp (-(π * |t| / 2) - z.arg * t) := by
    rw [hu2]
    have h := critical_gamma_signed (-t) hz
    rw [abs_neg, mul_neg, ← sub_eq_add_neg] at h
    exact h
  exact (add_le_add g1 g2).trans_eq (by rw [← mul_add])

private theorem char_sum_exp_bound {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1) (hd2 : 2 ≤ d)
    (grh : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    (S : Finset ℂ) (T : ℝ) (ang' angHi' C' : ℝ)
    (hS : S ⊆ zerosRect χ T) (hprop : ∀ u ∈ S, u ≠ 0 ∧ u.re = 1 / 2)
    (ha' : 0 < ang') (hle' : ang' ≤ angHi') (hC'0 : 0 < C') (hC' : C' ≤ poisCLo angHi') :
    ∑ u ∈ S, (multRect χ T u : ℝ) * Real.exp (-ang' * |u.im|) ≤
      (2 / (ang' * C')) * (0.66 + (1 / 2) * Real.log ((d : ℝ) * (1 / ang' + 3) / (2 * π))) := by
  have hdiv : ∀ u ∈ S, multRect χ T u = analyticOrderNatAt (DirichletCharacter.completedLFunction χ) u := by
    intro u hu
    have hf := DirichletCharacter.differentiable_LFunction hχ
    have huB : u ∈ Metric.closedBall (2 : ℂ) (RT T) := by
      have hlt := (mem_zerosIn (mem_filter.mp (hS hu)).1).1
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [norm_nonneg (u - 2)]
    have h1 : multRect χ T u = analyticOrderNatAt χ.LFunction u := by
      rw [multRect, divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
        (fun w _ => hf.analyticAt w : AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall 2 (RT T))) huB]
      cases hk : analyticOrderAt χ.LFunction u <;> simp [analyticOrderNatAt, hk]
    rw [h1]
    have hre0 : 0 < u.re := by linarith [(hprop u hu).2]
    have hGne : DirichletCharacter.gammaFactor χ u ≠ 0 := by
      rcases χ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hGan : AnalyticAt ℂ (DirichletCharacter.gammaFactor χ) u := by
      have hdiffG : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ (Complex.Gammaℝ) w := by
        intro w hw
        have hno : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := fun m h => by
          have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
        have h1 : DifferentiableAt ℂ (fun s : ℂ => (π : ℂ) ^ (-s / 2)) w :=
          ((differentiableAt_id.neg.div_const 2)).const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
        have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) w :=
          (Complex.differentiableAt_Gamma (w / 2) hno).comp w (differentiableAt_id.div_const 2)
        exact (h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun s => by dsimp; rw [Complex.Gammaℝ_def])
      exact Complex.analyticAt_iff_eventually_differentiableAt.mpr (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show u ∈ {b : ℂ | 0 < b.re} from hre0)] with w hw
        rcases χ.even_or_odd with he | ho
        · exact (hdiffG w hw).congr_of_eventuallyEq (Eventually.of_forall fun s => by rw [he.gammaFactor_def])
        · exact ((hdiffG (w + 1) (by simp; linarith)).comp w (differentiableAt_id.add_const 1)).congr_of_eventuallyEq
            (Eventually.of_forall fun s => by dsimp; rw [ho.gammaFactor_def]))
    have hCan := (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt u
    have hev : χ.LFunction =ᶠ[𝓝 u] fun w => DirichletCharacter.completedLFunction χ w * (DirichletCharacter.gammaFactor χ w)⁻¹ := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show u ∈ {b : ℂ | 0 < b.re} from hre0)] with w hw
      have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ w (Or.inl hw0), div_eq_mul_inv]
    have hord_eq : analyticOrderAt χ.LFunction u =
        analyticOrderAt (fun w => DirichletCharacter.completedLFunction χ w * (DirichletCharacter.gammaFactor χ w)⁻¹) u :=
      analyticOrderAt_congr hev
    have hnat_eq : analyticOrderNatAt χ.LFunction u =
        analyticOrderNatAt (DirichletCharacter.completedLFunction χ * (DirichletCharacter.gammaFactor χ)⁻¹) u := by
      unfold analyticOrderNatAt; rw [hord_eq]; rfl
    have hCan_nt : analyticOrderAt (DirichletCharacter.completedLFunction χ) u ≠ ⊤ := by
      have h2L : χ.LFunction 2 ≠ 0 := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)
      have h2G : DirichletCharacter.gammaFactor χ 2 ≠ 0 := by
        rcases χ.even_or_odd with he | ho
        · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
        · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
      have h2C : DirichletCharacter.completedLFunction χ 2 ≠ 0 := by
        have := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inl (by norm_num))
        intro h0; rw [h0, zero_div] at this; exact h2L this
      exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
        (fun w _ => (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt w)
        isPreconnected_univ (Set.mem_univ (2 : ℂ)) (Set.mem_univ u)
        (by rw [((DirichletCharacter.differentiable_completedLFunction hχ).analyticAt 2).analyticOrderAt_eq_zero.mpr h2C]; simp)
    have hGinv_nt : analyticOrderAt (DirichletCharacter.gammaFactor χ)⁻¹ u ≠ ⊤ := by
      rw [(hGan.inv hGne).analyticOrderAt_eq_zero.mpr (inv_ne_zero hGne)]; simp
    have hz_inv : analyticOrderNatAt (DirichletCharacter.gammaFactor χ)⁻¹ u = 0 := by
      unfold analyticOrderNatAt
      rw [(hGan.inv hGne).analyticOrderAt_eq_zero.mpr (inv_ne_zero hGne)]; simp
    rw [hnat_eq, analyticOrderNatAt_mul hCan (hGan.inv hGne) hCan_nt hGinv_nt, hz_inv, add_zero]
  rcases poisson_exp_sum_primitive hp hd2 grh ha' hle' hC'0 hC' with ⟨a, _, _, hnc, hs, hsum⟩ | ⟨zs, _, _, hcnt', hsum⟩
  · classical
    have hfin : ∀ u ∈ S, Set.Finite {n : ℕ | a n = u} := fun u hu =>
      Set.finite_of_ncard_pos (by
        rw [hnc u (hprop u hu).1, ← hdiv u hu]
        have hne0 : divB χ.LFunction 2 (RT T) u ≠ 0 := (mem_zerosIn (mem_filter.mp (hS hu)).1).2
        have huB : u ∈ Metric.closedBall (2 : ℂ) (RT T) := by
          have hlt := (mem_zerosIn (mem_filter.mp (hS hu)).1).1
          rw [Metric.mem_closedBall, dist_eq_norm]; linarith [norm_nonneg (u - 2)]
        have hnn : 0 ≤ divB χ.LFunction 2 (RT T) u := by
          have hana : AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall (2 : ℂ) (RT T)) :=
            fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w
          rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply hana huB]
          cases analyticOrderAt χ.LFunction u <;> simp
        unfold multRect; omega)
    let F : ℂ → Finset ℕ := fun u => if h : u ∈ S then (hfin u h).toFinset else ∅
    have hdisj : (S : Set ℂ).PairwiseDisjoint F := by
      intro u hu v hv huv
      change Disjoint (F u) (F v)
      rw [Finset.disjoint_left]; intro n hnu hnv
      have hu' : u ∈ S := hu
      have hv' : v ∈ S := hv
      have h1 : a n = u := by
        simp only [F, hu', ↓reduceDIte] at hnu
        exact (hfin u hu').mem_toFinset.mp hnu
      have h2 : a n = v := by
        simp only [F, hv', ↓reduceDIte] at hnv
        exact (hfin v hv').mem_toFinset.mp hnv
      exact huv (h1.symm.trans h2)
    calc _ = ∑ u ∈ S, ∑ n ∈ F u, Real.exp (-ang' * |(a n).im|) := sum_congr rfl fun u hu => by
          have hcard : (F u).card = multRect χ T u := by
            simp only [F, hu, ↓reduceDIte]
            rw [← Set.ncard_eq_toFinset_card _ (hfin u hu), hnc u (hprop u hu).1, ← hdiv u hu]
          have hconst : ∑ n ∈ F u, Real.exp (-ang' * |(a n).im|) = ∑ _n ∈ F u, Real.exp (-ang' * |u.im|) :=
            sum_congr rfl fun n hn => by
              simp only [F, hu, ↓reduceDIte, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
              rw [hn]
          rw [hconst, sum_const, nsmul_eq_mul, hcard]
      _ = ∑ n ∈ S.biUnion F, Real.exp (-ang' * |(a n).im|) := (Finset.sum_biUnion hdisj).symm
      _ ≤ _ := (hs.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)).trans hsum
  · classical
    have hl_bd : ∀ (l : List ℂ), ∑ u ∈ S, (List.count u l : ℝ) * Real.exp (-ang' * |u.im|) ≤
        (l.map fun w => Real.exp (-ang' * |w.im|)).sum := by
      intro l; induction l with
      | nil => simp
      | cons w ws ih =>
        have ht : ∑ u ∈ S, (List.count u (w :: ws) : ℝ) * Real.exp (-ang' * |u.im|) =
            (∑ u ∈ S, if u = w then Real.exp (-ang' * |w.im|) else 0) +
            ∑ u ∈ S, (List.count u ws : ℝ) * Real.exp (-ang' * |u.im|) := by
          rw [← Finset.sum_add_distrib]; refine sum_congr rfl fun u _ => ?_
          by_cases he : u = w
          · subst he; simp [List.count_cons_self]; ring
          · simp [List.count_cons_of_ne (Ne.symm he), he]
        rw [ht, List.map_cons, List.sum_cons]
        exact add_le_add (by rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]) ih
    calc _ = ∑ u ∈ S, (List.count u zs : ℝ) * Real.exp (-ang' * |u.im|) :=
          sum_congr rfl fun u hu => by rw [hcnt' u (hprop u hu).1, ← hdiv u hu]
      _ ≤ _ := (hl_bd zs).trans hsum

/-- Paired `χ/χ̄` Poisson-Fubini bound at `β` for primitive `χ ≠ 1` (uses BOTH `slowAng` and `fastAng`). -/
theorem char_pair_poisson_error {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1)
    (grh : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {N β ash afh C_s C_f B : ℝ} (hn : 1 ≤ N)
    (hCs0 : 0 < C_s) (hCf0 : 0 < C_f)
    (hCs : C_s ≤ poisCLo ash) (hCf : C_f ≤ poisCLo afh)
    (hsa : slowAng |N * β| ≤ ash) (hfa : fastAng |N * β| ≤ afh)
    (hB : (Real.sqrt (2 * π) / Real.sqrt (twistSz |N * β|)) *
      (((2 / (slowAng |N * β| * C_s)) * (0.66 + (1 / 2) * Real.log ((d : ℝ) * (1 / slowAng |N * β| + 3) / (2 * π))) +
        (2 / (fastAng |N * β| * C_f)) * (0.66 + (1 / 2) * Real.log ((d : ℝ) * (1 / fastAng |N * β| + 3) / (2 * π)))) / 2) ≤ B) :
    (‖Schar χ (fun n => (amp N n : ℂ)) β‖ + ‖Schar χ⁻¹ (fun n => (amp N n : ℂ)) β‖) / 2 ≤
      Real.sqrt N * B + extraBudget d N (N * β) := by
  have hd2 : 2 ≤ d := by
    by_contra hlt; have hd1 : d = 1 := by have := NeZero.ne d; omega
    subst hd1; exact hχ (Subsingleton.elim _ _)
  have hχi : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
  have hpi_inv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def] at hp ⊢
    exact (DirichletCharacter.conductor_inv χ).trans hp
  have grhi : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ⁻¹.LFunction s = 0 → s.re = 1 / 2 := by
    intro s h1 h2 hz
    rw [show s = starRingEnd ℂ (starRingEnd ℂ s) by simp, LFunction_inv_conj hχ] at hz
    have h0 : χ.LFunction (starRingEnd ℂ s) = 0 := by simpa using congrArg (starRingEnd ℂ) hz
    have := grh (starRingEnd ℂ s) (by simpa using h1) (by simpa using h2) h0
    simpa using this
  let δ := N * β; let z := twistRate δ
  have hzne : z ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z, twistRate] at this
  have harg_z : |z.arg| = Real.arctan (2 * π * |δ|) := by
    have hre : 0 < z.re := by simp [z, twistRate]
    have hlt : |z.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have htan : Real.tan z.arg = z.im / z.re := Complex.tan_arg z
    have harg_eq : z.arg = Real.arctan (z.im / z.re) := by
      rw [← htan, Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]
    rw [harg_eq]
    have him : z.im / z.re = -(2 * π * δ) := by simp [z, twistRate]
    rw [him, Real.arctan_neg, abs_neg]
    rcases le_or_gt 0 δ with hδ | hδ
    · rw [abs_of_nonneg hδ, abs_of_nonneg (Real.arctan_nonneg.mpr (by positivity))]
    · rw [abs_of_neg hδ, show 2 * π * -δ = -(2 * π * δ) by ring, Real.arctan_neg,
        abs_of_neg (Real.arctan_lt_zero.mpr (by nlinarith [Real.pi_pos]))]
  have hz_sz : ‖z‖ = twistSz |δ| := by
    unfold twistSz; rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
    simp [z, twistRate, sq]
    congr 2; ring_nf; rw [sq_abs]
  have hpair_sym : ∀ (t : ℝ),
      Real.exp (-(π * |t| / 2) + z.arg * t) + Real.exp (-(π * |t| / 2) - z.arg * t) =
      Real.exp (-slowAng |δ| * |t|) + Real.exp (-fastAng |δ| * |t|) := by
    intro t
    have hprod : |z.arg * t| = |z.arg| * |t| := abs_mul _ _
    rcases le_or_gt 0 (z.arg * t) with h | h
    · rw [abs_of_nonneg h] at hprod
      rw [show -(π * |t| / 2) + z.arg * t = -slowAng |δ| * |t| by unfold slowAng; rw [← harg_z]; linarith,
          show -(π * |t| / 2) - z.arg * t = -fastAng |δ| * |t| by unfold fastAng; rw [← harg_z]; linarith]
    · rw [abs_of_neg h] at hprod
      rw [show -(π * |t| / 2) + z.arg * t = -fastAng |δ| * |t| by unfold fastAng; rw [← harg_z]; linarith,
          show -(π * |t| / 2) - z.arg * t = -slowAng |δ| * |t| by unfold slowAng; rw [← harg_z]; linarith, add_comm]
  have hsum_exp := char_sum_exp_bound hp hχ hd2 grh
  obtain ⟨T1, _, hl1⟩ := cancelled_character_formula hp hχ hn δ
  obtain ⟨T2, _, hl2⟩ := cancelled_character_formula hpi_inv hχi hn δ
  have hmult_conj : ∀ (T T' : ℝ) (u : ℂ), T ≤ T' → u ∈ zerosRect χ⁻¹ T →
      multRect χ⁻¹ T u = multRect χ T' (starRingEnd ℂ u) := by
    intro T T' u hTT' hu_mem
    have hf1 := DirichletCharacter.differentiable_LFunction hχi
    have hf2 := DirichletCharacter.differentiable_LFunction hχ
    have huB : u ∈ Metric.closedBall (2 : ℂ) (RT T) := by
      have hlt := (mem_zerosIn (mem_filter.mp hu_mem).1).1
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [norm_nonneg (u - 2)]
    have huB' : starRingEnd ℂ u ∈ Metric.closedBall (2 : ℂ) (RT T') := by
      rw [Metric.mem_closedBall, dist_eq_norm] at huB ⊢
      rw [show starRingEnd ℂ u - 2 = starRingEnd ℂ (u - 2) by simp [map_ofNat], Complex.norm_conj]
      exact huB.trans (by unfold RT; linarith)
    have hd1 : (divB χ⁻¹.LFunction 2 (RT T) u).toNat = analyticOrderNatAt χ⁻¹.LFunction u := by
      rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
        (fun w _ => hf1.analyticAt w : AnalyticOnNhd ℂ χ⁻¹.LFunction (Metric.closedBall 2 (RT T))) huB]
      cases hk : analyticOrderAt χ⁻¹.LFunction u <;> simp [analyticOrderNatAt, hk]
    have hd2 : (divB χ.LFunction 2 (RT T') (starRingEnd ℂ u)).toNat =
        analyticOrderNatAt χ.LFunction (starRingEnd ℂ u) := by
      rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
        (fun w _ => hf2.analyticAt w : AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall 2 (RT T'))) huB']
      cases hk : analyticOrderAt χ.LFunction (starRingEnd ℂ u) <;> simp [analyticOrderNatAt, hk]
    rw [multRect, multRect, hd1, hd2]
    have hconj_ord : analyticOrderAt χ⁻¹.LFunction u = analyticOrderAt χ.LFunction (starRingEnd ℂ u) := by
      have hconj_f : ∀ z, χ⁻¹.LFunction z = starRingEnd ℂ (χ.LFunction (starRingEnd ℂ z)) := fun z => by
        have := LFunction_inv_conj hχ (starRingEnd ℂ z); simpa [starRingEnd_self_apply] using this
      have hcomp : ∀ n : ℕ, (∃ g : ℂ → ℂ, AnalyticAt ℂ g u ∧ g u ≠ 0 ∧
          ∀ᶠ z in 𝓝 u, χ⁻¹.LFunction z = (z - u) ^ n * g z) ↔
          (∃ g : ℂ → ℂ, AnalyticAt ℂ g (starRingEnd ℂ u) ∧ g (starRingEnd ℂ u) ≠ 0 ∧
          ∀ᶠ w in 𝓝 (starRingEnd ℂ u), χ.LFunction w = (w - starRingEnd ℂ u) ^ n * g w) := by
        intro n; constructor
        · rintro ⟨g, hga, hg0, hev⟩
          have hct : Tendsto (starRingEnd ℂ) (𝓝 (starRingEnd ℂ u)) (𝓝 u) := by
            simpa [starRingEnd_self_apply] using (Complex.continuous_conj.continuousAt (x := starRingEnd ℂ u)).tendsto
          refine ⟨fun w => starRingEnd ℂ (g (starRingEnd ℂ w)),
            Complex.analyticAt_iff_eventually_differentiableAt.mpr
              (by filter_upwards [hct.eventually (Complex.analyticAt_iff_eventually_differentiableAt.mp hga)] with w hw
                  exact by simpa [Function.comp_def, starRingEnd_self_apply] using hw.conj_conj), by simpa using hg0, ?_⟩
          filter_upwards [hct.eventually hev] with w hw
          have h1 := congrArg (starRingEnd ℂ) hw
          rw [hconj_f (starRingEnd ℂ w)] at h1
          simpa [map_mul, map_pow, map_sub, starRingEnd_self_apply] using h1
        · rintro ⟨g, hga, hg0, hev⟩
          have hct : Tendsto (starRingEnd ℂ) (𝓝 u) (𝓝 (starRingEnd ℂ u)) :=
            (Complex.continuous_conj.continuousAt (x := u)).tendsto
          refine ⟨fun z => starRingEnd ℂ (g (starRingEnd ℂ z)),
            Complex.analyticAt_iff_eventually_differentiableAt.mpr
              (by filter_upwards [hct.eventually (Complex.analyticAt_iff_eventually_differentiableAt.mp hga)] with z hz
                  exact by simpa [Function.comp_def, starRingEnd_self_apply] using hz.conj_conj), by simpa using hg0, ?_⟩
          filter_upwards [hct.eventually hev] with z hz
          have h1 := congrArg (starRingEnd ℂ) hz
          rw [hconj_f z]
          simpa [map_mul, map_pow, map_sub, starRingEnd_self_apply] using h1
      have hne1 : analyticOrderAt χ⁻¹.LFunction u ≠ ⊤ := by
        have hc0 : χ⁻¹.LFunction 2 ≠ 0 := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχi) (by norm_num)
        exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (fun w _ => hf1.analyticAt w)
          isPreconnected_univ (Set.mem_univ (2 : ℂ)) (Set.mem_univ u) (by rw [(hf1.analyticAt 2).analyticOrderAt_eq_zero.mpr hc0]; simp)
      have hne2 : analyticOrderAt χ.LFunction (starRingEnd ℂ u) ≠ ⊤ := by
        have hc0 : χ.LFunction 2 ≠ 0 := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)
        exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (fun w _ => hf2.analyticAt w)
          isPreconnected_univ (Set.mem_univ (2 : ℂ)) (Set.mem_univ _) (by rw [(hf2.analyticAt 2).analyticOrderAt_eq_zero.mpr hc0]; simp)
      cases hk1 : analyticOrderAt χ⁻¹.LFunction u with
      | top => exact absurd hk1 hne1
      | coe n₁ =>
        cases hk2 : analyticOrderAt χ.LFunction (starRingEnd ℂ u) with
        | top => exact absurd hk2 hne2
        | coe n₂ =>
          have hn1 := (hf1.analyticAt u).analyticOrderAt_eq_natCast.mp hk1
          have heq1 := (hf2.analyticAt (starRingEnd ℂ u)).analyticOrderAt_eq_natCast.mpr ((hcomp n₁).mp hn1)
          rw [hk2] at heq1; exact heq1.symm
    cases h1 : analyticOrderAt χ⁻¹.LFunction u with
    | top => rw [h1] at hconj_ord; simp [analyticOrderNatAt, h1, ← hconj_ord]
    | coe m => rw [h1] at hconj_ord; simp [analyticOrderNatAt, h1, ← hconj_ord]
  have hconj_bound : ∀ k : ℕ,
      (‖∑ u ∈ zerosRect χ (T1 k), (multRect χ (T1 k) u : ℂ) * (mellin (cancelledWeight N δ) u * (N : ℂ) ^ u)‖ +
       ‖∑ u ∈ zerosRect χ⁻¹ (T2 k), (multRect χ⁻¹ (T2 k) u : ℂ) * (mellin (cancelledWeight N δ) u * (N : ℂ) ^ u)‖) / 2 ≤
      Real.sqrt N * B +
      (Real.log (BP d 0 / 0.355) / Real.log 5) * ‖Complex.log (N : ℂ) - Complex.log z‖ +
      (3.0 * Real.log (max 1 d : ℝ) + 16.0) := by
    intro k
    let T := max (T1 k) (T2 k)
    have hT1 : T1 k ≤ T := le_max_left _ _
    have hT2 : T2 k ≤ T := le_max_right _ _
    have hsub1 : zerosRect χ (T1 k) ⊆ zerosRect χ T := by
      intro u hu
      obtain ⟨huz, hb⟩ := mem_filter.mp hu
      have hd := (mem_zerosIn huz).1
      have hfu := eq_zero_of_mem_zerosIn (DirichletCharacter.differentiable_LFunction hχ) huz
      have hRT_pos : 0 < RT T := by unfold RT at hd ⊢; linarith [norm_nonneg (u - 2)]
      refine mem_filter.mpr ⟨mem_zerosIn_of_zero hχ (by linarith)
        (by unfold RT at hd ⊢; linarith) hfu, ?_⟩
      simp [zT, wT] at hb ⊢; exact ⟨hb.1, hb.2.1, by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩
    have hsub2 : (zerosRect χ⁻¹ (T2 k)).image (starRingEnd ℂ) ⊆ zerosRect χ T := by
      intro v hv; obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      obtain ⟨huz, hb⟩ := mem_filter.mp hu
      have hd := (mem_zerosIn huz).1
      have hfu := eq_zero_of_mem_zerosIn (DirichletCharacter.differentiable_LFunction hχi) huz
      have hfc : χ.LFunction (starRingEnd ℂ u) = 0 := by
        have h1 := LFunction_inv_conj hχ (starRingEnd ℂ u)
        simp only [starRingEnd_self_apply] at h1
        rw [h1] at hfu; simpa using congrArg (starRingEnd ℂ) hfu
      have hRT_pos : 0 < RT T := by unfold RT at hd ⊢; linarith [norm_nonneg (u - 2)]
      refine mem_filter.mpr ⟨mem_zerosIn_of_zero hχ (by linarith)
        (by rw [show starRingEnd ℂ u - 2 = starRingEnd ℂ (u - 2) by simp [map_ofNat], Complex.norm_conj]; unfold RT at hd ⊢; linarith) hfc, ?_⟩
      simp [zT, wT] at hb ⊢; exact ⟨hb.1, hb.2.1, by linarith [hb.2.2.2], by linarith [hb.2.2.1]⟩
    let Z := zerosRect χ T
    let S := Z.filter fun u => u ≠ 0
    let O := Z.filter fun u => u = 0
    have hprop : ∀ u ∈ S, u ≠ 0 ∧ u.re = 1 / 2 := fun u hu =>
      ⟨(mem_filter.mp hu).2, (critical_or_zero hp hχ grh (mem_filter.mp hu).1).resolve_left (mem_filter.mp hu).2⟩
    have hO : ∑ u ∈ O, (multRect χ T u : ℝ) * ‖Complex.log (N : ℂ) - Complex.log z‖ ≤
        (Real.log (BP d 0 / 0.355) / Real.log 5) * ‖Complex.log (N : ℂ) - Complex.log z‖ := by
      have hc0 := character_count hp hχ T O (filter_subset _ _) 0 (r := 2) (by norm_num) (by norm_num)
        (fun s hs => by rw [(mem_filter.mp hs).2]; norm_num)
      rw [← sum_mul, show (5 : ℝ) = 10 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_right hc0 (norm_nonneg _)
    have hs := hsum_exp S T (slowAng |δ|) ash C_s (filter_subset _ _) hprop (slowAng_pos |δ|) hsa hCs0 hCs
    have hf := hsum_exp S T (fastAng |δ|) afh C_f (filter_subset _ _) hprop (fastAng_pos (abs_nonneg δ)) hfa hCf0 hCf
    obtain ⟨ang0, hle0, hC0, hmaj0⟩ := major_pair_bound_zero (by omega : 0 < d)
    have hs1 := hsum_exp S T (π / 2) ang0 (163 / 250) (filter_subset _ _) hprop (by positivity) hle0 (by norm_num) hC0
    have hS_pair : (∑ u ∈ S, (multRect χ T u : ℝ) *
        (‖Complex.Gamma u * z ^ (-u)‖ + ‖Complex.Gamma (starRingEnd ℂ u) * z ^ (-(starRingEnd ℂ u))‖)) / 2 ≤ B := by
      have hpt : ∀ u ∈ S, ‖Complex.Gamma u * z ^ (-u)‖ + ‖Complex.Gamma (starRingEnd ℂ u) * z ^ (-(starRingEnd ℂ u))‖ ≤
          (Real.sqrt (2 * π) / Real.sqrt ‖z‖) * (Real.exp (-slowAng |δ| * |u.im|) + Real.exp (-fastAng |δ| * |u.im|)) :=
        fun u hu => (critical_pair_gamma_le (hprop u hu).2 hzne).trans_eq (by rw [hpair_sym u.im])
      calc _ ≤ ((Real.sqrt (2 * π) / Real.sqrt ‖z‖) *
              ((∑ u ∈ S, (multRect χ T u : ℝ) * Real.exp (-slowAng |δ| * |u.im|)) +
               (∑ u ∈ S, (multRect χ T u : ℝ) * Real.exp (-fastAng |δ| * |u.im|)))) / 2 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            calc _ ≤ ∑ u ∈ S, (multRect χ T u : ℝ) * ((Real.sqrt (2 * π) / Real.sqrt ‖z‖) *
                    (Real.exp (-slowAng |δ| * |u.im|) + Real.exp (-fastAng |δ| * |u.im|))) :=
                  sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpt u hu) (Nat.cast_nonneg _)
              _ = _ := by simp_rw [mul_add, sum_add_distrib, Finset.mul_sum]; congr 1 <;> refine sum_congr rfl fun u _ => by ring
        _ ≤ B := by rw [hz_sz]; linarith [mul_le_mul_of_nonneg_left (add_le_add hs hf) (by positivity : 0 ≤ Real.sqrt (2 * π) / Real.sqrt (twistSz |δ|))]
    have hS_unit : ∑ u ∈ S, (multRect χ T u : ℝ) * ‖Complex.Gamma u‖ ≤ 3.0 * Real.log (max 1 d : ℝ) + 16.0 := by
      have h1 : ∑ u ∈ S, (multRect χ T u : ℝ) * ‖Complex.Gamma u‖ ≤
          Real.sqrt (2 * π) * ∑ u ∈ S, (multRect χ T u : ℝ) * Real.exp (-(π / 2) * |u.im|) := by
        calc ∑ u ∈ S, (multRect χ T u : ℝ) * ‖Complex.Gamma u‖
            ≤ ∑ u ∈ S, Real.sqrt (2 * π) * ((multRect χ T u : ℝ) * Real.exp (-(π / 2) * |u.im|)) := by
              refine sum_le_sum fun u hu => ?_
              have hre : u.re = 1 / 2 := (hprop u hu).2
              let t : ℝ := u.im
              have hu1 : u = critical t := by apply Complex.ext <;> simp [critical, hre, t]
              have g1 : ‖Complex.Gamma u‖ ≤ Real.sqrt (2 * π) * Real.exp (-(π / 2) * |t|) := by
                have h := critical_gamma_signed t (z := 1) one_ne_zero
                simp only [norm_one, Real.sqrt_one, div_one, Complex.arg_one, zero_mul, add_zero, Complex.one_cpow, mul_one] at h
                rw [hu1]
                exact h.trans_eq (by congr 2; ring)
              exact (mul_le_mul_of_nonneg_left g1 (Nat.cast_nonneg (multRect χ T u))).trans_eq (by ring)
          _ = Real.sqrt (2 * π) * ∑ u ∈ S, (multRect χ T u : ℝ) * Real.exp (-(π / 2) * |u.im|) :=
              (Finset.mul_sum _ _ _).symm
      have hd1 : max 1 (d : ℝ) = (d : ℝ) := max_eq_right (by exact_mod_cast (by omega : 1 ≤ d))
      rw [hd1]
      exact h1.trans ((mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)).trans hmaj0))
    have hmult_eq1 : ∀ u ∈ zerosRect χ (T1 k), multRect χ (T1 k) u = multRect χ T u := by
      intro u hu
      have hf := DirichletCharacter.differentiable_LFunction hχ
      have h1 := (mem_zerosIn (mem_filter.mp hu).1).1
      have ha1 : AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall (2 : ℂ) (RT (T1 k))) := fun w _ => hf.analyticAt w
      have ha2 : AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall (2 : ℂ) (RT T)) := fun w _ => hf.analyticAt w
      rw [multRect, multRect, divB, divB,
        MeromorphicOn.AnalyticOnNhd.divisor_apply ha1
          (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [norm_nonneg (u - 2)])),
        MeromorphicOn.AnalyticOnNhd.divisor_apply ha2
          (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; unfold RT at h1 ⊢; linarith [norm_nonneg (u - 2)]))]
    have hsum1 : ‖∑ u ∈ zerosRect χ (T1 k), (multRect χ (T1 k) u : ℂ) * (mellin (cancelledWeight N δ) u * (N : ℂ) ^ u)‖ ≤
        ∑ u ∈ O, (multRect χ T u : ℝ) * ‖Complex.log (N : ℂ) - Complex.log z‖ +
        ∑ u ∈ S, (multRect χ T u : ℝ) * (Real.sqrt N * ‖Complex.Gamma u * z ^ (-u)‖ + ‖Complex.Gamma u‖) := by
      calc _ ≤ ∑ u ∈ zerosRect χ (T1 k), (multRect χ (T1 k) u : ℝ) * ‖mellin (cancelledWeight N δ) u * (N : ℂ) ^ u‖ :=
            (norm_sum_le _ _).trans_eq (sum_congr rfl fun u _ => by rw [norm_mul, Complex.norm_natCast])
        _ = ∑ u ∈ zerosRect χ (T1 k), (multRect χ T u : ℝ) * ‖mellin (cancelledWeight N δ) u * (N : ℂ) ^ u‖ :=
            sum_congr rfl fun u hu => by rw [hmult_eq1 u hu]
        _ ≤ ∑ u ∈ Z, (multRect χ T u : ℝ) * ‖mellin (cancelledWeight N δ) u * (N : ℂ) ^ u‖ :=
            sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)
        _ = (∑ u ∈ O, _) + (∑ u ∈ S, _) := (sum_filter_add_sum_filter_not Z (fun u => u = 0) _).symm
        _ ≤ _ := add_le_add
            (le_of_eq (sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]; simp [cancelled_mellin_zero hn, z]))
            (sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (critical_residue hn δ (hprop u hu).2) (Nat.cast_nonneg _))
    have hsum2 : ‖∑ u ∈ zerosRect χ⁻¹ (T2 k), (multRect χ⁻¹ (T2 k) u : ℂ) * (mellin (cancelledWeight N δ) u * (N : ℂ) ^ u)‖ ≤
        ∑ u ∈ O, (multRect χ T u : ℝ) * ‖Complex.log (N : ℂ) - Complex.log z‖ +
        ∑ u ∈ S, (multRect χ T u : ℝ) * (Real.sqrt N * ‖Complex.Gamma (starRingEnd ℂ u) * z ^ (-(starRingEnd ℂ u))‖ + ‖Complex.Gamma u‖) := by
      have hGconj : ∀ u : ℂ, ‖Complex.Gamma (starRingEnd ℂ u)‖ = ‖Complex.Gamma u‖ := fun u => by
        rw [Complex.Gamma_conj, Complex.norm_conj]
      calc _ ≤ ∑ u ∈ zerosRect χ⁻¹ (T2 k), (multRect χ⁻¹ (T2 k) u : ℝ) * ‖mellin (cancelledWeight N δ) u * (N : ℂ) ^ u‖ :=
            (norm_sum_le _ _).trans_eq (sum_congr rfl fun u _ => by rw [norm_mul, Complex.norm_natCast])
        _ = ∑ v ∈ (zerosRect χ⁻¹ (T2 k)).image (starRingEnd ℂ),
              (multRect χ T v : ℝ) * ‖mellin (cancelledWeight N δ) (starRingEnd ℂ v) * (N : ℂ) ^ (starRingEnd ℂ v)‖ := by
            rw [Finset.sum_image (fun a _ b _ h => by simpa using congrArg (starRingEnd ℂ) h)]
            refine sum_congr rfl fun u hu => by rw [hmult_conj (T2 k) T u hT2 hu, starRingEnd_self_apply]
        _ ≤ ∑ v ∈ Z, (multRect χ T v : ℝ) * ‖mellin (cancelledWeight N δ) (starRingEnd ℂ v) * (N : ℂ) ^ (starRingEnd ℂ v)‖ :=
            sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
        _ = (∑ v ∈ O, _) + (∑ v ∈ S, _) := (sum_filter_add_sum_filter_not Z (fun u => u = 0) _).symm
        _ ≤ _ := add_le_add
            (le_of_eq (sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2, RingHom.map_zero]; simp [cancelled_mellin_zero hn, z]))
            (sum_le_sum fun v hv => by
              have hre : (starRingEnd ℂ v).re = 1 / 2 := by simpa using (hprop v hv).2
              exact mul_le_mul_of_nonneg_left ((critical_residue hn δ hre).trans_eq (by rw [hGconj v])) (Nat.cast_nonneg _))
    have hadd := add_le_add hsum1 hsum2
    have hcombine : (∑ u ∈ S, (multRect χ T u : ℝ) * (Real.sqrt N * ‖Complex.Gamma u * z ^ (-u)‖ + ‖Complex.Gamma u‖) +
        ∑ u ∈ S, (multRect χ T u : ℝ) * (Real.sqrt N * ‖Complex.Gamma (starRingEnd ℂ u) * z ^ (-(starRingEnd ℂ u))‖ + ‖Complex.Gamma u‖)) / 2 =
        Real.sqrt N * ((∑ u ∈ S, (multRect χ T u : ℝ) * (‖Complex.Gamma u * z ^ (-u)‖ + ‖Complex.Gamma (starRingEnd ℂ u) * z ^ (-(starRingEnd ℂ u))‖)) / 2) +
        ∑ u ∈ S, (multRect χ T u : ℝ) * ‖Complex.Gamma u‖ := by
      rw [← sum_add_distrib]
      have : ∀ u ∈ S, (multRect χ T u : ℝ) * (Real.sqrt N * ‖Complex.Gamma u * z ^ (-u)‖ + ‖Complex.Gamma u‖) +
          (multRect χ T u : ℝ) * (Real.sqrt N * ‖Complex.Gamma (starRingEnd ℂ u) * z ^ (-(starRingEnd ℂ u))‖ + ‖Complex.Gamma u‖) =
          Real.sqrt N * ((multRect χ T u : ℝ) * (‖Complex.Gamma u * z ^ (-u)‖ + ‖Complex.Gamma (starRingEnd ℂ u) * z ^ (-(starRingEnd ℂ u))‖)) +
          2 * ((multRect χ T u : ℝ) * ‖Complex.Gamma u‖) := fun u _ => by ring
      rw [sum_congr rfl this, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    linarith [hO, hS_unit, mul_le_mul_of_nonneg_left hS_pair (Real.sqrt_nonneg N)]
  have hb := le_of_tendsto' (((continuous_norm.tendsto _).comp hl1).add ((continuous_norm.tendsto _).comp hl2) |>.div_const 2) hconj_bound
  have hcl : ∀ (ψ : DirichletCharacter ℂ d) (hψp : ψ.IsPrimitive) (hψ1 : ψ ≠ 1),
      ‖Schar ψ (fun n => (amp N n : ℂ)) β‖ ≤
      ‖-SsumG ψ (cancelledWeight N δ) N - (1 / (2 * π) : ℂ) * ∫ y : ℝ, hIntG ψ (cancelledWeight N δ) N (((-1 / 2 : ℝ) : ℂ) + y * Complex.I)‖ +
      contourBudget (DN d) N δ / (2 * π) + 7 := by
    intro ψ hψp hψ1
    let I₀ := ∫ y : ℝ, hIntG ψ (cancelledWeight N δ) N (((-1 / 2 : ℝ) : ℂ) + y * Complex.I)
    let X := SsumG ψ (cancelledWeight N δ) N
    have hI := cancelled_left_integral hψp hψ1 hn δ
    have hA : ‖(1 / (2 * π) : ℂ) * I₀‖ ≤ contourBudget (DN d) N δ / (2 * π) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right hI (by positivity)
    have hx : ‖X‖ ≤ ‖-X - (1 / (2 * π) : ℂ) * I₀‖ + contourBudget (DN d) N δ / (2 * π) := by
      have h1 : ‖X‖ ≤ ‖-X - (1 / (2 * π) : ℂ) * I₀‖ + ‖(1 / (2 * π) : ℂ) * I₀‖ := by
        simpa [sub_add_cancel, norm_neg] using
          norm_add_le (-X - (1 / (2 * π) : ℂ) * I₀) ((1 / (2 * π) : ℂ) * I₀)
      exact h1.trans (add_le_add le_rfl hA)
    have hsub_u : ‖Schar ψ (fun n => (amp N n : ℂ)) β‖ ≤ ‖X‖ + 7 := by
      have h1 : ‖Schar ψ (fun n => (amp N n : ℂ)) β‖ ≤
          ‖X‖ + ‖Schar ψ (fun n => (amp 1 n : ℂ)) 0‖ := by
        have he : X = Schar ψ (fun n => (amp N n : ℂ)) β - Schar ψ (fun n => (amp 1 n : ℂ)) 0 :=
          Schar_sub_unit ψ (by linarith : 0 < N) β
        rw [he]
        simpa [sub_add_cancel] using
          norm_add_le (Schar ψ (fun n => (amp N n : ℂ)) β - Schar ψ (fun n => (amp 1 n : ℂ)) 0)
            (Schar ψ (fun n => (amp 1 n : ℂ)) 0)
      exact h1.trans (add_le_add le_rfl ((unit_character_bound ψ).trans (by norm_num)))
    exact hsub_u.trans (add_le_add hx le_rfl)
  unfold extraBudget; linarith [hcl χ hp hχ, hcl χ⁻¹ hpi_inv hχi]

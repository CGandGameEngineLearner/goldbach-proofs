import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

open Filter Topology Finset MeasureTheory
open scoped BigOperators

namespace Mv01Primes

private lemma psi_ap_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ q a l u : ℕ, 1 ≤ q → Nat.Coprime a q → 2 ≤ l → l ≤ u →
      |(∑ k ∈ (Finset.Ioc l u).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) -
        ((u : ℝ) - (l : ℝ)) / (q.totient : ℝ)| ≤
        C * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := by
  obtain ⟨C0, hC0, hGrh⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨2 * C0, by positivity, fun q a l u hq hcop hl hlu => ?_⟩
  have h1 := hGrh q a l hq hcop hl
  have h2 := hGrh q a u hq hcop (hl.trans hlu)
  have hsplit : (∑ k ∈ (Finset.Ioc l u).filter (fun k => k % q = a % q),
      ArithmeticFunction.vonMangoldt k) =
      (∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) -
      (∑ k ∈ (Finset.range (l + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) := by
    have hsub : (Finset.range (l + 1)).filter (fun k => k % q = a % q) ⊆
        (Finset.range (u + 1)).filter (fun k => k % q = a % q) :=
      Finset.filter_subset_filter _ (Finset.range_mono (by omega))
    have hdiff : (Finset.range (u + 1)).filter (fun k => k % q = a % q) \
        (Finset.range (l + 1)).filter (fun k => k % q = a % q) =
        (Finset.Ioc l u).filter (fun k => k % q = a % q) := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hu, hm⟩, hn⟩; exact ⟨⟨by omega, by omega⟩, hm⟩
      · rintro ⟨⟨hkl, hku⟩, hm⟩; exact ⟨⟨by omega, hm⟩, fun h => by omega⟩
    rw [← hdiff, Finset.sum_sdiff_eq_sub hsub]
  rw [hsplit]
  have hsub_eq : ((∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) -
      (∑ k ∈ (Finset.range (l + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k)) - ((u : ℝ) - (l : ℝ)) / (q.totient : ℝ) =
      ((∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (u : ℝ) / (q.totient : ℝ)) -
      ((∑ k ∈ (Finset.range (l + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (l : ℝ) / (q.totient : ℝ)) := by ring
  rw [hsub_eq]
  have hmono : Real.sqrt (l : ℝ) * (Real.log (2 * (q : ℝ) * (l : ℝ))) ^ 2 ≤
      Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := by
    have hlogl : 0 ≤ Real.log (2 * (q : ℝ) * (l : ℝ)) :=
      Real.log_nonneg (by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        nlinarith)
    have hlog_le : Real.log (2 * (q : ℝ) * (l : ℝ)) ≤ Real.log (2 * (q : ℝ) * (u : ℝ)) :=
      Real.log_le_log (by positivity) (by gcongr)
    exact mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hlu)) (by nlinarith)
      (by positivity) (Real.sqrt_nonneg _)
  have := abs_sub ((∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (u : ℝ) / (q.totient : ℝ))
      ((∑ k ∈ (Finset.range (l + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (l : ℝ) / (q.totient : ℝ))
  nlinarith

-- Helper: Abel summation bound for any monotone (nondecreasing) nonneg function f on [l, u]!
theorem sum_ap_abel_monotone {a : ℕ → ℝ} {l u : ℕ} (hl : 2 ≤ l) (hlu : l ≤ u)
    {M E : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hpref : ∀ x : ℝ, (l : ℝ) ≤ x → x ≤ (u : ℝ) →
      |∑ k ∈ Finset.Ioc l ⌊x⌋₊, a k| ≤ E)
    {g : ℝ → ℝ} (hg_mono : ∀ t ∈ Set.Icc (l : ℝ) (u : ℝ), ∀ s ∈ Set.Icc (l : ℝ) (u : ℝ),
      t ≤ s → g t ≤ g s)
    (hg_nn : ∀ t ∈ Set.Icc (l : ℝ) (u : ℝ), 0 ≤ g t)
    (hg_bd : ∀ t ∈ Set.Icc (l : ℝ) (u : ℝ), g t ≤ M)
    (hg_diff : ∀ t ∈ Set.Icc (l : ℝ) (u : ℝ), DifferentiableAt ℝ g t)
    (hg_int : IntegrableOn (deriv g) (Set.Icc (l : ℝ) (u : ℝ))) :
    |∑ k ∈ Finset.Ioc l u, g k * a k| ≤ 2 * M * E := by
  let c : ℕ → ℝ := fun k => if l < k then a k else 0
  have hps (t : ℝ) (ht : (l : ℝ) ≤ t) (htu : t ≤ (u : ℝ)) :
      |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| ≤ E := by
    have heq : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = ∑ k ∈ Finset.Ioc l ⌊t⌋₊, a k := by
      simp only [c, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and]
      tauto
    rw [heq]; exact hpref t ht htu
  have hab := sum_mul_eq_sub_sub_integral_mul c (by positivity : (0 : ℝ) ≤ l)
    (by exact_mod_cast hlu) hg_diff hg_int
  have hsum_eq : (∑ k ∈ Finset.Ioc ⌊(l : ℝ)⌋₊ ⌊(u : ℝ)⌋₊, g k * c k) =
      ∑ k ∈ Finset.Ioc l u, g k * a k := by
    rw [Nat.floor_natCast, Nat.floor_natCast]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [c, (Finset.mem_Ioc.mp hk).1]
  have hpl : (∑ k ∈ Finset.Icc 0 ⌊(l : ℝ)⌋₊, c k) = 0 := by
    rw [Nat.floor_natCast]
    refine Finset.sum_eq_zero fun k hk => ?_
    have : ¬ l < k := by have := (Finset.mem_Icc.mp hk).2; omega
    simp [c, this]
  rw [hsum_eq, hpl, mul_zero, sub_zero] at hab
  by_cases hlu_eq : l = u
  · subst hlu_eq
    rw [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, abs_zero]
    linarith [mul_nonneg hM hE]
  have hlu_lt : l < u := lt_of_le_of_ne hlu hlu_eq
  have hderiv_nn (t : ℝ) (ht : t ∈ Set.Icc (l : ℝ) (u : ℝ)) : 0 ≤ deriv g t := by
    have hm : MonotoneOn g (Set.Icc (l : ℝ) (u : ℝ)) := hg_mono
    have hhd : HasDerivAt g (deriv g t) t := (hg_diff t ht).hasDerivAt
    by_contra hneg; push Not at hneg
    have hlt := hhd.tendsto_slope_zero_right
    by_cases htu : t < (u : ℝ)
    · have hpos_lim : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 ≤ h⁻¹ • (g (t + h) - g t) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr htu)),
          self_mem_nhdsWithin] with h hhi hpos
        rw [smul_eq_mul]
        have hhi' : h < (u : ℝ) - t := hhi
        have hpos' : 0 < h := hpos
        have hth : t + h ∈ Set.Icc (l : ℝ) (u : ℝ) := ⟨by linarith [ht.1], by linarith⟩
        have := hm ht hth (by linarith : t ≤ t + h)
        exact mul_nonneg (inv_nonneg.mpr hpos'.le) (by linarith)
      have : 0 ≤ deriv g t := ge_of_tendsto hlt hpos_lim
      linarith
    · have hteq : t = (u : ℝ) := by linarith [ht.2]
      have htl : (l : ℝ) < t := by
        have : (l : ℝ) < (u : ℝ) := by exact_mod_cast hlu_lt
        linarith
      have hlt' := hhd.tendsto_slope_zero_left
      have hpos_lim : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Iio 0),
          0 ≤ h⁻¹ • (g (t + h) - g t) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (l : ℝ) - t < 0 by linarith)),
          self_mem_nhdsWithin] with h hlo hneg'
        rw [smul_eq_mul]
        have hlo' : (l : ℝ) - t < h := hlo
        have hneg'' : h < 0 := hneg'
        have hth : t + h ∈ Set.Icc (l : ℝ) (u : ℝ) := ⟨by linarith, by linarith [ht.2]⟩
        have := hm hth ht (by linarith : t + h ≤ t)
        exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hneg''.le) (by linarith)
      have : 0 ≤ deriv g t := ge_of_tendsto hlt' hpos_lim
      linarith
  have hgu_bd : |g u * ∑ k ∈ Finset.Icc 0 ⌊(u : ℝ)⌋₊, c k| ≤ M * E := by
    rw [abs_mul, abs_of_nonneg (hg_nn u ⟨by exact_mod_cast hlu, le_rfl⟩)]
    exact mul_le_mul (hg_bd u ⟨by exact_mod_cast hlu, le_rfl⟩)
      (hps u (by exact_mod_cast hlu) le_rfl) (abs_nonneg _) hM
  have hint_bd : |∫ t in Set.Ioc (l : ℝ) (u : ℝ), deriv g t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| ≤
      M * E := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in Set.Ioc (l : ℝ) (u : ℝ), deriv g t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k‖
        ≤ ∫ t in Set.Ioc (l : ℝ) (u : ℝ), deriv g t * E := by
          refine norm_integral_le_of_norm_le
            ((hg_int.mono_set Set.Ioc_subset_Icc_self).mul_const E) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have htI : t ∈ Set.Icc (l : ℝ) (u : ℝ) := ⟨ht.1.le, ht.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hderiv_nn t htI)]
          exact mul_le_mul_of_nonneg_left (hps t htI.1 htI.2) (hderiv_nn t htI)
      _ = (∫ t in (l : ℝ)..(u : ℝ), deriv g t) * E := by
          rw [intervalIntegral.integral_of_le (by exact_mod_cast hlu), integral_mul_const]
      _ = (g u - g l) * E := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht => (hg_diff t (by
              rcases Set.mem_uIcc.mp ht with h | h
              · exact h
              · exact ⟨(by exact_mod_cast hlu : (l : ℝ) ≤ u).trans h.1,
                  h.2.trans (by exact_mod_cast hlu : (l : ℝ) ≤ u)⟩)).hasDerivAt)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hlu)).mpr
              (hg_int.mono_set Set.Ioc_subset_Icc_self))]
      _ ≤ M * E := by
          have h1 := hg_bd u ⟨by exact_mod_cast hlu, le_rfl⟩
          have h2 := hg_nn l ⟨le_rfl, by exact_mod_cast hlu⟩
          nlinarith
  rw [hab]
  calc |g u * _ - ∫ t in Set.Ioc (l : ℝ) (u : ℝ), _|
      ≤ |g u * _| + |∫ t in Set.Ioc (l : ℝ) (u : ℝ), _| := abs_sub _ _
    _ ≤ 2 * M * E := by linarith

private lemma sum_inv_log_sub_integral {l u : ℕ} (hl : 2 ≤ l) (hlu : l ≤ u) :
    |(∑ k ∈ Finset.Ioc l u, (1 : ℝ) / Real.log k) -
      ∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t| ≤ 1 / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep (m : ℕ) (hm : 2 ≤ m) :
      1 / Real.log ((m + 1 : ℕ) : ℝ) ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), 1 / Real.log t ∧
      (∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), 1 / Real.log t) ≤ 1 / Real.log (m : ℝ) := by
    have hcont : IntervalIntegrable (fun t : ℝ => 1 / Real.log t)
        volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
      (continuousOn_const.div (Real.continuousOn_log.mono fun t ht => by
        change t ≠ 0
        rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;>
          linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm])
        fun t ht => (Real.log_pos (by
          rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;>
            linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm])).ne').intervalIntegrable
    refine ⟨?_, ?_⟩
    · calc 1 / Real.log ((m + 1 : ℕ) : ℝ)
          = ∫ _t in (m : ℝ)..((m + 1 : ℕ) : ℝ), 1 / Real.log ((m + 1 : ℕ) : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        _ ≤ _ := intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const hcont
            fun t ht => one_div_le_one_div_of_le
              (Real.log_pos (by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm, ht.1]))
              (Real.log_le_log (by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm, ht.1]) ht.2)
    · calc _ ≤ ∫ _t in (m : ℝ)..((m + 1 : ℕ) : ℝ), 1 / Real.log (m : ℝ) :=
            intervalIntegral.integral_mono_on (by push_cast; linarith) hcont intervalIntegrable_const
              fun t ht => one_div_le_one_div_of_le
                (Real.log_pos (by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]))
                (Real.log_le_log (by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]) ht.1)
        _ = 1 / Real.log (m : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  have htel : ∀ m : ℕ, l ≤ m →
      (∑ k ∈ Finset.Ioc l m, (1 : ℝ) / Real.log k) ≤ ∫ t in (l : ℝ)..(m : ℝ), 1 / Real.log t ∧
      (∫ t in (l : ℝ)..(m : ℝ), 1 / Real.log t) ≤
        (∑ k ∈ Finset.Ioc l m, (1 : ℝ) / Real.log k) + (1 / Real.log l - 1 / Real.log m) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hlm : l = m + 1
      · subst hlm
        rw [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, intervalIntegral.integral_same,
          sub_self, add_zero]
        exact ⟨le_rfl, le_rfl⟩
      · rw [Finset.sum_Ioc_succ_top (by omega : l ≤ m)]
        have ha : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume (l : ℝ) (m : ℝ) :=
          (continuousOn_const.div (Real.continuousOn_log.mono fun t ht => by
            change t ≠ 0
            rcases Set.mem_uIcc.mp ht with h | h <;>
              linarith [show (2 : ℝ) ≤ l by exact_mod_cast hl,
                show (l : ℝ) ≤ m by exact_mod_cast (by omega : l ≤ m)])
            fun t ht => (Real.log_pos (by
              rcases Set.mem_uIcc.mp ht with h | h <;>
                linarith [show (2 : ℝ) ≤ l by exact_mod_cast hl,
                  show (l : ℝ) ≤ m by exact_mod_cast (by omega : l ≤ m)])).ne').intervalIntegrable
        have hb : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
          (continuousOn_const.div (Real.continuousOn_log.mono fun t ht => by
            change t ≠ 0
            rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;>
              linarith [show (2 : ℝ) ≤ m by exact_mod_cast (by omega : 2 ≤ m)])
            fun t ht => (Real.log_pos (by
              rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;>
                linarith [show (2 : ℝ) ≤ m by exact_mod_cast (by omega : 2 ≤ m)])).ne').intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
        have hih := ih (by omega)
        have hs := hstep m (by omega)
        have hnn : 0 ≤ 1 / Real.log ((m + 1 : ℕ) : ℝ) := by positivity
        exact ⟨by linarith, by linarith⟩
  have hbd := htel u hlu
  have hl_le : 1 / Real.log (l : ℝ) ≤ 1 / Real.log 2 :=
    one_div_le_one_div_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hl))
  have hu_nn : 0 ≤ 1 / Real.log (u : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem prime_ap_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ q a l u : ℕ, 1 ≤ q → Nat.Coprime a q → 2 ≤ l → l ≤ u →
      |(∑ _p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤
        C * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := by
  obtain ⟨Cp, hCp, hpsi⟩ := psi_ap_interval
  refine ⟨4 * Cp / Real.log 2 + 10, by positivity, fun q a l u hq hcop hl hlu => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  -- Compare Σ (Λ k / log k) - ∫ dt / (φ q * log t) via Abel summation on -1/log t (monotone increasing!)
  let eSeq : ℕ → ℝ := fun k =>
    (if k % q = a % q then ArithmeticFunction.vonMangoldt k else 0) - 1 / (q.totient : ℝ)
  have hpref (x : ℝ) (hx1 : (l : ℝ) ≤ x) (hxu : x ≤ (u : ℝ)) :
      |∑ k ∈ Finset.Ioc l ⌊x⌋₊, eSeq k| ≤
        Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 + 1 := by
    have hfl_ge : l ≤ ⌊x⌋₊ := Nat.le_floor hx1
    have hfl_le : ⌊x⌋₊ ≤ u := Nat.floor_le_of_le hxu
    have hsum_e : (∑ k ∈ Finset.Ioc l ⌊x⌋₊, eSeq k) =
        ((∑ k ∈ (Finset.Ioc l ⌊x⌋₊).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) - ((⌊x⌋₊ : ℝ) - (l : ℝ)) / (q.totient : ℝ)) := by
      simp only [eSeq, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [Nat.card_Ioc, Nat.cast_sub hfl_ge]; ring
    rw [hsum_e]
    have h1 := hpsi q a l ⌊x⌋₊ hq hcop hl hfl_ge
    have hmono : Real.sqrt (⌊x⌋₊ : ℝ) * (Real.log (2 * (q : ℝ) * (⌊x⌋₊ : ℝ))) ^ 2 ≤
        Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := by
      have hll : 0 ≤ Real.log (2 * (q : ℝ) * (⌊x⌋₊ : ℝ)) := Real.log_nonneg (by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hl2 : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (hl.trans hfl_ge)
        nlinarith)
      have hle : Real.log (2 * (q : ℝ) * (⌊x⌋₊ : ℝ)) ≤ Real.log (2 * (q : ℝ) * (u : ℝ)) :=
        Real.log_le_log (by
          have : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (hl.trans hfl_ge)
          positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hfl_le) (by positivity))
      exact mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hfl_le)) (by nlinarith)
        (by positivity) (Real.sqrt_nonneg _)
    have h1' : |(∑ k ∈ (Finset.Ioc l ⌊x⌋₊).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - ((⌊x⌋₊ : ℝ) - (l : ℝ)) / (q.totient : ℝ)| ≤
        Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hmono hCp.le
      rw [← mul_assoc, ← mul_assoc] at hm
      exact h1.trans hm
    linarith
  -- Apply Abel summation to g(t) = 1/log 2 - 1/log t (monotone increasing, nonneg, ≤ 1/log 2)!
  let g : ℝ → ℝ := fun t => 1 / Real.log 2 - 1 / Real.log t
  have habel_diff : |∑ k ∈ Finset.Ioc l u, (1 / Real.log k) * eSeq k| ≤
      3 / Real.log 2 * (Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 + 1) := by
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hE_nn : 0 ≤ Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 + 1 := by
      positivity
    have h1 := sum_ap_abel_monotone hl hlu hE_nn (by positivity : 0 ≤ 1 / Real.log 2) hpref (g := g)
      (fun t ht s hs hts => by
        dsimp only [g]
        have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        have := Real.log_le_log (by linarith [ht.1]) hts
        linarith [one_div_le_one_div_of_le hlt this])
      (fun t ht => by
        dsimp only [g]
        have := Real.log_le_log (by norm_num) (by linarith [ht.1] : (2 : ℝ) ≤ t)
        linarith [one_div_le_one_div_of_le hlog2 this])
      (fun t ht => by
        dsimp only [g]
        have : 0 ≤ 1 / Real.log t := div_nonneg zero_le_one (Real.log_nonneg (by linarith [ht.1]))
        linarith)
      (fun t ht => by
        dsimp only [g]
        have ht0 : 0 < t := by linarith [ht.1]
        have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
        exact (differentiableAt_const _).sub ((differentiableAt_const 1).div (Real.differentiableAt_log ht0.ne') hlt))
      (by
        apply IntegrableOn.congr_fun (f := fun t : ℝ => 1 / (t * (Real.log t) ^ 2)) _ _ measurableSet_Icc
        · apply ContinuousOn.integrableOn_compact isCompact_Icc
          exact continuousOn_const.div
            (continuousOn_id.mul ((Real.continuousOn_log.mono (fun t ht => by
              change t ≠ 0; linarith [ht.1])).pow 2))
            (fun t ht => mul_ne_zero (by linarith [ht.1])
              (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'))
        · intro t ht
          have ht0 : 0 < t := by linarith [ht.1]
          have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
          have hd : HasDerivAt g (1 / (t * (Real.log t) ^ 2)) t := by
            have hd1 : HasDerivAt (fun x : ℝ => 1 / Real.log x) (-(t⁻¹) / (Real.log t) ^ 2) t := by
              simpa only [one_div] using (Real.hasDerivAt_log ht0.ne').fun_inv hlt
            have hd2 : HasDerivAt (fun x : ℝ => 1 / Real.log 2 - 1 / Real.log x)
                (0 - -(t⁻¹) / (Real.log t) ^ 2) t :=
              (hasDerivAt_const t (1 / Real.log 2)).sub hd1
            have heq_v : (0 : ℝ) - -(t⁻¹) / (Real.log t) ^ 2 = 1 / (t * (Real.log t) ^ 2) := by
              have hne_t : t ≠ 0 := ht0.ne'
              field_simp [hne_t, hlt]; ring
            exact heq_v ▸ hd2
          exact hd.deriv.symm)
    -- Rewrite (1/log 2) * eSeq k - (1/log k) * eSeq k
    have hsplit_g : (∑ k ∈ Finset.Ioc l u, (1 / Real.log k) * eSeq k) =
        (1 / Real.log 2) * (∑ k ∈ Finset.Ioc l u, eSeq k) -
          ∑ k ∈ Finset.Ioc l u, g k * eSeq k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [g]; ring
    rw [hsplit_g]
    have h0 : |∑ k ∈ Finset.Ioc l u, eSeq k| ≤
        Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 + 1 := by
      have := hpref (u : ℝ) (by exact_mod_cast hlu) le_rfl
      rwa [Nat.floor_natCast] at this
    calc |(1 / Real.log 2) * (∑ k ∈ Finset.Ioc l u, eSeq k) - ∑ k ∈ Finset.Ioc l u, g k * eSeq k|
        ≤ |(1 / Real.log 2) * (∑ k ∈ Finset.Ioc l u, eSeq k)| + |∑ k ∈ Finset.Ioc l u, g k * eSeq k| :=
          abs_sub _ _
      _ = (1 / Real.log 2) * |∑ k ∈ Finset.Ioc l u, eSeq k| + |∑ k ∈ Finset.Ioc l u, g k * eSeq k| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (1 / Real.log 2) * (Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 + 1) +
          2 * (1 / Real.log 2) * (Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 + 1) := by
          have := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 1 / Real.log 2)
          linarith
      _ = 3 / Real.log 2 * (Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 + 1) := by
          ring
  --Wait: 3/log 2 ≤ 4/log 2! Also compare Σ_{k ∈ Ioc l u} 1/log k with ∫_l^u dt/log t (≤ 1/log 2)!
  have hsum_int := sum_inv_log_sub_integral hl hlu
  -- Prime powers p^m (m ≥ 2) in Ioc l u: count is ≤ √u * (log u / log 2) ≤ 2 * √u * log(2 q u)^2
  have hpp_bd : |(∑ k ∈ (Finset.Ioc l u).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k / Real.log k) -
      (∑ p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ))| ≤
      2 * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := by
    have hdiff : (∑ k ∈ (Finset.Ioc l u).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k / Real.log k) -
        (∑ p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) =
        ∑ k ∈ (Finset.Ioc l u).filter (fun k => k % q = a % q ∧ IsPrimePow k ∧ ¬ k.Prime),
          ArithmeticFunction.vonMangoldt k / Real.log k := by
      have hpart : (Finset.Ioc l u).filter (fun k => k % q = a % q) =
          (Finset.Ioc l u).filter (fun k => k.Prime ∧ k % q = a % q) ∪
          (Finset.Ioc l u).filter (fun k => k % q = a % q ∧ ¬ k.Prime) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      have hdisj : Disjoint ((Finset.Ioc l u).filter (fun k => k.Prime ∧ k % q = a % q))
          ((Finset.Ioc l u).filter (fun k => k % q = a % q ∧ ¬ k.Prime)) :=
        Finset.disjoint_left.mpr fun k h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.1
      rw [hpart, Finset.sum_union hdisj]
      have hpr_eq : ∑ p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q),
          ArithmeticFunction.vonMangoldt p / Real.log p =
          ∑ p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2.1
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpr,
          div_self (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne']
      rw [hpr_eq, add_sub_cancel_left]
      symm; refine Finset.sum_subset (fun k hk => by
        have := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨this.1, this.2.1, this.2.2.2⟩) ?_
      intro k hk hnk
      have hkf := Finset.mem_filter.mp hk
      have hnp : ¬ IsPrimePow k := fun hp => hnk (Finset.mem_filter.mpr ⟨hkf.1, hkf.2.1, hp, hkf.2.2⟩)
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp, zero_div]
    rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun k hk =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).1; omega))))]
    have hle1 : ∀ k ∈ (Finset.Ioc l u).filter (fun k => k % q = a % q ∧ IsPrimePow k ∧ ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k / Real.log k ≤ 1 := fun k hk => by
      have hkf := Finset.mem_filter.mp hk
      obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff _).mp hkf.2.2.1
      rw [ArithmeticFunction.vonMangoldt_apply_pow hm.ne', ArithmeticFunction.vonMangoldt_apply_prime hp,
        Nat.cast_pow, Real.log_pow]
      have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [div_le_one (by positivity)]; nlinarith
    let Spp := (Finset.Icc 2 ⌊Real.sqrt (u : ℝ)⌋₊ ×ˢ Finset.Icc 2 (Nat.log 2 u + 1)).image
      (fun pm => pm.1 ^ pm.2)
    have hsub : (Finset.Ioc l u).filter (fun k => k % q = a % q ∧ IsPrimePow k ∧ ¬ k.Prime) ⊆ Spp := by
      intro k hk
      have hkf := Finset.mem_filter.mp hk
      have hku := (Finset.mem_Ioc.mp hkf.1).2
      obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff _).mp hkf.2.2.1
      have hm2 : 2 ≤ m := by
        by_contra hlt; have : m = 1 := by omega
        subst this; exact hkf.2.2.2 (by simpa using hp)
      have hp_sq : p ^ 2 ≤ u := (Nat.pow_le_pow_right hp.pos hm2).trans hku
      have hp_le : p ≤ ⌊Real.sqrt (u : ℝ)⌋₊ :=
        Nat.le_floor (by
          have : (p : ℝ) ^ 2 ≤ (u : ℝ) := by exact_mod_cast hp_sq
          rw [Real.le_sqrt (by positivity) (by positivity)]; exact this)
      have hm_le : m ≤ Nat.log 2 u + 1 := by
        have h2m : 2 ^ m ≤ u := (Nat.pow_le_pow_left hp.two_le m).trans hku
        exact (Nat.le_log_of_pow_le (by decide) h2m).trans (Nat.le_succ _)
      exact Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨hm2, hm_le⟩⟩, rfl⟩
    calc ∑ k ∈ (Finset.Ioc l u).filter (fun k => k % q = a % q ∧ IsPrimePow k ∧ ¬ k.Prime),
          ArithmeticFunction.vonMangoldt k / Real.log k
        ≤ (((Finset.Ioc l u).filter (fun k => k % q = a % q ∧ IsPrimePow k ∧ ¬ k.Prime)).card : ℝ) := by
          simpa using Finset.sum_le_sum hle1
      _ ≤ (Spp.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ (⌊Real.sqrt (u : ℝ)⌋₊ : ℝ) * ((Nat.log 2 u : ℕ) : ℝ) := by
          have hc := Finset.card_image_le (f := fun pm : ℕ × ℕ => pm.1 ^ pm.2)
            (s := Finset.Icc 2 ⌊Real.sqrt (u : ℝ)⌋₊ ×ˢ Finset.Icc 2 (Nat.log 2 u + 1))
          rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at hc
          exact_mod_cast hc.trans (by
            have h1 : Nat.log 2 u + 1 + 1 - 2 = Nat.log 2 u := by omega
            have h2 : ⌊Real.sqrt (u : ℝ)⌋₊ + 1 - 2 ≤ ⌊Real.sqrt (u : ℝ)⌋₊ := by omega
            rw [h1]; exact Nat.mul_le_mul_right _ h2)
      _ ≤ Real.sqrt (u : ℝ) * (Real.log u / Real.log 2) := by
          refine mul_le_mul (Nat.floor_le (Real.sqrt_nonneg _)) ?_ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
          have h2 : (2 : ℝ) ^ Nat.log 2 u ≤ (u : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega : u ≠ 0)
          have := Real.log_le_log (by positivity) h2
          rw [Real.log_pow] at this
          exact (le_div_iff₀ hlog2).mpr this
      _ ≤ 2 * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := by
          have hlu1 : Real.log 2 ≤ Real.log (2 * (q : ℝ) * (u : ℝ)) :=
            Real.log_le_log (by norm_num) (by
              have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
              have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hl.trans hlu)
              nlinarith)
          have hlu2 : Real.log u ≤ Real.log (2 * (q : ℝ) * (u : ℝ)) :=
            Real.log_le_log (by exact_mod_cast (show 0 < u by omega)) (by
              have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
              nlinarith [show (0 : ℝ) ≤ u by positivity])
          have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
            rw [one_div, Real.log_inv] at this; linarith
          have hsq : Real.log u / Real.log 2 ≤ 2 * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := by
            have : Real.log u / Real.log 2 ≤ 2 * Real.log u := by
              rw [div_le_iff₀ hlog2]; nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ u by exact_mod_cast (show 1 ≤ u by omega))]
            have : 1 ≤ Real.log (2 * (q : ℝ) * (u : ℝ)) := by
              have h4 : Real.log 4 ≤ Real.log (2 * (q : ℝ) * (u : ℝ)) :=
                Real.log_le_log (by norm_num) (by
                  have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
                  have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hl.trans hlu)
                  nlinarith)
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h4; norm_num at h4; linarith
            nlinarith
          nlinarith [Real.sqrt_nonneg (u : ℝ)]
  -- Combine habel_diff, hsum_int, hpp_bd
  have heq_e : (∑ k ∈ Finset.Ioc l u, (1 / Real.log k) * eSeq k) =
      (∑ k ∈ (Finset.Ioc l u).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k / Real.log k) -
      (∑ k ∈ Finset.Ioc l u, (1 : ℝ) / Real.log k) / (q.totient : ℝ) := by
    simp only [eSeq, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, ← Finset.sum_filter,
      Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => by ring
    · refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq_e] at habel_diff
  have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlog_ge : (1 : ℝ) ≤ Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (u : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ u by omega))
    have h2 : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * (u : ℝ)) := by
      have h4 : Real.log 4 ≤ Real.log (2 * (q : ℝ) * (u : ℝ)) :=
        Real.log_le_log (by norm_num) (by
          have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hl.trans hlu)
          nlinarith)
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [one_div, Real.log_inv] at this; linarith
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h4; norm_num at h4; linarith
    nlinarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at this; linarith
  have hdiv_int : |(∑ k ∈ Finset.Ioc l u, (1 : ℝ) / Real.log k) / (q.totient : ℝ) -
      (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤ 1 / Real.log 2 := by
    rw [← sub_div, abs_div, abs_of_pos hq0]
    exact (div_le_self (abs_nonneg _) hphi1).trans hsum_int
  have htri : |(∑ p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤
      2 * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 +
      3 / Real.log 2 * (Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 + 1) +
      1 / Real.log 2 := by
    have t1 := abs_sub_le
      (∑ p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ))
      (∑ k ∈ (Finset.Ioc l u).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k / Real.log k)
      ((∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ))
    have t2 := abs_sub_le
      (∑ k ∈ (Finset.Ioc l u).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k / Real.log k)
      ((∑ k ∈ Finset.Ioc l u, (1 : ℝ) / Real.log k) / (q.totient : ℝ))
      ((∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ))
    rw [abs_sub_comm] at hpp_bd
    linarith
  set Z : ℝ := Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2
  have h4l2 : 4 / Real.log 2 ≤ 8 := by rw [div_le_iff₀ hlog2]; linarith
  have hA : 3 / Real.log 2 * (Cp * Z) ≤ 4 * Cp / Real.log 2 * Z := by
    have : 3 / Real.log 2 ≤ 4 / Real.log 2 := by
      exact div_le_div_of_nonneg_right (by norm_num) hlog2.le
    calc 3 / Real.log 2 * (Cp * Z) = (3 / Real.log 2) * (Cp * Z) := rfl
      _ ≤ (4 / Real.log 2) * (Cp * Z) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 4 * Cp / Real.log 2 * Z := by ring
  have hB : 3 / Real.log 2 * 1 + 1 / Real.log 2 = 4 / Real.log 2 := by ring
  calc _ ≤ 2 * Z + 3 / Real.log 2 * (Cp * Z + 1) + 1 / Real.log 2 := by
        dsimp only [Z]; linarith [htri]
    _ = 2 * Z + 3 / Real.log 2 * (Cp * Z) + (3 / Real.log 2 * 1 + 1 / Real.log 2) := by ring
    _ ≤ 2 * Z + 4 * Cp / Real.log 2 * Z + 8 * Z := by linarith [mul_le_mul_of_nonneg_left hlog_ge (by norm_num : (0 : ℝ) ≤ 8)]
    _ ≤ (4 * Cp / Real.log 2 + 10) * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := by
        dsimp only [Z]; linarith

theorem prime_ap_monotone {C : ℝ} (hC : 0 < C)
    (hpa : ∀ q a l u : ℕ, 1 ≤ q → Nat.Coprime a q → 2 ≤ l → l ≤ u →
      |(∑ _p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤
        C * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2)
    {q a l u : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) (hl : 2 ≤ l) (hlu : l ≤ u)
    {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_mono : ∀ t ∈ Set.Icc (l : ℝ) (u : ℝ), ∀ s ∈ Set.Icc (l : ℝ) (u : ℝ),
      t ≤ s → g t ≤ g s)
    (hg_nn : ∀ t ∈ Set.Icc (l : ℝ) (u : ℝ), 0 ≤ g t)
    (hg_bd : ∀ t ∈ Set.Icc (l : ℝ) (u : ℝ), g t ≤ M)
    (hg_diff : ∀ t ∈ Set.Icc (l : ℝ) (u : ℝ), DifferentiableAt ℝ g t)
    (hg_int : IntegrableOn (deriv g) (Set.Icc (l : ℝ) (u : ℝ))) :
    |(∑ p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), g p) -
      (∫ t in (l : ℝ)..(u : ℝ), g t / Real.log t) / (q.totient : ℝ)| ≤
      2 * M * (C * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 + 4) := by
  let E : ℝ := C * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 + 2
  have hE_nn : 0 ≤ E := by positivity
  -- Split g(k) * (1_{prime, AP} - 1/(φ q * log k)) and compare Σ g(k)/(φ q * log k) with ∫ g(t)/(φ q * log t)!
  let aSeq : ℕ → ℝ := fun k =>
    (if k.Prime ∧ k % q = a % q then (1 : ℝ) else 0) - 1 / ((q.totient : ℝ) * Real.log k)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at this; linarith
  have hpref (x : ℝ) (hxl : (l : ℝ) ≤ x) (hxu : x ≤ (u : ℝ)) :
      |∑ k ∈ Finset.Ioc l ⌊x⌋₊, aSeq k| ≤ E := by
    have hfl_ge : l ≤ ⌊x⌋₊ := Nat.le_floor hxl
    have hfl_le : ⌊x⌋₊ ≤ u := Nat.floor_le_of_le hxu
    have hp_bd := hpa q a l ⌊x⌋₊ hq hcop hl hfl_ge
    have hsum_int : |(∑ k ∈ Finset.Ioc l ⌊x⌋₊, (1 : ℝ) / Real.log k) -
        ∫ t in (l : ℝ)..(⌊x⌋₊ : ℝ), 1 / Real.log t| ≤ 2 :=
      (sum_inv_log_sub_integral hl hfl_ge).trans (by rw [div_le_iff₀ hlog2]; linarith)
    have hsplit_a : (∑ k ∈ Finset.Ioc l ⌊x⌋₊, aSeq k) =
        ((∑ p ∈ (Finset.Ioc l ⌊x⌋₊).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
          (∫ t in (l : ℝ)..(⌊x⌋₊ : ℝ), 1 / Real.log t) / (q.totient : ℝ)) +
        ((∫ t in (l : ℝ)..(⌊x⌋₊ : ℝ), 1 / Real.log t) -
          ∑ k ∈ Finset.Ioc l ⌊x⌋₊, (1 : ℝ) / Real.log k) / (q.totient : ℝ) := by
      simp only [aSeq, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_div,
        sub_div, div_div, mul_comm (q.totient : ℝ)]
      ring
    rw [hsplit_a]
    have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    have hmono : Real.sqrt (⌊x⌋₊ : ℝ) * (Real.log (2 * (q : ℝ) * (⌊x⌋₊ : ℝ))) ^ 2 ≤
        Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := by
      have hll : 0 ≤ Real.log (2 * (q : ℝ) * (⌊x⌋₊ : ℝ)) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (hl.trans hfl_ge)
        nlinarith)
      have hle : Real.log (2 * (q : ℝ) * (⌊x⌋₊ : ℝ)) ≤ Real.log (2 * (q : ℝ) * (u : ℝ)) :=
        Real.log_le_log (by
          have : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (hl.trans hfl_ge)
          positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hfl_le) (by positivity))
      exact mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hfl_le)) (by nlinarith)
        (by positivity) (Real.sqrt_nonneg _)
    have h1' : |(∑ p ∈ (Finset.Ioc l ⌊x⌋₊).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(⌊x⌋₊ : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤
        C * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hmono hC.le
      rw [← mul_assoc, ← mul_assoc] at hm
      exact hp_bd.trans hm
    have h2' : |((∫ t in (l : ℝ)..(⌊x⌋₊ : ℝ), 1 / Real.log t) -
        ∑ k ∈ Finset.Ioc l ⌊x⌋₊, (1 : ℝ) / Real.log k) / (q.totient : ℝ)| ≤ 2 := by
      have hqt_pos : (0 : ℝ) < (q.totient : ℝ) := by linarith
      rw [abs_div, abs_of_pos hqt_pos, abs_sub_comm]
      exact (div_le_self (abs_nonneg _) hphi1).trans hsum_int
    linarith [abs_add_le
      ((∑ p ∈ (Finset.Ioc l ⌊x⌋₊).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(⌊x⌋₊ : ℝ), 1 / Real.log t) / (q.totient : ℝ))
      (((∫ t in (l : ℝ)..(⌊x⌋₊ : ℝ), 1 / Real.log t) -
        ∑ k ∈ Finset.Ioc l ⌊x⌋₊, (1 : ℝ) / Real.log k) / (q.totient : ℝ))]
  have h1 := sum_ap_abel_monotone hl hlu hE_nn hM hpref hg_mono hg_nn hg_bd hg_diff hg_int
  have hsum_eq : (∑ k ∈ Finset.Ioc l u, g k * aSeq k) =
      (∑ p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), g p) -
      (∑ k ∈ Finset.Ioc l u, g k / Real.log k) / (q.totient : ℝ) := by
    simp only [aSeq, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum_eq] at h1
  -- Compare Σ g(k)/log k with ∫ g(t)/log t via telescoping on Ioc l u (error ≤ M / log 2 ≤ 2 * M)!
  have hriem : |(∑ k ∈ Finset.Ioc l u, g k / Real.log k) -
      ∫ t in (l : ℝ)..(u : ℝ), g t / Real.log t| ≤ 4 * M := by
    have hstep (m : ℕ) (hm : l ≤ m) (hmu : m < u) :
        |(g ((m + 1 : ℕ) : ℝ) / Real.log ((m + 1 : ℕ) : ℝ)) -
          ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t / Real.log t| ≤
          (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)) / Real.log 2 +
            g (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hl.trans hm)
      have hgm_nn : 0 ≤ g (m : ℝ) := hg_nn m ⟨by exact_mod_cast hm, by exact_mod_cast hmu.le⟩
      have hgm1_nn : 0 ≤ g ((m + 1 : ℕ) : ℝ) :=
        hg_nn ((m + 1 : ℕ) : ℝ) ⟨by exact_mod_cast (by omega : l ≤ m + 1), by exact_mod_cast hmu⟩
      have hgm_le : g (m : ℝ) ≤ g ((m + 1 : ℕ) : ℝ) :=
        hg_mono (m : ℝ) ⟨by exact_mod_cast hm, by exact_mod_cast hmu.le⟩
          ((m + 1 : ℕ) : ℝ) ⟨by exact_mod_cast (by omega : l ≤ m + 1), by exact_mod_cast hmu⟩
          (by push_cast; linarith)
      have hcont : IntervalIntegrable (fun t : ℝ => g t / Real.log t)
          volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
        (ContinuousOn.div
          (fun t ht => (hg_diff t (by
            have hm' : (l : ℝ) ≤ m := by exact_mod_cast hm
            have hu' : (m : ℝ) + 1 ≤ u := by exact_mod_cast (Nat.succ_le_of_lt hmu)
            rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;>
              exact ⟨by linarith, by linarith⟩)).continuousAt.continuousWithinAt)
          (Real.continuousOn_log.mono fun t ht => by
            change t ≠ 0
            rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;> linarith)
          fun t ht => (Real.log_pos (by
            rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;> linarith)).ne').intervalIntegrable
      have hlo : g (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) ≤
          ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t / Real.log t := by
        calc _ = ∫ _t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
          _ ≤ _ := intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const hcont
              fun t ht => by
                have htI : t ∈ Set.Icc (l : ℝ) (u : ℝ) :=
                  ⟨(by exact_mod_cast hm : (l : ℝ) ≤ m).trans ht.1,
                    ht.2.trans (by exact_mod_cast (Nat.succ_le_of_lt hmu))⟩
                exact div_le_div₀
                  (hg_nn t htI)
                  (hg_mono (m : ℝ) ⟨by exact_mod_cast hm, by exact_mod_cast hmu.le⟩ t htI ht.1)
                  (Real.log_pos (by linarith [ht.1]))
                  (Real.log_le_log (by linarith [ht.1]) ht.2)
      have hhi : (∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t / Real.log t) ≤
          g ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ) := by
        calc _ ≤ ∫ _t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ) :=
              intervalIntegral.integral_mono_on (by push_cast; linarith) hcont intervalIntegrable_const
                fun t ht => div_le_div₀
                  hgm1_nn
                  (hg_mono t ⟨(by exact_mod_cast hm : (l : ℝ) ≤ m).trans ht.1,
                      ht.2.trans (by exact_mod_cast (Nat.succ_le_of_lt hmu))⟩
                    ((m + 1 : ℕ) : ℝ) ⟨by exact_mod_cast (by omega : l ≤ m + 1), by exact_mod_cast hmu⟩ ht.2)
                  (Real.log_pos (by linarith))
                  (Real.log_le_log (by linarith) ht.1)
          _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      have hl_ge : 1 / Real.log ((m + 1 : ℕ) : ℝ) ≤ 1 / Real.log 2 :=
        one_div_le_one_div_of_le hlog2 (Real.log_le_log (by norm_num) (by push_cast; linarith))
      have hm_ge : 1 / Real.log (m : ℝ) ≤ 1 / Real.log 2 :=
        one_div_le_one_div_of_le hlog2 (Real.log_le_log (by norm_num) hm2)
      have hdiff1 : g ((m + 1 : ℕ) : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) -
          g (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) ≤ (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)) / Real.log 2 := by
        rw [← sub_div, div_eq_mul_one_div (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)),
          div_eq_mul_one_div (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ))]
        exact mul_le_mul_of_nonneg_left hl_ge (by linarith)
      have hdiff2 : g ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ) -
          g ((m + 1 : ℕ) : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) ≤
          (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)) / Real.log 2 +
            g (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
        have hpos_d : 0 ≤ 1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) := by
          linarith [one_div_le_one_div_of_le (Real.log_pos (by linarith))
            (Real.log_le_log (by linarith) (by push_cast; linarith : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ)))]
        have hle_d : 1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) ≤ 1 / Real.log 2 := by
          linarith [show 0 ≤ 1 / Real.log ((m + 1 : ℕ) : ℝ) by positivity]
        calc g ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ) -
              g ((m + 1 : ℕ) : ℝ) / Real.log ((m + 1 : ℕ) : ℝ)
            = (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) +
              g (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by ring
          _ ≤ (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)) * (1 / Real.log 2) +
              g (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
              gcongr
          _ = _ := by ring
      have h_inv_le : 1 / Real.log ((m + 1 : ℕ) : ℝ) ≤ 1 / Real.log (m : ℝ) :=
        one_div_le_one_div_of_le (Real.log_pos (by linarith))
          (Real.log_le_log (by linarith) (by push_cast; linarith : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ)))
      have hterm_nn : 0 ≤ g (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) :=
        mul_nonneg hgm_nn (by linarith)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum_step : ∀ m : ℕ, l ≤ m → m ≤ u →
        |(∑ k ∈ Finset.Ioc l m, g k / Real.log k) - ∫ t in (l : ℝ)..(m : ℝ), g t / Real.log t| ≤
          (g m - g l) / Real.log 2 + M * (1 / Real.log l - 1 / Real.log m) := by
      intro m hm hmu
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hlm : l = m + 1
        · subst hlm
          rw [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, intervalIntegral.integral_same,
            sub_self, abs_zero, sub_self, zero_div, sub_self, mul_zero, add_zero]
        · rw [Finset.sum_Ioc_succ_top (by omega : l ≤ m)]
          have ha : IntervalIntegrable (fun t : ℝ => g t / Real.log t) volume (l : ℝ) (m : ℝ) :=
            (ContinuousOn.div
              (fun t ht => (hg_diff t (by
                have hl' : (l : ℝ) ≤ m := by exact_mod_cast (by omega : l ≤ m)
                have hm' : (m : ℝ) ≤ u := by exact_mod_cast (by omega : m ≤ u)
                rcases Set.mem_uIcc.mp ht with h | h <;> exact ⟨by linarith, by linarith⟩)).continuousAt.continuousWithinAt)
              (Real.continuousOn_log.mono fun t ht => by
                change t ≠ 0
                rcases Set.mem_uIcc.mp ht with h | h <;>
                  linarith [show (2 : ℝ) ≤ l by exact_mod_cast hl,
                    show (l : ℝ) ≤ m by exact_mod_cast (by omega : l ≤ m)])
              fun t ht => (Real.log_pos (by
                rcases Set.mem_uIcc.mp ht with h | h <;>
                  linarith [show (2 : ℝ) ≤ l by exact_mod_cast hl,
                    show (l : ℝ) ≤ m by exact_mod_cast (by omega : l ≤ m)])).ne').intervalIntegrable
          have hb : IntervalIntegrable (fun t : ℝ => g t / Real.log t) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
            (ContinuousOn.div
              (fun t ht => (hg_diff t (by
                have hl' : (l : ℝ) ≤ m := by exact_mod_cast (by omega : l ≤ m)
                have hu' : (m : ℝ) + 1 ≤ u := by exact_mod_cast hmu
                rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;>
                  exact ⟨by linarith, by linarith⟩)).continuousAt.continuousWithinAt)
              (Real.continuousOn_log.mono fun t ht => by
                change t ≠ 0
                rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;>
                  linarith [show (2 : ℝ) ≤ m by exact_mod_cast (by omega : 2 ≤ m)])
              fun t ht => (Real.log_pos (by
                rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;>
                  linarith [show (2 : ℝ) ≤ m by exact_mod_cast (by omega : 2 ≤ m)])).ne').intervalIntegrable
          rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
          have h1 := ih (by omega) (by omega)
          have h2 := hstep m (by omega) (by omega)
          have hgmM : g (m : ℝ) ≤ M := hg_bd m ⟨by exact_mod_cast (by omega : l ≤ m), by exact_mod_cast (by omega : m ≤ u)⟩
          have hd_nn : 0 ≤ 1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) := by
            linarith [one_div_le_one_div_of_le
              (Real.log_pos (by linarith [show (2 : ℝ) ≤ m by exact_mod_cast (by omega : 2 ≤ m)]))
              (Real.log_le_log (by linarith [show (2 : ℝ) ≤ m by exact_mod_cast (by omega : 2 ≤ m)])
                (by push_cast; linarith : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ)))]
          have htri := abs_add_le
            ((∑ k ∈ Finset.Ioc l m, g k / Real.log k) - ∫ t in (l : ℝ)..(m : ℝ), g t / Real.log t)
            (g ((m + 1 : ℕ) : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) -
              ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t / Real.log t)
          have hsum_eq' :
              (∑ k ∈ Finset.Ioc l m, g k / Real.log k) + g ((m + 1 : ℕ) : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) -
              ((∫ t in (l : ℝ)..(m : ℝ), g t / Real.log t) + ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t / Real.log t) =
              ((∑ k ∈ Finset.Ioc l m, g k / Real.log k) - ∫ t in (l : ℝ)..(m : ℝ), g t / Real.log t) +
              (g ((m + 1 : ℕ) : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) - ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t / Real.log t) := by ring
          rw [hsum_eq']
          have htel1 : (g m - g l) / Real.log 2 + (g ((m + 1 : ℕ) : ℝ) - g m) / Real.log 2 =
              (g ((m + 1 : ℕ) : ℝ) - g l) / Real.log 2 := by ring
          have htel2 := mul_le_mul_of_nonneg_right hgmM hd_nn
          linarith
    have hb := hsum_step u hlu le_rfl
    have hguM := hg_bd u ⟨by exact_mod_cast hlu, le_rfl⟩
    have hgl0 := hg_nn l ⟨le_rfl, by exact_mod_cast hlu⟩
    have hll : 1 / Real.log (l : ℝ) ≤ 1 / Real.log 2 :=
      one_div_le_one_div_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hl))
    have hu0 : 0 ≤ 1 / Real.log (u : ℝ) := by positivity
    have hinv2 : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2]; linarith
    have h1r : (g u - g l) / Real.log 2 ≤ M * (1 / Real.log 2) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2r : M * (1 / Real.log l - 1 / Real.log u) ≤ M * (1 / Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hM
    have h3r : M * (1 / Real.log 2) ≤ 2 * M := by
      have := mul_le_mul_of_nonneg_left hinv2 hM; linarith
    linarith
  have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqt_pos : (0 : ℝ) < (q.totient : ℝ) := by linarith
  have hdiv : |(∑ k ∈ Finset.Ioc l u, g k / Real.log k) / (q.totient : ℝ) -
      (∫ t in (l : ℝ)..(u : ℝ), g t / Real.log t) / (q.totient : ℝ)| ≤ 4 * M := by
    rw [← sub_div, abs_div, abs_of_pos hqt_pos]
    exact (div_le_self (abs_nonneg _) hphi1).trans hriem
  have htri_fin := abs_sub_le
    (∑ p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), g p)
    ((∑ k ∈ Finset.Ioc l u, g k / Real.log k) / (q.totient : ℝ))
    ((∫ t in (l : ℝ)..(u : ℝ), g t / Real.log t) / (q.totient : ℝ))
  dsimp only [E] at h1
  linarith

-- Elementary bounds on log(4/3) and log(3/2)
theorem log_four_thirds_ge : (9 / 32 : ℝ) ≤ Real.log (4 / 3) := by
  have hder : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4),
      HasDerivAt (fun t : ℝ => -Real.log (1 - t) - t - t ^ 2 / 2) (x ^ 2 / (1 - x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa only [id_eq, zero_sub] using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) (1 / (1 - x)) x := by
      have := (h1.log (by linarith [hx.2])).neg
      convert this using 1; field_simp
    have h3 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    have h4 : HasDerivAt (fun t : ℝ => -Real.log (1 - t) - t - t ^ 2 / 2)
        (1 / (1 - x) - 1 - x) x :=
      (h2.sub (hasDerivAt_id x)).sub h3
    have heq : 1 / (1 - x) - 1 - x = x ^ 2 / (1 - x) := by
      field_simp [show 1 - x ≠ 0 by linarith [hx.2]]; ring
    exact heq ▸ h4
  have hmono : MonotoneOn (fun t : ℝ => -Real.log (1 - t) - t - t ^ 2 / 2) (Set.Icc 0 (1 / 4)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hder x (interior_subset hx)).deriv]
        have hxI := interior_subset hx
        exact div_nonneg (sq_nonneg x) (by linarith [hxI.2]))
  have hval := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have heq : -Real.log (1 - 1 / 4 : ℝ) = Real.log (4 / 3) := by
    rw [show (1 - 1 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  simp only [sub_zero, Real.log_one, neg_zero] at hval
  norm_num at hval
  linarith

theorem log_three_halves_le : Real.log (3 / 2) ≤ (5 / 12 : ℝ) := by
  have hder : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t))
        (x ^ 3 / (1 + x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
      simpa only [id_eq, zero_add] using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
    have h2 := h1.log (by linarith [hx.1])
    have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    have hp3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).div_const 3 using 1; ring
    have h4 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t))
        (1 - x + x ^ 2 - 1 / (1 + x)) x :=
      (((hasDerivAt_id x).sub hp2).add hp3).sub h2
    have heq : 1 - x + x ^ 2 - 1 / (1 + x) = x ^ 3 / (1 + x) := by
      field_simp [show 1 + x ≠ 0 by linarith [hx.1]]; ring
    exact heq ▸ h4
  have hmono : MonotoneOn (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t))
      (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hder x (interior_subset hx)).deriv]
        have hxI := interior_subset hx
        exact div_nonneg (pow_nonneg hxI.1 3) (by linarith [hxI.1]))
  have hval := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  norm_num at hval
  linarith

-- Exact integral ∫_a^b dt / (t * log t * (log n - log t)) = (1 / log n) * log(log b / (log n - log b) / (log a / (log n - log a)))
theorem integral_inv_t_log_log {n a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (hbn : b < n) :
    (∫ t in a..b, 1 / (t * Real.log t * (Real.log n - Real.log t))) =
      (Real.log (Real.log b / (Real.log n - Real.log b)) -
       Real.log (Real.log a / (Real.log n - Real.log a))) / Real.log n := by
  have hn1 : 1 < n := lt_of_lt_of_le ha (hab.trans hbn.le)
  have hln_pos : 0 < Real.log n := Real.log_pos hn1
  let F : ℝ → ℝ := fun t => Real.log (Real.log t / (Real.log n - Real.log t)) / Real.log n
  have hder (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt F (1 / (t * Real.log t * (Real.log n - Real.log t))) t := by
    have htI : a ≤ t ∧ t ≤ b := by
      rcases Set.mem_uIcc.mp ht with h | h <;> exact ⟨by linarith, by linarith⟩
    have ht0 : 0 < t := by linarith
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have hsub_pos : 0 < Real.log n - Real.log t := by
      linarith [Real.log_lt_log ht0 (lt_of_le_of_lt htI.2 hbn)]
    have hq_pos : 0 < Real.log t / (Real.log n - Real.log t) := div_pos hlt_pos hsub_pos
    have hd_num : HasDerivAt Real.log (t⁻¹) t := Real.hasDerivAt_log ht0.ne'
    have hd_den : HasDerivAt (fun x : ℝ => Real.log n - Real.log x) (-t⁻¹) t := by
      have := (hasDerivAt_const t (Real.log n)).sub hd_num
      convert this using 1; ring
    have hd_q := hd_num.div hd_den hsub_pos.ne'
    have hd_l := hd_q.log hq_pos.ne'
    convert hd_l.div_const (Real.log n) using 1
    simp only [Pi.div_apply]
    field_simp [ht0.ne', hlt_pos.ne', hsub_pos.ne', hln_pos.ne']
    ring
  have hcont : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t * (Real.log n - Real.log t)))
      volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    have hlog_c : ContinuousOn Real.log (Set.uIcc a b) :=
      Real.continuousOn_log.mono fun t ht => by
        change t ≠ 0; rcases Set.mem_uIcc.mp ht with h | h <;> linarith
    refine continuousOn_const.div ((continuousOn_id.mul hlog_c).mul (continuousOn_const.sub hlog_c)) ?_
    intro t ht
    have htI : a ≤ t ∧ t ≤ b := by
      rcases Set.mem_uIcc.mp ht with h | h <;> exact ⟨by linarith, by linarith⟩
    exact mul_ne_zero (mul_ne_zero (by linarith) (Real.log_pos (by linarith)).ne')
      (sub_pos.mpr (Real.log_lt_log (by linarith) (lt_of_le_of_lt htI.2 hbn))).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont]
  dsimp only [F]; ring

end Mv01Primes

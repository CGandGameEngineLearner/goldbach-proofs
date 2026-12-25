import Mathlib

open Real Stirling

-- The numerator needs the other direction of Stirling's estimate.
-- Compare its normalized factorial to the very first positive term.
private lemma escFacUpper (n : ℕ) (hn : 0 < n) :
    log (n.factorial : ℝ) ≤ n * log n - n + log n / 2 + 1 := by
  have hu : log (stirlingSeq n) ≤ log (stirlingSeq 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact log_stirlingSeq'_antitone (Nat.zero_le m)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [log_stirlingSeq_formula n, stirlingSeq_one, log_div (exp_pos _).ne' (by positivity),
    log_exp, log_sqrt (by norm_num), log_mul (by norm_num) hn', log_div hn' (exp_pos _).ne',
    log_exp] at hu
  linarith

private lemma escLogConst :
    1 + log 5 / 2 ≤ log (2 * π) + log 2 := by
  have a : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
  have b : log 5 ≤ log ((3 : ℝ) ^ 2) := log_le_log (by norm_num) (by norm_num)
  have c : log ((3 : ℝ) ^ 2) ≤ log (2 * π * 2) :=
    log_le_log (by norm_num) (by linarith [pi_gt_three])
  rw [log_mul (by positivity) (by norm_num)] at c
  rw [log_pow, Nat.cast_ofNat] at b c
  linarith

private lemma escEntropyIdentity (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x+y) * binEntropy (x / (x+y)) =
      (x+y) * log (x+y) - x * log x - y * log y := by
  have hz : 0 < x+y := by positivity
  have hs : 1 - x / (x+y) = y / (x+y) := by field_simp; ring
  rw [binEntropy, hs, log_inv, log_inv, log_div hx.ne' hz.ne', log_div hy.ne' hz.ne']
  field_simp
  ring

private theorem escapeStirlingLocal : (by
  classical
  exact (∀ k t : ℕ, 0 < t → t < k → let p : ℝ := (t : ℝ) / k; 11 / 20 ≤ p → p ≤ 5 / 8 → Real.log (k.choose t : ℝ) ≤ Real.log 2 - Real.log k / 2 + (k : ℝ) * Real.binEntropy p)) := by
  intro k t ht htk
  let r := k - t
  have hr : 0 < r := Nat.sub_pos_of_lt htk
  have hk : 0 < k := lt_trans ht htk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have he : (t : ℝ) + r = k := by exact_mod_cast Nat.add_sub_of_le htk.le
  change 11 / 20 ≤ (t : ℝ) / k → (t : ℝ) / k ≤ 5 / 8 → _
  intro h1 h2
  have hl := (le_div_iff₀ hk').mp h1
  have hu := (div_le_iff₀ hk').mp h2
  -- The proportions guarantee a uniform lower bound on t (k-t).
  have hp : (k : ℝ)^2 ≤ 5 * (t : ℝ) * r := by
    have hb : 3 / 8 * (k : ℝ) ≤ r := by linarith
    have hm := mul_le_mul hl hb (by positivity) ht'.le
    nlinarith [sq_nonneg (k : ℝ)]
  have hs := log_le_log (by positivity) hp
  rw [log_pow, Nat.cast_ofNat, log_mul (by positivity) hr'.ne',
    log_mul (by norm_num) ht'.ne'] at hs
  have hc : 0 < (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htk.le
  have hfac : (k.choose t : ℝ) * t.factorial * r.factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial htk.le
  have hlog := congrArg Real.log hfac
  rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity)] at hlog
  have hi := escEntropyIdentity t r ht' hr'
  rw [he] at hi
  change log (k.choose t : ℝ) ≤ log 2 - log k / 2 + k * binEntropy ((t : ℝ) / k)
  linarith only [he, hs, hi, hlog, escFacUpper k hk, escLogConst,
    le_log_factorial_stirling ht.ne', le_log_factorial_stirling hr.ne']

open Real

-- The entropy is below its tangent. Apply log u ≤ u - 1 to the
-- ratios of the two coordinates of the probability vectors.
private lemma escapeTangent {a p : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    binEntropy p ≤ binEntropy a + (p - a) * (log (1-a) - log a) := by
  have hq := sub_pos.mpr hp1
  have hb := sub_pos.mpr ha1
  have term (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      x * (log y - log x) ≤ y - x := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    rwa [log_div hy.ne' hx.ne', mul_sub x (y / x), mul_div_cancel₀ _ hx.ne', mul_one] at h
  simp only [binEntropy, log_inv]
  linarith only [term p a hp ha, term (1-p) (1-a) hq hb]

private lemma escapeLogSmall {x : ℝ} (hx : 64 ≤ x) : log x / 2 + 1 ≤ x / 20 := by
  have h := log_le_sub_one_of_pos (show 0 < x / 64 by linarith)
  rw [log_div (by linarith) (by norm_num)] at h
  have h64 : log 64 = 6 * log 2 := by
    rw [show (64 : ℝ) = 2^6 by norm_num, log_pow, Nat.cast_ofNat]
  linarith [log_two_lt_d9]

private lemma escapeDerivativeBounds {a : ℝ} (ha : 3/5 < a) (ha1 : a < 5/8) :
    log (1 - a) - log a ≤ 0 ∧
    log 2 - (log (1 - a) - log a) ≤ log (10/3) := by
  have h : 0 < a := by linarith
  have h1 : 0 < 1-a := by linarith
  constructor
  · exact sub_nonpos.mpr (log_le_log h1 (by linarith))
  · have hm : 2 * a / (1 - a) ≤ 10 / 3 := (div_le_iff₀ h1).mpr (by linarith)
    have hl := log_le_log (div_pos (mul_pos (by norm_num) h) h1) hm
    rw [log_div (by positivity) h1.ne', log_mul (by norm_num) h.ne'] at hl
    linarith

private lemma escapeBalance {a x d : ℝ} (hd : 0 < log 3 - d) :
    log 2 - log x / 2 + x * (a * log 3) +
        ((a * x - log x / (2 * (log 3 - d))) - 1 - a * x) * d =
      log 2 - d + (a*x - log x / (2 * (log 3 - d))) * log 3 := by
  field_simp
  ring


theorem Conjectures.Collatz.EscapeCutoff : (by
  classical
  exact (∀ α : ℝ, (3 / 5 < α ∧ α < 5 / 8 ∧ Real.binEntropy α = α * Real.log 3) → let β : ℝ := α * Real.log 3 / Real.log 2; let γ : ℝ := Real.log 3 / (2 * (Real.log 3 - (Real.log (1 - α) - Real.log α))); ∀ k : ℕ, 64 ≤ k → let W : ℝ := (2 : ℝ) ^ (β * (k : ℝ)) * (k : ℝ) ^ (-γ); ∃ t : ℕ, 11 * k ≤ 20 * t ∧ t ≤ k ∧ (3 : ℝ) ^ t ≤ W ∧ (k.choose t : ℝ) ≤ (10 / 3 : ℝ) * W)) := by
  intro a ha
  rcases ha with ⟨ha, hb, root⟩
  intro β γ k hk W
  have hk64 : (64 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have h3 : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let d := log (1 - a) - log a
  obtain ⟨hd, hbound⟩ := escapeDerivativeBounds ha hb
  have hd' : d ≤ 0 := hd
  have hD : 1 ≤ log 3 - d := by linarith
  have hdpos : 0 < log 3 - d := by linarith
  have hklog : 0 ≤ log k := log_nonneg (by linarith)
  -- Choose the largest integer whose power of three fits into W.
  let u : ℝ := log k / (2 * (log 3 - d))
  let L : ℝ := a * k - u
  have hupos : 0 ≤ u := div_nonneg hklog (by positivity)
  have hu : u ≤ log k / 2 := by
    exact div_le_div_of_nonneg_left hklog (by norm_num) (by linarith)
  have hL : 11 / 20 * (k : ℝ) + 1 ≤ L := by
    unfold L
    nlinarith [escapeLogSmall hk64, mul_le_mul_of_nonneg_right ha.le hkpos.le]
  have hL' : L ≤ 5 / 8 * (k : ℝ) := by
    unfold L
    linarith [mul_le_mul_of_nonneg_right hb.le hkpos.le]
  let t := ⌊L⌋₊
  have hdown : (t : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hup : L < (t : ℝ) + 1 := Nat.lt_floor_add_one L
  have ht : 0 < t := by exact_mod_cast (by linarith : (0 : ℝ) < t)
  have htk : t < k := by exact_mod_cast (by linarith : (t : ℝ) < k)
  have lo : 11 / 20 ≤ (t : ℝ) / k := (le_div_iff₀ hkpos).mpr (by linarith)
  have hi : (t : ℝ) / k ≤ 5 / 8 := (div_le_iff₀ hkpos).mpr (by linarith)
  have wpos : 0 < W := by
    unfold W
    positivity
  have logW : log W = L * log 3 := by
    unfold W
    rw [log_mul (by positivity) (by positivity), log_rpow (by norm_num), log_rpow hkpos]
    change (a * log 3 / log 2 * k) * log 2 + -(log 3 / (2 * (log 3 - d))) * log k =
      (a * k - log k / (2 * (log 3 - d))) * log 3
    field_simp
    ring
  refine ⟨t, ?_, htk.le, ?_, ?_⟩
  · exact_mod_cast (by linarith : 11 * (k : ℝ) ≤ 20 * t)
  · apply (log_le_log_iff (by positivity) wpos).mp
    rw [log_pow, logW]
    exact mul_le_mul_of_nonneg_right hdown (by linarith)
  have tangent := escapeTangent (by linarith : 0 < a) (by linarith : a < 1)
    (by linarith : 0 < (t : ℝ) / k) (by linarith : (t : ℝ) / k < 1)
  have hn := mul_le_mul_of_nonneg_left tangent hkpos.le
  rw [root, mul_add, ← mul_assoc (k : ℝ) (_ - _) _, mul_sub (k : ℝ) ((t : ℝ) / k) a,
    mul_div_cancel₀ _ hkpos.ne', mul_comm (k : ℝ) a] at hn
  have htangent : (k : ℝ) * binEntropy ((t : ℝ)/k) ≤
      k * (a * log 3) + ((t : ℝ) - a * k) * d := hn
  have hdround := mul_le_mul_of_nonpos_right
    (show L - 1 - a * k ≤ (t : ℝ) - a * k by linarith) hd'
  have hbalance : log 2 - log k / 2 + k * (a * log 3) +
      (L - 1 - a * k) * d = log 2 - d + L * log 3 := escapeBalance hdpos
  have hc : (0 : ℝ) < k.choose t := by exact_mod_cast Nat.choose_pos htk.le
  apply (log_le_log_iff hc (by positivity)).mp
  rw [log_mul (by norm_num) wpos.ne', logW]
  have hconstant : log 2 - d ≤ log (10/3) := hbound
  linarith only [escapeStirlingLocal k t ht htk lo hi, htangent, hdround, hbalance, hconstant]

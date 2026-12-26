import Mathlib
import Conjectures.Oeis.A002145.PoissonZeroSum
import Conjectures.Oeis.A002145.TailPoissonData

/- Soundness proofs connecting TailPoissonData's pure-rational checker to
   PoissonZeroSum's Poisson-Fubini zero-sum bounds across all N >= 10^18. -/

noncomputable section
open Real A002145PoissonData

namespace A002145Poisson

/-- Elementary upper bound on `exp (n + r)` for `n : ℕ`, `0 ≤ r ≤ 1`. -/
theorem exp_le_pow_taylor (x : ℝ) (n : ℕ) (r : ℝ) (hi : ℝ)
    (hx : x = (n : ℝ) + r) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hhi : (2.7182818286 : ℝ) ^ n *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 * 7 / 4320) ≤ hi) :
    Real.exp x ≤ hi := by
  have he1 : Real.exp (n : ℝ) ≤ (2.7182818286 : ℝ) ^ n := by
    rw [show (n : ℝ) = (n : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le n
  have he2 : Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 * 7 / 4320 := by
    have hb := Real.exp_bound (by rw [abs_of_nonneg hr0]; exact hr1) (n := 6) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    rw [abs_of_nonneg hr0] at hb
    linarith [(abs_le.mp hb).2]
  rw [hx, Real.exp_add]
  exact (mul_le_mul he1 he2 (Real.exp_pos _).le (by positivity)).trans hhi

/-- Elementary lower bound on `exp (n + r)` for `n : ℕ`, `0 ≤ r ≤ 1`. -/
theorem exp_ge_pow_taylor (x : ℝ) (n : ℕ) (r : ℝ) (lo : ℝ)
    (hx : x = (n : ℝ) + r) (hr0 : 0 ≤ r) (_hr1 : r ≤ 1)
    (hlo : lo ≤ (2.7182818283 : ℝ) ^ n *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 / 720)) :
    lo ≤ Real.exp x := by
  have he1 : (2.7182818283 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    rw [show (n : ℝ) = (n : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
  have he2 : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 / 720 ≤ Real.exp r := by
    have hs := Real.sum_le_exp_of_nonneg hr0 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  rw [hx, Real.exp_add]
  exact hlo.trans (mul_le_mul he1 he2 (by positivity) (Real.exp_pos _).le)

def Kof (N : ℝ) : ℝ :=
  if Real.log N < 41.9 then 15
  else if Real.log N < 42.6 then 16
  else if Real.log N < 43.8 then 18
  else if Real.log N < 45.5 then 22
  else if Real.log N < 48.5 then 30
  else if Real.log N < 53.0 then 45
  else 100

theorem Kof_pos (N : ℝ) : 0 < Kof N := by
  unfold Kof; split_ifs <;> norm_num

def minorOrder1 (N : ℝ) : ℝ := (Kof N) ^ 2 * (Real.log N) ^ 4

def slowAng (d : ℝ) : ℝ := π / 2 - Real.arctan (2 * π * d)
def fastAng (d : ℝ) : ℝ := π / 2 + Real.arctan (2 * π * d)
def twistSz (d : ℝ) : ℝ := Real.sqrt (1 + (2 * π * d) ^ 2)

theorem slowAng_pos (d : ℝ) : 0 < slowAng d := by
  unfold slowAng; linarith [Real.arctan_lt_pi_div_two (2 * π * d)]

theorem fastAng_pos {d : ℝ} (hd : 0 ≤ d) : 0 < fastAng d := by
  unfold fastAng
  linarith [Real.arctan_nonneg.mpr (by positivity : 0 ≤ 2 * π * d), Real.pi_pos]

theorem slowAng_anti {d₁ d₂ : ℝ} (h : d₁ ≤ d₂) : slowAng d₂ ≤ slowAng d₁ := by
  unfold slowAng
  linarith [Real.arctan_mono (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * π))]

theorem fastAng_mono {d₁ d₂ : ℝ} (h : d₁ ≤ d₂) : fastAng d₁ ≤ fastAng d₂ := by
  unfold fastAng
  linarith [Real.arctan_mono (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * π))]

theorem twistSz_mono {d₁ d₂ : ℝ} (h0 : 0 ≤ d₁) (h : d₁ ≤ d₂) : twistSz d₁ ≤ twistSz d₂ := by
  unfold twistSz
  have h1 : 2 * π * d₁ ≤ 2 * π * d₂ := mul_le_mul_of_nonneg_left h (by positivity)
  have h2 : (2 * π * d₁) ^ 2 ≤ (2 * π * d₂) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  exact Real.sqrt_le_sqrt (by linarith)

theorem slowAng_ge_inv_twistSz {d : ℝ} (hd : 0 < d) : (twistSz d)⁻¹ ≤ slowAng d := by
  have hx : 0 < 1 / (2 * π * d) := by positivity
  have heq : slowAng d = Real.arctan (1 / (2 * π * d)) := by
    unfold slowAng; rw [one_div, Real.arctan_inv_of_pos (by positivity)]
  rw [heq]
  have hsin := Real.sin_le (Real.arctan_nonneg.mpr hx.le)
  rw [Real.sin_arctan] at hsin
  have hsimp : 1 / (2 * π * d) / Real.sqrt (1 + (1 / (2 * π * d)) ^ 2) = (twistSz d)⁻¹ := by
    unfold twistSz
    have hu : 0 < 2 * π * d := by positivity
    rw [show 1 + (1 / (2 * π * d)) ^ 2 = (1 + (2 * π * d) ^ 2) / (2 * π * d) ^ 2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hu.le]
    field_simp [hu.ne']
  rwa [hsimp] at hsin

theorem pi_bounds6 : (piLoQ : ℝ) ≤ π ∧ π ≤ (piHiQ : ℝ) := by
  unfold piLoQ piHiQ; norm_num
  exact ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6]⟩

theorem sqrt2pi_le : Real.sqrt (2 * π) ≤ (sqrt2piHiQ : ℝ) := by
  apply (Real.sqrt_le_left (by unfold sqrt2piHiQ; positivity)).mpr
  unfold sqrt2piHiQ; push_cast; linarith [Real.pi_lt_d6]

theorem log2_le_log2HiQ : Real.log 2 ≤ (log2HiQ : ℝ) := by
  unfold log2HiQ; push_cast; linarith [Real.log_two_lt_d9]

theorem log_le_logUpAux : ∀ (k : ℕ) {x : ℚ} {y : ℝ}, 0 < y → y ≤ (x : ℝ) →
    (x : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ k → Real.log y ≤ (logUpAux k x : ℝ)
  | 0, x, y, hy, hxy, _ => by
    unfold logUpAux; push_cast
    exact (Real.log_le_log hy hxy).trans (Real.log_le_sub_one_of_pos (hy.trans_le hxy))
  | k + 1, x, y, hy, hxy, hbd => by
    unfold logUpAux
    split_ifs with hx
    · push_cast
      exact (Real.log_le_log hy hxy).trans (Real.log_le_sub_one_of_pos (hy.trans_le hxy))
    · push_cast
      have hx_pos : 0 < (x : ℝ) := hy.trans_le hxy
      have ih := log_le_logUpAux k (x := x / 2) (y := (x : ℝ) / 2) (by positivity)
        (by push_cast; rfl) (by push_cast; rw [pow_succ] at hbd; linarith)
      have hsplit : Real.log (x : ℝ) = Real.log 2 + Real.log ((x : ℝ) / 2) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
      exact (Real.log_le_log hy hxy).trans (by rw [hsplit]; linarith [log2_le_log2HiQ])

theorem log_le_logUpQ {x : ℚ} {y : ℝ} (hy : 0 < y) (hxy : y ≤ (x : ℝ))
    (hbd : (x : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 100) : Real.log y ≤ (logUpQ x : ℝ) :=
  log_le_logUpAux 100 hy hxy hbd

/-- Alternating Taylor bounds for `sin` and `cos` on `[0, ∞)` via iterative integration. -/
private theorem nonneg_of_deriv_nonneg_zero {f g : ℝ → ℝ}
    (hf0 : 0 ≤ f 0) (hd : ∀ u : ℝ, HasDerivAt f (g u) u) (hg : ∀ u : ℝ, 0 ≤ u → 0 ≤ g u) :
    ∀ u : ℝ, 0 ≤ u → 0 ≤ f u := by
  intro u hu
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x).deriv]; exact hg x (interior_subset hx))
  exact hf0.trans (hm (Set.mem_Ici.mpr le_rfl) hu hu)

theorem taylor_sin_cos_bounds {u : ℝ} (hu : 0 ≤ u) :
    (sinLoQ (0 : ℚ) : ℝ) = 0 ∧
    u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800 ≤ Real.sin u ∧
    Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 ∧
    1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800 ≤ Real.cos u ∧
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 := by
  have h1 : ∀ t, 0 ≤ t → 0 ≤ 1 - Real.cos t := fun t _ => by linarith [Real.cos_le_one t]
  have h2 := nonneg_of_deriv_nonneg_zero (f := fun t => t - Real.sin t) (by simp)
    (fun t => (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)) h1
  have h3 := nonneg_of_deriv_nonneg_zero (f := fun t => t ^ 2 / 2 + Real.cos t - 1) (by simp)
    (fun t => by simpa using (((hasDerivAt_pow 2 t).div_const 2).add (Real.hasDerivAt_cos t)).sub_const 1 |>.congr_deriv (by ring)) h2
  have h4 := nonneg_of_deriv_nonneg_zero (f := fun t => t ^ 3 / 6 - t + Real.sin t) (by simp)
    (fun t => by exact ((((hasDerivAt_pow 3 t).div_const 6).sub (hasDerivAt_id t)).add (Real.hasDerivAt_sin t)).congr_deriv (by ring)) h3
  have h5 := nonneg_of_deriv_nonneg_zero (f := fun t => t ^ 4 / 24 - t ^ 2 / 2 - Real.cos t + 1) (by simp)
    (fun t => by exact (((((hasDerivAt_pow 4 t).div_const 24).sub ((hasDerivAt_pow 2 t).div_const 2)).sub (Real.hasDerivAt_cos t)).add_const 1).congr_deriv (by ring)) h4
  have h6 := nonneg_of_deriv_nonneg_zero (f := fun t => t ^ 5 / 120 - t ^ 3 / 6 + t - Real.sin t) (by simp)
    (fun t => by exact (((((hasDerivAt_pow 5 t).div_const 120).sub ((hasDerivAt_pow 3 t).div_const 6)).add (hasDerivAt_id t)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)) h5
  have h7 := nonneg_of_deriv_nonneg_zero (f := fun t => t ^ 6 / 720 - t ^ 4 / 24 + t ^ 2 / 2 + Real.cos t - 1) (by simp)
    (fun t => by exact ((((((hasDerivAt_pow 6 t).div_const 720).sub ((hasDerivAt_pow 4 t).div_const 24)).add ((hasDerivAt_pow 2 t).div_const 2)).add (Real.hasDerivAt_cos t)).sub_const 1).congr_deriv (by ring)) h6
  have h8 := nonneg_of_deriv_nonneg_zero (f := fun t => t ^ 7 / 5040 - t ^ 5 / 120 + t ^ 3 / 6 - t + Real.sin t) (by simp)
    (fun t => by exact ((((((hasDerivAt_pow 7 t).div_const 5040).sub ((hasDerivAt_pow 5 t).div_const 120)).add ((hasDerivAt_pow 3 t).div_const 6)).sub (hasDerivAt_id t)).add (Real.hasDerivAt_sin t)).congr_deriv (by ring)) h7
  have h9 := nonneg_of_deriv_nonneg_zero (f := fun t => t ^ 8 / 40320 - t ^ 6 / 720 + t ^ 4 / 24 - t ^ 2 / 2 - Real.cos t + 1) (by simp)
    (fun t => by exact (((((((hasDerivAt_pow 8 t).div_const 40320).sub ((hasDerivAt_pow 6 t).div_const 720)).add ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 2 t).div_const 2)).sub (Real.hasDerivAt_cos t)).add_const 1).congr_deriv (by ring)) h8
  have h10 := nonneg_of_deriv_nonneg_zero (f := fun t => t ^ 9 / 362880 - t ^ 7 / 5040 + t ^ 5 / 120 - t ^ 3 / 6 + t - Real.sin t) (by simp)
    (fun t => by exact (((((((hasDerivAt_pow 9 t).div_const 362880).sub ((hasDerivAt_pow 7 t).div_const 5040)).add ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 3 t).div_const 6)).add (hasDerivAt_id t)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)) h9
  have h11 := nonneg_of_deriv_nonneg_zero (f := fun t => t ^ 10 / 3628800 - t ^ 8 / 40320 + t ^ 6 / 720 - t ^ 4 / 24 + t ^ 2 / 2 + Real.cos t - 1) (by simp)
    (fun t => by exact ((((((((hasDerivAt_pow 10 t).div_const 3628800).sub ((hasDerivAt_pow 8 t).div_const 40320)).add ((hasDerivAt_pow 6 t).div_const 720)).sub ((hasDerivAt_pow 4 t).div_const 24)).add ((hasDerivAt_pow 2 t).div_const 2)).add (Real.hasDerivAt_cos t)).sub_const 1).congr_deriv (by ring)) h10
  have h12 := nonneg_of_deriv_nonneg_zero (f := fun t => t ^ 11 / 39916800 - t ^ 9 / 362880 + t ^ 7 / 5040 - t ^ 5 / 120 + t ^ 3 / 6 - t + Real.sin t) (by simp)
    (fun t => by exact ((((((((hasDerivAt_pow 11 t).div_const 39916800).sub ((hasDerivAt_pow 9 t).div_const 362880)).add ((hasDerivAt_pow 7 t).div_const 5040)).sub ((hasDerivAt_pow 5 t).div_const 120)).add ((hasDerivAt_pow 3 t).div_const 6)).sub (hasDerivAt_id t)).add (Real.hasDerivAt_sin t)).congr_deriv (by ring)) h11
  refine ⟨by norm_num [sinLoQ], by linarith [h12 u hu], by linarith [h10 u hu],
    by linarith [h11 u hu], by linarith [h9 u hu]⟩

theorem leTanQ_sound {u x : ℚ} (h : leTanQ u x = true) :
    0 ≤ (u : ℝ) ∧ (u : ℝ) < π / 2 ∧ (u : ℝ) ≤ Real.arctan (x : ℝ) := by
  unfold leTanQ at h
  split_ifs at h with hu
  · simp only [decide_eq_true_eq] at h
    obtain ⟨hu0, hcos0, hmul⟩ := h
    have hu0R : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu0
    have hpi := pi_bounds6
    have huR : (u : ℝ) < π / 2 := by
      have : (u : ℝ) ≤ ((4 / 5 : ℚ) : ℝ) := by exact_mod_cast hu
      push_cast at this; unfold piLoQ at hpi; norm_num at hpi; linarith
    obtain ⟨_, _, hsh, hcl, _⟩ := taylor_sin_cos_bounds hu0R
    have hsin_le : Real.sin (u : ℝ) ≤ (sinHiQ u : ℝ) := by unfold sinHiQ; push_cast; exact hsh
    have hcos_ge : (cosLoQ u : ℝ) ≤ Real.cos (u : ℝ) := by unfold cosLoQ; push_cast; exact hcl
    have hcos_pos : 0 < (cosLoQ u : ℝ) := by exact_mod_cast hcos0
    have hmulR : (sinHiQ u : ℝ) ≤ (x : ℝ) * (cosLoQ u : ℝ) := by exact_mod_cast hmul
    have hx0 : 0 ≤ (x : ℝ) := by
      have hs0 : 0 ≤ Real.sin (u : ℝ) := Real.sin_nonneg_of_nonneg_of_le_pi hu0R (by linarith)
      nlinarith
    have htan : Real.tan (u : ℝ) ≤ (x : ℝ) := by
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (hcos_pos.trans_le hcos_ge)]
      nlinarith
    exact ⟨hu0R, huR, by rw [← Real.arctan_tan (by linarith [Real.pi_pos]) huR]; exact Real.arctan_mono htan⟩
  · simp only [decide_eq_true_eq] at h
    obtain ⟨hv0, hv4, hsin0, hmul⟩ := h
    have hv0R : 0 < (piLoQ / 2 - u : ℝ) := by exact_mod_cast hv0
    have hv_le : (piLoQ / 2 - u : ℝ) ≤ π / 2 - (u : ℝ) := by linarith [pi_bounds6.1]
    have hpi := pi_bounds6
    have hu0R : 0 ≤ (u : ℝ) := by
      have : ((4 / 5 : ℚ) : ℝ) < (u : ℝ) := by exact_mod_cast lt_of_not_ge hu
      push_cast at this; linarith
    have huR : (u : ℝ) < π / 2 := by linarith
    obtain ⟨_, hsl, _, _, hch⟩ := taylor_sin_cos_bounds hv0R.le
    set v : ℝ := (piLoQ / 2 - u : ℝ)
    have hsin_ge : (sinLoQ (piLoQ / 2 - u) : ℝ) ≤ Real.sin v := by unfold sinLoQ; push_cast; exact hsl
    have hcos_le : Real.cos v ≤ (cosHiQ (piLoQ / 2 - u) : ℝ) := by unfold cosHiQ; push_cast; exact hch
    have hsin_pos : 0 < (sinLoQ (piLoQ / 2 - u) : ℝ) := by exact_mod_cast hsin0
    have hmulR : (cosHiQ (piLoQ / 2 - u) : ℝ) ≤ (x : ℝ) * (sinLoQ (piLoQ / 2 - u) : ℝ) := by exact_mod_cast hmul
    have hx0 : 0 ≤ (x : ℝ) := by
      have hc0 : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [pi_bounds6.2]⟩
      nlinarith
    have hv_lt : v < π / 2 := by
      have : ((piLoQ / 2 - u : ℚ) : ℝ) ≤ ((4 / 5 : ℚ) : ℝ) := by exact_mod_cast hv4
      push_cast at this; unfold piLoQ at hpi; norm_num at hpi; dsimp only [v]; linarith
    have htan_v : Real.tan (π / 2 - v) ≤ (x : ℝ) := by
      rw [Real.tan_pi_div_two_sub, inv_eq_one_div, Real.tan_eq_sin_div_cos, one_div_div,
        div_le_iff₀ (hsin_pos.trans_le hsin_ge)]
      nlinarith
    have htan_u : Real.tan (u : ℝ) ≤ Real.tan (π / 2 - v) := by
      apply Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], huR⟩ ⟨by linarith, by linarith⟩
      linarith
    exact ⟨hu0R, huR, by rw [← Real.arctan_tan (by linarith [Real.pi_pos]) huR]; exact Real.arctan_mono (htan_u.trans htan_v)⟩

theorem tanLeQ_sound {x u : ℚ} (hx0 : 0 ≤ (x : ℝ)) (h : tanLeQ x u = true) :
    0 ≤ (u : ℝ) ∧ (u : ℝ) < (piHiQ : ℝ) / 2 ∧ Real.arctan (x : ℝ) ≤ (u : ℝ) := by
  unfold tanLeQ at h
  split_ifs at h with hu
  · simp only [decide_eq_true_eq] at h
    obtain ⟨hu0, hcos0, hmul⟩ := h
    have hu0R : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu0
    have hpi := pi_bounds6
    have huR : (u : ℝ) < π / 2 := by
      have : (u : ℝ) ≤ ((4 / 5 : ℚ) : ℝ) := by exact_mod_cast hu
      push_cast at this; unfold piLoQ at hpi; norm_num at hpi; linarith
    obtain ⟨_, hsl, _, _, hch⟩ := taylor_sin_cos_bounds hu0R
    have hsin_ge : (sinLoQ u : ℝ) ≤ Real.sin (u : ℝ) := by unfold sinLoQ; push_cast; exact hsl
    have hcos_le : Real.cos (u : ℝ) ≤ (cosHiQ u : ℝ) := by unfold cosHiQ; push_cast; exact hch
    have hcos_pos : 0 < Real.cos (u : ℝ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, huR⟩
    have hmulR : (x : ℝ) * (cosHiQ u : ℝ) ≤ (sinLoQ u : ℝ) := by exact_mod_cast hmul
    have htan : (x : ℝ) ≤ Real.tan (u : ℝ) := by
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos]
      exact (mul_le_mul_of_nonneg_left hcos_le hx0).trans (hmulR.trans hsin_ge)
    exact ⟨hu0R, by linarith [hpi.2], by rw [← Real.arctan_tan (by linarith [Real.pi_pos]) huR]; exact Real.arctan_mono htan⟩
  · simp only [decide_eq_true_eq] at h
    obtain ⟨hv0, hv4, hsin0, hmul⟩ := h
    set v : ℝ := (piHiQ / 2 - u : ℝ)
    have hv0R : 0 < v := by
      have : (0 : ℝ) < ((piHiQ / 2 - u : ℚ) : ℝ) := by exact_mod_cast hv0
      push_cast at this; exact this
    have hpi := pi_bounds6
    have hu0R : 0 ≤ (u : ℝ) := by
      have : ((4 / 5 : ℚ) : ℝ) < (u : ℝ) := by exact_mod_cast lt_of_not_ge hu
      push_cast at this; linarith
    have hu_hi : (u : ℝ) < (piHiQ : ℝ) / 2 := by dsimp only [v] at hv0R; linarith
    by_cases huR : (u : ℝ) < π / 2
    · have hv_lt : v < π / 2 := by
        have : ((piHiQ / 2 - u : ℚ) : ℝ) ≤ ((4 / 5 : ℚ) : ℝ) := by exact_mod_cast hv4
        push_cast at this; unfold piLoQ at hpi; norm_num at hpi; dsimp only [v]; linarith
      obtain ⟨_, _, hsh, hcl, _⟩ := taylor_sin_cos_bounds hv0R.le
      have hsin_le : Real.sin v ≤ (sinHiQ (piHiQ / 2 - u) : ℝ) := by unfold sinHiQ; push_cast; exact hsh
      have hcos_ge : (cosLoQ (piHiQ / 2 - u) : ℝ) ≤ Real.cos v := by unfold cosLoQ; push_cast; exact hcl
      have hsin_pos : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0R (by linarith)
      have hmulR : (x : ℝ) * (sinHiQ (piHiQ / 2 - u) : ℝ) ≤ (cosLoQ (piHiQ / 2 - u) : ℝ) := by exact_mod_cast hmul
      have htan_v : (x : ℝ) ≤ Real.tan (π / 2 - v) := by
        rw [Real.tan_pi_div_two_sub, inv_eq_one_div, Real.tan_eq_sin_div_cos, one_div_div,
          le_div_iff₀ hsin_pos]
        nlinarith
      have htan_u : Real.tan (π / 2 - v) ≤ Real.tan (u : ℝ) :=
        Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [Real.pi_pos], huR⟩
          (by dsimp only [v]; linarith [hpi.2])
      exact ⟨hu0R, hu_hi, by rw [← Real.arctan_tan (by linarith [Real.pi_pos]) huR]; exact Real.arctan_mono (htan_v.trans htan_u)⟩
    · exact ⟨hu0R, hu_hi, (Real.arctan_lt_pi_div_two _).le.trans (le_of_not_gt huR)⟩

theorem checkAtanPairs_sound {ang prev : ℚ} {es ps : List (ℚ × ℚ)} {acc target : ℚ}
    (hang : 0 < (ang : ℝ)) (hp0 : 0 ≤ (prev : ℝ))
    (hchk : checkAtanPairs ang prev es ps acc target = true)
    (he : ∀ p ∈ es, 0 ≤ (p.1 : ℝ) ∧ (p.2 : ℝ) ≤ Real.exp (-(p.1 : ℝ))) :
    (target : ℝ) ≤ 2 * ((acc : ℝ) + (((es.map Prod.fst).zip (prev :: es.map Prod.fst)).map fun (p : ℚ × ℚ) =>
      Real.exp (-(p.1 : ℝ)) * (Real.arctan ((p.1 : ℝ) / (1.5 * ang)) - Real.arctan ((p.2 : ℝ) / (1.5 * ang)))).sum) := by
  induction es generalizing prev ps acc with
  | nil =>
    cases ps with
    | nil =>
      simp only [checkAtanPairs, decide_eq_true_eq] at hchk
      simp only [List.map_nil, List.zip_nil_left, List.sum_nil, add_zero]
      exact_mod_cast hchk
    | cons _ _ => simp [checkAtanPairs] at hchk
  | cons e es ih =>
    cases ps with
    | nil => simp [checkAtanPairs] at hchk
    | cons pr ps =>
      simp only [checkAtanPairs, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hhi, hlo⟩, ⟨hpr0, hle⟩⟩, hrest⟩ := hchk
      have hhiR := (leTanQ_sound hhi).2.2
      have hloR : Real.arctan ((prev : ℝ) / (1.5 * ang)) ≤ (pr.2 : ℝ) := by
        rcases hlo with h0 | ht
        · subst h0; simp only [Rat.cast_zero, zero_div, Real.arctan_zero]; exact_mod_cast hpr0
        · have h := (tanLeQ_sound (by push_cast; positivity) ht).2.2
          push_cast at h
          rwa [show (3 : ℝ) / 2 = 1.5 by norm_num] at h
      have hdiff : (pr.1 : ℝ) - (pr.2 : ℝ) ≤
          Real.arctan ((e.1 : ℝ) / (1.5 * ang)) - Real.arctan ((prev : ℝ) / (1.5 * ang)) := by
        push_cast at hhiR hloR ⊢
        rw [show (3 : ℝ) / 2 = 1.5 by norm_num] at hhiR
        linarith
      have ⟨he0, hef⟩ := he e List.mem_cons_self
      have hterm : (e.2 : ℝ) * ((pr.1 : ℝ) - (pr.2 : ℝ)) ≤
          Real.exp (-(e.1 : ℝ)) * (Real.arctan ((e.1 : ℝ) / (1.5 * ang)) - Real.arctan ((prev : ℝ) / (1.5 * ang))) := by
        have hnn : 0 ≤ (pr.1 : ℝ) - (pr.2 : ℝ) := by exact_mod_cast sub_nonneg.mpr hle
        exact (mul_le_mul_of_nonneg_right hef hnn).trans (mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le)
      have hrec := ih he0 hrest (fun p hp => he p (List.mem_cons_of_mem _ hp))
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons]
      push_cast at hrec
      linarith

theorem expFloors_sound : ∀ p ∈ expFloors, 0 ≤ (p.1 : ℝ) ∧ (p.2 : ℝ) ≤ Real.exp (-(p.1 : ℝ)) := by
  intro p hp
  have h1 : ∀ c lo : ℚ, 0 ≤ (c : ℝ) → 0 < (lo : ℝ) → ∀ n : ℕ, ∀ r : ℝ,
      (c : ℝ) = (n : ℝ) + r → 0 ≤ r → r ≤ 1 →
      (2.7182818286 : ℝ) ^ n *
        (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 * 7 / 4320) ≤ (lo : ℝ)⁻¹ →
      0 ≤ (c : ℝ) ∧ (lo : ℝ) ≤ Real.exp (-(c : ℝ)) := by
    intro c lo hc hlo n r hs hr0 hr1 hhi
    refine ⟨hc, ?_⟩
    rw [Real.exp_neg, le_inv_comm₀ hlo (Real.exp_pos _)]
    exact exp_le_pow_taylor (c : ℝ) n r (lo : ℝ)⁻¹ hs hr0 hr1 hhi
  have h1_d7 : ∀ c lo : ℚ, 0 ≤ (c : ℝ) → 0 < (lo : ℝ) →
      0 ≤ (c : ℝ) → (c : ℝ) ≤ 1 →
      (1 + (c : ℝ) + (c : ℝ) ^ 2 / 2 + (c : ℝ) ^ 3 / 6 + (c : ℝ) ^ 4 / 24 +
        (c : ℝ) ^ 5 / 120 + (c : ℝ) ^ 6 / 720 + (c : ℝ) ^ 7 / 4410) ≤ (lo : ℝ)⁻¹ →
      0 ≤ (c : ℝ) ∧ (lo : ℝ) ≤ Real.exp (-(c : ℝ)) := by
    intro c lo hc hlo hr0 hr1 hhi
    refine ⟨hc, ?_⟩
    rw [Real.exp_neg, le_inv_comm₀ hlo (Real.exp_pos _)]
    have hb := Real.exp_bound (by rw [abs_of_nonneg hr0]; exact hr1) (n := 7) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    rw [abs_of_nonneg hr0] at hb
    linarith [(abs_le.mp hb).2]
  simp only [expFloors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ _ (by norm_num) (by norm_num) 0 0.05 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 0 0.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 0 0.16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 0 0.23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 0 0.31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1_d7 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1_d7 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 0 0.62 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 0 0.76 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 0 0.92 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 1 0.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 1 0.3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 1 0.55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 1 0.85 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 2 0.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 2 0.6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 3 0.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 3 0.7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 4 0.4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 5 0.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 6 0.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h1 _ _ (by norm_num) (by norm_num) 7 0.5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem expFloors_fst_eq : (expFloors.map Prod.fst).map (fun x : ℚ => (x : ℝ)) = poisPts := by
  simp only [expFloors, poisPts, List.map_cons, List.map_nil]
  norm_num

theorem poisCLo_eq_expFloors (ang : ℝ) :
    2 * (((expFloors.map Prod.fst).zip ((0 : ℚ) :: expFloors.map Prod.fst)).map fun (p : ℚ × ℚ) =>
      Real.exp (-(p.1 : ℝ)) * (Real.arctan ((p.1 : ℝ) / (1.5 * ang)) - Real.arctan ((p.2 : ℝ) / (1.5 * ang)))).sum =
    poisCLo ang := by
  simp only [poisCLo, expFloors, poisPts, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_left, List.sum_cons, List.sum_nil]
  norm_num

theorem checkOneCut_sound {r : CutRow} {br : List (ℚ × ℚ) × List (ℚ × ℚ)}
    (h : checkOneCut r br = true) :
    0 ≤ (r.dl : ℝ) ∧ (r.dl : ℝ) < (r.dh : ℝ) ∧
    0 < (r.asl : ℝ) ∧ (r.asl : ℝ) ≤ (r.ash : ℝ) ∧
    0 < (r.afl : ℝ) ∧ (r.afl : ℝ) ≤ (r.afh : ℝ) ∧
    0 < (r.csl : ℝ) ∧ (r.csl : ℝ) ≤ poisCLo (r.ash : ℝ) ∧
    0 < (r.cfl : ℝ) ∧ (r.cfl : ℝ) ≤ poisCLo (r.afh : ℝ) ∧
    0 < (r.szl : ℝ) ∧ (r.szl : ℝ) ≤ twistSz (r.dl : ℝ) ∧
    0 < (r.sqszl : ℝ) ∧ (r.sqszl : ℝ) ≤ Real.sqrt (r.szl : ℝ) ∧
    0 ≤ (r.sqdl : ℝ) ∧ (r.sqdl : ℝ) ≤ Real.sqrt (r.dl : ℝ) ∧
    (∀ d : ℝ, (r.dl : ℝ) ≤ d → d ≤ (r.dh : ℝ) →
      (r.asl : ℝ) ≤ slowAng d ∧ slowAng d ≤ (r.ash : ℝ) ∧
      (r.afl : ℝ) ≤ fastAng d ∧ fastAng d ≤ (r.afh : ℝ)) := by
  simp only [checkOneCut, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hnum, htan1⟩, htan2⟩, htan3⟩, htan4⟩, hps⟩, hpf⟩ := h
  obtain ⟨hdl0, hdlt, hasl0, hasle, hafl0, hafle, hcsl0, hcfl0, hszl0, hsqszl0, hsqdl0, hsqd, hsz, hsqsz⟩ := hnum
  have hpi := pi_bounds6
  have hdh0R : (0 : ℝ) ≤ (r.dh : ℝ) := by exact_mod_cast hdl0.trans hdlt.le
  have hdl0R : (0 : ℝ) ≤ (r.dl : ℝ) := by exact_mod_cast hdl0
  have hpiLo_pos : (0 : ℝ) < (piLoQ : ℝ) := by unfold piLoQ; norm_num
  have hpiHi_pos : (0 : ℝ) < (piHiQ : ℝ) := by unfold piHiQ; norm_num
  have haslR : (r.asl : ℝ) ≤ slowAng (r.dh : ℝ) := by
    have ht := (tanLeQ_sound (by push_cast; positivity) htan1).2.2
    have hdh : Real.arctan (2 * π * (r.dh : ℝ)) ≤ Real.arctan ((2 * piHiQ * r.dh : ℚ) : ℝ) :=
      Real.arctan_mono (by push_cast; nlinarith [hpi.2, hdh0R])
    unfold slowAng; push_cast at ht hdh; linarith [hpi.1]
  have hashR : slowAng (r.dl : ℝ) ≤ (r.ash : ℝ) := by
    by_cases hz : r.dl == 0
    · rw [beq_iff_eq] at hz; simp only [hz] at htan2
      rw [hz]; unfold slowAng; simp only [Rat.cast_zero, mul_zero, Real.arctan_zero, sub_zero]
      have h2 : (piHiQ : ℝ) / 2 ≤ (r.ash : ℝ) := by
        have := (decide_eq_true_eq.mp (by simpa using htan2 : decide (piHiQ / 2 ≤ r.ash) = true))
        exact_mod_cast this
      linarith [hpi.2]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at htan2
      have ht := (leTanQ_sound htan2).2.2
      have hdl : Real.arctan ((2 * piLoQ * r.dl : ℚ) : ℝ) ≤ Real.arctan (2 * π * (r.dl : ℝ)) :=
        Real.arctan_mono (by push_cast; nlinarith [hpi.1, hdl0R])
      unfold slowAng; push_cast at ht hdl; linarith [hpi.2]
  have haflR : (r.afl : ℝ) ≤ fastAng (r.dl : ℝ) := by
    by_cases hz : r.dl == 0
    · rw [beq_iff_eq] at hz; simp only [hz] at htan3
      rw [hz]; unfold fastAng; simp only [Rat.cast_zero, mul_zero, Real.arctan_zero, add_zero]
      have h2 : (r.afl : ℝ) ≤ (piLoQ : ℝ) / 2 := by
        have := (decide_eq_true_eq.mp (by simpa using htan3 : decide (r.afl ≤ piLoQ / 2) = true))
        exact_mod_cast this
      linarith [hpi.1]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at htan3
      have ht := (leTanQ_sound htan3).2.2
      have hdl : Real.arctan ((2 * piLoQ * r.dl : ℚ) : ℝ) ≤ Real.arctan (2 * π * (r.dl : ℝ)) :=
        Real.arctan_mono (by push_cast; nlinarith [hpi.1, hdl0R])
      unfold fastAng; push_cast at ht hdl; linarith [hpi.1]
  have hafhR : fastAng (r.dh : ℝ) ≤ (r.afh : ℝ) := by
    have ht := (tanLeQ_sound (by push_cast; positivity) htan4).2.2
    have hdh : Real.arctan (2 * π * (r.dh : ℝ)) ≤ Real.arctan ((2 * piHiQ * r.dh : ℚ) : ℝ) :=
      Real.arctan_mono (by push_cast; nlinarith [hpi.2, hdh0R])
    unfold fastAng; push_cast at ht hdh; linarith [hpi.2]
  have hcslR : (r.csl : ℝ) ≤ poisCLo (r.ash : ℝ) := by
    have h1 := checkAtanPairs_sound (by exact_mod_cast hasl0.trans_le hasle) (by norm_num) hps expFloors_sound
    rwa [Rat.cast_zero, zero_add, poisCLo_eq_expFloors] at h1
  have hcflR : (r.cfl : ℝ) ≤ poisCLo (r.afh : ℝ) := by
    have h1 := checkAtanPairs_sound (by exact_mod_cast hafl0.trans_le hafle) (by norm_num) hpf expFloors_sound
    rwa [Rat.cast_zero, zero_add, poisCLo_eq_expFloors] at h1
  have hszlR : (r.szl : ℝ) ≤ twistSz (r.dl : ℝ) := by
    apply (Real.le_sqrt (by exact_mod_cast hszl0.le) (by positivity)).mpr
    have h1 : (r.szl : ℝ) ^ 2 ≤ 1 + (2 * (piLoQ : ℝ) * (r.dl : ℝ)) ^ 2 := by
      have : (r.szl * r.szl : ℝ) ≤ 1 + (2 * (piLoQ : ℝ) * (r.dl : ℝ)) * (2 * (piLoQ : ℝ) * (r.dl : ℝ)) := by exact_mod_cast hsz
      nlinarith
    have h2 : 2 * (piLoQ : ℝ) * (r.dl : ℝ) ≤ 2 * π * (r.dl : ℝ) := by nlinarith [hpi.1, hdl0R]
    have h3 : (2 * (piLoQ : ℝ) * (r.dl : ℝ)) ^ 2 ≤ (2 * π * (r.dl : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    linarith
  have hsqszlR : (r.sqszl : ℝ) ≤ Real.sqrt (r.szl : ℝ) :=
    (Real.le_sqrt (by exact_mod_cast hsqszl0.le) (by exact_mod_cast hszl0.le)).mpr (by
      have : (r.sqszl * r.sqszl : ℝ) ≤ (r.szl : ℝ) := by exact_mod_cast hsqsz
      nlinarith)
  have hsqdlR : (r.sqdl : ℝ) ≤ Real.sqrt (r.dl : ℝ) :=
    (Real.le_sqrt (by exact_mod_cast hsqdl0) (by exact_mod_cast hdl0)).mpr (by
      have : (r.sqdl * r.sqdl : ℝ) ≤ (r.dl : ℝ) := by exact_mod_cast hsqd
      nlinarith)
  refine ⟨by exact_mod_cast hdl0, by exact_mod_cast hdlt,
    by exact_mod_cast hasl0, by exact_mod_cast hasle,
    by exact_mod_cast hafl0, by exact_mod_cast hafle,
    by exact_mod_cast hcsl0, hcslR,
    by exact_mod_cast hcfl0, hcflR,
    by exact_mod_cast hszl0, hszlR,
    by exact_mod_cast hsqszl0, hsqszlR,
    by exact_mod_cast hsqdl0, hsqdlR,
    fun d h1 h2 => ⟨haslR.trans (slowAng_anti h2), (slowAng_anti h1).trans hashR,
      haflR.trans (fastAng_mono h1), (fastAng_mono h2).trans hafhR⟩⟩

/-- For `6 ≤ a ≤ b`, `b ^ 3 / exp (b / 2) ≤ a ^ 3 / exp (a / 2)`. -/
theorem l3_exp_anti {a b : ℝ} (ha : 6 ≤ a) (hab : a ≤ b) :
    b ^ 3 / Real.exp (b / 2) ≤ a ^ 3 / Real.exp (a / 2) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlog : Real.log ((b / a) ^ 3) ≤ (b - a) / 2 := by
    rw [Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have h2 : 3 * (b / a - 1) ≤ (b - a) / 2 := by
      rw [show b / a - 1 = (b - a) / a by field_simp [ha0.ne']]
      rw [show 3 * ((b - a) / a) = (b - a) * (3 / a) by ring]
      nlinarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 6) ha]
    linarith
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity), show (b - a) / 2 = b / 2 - a / 2 by ring, Real.exp_sub] at he
  rw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_right he (show 0 ≤ a ^ 3 * Real.exp (a / 2) by positivity)
  have heq : (b / a) ^ 3 * (a ^ 3 * Real.exp (a / 2)) = b ^ 3 * Real.exp (a / 2) := by
    field_simp [ha0.ne']
  have heq2 : Real.exp (b / 2) / Real.exp (a / 2) * (a ^ 3 * Real.exp (a / 2)) = a ^ 3 * Real.exp (b / 2) := by
    field_simp [(Real.exp_pos _).ne']
  linarith

theorem termPrim_le_Q {q : ℕ} {qHi angQ CQ sqszQ : ℚ} {ang C sz : ℝ}
    (hq0 : 0 < q) (hqq : (q : ℝ) ≤ (qHi : ℝ))
    (hang0 : 0 < (angQ : ℝ)) (hang_le : (angQ : ℝ) ≤ ang)
    (hC0 : 0 < (CQ : ℝ)) (hC_le : (CQ : ℝ) ≤ C)
    (hsq0 : 0 < (sqszQ : ℝ)) (hsq_le : (sqszQ : ℝ) ≤ Real.sqrt sz)
    (hbd : ((qHi * (1 / angQ + 3) / (2 * piLoQ) : ℚ) : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 100) :
    (Real.sqrt (2 * π) / Real.sqrt sz) *
      ((2 / (ang * C)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)))) ≤
      (termPrimQ qHi angQ CQ sqszQ : ℝ) := by
  have hpi := pi_bounds6
  have hpiLo_pos : (0 : ℝ) < (piLoQ : ℝ) := by unfold piLoQ; norm_num
  have hsq2pi_pos : (0 : ℝ) < (sqrt2piHiQ : ℝ) := by unfold sqrt2piHiQ; norm_num
  have hang : 0 < ang := hang0.trans_le hang_le
  have hC : 0 < C := hC0.trans_le hC_le
  have hsz : 0 < Real.sqrt sz := hsq0.trans_le hsq_le
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have harg_pos : 0 < (q : ℝ) * (1 / ang + 3) / (2 * π) := by positivity
  have harg_le : (q : ℝ) * (1 / ang + 3) / (2 * π) ≤ ((qHi * (1 / angQ + 3) / (2 * piLoQ) : ℚ) : ℝ) := by
    push_cast
    have hi : 1 / ang ≤ 1 / (angQ : ℝ) := one_div_le_one_div_of_le hang0 hang_le
    have hnum : (q : ℝ) * (1 / ang + 3) ≤ (qHi : ℝ) * (1 / (angQ : ℝ) + 3) :=
      mul_le_mul hqq (by linarith) (by positivity) (by linarith [(by exact_mod_cast hq0 : (0 : ℝ) < q)])
    have hden : 2 * (piLoQ : ℝ) ≤ 2 * π := by linarith [hpi.1]
    exact div_le_div₀ (mul_nonneg (hqR.le.trans hqq) (by positivity)) hnum (by positivity) hden
  have hlog_le := log_le_logUpQ harg_pos harg_le hbd
  have hfac_le : (Real.sqrt (2 * π) / Real.sqrt sz) * (2 / (ang * C)) ≤
      (sqrt2piHiQ : ℝ) * (2 / ((angQ : ℝ) * (CQ : ℝ) * (sqszQ : ℝ))) := by
    rw [show (Real.sqrt (2 * π) / Real.sqrt sz) * (2 / (ang * C)) =
      Real.sqrt (2 * π) * (2 / (ang * C * Real.sqrt sz)) by ring]
    exact mul_le_mul sqrt2pi_le
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
        have h1 := mul_le_mul hang_le hC_le hC0.le (hang0.le.trans hang_le)
        exact mul_le_mul h1 hsq_le hsq0.le (by positivity)))
      (by positivity) hsq2pi_pos.le
  have hmid_nn : 0 ≤ 0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    have hge : (1 : ℝ) * 3 / (2 * π) ≤ (q : ℝ) * (1 / ang + 3) / (2 * π) := by
      gcongr; linarith [one_div_pos.mpr (hang0.trans_le hang_le)]
    have hlo : (1 : ℝ) / 3 ≤ (q : ℝ) * (1 / ang + 3) / (2 * π) := by
      have : (3 : ℝ) / (2 * π) ≥ 1 / 3 := by
        rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith [Real.pi_lt_four]
      linarith
    have hl : -1.1 ≤ Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)) := by
      have : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
      have hl3 : Real.log 3 ≤ 1.1 := by
        apply (Real.log_le_iff_le_exp (by norm_num)).mpr
        have := exp_ge_pow_taylor 1.1 1 0.1 (3004/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        norm_num at this; linarith
      exact (by linarith [this, hl3] : (-1.1 : ℝ) ≤ Real.log (1 / 3)).trans (Real.log_le_log (by norm_num) hlo)
    linarith
  unfold termPrimQ; push_cast
  calc (Real.sqrt (2 * π) / Real.sqrt sz) *
        ((2 / (ang * C)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π))))
      = ((Real.sqrt (2 * π) / Real.sqrt sz) * (2 / (ang * C))) *
        (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π))) := by ring
    _ ≤ ((sqrt2piHiQ : ℝ) * (2 / ((angQ : ℝ) * (CQ : ℝ) * (sqszQ : ℝ)))) *
        (0.66 + (1 / 2) * (logUpQ (qHi * (1 / angQ + 3) / (2 * piLoQ)) : ℝ)) :=
      mul_le_mul hfac_le (by linarith) hmid_nn (by positivity)
    _ = (sqrt2piHiQ : ℝ) * (2 / ((angQ : ℝ) * (CQ : ℝ) * (sqszQ : ℝ))) *
        (66 / 100 + (logUpQ (qHi * (1 / angQ + 3) / (2 * piLoQ)) : ℝ) / 2) := by ring

theorem termZeta_le_Q {angQ CQ sqszQ : ℚ} {ang C sz : ℝ}
    (hang0 : 0 < (angQ : ℝ)) (hang_le : (angQ : ℝ) ≤ ang)
    (hC0 : 0 < (CQ : ℝ)) (hC_le : (CQ : ℝ) ≤ C)
    (hsq0 : 0 < (sqszQ : ℝ)) (hsq_le : (sqszQ : ℝ) ≤ Real.sqrt sz)
    (hbd : (((1 / angQ + 4) / (2 * piLoQ) : ℚ) : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 100) :
    (Real.sqrt (2 * π) / Real.sqrt sz) *
      (((2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π) / C) ≤
      (termZetaQ angQ CQ sqszQ : ℝ) := by
  have hpi := pi_bounds6
  have hpiLo_pos : (0 : ℝ) < (piLoQ : ℝ) := by unfold piLoQ; norm_num
  have hsq2pi_pos : (0 : ℝ) < (sqrt2piHiQ : ℝ) := by unfold sqrt2piHiQ; norm_num
  have hang : 0 < ang := hang0.trans_le hang_le
  have hC : 0 < C := hC0.trans_le hC_le
  have hsz : 0 < Real.sqrt sz := hsq0.trans_le hsq_le
  have hi : 1 / ang ≤ 1 / (angQ : ℝ) := one_div_le_one_div_of_le hang0 hang_le
  have harg_le : (1 / ang + 4) / (2 * π) ≤ (((1 / angQ + 4) / (2 * piLoQ) : ℚ) : ℝ) := by
    push_cast
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith [hpi.1])
  have hlog_le := log_le_logUpQ (by positivity) harg_le hbd
  have hmid_nn : 0 ≤ 0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π)) := by
    have hlo : (1 / 2 : ℝ) ≤ (1 / ang + 4) / (2 * π) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [Real.pi_lt_four, one_div_pos.mpr (hang0.trans_le hang_le)]
    have hl : -0.7 ≤ Real.log ((1 / ang + 4) / (2 * π)) := by
      have : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      exact (by linarith [this, Real.log_two_lt_d9] : (-0.7 : ℝ) ≤ Real.log (1 / 2)).trans
        (Real.log_le_log (by norm_num) hlo)
    linarith
  have hnum_le : (2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π ≤
      (2 / (angQ : ℝ)) * (0.66 + (1 / 2) * (logUpQ ((1 / angQ + 4) / (2 * piLoQ)) : ℝ)) + (piHiQ : ℝ) := by
    have h1 := mul_le_mul (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hang0 hang_le)
      (by linarith : 0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π)) ≤
        0.66 + (1 / 2) * (logUpQ ((1 / angQ + 4) / (2 * piLoQ)) : ℝ))
      hmid_nn (by positivity)
    linarith [hpi.2]
  have hden_le : (CQ : ℝ) * (sqszQ : ℝ) ≤ C * Real.sqrt sz :=
    mul_le_mul hC_le hsq_le hsq0.le (hC0.le.trans hC_le)
  have hnum_nn : 0 ≤ (2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π := by
    have h0 : 0 ≤ 2 / ang := div_nonneg (by norm_num) (hang0.le.trans hang_le)
    have := mul_nonneg h0 hmid_nn
    linarith [Real.pi_pos]
  unfold termZetaQ; push_cast
  calc (Real.sqrt (2 * π) / Real.sqrt sz) *
        (((2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π) / C)
      = Real.sqrt (2 * π) * (((2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π) / (C * Real.sqrt sz)) := by ring
    _ ≤ (sqrt2piHiQ : ℝ) *
        (((2 / (angQ : ℝ)) * (0.66 + (1 / 2) * (logUpQ ((1 / angQ + 4) / (2 * piLoQ)) : ℝ)) + (piHiQ : ℝ)) / ((CQ : ℝ) * (sqszQ : ℝ))) :=
      mul_le_mul sqrt2pi_le (div_le_div₀ (by linarith) hnum_le (by positivity) hden_le)
        (by positivity) hsq2pi_pos.le
    _ = (sqrt2piHiQ : ℝ) *
        ((2 / (angQ : ℝ) * (66 / 100 + (logUpQ ((1 / angQ + 4) / (2 * piLoQ)) : ℝ) / 2) + (piHiQ : ℝ)) / ((CQ : ℝ) * (sqszQ : ℝ))) := by ring

private theorem twistSz_add_four_le {d : ℝ} (hd10 : 10 ≤ d) :
    twistSz d + 4 ≤ (669 / 100 : ℝ) * d := by
  unfold twistSz
  have h2pid_hi : 2 * π * d ≤ 6.283186 * d := by nlinarith [Real.pi_lt_d6, hd10]
  have h2pid_nn : 0 ≤ 2 * π * d := by positivity
  have hsq2 : (2 * π * d) ^ 2 ≤ (6.283186 * d) ^ 2 := pow_le_pow_left₀ h2pid_nn h2pid_hi 2
  have h1 : 1 + (2 * π * d) ^ 2 ≤ ((669 / 100 : ℝ) * d - 4) ^ 2 := by nlinarith [hd10, hsq2]
  linarith [Real.sqrt_le_iff.mpr ⟨by linarith, h1⟩]

private theorem prim_mid_nonneg {q : ℕ} {ang : ℝ} (hq : 0 < q) (hang : 0 < ang) :
    0 ≤ 0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)) := by
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlo : (1 / 3 : ℝ) ≤ (q : ℝ) * (1 / ang + 3) / (2 * π) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : 0 < 1 / ang := one_div_pos.mpr hang
    nlinarith [Real.pi_lt_four]
  have hinv : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
  have hl3 : Real.log 3 ≤ 1.1 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have := exp_ge_pow_taylor 1.1 1 0.1 (3004/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this; linarith
  linarith [Real.log_le_log (by norm_num) hlo]

private theorem zeta_mid_nonneg {ang : ℝ} (hang : 0 < ang) :
    0 ≤ 0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π)) := by
  have hlo : (1 / 2 : ℝ) ≤ (1 / ang + 4) / (2 * π) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.pi_lt_four, one_div_pos.mpr hang]
  have : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  linarith [Real.log_two_lt_d9, Real.log_le_log (by norm_num) hlo]

private theorem mid_term_nonneg {ang C : ℝ} (hang : 0 < ang) (hC : 0 < C) :
    0 ≤ ((2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π) / C := by
  have := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hang.le) (zeta_mid_nonneg hang)
  exact div_nonneg (by linarith [Real.pi_pos]) hC.le

private theorem minor_fast_zeta_part {K a : ℝ} {ebHi : ℚ} {d : ℝ} {q₁ : ℕ}
    (hKpos : 0 < K) (ha_pos : 0 < a) (hd10 : 10 ≤ d) (hq₁ : 0 < q₁)
    (hC_f0 : 0 < (cf10Q : ℝ)) (hsz_lo : 2 * π * 10 ≤ twistSz d)
    (hq_d : (q₁ : ℝ) * d ≤ (ebHi : ℝ) / (K ^ 2 * a ^ 4)) :
    (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (cf10Q : ℝ)) / Real.sqrt d ≤
      Real.sqrt (2 * π) * (2 / ((π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10))) *
        (0.66 + (1 / 2) * Real.log (4 * ((ebHi : ℝ) / (K ^ 2 * a ^ 4 * 10)) * (2 / π + 3) / (2 * π))) +
      Real.sqrt (2 * π) * (π / ((cf10Q : ℝ) * Real.sqrt (2 * π * 10))) := by
  have hfa : π / 2 ≤ fastAng d := by
    unfold fastAng; linarith [Real.arctan_nonneg.mpr (by positivity : 0 ≤ 2 * π * d)]
  have hsq1 : Real.sqrt (2 * π * 10) ≤ Real.sqrt (twistSz d) := Real.sqrt_le_sqrt hsz_lo
  have hsqd1 : 1 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h1 : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      ((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) / (cf10Q : ℝ)) / Real.sqrt d ≤
      Real.sqrt (2 * π) * (2 / ((π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10))) *
        (0.66 + (1 / 2) * Real.log (4 * ((ebHi : ℝ) / (K ^ 2 * a ^ 4 * 10)) * (2 / π + 3) / (2 * π))) := by
    have hl : Real.log ((1 / fastAng d + 4) / (2 * π)) ≤
        Real.log (4 * ((ebHi : ℝ) / (K ^ 2 * a ^ 4 * 10)) * (2 / π + 3) / (2 * π)) := by
      apply Real.log_le_log (by have := fastAng_pos (by linarith : 0 ≤ d); positivity)
      have hq1r : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
      have heb_ge : (1 : ℝ) ≤ (ebHi : ℝ) / (K ^ 2 * a ^ 4 * 10) := by
        rw [le_div_iff₀ (by positivity)]
        have h3 := (le_div_iff₀ (by positivity : 0 < K ^ 2 * a ^ 4)).mp hq_d
        have h10 : (10 : ℝ) ≤ (q₁ : ℝ) * d := by
          calc (10 : ℝ) = 1 * 10 := by ring
            _ ≤ (q₁ : ℝ) * d := mul_le_mul hq1r hd10 (by norm_num) (by positivity)
        have h11 : (10 : ℝ) * (K ^ 2 * a ^ 4) ≤ (q₁ : ℝ) * d * (K ^ 2 * a ^ 4) :=
          mul_le_mul_of_nonneg_right h10 (by positivity)
        linarith
      have hfa_inv : 1 / fastAng d ≤ 2 / π := by
        rw [show 2 / π = 1 / (π / 2) by ring]
        exact one_div_le_one_div_of_le (by positivity) hfa
      have h4 : 1 / fastAng d + 4 ≤ 4 * (2 / π + 3) := by linarith [show (0 : ℝ) ≤ 2 / π by positivity]
      have h5 : 4 * (2 / π + 3) ≤ 4 * ((ebHi : ℝ) / (K ^ 2 * a ^ 4 * 10)) * (2 / π + 3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact div_le_div_of_nonneg_right (h4.trans h5) (by positivity)
    have hnn := zeta_mid_nonneg (fastAng_pos (by linarith : 0 ≤ d))
    have hfac_f : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (fastAng d * (cf10Q : ℝ))) / Real.sqrt d ≤
        Real.sqrt (2 * π) * (2 / ((π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10))) := by
      rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (fastAng d * (cf10Q : ℝ))) / Real.sqrt d =
        Real.sqrt (2 * π) * (2 / (fastAng d * (cf10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d)) by ring]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) (Real.sqrt_nonneg _)
      calc (π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10)
          = (π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10) * 1 := by ring
        _ ≤ fastAng d * (cf10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d :=
          have hfa0 : 0 ≤ fastAng d := by linarith [Real.pi_pos]
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hfa hC_f0.le) hsq1 (Real.sqrt_nonneg _)
            (mul_nonneg hfa0 hC_f0.le))
            hsqd1 (by norm_num) (mul_nonneg (mul_nonneg hfa0 hC_f0.le) (Real.sqrt_nonneg _))
    rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        ((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) / (cf10Q : ℝ)) / Real.sqrt d =
        ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (fastAng d * (cf10Q : ℝ))) / Real.sqrt d) *
          (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) by ring]
    exact mul_le_mul hfac_f (by linarith) hnn (by positivity)
  have h2 : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (π / (cf10Q : ℝ)) / Real.sqrt d ≤
      Real.sqrt (2 * π) * (π / ((cf10Q : ℝ) * Real.sqrt (2 * π * 10))) := by
    rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (π / (cf10Q : ℝ)) / Real.sqrt d =
      Real.sqrt (2 * π) * (π / ((cf10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d)) by ring]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_) (Real.sqrt_nonneg _)
    calc (cf10Q : ℝ) * Real.sqrt (2 * π * 10)
        = (cf10Q : ℝ) * Real.sqrt (2 * π * 10) * 1 := by ring
      _ ≤ (cf10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq1 hC_f0.le) hsqd1 (by norm_num) (by positivity)
  rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (cf10Q : ℝ)) / Real.sqrt d =
      (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        ((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) / (cf10Q : ℝ)) / Real.sqrt d +
      (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (π / (cf10Q : ℝ)) / Real.sqrt d by ring]
  linarith

private theorem minor_tail10_params {d : ℝ} (hd10 : 10 ≤ d) :
    (cs10Q : ℝ) ≤ poisCLo (ash10Q : ℝ) ∧
    (cf10Q : ℝ) ≤ poisCLo (31416 / 10000 : ℝ) ∧
    slowAng d ≤ (ash10Q : ℝ) ∧
    fastAng d ≤ (31416 / 10000 : ℝ) := by
  have ht10 := tail10_ok
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := checkAtanPairs_sound (by unfold ash10Q; norm_num) (by norm_num) ht10.2.1 expFloors_sound
    rwa [Rat.cast_zero, zero_add, poisCLo_eq_expFloors] at h1
  · have h1 := checkAtanPairs_sound (by norm_num) (by norm_num) ht10.2.2 expFloors_sound
    rw [Rat.cast_zero, zero_add, poisCLo_eq_expFloors] at h1
    push_cast at h1; exact h1
  · have h1 := (leTanQ_sound ht10.1).2.2
    have hpi := pi_bounds6
    have h2 : Real.arctan ((2 * piLoQ * 10 : ℚ) : ℝ) ≤ Real.arctan (2 * π * d) :=
      Real.arctan_mono (by push_cast; nlinarith [hpi.1, hd10, show (0 : ℝ) < (piLoQ : ℝ) by unfold piLoQ; norm_num])
    unfold slowAng; push_cast at h1 h2; linarith [hpi.2]
  · unfold fastAng; linarith [Real.arctan_lt_pi_div_two (2 * π * d), Real.pi_lt_d6]

private theorem minor_slow_prim_part {K a : ℝ} {ebHi : ℚ} {q₁ q : ℕ} {d : ℝ}
    (hKpos : 0 < K) (ha_pos : 0 < a) (hd10 : 10 ≤ d) (hq0 : 0 < q) (hqle : q ≤ 4 * q₁)
    (hC_s0 : 0 < (cs10Q : ℝ)) (hsz_pos : 0 < twistSz d)
    (hsz_hi : twistSz d ≤ (669 / 100 : ℝ) * d) (hinv_s : 1 / slowAng d ≤ twistSz d)
    (hsz4 : twistSz d + 4 ≤ (669 / 100 : ℝ) * d)
    (hq_d : (q₁ : ℝ) * d ≤ (ebHi : ℝ) / (K ^ 2 * a ^ 4)) (heb0 : 0 ≤ (ebHi : ℝ)) :
    (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      ((2 / (slowAng d * (cs10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π)))) / Real.sqrt d ≤
      Real.sqrt (2 * π) * (2 * Real.sqrt (669 / 100) / (cs10Q : ℝ)) *
        (0.66 + (1 / 2) * Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * K ^ 2 * a ^ 4))) := by
  have hd_pos : 0 < d := by linarith
  have hinv_s3 : 1 / slowAng d + 3 ≤ (669 / 100 : ℝ) * d := by linarith
  have hq4 : (q : ℝ) ≤ 4 * (q₁ : ℝ) := by exact_mod_cast hqle
  have hratio : Real.sqrt (twistSz d) / Real.sqrt d ≤ Real.sqrt (669 / 100) := by
    rw [← Real.sqrt_div hsz_pos.le]
    exact Real.sqrt_le_sqrt ((div_le_iff₀ hd_pos).mpr hsz_hi)
  have hq_d4 : (q : ℝ) * (1 / slowAng d + 3) ≤ 4 * (669 / 100 : ℝ) * (ebHi : ℝ) / (K ^ 2 * a ^ 4) := by
    calc (q : ℝ) * (1 / slowAng d + 3) ≤ (4 * q₁) * ((669 / 100 : ℝ) * d) :=
          mul_le_mul hq4 hinv_s3 (by linarith [one_div_pos.mpr (slowAng_pos d)]) (by positivity)
      _ = 4 * (669 / 100 : ℝ) * ((q₁ : ℝ) * d) := by ring
      _ ≤ 4 * (669 / 100 : ℝ) * ((ebHi : ℝ) / (K ^ 2 * a ^ 4)) := by gcongr
      _ = _ := by ring
  have hstep1 : (2 / (slowAng d * (cs10Q : ℝ))) / Real.sqrt (twistSz d) / Real.sqrt d ≤
      2 * Real.sqrt (669 / 100) / (cs10Q : ℝ) := by
    have : (2 / (slowAng d * (cs10Q : ℝ))) / Real.sqrt (twistSz d) =
        (2 / (cs10Q : ℝ)) * ((1 / slowAng d) / Real.sqrt (twistSz d)) := by ring
    rw [this]
    have hsq : (1 / slowAng d) / Real.sqrt (twistSz d) ≤ Real.sqrt (twistSz d) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hsz_pos), Real.mul_self_sqrt hsz_pos.le]
      exact hinv_s
    calc (2 / (cs10Q : ℝ)) * ((1 / slowAng d) / Real.sqrt (twistSz d)) / Real.sqrt d
        ≤ (2 / (cs10Q : ℝ)) * (Real.sqrt (twistSz d) / Real.sqrt d) := by
          rw [mul_div_assoc]; gcongr
      _ ≤ (2 / (cs10Q : ℝ)) * Real.sqrt (669 / 100) := by gcongr
      _ = _ := by ring
  have hl : Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π)) ≤
      Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * K ^ 2 * a ^ 4)) :=
    Real.log_le_log (by have := slowAng_pos d; positivity) (by
      calc _ ≤ (4 * (669 / 100) * (ebHi : ℝ) / (K ^ 2 * a ^ 4)) / (2 * π) := by gcongr
        _ = _ := by ring)
  have hrew : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      ((2 / (slowAng d * (cs10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π)))) / Real.sqrt d =
      Real.sqrt (2 * π) * ((2 / (slowAng d * (cs10Q : ℝ))) / Real.sqrt (twistSz d) / Real.sqrt d) *
        (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))) := by ring
  rw [hrew]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hstep1 (Real.sqrt_nonneg _)) (by linarith)
    (prim_mid_nonneg hq0 (slowAng_pos d)) (by positivity)

private theorem minor_slow_zeta_part {K a : ℝ} {ebHi : ℚ} {q₁ : ℕ} {d : ℝ}
    (hKpos : 0 < K) (ha_pos : 0 < a) (hd10 : 10 ≤ d) (hq₁ : 0 < q₁)
    (hC_s0 : 0 < (cs10Q : ℝ)) (hsz_pos : 0 < twistSz d) (hsz_lo : 2 * π * 10 ≤ twistSz d)
    (hsz_hi : twistSz d ≤ (669 / 100 : ℝ) * d) (hinv_s : 1 / slowAng d ≤ twistSz d)
    (hsz4 : twistSz d + 4 ≤ (669 / 100 : ℝ) * d)
    (hq_d : (q₁ : ℝ) * d ≤ (ebHi : ℝ) / (K ^ 2 * a ^ 4)) (heb0 : 0 ≤ (ebHi : ℝ)) :
    (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (cs10Q : ℝ)) / Real.sqrt d ≤
      Real.sqrt (2 * π) * (2 * Real.sqrt (669 / 100) / (cs10Q : ℝ)) *
        (0.66 + (1 / 2) * Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * K ^ 2 * a ^ 4))) +
      Real.sqrt (2 * π) * (π / ((cs10Q : ℝ) * Real.sqrt (2 * π * 10))) := by
  have hd_pos : 0 < d := by linarith
  have hq1r : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  have hratio : Real.sqrt (twistSz d) / Real.sqrt d ≤ Real.sqrt (669 / 100) := by
    rw [← Real.sqrt_div hsz_pos.le]
    exact Real.sqrt_le_sqrt ((div_le_iff₀ hd_pos).mpr hsz_hi)
  have harg_le : 1 / slowAng d + 4 ≤ 4 * (669 / 100 : ℝ) * (ebHi : ℝ) / (K ^ 2 * a ^ 4) := by
    have : 1 / slowAng d + 4 ≤ (669 / 100 : ℝ) * d := by linarith
    calc _ ≤ (669 / 100 : ℝ) * d := this
      _ ≤ 4 * (669 / 100 : ℝ) * ((q₁ : ℝ) * d) := by nlinarith
      _ ≤ 4 * (669 / 100 : ℝ) * ((ebHi : ℝ) / (K ^ 2 * a ^ 4)) := by gcongr
      _ = _ := by ring
  have h1 : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      ((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) / (cs10Q : ℝ)) / Real.sqrt d ≤
      Real.sqrt (2 * π) * (2 * Real.sqrt (669 / 100) / (cs10Q : ℝ)) *
        (0.66 + (1 / 2) * Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * K ^ 2 * a ^ 4))) := by
    have hstep1 : (2 / (slowAng d * (cs10Q : ℝ))) / Real.sqrt (twistSz d) / Real.sqrt d ≤
        2 * Real.sqrt (669 / 100) / (cs10Q : ℝ) := by
      have hsq : (1 / slowAng d) / Real.sqrt (twistSz d) ≤ Real.sqrt (twistSz d) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hsz_pos), Real.mul_self_sqrt hsz_pos.le]
        exact hinv_s
      calc (2 / (slowAng d * (cs10Q : ℝ))) / Real.sqrt (twistSz d) / Real.sqrt d
          = (2 / (cs10Q : ℝ)) * ((1 / slowAng d) / Real.sqrt (twistSz d) / Real.sqrt d) := by ring
        _ ≤ (2 / (cs10Q : ℝ)) * (Real.sqrt (twistSz d) / Real.sqrt d) := by gcongr
        _ ≤ (2 / (cs10Q : ℝ)) * Real.sqrt (669 / 100) := by gcongr
        _ = _ := by ring
    have hl : Real.log ((1 / slowAng d + 4) / (2 * π)) ≤
        Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * K ^ 2 * a ^ 4)) :=
      Real.log_le_log (by have := slowAng_pos d; positivity) (by
        calc _ ≤ (4 * (669 / 100) * (ebHi : ℝ) / (K ^ 2 * a ^ 4)) / (2 * π) := by gcongr
          _ = _ := by ring)
    have hnn := zeta_mid_nonneg (slowAng_pos d)
    have hrew : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        ((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) / (cs10Q : ℝ)) / Real.sqrt d =
        Real.sqrt (2 * π) * ((2 / (slowAng d * (cs10Q : ℝ))) / Real.sqrt (twistSz d) / Real.sqrt d) *
          (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) := by ring
    rw [hrew]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hstep1 (Real.sqrt_nonneg _)) (by linarith) hnn (by positivity)
  have h2 : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (π / (cs10Q : ℝ)) / Real.sqrt d ≤
      Real.sqrt (2 * π) * (π / ((cs10Q : ℝ) * Real.sqrt (2 * π * 10))) := by
    have hsq1 : Real.sqrt (2 * π * 10) ≤ Real.sqrt (twistSz d) := Real.sqrt_le_sqrt hsz_lo
    have hsq2' : 1 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (π / (cs10Q : ℝ)) / Real.sqrt d =
      Real.sqrt (2 * π) * (π / ((cs10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d)) by ring]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_) (Real.sqrt_nonneg _)
    calc (cs10Q : ℝ) * Real.sqrt (2 * π * 10)
        = (cs10Q : ℝ) * Real.sqrt (2 * π * 10) * 1 := by ring
      _ ≤ (cs10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq1 hC_s0.le) hsq2' (by norm_num) (by positivity)
  have hrew : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (cs10Q : ℝ)) / Real.sqrt d =
      (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        ((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) / (cs10Q : ℝ)) / Real.sqrt d +
      (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (π / (cs10Q : ℝ)) / Real.sqrt d := by ring
  rw [hrew]; linarith

/-- Unified paired zero-sum bound valid for both primitive `χ` (`q ≥ 2`) and `riemannZeta` (`q = 1`). -/
theorem minor_poisson_bound_d_ge_10 {N : ℝ} {a b K : ℝ} {eaLo ebHi : ℚ}
    (hN0 : 0 < N) (ha6 : 6 ≤ a) (haL : a ≤ Real.log N) (hLb : Real.log N ≤ b)
    (hK : K = Kof N) (hKpos : 0 < K)
    (hea : (eaLo : ℝ) ≤ Real.exp (a / 2)) (heb : Real.exp b ≤ (ebHi : ℝ))
    {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hrel : q₂ ≤ 4 * q₁)
    (hord : (q₁ : ℝ) ≤ K ^ 2 * (Real.log N) ^ 4)
    {d : ℝ} (hd10 : 10 ≤ d) (hd : d ≤ N / (K ^ 2 * (Real.log N) ^ 4 * q₁))
    (hcheck : (Real.sqrt (2 * π) * (2 * Real.sqrt (669 / 100) / (cs10Q : ℝ)) *
        (0.66 + (1 / 2) * Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * K ^ 2 * a ^ 4))) +
      Real.sqrt (2 * π) * (2 / ((π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10))) *
        (0.66 + (1 / 2) * Real.log (4 * ((ebHi : ℝ) / (K ^ 2 * a ^ 4 * 10)) * (2 / π + 3) / (2 * π))) +
      Real.sqrt (2 * π) * (π / ((cs10Q : ℝ) * Real.sqrt (2 * π * 10)) +
        π / ((cf10Q : ℝ) * Real.sqrt (2 * π * 10)))) / 2 / (K * a) * (3 / 2) ≤ 0.145) :
    ∃ (B₁ B₄ : ℝ), 0 ≤ B₁ ∧ 0 ≤ B₄ ∧
      (∀ ang : ℝ, (ang = slowAng d ∨ ang = fastAng d) → True) ∧
      ((Real.sqrt q₁ * B₁ + Real.sqrt q₂ * B₄) / 2 * Real.log N / Real.sqrt N ≤ 0.145) ∧
      (∃ C_s C_f : ℝ, 0 < C_s ∧ 0 < C_f ∧
        C_s ≤ poisCLo (ash10Q : ℝ) ∧ C_f ≤ poisCLo (31416 / 10000 : ℝ) ∧
        slowAng d ≤ (ash10Q : ℝ) ∧ fastAng d ≤ (31416 / 10000 : ℝ) ∧
        ∀ q : ℕ, (q = q₁ →
          (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
            ((max ((2 / (slowAng d * C_s)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
                  (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / C_s) +
              max ((2 / (fastAng d * C_f)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
                  (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / C_f)) / 2) ≤ B₁) ∧
        (q = q₂ →
          (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
            ((max ((2 / (slowAng d * C_s)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
                  (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / C_s) +
              max ((2 / (fastAng d * C_f)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
                  (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / C_f)) / 2) ≤ B₄)) := by
  obtain ⟨hC_s, hC_f, hs_le, hf_le⟩ := minor_tail10_params hd10
  have hC_s0 : 0 < (cs10Q : ℝ) := by unfold cs10Q; norm_num
  have hC_f0 : 0 < (cf10Q : ℝ) := by unfold cf10Q; norm_num
  have hsz_pos : 0 < twistSz d := by unfold twistSz; positivity
  let mkB (q : ℕ) : ℝ :=
    (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      ((max ((2 / (slowAng d * (cs10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
            (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (cs10Q : ℝ)) +
        max ((2 / (fastAng d * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
            (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (cf10Q : ℝ))) / 2)
  have hmb_nn : ∀ q : ℕ, 0 ≤ mkB q := fun q => by
    dsimp only [mkB]
    exact mul_nonneg (by positivity)
      (div_nonneg (add_nonneg (le_max_of_le_right (mid_term_nonneg (slowAng_pos d) hC_s0))
        (le_max_of_le_right (mid_term_nonneg (fastAng_pos (by linarith : 0 ≤ d)) hC_f0))) (by norm_num))
  refine ⟨mkB q₁, mkB q₂, hmb_nn q₁, hmb_nn q₂, fun _ _ => trivial, ?_, (cs10Q : ℝ), (cf10Q : ℝ), hC_s0, hC_f0, hC_s, hC_f, hs_le, hf_le, ?_⟩
  · -- Bound (√q₁ * mkB q₁ + √q₂ * mkB q₂)/2 * log N / √N using 1/slowAng ≤ twistSz d ≤ 6.69*d!
    have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
    have hL_pos : 0 < Real.log N := by linarith
    have ha_pos : 0 < a := by linarith
    have hd_pos : 0 < d := by linarith
    have hsz4 : twistSz d + 4 ≤ (669 / 100 : ℝ) * d := twistSz_add_four_le hd10
    have hsz_lo : 2 * π * 10 ≤ twistSz d := by
      unfold twistSz; apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      have : 2 * π * 10 ≤ 2 * π * d := mul_le_mul_of_nonneg_left hd10 (by positivity)
      have : (2 * π * 10) ^ 2 ≤ (2 * π * d) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      linarith
    have hsz_hi : twistSz d ≤ (669 / 100 : ℝ) * d := by linarith
    have hinv_s : 1 / slowAng d ≤ twistSz d := by
      rw [one_div]; exact (inv_le_comm₀ (slowAng_pos d) hsz_pos).mpr (slowAng_ge_inv_twistSz hd_pos)
    have hq_d : (q₁ : ℝ) * d ≤ (ebHi : ℝ) / (K ^ 2 * a ^ 4) := by
      have h1 : (q₁ : ℝ) * d ≤ N / (K ^ 2 * (Real.log N) ^ 4) := by
        have := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg q₁)
        have hq1r : (q₁ : ℝ) ≠ 0 := hq1_pos.ne'
        calc (q₁ : ℝ) * d ≤ (q₁ : ℝ) * (N / (K ^ 2 * (Real.log N) ^ 4 * q₁)) := this
          _ = N / (K ^ 2 * (Real.log N) ^ 4) := by field_simp [hq1r]
      have hN_le : N ≤ (ebHi : ℝ) := (Real.exp_log hN0).symm.trans_le ((Real.exp_le_exp.mpr hLb).trans heb)
      have ha4 : a ^ 4 ≤ (Real.log N) ^ 4 := pow_le_pow_left₀ ha_pos.le haL 4
      exact h1.trans (div_le_div₀ (hN0.le.trans hN_le) hN_le (by positivity) (by gcongr))
    have hfac : Real.sqrt q₁ * Real.log N / Real.sqrt N ≤ 1 / (K * a * Real.sqrt d) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hN0) (by positivity)]
      have hrad : Real.sqrt q₁ * Real.sqrt d * (K * (Real.log N) ^ 2) ≤ Real.sqrt N := by
        apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rw [mul_pow, mul_pow, Real.sq_sqrt hq1_pos.le, Real.sq_sqrt hd_pos.le,
          Real.sq_sqrt hN0.le, mul_pow, show ((Real.log N) ^ 2) ^ 2 = (Real.log N) ^ 4 by ring]
        have hden_pos : 0 < K ^ 2 * (Real.log N) ^ 4 * (q₁ : ℝ) := by positivity
        have := (le_div_iff₀ hden_pos).mp hd
        linarith
      have hstep : Real.sqrt q₁ * Real.log N * (K * a * Real.sqrt d) ≤
          Real.sqrt q₁ * Real.sqrt d * (K * (Real.log N) ^ 2) := by
        have h1 : Real.sqrt q₁ * Real.log N * K * Real.sqrt d * a ≤
            Real.sqrt q₁ * Real.log N * K * Real.sqrt d * Real.log N :=
          mul_le_mul_of_nonneg_left haL (by positivity)
        linarith
      linarith
    have hsq2 : Real.sqrt q₂ ≤ 2 * Real.sqrt q₁ := by
      calc Real.sqrt q₂ ≤ Real.sqrt (4 * (q₁ : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hrel)
        _ = 2 * Real.sqrt q₁ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have heb0 : 0 ≤ (ebHi : ℝ) := (Real.exp_pos b).le.trans heb
    have hbd_mk : ∀ q : ℕ, 0 < q → q ≤ 4 * q₁ →
        mkB q / Real.sqrt d ≤
          (Real.sqrt (2 * π) * (2 * Real.sqrt (669 / 100) / (cs10Q : ℝ)) *
            (0.66 + (1 / 2) * Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * K ^ 2 * a ^ 4))) +
          Real.sqrt (2 * π) * (2 / ((π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10))) *
            (0.66 + (1 / 2) * Real.log (4 * ((ebHi : ℝ) / (K ^ 2 * a ^ 4 * 10)) * (2 / π + 3) / (2 * π))) +
          Real.sqrt (2 * π) * (π / ((cs10Q : ℝ) * Real.sqrt (2 * π * 10)) +
            π / ((cf10Q : ℝ) * Real.sqrt (2 * π * 10)))) / 2 := by
      intro q hq0 hqle
      have hq4 : (q : ℝ) ≤ 4 * (q₁ : ℝ) := by exact_mod_cast hqle
      have hq_hi4 : (q : ℝ) ≤ 4 * ((ebHi : ℝ) / (K ^ 2 * a ^ 4 * 10)) := by
        have h10 : (q₁ : ℝ) * 10 ≤ (q₁ : ℝ) * d := by gcongr
        have h2 : (q₁ : ℝ) ≤ (ebHi : ℝ) / (K ^ 2 * a ^ 4 * 10) := by
          rw [le_div_iff₀ (by positivity)]
          have h3 := (le_div_iff₀ (by positivity : 0 < K ^ 2 * a ^ 4)).mp hq_d
          nlinarith
        linarith
      have h_s1 := minor_slow_prim_part hKpos ha_pos hd10 hq0 hqle hC_s0 hsz_pos hsz_hi hinv_s hsz4 hq_d heb0
      have h_sz := minor_slow_zeta_part hKpos ha_pos hd10 hq₁ hC_s0 hsz_pos hsz_lo hsz_hi hinv_s hsz4 hq_d heb0
      have h_f1 : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
          ((2 / (fastAng d * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π)))) / Real.sqrt d ≤
          Real.sqrt (2 * π) * (2 / ((π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10))) *
            (0.66 + (1 / 2) * Real.log (4 * ((ebHi : ℝ) / (K ^ 2 * a ^ 4 * 10)) * (2 / π + 3) / (2 * π))) := by
        have hfa : π / 2 ≤ fastAng d := by
          unfold fastAng; linarith [Real.arctan_nonneg.mpr (by positivity : 0 ≤ 2 * π * d)]
        have hsq1 : Real.sqrt (2 * π * 10) ≤ Real.sqrt (twistSz d) := Real.sqrt_le_sqrt hsz_lo
        have hsqd1 : 1 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
        have hfa_pos : 0 < fastAng d := fastAng_pos (by linarith : 0 ≤ d)
        have hl : Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π)) ≤
            Real.log (4 * ((ebHi : ℝ) / (K ^ 2 * a ^ 4 * 10)) * (2 / π + 3) / (2 * π)) := by
          apply Real.log_le_log (by positivity)
          have hfa_inv : 1 / fastAng d ≤ 2 / π := by
            rw [show 2 / π = 1 / (π / 2) by ring]
            exact one_div_le_one_div_of_le (by positivity) hfa
          exact div_le_div_of_nonneg_right
            (mul_le_mul hq_hi4 (by linarith) (by positivity) (by positivity)) (by positivity)
        have hnn := prim_mid_nonneg hq0 hfa_pos
        have hfac_f : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (fastAng d * (cf10Q : ℝ))) / Real.sqrt d ≤
            Real.sqrt (2 * π) * (2 / ((π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10))) := by
          rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (fastAng d * (cf10Q : ℝ))) / Real.sqrt d =
            Real.sqrt (2 * π) * (2 / (fastAng d * (cf10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d)) by ring]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) (Real.sqrt_nonneg _)
          calc (π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10)
              = (π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10) * 1 := by ring
            _ ≤ fastAng d * (cf10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hfa hC_f0.le) hsq1 (Real.sqrt_nonneg _) (by positivity))
                hsqd1 (by norm_num) (by positivity)
        rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
            ((2 / (fastAng d * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π)))) / Real.sqrt d =
            ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (fastAng d * (cf10Q : ℝ))) / Real.sqrt d) *
              (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))) by ring]
        exact mul_le_mul hfac_f (by linarith) hnn (by positivity)
      have h_fz := minor_fast_zeta_part hKpos ha_pos hd10 hq₁ hC_f0 hsz_lo hq_d
      dsimp only [mkB]
      have hms : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
          max ((2 / (slowAng d * (cs10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
              (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (cs10Q : ℝ)) / Real.sqrt d ≤
          Real.sqrt (2 * π) * (2 * Real.sqrt (669 / 100) / (cs10Q : ℝ)) *
            (0.66 + (1 / 2) * Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * K ^ 2 * a ^ 4))) +
          Real.sqrt (2 * π) * (π / ((cs10Q : ℝ) * Real.sqrt (2 * π * 10))) := by
        rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
            max ((2 / (slowAng d * (cs10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
                (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (cs10Q : ℝ)) / Real.sqrt d =
            max ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
                ((2 / (slowAng d * (cs10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π)))) / Real.sqrt d)
                ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
                (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (cs10Q : ℝ)) / Real.sqrt d) by
              rw [mul_max_of_nonneg _ _ (by positivity), ← max_div_div_right (Real.sqrt_nonneg _)]]
        refine max_le (h_s1.trans (by linarith [show (0 : ℝ) ≤ Real.sqrt (2 * π) * (π / ((cs10Q : ℝ) * Real.sqrt (2 * π * 10))) by positivity])) h_sz
      have hmf : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
          max ((2 / (fastAng d * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
              (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (cf10Q : ℝ)) / Real.sqrt d ≤
          Real.sqrt (2 * π) * (2 / ((π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10))) *
            (0.66 + (1 / 2) * Real.log (4 * ((ebHi : ℝ) / (K ^ 2 * a ^ 4 * 10)) * (2 / π + 3) / (2 * π))) +
          Real.sqrt (2 * π) * (π / ((cf10Q : ℝ) * Real.sqrt (2 * π * 10))) := by
        rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
            max ((2 / (fastAng d * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
                (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (cf10Q : ℝ)) / Real.sqrt d =
            max ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
                ((2 / (fastAng d * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π)))) / Real.sqrt d)
                ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
                (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (cf10Q : ℝ)) / Real.sqrt d) by
              rw [mul_max_of_nonneg _ _ (by positivity), ← max_div_div_right (Real.sqrt_nonneg _)]]
        refine max_le (h_f1.trans (by linarith [show (0 : ℝ) ≤ Real.sqrt (2 * π) * (π / ((cf10Q : ℝ) * Real.sqrt (2 * π * 10))) by positivity])) h_fz
      have hrew : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
          ((max ((2 / (slowAng d * (cs10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
                (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (cs10Q : ℝ)) +
            max ((2 / (fastAng d * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
                (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (cf10Q : ℝ))) / 2) / Real.sqrt d =
          ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
            max ((2 / (slowAng d * (cs10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
                (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (cs10Q : ℝ)) / Real.sqrt d +
           (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
            max ((2 / (fastAng d * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
                (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (cf10Q : ℝ)) / Real.sqrt d) / 2 := by ring
      rw [hrew]; linarith
    have h1 := hbd_mk q₁ hq₁ (by omega)
    have h2 := hbd_mk q₂ hq₂ hrel
    have hsum_nn : 0 ≤ (mkB q₁ / Real.sqrt d) + 2 * (mkB q₂ / Real.sqrt d) := by
      exact add_nonneg (div_nonneg (hmb_nn q₁) (Real.sqrt_nonneg _))
        (mul_nonneg (by norm_num) (div_nonneg (hmb_nn q₂) (Real.sqrt_nonneg _)))
    calc (Real.sqrt q₁ * mkB q₁ + Real.sqrt q₂ * mkB q₂) / 2 * Real.log N / Real.sqrt N
        ≤ (Real.sqrt q₁ * mkB q₁ + (2 * Real.sqrt q₁) * mkB q₂) / 2 * Real.log N / Real.sqrt N := by
          have := hmb_nn q₂; gcongr
      _ = ((mkB q₁ / Real.sqrt d) + 2 * (mkB q₂ / Real.sqrt d)) / 2 * (Real.sqrt q₁ * Real.log N / Real.sqrt N) * Real.sqrt d := by
          field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < d)).ne']
      _ ≤ ((mkB q₁ / Real.sqrt d) + 2 * (mkB q₂ / Real.sqrt d)) / 2 * (1 / (K * a * Real.sqrt d)) * Real.sqrt d := by gcongr
      _ = ((mkB q₁ / Real.sqrt d) + 2 * (mkB q₂ / Real.sqrt d)) / 2 / (K * a) := by
          field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < d)).ne']
      _ ≤ _ := by
          refine (div_le_div_of_nonneg_right (by linarith : ((mkB q₁ / Real.sqrt d) + 2 * (mkB q₂ / Real.sqrt d)) / 2 ≤
            (Real.sqrt (2 * π) * (2 * Real.sqrt (669 / 100) / (cs10Q : ℝ)) *
              (0.66 + (1 / 2) * Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * K ^ 2 * a ^ 4))) +
            Real.sqrt (2 * π) * (2 / ((π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10))) *
              (0.66 + (1 / 2) * Real.log (4 * ((ebHi : ℝ) / (K ^ 2 * a ^ 4 * 10)) * (2 / π + 3) / (2 * π))) +
            Real.sqrt (2 * π) * (π / ((cs10Q : ℝ) * Real.sqrt (2 * π * 10)) +
              π / ((cf10Q : ℝ) * Real.sqrt (2 * π * 10)))) / 2 * (3 / 2)) (by positivity)).trans ?_
          rwa [mul_div_right_comm]
  · intro q
    constructor
    · rintro rfl; simp [mkB]
    · rintro rfl; simp [mkB]

/-- Extract a certified cut row covering any `d ∈ [prev, 10)` from `checkAllCuts`. -/
theorem checkAllCuts_find_lt : ∀ {rs : List CutRow} {bs : List (List (ℚ × ℚ) × List (ℚ × ℚ))} {prev : ℚ}
    {d : ℝ}, checkAllCuts rs bs prev = true → (prev : ℝ) ≤ d → d < 10 →
    ∃ r ∈ rs, ∃ br, (r.dl : ℝ) ≤ d ∧ d ≤ (r.dh : ℝ) ∧ checkOneCut r br = true
  | [], [], prev, d, h, hd1, hd2 => by
    simp only [checkAllCuts, beq_iff_eq] at h
    rw [h] at hd1; push_cast at hd1; linarith
  | r :: rs, br :: bs, prev, d, h, hd1, hd2 => by
    simp only [checkAllCuts, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨heq, h1⟩, hrest⟩ := h
    by_cases hle : d ≤ (r.dh : ℝ)
    · exact ⟨r, List.mem_cons_self, br, by rwa [heq], hle, h1⟩
    · obtain ⟨r', hm', br', hl', hh', hc'⟩ :=
        checkAllCuts_find_lt hrest (le_of_not_ge hle) hd2
      exact ⟨r', List.mem_cons_of_mem _ hm', br', hl', hh', hc'⟩
  | [], _ :: _, _, _, h, _, _ => by simp [checkAllCuts] at h
  | _ :: _, [], _, _, h, _, _ => by simp [checkAllCuts] at h


end A002145Poisson

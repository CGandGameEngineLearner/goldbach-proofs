import Mathlib
import Conjectures.Oeis.A002145.TailPoissonCore

/- Band-by-band Poisson-Fubini minor-arc and major-arc bounds for N >= 10^18. -/

noncomputable section
open Real A002145PoissonData

namespace A002145Poisson

private theorem scale_log_bound {A t : ℝ} (hA : 15 ≤ A) (ht : 1 ≤ t) :
    0.66 + (1 / 2) * Real.log (A * t ^ 4) ≤ t * (0.66 + (1 / 2) * Real.log A) := by
  have hA0 : 0 < A := by linarith
  have ht0 : 0 < t := by linarith
  rw [Real.log_mul hA0.ne' (by positivity), Real.log_pow]
  have hlt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  have hlogA : (2.68 : ℝ) ≤ Real.log A := by
    have h1 : Real.log (15 : ℝ) ≤ Real.log A := Real.log_le_log (by norm_num) hA
    have h2 : (2.68 : ℝ) ≤ Real.log 15 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := exp_le_pow_taylor 2.68 2 0.68 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact this
    linarith
  nlinarith

private theorem exp_scale_bound {L a : ℝ} (ha : 8 ≤ a) (hL : a ≤ L) :
    (L / a) * (L ^ 3 / Real.exp (L / 2)) ≤ a ^ 3 / Real.exp (a / 2) := by
  have ha0 : 0 < a := by linarith
  set t : ℝ := L / a
  have ht : 1 ≤ t := (one_le_div ha0).mpr hL
  have hLt : L = a * t := by dsimp [t]; field_simp [ha0.ne']
  have ht4 : t ^ 4 ≤ Real.exp ((a / 2) * (t - 1)) := by
    have hlog : Real.log (t ^ 4) ≤ (a / 2) * (t - 1) := by
      rw [Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < t)
      nlinarith
    have he := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by positivity)] at he
  rw [hLt, show a * t / 2 = a / 2 + (a / 2) * (t - 1) by ring, Real.exp_add]
  rw [show t * ((a * t) ^ 3 / (Real.exp (a / 2) * Real.exp ((a / 2) * (t - 1)))) =
    (a ^ 3 / Real.exp (a / 2)) * (t ^ 4 / Real.exp ((a / 2) * (t - 1))) by ring]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (Real.exp_pos _)).mpr ht4)

private theorem twistSz_add_four_le' {d : ℝ} (hd10 : 10 ≤ d) :
    twistSz d + 4 ≤ (669 / 100 : ℝ) * d := by
  unfold twistSz
  have h2pid_hi : 2 * π * d ≤ 6.283186 * d := by nlinarith [Real.pi_lt_d6, hd10]
  have h2pid_nn : 0 ≤ 2 * π * d := by positivity
  have hsq2 : (2 * π * d) ^ 2 ≤ (6.283186 * d) ^ 2 := pow_le_pow_left₀ h2pid_nn h2pid_hi 2
  have h1 : 1 + (2 * π * d) ^ 2 ≤ ((669 / 100 : ℝ) * d - 4) ^ 2 := by nlinarith [hd10, hsq2]
  linarith [Real.sqrt_le_iff.mpr ⟨by linarith, h1⟩]

private theorem prim_mid_nonneg' {q : ℕ} {ang : ℝ} (hq : 0 < q) (hang : 0 < ang) :
    0 ≤ 0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)) := by
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlo : (1 / 3 : ℝ) ≤ (q : ℝ) * (1 / ang + 3) / (2 * π) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have := one_div_pos.mpr hang
    nlinarith [Real.pi_lt_four]
  have : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
  have hl3 : Real.log 3 ≤ 1.1 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have := exp_ge_pow_taylor 1.1 1 0.1 (3004/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this; linarith
  linarith [Real.log_le_log (by norm_num) hlo]

private theorem zeta_mid_nonneg' {ang : ℝ} (hang : 0 < ang) :
    0 ≤ 0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π)) := by
  have hlo : (1 / 2 : ℝ) ≤ (1 / ang + 4) / (2 * π) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.pi_lt_four, one_div_pos.mpr hang]
  have : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  linarith [Real.log_two_lt_d9, Real.log_le_log (by norm_num) hlo]

private theorem mid_term_nonneg' {ang C : ℝ} (hang : 0 < ang) (hC : 0 < C) :
    0 ≤ ((2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π) / C :=
  div_nonneg (by linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hang.le) (zeta_mid_nonneg' hang), Real.pi_pos]) hC.le

private theorem cutRows_sqdl_pos : ∀ r ∈ cutRows, r.dl ≠ 0 → 0 < (r.sqdl : ℝ) := by
  have h : ∀ r ∈ cutRows, r.dl ≠ 0 → 0 < r.sqdl := by
    intro r hr hne
    simp only [cutRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; exact hne rfl) | norm_num
  exact fun r hr hne => by exact_mod_cast h r hr hne

private theorem band_pair_bound {r : CutRow} {a b K eaLo ebHi : ℚ} {t : ℝ}
    (hc : ∀ r' ∈ cutRows, ∃ br, checkOneCut r' br = true)
    (hrm : r ∈ cutRows)
    (hchk : checkBandCuts a b K eaLo ebHi cutRows = true)
    {N : ℝ} (hN0 : 0 < N) (haL : (a : ℝ) ≤ Real.log N)
    (ht1 : 1 ≤ t)
    (ha6 : 8 ≤ (a : ℝ)) (hK0 : 0 < (K : ℝ)) (hea0 : 0 < (eaLo : ℝ)) (heb0 : 0 < (ebHi : ℝ))
    (hea : (eaLo : ℝ) ≤ Real.exp ((a : ℝ) / 2))
    (hfac_t : t * ((K : ℝ) * (Real.log N) ^ 3 / Real.exp (Real.log N / 2)) ≤ ((K * b * b * b / eaLo : ℚ) : ℝ))
    (hq_t : (K : ℝ) ^ 2 * (Real.log N) ^ 4 ≤ ((K * K * b * b * b * b : ℚ) : ℝ) * t ^ 4)
    (hpair_dl : r.dl ≠ 0 → Real.log N ≤ (b : ℝ) ∧ Real.exp (b : ℝ) ≤ (ebHi : ℝ) ∧ t = 1)
    {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hrel : q₂ ≤ 4 * q₁)
    (hord : (q₁ : ℝ) ≤ (K : ℝ) ^ 2 * (Real.log N) ^ 4)
    {d : ℝ} (hdl : (r.dl : ℝ) ≤ d) (hdh : d ≤ (r.dh : ℝ))
    (hd : d ≤ N / ((K : ℝ) ^ 2 * (Real.log N) ^ 4 * q₁))
    (hbd_arg : ∀ (q : ℚ) (ang : ℚ), 0 < q → q ≤ 4 * (K * K * b * b * b * b) →
      (ang = r.asl ∨ ang = r.afl) →
      ((q * (1 / ang + 3) / (2 * piLoQ) : ℚ) : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 100)
    (hbd_z : ∀ (ang : ℚ), (ang = r.asl ∨ ang = r.afl) →
      (((1 / ang + 4) / (2 * piLoQ) : ℚ) : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 100)
    (hbig15 : ∀ (q : ℚ) (ang : ℚ), (q = K * K * b * b * b * b ∨ q = 4 * (K * K * b * b * b * b)) →
      (ang = r.asl ∨ ang = r.afl) → 1 < t → 15 ≤ ((q * (1 / ang + 3) / (2 * piLoQ) : ℚ) : ℝ)) :
    ∃ (C_s C_f B₁ B₄ : ℝ), 0 < C_s ∧ 0 < C_f ∧ 0 ≤ B₁ ∧ 0 ≤ B₄ ∧
      C_s ≤ poisCLo (r.ash : ℝ) ∧ C_f ≤ poisCLo (r.afh : ℝ) ∧
      slowAng d ≤ (r.ash : ℝ) ∧ fastAng d ≤ (r.afh : ℝ) ∧
      (Real.sqrt q₁ * B₁ + Real.sqrt q₂ * B₄) / 2 * Real.log N / Real.sqrt N ≤ 0.145 ∧
      (∀ q : ℕ, (q = q₁ →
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
  have hrow : decide ((pairQ (if r.dl == 0 then K * K * b * b * b * b
          else min (K * K * b * b * b * b) (ebHi / (K * K * a * a * a * a * r.dl))) r +
        2 * pairQ (4 * (if r.dl == 0 then K * K * b * b * b * b
          else min (K * K * b * b * b * b) (ebHi / (K * K * a * a * a * a * r.dl)))) r) / 2 *
        (if r.dl == 0 then K * b * b * b / eaLo
          else min (K * b * b * b / eaLo) (1 / (K * a * r.sqdl))) ≤ 145 / 1000) = true := by
    suffices ∀ rs : List CutRow, r ∈ rs → checkBandCuts a b K eaLo ebHi rs = true →
        decide ((pairQ (if r.dl == 0 then K * K * b * b * b * b
            else min (K * K * b * b * b * b) (ebHi / (K * K * a * a * a * a * r.dl))) r +
          2 * pairQ (4 * (if r.dl == 0 then K * K * b * b * b * b
            else min (K * K * b * b * b * b) (ebHi / (K * K * a * a * a * a * r.dl)))) r) / 2 *
          (if r.dl == 0 then K * b * b * b / eaLo
            else min (K * b * b * b / eaLo) (1 / (K * a * r.sqdl))) ≤ 145 / 1000) = true from
      this cutRows hrm hchk
    intro rs
    induction rs with
    | nil => intro hm; simp at hm
    | cons x xs ih =>
      intro hm hc
      simp only [checkBandCuts, Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hc.1
      · exact ih hm hc.2
  obtain ⟨br, hbr⟩ := hc r hrm
  obtain ⟨hdl0, _, hasl0, _, hafl0, _, hcsl0, hcsl, hcfl0, hcfl, hszl0, hszl, hsqszl0, hsqszl, hsqdl0, hsqdl, hang⟩ :=
    checkOneCut_sound hbr
  obtain ⟨hs_lo, hs_hi, hf_lo, hf_hi⟩ := hang d hdl hdh
  have ha0 : 0 < (a : ℝ) := by linarith
  set q1Q : ℚ := if r.dl == 0 then K * K * b * b * b * b
    else min (K * K * b * b * b * b) (ebHi / (K * K * a * a * a * a * r.dl))
  set facQ : ℚ := if r.dl == 0 then K * b * b * b / eaLo
    else min (K * b * b * b / eaLo) (1 / (K * a * r.sqdl))
  have hL0 : 0 < Real.log N := ha0.trans_le haL
  have hq1_le : (q₁ : ℝ) ≤ (q1Q : ℝ) * t ^ 4 := by
    have hKb : (q₁ : ℝ) ≤ ((K * K * b * b * b * b : ℚ) : ℝ) * t ^ 4 := hord.trans hq_t
    dsimp only [q1Q]; split_ifs with hz
    · exact hKb
    · have hne : r.dl ≠ 0 := by intro h0; apply hz; rw [beq_iff_eq]; exact h0
      obtain ⟨hLb, heb, ht_eq⟩ := hpair_dl hne
      have hdl_pos : 0 < (r.dl : ℝ) := lt_of_le_of_ne hdl0 (by intro h0; apply hne; exact_mod_cast h0.symm)
      rw [ht_eq, one_pow, mul_one]; push_cast
      have hKb1 : (q₁ : ℝ) ≤ (K : ℝ) * (K : ℝ) * (b : ℝ) * (b : ℝ) * (b : ℝ) * (b : ℝ) := by
        simpa [ht_eq] using hKb
      refine le_min hKb1 ?_
      have hN_le : N ≤ (ebHi : ℝ) := (Real.exp_log hN0).symm.trans_le ((Real.exp_le_exp.mpr hLb).trans heb)
      have ha4 : (a : ℝ) ^ 4 ≤ (Real.log N) ^ 4 := pow_le_pow_left₀ ha0.le haL 4
      have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
      have hmul : (q₁ : ℝ) * (K : ℝ) ^ 2 * (a : ℝ) ^ 4 * (r.dl : ℝ) ≤ N := by
        have h1 := (le_div_iff₀ (by positivity : 0 < (K : ℝ) ^ 2 * (Real.log N) ^ 4 * q₁)).mp hd
        have h2 : (r.dl : ℝ) * ((K : ℝ) ^ 2 * (a : ℝ) ^ 4 * q₁) ≤ d * ((K : ℝ) ^ 2 * (Real.log N) ^ 4 * q₁) :=
          mul_le_mul hdl (by gcongr) (by positivity) (hdl0.trans hdl)
        linarith
      rw [le_div_iff₀ (by positivity)]
      linarith [show (q₁ : ℝ) * ((K : ℝ) * (K : ℝ) * (a : ℝ) * (a : ℝ) * (a : ℝ) * (a : ℝ) * (r.dl : ℝ)) =
        (q₁ : ℝ) * (K : ℝ) ^ 2 * (a : ℝ) ^ 4 * (r.dl : ℝ) by ring]
  have hq1Q_le : q1Q ≤ K * K * b * b * b * b := by
    dsimp only [q1Q]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
  have hfac_le : t * (Real.sqrt q₁ * Real.log N / Real.sqrt N) ≤ (facQ : ℝ) := by
    have hKb_fac : t * (Real.sqrt q₁ * Real.log N / Real.sqrt N) ≤ ((K * b * b * b / eaLo : ℚ) : ℝ) := by
      have hsqq : Real.sqrt q₁ ≤ (K : ℝ) * (Real.log N) ^ 2 := by
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, show ((Real.log N) ^ 2) ^ 2 = (Real.log N) ^ 4 by ring]; exact hord
      have hsqrtN : Real.sqrt N = Real.exp (Real.log N / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0]; congr 1; ring
      rw [hsqrtN]
      calc t * (Real.sqrt q₁ * Real.log N / Real.exp (Real.log N / 2))
          ≤ t * ((K : ℝ) * (Real.log N) ^ 2 * Real.log N / Real.exp (Real.log N / 2)) := by gcongr
        _ = t * ((K : ℝ) * (Real.log N) ^ 3 / Real.exp (Real.log N / 2)) := by ring
        _ ≤ _ := hfac_t
    dsimp only [facQ]; split_ifs with hz
    · exact hKb_fac
    · have hne : r.dl ≠ 0 := by intro h0; apply hz; rw [beq_iff_eq]; exact h0
      obtain ⟨_, _, ht_eq⟩ := hpair_dl hne
      rw [ht_eq, one_mul]; push_cast
      refine le_min (by simpa [ht_eq] using hKb_fac) ?_
      have hdl_pos : 0 < (r.dl : ℝ) := lt_of_le_of_ne hdl0 (by intro h0; apply hne; exact_mod_cast h0.symm)
      have hsqdl_pos : 0 < (r.sqdl : ℝ) := cutRows_sqdl_pos r hrm hne
      have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
      have hrad : Real.sqrt q₁ * Real.sqrt d * ((K : ℝ) * (Real.log N) ^ 2) ≤ Real.sqrt N := by
        apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rw [mul_pow, mul_pow, Real.sq_sqrt hq1_pos.le, Real.sq_sqrt (hdl0.trans hdl),
          Real.sq_sqrt hN0.le, mul_pow, show ((Real.log N) ^ 2) ^ 2 = (Real.log N) ^ 4 by ring]
        have := (le_div_iff₀ (by positivity : 0 < (K : ℝ) ^ 2 * (Real.log N) ^ 4 * q₁)).mp hd
        linarith
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hN0) (by positivity)]
      have h1 : (r.sqdl : ℝ) ≤ Real.sqrt d := hsqdl.trans (Real.sqrt_le_sqrt hdl)
      have h2 : Real.sqrt q₁ * Real.log N * ((K : ℝ) * (a : ℝ) * (r.sqdl : ℝ)) ≤
          Real.sqrt q₁ * Real.sqrt d * ((K : ℝ) * (Real.log N) ^ 2) := by
        calc _ ≤ Real.sqrt q₁ * Real.log N * ((K : ℝ) * Real.log N * Real.sqrt d) := by gcongr
          _ = _ := by ring
      linarith
  have hsq_sz : (r.sqszl : ℝ) ≤ Real.sqrt (twistSz d) :=
    hsqszl.trans (Real.sqrt_le_sqrt (hszl.trans (twistSz_mono hdl0 hdl)))
  have htp_t : ∀ (q : ℕ) (qHi : ℚ) (angQ cQ : ℚ) (ang : ℝ),
      0 < q → (q : ℝ) ≤ (qHi : ℝ) * t ^ 4 → 0 < qHi → qHi ≤ 4 * (K * K * b * b * b * b) →
      (qHi = K * K * b * b * b * b ∨ qHi = 4 * (K * K * b * b * b * b)) →
      (angQ = r.asl ∨ angQ = r.afl) →
      0 < (angQ : ℝ) → (angQ : ℝ) ≤ ang → 0 < (cQ : ℝ) →
      (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        ((2 / (ang * (cQ : ℝ))) *
          (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)))) ≤
      t * (termPrimQ qHi angQ cQ r.sqszl : ℝ) := by
    intro q qHi angQ cQ ang hq0 hqq hqHi0 hqhi hqcases hangcases hang0 hang_le hcQ0
    have hpi := pi_bounds6
    have hpiLo_pos : (0 : ℝ) < (piLoQ : ℝ) := by unfold piLoQ; norm_num
    have hsq2pi_pos : (0 : ℝ) < (sqrt2piHiQ : ℝ) := by unfold sqrt2piHiQ; norm_num
    have hqHi_posR : 0 < (qHi : ℝ) := by exact_mod_cast hqHi0
    have hang_pos : 0 < ang := hang0.trans_le hang_le
    have hi : 1 / ang ≤ 1 / (angQ : ℝ) := one_div_le_one_div_of_le hang0 hang_le
    have harg_le : (q : ℝ) * (1 / ang + 3) / (2 * π) ≤ ((qHi * (1 / angQ + 3) / (2 * piLoQ) : ℚ) : ℝ) * t ^ 4 := by
      push_cast
      calc (q : ℝ) * (1 / ang + 3) / (2 * π)
          ≤ ((qHi : ℝ) * t ^ 4) * (1 / (angQ : ℝ) + 3) / (2 * (piLoQ : ℝ)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hqq (by linarith) (by positivity) (by positivity))
              (by positivity) (by linarith [hpi.1])
        _ = (qHi : ℝ) * (1 / (angQ : ℝ) + 3) / (2 * (piLoQ : ℝ)) * t ^ 4 := by ring
    set lu : ℝ := (logUpQ (qHi * (1 / angQ + 3) / (2 * piLoQ)) : ℝ)
    have hlog_step : 0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)) ≤
        t * (0.66 + (1 / 2) * lu) := by
      have hl1 := Real.log_le_log (by positivity) harg_le
      have hl2 : Real.log ((qHi * (1 / angQ + 3) / (2 * piLoQ) : ℚ) : ℝ) ≤ lu :=
        log_le_logUpQ (by push_cast; positivity) le_rfl (hbd_arg qHi angQ hqHi0 hqhi hangcases)
      by_cases ht_eq : t = 1
      · rw [ht_eq, one_pow, mul_one] at hl1; rw [ht_eq, one_mul]; linarith
      · have h15 := hbig15 qHi angQ hqcases hangcases (lt_of_le_of_ne ht1 (Ne.symm ht_eq))
        have hsc := scale_log_bound h15 ht1
        have hstep1 : 0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)) ≤
            t * (0.66 + (1 / 2) * Real.log ((qHi * (1 / angQ + 3) / (2 * piLoQ) : ℚ) : ℝ)) := by linarith
        exact hstep1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hfac_le : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (ang * (cQ : ℝ))) ≤
        (sqrt2piHiQ : ℝ) * (2 / ((angQ : ℝ) * (cQ : ℝ) * (r.sqszl : ℝ))) := by
      rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (ang * (cQ : ℝ))) =
        Real.sqrt (2 * π) * (2 / (ang * (cQ : ℝ) * Real.sqrt (twistSz d))) by ring]
      exact mul_le_mul sqrt2pi_le
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hang_le hcQ0.le) hsq_sz hsqszl0.le (by positivity)))
        (by positivity) hsq2pi_pos.le
    have hmid_nn := prim_mid_nonneg' hq0 hang_pos
    unfold termPrimQ; push_cast
    calc _ = ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (ang * (cQ : ℝ)))) *
            (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π))) := by ring
      _ ≤ ((sqrt2piHiQ : ℝ) * (2 / ((angQ : ℝ) * (cQ : ℝ) * (r.sqszl : ℝ)))) *
            (t * (0.66 + (1 / 2) * lu)) :=
          mul_le_mul hfac_le hlog_step hmid_nn (by positivity)
      _ = _ := by ring
  have hpair_le : ∀ q : ℕ, 0 < q → ∀ qHi : ℚ, (q : ℝ) ≤ (qHi : ℝ) * t ^ 4 →
      qHi ≤ 4 * (K * K * b * b * b * b) →
      (t = 1 ∨ qHi = K * K * b * b * b * b ∨ qHi = 4 * (K * K * b * b * b * b)) →
      (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        ((max ((2 / (slowAng d * (r.csl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
              (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (r.csl : ℝ)) +
          max ((2 / (fastAng d * (r.cfl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
              (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (r.cfl : ℝ))) / 2) ≤
      t * (pairQ qHi r : ℝ) := by
    intro q hq0 qHi hqq hqhi hqc
    have hqHi0 : 0 < qHi := by
      have : (0 : ℝ) < (qHi : ℝ) * t ^ 4 := (by exact_mod_cast hq0 : (0 : ℝ) < q).trans_le hqq
      have : (0 : ℝ) < (qHi : ℝ) := pos_of_mul_pos_left this (by positivity)
      exact_mod_cast this
    have hs_p : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        ((2 / (slowAng d * (r.csl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π)))) ≤
        t * (termPrimQ qHi r.asl r.csl r.sqszl : ℝ) := by
      rcases hqc with rfl | h1 | h2
      · rw [one_pow, mul_one] at hqq; rw [one_mul]
        exact termPrim_le_Q hq0 hqq hasl0 hs_lo hcsl0 le_rfl hsqszl0 hsq_sz (hbd_arg qHi r.asl hqHi0 hqhi (Or.inl rfl))
      · exact htp_t q qHi r.asl r.csl (slowAng d) hq0 hqq hqHi0 hqhi (Or.inl h1) (Or.inl rfl) hasl0 hs_lo hcsl0
      · exact htp_t q qHi r.asl r.csl (slowAng d) hq0 hqq hqHi0 hqhi (Or.inr h2) (Or.inl rfl) hasl0 hs_lo hcsl0
    have hf_p : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        ((2 / (fastAng d * (r.cfl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π)))) ≤
        t * (termPrimQ qHi r.afl r.cfl r.sqszl : ℝ) := by
      rcases hqc with rfl | h1 | h2
      · rw [one_pow, mul_one] at hqq; rw [one_mul]
        exact termPrim_le_Q hq0 hqq hafl0 hf_lo hcfl0 le_rfl hsqszl0 hsq_sz (hbd_arg qHi r.afl hqHi0 hqhi (Or.inr rfl))
      · exact htp_t q qHi r.afl r.cfl (fastAng d) hq0 hqq hqHi0 hqhi (Or.inl h1) (Or.inr rfl) hafl0 hf_lo hcfl0
      · exact htp_t q qHi r.afl r.cfl (fastAng d) hq0 hqq hqHi0 hqhi (Or.inr h2) (Or.inr rfl) hafl0 hf_lo hcfl0
    have hs_z0 := termZeta_le_Q hasl0 hs_lo hcsl0 le_rfl hsqszl0 hsq_sz (hbd_z r.asl (Or.inl rfl))
    have hf_z0 := termZeta_le_Q hafl0 hf_lo hcfl0 le_rfl hsqszl0 hsq_sz (hbd_z r.afl (Or.inr rfl))
    have hs_z_nn : 0 ≤ (termZetaQ r.asl r.csl r.sqszl : ℝ) :=
      (mul_nonneg (by positivity) (mid_term_nonneg' (slowAng_pos d) hcsl0)).trans hs_z0
    have hf_z_nn : 0 ≤ (termZetaQ r.afl r.cfl r.sqszl : ℝ) :=
      (mul_nonneg (by positivity) (mid_term_nonneg' (fastAng_pos (hdl0.trans hdl)) hcfl0)).trans hf_z0
    have hs_z : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (r.csl : ℝ)) ≤
        t * (termZetaQ r.asl r.csl r.sqszl : ℝ) :=
      hs_z0.trans (le_mul_of_one_le_left hs_z_nn ht1)
    have hf_z : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (r.cfl : ℝ)) ≤
        t * (termZetaQ r.afl r.cfl r.sqszl : ℝ) :=
      hf_z0.trans (le_mul_of_one_le_left hf_z_nn ht1)
    unfold pairQ; push_cast
    have hs_m : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        max ((2 / (slowAng d * (r.csl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
            (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (r.csl : ℝ)) ≤
        t * max (termPrimQ qHi r.asl r.csl r.sqszl : ℝ) (termZetaQ r.asl r.csl r.sqszl : ℝ) := by
      rw [mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by linarith)]
      exact max_le (hs_p.trans (le_max_left _ _)) (hs_z.trans (le_max_right _ _))
    have hf_m : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        max ((2 / (fastAng d * (r.cfl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
            (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (r.cfl : ℝ)) ≤
        t * max (termPrimQ qHi r.afl r.cfl r.sqszl : ℝ) (termZetaQ r.afl r.cfl r.sqszl : ℝ) := by
      rw [mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by linarith)]
      exact max_le (hf_p.trans (le_max_left _ _)) (hf_z.trans (le_max_right _ _))
    linarith
  have hrowR : ((pairQ q1Q r : ℝ) + 2 * (pairQ (4 * q1Q) r : ℝ)) / 2 * (facQ : ℝ) ≤ 0.145 := by
    have hqR : (((pairQ q1Q r + 2 * pairQ (4 * q1Q) r) / 2 * facQ : ℚ) : ℝ) ≤ ((145 / 1000 : ℚ) : ℝ) := by
      exact_mod_cast of_decide_eq_true hrow
    push_cast at hqR; linarith
  have hq2_le : (q₂ : ℝ) ≤ ((4 * q1Q : ℚ) : ℝ) * t ^ 4 := by
    push_cast
    calc (q₂ : ℝ) ≤ 4 * (q₁ : ℝ) := by exact_mod_cast hrel
      _ ≤ 4 * ((q1Q : ℝ) * t ^ 4) := by linarith
      _ = 4 * (q1Q : ℝ) * t ^ 4 := by ring
  have hsq2 : Real.sqrt q₂ ≤ 2 * Real.sqrt q₁ := by
    calc Real.sqrt q₂ ≤ Real.sqrt (4 * (q₁ : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hrel)
      _ = 2 * Real.sqrt q₁ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have hqc1 : t = 1 ∨ q1Q = K * K * b * b * b * b ∨ q1Q = 4 * (K * K * b * b * b * b) := by
    dsimp only [q1Q]; split_ifs with hz
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (hpair_dl (fun h0 => hz (beq_iff_eq.mpr h0))).2.2
  have hKb_pos : 0 < K * K * b * b * b * b := by
    have h1 : 0 < (K : ℝ) ^ 2 * (Real.log N) ^ 4 := by positivity
    have h2 : (0 : ℝ) < ((K * K * b * b * b * b : ℚ) : ℝ) := pos_of_mul_pos_left (h1.trans_le hq_t) (by positivity)
    exact_mod_cast h2
  have hqc2 : t = 1 ∨ 4 * q1Q = K * K * b * b * b * b ∨ 4 * q1Q = 4 * (K * K * b * b * b * b) := by
    rcases hqc1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (by rw [h]))
    · exact absurd h (by linarith)
  have hB1_le := hpair_le q₁ hq₁ q1Q hq1_le (hq1Q_le.trans (by linarith)) hqc1
  have hB2_le := hpair_le q₂ hq₂ (4 * q1Q) hq2_le (by linarith) hqc2
  have hp_nn : ∀ q : ℕ, 0 ≤ (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      ((max ((2 / (slowAng d * (r.csl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
            (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (r.csl : ℝ)) +
        max ((2 / (fastAng d * (r.cfl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
            (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (r.cfl : ℝ))) / 2) := fun q =>
    mul_nonneg (by positivity)
      (div_nonneg (add_nonneg (le_max_of_le_right (mid_term_nonneg' (slowAng_pos d) hcsl0))
        (le_max_of_le_right (mid_term_nonneg' (fastAng_pos (hdl0.trans hdl)) hcfl0))) (by norm_num))
  have hp1_nn : 0 ≤ t * (pairQ q1Q r : ℝ) := (hp_nn q₁).trans hB1_le
  have hp2_nn : 0 ≤ t * (pairQ (4 * q1Q) r : ℝ) := (hp_nn q₂).trans hB2_le
  have hsum_nn : 0 ≤ ((pairQ q1Q r : ℝ) + 2 * (pairQ (4 * q1Q) r : ℝ)) / 2 := by
    have h1 : 0 ≤ (pairQ q1Q r : ℝ) := nonneg_of_mul_nonneg_right hp1_nn (by linarith)
    have h2 : 0 ≤ (pairQ (4 * q1Q) r : ℝ) := nonneg_of_mul_nonneg_right hp2_nn (by linarith)
    linarith
  refine ⟨(r.csl : ℝ), (r.cfl : ℝ), t * (pairQ q1Q r : ℝ), t * (pairQ (4 * q1Q) r : ℝ),
    hcsl0, hcfl0, hp1_nn, hp2_nn, hcsl, hcfl, hs_hi, hf_hi, ?_, ?_⟩
  · calc (Real.sqrt q₁ * (t * (pairQ q1Q r : ℝ)) + Real.sqrt q₂ * (t * (pairQ (4 * q1Q) r : ℝ))) / 2 * Real.log N / Real.sqrt N
        ≤ (Real.sqrt q₁ * (t * (pairQ q1Q r : ℝ)) + (2 * Real.sqrt q₁) * (t * (pairQ (4 * q1Q) r : ℝ))) / 2 * Real.log N / Real.sqrt N := by gcongr
      _ = ((pairQ q1Q r : ℝ) + 2 * (pairQ (4 * q1Q) r : ℝ)) / 2 * (t * (Real.sqrt q₁ * Real.log N / Real.sqrt N)) := by ring
      _ ≤ ((pairQ q1Q r : ℝ) + 2 * (pairQ (4 * q1Q) r : ℝ)) / 2 * (facQ : ℝ) := mul_le_mul_of_nonneg_left hfac_le hsum_nn
      _ ≤ 0.145 := hrowR
  · intro q; exact ⟨fun h => h ▸ hB1_le, fun h => h ▸ hB2_le⟩

private theorem cutRows_all_ok : ∀ r ∈ cutRows, ∃ br, checkOneCut r br = true := by
  have h := all_cuts_ok
  suffices ∀ (rs : List CutRow) (bs : List (List (ℚ × ℚ) × List (ℚ × ℚ))) (p : ℚ),
      checkAllCuts rs bs p = true → ∀ r ∈ rs, ∃ br, checkOneCut r br = true from
    this cutRows atanBrackets 0 h
  intro rs
  induction rs with
  | nil => intro _ _ _ r hr; simp at hr
  | cons x xs ih =>
    intro bs p hc r hr
    cases bs with
    | nil => simp [checkAllCuts] at hc
    | cons b bs =>
      simp only [checkAllCuts, Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hr with rfl | hm
      · exact ⟨b, hc.1.2⟩
      · exact ih bs x.dh hc.2 r hm

private theorem minor_tail10_params' {d : ℝ} (hd10 : 10 ≤ d) :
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

private def mkB10 (d : ℝ) (q : ℕ) : ℝ :=
  (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
    ((max ((2 / (slowAng d * (cs10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
          (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (cs10Q : ℝ)) +
      max ((2 / (fastAng d * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
          (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (cf10Q : ℝ))) / 2)

private theorem minor_mkB_ge53 {N d : ℝ} {q₁ q : ℕ}
    (hN0 : 0 < N) (hL53 : 53 ≤ Real.log N) (hq₁ : 0 < q₁) (hq0 : 0 < q) (hqle : q ≤ 4 * q₁)
    (hd10 : 10 ≤ d) (hd : d ≤ N / ((100 : ℝ) ^ 2 * (Real.log N) ^ 4 * q₁))
    (hsz_lo : 2 * π * 10 ≤ twistSz d) (hsz_hi : twistSz d ≤ (669 / 100 : ℝ) * d)
    (hinv_s : 1 / slowAng d ≤ twistSz d) (hinv_s4 : 1 / slowAng d + 4 ≤ (669 / 100 : ℝ) * d)
    (hq_d : (q₁ : ℝ) * d ≤ N)
    (hlog_bd : ∀ x : ℝ, 0 < x → x ≤ 5 * N → 0.66 + (1 / 2) * Real.log x ≤ 0.53 * Real.log N)
    (hratio : Real.sqrt (twistSz d) / Real.sqrt d ≤ Real.sqrt (669 / 100)) :
    mkB10 d q / Real.sqrt d ≤ 4 * Real.log N := by
  set L := Real.log N
  have hC_s0 : 0 < (cs10Q : ℝ) := by unfold cs10Q; norm_num
  have hC_f0 : 0 < (cf10Q : ℝ) := by unfold cf10Q; norm_num
  have hsz_pos : 0 < twistSz d := by unfold twistSz; positivity
  have hd_pos : 0 < d := by linarith
  have hq4 : (q : ℝ) ≤ 4 * (q₁ : ℝ) := by exact_mod_cast hqle
  have hpi_gt : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_lt : π < 3.141593 := Real.pi_lt_d6
  have hfa : π / 2 ≤ fastAng d := by unfold fastAng; linarith [Real.arctan_nonneg.mpr (by positivity : 0 ≤ 2 * π * d)]
  have hfa_pos : 0 < fastAng d := by linarith [Real.pi_pos]
  have hfa_inv : 1 / fastAng d ≤ 1 := by rw [div_le_one hfa_pos]; linarith
  have h1 : (q : ℝ) * (1 / slowAng d + 3) / (2 * π) ≤ 5 * N := by
    have hnum : (q : ℝ) * (1 / slowAng d + 3) ≤ 4 * (669 / 100) * N := by
      calc _ ≤ (4 * q₁) * ((669 / 100) * d) := mul_le_mul hq4 (by linarith) (by have := slowAng_pos d; positivity) (by positivity)
        _ = 4 * (669 / 100) * ((q₁ : ℝ) * d) := by ring
        _ ≤ _ := by gcongr
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : (1 / slowAng d + 4) / (2 * π) ≤ 5 * N := by
    have hq1r : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3 : (q : ℝ) * (1 / fastAng d + 3) / (2 * π) ≤ 5 * N := by
    have hq_le : (q : ℝ) ≤ 4 * (N / 10) := by
      have : (q₁ : ℝ) * 10 ≤ N := by nlinarith
      linarith
    have hnum : (q : ℝ) * (1 / fastAng d + 3) ≤ 4 * (N / 10) * 4 :=
      mul_le_mul hq_le (by linarith) (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]; nlinarith [hN0, hpi_gt]
  have h4 : (1 / fastAng d + 4) / (2 * π) ≤ 5 * N := by
    have hq1r : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
    have : (1 : ℝ) ≤ N := by nlinarith
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hs_log := hlog_bd _ (by have := slowAng_pos d; positivity) h1
  have hsz_log := hlog_bd _ (by have := slowAng_pos d; positivity) h2
  have hf_log := hlog_bd _ (by positivity) h3
  have hfz_log := hlog_bd _ (by positivity) h4
  have hsq1 : (7.9 : ℝ) ≤ Real.sqrt (twistSz d) :=
    (Real.le_sqrt (by norm_num) hsz_pos.le).mpr (by linarith)
  have hsqd1 : 1 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) hd_pos.le).mpr (by linarith)
  have hsq2p : Real.sqrt (2 * π) ≤ 2.51 := by linarith [sqrt2pi_le, (by norm_num [sqrt2piHiQ] : (sqrt2piHiQ : ℝ) ≤ 2.51)]
  have hstep_s : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (slowAng d * (cs10Q : ℝ))) / Real.sqrt d ≤ 5 := by
    have hsq : (1 / slowAng d) / Real.sqrt (twistSz d) ≤ Real.sqrt (twistSz d) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hsz_pos), Real.mul_self_sqrt hsz_pos.le]; exact hinv_s
    have hsq669 : Real.sqrt (669 / 100 : ℝ) ≤ 2.59 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    calc _ = Real.sqrt (2 * π) * (2 / (cs10Q : ℝ)) * ((1 / slowAng d) / Real.sqrt (twistSz d) / Real.sqrt d) := by ring
      _ ≤ Real.sqrt (2 * π) * (2 / (cs10Q : ℝ)) * (Real.sqrt (twistSz d) / Real.sqrt d) := by
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (Real.sqrt_nonneg _)) (by positivity)
      _ ≤ 2.51 * (2 / (cs10Q : ℝ)) * 2.59 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsq2p (by positivity)) (hratio.trans hsq669) (by positivity) (by positivity)
      _ ≤ 5 := by norm_num [cs10Q]
  have hstep_f : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (fastAng d * (cf10Q : ℝ))) / Real.sqrt d ≤ 2 := by
    rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (fastAng d * (cf10Q : ℝ))) / Real.sqrt d =
      Real.sqrt (2 * π) * (2 / (fastAng d * (cf10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d)) by ring]
    have hden : (π / 2) * (cf10Q : ℝ) * 7.9 ≤ fastAng d * (cf10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d := by
      calc (π / 2) * (cf10Q : ℝ) * 7.9 = (π / 2) * (cf10Q : ℝ) * 7.9 * 1 := by ring
        _ ≤ fastAng d * (cf10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hfa hC_f0.le) hsq1 (by norm_num) (by positivity))
            hsqd1 (by norm_num) (by positivity)
    calc Real.sqrt (2 * π) * (2 / (fastAng d * (cf10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d))
        ≤ 2.51 * (2 / ((π / 2) * (cf10Q : ℝ) * 7.9)) :=
          mul_le_mul hsq2p (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden) (by positivity) (by norm_num)
      _ ≤ 2 := by
          rw [show (2.51 : ℝ) * (2 / ((π / 2) * (cf10Q : ℝ) * 7.9)) = 5.02 / ((π / 2) * (cf10Q : ℝ) * 7.9) by ring,
            div_le_iff₀ (by positivity)]
          norm_num [cf10Q]; linarith
  have hpi_s : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (π / (cs10Q : ℝ)) / Real.sqrt d ≤ 1 := by
    rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (π / (cs10Q : ℝ)) / Real.sqrt d =
      Real.sqrt (2 * π) * π / ((cs10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d) by ring]
    rw [div_le_one (by positivity)]
    have hden : (cs10Q : ℝ) * 7.9 ≤ (cs10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d := by
      calc (cs10Q : ℝ) * 7.9 = (cs10Q : ℝ) * 7.9 * 1 := by ring
        _ ≤ (cs10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq1 hC_s0.le) hsqd1 (by norm_num) (by positivity)
    have hnum : Real.sqrt (2 * π) * π ≤ 2.51 * 3.141593 :=
      mul_le_mul hsq2p hpi_lt.le Real.pi_pos.le (by norm_num)
    have hcs_v : (cs10Q : ℝ) = 2843 / 1000 := by unfold cs10Q; norm_num
    rw [hcs_v] at hden ⊢; linarith
  have hpi_f : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (π / (cf10Q : ℝ)) / Real.sqrt d ≤ 3 := by
    rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (π / (cf10Q : ℝ)) / Real.sqrt d =
      Real.sqrt (2 * π) * π / ((cf10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d) by ring]
    rw [div_le_iff₀ (by positivity)]
    have hden : (cf10Q : ℝ) * 7.9 ≤ (cf10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d := by
      calc (cf10Q : ℝ) * 7.9 = (cf10Q : ℝ) * 7.9 * 1 := by ring
        _ ≤ (cf10Q : ℝ) * Real.sqrt (twistSz d) * Real.sqrt d :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq1 hC_f0.le) hsqd1 (by norm_num) (by positivity)
    have hnum : Real.sqrt (2 * π) * π ≤ 2.51 * 3.141593 :=
      mul_le_mul hsq2p hpi_lt.le Real.pi_pos.le (by norm_num)
    have hcf_v : (cf10Q : ℝ) = 181 / 500 := by unfold cf10Q; norm_num
    rw [hcf_v] at hden ⊢; linarith
  have hms : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      max ((2 / (slowAng d * (cs10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
          (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (cs10Q : ℝ)) / Real.sqrt d ≤
      5 * (0.53 * L) + 1 := by
    rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        max ((2 / (slowAng d * (cs10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
            (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (cs10Q : ℝ)) / Real.sqrt d =
        max ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
            ((2 / (slowAng d * (cs10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π)))) / Real.sqrt d)
            ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
            (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (cs10Q : ℝ)) / Real.sqrt d) by
          rw [mul_max_of_nonneg _ _ (by positivity), ← max_div_div_right (Real.sqrt_nonneg _)]]
    refine max_le ?_ ?_
    · calc _ = ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (slowAng d * (cs10Q : ℝ))) / Real.sqrt d) *
            (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))) := by ring
        _ ≤ 5 * (0.53 * L) := mul_le_mul hstep_s hs_log (prim_mid_nonneg' hq0 (slowAng_pos d)) (by norm_num)
        _ ≤ _ := by linarith
    · calc _ = ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (slowAng d * (cs10Q : ℝ))) / Real.sqrt d) *
            (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) +
            (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (π / (cs10Q : ℝ)) / Real.sqrt d := by ring
        _ ≤ 5 * (0.53 * L) + 1 := add_le_add (mul_le_mul hstep_s hsz_log (zeta_mid_nonneg' (slowAng_pos d)) (by norm_num)) hpi_s
  have hmf : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      max ((2 / (fastAng d * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
          (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (cf10Q : ℝ)) / Real.sqrt d ≤
      2 * (0.53 * L) + 3 := by
    rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        max ((2 / (fastAng d * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
            (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (cf10Q : ℝ)) / Real.sqrt d =
        max ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
            ((2 / (fastAng d * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π)))) / Real.sqrt d)
            ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
            (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (cf10Q : ℝ)) / Real.sqrt d) by
          rw [mul_max_of_nonneg _ _ (by positivity), ← max_div_div_right (Real.sqrt_nonneg _)]]
    refine max_le ?_ ?_
    · calc _ = ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (fastAng d * (cf10Q : ℝ))) / Real.sqrt d) *
            (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))) := by ring
        _ ≤ 2 * (0.53 * L) := mul_le_mul hstep_f hf_log (prim_mid_nonneg' hq0 hfa_pos) (by norm_num)
        _ ≤ _ := by linarith
    · calc _ = ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (fastAng d * (cf10Q : ℝ))) / Real.sqrt d) *
            (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) +
            (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (π / (cf10Q : ℝ)) / Real.sqrt d := by ring
        _ ≤ 2 * (0.53 * L) + 3 := add_le_add (mul_le_mul hstep_f hfz_log (zeta_mid_nonneg' hfa_pos) (by norm_num)) hpi_f
  have hmk_eq : mkB10 d q / Real.sqrt d =
      ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        max ((2 / (slowAng d * (cs10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
            (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (cs10Q : ℝ)) / Real.sqrt d +
       (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        max ((2 / (fastAng d * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
            (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (cf10Q : ℝ)) / Real.sqrt d) / 2 := by
    unfold mkB10; ring
  rw [hmk_eq]; linarith

private theorem minor_poisson_d_ge_10_ge53 {N : ℝ} (hN0 : 0 < N) (hL53 : 53 ≤ Real.log N)
    {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hrel : q₂ ≤ 4 * q₁)
    {d : ℝ} (hd10 : 10 ≤ d) (hd : d ≤ N / ((100 : ℝ) ^ 2 * (Real.log N) ^ 4 * q₁)) :
    ∃ (C_s C_f B₁ B₄ : ℝ), 0 < C_s ∧ 0 < C_f ∧ 0 ≤ B₁ ∧ 0 ≤ B₄ ∧
      C_s ≤ poisCLo (ash10Q : ℝ) ∧ C_f ≤ poisCLo (31416 / 10000 : ℝ) ∧
      slowAng d ≤ (ash10Q : ℝ) ∧ fastAng d ≤ (31416 / 10000 : ℝ) ∧
      (Real.sqrt q₁ * B₁ + Real.sqrt q₂ * B₄) / 2 * Real.log N / Real.sqrt N ≤ 0.145 ∧
      (∀ q : ℕ, (q = q₁ →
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
  obtain ⟨hC_s, hC_f, hs_le, hf_le⟩ := minor_tail10_params' hd10
  have hC_s0 : 0 < (cs10Q : ℝ) := by unfold cs10Q; norm_num
  have hC_f0 : 0 < (cf10Q : ℝ) := by unfold cf10Q; norm_num
  have hsz_pos : 0 < twistSz d := by unfold twistSz; positivity
  set L := Real.log N
  let mkB := mkB10 d
  have hmk_nn : ∀ q : ℕ, 0 ≤ mkB q := fun q => by
    dsimp only [mkB, mkB10]
    exact mul_nonneg (by positivity)
      (div_nonneg (add_nonneg (le_max_of_le_right (mid_term_nonneg' (slowAng_pos d) hC_s0))
        (le_max_of_le_right (mid_term_nonneg' (fastAng_pos (by linarith : 0 ≤ d)) hC_f0))) (by norm_num))
  refine ⟨(cs10Q : ℝ), (cf10Q : ℝ), mkB q₁, mkB q₂, hC_s0, hC_f0, hmk_nn q₁, hmk_nn q₂, hC_s, hC_f, hs_le, hf_le, ?_, ?_⟩
  · have hsz4 : twistSz d + 4 ≤ (669 / 100 : ℝ) * d := twistSz_add_four_le' hd10
    have hsz_lo : 2 * π * 10 ≤ twistSz d := by
      unfold twistSz; apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      have : (2 * π * 10) ^ 2 ≤ (2 * π * d) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hd10 (by positivity)) 2
      linarith
    have hsz_hi : twistSz d ≤ (669 / 100 : ℝ) * d := by linarith
    have hinv_s : 1 / slowAng d ≤ twistSz d := by
      rw [one_div]; exact (inv_le_comm₀ (slowAng_pos d) hsz_pos).mpr (slowAng_ge_inv_twistSz (by linarith))
    have hinv_s4 : 1 / slowAng d + 4 ≤ (669 / 100 : ℝ) * d := by linarith
    have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
    have hL_pos : 0 < L := by linarith
    have hd_pos : 0 < d := by linarith
    have hq_d : (q₁ : ℝ) * d ≤ N := by
      have h1 := (le_div_iff₀ (by positivity : 0 < (100 : ℝ) ^ 2 * L ^ 4 * q₁)).mp hd
      have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith)
      have h2 : (1 : ℝ) ≤ (100 : ℝ) ^ 2 * L ^ 4 := by nlinarith
      nlinarith
    have hlog_bd : ∀ x : ℝ, 0 < x → x ≤ 5 * N → 0.66 + (1 / 2) * Real.log x ≤ 0.53 * L := by
      intro x hx hxN
      have hl : Real.log x ≤ Real.log 5 + L := by
        calc Real.log x ≤ Real.log (5 * N) := Real.log_le_log hx hxN
          _ = Real.log 5 + L := Real.log_mul (by norm_num) hN0.ne'
      have hl5 : Real.log 5 ≤ 1.61 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        exact exp_ge_pow_taylor 1.61 1 0.61 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hfac : Real.sqrt q₁ * L / Real.sqrt N ≤ 1 / (100 * L * Real.sqrt d) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hN0) (by positivity)]
      have hrad : Real.sqrt q₁ * Real.sqrt d * (100 * L ^ 2) ≤ Real.sqrt N := by
        apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rw [mul_pow, mul_pow, Real.sq_sqrt hq1_pos.le, Real.sq_sqrt hd_pos.le,
          Real.sq_sqrt hN0.le, mul_pow, show (L ^ 2) ^ 2 = L ^ 4 by ring]
        have := (le_div_iff₀ (by positivity : 0 < (100 : ℝ) ^ 2 * L ^ 4 * q₁)).mp hd
        linarith
      linarith
    have hsq2 : Real.sqrt q₂ ≤ 2 * Real.sqrt q₁ := by
      calc Real.sqrt q₂ ≤ Real.sqrt (4 * (q₁ : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hrel)
        _ = 2 * Real.sqrt q₁ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have hratio : Real.sqrt (twistSz d) / Real.sqrt d ≤ Real.sqrt (669 / 100) := by
      rw [← Real.sqrt_div hsz_pos.le]
      exact Real.sqrt_le_sqrt ((div_le_iff₀ hd_pos).mpr hsz_hi)
    have h1 := minor_mkB_ge53 hN0 hL53 hq₁ hq₁ (by omega) hd10 hd hsz_lo hsz_hi hinv_s hinv_s4 hq_d hlog_bd hratio
    have h2 := minor_mkB_ge53 hN0 hL53 hq₁ hq₂ hrel hd10 hd hsz_lo hsz_hi hinv_s hinv_s4 hq_d hlog_bd hratio
    calc (Real.sqrt q₁ * mkB q₁ + Real.sqrt q₂ * mkB q₂) / 2 * L / Real.sqrt N
        ≤ (Real.sqrt q₁ * mkB q₁ + (2 * Real.sqrt q₁) * mkB q₂) / 2 * L / Real.sqrt N := by
          have := hmk_nn q₂; gcongr
      _ = ((mkB q₁ / Real.sqrt d) + 2 * (mkB q₂ / Real.sqrt d)) / 2 * (Real.sqrt q₁ * L / Real.sqrt N) * Real.sqrt d := by
          field_simp [(Real.sqrt_pos.mpr hd_pos).ne']
      _ ≤ (4 * L + 2 * (4 * L)) / 2 * (1 / (100 * L * Real.sqrt d)) * Real.sqrt d := by
          have : 0 ≤ (mkB q₁ / Real.sqrt d) + 2 * (mkB q₂ / Real.sqrt d) := by
            exact add_nonneg (div_nonneg (hmk_nn q₁) (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) (div_nonneg (hmk_nn q₂) (Real.sqrt_nonneg _)))
          gcongr
      _ = 6 / 100 := by field_simp [(Real.sqrt_pos.mpr hd_pos).ne', hL_pos.ne']; ring
      _ ≤ 0.145 := by norm_num
  · intro q; exact ⟨fun h => by rw [h]; exact le_rfl, fun h => by rw [h]; exact le_rfl⟩

private theorem h10_aux_bound (a K ebHi : ℚ) (m₁ m₂ : ℕ)
    (hK0 : 0 < (K : ℝ)) (ha0 : 0 < (a : ℝ)) (heb0 : 0 < (ebHi : ℝ))
    (hm₁ : 4 * (669 / 100 : ℝ) * (ebHi : ℝ) / (2 * (piLoQ : ℝ) * (K : ℝ) ^ 2 * (a : ℝ) ^ 4) ≤ (2.7182818283 : ℝ) ^ m₁)
    (hm₂ : 4 * ((ebHi : ℝ) / ((K : ℝ) ^ 2 * (a : ℝ) ^ 4 * 10)) * (2 / (piLoQ : ℝ) + 3) / (2 * (piLoQ : ℝ)) ≤ (2.7182818283 : ℝ) ^ m₂)
    (hnum : ((2.51 * (2 * 2.59 / (cs10Q : ℝ)) * (0.66 + (1 / 2) * (m₁ : ℝ)) +
      2.51 * (2 / (1.57 * (cf10Q : ℝ) * 7.9)) * (0.66 + (1 / 2) * (m₂ : ℝ)) +
      2.51 * (3.15 / ((cs10Q : ℝ) * 7.9) + 3.15 / ((cf10Q : ℝ) * 7.9))) / 2 / ((K : ℝ) * (a : ℝ)) * (3 / 2)) ≤ 0.145) :
    (Real.sqrt (2 * π) * (2 * Real.sqrt (669 / 100) / (cs10Q : ℝ)) *
        (0.66 + (1 / 2) * Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * (K : ℝ) ^ 2 * (a : ℝ) ^ 4))) +
      Real.sqrt (2 * π) * (2 / ((π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10))) *
        (0.66 + (1 / 2) * Real.log (4 * ((ebHi : ℝ) / ((K : ℝ) ^ 2 * (a : ℝ) ^ 4 * 10)) * (2 / π + 3) / (2 * π))) +
      Real.sqrt (2 * π) * (π / ((cs10Q : ℝ) * Real.sqrt (2 * π * 10)) +
        π / ((cf10Q : ℝ) * Real.sqrt (2 * π * 10)))) / 2 / ((K : ℝ) * (a : ℝ)) * (3 / 2) ≤ 0.145 := by
  have hsq2p : Real.sqrt (2 * π) ≤ 2.51 := by linarith [sqrt2pi_le, (by norm_num [sqrt2piHiQ] : (sqrt2piHiQ : ℝ) ≤ 2.51)]
  have hsq669 : Real.sqrt (669 / 100 : ℝ) ≤ 2.59 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hsq20 : (7.9 : ℝ) ≤ Real.sqrt (2 * π * 10) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_d6])
  have hpiLo_pos : (0 : ℝ) < (piLoQ : ℝ) := by unfold piLoQ; norm_num
  have hcs0 : (0 : ℝ) < (cs10Q : ℝ) := by unfold cs10Q; norm_num
  have hcf0 : (0 : ℝ) < (cf10Q : ℝ) := by unfold cf10Q; norm_num
  have hl1 : Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * (K : ℝ) ^ 2 * (a : ℝ) ^ 4)) ≤ (m₁ : ℝ) := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc _ ≤ 4 * (669 / 100 : ℝ) * (ebHi : ℝ) / (2 * (piLoQ : ℝ) * (K : ℝ) ^ 2 * (a : ℝ) ^ 4) := by
          have := pi_bounds6.1; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      _ ≤ (2.7182818283 : ℝ) ^ m₁ := hm₁
      _ ≤ (Real.exp 1) ^ m₁ := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le m₁
      _ = Real.exp (m₁ : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hl2 : Real.log (4 * ((ebHi : ℝ) / ((K : ℝ) ^ 2 * (a : ℝ) ^ 4 * 10)) * (2 / π + 3) / (2 * π)) ≤ (m₂ : ℝ) := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc _ ≤ 4 * ((ebHi : ℝ) / ((K : ℝ) ^ 2 * (a : ℝ) ^ 4 * 10)) * (2 / (piLoQ : ℝ) + 3) / (2 * (piLoQ : ℝ)) := by
          have hpi1 := pi_bounds6.1
          have hi : 2 / π ≤ 2 / (piLoQ : ℝ) := div_le_div_of_nonneg_left (by norm_num) hpiLo_pos hpi1
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by positivity) (by linarith)
      _ ≤ (2.7182818283 : ℝ) ^ m₂ := hm₂
      _ ≤ (Real.exp 1) ^ m₂ := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le m₂
      _ = Real.exp (m₂ : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have ht1 : Real.sqrt (2 * π) * (2 * Real.sqrt (669 / 100) / (cs10Q : ℝ)) *
      (0.66 + (1 / 2) * Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * (K : ℝ) ^ 2 * (a : ℝ) ^ 4))) ≤
      2.51 * (2 * 2.59 / (cs10Q : ℝ)) * (0.66 + (1 / 2) * (m₁ : ℝ)) := by
    have hfac : Real.sqrt (2 * π) * (2 * Real.sqrt (669 / 100) / (cs10Q : ℝ)) ≤ 2.51 * (2 * 2.59 / (cs10Q : ℝ)) :=
      mul_le_mul hsq2p (div_le_div_of_nonneg_right (by linarith) hcs0.le) (by positivity) (by norm_num)
    by_cases hnn : 0 ≤ 0.66 + (1 / 2) * Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * (K : ℝ) ^ 2 * (a : ℝ) ^ 4))
    · exact mul_le_mul hfac (by linarith) hnn (by positivity)
    · push Not at hnn
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnn.le).trans (by positivity)
  have ht2 : Real.sqrt (2 * π) * (2 / ((π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10))) *
      (0.66 + (1 / 2) * Real.log (4 * ((ebHi : ℝ) / ((K : ℝ) ^ 2 * (a : ℝ) ^ 4 * 10)) * (2 / π + 3) / (2 * π))) ≤
      2.51 * (2 / (1.57 * (cf10Q : ℝ) * 7.9)) * (0.66 + (1 / 2) * (m₂ : ℝ)) := by
    have hfac : Real.sqrt (2 * π) * (2 / ((π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10))) ≤
        2.51 * (2 / (1.57 * (cf10Q : ℝ) * 7.9)) :=
      mul_le_mul hsq2p (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_d6]) hcf0.le) hsq20 (by norm_num) (by positivity)))
        (by positivity) (by norm_num)
    by_cases hnn : 0 ≤ 0.66 + (1 / 2) * Real.log (4 * ((ebHi : ℝ) / ((K : ℝ) ^ 2 * (a : ℝ) ^ 4 * 10)) * (2 / π + 3) / (2 * π))
    · exact mul_le_mul hfac (by linarith) hnn (by positivity)
    · push Not at hnn
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnn.le).trans (by positivity)
  have ht3 : Real.sqrt (2 * π) * (π / ((cs10Q : ℝ) * Real.sqrt (2 * π * 10)) +
      π / ((cf10Q : ℝ) * Real.sqrt (2 * π * 10))) ≤
      2.51 * (3.15 / ((cs10Q : ℝ) * 7.9) + 3.15 / ((cf10Q : ℝ) * 7.9)) :=
    mul_le_mul hsq2p (add_le_add
      (div_le_div₀ (by norm_num) (by linarith [Real.pi_lt_d6]) (by positivity) (mul_le_mul_of_nonneg_left hsq20 hcs0.le))
      (div_le_div₀ (by norm_num) (by linarith [Real.pi_lt_d6]) (by positivity) (mul_le_mul_of_nonneg_left hsq20 hcf0.le)))
      (by positivity) (by norm_num)
  have hsum : _ ≤ _ := add_le_add (add_le_add ht1 ht2) ht3
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hsum (by norm_num)) (by positivity)) (by norm_num)).trans hnum

private theorem band_exp_bounds :
    ((996000000 : ℚ) : ℝ) ≤ Real.exp ((4144 / 100 : ℚ) / 2) ∧ Real.exp (419 / 10 : ℚ) ≤ (1575000000000000000 : ℚ) ∧
    ((1254000000 : ℚ) : ℝ) ≤ Real.exp ((419 / 10 : ℚ) / 2) ∧ Real.exp (426 / 10 : ℚ) ≤ (3170000000000000000 : ℚ) ∧
    ((1780000000 : ℚ) : ℝ) ≤ Real.exp ((426 / 10 : ℚ) / 2) ∧ Real.exp (438 / 10 : ℚ) ≤ (10530000000000000000 : ℚ) ∧
    ((3243000000 : ℚ) : ℝ) ≤ Real.exp ((438 / 10 : ℚ) / 2) ∧ Real.exp (455 / 10 : ℚ) ≤ (57700000000000000000 : ℚ) ∧
    ((7589000000 : ℚ) : ℝ) ≤ Real.exp ((455 / 10 : ℚ) / 2) ∧ Real.exp (485 / 10 : ℚ) ≤ (1158000000000000000000 : ℚ) ∧
    ((34010000000 : ℚ) : ℝ) ≤ Real.exp ((485 / 10 : ℚ) / 2) ∧ Real.exp (53 : ℚ) ≤ (104200000000000000000000 : ℚ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exp_ge_pow_taylor _ 20 0.72 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_le_pow_taylor _ 41 0.9 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_ge_pow_taylor _ 20 0.95 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_le_pow_taylor _ 42 0.6 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_ge_pow_taylor _ 21 0.3 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_le_pow_taylor _ 43 0.8 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_ge_pow_taylor _ 21 0.9 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_le_pow_taylor _ 45 0.5 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_ge_pow_taylor _ 22 0.75 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_le_pow_taylor _ 48 0.5 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_ge_pow_taylor _ 24 0.25 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_le_pow_taylor _ 53 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem minor_band_pair_t {d t : ℝ} {q0Q qHi : ℚ} {r : CutRow} {q : ℕ}
    (hq0Q : q0Q = 100 * 100 * 53 * 53 * 53 * 53)
    (ht1 : 1 ≤ t) (hdl0 : 0 ≤ (r.dl : ℝ)) (hdl : (r.dl : ℝ) ≤ d)
    (hasl0 : 0 < (r.asl : ℝ)) (hafl0 : 0 < (r.afl : ℝ))
    (hcsl0 : 0 < (r.csl : ℝ)) (hcfl0 : 0 < (r.cfl : ℝ))
    (hsqszl0 : 0 < (r.sqszl : ℝ)) (hsq_sz : (r.sqszl : ℝ) ≤ Real.sqrt (twistSz d))
    (hs_lo : (r.asl : ℝ) ≤ slowAng d) (hf_lo : (r.afl : ℝ) ≤ fastAng d)
    (hang_r : (159 / 10000 : ℚ) ≤ r.asl ∧ (159 / 10000 : ℚ) ≤ r.afl)
    (hq0 : 0 < q) (hqq : (q : ℝ) ≤ (qHi : ℝ) * t ^ 4)
    (hqcases : qHi = q0Q ∨ qHi = 4 * q0Q) :
    (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      ((max ((2 / (slowAng d * (r.csl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
            (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (r.csl : ℝ)) +
        max ((2 / (fastAng d * (r.cfl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
            (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (r.cfl : ℝ))) / 2) ≤
    t * (pairQ qHi r : ℝ) := by
  have hside : ∀ (angQ cQ : ℚ) (ang : ℝ), (angQ = r.asl ∨ angQ = r.afl) →
      0 < (angQ : ℝ) → (angQ : ℝ) ≤ ang → 0 < (cQ : ℝ) →
      (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        ((2 / (ang * (cQ : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)))) ≤
      t * (termPrimQ qHi angQ cQ r.sqszl : ℝ) := by
    intro angQ cQ ang hangc hang0 hang_le hc0
    have hpi := pi_bounds6
    have hpiLo_pos : (0 : ℝ) < (piLoQ : ℝ) := by unfold piLoQ; norm_num
    have hsq2pi_pos : (0 : ℝ) < (sqrt2piHiQ : ℝ) := by unfold sqrt2piHiQ; norm_num
    have hang_pos : 0 < ang := hang0.trans_le hang_le
    have hi : 1 / ang ≤ 1 / (angQ : ℝ) := one_div_le_one_div_of_le hang0 hang_le
    have hang_lo : (159 / 10000 : ℝ) ≤ (angQ : ℝ) := by
      rcases hangc with rfl | rfl
      · have hq' := Rat.cast_le (K := ℝ).mpr hang_r.1; push_cast at hq'; exact hq'
      · have hq' := Rat.cast_le (K := ℝ).mpr hang_r.2; push_cast at hq'; exact hq'
    have hqHi_ge : (q0Q : ℝ) ≤ (qHi : ℝ) := by rcases hqcases with rfl | rfl <;> push_cast <;> norm_num [hq0Q]
    have hqHi_le : (qHi : ℝ) ≤ (4 * q0Q : ℝ) := by rcases hqcases with rfl | rfl <;> push_cast <;> norm_num [hq0Q]
    have hqHi_pos : 0 < (qHi : ℝ) := lt_of_lt_of_le (by norm_num [hq0Q]) hqHi_ge
    have h15 : 15 ≤ ((qHi * (1 / angQ + 3) / (2 * piLoQ) : ℚ) : ℝ) := by
      push_cast
      have hnum : (100 * 100 * 53 * 53 * 53 * 53 : ℝ) * 3 ≤ (qHi : ℝ) * (1 / (angQ : ℝ) + 3) :=
        mul_le_mul (by simpa [hq0Q] using hqHi_ge) (by linarith [one_div_pos.mpr hang0]) (by norm_num) hqHi_pos.le
      rw [le_div_iff₀ (by positivity)]
      unfold piLoQ; norm_num at hnum ⊢; linarith
    have hbd1 : ((qHi * (1 / angQ + 3) / (2 * piLoQ) : ℚ) : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 100 := by
      have hi_lo : 1 / (angQ : ℝ) ≤ 1 / (159 / 10000 : ℝ) := one_div_le_one_div_of_le (by norm_num) hang_lo
      push_cast
      have hnum : (qHi : ℝ) * (1 / (angQ : ℝ) + 3) ≤ (4 * (100 * 100 * 53 * 53 * 53 * 53 : ℝ)) * (1 / (159 / 10000 : ℝ) + 3) :=
        mul_le_mul (by simpa [hq0Q] using hqHi_le) (by linarith) (by positivity) (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      unfold piLoQ; norm_num at hnum ⊢; linarith
    set lu : ℝ := (logUpQ (qHi * (1 / angQ + 3) / (2 * piLoQ)) : ℝ)
    have hl1 : Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)) ≤
        Real.log (((qHi * (1 / angQ + 3) / (2 * piLoQ) : ℚ) : ℝ) * t ^ 4) := by
      apply Real.log_le_log (by positivity)
      push_cast
      calc _ ≤ ((qHi : ℝ) * t ^ 4) * (1 / (angQ : ℝ) + 3) / (2 * (piLoQ : ℝ)) :=
            div_le_div₀ (by positivity) (mul_le_mul hqq (by linarith) (by positivity) (by positivity))
              (by positivity) (by linarith [hpi.1])
        _ = _ := by ring
    have hl2 : Real.log ((qHi * (1 / angQ + 3) / (2 * piLoQ) : ℚ) : ℝ) ≤ lu :=
      log_le_logUpQ (by linarith : 0 < ((qHi * (1 / angQ + 3) / (2 * piLoQ) : ℚ) : ℝ)) le_rfl hbd1
    have hsc := scale_log_bound h15 ht1
    have hlog_step : 0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)) ≤
        t * (0.66 + (1 / 2) * lu) :=
      (by linarith : 0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)) ≤
        t * (0.66 + (1 / 2) * Real.log ((qHi * (1 / angQ + 3) / (2 * piLoQ) : ℚ) : ℝ))).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hfac_le : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (ang * (cQ : ℝ))) ≤
        (sqrt2piHiQ : ℝ) * (2 / ((angQ : ℝ) * (cQ : ℝ) * (r.sqszl : ℝ))) := by
      rw [show (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (ang * (cQ : ℝ))) =
        Real.sqrt (2 * π) * (2 / (ang * (cQ : ℝ) * Real.sqrt (twistSz d))) by ring]
      exact mul_le_mul sqrt2pi_le (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_right hang_le hc0.le) hsq_sz hsqszl0.le (by positivity)))
        (by positivity) hsq2pi_pos.le
    have hmid_nn := prim_mid_nonneg' hq0 hang_pos
    unfold termPrimQ; push_cast
    calc _ = ((Real.sqrt (2 * π) / Real.sqrt (twistSz d)) * (2 / (ang * (cQ : ℝ)))) *
            (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π))) := by ring
      _ ≤ ((sqrt2piHiQ : ℝ) * (2 / ((angQ : ℝ) * (cQ : ℝ) * (r.sqszl : ℝ)))) *
            (t * (0.66 + (1 / 2) * lu)) :=
          mul_le_mul hfac_le hlog_step hmid_nn (by positivity)
      _ = _ := by ring
  have hzs : ∀ (angQ cQ : ℚ) (ang : ℝ), (angQ = r.asl ∨ angQ = r.afl) →
      0 < (angQ : ℝ) → (angQ : ℝ) ≤ ang → 0 < (cQ : ℝ) →
      (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
        (((2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π) / (cQ : ℝ)) ≤
      t * (termZetaQ angQ cQ r.sqszl : ℝ) := by
    intro angQ cQ ang hangc hang0 hang_le hc0
    have hang_lo : (159 / 10000 : ℝ) ≤ (angQ : ℝ) := by
      rcases hangc with rfl | rfl
      · have hq' := Rat.cast_le (K := ℝ).mpr hang_r.1; push_cast at hq'; exact hq'
      · have hq' := Rat.cast_le (K := ℝ).mpr hang_r.2; push_cast at hq'; exact hq'
    have hbdz : (((1 / angQ + 4) / (2 * piLoQ) : ℚ) : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 100 := by
      have := one_div_le_one_div_of_le (by norm_num) hang_lo
      push_cast; unfold piLoQ; push_cast
      have : (1 / (angQ : ℝ) + 4) / (2 * (3141592 / 1000000 : ℝ)) ≤ 20 := by
        rw [div_le_iff₀ (by norm_num)]; norm_num at this ⊢; linarith
      linarith [show (20 : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 100 by norm_num]
    have hz0 := termZeta_le_Q hang0 hang_le hc0 le_rfl hsqszl0 hsq_sz hbdz
    have hz_nn : 0 ≤ (termZetaQ angQ cQ r.sqszl : ℝ) :=
      (mul_nonneg (by positivity) (mid_term_nonneg' (hang0.trans_le hang_le) hc0)).trans hz0
    exact hz0.trans (le_mul_of_one_le_left hz_nn ht1)
  unfold pairQ; push_cast
  have hms : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      max ((2 / (slowAng d * (r.csl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
          (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (r.csl : ℝ)) ≤
      t * max (termPrimQ qHi r.asl r.csl r.sqszl : ℝ) (termZetaQ r.asl r.csl r.sqszl : ℝ) := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by linarith)]
    exact max_le ((hside r.asl r.csl (slowAng d) (Or.inl rfl) hasl0 hs_lo hcsl0).trans (le_max_left _ _))
      ((hzs r.asl r.csl (slowAng d) (Or.inl rfl) hasl0 hs_lo hcsl0).trans (le_max_right _ _))
  have hmf : (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
      max ((2 / (fastAng d * (r.cfl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
          (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (r.cfl : ℝ)) ≤
      t * max (termPrimQ qHi r.afl r.cfl r.sqszl : ℝ) (termZetaQ r.afl r.cfl r.sqszl : ℝ) := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by linarith)]
    exact max_le ((hside r.afl r.cfl (fastAng d) (Or.inr rfl) hafl0 hf_lo hcfl0).trans (le_max_left _ _))
      ((hzs r.afl r.cfl (fastAng d) (Or.inr rfl) hafl0 hf_lo hcfl0).trans (le_max_right _ _))
  linarith

/-- Master minor-arc paired Poisson bound for ALL `N ≥ 10^18`, `q₁ ≤ minorOrder1 N`,
    `q₂ ≤ 4 * q₁`, and `0 ≤ d ≤ N / (minorOrder1 N * q₁)`. -/
theorem minor_poisson_bound {N : ℝ} (hN : (10 : ℝ) ^ 18 ≤ N)
    {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hrel : q₂ ≤ 4 * q₁)
    (hord : (q₁ : ℝ) ≤ minorOrder1 N)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ N / (minorOrder1 N * q₁)) :
    ∃ (ash afh C_s C_f B₁ B₄ : ℝ), 0 < C_s ∧ 0 < C_f ∧ 0 ≤ B₁ ∧ 0 ≤ B₄ ∧
      C_s ≤ poisCLo ash ∧ C_f ≤ poisCLo afh ∧
      slowAng d ≤ ash ∧ fastAng d ≤ afh ∧
      (Real.sqrt q₁ * B₁ + Real.sqrt q₂ * B₄) / 2 * Real.log N / Real.sqrt N ≤ 0.145 ∧
      (∀ q : ℕ, (q = q₁ →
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
  have hN0 : 0 < N := by linarith
  have hL41 : (41.44 : ℝ) ≤ Real.log N := by
    have h18 : (41.44 : ℝ) ≤ Real.log ((10 : ℝ) ^ 18) := by
      rw [Real.log_pow]
      have h1 : (41.44 / 18 : ℝ) ≤ Real.log 10 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact exp_le_pow_taylor (41.44 / 18) 2 (41.44 / 18 - 2) 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact h18.trans (Real.log_le_log (by positivity) hN)
  have hband : ∀ (a b K eaLo ebHi : ℚ),
      (a : ℝ) ≤ Real.log N → Real.log N ≤ (b : ℝ) →
      (K : ℝ) = Kof N → 8 ≤ (a : ℝ) → (a : ℝ) ≤ (b : ℝ) → 0 < (K : ℝ) → 0 < (eaLo : ℝ) → 0 < (ebHi : ℝ) →
      (eaLo : ℝ) ≤ Real.exp ((a : ℝ) / 2) → Real.exp (b : ℝ) ≤ (ebHi : ℝ) →
      checkBandCuts a b K eaLo ebHi cutRows = true →
      (Real.sqrt (2 * π) * (2 * Real.sqrt (669 / 100) / (cs10Q : ℝ)) *
          (0.66 + (1 / 2) * Real.log (4 * (669 / 100) * (ebHi : ℝ) / (2 * π * (K : ℝ) ^ 2 * (a : ℝ) ^ 4))) +
        Real.sqrt (2 * π) * (2 / ((π / 2) * (cf10Q : ℝ) * Real.sqrt (2 * π * 10))) *
          (0.66 + (1 / 2) * Real.log (4 * ((ebHi : ℝ) / ((K : ℝ) ^ 2 * (a : ℝ) ^ 4 * 10)) * (2 / π + 3) / (2 * π))) +
        Real.sqrt (2 * π) * (π / ((cs10Q : ℝ) * Real.sqrt (2 * π * 10)) +
          π / ((cf10Q : ℝ) * Real.sqrt (2 * π * 10)))) / 2 / ((K : ℝ) * (a : ℝ)) * (3 / 2) ≤ 0.145 →
      ((4 * (K * K * b * b * b * b) * (1 / (159 / 10000 : ℚ) + 3) / (2 * piLoQ) : ℚ) : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 100 →
      (∀ r ∈ cutRows, (159 / 10000 : ℚ) ≤ r.asl ∧ (159 / 10000 : ℚ) ≤ r.afl) →
      (minorOrder1 N = (K : ℝ) ^ 2 * (Real.log N) ^ 4) →
      ∃ (ash afh C_s C_f B₁ B₄ : ℝ), 0 < C_s ∧ 0 < C_f ∧ 0 ≤ B₁ ∧ 0 ≤ B₄ ∧
        C_s ≤ poisCLo ash ∧ C_f ≤ poisCLo afh ∧ slowAng d ≤ ash ∧ fastAng d ≤ afh ∧
        (Real.sqrt q₁ * B₁ + Real.sqrt q₂ * B₄) / 2 * Real.log N / Real.sqrt N ≤ 0.145 ∧
        (∀ q : ℕ, (q = q₁ →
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
    intro a b K eaLo ebHi haL hLb hK ha8 hab hK0 hea0 heb0 hea heb hchk h10 hbd hmin hmo
    rw [hmo] at hord hd
    by_cases hdlt : d < 10
    · obtain ⟨r, hrm, _, hdl, hdh, _⟩ := checkAllCuts_find_lt all_cuts_ok (by norm_num; exact hd0) hdlt
      have hfac_t : 1 * ((K : ℝ) * (Real.log N) ^ 3 / Real.exp (Real.log N / 2)) ≤ ((K * b * b * b / eaLo : ℚ) : ℝ) := by
        rw [one_mul]; push_cast
        have h1 : (Real.log N) ^ 3 ≤ (b : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hLb 3
        have h2 : (eaLo : ℝ) ≤ Real.exp (Real.log N / 2) := hea.trans (Real.exp_le_exp.mpr (by linarith))
        calc (K : ℝ) * (Real.log N) ^ 3 / Real.exp (Real.log N / 2)
            ≤ (K : ℝ) * (b : ℝ) ^ 3 / (eaLo : ℝ) := div_le_div₀ (mul_nonneg hK0.le (pow_nonneg (by linarith) 3)) (by gcongr) hea0 h2
          _ = _ := by ring
      have hq_t : (K : ℝ) ^ 2 * (Real.log N) ^ 4 ≤ ((K * K * b * b * b * b : ℚ) : ℝ) * (1 : ℝ) ^ 4 := by
        rw [one_pow, mul_one]; push_cast
        have h1 : (Real.log N) ^ 4 ≤ (b : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hLb 4
        nlinarith [sq_nonneg (K : ℝ)]
      obtain ⟨Cs, Cf, B1, B4, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10'⟩ :=
        band_pair_bound (t := 1) cutRows_all_ok hrm hchk hN0 haL le_rfl ha8 hK0 hea0 heb0 hea
          hfac_t hq_t (fun _ => ⟨hLb, heb, rfl⟩) hq₁ hq₂ hrel hord hdl hdh hd
          (fun q ang hq0 hqhi hang => by
            have hmin_r := hmin r hrm
            have hq_le : (q : ℝ) ≤ ((4 * (K * K * b * b * b * b) : ℚ) : ℝ) := by exact_mod_cast hqhi
            have hang_lo : (159 / 10000 : ℝ) ≤ (ang : ℝ) := by
              rcases hang with rfl | rfl
              · have hq' := Rat.cast_le (K := ℝ).mpr hmin_r.1; push_cast at hq'; exact hq'
              · have hq' := Rat.cast_le (K := ℝ).mpr hmin_r.2; push_cast at hq'; exact hq'
            have hi : 1 / (ang : ℝ) ≤ 1 / (159 / 10000 : ℝ) := one_div_le_one_div_of_le (by norm_num) hang_lo
            have hpiLo_pos : (0 : ℝ) < (piLoQ : ℝ) := by unfold piLoQ; norm_num
            have hnum_le : (q : ℝ) * (1 / (ang : ℝ) + 3) ≤ ((4 * (K * K * b * b * b * b) : ℚ) : ℝ) * (1 / (159 / 10000 : ℝ) + 3) :=
              mul_le_mul hq_le (by linarith) (by linarith [one_div_pos.mpr (by linarith : (0 : ℝ) < (ang : ℝ))]) (by linarith [show (0 : ℝ) < (q : ℝ) by exact_mod_cast hq0])
            have : ((q * (1 / ang + 3) / (2 * piLoQ) : ℚ) : ℝ) ≤
                ((4 * (K * K * b * b * b * b) * (1 / (159 / 10000 : ℚ) + 3) / (2 * piLoQ) : ℚ) : ℝ) := by
              push_cast
              exact div_le_div_of_nonneg_right hnum_le (by linarith)
            exact this.trans hbd)
          (fun ang hang => by
            have hmin_r := hmin r hrm
            have hang_lo : (159 / 10000 : ℝ) ≤ (ang : ℝ) := by
              rcases hang with rfl | rfl
              · have hq' := Rat.cast_le (K := ℝ).mpr hmin_r.1; push_cast at hq'; exact hq'
              · have hq' := Rat.cast_le (K := ℝ).mpr hmin_r.2; push_cast at hq'; exact hq'
            have hi : 1 / (ang : ℝ) ≤ 1 / (159 / 10000 : ℝ) := one_div_le_one_div_of_le (by norm_num) hang_lo
            push_cast; unfold piLoQ; push_cast
            have : (1 / (ang : ℝ) + 4) / (2 * (3141592 / 1000000 : ℝ)) ≤ 20 := by
              rw [div_le_iff₀ (by norm_num)]; norm_num at hi ⊢; linarith
            linarith [show (20 : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 100 by norm_num])
          (fun _ _ _ _ hlt => absurd hlt (lt_irrefl 1))
      exact ⟨(r.ash : ℝ), (r.afh : ℝ), Cs, Cf, B1, B4, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10'⟩
    · obtain ⟨B1, B4, hB1, hB4, _, hsum, Cs, Cf, hCs0, hCf0, hCs, hCf, hsal, hfal, hpt⟩ :=
        minor_poisson_bound_d_ge_10 hN0 (by linarith) haL hLb hK hK0 hea heb hq₁ hq₂ hrel hord (le_of_not_gt hdlt) hd h10
      exact ⟨(ash10Q : ℝ), (31416 / 10000 : ℝ), Cs, Cf, B1, B4, hCs0, hCf0, hB1, hB4, hCs, hCf, hsal, hfal, hsum, hpt⟩
  have hmin_ang : ∀ r ∈ cutRows, (159 / 10000 : ℚ) ≤ r.asl ∧ (159 / 10000 : ℚ) ≤ r.afl := by decide +kernel
  have h10_aux := h10_aux_bound
  obtain ⟨he0l, he0h, he1l, he1h, he2l, he2h, he3l, he3h, he4l, he4h, he5l, he5h⟩ := band_exp_bounds
  have hb0 := fun (hL : Real.log N < 41.9) =>
    hband (4144/100) (419/10) 15 996000000 1575000000000000000
      (by push_cast; linarith) (by push_cast; linarith)
      (by unfold Kof; rw [ite_eq_left hL]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      he0l he0h
      band0_ok (by exact h10_aux _ _ _ 24 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num [piLoQ]) (by norm_num [piLoQ]) (by norm_num [cs10Q, cf10Q]))
      (by norm_num [piLoQ]) hmin_ang (by unfold minorOrder1 Kof; rw [ite_eq_left hL]; norm_num)
  by_cases h0 : Real.log N < 41.9
  · exact hb0 h0
  by_cases h1 : Real.log N < 42.6
  · exact hband (419/10) (426/10) 16 1254000000 3170000000000000000
      (by push_cast; linarith) (by push_cast; linarith)
      (by unfold Kof; rw [ite_eq_right h0, ite_eq_left h1]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      he1l he1h
      band1_ok (by exact h10_aux _ _ _ 24 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num [piLoQ]) (by norm_num [piLoQ]) (by norm_num [cs10Q, cf10Q]))
      (by norm_num [piLoQ]) hmin_ang (by unfold minorOrder1 Kof; rw [ite_eq_right h0, ite_eq_left h1]; norm_num)
  by_cases h2 : Real.log N < 43.8
  · exact hband (426/10) (438/10) 18 1780000000 10530000000000000000
      (by push_cast; linarith) (by push_cast; linarith)
      (by unfold Kof; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      he2l he2h
      band2_ok (by exact h10_aux _ _ _ 25 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num [piLoQ]) (by norm_num [piLoQ]) (by norm_num [cs10Q, cf10Q]))
      (by norm_num [piLoQ]) hmin_ang (by unfold minorOrder1 Kof; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]; norm_num)
  by_cases h3 : Real.log N < 45.5
  · exact hband (438/10) (455/10) 22 3243000000 57700000000000000000
      (by push_cast; linarith) (by push_cast; linarith)
      (by unfold Kof; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      he3l he3h
      band3_ok (by exact h10_aux _ _ _ 26 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num [piLoQ]) (by norm_num [piLoQ]) (by norm_num [cs10Q, cf10Q]))
      (by norm_num [piLoQ]) hmin_ang (by unfold minorOrder1 Kof; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; norm_num)
  by_cases h4 : Real.log N < 48.5
  · exact hband (455/10) (485/10) 30 7589000000 1158000000000000000000
      (by push_cast; linarith) (by push_cast; linarith)
      (by unfold Kof; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      he4l he4h
      band4_ok (by exact h10_aux _ _ _ 28 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num [piLoQ]) (by norm_num [piLoQ]) (by norm_num [cs10Q, cf10Q]))
      (by norm_num [piLoQ]) hmin_ang (by unfold minorOrder1 Kof; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]; norm_num)
  by_cases h5 : Real.log N < 53.0
  · exact hband (485/10) 53 45 34010000000 104200000000000000000000
      (by push_cast; linarith) (by push_cast; linarith)
      (by unfold Kof; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      he5l he5h
      band5_ok (by exact h10_aux _ _ _ 32 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num [piLoQ]) (by norm_num [piLoQ]) (by norm_num [cs10Q, cf10Q]))
      (by norm_num [piLoQ]) hmin_ang (by unfold minorOrder1 Kof; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]; norm_num)
  · have hL53 : 53 ≤ Real.log N := by linarith [not_lt.mp h5]
    have hmo : minorOrder1 N = (100 : ℝ) ^ 2 * (Real.log N) ^ 4 := by
      unfold minorOrder1 Kof; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
    rw [hmo] at hord hd
    by_cases hdlt : d < 10
    · obtain ⟨r, hrm, _, hdl, hdh, _⟩ := checkAllCuts_find_lt all_cuts_ok (by norm_num; exact hd0) hdlt
      obtain ⟨br, hbr⟩ := cutRows_all_ok r hrm
      obtain ⟨hdl0, _, hasl0, _, hafl0, _, hcsl0, hcsl, hcfl0, hcfl, hszl0, hszl, hsqszl0, hsqszl, _, _, hang⟩ :=
        checkOneCut_sound hbr
      obtain ⟨hs_lo, hs_hi, hf_lo, hf_hi⟩ := hang d hdl hdh
      set t : ℝ := Real.log N / 53
      have ht1 : 1 ≤ t := (one_le_div (by norm_num)).mpr hL53
      have hea53 : (322700000000 : ℝ) ≤ Real.exp ((53 : ℝ) / 2) :=
        exp_ge_pow_taylor _ 26 0.5 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hfac_t : t * (Real.sqrt q₁ * Real.log N / Real.sqrt N) ≤
          (((100 * 53 * 53 * 53 : ℚ) / 322700000000 : ℚ) : ℝ) := by
        have hsqq : Real.sqrt q₁ ≤ (100 : ℝ) * (Real.log N) ^ 2 := by
          apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
          rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, show ((Real.log N) ^ 2) ^ 2 = (Real.log N) ^ 4 by ring]; exact hord
        have hsqrtN : Real.sqrt N = Real.exp (Real.log N / 2) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0]; congr 1; ring
        have h1 := exp_scale_bound (by norm_num : (8 : ℝ) ≤ 53) hL53
        rw [hsqrtN]; push_cast
        calc t * (Real.sqrt q₁ * Real.log N / Real.exp (Real.log N / 2))
            ≤ t * (100 * (Real.log N) ^ 2 * Real.log N / Real.exp (Real.log N / 2)) := by gcongr
          _ = 100 * (t * ((Real.log N) ^ 3 / Real.exp (Real.log N / 2))) := by ring
          _ ≤ 100 * (53 ^ 3 / Real.exp (53 / 2)) := by gcongr
          _ ≤ 100 * (53 ^ 3 / 322700000000) := by gcongr
          _ = _ := by ring
      set q0Q : ℚ := 100 * 100 * 53 * 53 * 53 * 53
      have hq1_le : (q₁ : ℝ) ≤ (q0Q : ℝ) * t ^ 4 := by
        have hrew : (q0Q : ℝ) * t ^ 4 = (100 : ℝ) ^ 2 * (Real.log N) ^ 4 := by
          dsimp only [q0Q, t]; push_cast; ring
        linarith
      have hq2_le : (q₂ : ℝ) ≤ ((4 * q0Q : ℚ) : ℝ) * t ^ 4 := by
        push_cast
        calc (q₂ : ℝ) ≤ 4 * (q₁ : ℝ) := by exact_mod_cast hrel
          _ ≤ 4 * ((q0Q : ℝ) * t ^ 4) := by linarith
          _ = 4 * (q0Q : ℝ) * t ^ 4 := by ring
      have hsq_sz : (r.sqszl : ℝ) ≤ Real.sqrt (twistSz d) :=
        hsqszl.trans (Real.sqrt_le_sqrt (hszl.trans (twistSz_mono hdl0 hdl)))
      have hrow6 : ((pairQ q0Q r : ℝ) + 2 * (pairQ (4 * q0Q) r : ℝ)) / 2 *
          (((100 * 53 * 53 * 53 : ℚ) / 322700000000 : ℚ) : ℝ) ≤ 0.145 := by
        have hq0 : (pairQ q0Q r + 2 * pairQ (4 * q0Q) r) / 2 * ((100 * 53 * 53 * 53 : ℚ) / 322700000000) ≤ 145 / 1000 := by
          have hb6 := of_decide_eq_true (List.all_eq_true.mp band6_all_ok r hrm)
          simpa [q0Q] using hb6
        have hqR := Rat.cast_le (K := ℝ).mpr hq0
        push_cast at hqR ⊢; linarith
      have hB1 := minor_band_pair_t rfl ht1 hdl0 hdl hasl0 hafl0 hcsl0 hcfl0 hsqszl0 hsq_sz hs_lo hf_lo (hmin_ang r hrm) hq₁ hq1_le (Or.inl rfl)
      have hB2 := minor_band_pair_t rfl ht1 hdl0 hdl hasl0 hafl0 hcsl0 hcfl0 hsqszl0 hsq_sz hs_lo hf_lo (hmin_ang r hrm) hq₂ hq2_le (Or.inr rfl)
      have hp_nn : ∀ q : ℕ, 0 ≤ (Real.sqrt (2 * π) / Real.sqrt (twistSz d)) *
          ((max ((2 / (slowAng d * (r.csl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng d + 3) / (2 * π))))
                (((2 / slowAng d) * (0.66 + (1 / 2) * Real.log ((1 / slowAng d + 4) / (2 * π))) + π) / (r.csl : ℝ)) +
            max ((2 / (fastAng d * (r.cfl : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng d + 3) / (2 * π))))
                (((2 / fastAng d) * (0.66 + (1 / 2) * Real.log ((1 / fastAng d + 4) / (2 * π))) + π) / (r.cfl : ℝ))) / 2) := fun q =>
        mul_nonneg (by positivity)
          (div_nonneg (add_nonneg (le_max_of_le_right (mid_term_nonneg' (slowAng_pos d) hcsl0))
            (le_max_of_le_right (mid_term_nonneg' (fastAng_pos (hdl0.trans hdl)) hcfl0))) (by norm_num))
      have hp1_nn : 0 ≤ t * (pairQ q0Q r : ℝ) := (hp_nn q₁).trans hB1
      have hp2_nn : 0 ≤ t * (pairQ (4 * q0Q) r : ℝ) := (hp_nn q₂).trans hB2
      have hsum_nn : 0 ≤ ((pairQ q0Q r : ℝ) + 2 * (pairQ (4 * q0Q) r : ℝ)) / 2 := by
        have h1 : 0 ≤ (pairQ q0Q r : ℝ) := nonneg_of_mul_nonneg_right hp1_nn (by linarith)
        have h2 : 0 ≤ (pairQ (4 * q0Q) r : ℝ) := nonneg_of_mul_nonneg_right hp2_nn (by linarith)
        exact div_nonneg (add_nonneg h1 (mul_nonneg (by norm_num) h2)) (by norm_num)
      have hsq2 : Real.sqrt q₂ ≤ 2 * Real.sqrt q₁ := by
        calc Real.sqrt q₂ ≤ Real.sqrt (4 * (q₁ : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hrel)
          _ = 2 * Real.sqrt q₁ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      refine ⟨(r.ash : ℝ), (r.afh : ℝ), (r.csl : ℝ), (r.cfl : ℝ), t * (pairQ q0Q r : ℝ), t * (pairQ (4 * q0Q) r : ℝ),
        hcsl0, hcfl0, hp1_nn, hp2_nn, hcsl, hcfl, hs_hi, hf_hi, ?_, ?_⟩
      · calc (Real.sqrt q₁ * (t * (pairQ q0Q r : ℝ)) + Real.sqrt q₂ * (t * (pairQ (4 * q0Q) r : ℝ))) / 2 * Real.log N / Real.sqrt N
            ≤ (Real.sqrt q₁ * (t * (pairQ q0Q r : ℝ)) + (2 * Real.sqrt q₁) * (t * (pairQ (4 * q0Q) r : ℝ))) / 2 * Real.log N / Real.sqrt N := by gcongr
          _ = ((pairQ q0Q r : ℝ) + 2 * (pairQ (4 * q0Q) r : ℝ)) / 2 * (t * (Real.sqrt q₁ * Real.log N / Real.sqrt N)) := by ring
          _ ≤ ((pairQ q0Q r : ℝ) + 2 * (pairQ (4 * q0Q) r : ℝ)) / 2 * (((100 * 53 * 53 * 53 : ℚ) / 322700000000 : ℚ) : ℝ) :=
              mul_le_mul_of_nonneg_left hfac_t hsum_nn
          _ ≤ 0.145 := hrow6
      · intro q; exact ⟨fun h => h ▸ hB1, fun h => h ▸ hB2⟩
    · obtain ⟨Cs, Cf, B1, B4, h1, h2, h3, h4, h5', h6, h7, h8, h9, h10'⟩ :=
        minor_poisson_d_ge_10_ge53 hN0 hL53 hq₁ hq₂ hrel (le_of_not_gt hdlt) hd
      exact ⟨(ash10Q : ℝ), (31416 / 10000 : ℝ), Cs, Cf, B1, B4, h1, h2, h3, h4, h5', h6, h7, h8, h9, h10'⟩

/-- Elementary `d = 0` Poisson pair bound for ALL `q ≥ 1` (used on major arcs). -/
theorem major_pair_bound_zero {q : ℕ} (hq : 0 < q) :
    ∃ (angHi : ℝ), π / 2 ≤ angHi ∧ (163 / 250 : ℝ) ≤ poisCLo angHi ∧
      Real.sqrt (2 * π) *
        max ((2 / ((π / 2) * (163 / 250))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / (π / 2) + 3) / (2 * π))))
            (((2 / (π / 2)) * (0.66 + (1 / 2) * Real.log ((1 / (π / 2) + 4) / (2 * π))) + π) / (163 / 250)) ≤
      3.0 * Real.log (q : ℝ) + 16.0 := by
  have hcut0 : ∃ r0 br0, cutRows.head? = some r0 ∧ r0.ash = 3927 / 2500 ∧ r0.csl = 163 / 250 ∧ checkOneCut r0 br0 = true := by
    have h := all_cuts_ok
    unfold cutRows atanBrackets checkAllCuts at h
    simp only [Bool.and_eq_true] at h
    exact ⟨⟨0, (3 / 100), (3461 / 2500), (3927 / 2500), (15707 / 10000), (4393 / 2500), (163 / 250), (149 / 250), 1, 1, 0⟩, _, rfl, rfl, rfl, h.1.2⟩
  obtain ⟨r0, br0, _, hash0, hcsl0, hcut0⟩ := hcut0
  have hchk := checkOneCut_sound hcut0
  have hangHi : π / 2 ≤ (3927 / 2500 : ℝ) := by linarith [Real.pi_lt_d6]
  have hc0 : (163 / 250 : ℝ) ≤ poisCLo (3927 / 2500 : ℝ) := by
    have h := hchk.2.2.2.2.2.2.2.1
    rw [hash0, hcsl0] at h; push_cast at h; exact h
  refine ⟨3927 / 2500, hangHi, hc0, ?_⟩
  have hpi := pi_bounds6
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsq2p : Real.sqrt (2 * π) ≤ 2.51 := by linarith [sqrt2pi_le, (by norm_num [sqrt2piHiQ] : (sqrt2piHiQ : ℝ) ≤ 2.51)]
  rw [mul_max_of_nonneg _ _ (by positivity)]
  refine max_le ?_ ?_
  · have hlogq : Real.log ((q : ℝ) * (1 / (π / 2) + 3) / (2 * π)) ≤ Real.log (q : ℝ) := by
      apply Real.log_le_log (by positivity)
      have : (1 / (π / 2) + 3) / (2 * π) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : 1 / (π / 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_d6]
        linarith [Real.pi_gt_d6]
      calc (q : ℝ) * (1 / (π / 2) + 3) / (2 * π) = (q : ℝ) * ((1 / (π / 2) + 3) / (2 * π)) := by ring
        _ ≤ (q : ℝ) * 1 := mul_le_mul_of_nonneg_left this (by linarith)
        _ = (q : ℝ) := mul_one _
    have hlognn : 0 ≤ 0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / (π / 2) + 3) / (2 * π)) := by
      have hlo : (1 / 2 : ℝ) ≤ (q : ℝ) * (1 / (π / 2) + 3) / (2 * π) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hpos : (0.5 : ℝ) ≤ 1 / (π / 2) := by
          rw [le_div_iff₀ (by linarith [Real.pi_pos] : 0 < π / 2)]; linarith [Real.pi_lt_four]
        nlinarith [Real.pi_lt_d6, hq1, hpos]
      have : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      linarith [Real.log_two_lt_d9, Real.log_le_log (by norm_num) hlo]
    have hfac : Real.sqrt (2 * π) * (2 / ((π / 2) * (163 / 250 : ℝ))) ≤ 5.0 := by
      rw [show Real.sqrt (2 * π) * (2 / ((π / 2) * (163 / 250 : ℝ))) =
        Real.sqrt (2 * π) * 2 / ((π / 2) * (163 / 250 : ℝ)) by ring, div_le_iff₀ (by positivity)]
      linarith [Real.pi_gt_d6]
    calc _ = (Real.sqrt (2 * π) * (2 / ((π / 2) * (163 / 250 : ℝ)))) *
            (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / (π / 2) + 3) / (2 * π))) := by ring
      _ ≤ 5.0 * (0.66 + (1 / 2) * Real.log (q : ℝ)) := mul_le_mul hfac (by linarith) hlognn (by norm_num)
      _ ≤ 3.0 * Real.log (q : ℝ) + 16.0 := by linarith [Real.log_nonneg hq1]
  · have hlogz : Real.log ((1 / (π / 2) + 4) / (2 * π)) ≤ 0 := by
      apply Real.log_nonpos (by positivity)
      rw [div_le_one (by positivity)]
      have : 1 / (π / 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_d6]
      linarith [Real.pi_gt_d6]
    have : Real.sqrt (2 * π) * (((2 / (π / 2)) * (0.66 + (1 / 2) * Real.log ((1 / (π / 2) + 4) / (2 * π))) + π) / (163 / 250 : ℝ)) ≤ 16.0 := by
      have h1 : (2 / (π / 2)) * (0.66 + (1 / 2) * Real.log ((1 / (π / 2) + 4) / (2 * π))) + π ≤ (4 / π) * 0.66 + π := by
        have : 2 / (π / 2) = 4 / π := by ring
        rw [this]
        have h4pi : 0 ≤ 4 / π := by positivity
        nlinarith [Real.pi_pos, h4pi]
      have h2 : (4 / π) * 0.66 + π ≤ 4.0 := by
        have : 4 / π ≤ 4 / 3.14 := by gcongr; linarith [Real.pi_gt_d6]
        linarith [Real.pi_lt_d6]
      have hnum_nn : 0 ≤ (2 / (π / 2)) * (0.66 + (1 / 2) * Real.log ((1 / (π / 2) + 4) / (2 * π))) + π := by
        have hlo : (1 / 2 : ℝ) ≤ (1 / (π / 2) + 4) / (2 * π) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith [Real.pi_lt_four, one_div_pos.mpr (by linarith [Real.pi_pos] : 0 < π / 2)]
        have : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        nlinarith [Real.pi_pos, Real.log_two_lt_d9, Real.log_le_log (by norm_num) hlo, show (0 : ℝ) ≤ 2 / (π / 2) by positivity]
      have hdiv_le : ((2 / (π / 2)) * (0.66 + (1 / 2) * Real.log ((1 / (π / 2) + 4) / (2 * π))) + π) / (163 / 250 : ℝ) ≤ 4.0 / (163 / 250 : ℝ) :=
        div_le_div_of_nonneg_right (h1.trans h2) (by norm_num)
      calc _ ≤ 2.51 * (4.0 / (163 / 250 : ℝ)) :=
            mul_le_mul hsq2p hdiv_le (div_nonneg hnum_nn (by norm_num)) (by norm_num)
        _ ≤ 16.0 := by norm_num
    linarith [Real.log_nonneg hq1]

/-- Exposed rational lower bound `cf10Q = 181/500 ≤ poisCLo (31416/10000)`. -/
theorem cf10_le_poisCLo : (cf10Q : ℝ) ≤ poisCLo (31416 / 10000 : ℝ) := by
  have h1 := checkAtanPairs_sound (by norm_num) (by norm_num) tail10_ok.2.2 expFloors_sound
  rw [Rat.cast_zero, zero_add, poisCLo_eq_expFloors] at h1
  push_cast at h1; exact h1

end A002145Poisson

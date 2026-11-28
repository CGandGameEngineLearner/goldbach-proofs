import Mathlib
import Conjectures.Goldbach.UnconditionalMinorFiveSixths

theorem Conjectures.Cuts.Task4251c7d2ab587801b0b6fa1b : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I); ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 x6 x7 : ℕ), x4 ≤ x5 → (2 : ℕ) ≤ x5 → Nat.Prime x6 → x6 ^ (2 : ℕ) ≤ x5 → x5 ≤ (4 : ℕ) * x6 ^ (2 : ℕ) → x7 < x6 → x7.Coprime x6 → ∀ (x15 : ℝ), |x15 - ↑x7 / ↑x6| ≤ (1 : ℝ) / ↑x6 ^ (2 : ℕ) → ‖x1 x5 x15‖ ≤ ↑x5 ^ ((4 / 5 : ℝ) + x2)) := by
  intro S δ hδ
  have ht : Filter.Tendsto (fun m : ℕ => (m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) hδ).comp_tendsto ht).bound
    (by norm_num : (0 : ℝ) < 1 / 100000)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hsmall.and OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound)
  refine ⟨M + 2, ?_⟩
  intro n q a hn hn2 hprime hqn hnq ha hcop θ happ
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨hlog, hv⟩ := hM m (by omega)
    have hm : 0 < m := by omega
    have hq := hprime.two_le
    have hqm : q ≤ m := by
      have hprod := Nat.mul_le_mul_left q hq
      rw [pow_two] at hqn
      omega
    have hvq := hv θ (a : ℤ) q hprime.pos hcop.isCoprime (by simpa using happ) hqm
    let X : ℝ := (m.succ : ℕ)
    let y : ℝ := q
    have hX : 0 < X := by dsimp [X]; positivity
    have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast (show 1 ≤ m.succ by omega)
    have hy : 0 < y := Nat.cast_pos.mpr hprime.pos
    have hmX : (m : ℝ) ≤ X := by dsimp [X]; exact_mod_cast Nat.le_succ m
    have hlo : y ^ 2 ≤ X := by dsimp [y,X]; exact_mod_cast hqn
    have hhi : X ≤ 4 * y ^ 2 := by dsimp [y,X]; exact_mod_cast hnq
    have hlift : Real.sqrt X ≤ 2 * y := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith only [hhi]⟩
    have hquarter : (X ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt X := by
      rw [← Real.rpow_mul_natCast hX.le, Real.sqrt_eq_rpow]
      norm_num
    have hden : X ^ (1 / 4 : ℝ) / 2 ≤ Real.sqrt y := by
      apply (Real.le_sqrt (by positivity) hy.le).mpr
      rw [div_pow, hquarter]
      nlinarith only [hlift, hy.le]
    have hid : X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = X := by
      rw [← Real.rpow_add hX]; norm_num
    have hleft : X / Real.sqrt y ≤ 2 * X ^ (3 / 4 : ℝ) := by
      apply (div_le_iff₀ (Real.sqrt_pos.mpr hy)).mpr
      calc
        X = X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := hid.symm
        _ ≤ X ^ (3 / 4 : ℝ) * (2 * Real.sqrt y) :=
          mul_le_mul_of_nonneg_left (by linarith only [hden]) (Real.rpow_nonneg hX.le _)
        _ = _ := by ring
    have hyroot : y ≤ Real.sqrt X := (Real.le_sqrt hy.le hX.le).mpr hlo
    have hsq : (X ^ (3 / 4 : ℝ)) ^ 2 = X * Real.sqrt X := by
      rw [← Real.rpow_mul_natCast hX.le]
      rw [show (3 / 4 : ℝ) * (2 : ℕ) = 1 + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add hX, Real.rpow_one, Real.sqrt_eq_rpow]
    have hright : Real.sqrt (X*y) ≤ X ^ (3 / 4 : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [hsq]
      exact mul_le_mul_of_nonneg_left hyroot hX.le
    have hexp := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (3/4:ℝ) ≤ 4/5)
    have henv : OAI.Problem337.Vaughan.approximationEnvelope m q ≤ 4 * X ^ (4/5:ℝ) := by
      change (m:ℝ) / Real.sqrt y + (m:ℝ) ^ (4/5:ℝ) + Real.sqrt ((m:ℝ)*y) ≤ _
      have h1 := (div_le_div_of_nonneg_right hmX (Real.sqrt_nonneg y)).trans hleft
      have h2 := Real.rpow_le_rpow (Nat.cast_nonneg m) hmX (by norm_num : (0:ℝ) ≤ 4/5)
      have h3 := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmX hy.le)).trans hright
      linarith only [h1, h2, h3, hexp]
    have hlogs : (Real.log (m:ℝ))^4 ≤ (1/100000:ℝ) * X^δ := by
      change ‖(Real.log (m:ℝ))^(4:ℝ)‖ ≤ (1/100000:ℝ)*‖(m:ℝ)^δ‖ at hlog
      simp only [Real.norm_eq_abs, Real.rpow_ofNat,
        abs_of_nonneg (show 0 ≤ Real.log (m:ℝ) ^ 4 by positivity),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) δ)] at hlog
      exact hlog.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg m) hmX hδ.le) (by norm_num))
    have hsum : S m.succ θ = OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 m)
        (fun k => OAI.Problem337.VaughanBilinear.phase (θ*k)) ArithmeticFunction.vonMangoldt := by
      dsimp [S, OAI.Problem337.Vaughan.weightedSum, OAI.Problem337.VaughanBilinear.phase]
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le m)]
      simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add,
        Real.fourierChar_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [show 2 * Real.pi * (k:ℝ) * θ = 2 * Real.pi * (θ*k) by ring]
    rw [hsum]
    apply hvq.trans
    change 16200 * (Real.log (m:ℝ))^4 * _ ≤ X^((4/5:ℝ) + δ)
    rw [Real.rpow_add hX]
    calc
      _ ≤ 16200 * (Real.log (m:ℝ))^4 * (4 * X^(4/5:ℝ)) :=
        mul_le_mul_of_nonneg_left henv (by positivity)
      _ ≤ 16200 * ((1/100000:ℝ)*X^δ) * (4 * X^(4/5:ℝ)) := by gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg (Real.rpow_nonneg hX.le (4/5:ℝ))
                                              (Real.rpow_nonneg hX.le δ)]

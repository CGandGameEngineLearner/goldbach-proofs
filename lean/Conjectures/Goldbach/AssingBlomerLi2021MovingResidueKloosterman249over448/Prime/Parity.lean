import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiBoxAssembly
-- SPDX-License-Identifier: Apache-2.0

/-! ### MovingBV -/

/- Adapted from BfiUncondBv in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset Filter ArithmeticFunction OAI.LargePrimeGaps
open scoped BigOperators Classical

noncomputable section

private theorem card_filter_mod_eq_le (X q c : ℕ) (_hq : 1 ≤ q) :
    ((Finset.Ioc 0 X).filter (fun n => n % q = c)).card ≤ X / q + 1 := by
  have hsub : (Finset.Ioc 0 X).filter (fun n => n % q = c) ⊆
      (Finset.range (X / q + 1)).image (fun k => k * q + c) := by
    intro n hn
    obtain ⟨hI, hmod⟩ := Finset.mem_filter.mp hn
    have hnX : n ≤ X := (Finset.mem_Ioc.mp hI).2
    refine Finset.mem_image.mpr
      ⟨n / q, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnX)), ?_⟩
    have hdiv := Nat.div_add_mod n q
    rw [hmod] at hdiv
    linarith
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private theorem endpointError_triv_le {x : ℝ} (hx : 3 ≤ x) {q : ℕ} (hq : 1 ≤ q)
    (hqx : (q : ℝ) ≤ x) :
    (endpointError x q : ℝ) ≤ 4 * x * Real.log x / (q.totient : ℝ) := by
  have hxpos : 0 < x := by linarith
  have hlog_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hphi_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hnn : (0 : ℝ) ≤ 4 * x * Real.log x / (q.totient : ℝ) := by positivity
  rw [endpointError]
  change (((Finset.range q).sup _ : NNReal) : ℝ) ≤ _
  rw [← NNReal.coe_mk (4 * x * Real.log x / (q.totient : ℝ)) hnn, NNReal.coe_le_coe]
  refine Finset.sup_le fun c _ => ?_
  split_ifs with hcop
  · rw [← NNReal.coe_le_coe]
    dsimp only [NNReal.coe_mk]
    have hres_le : residuePrefix Λ ⌊x⌋₊ q c ≤ 2 * x * Real.log x / (q : ℝ) := by
      unfold residuePrefix residueSlice
      have h1 : ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c), Λ n ≤
          ∑ _n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c), Real.log x := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hI := (Finset.mem_filter.mp hn).1
        have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hI).1
        have hnx : (n : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hI).2) (Nat.floor_le hxpos.le)
        exact vonMangoldt_le_log.trans (Real.log_le_log hn1 hnx)
      have hcard : (((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c)).card : ℝ) ≤
          x / (q : ℝ) + 1 := by
        have hc := card_filter_mod_eq_le ⌊x⌋₊ q c hq
        have hdiv : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ x / (q : ℝ) := by
          calc ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / (q : ℝ) := Nat.cast_div_le
            _ ≤ x / (q : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hxpos.le) hqpos.le
        have hcR : (((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c)).card : ℝ) ≤
            ((⌊x⌋₊ / q : ℕ) : ℝ) + 1 := by exact_mod_cast hc
        linarith
      have h1le : (1 : ℝ) ≤ x / (q : ℝ) := (one_le_div hqpos).mpr hqx
      calc residuePrefix Λ ⌊x⌋₊ q c
          ≤ (((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c)).card : ℝ) * Real.log x := by
            simpa [residuePrefix, residueSlice] using h1
        _ ≤ (x / (q : ℝ) + 1) * Real.log x :=
            mul_le_mul_of_nonneg_right hcard (by linarith)
        _ ≤ (2 * (x / (q : ℝ))) * Real.log x := by nlinarith
        _ = 2 * x * Real.log x / (q : ℝ) := by ring
    have hres_nn : 0 ≤ residuePrefix Λ ⌊x⌋₊ q c := by
      unfold residuePrefix residueSlice
      exact Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
    have hmain_le : x / (q.totient : ℝ) ≤ x * Real.log x / (q.totient : ℝ) := by
      gcongr; exact le_mul_of_one_le_right hxpos.le hlog_ge1
    have hres_phi : 2 * x * Real.log x / (q : ℝ) ≤ 2 * x * Real.log x / (q.totient : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hphi_pos hphi_le
    have habs : |residuePrefix Λ ⌊x⌋₊ q c - x / (q.totient : ℝ)| ≤
        residuePrefix Λ ⌊x⌋₊ q c + x / (q.totient : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [div_nonneg hxpos.le hphi_pos.le]
    have hsum_le : residuePrefix Λ ⌊x⌋₊ q c + x / (q.totient : ℝ) ≤
        4 * x * Real.log x / (q.totient : ℝ) := by
      have h3 : 2 * x * Real.log x / (q.totient : ℝ) + x * Real.log x / (q.totient : ℝ) ≤
          4 * x * Real.log x / (q.totient : ℝ) := by
        have hpos : 0 ≤ x * Real.log x / (q.totient : ℝ) := by positivity
        linarith [show 2 * x * Real.log x / (q.totient : ℝ) = 2 * (x * Real.log x / (q.totient : ℝ)) by ring,
          show 4 * x * Real.log x / (q.totient : ℝ) = 4 * (x * Real.log x / (q.totient : ℝ)) by ring]
      linarith
    exact habs.trans hsum_le
  · exact bot_le

set_option maxHeartbeats 800000 in
theorem moving_bv (A : ℝ) (hA : 0 < A) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
      ∀ (a : ℤ) (x Q : ℝ) (w : ℕ → ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (-b) →
        (∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, |w q| ≤ (q.divisors.card : ℝ)) →
        |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          w q *
            ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
             (1 / (q.totient : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))| ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨b, hb, M_bv, hMbv, x₀, hx₀, hBV⟩ := roughFifthBV (2 * A + 10) (by linarith)
  obtain ⟨C_pnt, hCpnt, hPNT⟩ := uncond_sw_vonMangoldt_char (A + 4) 1 (by linarith) one_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop,
      x₀ ≤ x ∧ 16 ≤ x ∧ (Real.log x) ^ (A + 6) ≤ x := by
    filter_upwards [eventually_ge_atTop x₀, eventually_ge_atTop (16 : ℝ),
      eventually_log_rpow_le_rpow (A + 6) (by norm_num : (0 : ℝ) < 1)] with x h1 h2 h3
    exact ⟨h1, h2, by simpa only [Real.rpow_one] using h3⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hev
  let T : ℝ := max X₁ 16
  have hT_ge16 : 16 ≤ T := le_max_right _ _
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  let C_big : ℝ := Real.sqrt (1024 * M_bv) + 16 * C_pnt + 16 / Real.log 2
  let C_sm : ℝ := 2 * T ^ 2 * (Real.log T) ^ (A + 1)
  refine ⟨b, C_big + C_sm + 1, hb, by positivity, ?_⟩
  intro a x Q w hx3 hQ1 hQle hw
  have hxpos : 0 < x := by linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlogx_ge1
  have hQ_le_x : Q ≤ x := by
    have hr1 : (Real.log x) ^ (-b) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlogx_ge1 (by linarith)
    have hr2 : x ^ ((1 : ℝ) / 2) ≤ x := by
      calc x ^ ((1 : ℝ) / 2) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = x := Real.rpow_one x
    exact hQle.trans ((mul_le_of_le_one_right (by positivity) hr1).trans hr2)
  by_cases hbig : T ≤ x
  · have hX₁x : X₁ ≤ x := (le_max_left X₁ 16).trans hbig
    obtain ⟨hx₀x, hx16, hlogpow⟩ := hX₁ x hX₁x
    have hflQ_le : ⌊Q⌋₊ ≤ ⌊x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (-b)⌋₊ := Nat.floor_mono hQle
    have hterm_split : ∀ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
        |w q * ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
          (1 / (q.totient : ℝ)) *
            (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))| ≤
        (q.divisors.card : ℝ) * (endpointError x q : ℝ) +
        (q.divisors.card : ℝ) / (q.totient : ℝ) *
          (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ)) := by
      intro q hqmem
      obtain ⟨hqI, hqcop⟩ := Finset.mem_filter.mp hqmem
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
      have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have hprog : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) =
          residuePrefix Λ ⌊x⌋₊ q (intModNat a q) := by
        unfold residuePrefix residueSlice
        rw [Icc_one_eq_Ioc_zero]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n; simp only [Finset.mem_filter, int_dvd_sub_iff_mod_eq hq1 a n]
      have herr1 : |residuePrefix Λ ⌊x⌋₊ q (intModNat a q) - x / (q.totient : ℝ)| ≤
          (endpointError x q : ℝ) := by
        have hc_lt : intModNat a q < q := intModNat_lt hq1 a
        have hc_cop : Nat.Coprime (intModNat a q) q := (intModNat_coprime_iff hq1 a).mpr hqcop
        have hle := Finset.le_sup (f := fun c => if Nat.Coprime c q then
          NNReal.mk (|residuePrefix Λ ⌊x⌋₊ q c - x / (q.totient : ℝ)|) (abs_nonneg _) else 0)
          (Finset.mem_range.mpr hc_lt)
        have hr := NNReal.coe_le_coe.mpr hle
        simpa only [ite_eq_left hc_cop, NNReal.coe_mk, endpointError] using hr
      have hcop_diff : |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n) - x| ≤
          |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ) := by
        rw [Icc_one_eq_Ioc_zero]
        have hpart : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) =
            (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n) +
            (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q), Λ n) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have hnc := vonMangoldt_noncoprime_sum_le ⌊x⌋₊ hq1
        have hnc_nn : 0 ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q), Λ n :=
          Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
        have heq : (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n) - x =
            ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x) -
            (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q), Λ n) := by linarith
        rw [heq]
        calc |((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x) -
                ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q), Λ n|
            ≤ |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| +
                |∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q), Λ n| :=
              abs_sub _ _
          _ = |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| +
                ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q), Λ n := by
              rw [abs_of_nonneg hnc_nn]
          _ ≤ _ := add_le_add le_rfl hnc
      rw [hprog, abs_mul]
      have hdiff_id :
          residuePrefix Λ ⌊x⌋₊ q (intModNat a q) -
            1 / (q.totient : ℝ) *
              ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n =
          (residuePrefix Λ ⌊x⌋₊ q (intModNat a q) - x / (q.totient : ℝ)) -
            1 / (q.totient : ℝ) *
              ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n) - x) := by
        ring
      have htri : |residuePrefix Λ ⌊x⌋₊ q (intModNat a q) -
            1 / (q.totient : ℝ) *
              ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n| ≤
          (endpointError x q : ℝ) +
            1 / (q.totient : ℝ) *
              (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ)) := by
        rw [hdiff_id]
        refine (abs_sub _ _).trans (add_le_add herr1 ?_)
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hphi_pos)]
        exact mul_le_mul_of_nonneg_left hcop_diff (one_div_nonneg.mpr hphi_pos.le)
      calc |w q| * |residuePrefix Λ ⌊x⌋₊ q (intModNat a q) -
              1 / (q.totient : ℝ) *
                ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n|
          ≤ (q.divisors.card : ℝ) * ((endpointError x q : ℝ) +
              1 / (q.totient : ℝ) *
                (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ))) :=
            mul_le_mul (hw q hqI) htri (abs_nonneg _) (Nat.cast_nonneg _)
        _ = _ := by ring
    have hH_le : (harmonic ⌊Q⌋₊ : ℝ) ≤ 2 * Real.log x := by
      have hle1 : (harmonic ⌊Q⌋₊ : ℝ) ≤ 1 + Real.log (⌊Q⌋₊ : ℝ) := harmonic_le_one_add_log ⌊Q⌋₊
      have hQfl_pos : (0 : ℝ) < (⌊Q⌋₊ : ℝ) := by
        have : 1 ≤ ⌊Q⌋₊ := Nat.one_le_iff_ne_zero.mpr (by have := Nat.floor_pos.mpr hQ1; omega)
        exact_mod_cast this
      have hlogQ : Real.log (⌊Q⌋₊ : ℝ) ≤ Real.log x :=
        Real.log_le_log hQfl_pos ((Nat.floor_le (by linarith)).trans hQ_le_x)
      linarith
    have hsum_d3 : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) ^ 3 / (q : ℝ) ≤
        (2 * Real.log x) ^ 8 := by
      calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) ^ 3 / (q : ℝ)
          ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (divisorMultiplicity 8 q : ℝ) / (q : ℝ) := by
            refine Finset.sum_le_sum fun q _ => ?_
            gcongr; exact_mod_cast divisors_card_cube_le_tau8 q
        _ ≤ (harmonic ⌊Q⌋₊ : ℝ) ^ 8 := sum_divisorMultiplicity_reciprocal_le 8 ⌊Q⌋₊
        _ ≤ (2 * Real.log x) ^ 8 := pow_le_pow_left₀ (harmonic_real_nonneg ⌊Q⌋₊) hH_le 8
    have hsum_d2_err : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
        (q.divisors.card : ℝ) ^ 2 * (endpointError x q : ℝ) ≤
        1024 * x * (Real.log x) ^ 9 := by
      have hpt : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          (q.divisors.card : ℝ) ^ 2 * (endpointError x q : ℝ) ≤
          4 * x * Real.log x * ((q.divisors.card : ℝ) ^ 3 / (q : ℝ)) := by
        intro q hqI
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
        have hqx : (q : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp hqI).2)
            ((Nat.floor_le (by linarith)).trans hQ_le_x)
        have herr := endpointError_triv_le hx3 hq1 hqx
        have hq_phi : (q : ℝ) ≤ (q.divisors.card : ℝ) * (q.totient : ℝ) := by
          exact_mod_cast nat_le_card_divisors_mul_totient q
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        have hinv_phi : (1 : ℝ) / (q.totient : ℝ) ≤ (q.divisors.card : ℝ) / (q : ℝ) := by
          rw [div_le_div_iff₀ hphi_pos hqpos, one_mul]; linarith
        calc (q.divisors.card : ℝ) ^ 2 * (endpointError x q : ℝ)
            ≤ (q.divisors.card : ℝ) ^ 2 * (4 * x * Real.log x / (q.totient : ℝ)) :=
              mul_le_mul_of_nonneg_left herr (sq_nonneg _)
          _ = 4 * x * Real.log x * (q.divisors.card : ℝ) ^ 2 * (1 / (q.totient : ℝ)) := by ring
          _ ≤ 4 * x * Real.log x * (q.divisors.card : ℝ) ^ 2 * ((q.divisors.card : ℝ) / (q : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_phi (by positivity)
          _ = 4 * x * Real.log x * ((q.divisors.card : ℝ) ^ 3 / (q : ℝ)) := by ring
      calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) ^ 2 * (endpointError x q : ℝ)
          ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
              4 * x * Real.log x * ((q.divisors.card : ℝ) ^ 3 / (q : ℝ)) := Finset.sum_le_sum hpt
        _ = 4 * x * Real.log x * ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) ^ 3 / (q : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ 4 * x * Real.log x * (2 * Real.log x) ^ 8 :=
            mul_le_mul_of_nonneg_left hsum_d3 (by positivity)
        _ = 1024 * x * (Real.log x) ^ 9 := by ring
    have hbv_sum : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (endpointError x q : ℝ) ≤
        M_bv * x * (Real.log x) ^ (-(2 * A + 10)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hflQ_le)
        (fun _ _ _ => NNReal.coe_nonneg _)).trans (hBV x hx₀x)
    have hPart1 : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ) ≤
        Real.sqrt (1024 * M_bv) * x / (Real.log x) ^ A := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 ⌊Q⌋₊)
        (fun q => (q.divisors.card : ℝ) * Real.sqrt (endpointError x q : ℝ))
        (fun q => Real.sqrt (endpointError x q : ℝ))
      have hlhs : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ) =
          ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            ((q.divisors.card : ℝ) * Real.sqrt (endpointError x q : ℝ)) *
            Real.sqrt (endpointError x q : ℝ) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [mul_assoc, Real.mul_self_sqrt (NNReal.coe_nonneg _)]
      have hr1 : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            ((q.divisors.card : ℝ) * Real.sqrt (endpointError x q : ℝ)) ^ 2 =
          ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) ^ 2 * (endpointError x q : ℝ) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]
      have hr2 : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (Real.sqrt (endpointError x q : ℝ)) ^ 2 =
          ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (endpointError x q : ℝ) := by
        refine Finset.sum_congr rfl fun q _ => Real.sq_sqrt (NNReal.coe_nonneg _)
      rw [← hlhs, hr1, hr2] at hcs
      have hpow_le : (Real.log x) ^ 9 * (Real.log x) ^ (-(2 * A + 10)) ≤
          ((Real.log x) ^ A)⁻¹ ^ 2 := by
        have h1 : (Real.log x) ^ 9 * (Real.log x) ^ (-(2 * A + 10)) =
            (Real.log x) ^ (-(2 * A + 1)) := by
          rw [← Real.rpow_natCast (Real.log x) 9, ← Real.rpow_add hlogx_pos]
          congr 1; push_cast; ring
        have h2 : (Real.log x) ^ (-(2 * A + 1)) ≤ (Real.log x) ^ (-(2 * A)) :=
          Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (by linarith)
        have h3 : (Real.log x) ^ (-(2 * A)) = ((Real.log x) ^ A)⁻¹ ^ 2 := by
          rw [Real.rpow_neg hlogx_pos.le, show (2 : ℝ) * A = A * (2 : ℕ) by push_cast; ring,
            Real.rpow_mul hlogx_pos.le, Real.rpow_natCast, inv_pow]
        rw [h1, ← h3]; exact h2
      have hsq_le : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ)) ^ 2 ≤
          (Real.sqrt (1024 * M_bv) * x / (Real.log x) ^ A) ^ 2 := by
        calc (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ)) ^ 2
            ≤ (1024 * x * (Real.log x) ^ 9) * (M_bv * x * (Real.log x) ^ (-(2 * A + 10))) :=
              hcs.trans (mul_le_mul hsum_d2_err hbv_sum
                (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _) (by positivity))
          _ = (1024 * M_bv) * x ^ 2 * ((Real.log x) ^ 9 * (Real.log x) ^ (-(2 * A + 10))) := by ring
          _ ≤ (1024 * M_bv) * x ^ 2 * ((Real.log x) ^ A)⁻¹ ^ 2 :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = (Real.sqrt (1024 * M_bv) * x / (Real.log x) ^ A) ^ 2 := by
              rw [div_eq_mul_inv, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hsum_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
      have hrhs_nn : 0 ≤ Real.sqrt (1024 * M_bv) * x / (Real.log x) ^ A := by positivity
      nlinarith [sq_nonneg ((∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ)) -
        Real.sqrt (1024 * M_bv) * x / (Real.log x) ^ A)]
    -- Bound Part 2: ∑_{q ≤ Q} d(q) / φ(q) * (|ψ(x) - x| + log₂ x * log q)
    have hsum_d_phi : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) / (q.totient : ℝ) ≤
        16 * (Real.log x) ^ 4 := by
      have hpt : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          (q.divisors.card : ℝ) / (q.totient : ℝ) ≤ (divisorMultiplicity 4 q : ℝ) / (q : ℝ) := by
        intro q hqI
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        have hq_phi : (q : ℝ) ≤ (q.divisors.card : ℝ) * (q.totient : ℝ) := by
          exact_mod_cast nat_le_card_divisors_mul_totient q
        have hsq : (q.divisors.card : ℝ) ^ 2 ≤ (divisorMultiplicity 4 q : ℝ) := by
          exact_mod_cast divisors_card_sq_le_tau4 q
        rw [div_le_div_iff₀ hphi_pos hqpos]
        calc (q.divisors.card : ℝ) * (q : ℝ)
            ≤ (q.divisors.card : ℝ) * ((q.divisors.card : ℝ) * (q.totient : ℝ)) :=
              mul_le_mul_of_nonneg_left hq_phi (Nat.cast_nonneg _)
          _ = (q.divisors.card : ℝ) ^ 2 * (q.totient : ℝ) := by ring
          _ ≤ (divisorMultiplicity 4 q : ℝ) * (q.totient : ℝ) :=
              mul_le_mul_of_nonneg_right hsq hphi_pos.le
      calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) / (q.totient : ℝ)
          ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (divisorMultiplicity 4 q : ℝ) / (q : ℝ) := Finset.sum_le_sum hpt
        _ ≤ (harmonic ⌊Q⌋₊ : ℝ) ^ 4 := sum_divisorMultiplicity_reciprocal_le 4 ⌊Q⌋₊
        _ ≤ (2 * Real.log x) ^ 4 := pow_le_pow_left₀ (harmonic_real_nonneg ⌊Q⌋₊) hH_le 4
        _ = 16 * (Real.log x) ^ 4 := by ring
    have hpnt_x : |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| ≤ C_pnt * x / (Real.log x) ^ (A + 4) := by
      have h1 := hPNT x 1 (1 : DirichletCharacter ℂ 1) (by linarith) le_rfl (by
        rw [Nat.cast_one, Real.rpow_one]; exact hlogx_ge1)
      have heq : primeCharacterError x (1 : DirichletCharacter ℂ 1) =
          (((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x : ℝ) : ℂ) := by
        unfold primeCharacterError primeCharacterPrefix
        simp only [↓reduceIte, Complex.ofReal_sub, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        have hu : IsUnit ((n : ZMod 1)) := by
          have : (n : ZMod 1) = 1 := Subsingleton.elim _ _
          rw [this]; exact isUnit_one
        rw [MulChar.one_apply hu, one_mul]
      rw [heq, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1
    have hnatlog : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ Real.log x / Real.log 2 := by
      by_cases hfl : ⌊x⌋₊ = 0
      · simp [hfl]; positivity
      · have h2r : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ x :=
          le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hfl) (Nat.floor_le hxpos.le)
        have hl := Real.log_le_log (by positivity) h2r
        rw [Real.log_pow] at hl
        exact (le_div_iff₀ hlog2).mpr hl
    have hPart2 : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
        (q.divisors.card : ℝ) / (q.totient : ℝ) *
          (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ)) ≤
        (16 * C_pnt + 16 / Real.log 2) * x / (Real.log x) ^ A := by
      have hpt : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          (q.divisors.card : ℝ) / (q.totient : ℝ) *
            (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ)) ≤
          (q.divisors.card : ℝ) / (q.totient : ℝ) *
            (C_pnt * x / (Real.log x) ^ (A + 4) + (Real.log x) ^ 2 / Real.log 2) := by
        intro q hqI
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
        have hqx : (q : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp hqI).2)
            ((Nat.floor_le (by linarith)).trans hQ_le_x)
        have hlogq : Real.log (q : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hq1) hqx
        have hprod2 : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ) ≤ (Real.log x) ^ 2 / Real.log 2 := by
          calc (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ)
              ≤ (Real.log x / Real.log 2) * Real.log x :=
                mul_le_mul hnatlog hlogq (Real.log_nonneg (by exact_mod_cast hq1)) (by positivity)
            _ = (Real.log x) ^ 2 / Real.log 2 := by ring
        exact mul_le_mul_of_nonneg_left (add_le_add hpnt_x hprod2) (by positivity)
      have hpow4 : (Real.log x) ^ 4 / (Real.log x) ^ (A + 4) = 1 / (Real.log x) ^ A := by
        have hadd : (Real.log x) ^ (A + 4) = (Real.log x) ^ A * (Real.log x) ^ (4 : ℕ) := by
          rw [Real.rpow_add hlogx_pos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hadd]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hlogx_pos A), hlogx_pos.ne']
      have hpow6 : (Real.log x) ^ 6 ≤ x / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)]
        have hadd : (Real.log x) ^ 6 * (Real.log x) ^ A = (Real.log x) ^ (A + 6) := by
          rw [← Real.rpow_natCast (Real.log x) 6, ← Real.rpow_add hlogx_pos]
          congr 1; push_cast; ring
        rw [hadd]; exact hlogpow
      calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
              (q.divisors.card : ℝ) / (q.totient : ℝ) *
                (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ))
          ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
              (q.divisors.card : ℝ) / (q.totient : ℝ) *
                (C_pnt * x / (Real.log x) ^ (A + 4) + (Real.log x) ^ 2 / Real.log 2) :=
            Finset.sum_le_sum hpt
        _ = (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) / (q.totient : ℝ)) *
              (C_pnt * x / (Real.log x) ^ (A + 4) + (Real.log x) ^ 2 / Real.log 2) := by
            rw [← Finset.sum_mul]
        _ ≤ 16 * (Real.log x) ^ 4 *
              (C_pnt * x / (Real.log x) ^ (A + 4) + (Real.log x) ^ 2 / Real.log 2) :=
            mul_le_mul_of_nonneg_right hsum_d_phi (by positivity)
        _ = 16 * C_pnt * x * ((Real.log x) ^ 4 / (Real.log x) ^ (A + 4)) +
              (16 / Real.log 2) * (Real.log x) ^ 6 := by ring
        _ = 16 * C_pnt * x / (Real.log x) ^ A + (16 / Real.log 2) * (Real.log x) ^ 6 := by
            rw [hpow4]; ring
        _ ≤ 16 * C_pnt * x / (Real.log x) ^ A + (16 / Real.log 2) * (x / (Real.log x) ^ A) := by
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow6 (by positivity))
        _ = (16 * C_pnt + 16 / Real.log 2) * x / (Real.log x) ^ A := by ring
    have hfilt_le :
        |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          w q *
            ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
             (1 / (q.totient : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))| ≤
        ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          ((q.divisors.card : ℝ) * (endpointError x q : ℝ) +
           (q.divisors.card : ℝ) / (q.totient : ℝ) *
            (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum hterm_split).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro q hqI _
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
      positivity
    have hCbig_le : C_big ≤ C_big + C_sm + 1 := by
      have : 0 ≤ C_sm := by dsimp only [C_sm]; positivity
      linarith
    calc |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
            w q *
              ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
               (1 / (q.totient : ℝ)) *
                (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))|
        ≤ (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ)) +
          (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            (q.divisors.card : ℝ) / (q.totient : ℝ) *
              (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ))) := by
          rwa [Finset.sum_add_distrib] at hfilt_le
      _ ≤ Real.sqrt (1024 * M_bv) * x / (Real.log x) ^ A +
            (16 * C_pnt + 16 / Real.log 2) * x / (Real.log x) ^ A := add_le_add hPart1 hPart2
      _ = C_big * x / (Real.log x) ^ A := by dsimp only [C_big]; ring
      _ ≤ (C_big + C_sm + 1) * x / (Real.log x) ^ A := by gcongr
  · push_neg at hbig
    have hlogx_le : Real.log x ≤ Real.log T := Real.log_le_log hxpos hbig.le
    have hsum_triv : ∀ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
        |w q * ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
          (1 / (q.totient : ℝ)) *
            (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))| ≤
        2 * T * x * Real.log T := by
      intro q hqmem
      have hqI := (Finset.mem_filter.mp hqmem).1
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
      have hqT : (q : ℝ) ≤ T :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hqI).2)
          ((Nat.floor_le (by linarith)).trans (hQ_le_x.trans hbig.le))
      have hdw : |w q| ≤ T := by
        have hdle : (q.divisors.card : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (Finset.card_le_card (show q.divisors ⊆ Finset.Icc 1 q from fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hq1 (Nat.dvd_of_mem_divisors hd)⟩)).trans
            (by simp)
        exact (hw q hqI).trans (hdle.trans hqT)
      have hpsi_le : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 ⌊x⌋₊ →
          ∑ n ∈ S, Λ n ≤ x * Real.log T := by
        intro S hS
        have h1 : ∑ n ∈ S, Λ n ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log T := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hnT : (n : ℝ) ≤ T :=
            le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
              ((Nat.floor_le hxpos.le).trans hbig.le)
          exact vonMangoldt_le_log.trans (Real.log_le_log hn1 hnT)
        calc ∑ n ∈ S, Λ n ≤ (⌊x⌋₊ : ℝ) * Real.log T := by simpa [Nat.card_Icc] using h1
          _ ≤ x * Real.log T := mul_le_mul_of_nonneg_right (Nat.floor_le hxpos.le) (by linarith)
      have h1 := hpsi_le ((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))))
        (Finset.filter_subset _ _)
      have h2 := hpsi_le ((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q))
        (Finset.filter_subset _ _)
      have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have h2' : 1 / (q.totient : ℝ) *
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n) ≤ x * Real.log T :=
        (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg)
          (div_le_one_of_le₀ hphi1 (by linarith))).trans h2
      have hnn1 : 0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n :=
        Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
      have hnn2 : 0 ≤ 1 / (q.totient : ℝ) *
          ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg)
      have hdiff : |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
          1 / (q.totient : ℝ) *
            ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n| ≤ 2 * x * Real.log T := by
        rw [abs_le]; constructor <;> linarith
      rw [abs_mul]
      calc |w q| * |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
            1 / (q.totient : ℝ) *
              ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n|
          ≤ T * (2 * x * Real.log T) := mul_le_mul hdw hdiff (abs_nonneg _) (by linarith)
        _ = 2 * T * x * Real.log T := by ring
    have hcard_le : (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ T := by
      have hc : ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).card ≤ ⌊Q⌋₊ := by
        simpa [Nat.card_Icc] using Finset.card_le_card (Finset.filter_subset _ (Finset.Icc 1 ⌊Q⌋₊))
      exact le_trans (by exact_mod_cast hc) ((Nat.floor_le (by linarith)).trans (hQ_le_x.trans hbig.le))
    have hCsm_le : C_sm ≤ C_big + C_sm + 1 := by
      have : 0 ≤ C_big := by dsimp only [C_big]; positivity
      linarith
    have hlogpow_le : (Real.log x) ^ A * Real.log T ≤ (Real.log T) ^ (A + 1) := by
      calc (Real.log x) ^ A * Real.log T
          ≤ (Real.log T) ^ A * Real.log T :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hlogx_pos.le hlogx_le hA.le) (by linarith)
        _ = (Real.log T) ^ (A + 1) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    calc |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
            w q *
              ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
               (1 / (q.totient : ℝ)) *
                (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))|
        ≤ ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
            (2 * T * x * Real.log T) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hsum_triv)
      _ = (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) *
            (2 * T * x * Real.log T) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T * (2 * T * x * Real.log T) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 * T ^ 2 * ((Real.log x) ^ A * Real.log T)) * x / (Real.log x) ^ A := by
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hlogx_pos A)]
      _ ≤ (2 * T ^ 2 * (Real.log T) ^ (A + 1)) * x / (Real.log x) ^ A := by gcongr
      _ = C_sm * x / (Real.log x) ^ A := rfl
      _ ≤ (C_big + C_sm + 1) * x / (Real.log x) ^ A := by gcongr


end
end Bfi47

/-! ### MovingOdd -/

/- Adapted from BfiDefs and BfiEvenSplit in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter OAI.LargePrimeGaps
open scoped BigOperators Classical

noncomputable section

theorem moving_eventual (P : ℝ → ℤ → Prop) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (hEv : ∃ C₀ X₀ : ℝ, 0 < C₀ ∧ 3 ≤ X₀ ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ) (a : ℤ), P x a →
        X₀ ≤ x → 1 ≤ Q → Q ≤ x ^ ((14 : ℝ) / 25 - ε) → IsWf Q w →
        |wfSum a x Q w| ≤ C₀ * x / (Real.log x) ^ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ) (a : ℤ), P x a →
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ ((14 : ℝ) / 25 - ε) → IsWf Q w →
        |wfSum a x Q w| ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨C₀, X₀, hC₀, hX₀, hAsymp⟩ := hEv
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  let B : ℝ := max C₀ (X₀ * Real.log X₀ * (Real.log X₀) ^ A)
  have hBpos : 0 < B := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨B, hBpos, ?_⟩
  intro x Q w a hpa hx hQ1 hQle hw
  have hx1 : 1 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx_pos A
  by_cases hbig : X₀ ≤ x
  · refine (hAsymp x Q w a hpa hbig hQ1 hQle hw).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₀ _) (by linarith)) hpow_pos.le
  · have hxlt : x < X₀ := not_le.mp hbig
    have hQx : Q ≤ x := hQle.trans
      ((Real.rpow_le_rpow_of_exponent_le hx1 (show (14 : ℝ) / 25 - ε ≤ 1 by linarith)).trans (by rw [Real.rpow_one]))
    have hcard : (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card : ℝ) ≤ x := by
      have hc : ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card ≤ ⌊Q⌋₊ :=
        (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      exact (by exact_mod_cast hc : _ ≤ (⌊Q⌋₊ : ℝ)).trans ((Nat.floor_le (by linarith)).trans hQx)
    have hsum_le : |wfSum a x Q w| ≤ x * (x * Real.log x) := by
      unfold wfSum
      calc |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs), _|
          ≤ ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs), |_| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (x * Real.log x) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqI := (Finset.mem_filter.mp hq).1
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
            rw [abs_mul]
            have h1 := hw.abs_le_one hQ1 hqI
            have h2 := abs_centered_vonMangoldt_le_trivial a hx1 hq1
            calc |w q| * _ ≤ 1 * (x * Real.log x) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = x * Real.log x := one_mul _
        _ = (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card : ℝ) *
              (x * Real.log x) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ x * (x * Real.log x) := mul_le_mul_of_nonneg_right hcard (by positivity)
    have hlog_le : Real.log x ≤ Real.log X₀ := Real.log_le_log (by linarith) hxlt.le
    have hpow_le : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow hlogx_pos.le hlog_le hA.le
    rw [le_div_iff₀ hpow_pos]
    calc |wfSum a x Q w| * (Real.log x) ^ A
        ≤ (x * (x * Real.log x)) * (Real.log X₀) ^ A :=
          mul_le_mul hsum_le hpow_le hpow_pos.le (by positivity)
      _ = x * (x * Real.log x * (Real.log X₀) ^ A) := by ring
      _ ≤ x * (X₀ * Real.log X₀ * (Real.log X₀) ^ A) := by
          have h1 : x * Real.log x ≤ X₀ * Real.log X₀ :=
            mul_le_mul hxlt.le hlog_le hlogx_pos.le (by linarith)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlogX₀_pos.le A)) (by linarith)
      _ ≤ x * B := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
      _ = B * x := mul_comm _ _

set_option maxHeartbeats 800000 in
/-- Master 2-adic + BV reduction of `wfSum`: reduces Part 1 (`|wfSum a x Q w| ≤ C * x / (log x)^A`)
completely unconditionally to bounding the high-modulus (`D₀ < 2^v * d' ≤ Q`, `D₀ = x^(1/2) / (log x)^b_bv`)
odd-modulus twisted centered error sums for `v < V₀` (`2^V₀ ≤ 96 (log x)^(A + 5)`) and `χ mod 2^v`! -/
theorem moving_odd (P : ℝ → ℤ → Prop) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (hSlice : ∀ b_bv : ℝ, 0 < b_bv → ∃ X₀ : ℝ, Real.exp 20 ≤ X₀ ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ) (a : ℤ), P x a →
        X₀ ≤ x →
        let D₀ : ℝ := x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv
        D₀ < Q → Q ≤ x ^ ((14 : ℝ) / 25 - ε) → IsWf Q w →
        ∀ (v : ℕ), ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log x) ^ (A + 5) →
        ∀ (χ : DirichletCharacter ℂ (2 ^ v)),
          ‖∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
              (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)),
            (w (2 ^ v * d') : ℂ) *
              centeredErrZ a ⌊x⌋₊ d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))‖ ≤
            x / (Real.log x) ^ (A + 5)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ) (a : ℤ), P x a →
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ ((14 : ℝ) / 25 - ε) → IsWf Q w →
        |wfSum a x Q w| ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨b_bv, C_bv, hb_bv, hCbv, hBV⟩ := moving_bv (A+2) (by positivity)
  obtain ⟨X₀, hX₀_ge, hSl⟩ := hSlice b_bv hb_bv
  obtain ⟨C_corr, hCcorr, hCorr⟩ := uncond_twoPow_nonprincipal_corr_bound A hA
  have hev : ∀ᶠ x : ℝ in atTop,
      X₀ ≤ x ∧
      (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv ∧
      (Nat.log 2 (⌈48 * (Real.log x) ^ (A + 3)⌉₊) + 2 : ℝ) ≤ (Real.log x) ^ 2 ∧
      (2 : ℝ) ^ (Nat.log 2 (⌈48 * (Real.log x) ^ (A + 3)⌉₊) + 1) ≤ 96 * (Real.log x) ^ (A + 5) := by
    have h1 := eventually_log_rpow_le_rpow b_bv (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : ∀ᶠ x : ℝ in atTop, (48 : ℝ) * (Real.log x) ^ (A + 3) + 1 ≤ (Real.log x) ^ (A + 4) := by
      filter_upwards [eventually_ge_atTop (Real.exp 100)] with x hx
      have hlog : 100 ≤ Real.log x := by rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hx
      have hpos : 0 < Real.log x := by linarith
      have hpow : (Real.log x) ^ (A + 4) = Real.log x * (Real.log x) ^ (A + 3) := by
        conv_rhs => lhs; rw [← Real.rpow_one (Real.log x)]
        rw [← Real.rpow_add hpos]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ (Real.log x) ^ (A + 3) := Real.one_le_rpow (by linarith) (by positivity)
      rw [hpow]; nlinarith
    have h3 : ∀ᶠ x : ℝ in atTop, (A + 4) * Real.log (Real.log x) / Real.log 2 + 2 ≤ (Real.log x) ^ 2 := by
      have ho := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
        (show (0 : ℝ) < Real.log 2 / (2 * (A + 4)) by positivity)
      filter_upwards [eventually_ge_atTop (Real.exp 16),
        Real.tendsto_log_atTop.eventually ho] with x hx hlo
      have hlog16 : 16 ≤ Real.log x := by rw [← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos 16) hx
      have hlog_pos : 0 < Real.log x := by linarith
      have hll_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
      rw [Real.rpow_one, Real.rpow_one, Real.norm_of_nonneg hll_pos.le, Real.norm_of_nonneg hlog_pos.le] at hlo
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul : (A + 4) * Real.log (Real.log x) / Real.log 2 ≤ (1 / 2 : ℝ) * Real.log x := by
        rw [div_le_iff₀ hlog2]
        have h1' : Real.log (Real.log x) * (2 * (A + 4)) ≤ Real.log 2 * Real.log x := by
          have := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 2 * (A + 4) by positivity)
          have heq : 2 * (A + 4) * (Real.log 2 / (2 * (A + 4)) * Real.log x) = Real.log 2 * Real.log x := by
            field_simp [show (A + 4 : ℝ) ≠ 0 by positivity]
          linarith
        linarith
      nlinarith
    filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (Real.exp 20), h1, h2, h3] with x hx0 hxe h1 h2 h3
    have hlog20 : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hxe
    have hlog_pos : 0 < Real.log x := by linarith
    set M := ⌈48 * (Real.log x) ^ (A + 3)⌉₊
    have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
      have : (0 : ℝ) < 48 * (Real.log x) ^ (A + 3) := by positivity
      exact (Nat.ceil_pos.mpr this).ne')
    have hM_le : (M : ℝ) ≤ (Real.log x) ^ (A + 4) :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans h2
    refine ⟨hx0, (one_le_div (by positivity)).mpr h1, ?_, ?_⟩
    · have hlogM : (Nat.log 2 M : ℝ) ≤ (A + 4) * Real.log (Real.log x) / Real.log 2 := by
        rw [le_div_iff₀ (Real.log_pos (by norm_num))]
        have hpow : (2 : ℝ) ^ (Nat.log 2 M) ≤ (Real.log x) ^ (A + 4) :=
          (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ)).trans hM_le
        have h := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow, Real.log_rpow hlog_pos] at h
      push_cast; linarith
    · have hpow_le : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2pow : (2 : ℝ) ^ (Nat.log 2 M + 1) ≤ 2 * (Real.log x) ^ (A + 4) := by
        rw [pow_succ]; nlinarith
      have hpow45 : (Real.log x) ^ (A + 4) ≤ (Real.log x) ^ (A + 5) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hev
  let X₂ := max X₁ (max X₀ (Real.exp 20))
  refine moving_eventual P ε A hε hA ⟨C_bv + C_corr + 3, X₂, by positivity, ?_, ?_⟩
  · have : (3 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)]
    exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
  intro x Q w a hpa hxX₂ hQ1 hQle hw
  obtain ⟨hxX₀, hD₀_ge1, hV₀_le2, h2V₀_le⟩ := hX₁ x ((le_max_left _ _).trans hxX₂)
  have hxe20 : Real.exp 20 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hxX₂)
  have hxe2 : Real.exp 2 ≤ x := (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 20)).trans hxe20
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hxe20
  have hlogx_ge20 : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hxe20
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)]
  have hQx : Q ≤ x := hQle.trans
    ((Real.rpow_le_rpow_of_exponent_le hx1 (show (14 : ℝ) / 25 - ε ≤ 1 by linarith)).trans (by rw [Real.rpow_one]))
  set D₀ : ℝ := x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv
  have hD₀_eq : D₀ = x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (-b_bv) := by
    dsimp only [D₀]; rw [Real.rpow_neg hlogx_pos.le, div_eq_mul_inv]
  have hBV_le : ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ D₀ → (∀ q ∈ Finset.Icc 1 ⌊Q'⌋₊, |w q| ≤ 1) →
      |wfSum a x Q' w| ≤ C_bv * x / (Real.log x) ^ A := by
    intro Q' hQ'1 hQ'D hw'
    have hx3 : (3 : ℝ) ≤ x := by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)]
    have h1 := hBV a x Q' w hx3 hQ'1 (hQ'D.trans_eq hD₀_eq) (fun q hq => (hw' q hq).trans (by
      have hpos : 0 < q.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by
        have := (Finset.mem_Icc.mp hq).1; omega)⟩
      exact_mod_cast hpos))
    refine h1.trans ?_
    have hpow_le : (Real.log x) ^ A ≤ (Real.log x) ^ (A + 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
  -- Case 1: `Q ≤ D₀` -> done immediately by unconditional BV!
  by_cases hQ_le_D0 : Q ≤ D₀
  · refine (hBV_le Q hQ1 hQ_le_D0 (fun q hq => hw.abs_le_one hQ1 hq)).trans ?_
    have : C_bv ≤ C_bv + C_corr + 3 := by linarith
    gcongr
  -- Case 2: `D₀ < Q ≤ x^(4/7 - ε)` -> split `Icc 1 ⌊Q⌋₊` at `D₀`, then 2-adic split at `V₀`!
  have hD₀_lt_Q : D₀ < Q := not_le.mp hQ_le_D0
  set V₀ : ℕ := Nat.log 2 (⌈48 * (Real.log x) ^ (A + 3)⌉₊) + 1
  have hV₀_ge1 : 1 ≤ V₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hV₀_large : 48 * (Real.log x) ^ (A + 3) ≤ (2 : ℝ) ^ V₀ := by
    have hlt : ⌈48 * (Real.log x) ^ (A + 3)⌉₊ < 2 ^ V₀ := Nat.lt_pow_succ_log_self (by decide) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
  have hV₀_hi : ((2 ^ V₀ : ℕ) : ℝ) ≤ 96 * (Real.log x) ^ (A + 5) := by exact_mod_cast h2V₀_le
  have hV₀_le2' : (V₀ : ℝ) ≤ (Real.log x) ^ 2 := by
    have h1 : (V₀ : ℝ) = (Nat.log 2 (⌈48 * (Real.log x) ^ (A + 3)⌉₊) : ℝ) + 1 := by
      dsimp only [V₀]; push_cast; rfl
    linarith
  let term : ℕ → ℝ := fun q => w q *
    ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
     (1 / (Nat.totient q : ℝ)) *
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))
  let S_all := (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let S_low := S_all.filter (fun q : ℕ => (q : ℝ) ≤ D₀)
  let S_hi := S_all.filter (fun q : ℕ => ¬((q : ℝ) ≤ D₀))
  have hsplit1 : wfSum a x Q w = (∑ q ∈ S_low, term q) + (∑ q ∈ S_hi, term q) := by
    unfold wfSum
    exact (Finset.sum_filter_add_sum_filter_not S_all (fun q : ℕ => (q : ℝ) ≤ D₀) term).symm
  -- Sub-bound A: `S_low` = `wfSum a x D₀ w` bounded by unconditional BV!
  have hSlow_eq : ∑ q ∈ S_low, term q = wfSum a x D₀ w := by
    unfold wfSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp only [S_low, S_all, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hq1, _⟩, hcop⟩, hqD⟩
      exact ⟨⟨hq1, Nat.le_floor hqD⟩, hcop⟩
    · rintro ⟨⟨hq1, hqDfl⟩, hcop⟩
      have hqD : (q : ℝ) ≤ D₀ := (by exact_mod_cast hqDfl : (q : ℝ) ≤ (⌊D₀⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      exact ⟨⟨⟨hq1, Nat.le_floor (hqD.trans hD₀_lt_Q.le)⟩, hcop⟩, hqD⟩
  have hLow_bnd : |∑ q ∈ S_low, term q| ≤ C_bv * x / (Real.log x) ^ A := by
    rw [hSlow_eq]
    exact hBV_le D₀ hD₀_ge1 le_rfl (fun q hq => hw.abs_le_one hQ1
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2.trans (Nat.floor_mono hD₀_lt_Q.le)⟩))
  -- Split `S_hi` into `v ≥ V₀` and `v < V₀`:
  let S_hi_bigv := S_hi.filter (fun q : ℕ => V₀ ≤ q.factorization 2)
  let S_hi_smv := S_hi.filter (fun q : ℕ => ¬(V₀ ≤ q.factorization 2))
  have hsplit2 : ∑ q ∈ S_hi, term q = (∑ q ∈ S_hi_bigv, term q) + (∑ q ∈ S_hi_smv, term q) :=
    (Finset.sum_filter_add_sum_filter_not S_hi (fun q : ℕ => V₀ ≤ q.factorization 2) term).symm
  -- Sub-bound B: `S_hi_bigv` bounded by `large_two_val_tail_bound` (by splitting `Icc 1 ⌊Q⌋₊` with `v ≥ V₀`)!
  -- Actually even cleaner: apply `large_two_val_tail_bound` with weight `w_hi q := if D₀ < q then w q else 0`!
  have hBigv_bnd : |∑ q ∈ S_hi_bigv, term q| ≤ x / (Real.log x) ^ A := by
    let w_hi : ℕ → ℝ := fun q => if ¬((q : ℝ) ≤ D₀) then w q else 0
    have heq : ∑ q ∈ S_hi_bigv, term q =
        ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ V₀ ≤ q.factorization 2),
          w_hi q *
            ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
             (1 / (Nat.totient q : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n)) := by
      have hfilt : S_hi_bigv =
          ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ V₀ ≤ q.factorization 2)).filter
            (fun q : ℕ => ¬((q : ℝ) ≤ D₀)) := by
        ext q; simp only [S_hi_bigv, S_hi, S_all, Finset.mem_filter]; tauto
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => by dsimp only [term, w_hi]; split_ifs <;> ring
    rw [heq]
    exact large_two_val_tail_bound hxe2 hQ1 hQx hA hV₀_ge1 hV₀_large (fun q hq => by
      dsimp only [w_hi]
      by_cases h : ¬((q : ℝ) ≤ D₀)
      · rw [ite_eq_left h]; exact hw.abs_le_one hQ1 hq
      · rw [ite_eq_right h]; simp)
  -- Sub-bound C: `S_hi_smv` reindexed by `(v, d')` with `v < V₀`, `Odd d'`, `D₀ < 2^v * d' ≤ Q`!
  have hSmv_reidx : ∑ q ∈ S_hi_smv, term q =
      ∑ v ∈ Finset.range V₀,
        ∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
            (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)),
          term (2 ^ v * d') := by
    rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ => term (2 ^ p.1 * p.2))]
    refine Finset.sum_bij (fun q _ => ⟨q.factorization 2, q / 2 ^ (q.factorization 2)⟩) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [S_hi_smv, S_hi, S_all, Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨⟨⟨⟨hq1, hqQ⟩, hcop⟩, hqgt⟩, hvlt⟩ := hq
      obtain ⟨heq, hd'1, hodd⟩ := nat_eq_two_pow_mul_odd hq1
      have h2v_pos : (0 : ℝ) < ((2 ^ (q.factorization 2) : ℕ) : ℝ) := by positivity
      have hq_leQ : (q : ℝ) ≤ Q := (by exact_mod_cast hqQ : (q : ℝ) ≤ (⌊Q⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      have hd'_le : ((q / 2 ^ (q.factorization 2) : ℕ) : ℝ) ≤ Q / ((2 ^ (q.factorization 2) : ℕ) : ℝ) := by
        rw [le_div_iff₀' h2v_pos]
        exact_mod_cast (by rw [← heq]; exact hq_leQ : ((2 ^ (q.factorization 2) * (q / 2 ^ (q.factorization 2)) : ℕ) : ℝ) ≤ Q)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (not_le.mp hvlt), Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd'1, Nat.le_floor hd'_le⟩, hodd, ?_, ?_⟩⟩
      · rwa [← heq]
      · rw [← heq]; exact not_le.mp hqgt
    · intro q₁ hq₁ q₂ hq₂ h
      have h1 := (nat_eq_two_pow_mul_odd (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1).1).1).1
      have h2 := (nat_eq_two_pow_mul_odd (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1).1).1).1
      have hv : q₁.factorization 2 = q₂.factorization 2 := congrArg Sigma.fst h
      have hd : q₁ / 2 ^ (q₁.factorization 2) = q₂ / 2 ^ (q₂.factorization 2) := by simpa using congrArg Sigma.snd h
      rw [h1, h2, hd, hv]
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hv, hd'⟩
      rcases Finset.mem_filter.mp hd' with ⟨hdI, hodd, hcop, hgt⟩
      have hv_lt : p.1 < V₀ := Finset.mem_range.mp hv
      have hd'1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hdI).1
      have h2v_pos : 0 < 2 ^ p.1 := Nat.pow_pos (by decide)
      have hmul_le : 2 ^ p.1 * p.2 ≤ ⌊Q⌋₊ := by
        refine Nat.le_floor ?_
        have hd_le : (p.2 : ℝ) ≤ Q / ((2 ^ p.1 : ℕ) : ℝ) :=
          (by exact_mod_cast (Finset.mem_Icc.mp hdI).2 : (p.2 : ℝ) ≤ (⌊Q / ((2 ^ p.1 : ℕ) : ℝ)⌋₊ : ℝ)).trans
            (Nat.floor_le (by positivity))
        have hmul := (le_div_iff₀' (by positivity : (0 : ℝ) < ((2 ^ p.1 : ℕ) : ℝ))).mp hd_le
        exact_mod_cast hmul
      have hval2 : (2 ^ p.1 * p.2).factorization 2 = p.1 := by
        rw [Nat.factorization_mul h2v_pos.ne' (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (fun h2 => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)),
          Nat.add_zero]
      refine ⟨2 ^ p.1 * p.2, ?_, ?_⟩
      · simp only [S_hi_smv, S_hi, S_all, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨⟨⟨Nat.mul_pos h2v_pos hd'1, hmul_le⟩, hcop⟩, not_le.mpr hgt⟩, by omega⟩
      · ext
        · exact hval2
        · dsimp only; rw [hval2, Nat.mul_div_cancel_left _ h2v_pos]
    · intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1
      dsimp only; rw [← (nat_eq_two_pow_mul_odd hq1).1]
  have hSmv_bnd : |∑ q ∈ S_hi_smv, term q| ≤ (C_corr + 1) * x / (Real.log x) ^ A := by
    rw [hSmv_reidx, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
    have hdecomp_v : ∀ v ∈ Finset.range V₀,
        ‖∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
            (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)),
          (term (2 ^ v * d') : ℂ)‖ ≤
        x / (Real.log x) ^ (A + 5) +
        ∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
            (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs),
          ‖(w (2 ^ v * d') : ℂ) *
            (((Nat.totient (2 ^ v * d') : ℂ))⁻¹ *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1),
                χ ((a : ZMod (2 ^ v))⁻¹) *
                  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'),
                    χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))‖ := by
      intro v hv
      have hv_lt : v < V₀ := Finset.mem_range.mp hv
      have h2v_le : ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log x) ^ (A + 5) :=
        (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hv_lt.le :
          ((2 ^ v : ℕ) : ℝ) ≤ ((2 ^ V₀ : ℕ) : ℝ)).trans hV₀_hi
      have h2v1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
      let Dv := (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
          (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ))
      by_cases hcop2 : Nat.Coprime (2 ^ v) a.natAbs
      · have hDv_eq : Dv = (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
            (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)) := by
          ext d'
          simp only [Dv, Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, (Nat.coprime_mul_iff_left.mp h3).2, h4⟩
          · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, Nat.coprime_mul_iff_left.mpr ⟨hcop2, h3⟩, h4⟩
        have hterm_eq : ∀ d' ∈ Dv,
            (term (2 ^ v * d') : ℂ) =
            (w (2 ^ v * d') : ℂ) *
              (((Nat.totient (2 ^ v) : ℂ))⁻¹ *
                ∑ χ : DirichletCharacter ℂ (2 ^ v),
                  χ ((a : ZMod (2 ^ v))⁻¹) *
                    centeredErrZ a ⌊x⌋₊ d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))) +
            (w (2 ^ v * d') : ℂ) *
              (((Nat.totient (2 ^ v * d') : ℂ))⁻¹ *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1),
                  χ ((a : ZMod (2 ^ v))⁻¹) *
                    ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'),
                      χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) := by
          intro d' hd'
          obtain ⟨hdI, hodd, hcop, _⟩ := Finset.mem_filter.mp hd'
          dsimp only [term]
          rw [Complex.ofReal_mul, twoPow_split_char_identity (Finset.mem_Icc.mp hdI).1 hodd hcop, mul_add]
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · -- Main character average over `χ mod 2^v`:
          have hswap :
              ∑ d' ∈ Dv, (w (2 ^ v * d') : ℂ) *
                (((Nat.totient (2 ^ v) : ℂ))⁻¹ *
                  ∑ χ : DirichletCharacter ℂ (2 ^ v),
                    χ ((a : ZMod (2 ^ v))⁻¹) *
                      centeredErrZ a ⌊x⌋₊ d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))) =
              ((Nat.totient (2 ^ v) : ℂ))⁻¹ *
                ∑ χ : DirichletCharacter ℂ (2 ^ v),
                  χ ((a : ZMod (2 ^ v))⁻¹) *
                    ∑ d' ∈ Dv, (w (2 ^ v * d') : ℂ) *
                      centeredErrZ a ⌊x⌋₊ d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) := by
            have h1 : ∀ d' ∈ Dv,
                (w (2 ^ v * d') : ℂ) * (((Nat.totient (2 ^ v) : ℂ))⁻¹ *
                  ∑ χ : DirichletCharacter ℂ (2 ^ v),
                    χ ((a : ZMod (2 ^ v))⁻¹) *
                      centeredErrZ a ⌊x⌋₊ d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))) =
                ((Nat.totient (2 ^ v) : ℂ))⁻¹ *
                  ∑ χ : DirichletCharacter ℂ (2 ^ v),
                    χ ((a : ZMod (2 ^ v))⁻¹) *
                      ((w (2 ^ v * d') : ℂ) *
                        centeredErrZ a ⌊x⌋₊ d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))) := by
              intro d' _
              rw [mul_left_comm, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun χ _ => by ring
            rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun χ _ => by rw [← Finset.mul_sum]
          rw [hswap, norm_mul, norm_inv, Complex.norm_natCast]
          have hphi2_pos : (0 : ℝ) < (Nat.totient (2 ^ v) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h2v1)
          have hcard_chi : ((Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).card : ℝ) =
              (Nat.totient (2 ^ v) : ℝ) := by
            have : NeZero (2 ^ v) := ⟨by omega⟩
            exact_mod_cast card_dirichletCharacter_eq_totient (2 ^ v)
          calc ((Nat.totient (2 ^ v) : ℝ))⁻¹ * ‖∑ χ : DirichletCharacter ℂ (2 ^ v), _‖
              ≤ ((Nat.totient (2 ^ v) : ℝ))⁻¹ *
                  ∑ χ : DirichletCharacter ℂ (2 ^ v), ‖χ ((a : ZMod (2 ^ v))⁻¹) * _‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ ≤ ((Nat.totient (2 ^ v) : ℝ))⁻¹ *
                  ∑ _χ : DirichletCharacter ℂ (2 ^ v), (x / (Real.log x) ^ (A + 5)) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => ?_) (by positivity)
                rw [norm_mul, hDv_eq]
                exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
                  (hSl x Q w a hpa hxX₀ hD₀_lt_Q hQle hw v h2v_le χ)
            _ = x / (Real.log x) ^ (A + 5) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard_chi]; field_simp [hphi2_pos.ne']
        · refine (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
          intro d' hd'; simp only [Dv, Finset.mem_filter] at hd' ⊢; exact ⟨hd'.1, hd'.2.1, hd'.2.2.1⟩
      · have hDv_empty : Dv = ∅ := by
          ext d'; simp only [Dv, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, _, hcop, _⟩; exact hcop2 (Nat.coprime_mul_iff_left.mp hcop).1
        change ‖∑ d' ∈ Dv, (term (2 ^ v * d') : ℂ)‖ ≤ _
        rw [hDv_empty, Finset.sum_empty, norm_zero]
        exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hcorr_bnd := hCorr x Q V₀ w hxe2 hQ1 hQx hV₀_hi hV₀_le2' (fun q hq => hw.abs_le_one hQ1 hq) a
    calc ‖∑ v ∈ Finset.range V₀, ((∑ d' ∈ _, term (2 ^ v * d') : ℝ) : ℂ)‖
        ≤ ∑ v ∈ Finset.range V₀, ‖((∑ d' ∈ _, term (2 ^ v * d') : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ Finset.range V₀, (x / (Real.log x) ^ (A + 5) +
            ∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
                (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs),
              ‖(w (2 ^ v * d') : ℂ) * _‖) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [Complex.ofReal_sum]; exact hdecomp_v v hv
      _ = (V₀ : ℝ) * (x / (Real.log x) ^ (A + 5)) +
            ∑ v ∈ Finset.range V₀, ∑ d' ∈ _, ‖(w (2 ^ v * d') : ℂ) * _‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (Real.log x) ^ 2 * (x / (Real.log x) ^ (A + 5)) + C_corr * x / (Real.log x) ^ (A + 4) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hV₀_le2' (by positivity)) hcorr_bnd
      _ ≤ x / (Real.log x) ^ A + C_corr * x / (Real.log x) ^ A := by
          have h1 : (Real.log x) ^ 2 * (x / (Real.log x) ^ (A + 5)) ≤ x / (Real.log x) ^ A := by
            have hpow5 : (Real.log x) ^ (A + 5) = (Real.log x) ^ A * (Real.log x) ^ 5 := by
              rw [Real.rpow_add hlogx_pos]; congr 1; exact_mod_cast Real.rpow_natCast (Real.log x) 5
            rw [hpow5]
            have h25 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 5 := by
              have : (1 : ℝ) ≤ Real.log x := by linarith
              exact pow_le_pow_right₀ this (by decide)
            have heq : (Real.log x) ^ 2 * (x / ((Real.log x) ^ A * (Real.log x) ^ 5)) =
                (x / (Real.log x) ^ A) * ((Real.log x) ^ 2 / (Real.log x) ^ 5) := by ring
            rw [heq]
            exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ h25 (by positivity))
          have h2 : C_corr * x / (Real.log x) ^ (A + 4) ≤ C_corr * x / (Real.log x) ^ A :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          exact add_le_add h1 h2
      _ = (C_corr + 1) * x / (Real.log x) ^ A := by ring
  rw [hsplit1, hsplit2]
  have htri : |(∑ q ∈ S_low, term q) + ((∑ q ∈ S_hi_bigv, term q) + (∑ q ∈ S_hi_smv, term q))| ≤
      |∑ q ∈ S_low, term q| + |∑ q ∈ S_hi_bigv, term q| + |∑ q ∈ S_hi_smv, term q| := by
    have h1 := abs_add_le (∑ q ∈ S_low, term q) ((∑ q ∈ S_hi_bigv, term q) + (∑ q ∈ S_hi_smv, term q))
    have h2 := abs_add_le (∑ q ∈ S_hi_bigv, term q) (∑ q ∈ S_hi_smv, term q)
    linarith
  calc |(∑ q ∈ S_low, term q) + ((∑ q ∈ S_hi_bigv, term q) + (∑ q ∈ S_hi_smv, term q))|
      ≤ |∑ q ∈ S_low, term q| + |∑ q ∈ S_hi_bigv, term q| + |∑ q ∈ S_hi_smv, term q| := htri
    _ ≤ C_bv * x / (Real.log x) ^ A + x / (Real.log x) ^ A + (C_corr + 1) * x / (Real.log x) ^ A := by linarith
    _ ≤ (C_bv + C_corr + 3) * x / (Real.log x) ^ A := by
        have hnn : (0 : ℝ) ≤ x / (Real.log x) ^ A := by positivity
        have h1 : C_bv * x / (Real.log x) ^ A + x / (Real.log x) ^ A + (C_corr + 1) * x / (Real.log x) ^ A =
            (C_bv + C_corr + 2) * (x / (Real.log x) ^ A) := by ring
        have h2 : (C_bv + C_corr + 3) * x / (Real.log x) ^ A =
            (C_bv + C_corr + 3) * (x / (Real.log x) ^ A) := by ring
        rw [h1, h2]; nlinarith

end
end Bfi47

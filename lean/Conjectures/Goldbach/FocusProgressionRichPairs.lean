import Mathlib
import Conjectures.Goldbach.AtgShortLossLogSaving
import Conjectures.Goldbach.RedWeightedMultiplicity

theorem Conjectures.Goldbach.FocusProgressionRichPairs : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let H (n : ℕ) := Nat.sqrt n
  let l (n : ℕ) := Real.log n
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let W (n : ℕ) := Finset.Ico 1 (H n)
  let A (n j : ℕ) := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let rich (n j : ℕ) := (n:ℝ) ≤ 1000 * ((A n j).card:ℝ) * l n ^ 2
  exact Ev fun n => ∀ q : ℕ, 0 < q → (q:ℝ)^2 ≤ l n → ∀ a < q,
    let J := (W n).filter fun j => j % q = a ∧ rich n j
    H n ≤ 2*q*J.card) := by
  classical
  intro Ev H l S W A rich
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let Jw (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), Jw n f g t
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (Jw n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  let L (m : ℕ) := max (0:ℝ) (-(cutArc m)/(m:ℝ))
  obtain ⟨N0, _, hN0⟩ := Conjectures.Goldbach.AtgShortLossLogSaving
  obtain ⟨N1, hN1_40, hN1⟩ := Conjectures.Goldbach.AtgQuarterMixedSaving (1 / 10000 : ℝ) (by norm_num)
  obtain ⟨N2, _, hN2⟩ := Conjectures.Goldbach.AtgOriginResidualSaving (1 / 10000 : ℝ) (by norm_num)
  obtain ⟨N3, _, hN3⟩ := Conjectures.Goldbach.AtgResidualMajor
  have hpoint : ∀ m : ℕ, max 4000000 (max N1 (max N2 N3)) ≤ m → Even m →
      -(1 / 4 : ℝ) * (m : ℝ) ≤ cutArc m →
      (m : ℝ) ≤ 200 * ((S m).card : ℝ) * l m ^ 2 := by
    intro m hm heven hcut_m
    have hlarge : (4000000 : ℝ) ≤ m := by
      exact_mod_cast (show 4000000 ≤ m from (le_max_left _ _).trans hm)
    have hm123 : max N1 (max N2 N3) ≤ m := (le_max_right _ _).trans hm
    have hm1 : N1 ≤ m := (le_max_left _ _).trans hm123
    have hm2 : N2 ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm123
    have hm3 : N3 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm123
    have hm40 : 40003 ≤ m := hN1_40.trans hm1
    have hm_r : (40003 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm40
    have hfull_me : |∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J m AtgWheel.model AtgWheel.err t| ≤
        (1 / 10000 : ℝ) * (m : ℝ) := hN1 m hm1 heven
    have horig_ee : |∫ t in (0 : ℝ)..AtgWheel.r₀ m, AtgWheel.J m AtgWheel.err AtgWheel.err t| ≤
        (1 / 10000 : ℝ) * (m : ℝ) := hN2 m hm2 heven
    have hres_maj : -(8 / 100 : ℝ) * (m : ℝ) ≤ AtgWheel.arc m AtgWheel.err AtgWheel.err - cutArc m :=
      hN3 m hm3 heven
    have hfull_mm : (45 / 128 : ℝ) * (m : ℝ) - 32 ≤
        ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J m AtgWheel.model AtgWheel.model t := by
      have hcounts := (WT.counts m hm40 heven).2
      have hB : (m : ℝ) ≤ 10 * ((WT.B m).card : ℝ) + 90 := by
        exact_mod_cast (show m ≤ 10 * (WT.B m).card + 90 by omega)
      have hF_eq : (∫ t in (0 : ℝ)..(1 / 4 : ℝ), WT.F m t) =
          ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J m AtgWheel.model AtgWheel.model t := by
        apply intervalIntegral.integral_congr
        intro t _
        let P (x : ℕ) (t : ℝ) := Complex.exp (2 * Real.pi * Complex.I * x * t)
        have hw : AtgWheel.wave m AtgWheel.model t = ∑ x ∈ WT.A m, (15 / 4 : ℂ) * P x t := by
          unfold AtgWheel.wave AtgWheel.model WT.A P
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> simp
        change WT.F m t = (AtgWheel.wave m AtgWheel.model t * AtgWheel.wave m AtgWheel.model t *
          Complex.exp (-2 * Real.pi * Complex.I * m * t)).re
        rw [hw, Finset.sum_mul_sum, Finset.sum_mul, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_mul, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro y _
        let u : ℝ := 2 * Real.pi * (x + (y : ℝ) - m) * t
        have eq : (15 / 4 : ℂ) * P x t * (15 / 4 * P y t) * Complex.exp (-2 * Real.pi * Complex.I * m * t) =
            ((225 / 16 : ℝ) : ℂ) * Complex.exp ((u : ℂ) * Complex.I) := by
          unfold P u
          rw [show ∀ a b c : ℂ, 15 / 4 * a * (15 / 4 * b) * c = 225 / 16 * (a * b * c) by intros; ring,
            ← Complex.exp_add, ← Complex.exp_add]
          push_cast
          congr 2 <;> ring
        rw [eq, Complex.re_ofReal_mul]
        simp [WT.K, Complex.exp_re, u]
      have hval := WT.full m heven
      rw [hF_eq] at hval
      rw [hval]
      linarith only [hB]
    have hfull_split :
        (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J m AtgWheel.pr AtgWheel.pr t) =
        (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J m AtgWheel.model AtgWheel.model t) +
          2 * (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J m AtgWheel.model AtgWheel.err t) +
          (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J m AtgWheel.err AtgWheel.err t) := by
      have hw (t : ℝ) : AtgWheel.wave m AtgWheel.pr t =
          AtgWheel.wave m AtgWheel.model t + AtgWheel.wave m AtgWheel.err t := by
        unfold AtgWheel.wave AtgWheel.err
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by push_cast; ring
      have heq : AtgWheel.J m AtgWheel.pr AtgWheel.pr = fun t =>
          AtgWheel.J m AtgWheel.model AtgWheel.model t +
            2 * AtgWheel.J m AtgWheel.model AtgWheel.err t +
            AtgWheel.J m AtgWheel.err AtgWheel.err t := by
        ext t
        unfold AtgWheel.J
        rw [hw]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
        ring
      have ha := (AtgWheel.cont m AtgWheel.model AtgWheel.model).intervalIntegrable (0 : ℝ) (1 / 4 : ℝ)
        (μ := MeasureTheory.volume)
      have hb := (show Continuous (fun t => 2 * AtgWheel.J m AtgWheel.model AtgWheel.err t) from
        continuous_const.mul (AtgWheel.cont m AtgWheel.model AtgWheel.err)).intervalIntegrable
        (0 : ℝ) (1 / 4 : ℝ) (μ := MeasureTheory.volume)
      have hc := (AtgWheel.cont m AtgWheel.err AtgWheel.err).intervalIntegrable (0 : ℝ) (1 / 4 : ℝ)
        (μ := MeasureTheory.volume)
      rw [heq, intervalIntegral.integral_add (ha.add hb) hc, intervalIntegral.integral_add ha hb,
        intervalIntegral.integral_const_mul]
    have hee_split :
        (∫ t in (0 : ℝ)..AtgWheel.r₀ m, AtgWheel.J m AtgWheel.err AtgWheel.err t) +
          AtgWheel.arc m AtgWheel.err AtgWheel.err =
        ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J m AtgWheel.err AtgWheel.err t :=
      intervalIntegral.integral_add_adjacent_intervals
        ((AtgWheel.cont m AtgWheel.err AtgWheel.err).intervalIntegrable _ _)
        ((AtgWheel.cont m AtgWheel.err AtgWheel.err).intervalIntegrable _ _)
    have hcount := AtgWheel.redWeightedPairCount m (by omega : 6 ≤ m) heven
    have hme_lo := (abs_le.mp hfull_me).1
    have horig_lo := (abs_le.mp horig_ee).1
    have hmass : (m : ℝ) ≤ 200 * ∑ x ∈ S m, Real.log x * Real.log ((m - x : ℕ) : ℝ) := by
      linarith only [hlarge, hfull_mm, hme_lo, horig_lo, hres_maj, hcut_m, hfull_split, hee_split, hcount]
    have hUpper : (∑ x ∈ S m, Real.log x * Real.log ((m - x : ℕ) : ℝ)) ≤ (S m).card * l m ^ 2 := by
      calc
        ∑ x ∈ S m, Real.log x * Real.log ((m - x : ℕ) : ℝ)
            ≤ ∑ _x ∈ S m, l m ^ 2 := by
              apply Finset.sum_le_sum
              intro x hx
              have hx' := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
              rw [sq]
              exact mul_le_mul
                (Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast (show x ≤ m by omega)))
                (Real.log_le_log (by exact_mod_cast (show 0 < m - x by omega)) (by exact_mod_cast Nat.sub_le m x))
                (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m - x by omega)))
                (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))
        _ = (S m).card * l m ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [mul_assoc]
    exact hmass.trans (mul_le_mul_of_nonneg_left hUpper (by norm_num))
  let n₀ : ℕ := max (Nat.ceil (Real.exp 4096)) (max (61952 ^ 4) (max 4000000 (max N0 (max N1 (max N2 N3)))))
  refine ⟨n₀, le_trans (by decide : 40003 ≤ 4000000) ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))), ?_⟩
  intro n hn heven q hq hq2 a ha J
  have hexp : Real.exp 4096 ≤ (n : ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans hn))
  have hlog_ge : (4096 : ℝ) ≤ l n := by
    calc (4096 : ℝ) = Real.log (Real.exp 4096) := (Real.log_exp _).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos _) hexp
  have hlog_pos : 0 < l n := by linarith only [hlog_ge]
  have hn_pow : (61952 : ℝ) ^ 4 ≤ (n : ℝ) := by
    exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn_rest : max 4000000 (max N0 (max N1 (max N2 N3))) ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn_4m : 4000000 ≤ n := (le_max_left _ _).trans hn_rest
  have hn_N0 : N0 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_rest
  have hn_pt : max 4000000 (max N1 (max N2 N3)) ≤ n := by
    refine max_le hn_4m ?_
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hn_rest
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_eighth : l n ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
    have hu : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hn_pos _
    have h1 := Real.log_le_sub_one_of_pos hu
    rw [Real.log_rpow hn_pos] at h1
    linarith only [h1]
  have hlog2_sqrt : 968 * l n ^ 2 ≤ Real.sqrt (n : ℝ) := by
    have hu_nn : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := (Real.rpow_pos_of_pos hn_pos _).le
    have hsq : l n ^ 2 ≤ 64 * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by
      have := pow_le_pow_left₀ hlog_pos.le hlog_eighth 2
      linarith only [this]
    have hpow2 : ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hpow4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]
      norm_num
    have hu2 : (61952 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 61952 ^ 4) hn_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hlhs : ((61952 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = 61952 := by
        rw [← Real.rpow_natCast (61952 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 61952)]
        norm_num
      linarith only [this, hlhs]
    rw [hpow2] at hsq
    nlinarith only [hsq, hpow4, hu2]
  have hH_le_sqrt : (H n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' n
  have hbad_bound : (((W n).filter fun j => ¬ rich n j).card : ℝ) * l n ≤ 16 * (H n : ℝ) := by
    let bad := (W n).filter fun j => ¬ rich n j
    have hL_ge : ∀ j ∈ bad, (1 / 16 : ℝ) ≤ (L (n + 2 * j)) ^ 2 := by
      intro j hj
      have hjW : j ∈ W n := (Finset.mem_filter.mp hj).1
      have hnot : ¬ rich n j := (Finset.mem_filter.mp hj).2
      have hj_lt : j < H n := (Finset.mem_Ico.mp hjW).2
      have h2j_le_n : 2 * j ≤ n := by
        have h1 : H n * H n ≤ n := Nat.sqrt_le n
        have h2 : 2 ≤ H n := by
          rw [Nat.le_sqrt]
          omega
        nlinarith only [hj_lt, h1, h2]
      let m := n + 2 * j
      have hm_even : Even m := heven.add (even_two_mul j)
      have hm_ge : max 4000000 (max N1 (max N2 N3)) ≤ m := hn_pt.trans (Nat.le_add_right n (2 * j))
      have hcut_lt : cutArc m < -(1 / 4 : ℝ) * (m : ℝ) := by
        by_contra hge
        have hge' : -(1 / 4 : ℝ) * (m : ℝ) ≤ cutArc m := not_lt.mp hge
        have hm_low : (m : ℝ) ≤ 200 * ((S m).card : ℝ) * l m ^ 2 := hpoint m hm_ge hm_even hge'
        have hSm_card : (S m).card ≤ 2 * (A n j).card + 2 * H n := by
          let B := (Finset.Icc 3 (m / 2)).filter fun x => x.Prime ∧ (m - x).Prime
          have hS_sub : S m ⊆ B ∪ B.image (fun x => m - x) := by
            intro x hx
            have hx' := Finset.mem_filter.mp hx
            have hxb := Finset.mem_Icc.mp hx'.1
            by_cases hle : x ≤ m / 2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxb.1, hle⟩, hx'.2⟩)
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m - x, ?_, by omega⟩)
              obtain ⟨k, hk⟩ := hm_even
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx'.2.2, by rw [Nat.sub_sub_self (by omega)]; exact hx'.2.1⟩
          have hB_sub : B ⊆ A n j ∪ Finset.Ioc (n / 2) (n / 2 + j) := by
            intro x hx
            have hx' := Finset.mem_filter.mp hx
            have hxb := Finset.mem_Icc.mp hx'.1
            by_cases hle : x ≤ n / 2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxb.1, hle⟩, hx'.2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
          have h1 : (S m).card ≤ B.card + (B.image (fun x => m - x)).card :=
            (Finset.card_le_card hS_sub).trans (Finset.card_union_le _ _)
          have h2 : (B.image (fun x => m - x)).card ≤ B.card := Finset.card_image_le
          have h3 : B.card ≤ (A n j).card + (Finset.Ioc (n / 2) (n / 2 + j)).card :=
            (Finset.card_le_card hB_sub).trans (Finset.card_union_le _ _)
          have h4 : (Finset.Ioc (n / 2) (n / 2 + j)).card = j := by
            rw [Nat.card_Ioc]
            omega
          omega
        have hSm_r : ((S m).card : ℝ) ≤ 2 * ((A n j).card : ℝ) + 2 * (H n : ℝ) := by exact_mod_cast hSm_card
        have hlm_le : l m ≤ (11 / 10 : ℝ) * l n := by
          have hm2n : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show m ≤ 2 * n by omega)
          have hlog2 : Real.log 2 ≤ 1 := by
            linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc l m ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) hm2n
            _ = Real.log 2 + l n := Real.log_mul (by norm_num) hn_pos.ne'
            _ ≤ (11 / 10 : ℝ) * l n := by linarith only [hlog2, hlog_ge]
        have hlm_nn : 0 ≤ l m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
        have hlm2 : l m ^ 2 ≤ (121 / 100 : ℝ) * l n ^ 2 := by
          have := pow_le_pow_left₀ hlm_nn hlm_le 2
          linarith only [this]
        have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_add_right n (2 * j)
        have hH_err : 484 * (H n : ℝ) * l n ^ 2 ≤ (1 / 2 : ℝ) * (n : ℝ) := by
          have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          nlinarith only [hH_le_sqrt, hlog2_sqrt, hsqn]
        have hrich : rich n j := by
          dsimp only [rich]
          have hA_nn : (0 : ℝ) ≤ ((A n j).card : ℝ) * l n ^ 2 := by positivity
          have h1 : (n : ℝ) ≤ 200 * (2 * ((A n j).card : ℝ) + 2 * (H n : ℝ)) * ((121 / 100 : ℝ) * l n ^ 2) := by
            calc (n : ℝ) ≤ (m : ℝ) := hn_le_m
              _ ≤ 200 * ((S m).card : ℝ) * l m ^ 2 := hm_low
              _ ≤ 200 * (2 * ((A n j).card : ℝ) + 2 * (H n : ℝ)) * ((121 / 100 : ℝ) * l n ^ 2) := by
                  apply mul_le_mul
                  · linarith only [hSm_r]
                  · exact hlm2
                  · positivity
                  · positivity
          nlinarith only [h1, hH_err, hA_nn]
        exact hnot hrich
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hL_quarter : (1 / 4 : ℝ) ≤ L m := by
        refine le_trans ?_ (le_max_right (0 : ℝ) (-(cutArc m) / (m : ℝ)))
        rw [le_div_iff₀ hm_pos]
        linarith only [hcut_lt]
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hL_quarter 2
      linarith only [this]
    have hbad_sub : bad ⊆ Finset.range (H n) := by
      intro j hj
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
    have hsum_le : (bad.card : ℝ) * (1 / 16 : ℝ) ≤ (H n : ℝ) / l n := by
      calc (bad.card : ℝ) * (1 / 16 : ℝ)
          = ∑ _j ∈ bad, (1 / 16 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ bad, (L (n + 2 * j)) ^ 2 := Finset.sum_le_sum hL_ge
        _ ≤ ∑ j ∈ Finset.range (H n), (L (n + 2 * j)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hbad_sub (fun _ _ _ => sq_nonneg _)
        _ ≤ (H n : ℝ) / l n := hN0 n hn_N0 heven
    have hmul := mul_le_mul_of_nonneg_right hsum_le (show 0 ≤ 16 * l n by positivity)
    field_simp [hlog_pos.ne'] at hmul
    linarith only [hmul]
  let R := (W n).filter fun j => j % q = a
  let bad := (W n).filter fun j => ¬ rich n j
  have hR_lb : (H n - 1) / q ≤ R.card := by
    let f : ℕ → ℕ := fun i => if a = 0 then (i + 1) * q else i * q + a
    have hf_maps : ∀ i ∈ Finset.range ((H n - 1) / q), f i ∈ R := by
      intro i hi
      have hi_lt : i < (H n - 1) / q := Finset.mem_range.mp hi
      have hmul_le : (i + 1) * q ≤ H n - 1 :=
        (Nat.mul_le_mul_right q hi_lt).trans (Nat.div_mul_le_self (H n - 1) q)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_, ?_⟩
      · dsimp only [f]
        split_ifs with ha0
        · constructor
          · exact Nat.mul_pos (Nat.succ_pos i) hq
          · have hH1 : 1 ≤ H n := by
              rw [Nat.le_sqrt]
              omega
            omega
        · constructor
          · omega
          · have hH1 : 1 ≤ H n := by
              rw [Nat.le_sqrt]
              omega
            have : i * q + a < (i + 1) * q := by
              rw [add_mul, one_mul]
              omega
            omega
      · dsimp only [f]
        split_ifs with ha0
        · rw [ha0, Nat.mul_mod_left]
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha]
    have hf_inj : Set.InjOn f (Finset.range ((H n - 1) / q)) := by
      intro i _ j _ hij
      dsimp only [f] at hij
      split_ifs at hij with ha0
      · exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_right hq hij)
      · exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel hij)
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f hf_maps hf_inj
  have hH_le_R : H n ≤ q * R.card + q := by
    have hdiv : H n - 1 < q * ((H n - 1) / q + 1) := by
      rw [mul_add, mul_one, mul_comm]
      exact Nat.lt_div_mul_add hq
    have h1 : H n ≤ q * ((H n - 1) / q + 1) := by omega
    calc H n ≤ q * ((H n - 1) / q + 1) := h1
      _ ≤ q * (R.card + 1) := Nat.mul_le_mul_left q (Nat.add_le_add_right hR_lb 1)
      _ = q * R.card + q := by rw [mul_add, mul_one]
  have hR_le_Jb : R.card ≤ J.card + bad.card := by
    have hsub : R ⊆ J ∪ bad := by
      intro j hj
      have hjW : j ∈ W n := (Finset.mem_filter.mp hj).1
      have hmod : j % q = a := (Finset.mem_filter.mp hj).2
      by_cases hr : rich n j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjW, hmod, hr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjW, hr⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hq_small : (64 : ℝ) * (q : ℝ) ≤ l n := by
    have hsq : ((64 : ℝ) * (q : ℝ)) ^ 2 ≤ (l n) ^ 2 := by
      nlinarith only [hq2, hlog_ge]
    nlinarith only [hsq, hlog_pos, show (0 : ℝ) ≤ q by positivity]
  have hterm1 : (2 : ℝ) * (q : ℝ) * (bad.card : ℝ) ≤ (1 / 2 : ℝ) * (H n : ℝ) := by
    have hmul : (2 : ℝ) * (q : ℝ) * (bad.card : ℝ) * l n ≤ (1 / 2 : ℝ) * (H n : ℝ) * l n := by
      have hH_nn : (0 : ℝ) ≤ H n := by positivity
      calc (2 : ℝ) * (q : ℝ) * (bad.card : ℝ) * l n
          = (2 : ℝ) * (q : ℝ) * ((bad.card : ℝ) * l n) := by ring
        _ ≤ (2 : ℝ) * (q : ℝ) * (16 * (H n : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hbad_bound (by positivity)
        _ = (1 / 2 : ℝ) * ((64 : ℝ) * (q : ℝ)) * (H n : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * l n * (H n : ℝ) := by
            nlinarith only [hq_small, hH_nn]
        _ = (1 / 2 : ℝ) * (H n : ℝ) * l n := by ring
    exact le_of_mul_le_mul_right hmul hlog_pos
  have hterm2 : 4 * q ≤ H n := by
    rw [Nat.le_sqrt]
    have h1 : (4 * (q : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have hln_le : 16 * l n ≤ (n : ℝ) := by
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hsq_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hn_pos.le]
          linarith only [hn_pow]
        have hlog_ge1 : (1 : ℝ) ≤ l n := by linarith only [hlog_ge]
        nlinarith only [hlog2_sqrt, hsqn, hsq_ge, hlog_ge1]
      nlinarith only [hq2, hln_le]
    exact_mod_cast (show ((4 * q : ℕ) : ℝ) * ((4 * q : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; linarith only [h1])
  have hcast : (H n : ℝ) ≤ (q : ℝ) * (J.card : ℝ) + (q : ℝ) * (bad.card : ℝ) + (q : ℝ) := by
    exact_mod_cast (show H n ≤ q * J.card + q * bad.card + q by nlinarith only [hH_le_R, hR_le_Jb])
  have hterm2_r : (4 : ℝ) * (q : ℝ) ≤ (H n : ℝ) := by exact_mod_cast hterm2
  have hfinal_r : (H n : ℝ) ≤ (2 * q * J.card : ℝ) := by
    linarith only [hcast, hterm1, hterm2_r]
  exact_mod_cast hfinal_r

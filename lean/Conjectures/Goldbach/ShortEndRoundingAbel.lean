import Mathlib
import Conjectures.Goldbach.StrictFiberCarrier

open Finset ArithmeticFunction

noncomputable section
namespace RoundingEstimate

private def poly (x : ℝ) :=
  (-1633/192 : ℝ)*x + (4805/192 : ℝ)*x^2 + (-733/24 : ℝ)*x^3 + (625/48 : ℝ)*x^4

private def arg (x d : ℝ) := if 1 < x ∧ d ≤ x then 1 - Real.log d / Real.log x else 0

private theorem change_poly {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    |poly x - poly y| ≤ 203*(y-x) := by
  have h (n : ℕ) : y^n - x^n ≤ n*(y-x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_right
        (pow_le_one₀ (hx.trans hxy) hy (n := n)) (sub_nonneg.mpr hxy)
      have h2 := mul_le_mul_of_nonneg_right (hxy.trans hy)
        (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy n))
      rw [pow_succ,pow_succ,Nat.cast_succ]
      linarith only [h1,h2,ih]
  unfold poly
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  norm_num at h2 h3 h4
  rw [abs_le]
  constructor <;> linarith only [hxy,h2,h3,h4,pow_le_pow_left₀ hx hxy 2,
    pow_le_pow_left₀ hx hxy 3,pow_le_pow_left₀ hx hxy 4]

private theorem smooth {b x d : ℝ} (hb : 2 ≤ b) (hx : b ≤ x) (hu : x ≤ b+1)
    (hd : 1 ≤ d) (hle : d ≤ b) :
    |poly (arg b d) - poly (arg x d)| ≤ 203/(b * Real.log 2) := by
  have hbp : 1 < b := by linarith
  have hxp := hbp.trans_le hx
  have hxp' : 0 < x := by linarith
  have hbl := Real.log_pos hbp
  have hxl := Real.log_pos hxp
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hdl := Real.log_nonneg hd
  have hdb := Real.log_le_log (by linarith : 0 < d) hle
  have hb' : 0 < b := by linarith
  have hbx := Real.log_le_log hb' hx
  have h0 : 0 ≤ 1 - Real.log d / Real.log b :=
    sub_nonneg.mpr ((div_le_one hbl).mpr hdb)
  have h1 : 1 - Real.log d / Real.log x ≤ 1 := by
    simpa using sub_le_self (1:ℝ) (div_nonneg hdl hxl.le)
  have hm := sub_le_sub_left (div_le_div_of_nonneg_left hdl hbl hbx) (1:ℝ)
  rw [arg, arg,ite_eq_left ⟨hbp,hle⟩,ite_eq_left ⟨hxp,hle.trans hx⟩]
  refine (change_poly h0 hm h1).trans ?_
  have hlx := Real.log_le_log (by norm_num : (0:ℝ) < 2) (hb.trans hx)
  have hgap : Real.log x - Real.log b ≤ 1 / b := by
    rw [← Real.log_div (by linarith) hb'.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity : 0 < x/b)).trans
    field_simp
    linarith
  have ha := mul_le_mul_of_nonneg_right hdb (sub_nonneg.mpr hbx)
  have hc := hgap
  have hh := mul_le_mul_of_nonneg_left hlx hbl.le
  field_simp at hc ⊢
  nlinarith only [mul_le_mul_of_nonneg_right ha (mul_pos hb' hl).le,
    mul_le_mul_of_nonneg_right hc (mul_pos hbl hl).le,hh]

private theorem rounding {N R s d : ℕ} (hs : 0 < s) (hd : 0 < d)
    (hn : 6*s ≤ N) (hr : N ≤ 3*R) :
    |poly (arg ((R/s : ℕ) : ℝ) d) - poly (arg ((R:ℝ)/s) d)| ≤
      1218 / Real.log 2 * (s:ℝ) / N := by
  let b := R/s
  have hb : 2 ≤ b := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have hbp : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hsp : (0:ℝ) < s := by exact_mod_cast hs
  have hnp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hx : (b:ℝ) ≤ (R:ℝ)/s := Nat.cast_div_le
  have hu : (R:ℝ)/s < (b:ℝ)+1 := by
    rw [div_lt_iff₀ hsp]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hs).mp (show R/s < b+1 by exact Nat.lt_succ_self b)
  by_cases h : d ≤ b
  · refine (smooth hbp hx hu.le (d := d) (by exact_mod_cast hd) (by exact_mod_cast h)).trans ?_
    have hR : (R:ℝ) < (b+1:ℝ)*s := (div_lt_iff₀ hsp).mp hu
    have hr' : (N:ℝ) ≤ 3*R := by exact_mod_cast hr
    have hb' : 0 < (b:ℝ) := by linarith
    field_simp
    nlinarith
  have h1 : (b:ℝ)+1 ≤ d := by exact_mod_cast (show b+1 ≤ d by omega)
  have h2 : ¬(d:ℝ) ≤ b := by linarith
  have h3 : ¬(d:ℝ) ≤ (R:ℝ)/s := by linarith
  change |poly (arg (b:ℝ) d) - _| ≤ _
  simp only [arg,h2,h3,and_false,ite_false,sub_self,abs_zero]
  positivity

private theorem term {N R s d : ℕ} (hs : 0 < s) (hd : 0 < d)
    (hn : 6*s ≤ N) (hr : N ≤ 3*R) (w v z : ℝ) (hw : 0 ≤ w) (hv : w ≤ v) :
    let I := (if s*d ∣ R then z else 0) - 1/((s*d).totient:ℝ)
    let x := if 1 < R/s ∧ d ≤ R/s then 1 - Real.log d / Real.log ((R/s : ℕ) : ℝ) else 0
    |(moebius d : ℝ) * poly x * w * I -
      (moebius d : ℝ) * poly (arg ((R:ℝ)/s) d) * w * I| ≤
      1218 / Real.log 2 * v * s / N := by
  intro I x
  have hx : x = arg ((R/s : ℕ):ℝ) d := by simp [x,arg]
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hv' := hw.trans hv
  rw [hx, ← sub_mul, ← sub_mul, ← mul_sub]
  by_cases h : s*d ∣ R
  · have hsr := dvd_trans (dvd_mul_right s d) h
    rw [Nat.cast_div hsr (by positivity : (s:ℝ) ≠ 0), sub_self, mul_zero, zero_mul,
      zero_mul,abs_zero]
    positivity
  have hφ : (1:ℝ) ≤ (s*d).totient := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hs hd))
  have hi : |I| ≤ 1 := by
    simp only [I, h, ite_false, zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith : (0:ℝ) < (s*d).totient)]
    simpa only [one_mul] using hφ
  have hm : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hw]
  refine le_trans (mul_le_of_le_one_right (by positivity) hi) ?_
  refine le_trans (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hm |>.trans
    (rounding hs hd hn hr)) hv hw (by positivity)) ?_
  exact le_of_eq (by ring)

end RoundingEstimate

open RoundingEstimate MobiusActualBVCarrier

theorem Conjectures.Goldbach.ShortEndRoundingAbel : (∀ (N D : ℕ) (E : Finset ℕ),
  E ⊆ (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s^6 ∧ s^5 ≤ N) →
  let h : ℝ → ℝ := fun x => (-1633/192 : ℝ)*x + (4805/192 : ℝ)*x^2 + (-733/24 : ℝ)*x^3 + (625/48 : ℝ)*x^4
  let centralPrimes : Finset ℕ := ((Finset.range N).filter Nat.Prime).filter (fun p => N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p)
  let strictFiber : ℕ → Finset ℕ := fun s => (centralPrimes.filter (fun p => (N-p).minFac = s)).filter (fun p => ¬ s ∣ (N-p)/s)
  let actualModuli : Finset ℕ := E.biUnion fun s => (strictFiber s).biUnion fun q => (((N-q)/s).divisors.image (fun d => s*d))
  let boundedModuli : Finset ℕ := actualModuli.filter (fun k => k ≤ D)
  let correctionLastIndex : ℕ := (2 * N - 1) / 3 - N / 3 - 1
  let centralQuotientIndex : ℕ → ℕ → ℕ := fun s i => (N - (N/3+i+1)) / s
  let quotientLogArgument : ℕ → ℕ → ℝ := fun b d => if 1 < b ∧ d ≤ b then 1 - Real.log (d : ℝ) / Real.log (b : ℝ) else 0
  let centralReciprocalLog : ℕ → ℝ := fun i => 1 / Real.log ((N / 3 + i + 1 : ℕ) : ℝ)
  let centralMovingQuotientCoefficient : ℕ → ℕ → ℕ → ℝ := fun s d i => (ArithmeticFunction.moebius d : ℝ) * h (quotientLogArgument (centralQuotientIndex s i) d)
  let remainder : ℕ → ℕ := fun i => N - (N / 3 + i + 1)
  let unroundedLogArgument : ℝ → ℝ → ℝ := fun x d => if 1 < x ∧ d ≤ x then 1 - Real.log d / Real.log x else 0
  let unroundedCoefficient : ℕ → ℕ → ℕ → ℝ := fun s d i => (ArithmeticFunction.moebius d : ℝ) * h (unroundedLogArgument ((remainder i : ℝ) / (s : ℝ)) (d : ℝ))
  let bvPrimeWeight : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0
  let actualIncrement : ℕ → ℕ → ℝ := fun k i => (if k ∣ N - (N/3+i+1) then bvPrimeWeight (N/3+i+1) else 0) - 1/(k.totient:ℝ)
  let floorCorrectionModel : ℕ → ℕ → ℝ := fun s d => ∑ i ∈ Finset.range (correctionLastIndex + 1), (centralMovingQuotientCoefficient s d i * centralReciprocalLog i) * actualIncrement (s * d) i
  let realCorrectionModel : ℕ → ℕ → ℝ := fun s d => ∑ i ∈ Finset.range (correctionLastIndex + 1), (unroundedCoefficient s d i * centralReciprocalLog i) * actualIncrement (s * d) i
  let uniformRoundingConstant : ℝ := ((1218 : ℝ) / Real.log 2) * centralReciprocalLog 0
  |(∑ k ∈ boundedModuli, floorCorrectionModel k.minFac (k/k.minFac)) - (∑ k ∈ boundedModuli, realCorrectionModel k.minFac (k/k.minFac))| ≤ uniformRoundingConstant * (D:ℝ)^2) := by
  intro N D E hE h C F U B last idx arg0 recLog coeff rem rarg rcoeff w inc A R K
  have hk0 : 0 ≤ K := by
    have hn : (1:ℝ) ≤ ((N/3+0+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
    have := Real.log_nonneg hn
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold K recLog
    positivity
  have hb : B.card ≤ D := by
    have hh := (boundedModuli_subset_bv_range N D E hE).trans (filter_subset _ _)
    exact (card_le_card hh).trans (by simp)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ B, K * D := by
      apply sum_le_sum
      intro k hk
      have hpos := actualModuli_pos hE (mem_filter.mp hk).1
      have hkd : k ≤ D := (mem_filter.mp hk).2
      have hs := (mem_filter.mp (hE (boundedModuli_minFac_mem hE hk))).2
      let s := k.minFac
      have hsp : 0 < s := hs.1.pos
      have hsd : s ≤ D := (Nat.le_of_dvd hpos (Nat.minFac_dvd k)).trans hkd
      have hq := Nat.div_pos (Nat.le_of_dvd hpos (Nat.minFac_dvd k)) hsp
      have hn : 6*s ≤ N := by
        have he : 6 ≤ s^4 := (show 6 ≤ (2:ℕ)^4 by decide).trans
          (Nat.pow_le_pow_left hs.1.two_le _)
        exact (Nat.mul_le_mul_right s he).trans (by rw [← pow_succ]; exact hs.2.2)
      have hnp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hc : last+1 ≤ N := by unfold last; omega
      unfold A R
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ range (last+1), K * s / N := by
          apply sum_le_sum
          intro i hi
          rw [mem_range] at hi
          have hr : N ≤ 3*rem i := by unfold last at hi; unfold rem; omega
          have h0 : (1:ℝ) < ((N/3+0+1:ℕ):ℝ) := by
            exact_mod_cast (show 1 < N/3+0+1 by omega)
          have h1 := Real.log_pos h0
          have h2 := Real.log_le_log (zero_lt_one.trans h0)
            (show ((N/3+0+1:ℕ):ℝ) ≤ ((N/3+i+1:ℕ):ℝ) by
              exact_mod_cast (show N/3+0+1 ≤ N/3+i+1 by omega))
          exact term hsp hq hn hr (recLog i) (recLog 0) (w (N/3+i+1))
            (one_div_nonneg.mpr (h1.le.trans h2)) (one_div_le_one_div_of_le h1 h2)
        _ ≤ K * D := by
          rw [sum_const,card_range,nsmul_eq_mul]
          calc
            _ ≤ (N:ℝ)*(K * D / N) := by gcongr
            _ = _ := mul_div_cancel₀ _ hnp.ne'
    _ ≤ K * D^2 := by
      rw [sum_const,nsmul_eq_mul]
      calc
        _ ≤ (D:ℝ)*(K*D) := by gcongr
        _ = _ := by ring

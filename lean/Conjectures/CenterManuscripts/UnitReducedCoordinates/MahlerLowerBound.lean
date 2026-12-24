import Mathlib
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.SmythMain
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.DobrowolskiMain

namespace UnitReducedCoordinates

noncomputable abbrev pmahler := LehmerDobrowolski.mahler

/-! ### Explicit lower bound on `log (pmahler P)` for degrees `1..5` and non-reciprocal `P` -/

private lemma one_le_multiset_prod {s : Multiset ℝ} (h : ∀ x ∈ s, 1 ≤ x) : 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    nlinarith

lemma log_ge_of_exp_pow_le {a b : ℕ} {x : ℝ} (_hx : 0 < x) (hb : 0 < b)
    (h : (2.7182818286 : ℝ) ^ a ≤ x ^ b) :
    (a : ℝ) / (b : ℝ) ≤ Real.log x := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have he : Real.exp (a : ℝ) ≤ x ^ b := by
    rw [show (a : ℝ) = (a : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le a).trans h
  have hl := Real.log_le_log (Real.exp_pos a) he
  rw [Real.log_exp, Real.log_pow] at hl
  exact (div_le_iff₀ hb_pos).mpr (by linarith)

lemma log_le_of_le_exp_pow {a b : ℕ} {x : ℝ} (hx : 0 < x) (hb : 0 < b)
    (h : x ^ b ≤ (2.7182818283 : ℝ) ^ a) :
    Real.log x ≤ (a : ℝ) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have he : x ^ b ≤ Real.exp (a : ℝ) := by
    rw [show (a : ℝ) = (a : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact h.trans (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le a)
  have hl := Real.log_le_log (pow_pos hx b) he
  rw [Real.log_pow, Real.log_exp] at hl
  exact (le_div_iff₀ hb_pos).mpr (by linarith)

lemma not_isUnit_X_sub_C_int (c : ℤ) : ¬ IsUnit (Polynomial.X - Polynomial.C c : Polynomial ℤ) := by
  intro h
  have := Polynomial.degree_eq_zero_of_isUnit h
  rw [Polynomial.degree_X_sub_C] at this; norm_num at this

lemma not_isUnit_X_int : ¬ IsUnit (Polynomial.X : Polynomial ℤ) := Polynomial.not_isUnit_X

/-- Helper: `log (pmahler P) ≥ 0.28` for any non-reciprocal nonzero `P ∈ ℤ[X]` with `P.eval 0 ≠ 0`. -/
lemma log_mahler_ge_of_nonrecip (P : Polynomial ℤ) (hP : P ≠ 0) (hP0 : P.eval 0 ≠ 0)
    (h1 : ¬ ∀ k ≤ P.natDegree, P.coeff k = P.coeff (P.natDegree - k))
    (h2 : ¬ ∀ k ≤ P.natDegree, P.coeff k = -P.coeff (P.natDegree - k)) :
    0.28 ≤ Real.log (pmahler P) := by
  obtain ⟨θ₀, hθ1, hθeq, hsmyth⟩ := LehmerDobrowolski.smyth_mahler
  have hθ_ge : Real.exp 0.28 ≤ θ₀ := by
    have hlog1324 : (0.28 : ℝ) ≤ Real.log 1.324 := by
      have := log_ge_of_exp_pow_le (a := 7) (b := 25) (x := 1.324) (by norm_num) (by norm_num) (by norm_num)
      linarith
    have he : Real.exp 0.28 ≤ 1.324 := by
      calc Real.exp 0.28 ≤ Real.exp (Real.log 1.324) := Real.exp_le_exp.mpr hlog1324
        _ = 1.324 := Real.exp_log (by norm_num)
    have hθ_lb : 1.324 ≤ θ₀ := by
      by_contra hlt; push Not at hlt
      have h3 : θ₀ ^ 3 - θ₀ - 1 < 0 := by
        have hpos : 0 < θ₀ := by linarith
        have hf : (θ₀ - 1.324) * (θ₀ ^ 2 + 1.324 * θ₀ + (1.324 ^ 2 - 1)) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
        nlinarith
      linarith
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 0.28) (hθ_ge.trans (hsmyth P hP hP0 h1 h2))
  rwa [Real.log_exp] at hlog

/-- Helper: `pmahler P = 1` if every complex root of monic `P` has `‖z‖ ≤ 1`. -/
lemma mahler_eq_one_of_roots_le_one (P : Polynomial ℤ) (hPmon : P.Monic)
    (h : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 1) :
    pmahler P = 1 := by
  unfold pmahler LehmerDobrowolski.mahler
  rw [hPmon.leadingCoeff, Int.cast_one, norm_one, one_mul]
  have hgen : ∀ s : Multiset ℂ, (∀ z ∈ s, ‖z‖ ≤ 1) →
      (s.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod = 1 := by
    intro s; induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs; rw [Multiset.map_cons, Multiset.prod_cons,
        max_eq_left (hs a (Multiset.mem_cons_self a s)), one_mul]
      exact ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
  exact hgen _ h

/-- Helper: for monic irreducible `P ∈ ℤ[X]` of odd degree `≥ 3`, `P` cannot be reciprocal or anti-reciprocal. -/
lemma not_recip_of_odd_deg (P : Polynomial ℤ) (hPirr : Irreducible P)
    (hdeg : 3 ≤ P.natDegree) (hodd : Odd P.natDegree) :
    (¬ ∀ k ≤ P.natDegree, P.coeff k = P.coeff (P.natDegree - k)) ∧
    (¬ ∀ k ≤ P.natDegree, P.coeff k = -P.coeff (P.natDegree - k)) := by
  have hnot_root : ∀ c : ℤ, ¬ P.IsRoot c := fun c hr => by
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    rcases hPirr.isUnit_or_isUnit hq with hu | hu
    · exact not_isUnit_X_sub_C_int c hu
    · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hP0 : P.natDegree = 1 := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) (by
          intro h0; rw [h0, mul_zero] at hq; exact hPirr.ne_zero hq), Polynomial.natDegree_X_sub_C, hq0]
      omega
  rcases hodd with ⟨m, hm⟩
  constructor
  · intro h1; apply hnot_root (-1)
    change P.eval (-1) = 0; rw [Polynomial.eval_eq_sum_range]
    have hpair : ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (-1 : ℤ) ^ i =
        ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff (P.natDegree - i) * (-1 : ℤ) ^ (P.natDegree - i) := by
      simpa [Nat.succ_sub_succ_eq_sub] using
        (Finset.sum_range_reflect (fun i => P.coeff i * (-1 : ℤ) ^ i) (P.natDegree + 1)).symm
    have hneg : ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff (P.natDegree - i) * (-1 : ℤ) ^ (P.natDegree - i) =
        -∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (-1 : ℤ) ^ i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← h1 i hle]
      have hpar : (-1 : ℤ) ^ (P.natDegree - i) = -((-1 : ℤ) ^ i) := by
        have hsum_p : (-1 : ℤ) ^ (P.natDegree - i) * (-1 : ℤ) ^ i = (-1 : ℤ) ^ P.natDegree := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have hodd_p : (-1 : ℤ) ^ P.natDegree = -1 := by rw [hm, pow_add, pow_mul]; norm_num
        have hsq : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℤ) ^ (P.natDegree - i)
            = (-1 : ℤ) ^ (P.natDegree - i) * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ i) := by rw [hsq, mul_one]
          _ = ((-1 : ℤ) ^ (P.natDegree - i) * (-1 : ℤ) ^ i) * (-1 : ℤ) ^ i := by ring
          _ = -((-1 : ℤ) ^ i) := by rw [hsum_p, hodd_p]; ring
      rw [hpar]; ring
    omega
  · intro h2; apply hnot_root 1
    change P.eval 1 = 0; rw [Polynomial.eval_eq_sum_range]; simp only [one_pow, mul_one]
    have hpair : ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i =
        ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff (P.natDegree - i) := by
      simpa [Nat.succ_sub_succ_eq_sub] using
        (Finset.sum_range_reflect (fun i => P.coeff i) (P.natDegree + 1)).symm
    have hneg : ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff (P.natDegree - i) =
        -∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        linarith [h2 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    omega

/-- Helper: if `P` is irreducible of degree `≥ 2`, `P` cannot be anti-reciprocal. -/
lemma not_antirecip_of_irred (P : Polynomial ℤ) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree) :
    ¬ ∀ k ≤ P.natDegree, P.coeff k = -P.coeff (P.natDegree - k) := by
  intro h2
  have hroot : P.IsRoot 1 := by
    change P.eval 1 = 0; rw [Polynomial.eval_eq_sum_range]; simp only [one_pow, mul_one]
    have hpair : ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i =
        ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff (P.natDegree - i) := by
      simpa [Nat.succ_sub_succ_eq_sub] using
        (Finset.sum_range_reflect (fun i => P.coeff i) (P.natDegree + 1)).symm
    have hneg : ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff (P.natDegree - i) =
        -∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        linarith [h2 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    omega
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hPirr.isUnit_or_isUnit hq with hu | hu
  · exact not_isUnit_X_sub_C_int 1 hu
  · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hP1 : P.natDegree = 1 := by
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) (by
        intro h0; rw [h0, mul_zero] at hq; exact hPirr.ne_zero hq), Polynomial.natDegree_X_sub_C, hq0]
    omega

/-- If `z^2 - y * z + 1 = 0` with `y : ℝ` and `|y| ≤ 2`, then `‖z‖ = 1`. -/
lemma norm_eq_one_of_quad_real (z : ℂ) (y : ℝ) (hy : |y| ≤ 2) (hz : z ^ 2 - (y : ℂ) * z + 1 = 0) :
    ‖z‖ = 1 := by
  have hy2 : y ^ 2 ≤ 4 := by nlinarith [abs_le.mp hy]
  have hsq : (2 * z - (y : ℂ)) ^ 2 = ((y ^ 2 - 4 : ℝ) : ℂ) := by push_cast; linear_combination 4 * hz
  have hre : (2 * z.re - y) ^ 2 - (2 * z.im) ^ 2 = y ^ 2 - 4 := by
    have := congrArg Complex.re hsq
    simp [sq, Complex.mul_re] at this; linarith
  have him : 2 * (2 * z.re - y) * (2 * z.im) = 0 := by
    have := congrArg Complex.im hsq
    simp [sq, Complex.mul_im] at this; linarith
  have hns : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases mul_eq_zero.mp him with h0 | h0
    · have hr : 2 * z.re - y = 0 := by linarith
      have hi2 : z.im ^ 2 = 1 - y ^ 2 / 4 := by rw [hr] at hre; linarith
      have hr2 : z.re ^ 2 = y ^ 2 / 4 := by nlinarith
      linarith
    · have hi : z.im = 0 := by linarith
      have hr2 : (2 * z.re - y) ^ 2 = y ^ 2 - 4 := by rw [hi] at hre; linarith
      have hy4 : y ^ 2 = 4 := by nlinarith [sq_nonneg (2 * z.re - y)]
      have hr : 2 * z.re - y = 0 := by nlinarith
      nlinarith
  nlinarith [norm_nonneg z]

/-- If `z^2 - y * z + 1 = 0` with `z ≠ 0` and `y : ℂ`, then `y = z + z⁻¹` and `|y.im| ≤ |‖z‖ - ‖z‖⁻¹|`. -/
lemma abs_im_le_of_quad (z y : ℂ) (hz0 : z ≠ 0) (hz : z ^ 2 - y * z + 1 = 0) :
    y = z + z⁻¹ ∧ |y.im| ≤ |‖z‖ - ‖z‖⁻¹| := by
  have hy : y = z + z⁻¹ := by
    have h1 : y * z = z ^ 2 + 1 := by linear_combination -hz
    field_simp [hz0]; linear_combination h1
  refine ⟨hy, ?_⟩
  have him : y.im = z.im * (1 - (Complex.normSq z)⁻¹) := by
    rw [hy, Complex.add_im, Complex.inv_im]; ring
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [him, abs_mul, ← Complex.sq_norm z]
  calc |z.im| * |1 - (‖z‖ ^ 2)⁻¹|
      ≤ ‖z‖ * |1 - (‖z‖ ^ 2)⁻¹| := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (abs_nonneg _)
    _ = |‖z‖ * (1 - (‖z‖ ^ 2)⁻¹)| := by rw [abs_mul, abs_of_pos hr]
    _ = |‖z‖ - ‖z‖⁻¹| := by congr 1; field_simp [hr.ne']

lemma exists_quad_root_ge_one (y : ℂ) :
    ∃ α : ℂ, α ≠ 0 ∧ 1 ≤ ‖α‖ ∧ α ^ 2 - y * α + 1 = 0 := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C y * Polynomial.X + 1 : Polynomial ℂ).degree = 2 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · simp
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le y) (by norm_num)
    · rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · norm_num
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le y) (by norm_num)
  obtain ⟨α, hα_ev⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C y * Polynomial.X + 1)
    (by rw [hdeg]; norm_num)
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one] at hα_ev
  have hα_ne : α ≠ 0 := fun h0 => by simp [h0] at hα_ev
  by_cases h1 : 1 ≤ ‖α‖
  · exact ⟨α, hα_ne, h1, hα_ev⟩
  · refine ⟨α⁻¹, inv_ne_zero hα_ne, ?_, by field_simp [hα_ne]; linear_combination hα_ev⟩
    rw [norm_inv]; exact one_le_inv₀ (norm_pos_iff.mpr hα_ne) |>.mpr (not_le.mp h1).le

/-- Helper: `log (pmahler P) ≥ 0.18` for monic irreducible `P ∈ ℤ[X]` with `1 ≤ deg P ≤ 5` and `1 < pmahler P`. -/
lemma log_mahler_deg_le5 (P : Polynomial ℤ) (hPmon : P.Monic) (hPirr : Irreducible P)
    (hdeg_lo : 1 ≤ P.natDegree) (hdeg_hi : P.natDegree ≤ 5) (hM : 1 < pmahler P) :
    0.18 ≤ Real.log (pmahler P) := by
  have hnot_root_ge2 : ∀ (hd : 2 ≤ P.natDegree) (c : ℤ), ¬ P.IsRoot c := fun hd c hr => by
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    rcases hPirr.isUnit_or_isUnit hq with hu | hu
    · exact not_isUnit_X_sub_C_int c hu
    · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hP1 : P.natDegree = 1 := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) (by
          intro h0; rw [h0, mul_zero] at hq; exact hPirr.ne_zero hq), Polynomial.natDegree_X_sub_C, hq0]
      omega
  have hP0 : P.eval 0 ≠ 0 := by
    intro h0
    have hd_ge2 : 2 ≤ P.natDegree := by
      by_contra hlt; have hd1 : P.natDegree = 1 := by omega
      have := hPmon.leadingCoeff
      -- Actually if `P(0) = 0`, `X ∣ P`, so `P = X`, so `M(P) = 1`, contradicting `1 < pmahler P`!
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      simp only [map_zero, sub_zero] at hq
      rcases hPirr.isUnit_or_isUnit hq with hu | hu
      · exact not_isUnit_X_int hu
      · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hqlc : q.leadingCoeff = 1 := by
          have := congrArg Polynomial.leadingCoeff hq
          rw [hPmon.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at this
          exact this.symm
        have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
        have hq0_eq : q.coeff 0 = 1 := by rwa [Polynomial.leadingCoeff, hq0] at hqlc
        have hq1 : q = 1 := by rw [hqC, hq0_eq, map_one]
        have hPX : P = Polynomial.X := by rw [hq, hq1, mul_one]
        have hM1 : pmahler P = 1 := by
          rw [hPX]; exact mahler_eq_one_of_roots_le_one Polynomial.X Polynomial.monic_X (fun z hz => by
            rw [Polynomial.map_X, Polynomial.roots_X, Multiset.mem_singleton] at hz
            simp [hz])
        linarith
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    simp only [map_zero, sub_zero] at hq
    rcases hPirr.isUnit_or_isUnit hq with hu | hu
    · exact not_isUnit_X_int hu
    · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hqne : q ≠ 0 := fun hz => hPirr.ne_zero (by rw [hq, hz, mul_zero])
      have hP1 : P.natDegree = 1 := by
        rw [hq, Polynomial.natDegree_mul Polynomial.X_ne_zero hqne, Polynomial.natDegree_X, hq0]
      omega
  have hlog2 : (0.18 : ℝ) ≤ Real.log 2 := by
    have := log_ge_of_exp_pow_le (a := 1) (b := 2) (x := 2) (by norm_num) (by norm_num) (by norm_num)
    linarith
  by_cases hd1 : P.natDegree = 1
  · have hP_eq : P = Polynomial.X + Polynomial.C (P.coeff 0) := by
      ext k; match k with
      | 0 => simp
      | 1 =>
        have hlc : P.coeff 1 = 1 := by
          have := hPmon.leadingCoeff; rwa [Polynomial.leadingCoeff, hd1] at this
        rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_of_ne_zero (by omega), add_zero, hlc]
      | n + 2 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 2),
          Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
          Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
    have hc0_ne : P.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    have hc0_ge2 : 2 ≤ |P.coeff 0| := by
      by_contra hlt
      have h1 : |P.coeff 0| = 1 := by
        have := Int.one_le_abs hc0_ne; omega
      have hM1 := mahler_eq_one_of_roots_le_one P hPmon fun z hz => by
        have hev := Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hPmon.map _).ne_zero).mp hz)
        rw [hP_eq] at hev
        simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C] at hev
        rw [eq_neg_of_add_eq_zero_left hev, norm_neg]
        change ‖(P.coeff 0 : ℂ)‖ ≤ 1
        rw [Complex.norm_intCast]
        exact_mod_cast h1.le
      linarith
    have hr_mem : (-(P.coeff 0 : ℂ)) ∈ (P.map (Int.castRingHom ℂ)).roots := by
      rw [Polynomial.mem_roots (hPmon.map _).ne_zero, hP_eq]; simp
    have hM_ge2 : 2 ≤ pmahler P := by
      unfold pmahler LehmerDobrowolski.mahler
      rw [hPmon.leadingCoeff, Int.cast_one, norm_one, one_mul,
        ← Multiset.cons_erase hr_mem, Multiset.map_cons, Multiset.prod_cons]
      have hrest : 1 ≤ ((((P.map (Int.castRingHom ℂ)).roots.erase (-(P.coeff 0 : ℂ))).map
          (fun z : ℂ => max (1 : ℝ) ‖z‖))).prod :=
        one_le_multiset_prod fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact le_max_left 1 ‖z‖
      have hnorm : 2 ≤ max (1 : ℝ) ‖-(P.coeff 0 : ℂ)‖ := by
        rw [norm_neg, Complex.norm_intCast]
        exact le_trans (by exact_mod_cast hc0_ge2) (le_max_right _ _)
      nlinarith
    exact hlog2.trans (Real.log_le_log (by norm_num) hM_ge2)
  by_cases h1 : ∀ k ≤ P.natDegree, P.coeff k = P.coeff (P.natDegree - k)
  · have hdeg_even : Even P.natDegree := by
      by_contra hnot
      have hodd := Nat.not_even_iff_odd.mp hnot
      have hge3 : 3 ≤ P.natDegree := by rcases hodd with ⟨m, hm⟩; omega
      exact (not_recip_of_odd_deg P hPirr hge3 hodd).1 h1
    rcases (show P.natDegree = 2 ∨ P.natDegree = 4 by rcases hdeg_even with ⟨m, hm⟩; omega) with hdeg | hdeg
    · -- `d = 2`: `P = X^2 + b * X + 1`
      set b : ℤ := P.coeff 1
      have hc2 : P.coeff 2 = 1 := by
        have := hPmon.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg] at this
      have hc0 : P.coeff 0 = 1 := by
        have h10 := h1 0 (by omega); rw [hdeg, Nat.sub_zero, hc2] at h10; exact h10
      have hP_eq : P = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + 1 := by
        ext k; match k with
        | 0 => simp [hc0]
        | 1 =>
          rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            ite_eq_right (by omega), Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
            mul_one, zero_add, Polynomial.coeff_one, ite_eq_right (by omega), add_zero]
        | 2 =>
          rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            ite_eq_left rfl, Polynomial.coeff_C_mul, Polynomial.coeff_X_of_ne_one (by omega),
            mul_zero, add_zero, Polynomial.coeff_one, ite_eq_right (by omega), add_zero, hc2]
        | n + 3 =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 3),
            Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            ite_eq_right (by omega), Polynomial.coeff_C_mul, Polynomial.coeff_X_of_ne_one (by omega),
            mul_zero, add_zero, zero_add, Polynomial.coeff_one, ite_eq_right (by omega)]
      have hP_ev : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).eval z = z ^ 2 + (b : ℂ) * z + 1 := fun z => by
        rw [hP_eq]; simp
      by_cases hb : |b| ≤ 2
      · exfalso
        have hM1 := mahler_eq_one_of_roots_le_one P hPmon fun z hz => by
          have hev := Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hPmon.map _).ne_zero).mp hz)
          rw [hP_ev] at hev
          have hq : z ^ 2 - ((-b : ℝ) : ℂ) * z + 1 = 0 := by push_cast; linear_combination hev
          exact (norm_eq_one_of_quad_real z (-b) (by rw [abs_neg]; exact_mod_cast hb) hq).le
        linarith
      · push Not at hb
        have hb3 : (3 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast (show (3 : ℤ) ≤ |b| by omega)
        have hdp : 0 ≤ (b : ℝ) ^ 2 - 4 := by nlinarith [sq_abs (b : ℝ)]
        set r : ℝ := (|(b : ℝ)| + Real.sqrt ((b : ℝ) ^ 2 - 4)) / 2
        have hr2 : 2 ≤ r := by
          have hs : 1 ≤ Real.sqrt ((b : ℝ) ^ 2 - 4) := by
            rw [Real.le_sqrt (by norm_num) hdp]; nlinarith [sq_abs (b : ℝ)]
          dsimp [r]; linarith
        set z₀ : ℂ := if 0 ≤ b then -(r : ℂ) else (r : ℂ)
        have hz₀_mem : z₀ ∈ (P.map (Int.castRingHom ℂ)).roots := by
          rw [Polynomial.mem_roots (hPmon.map _).ne_zero, Polynomial.IsRoot.def, hP_ev]
          have hsq := Real.sq_sqrt hdp
          have hrq : r ^ 2 - |(b : ℝ)| * r + 1 = 0 := by
            dsimp [r]; linear_combination hsq / 4 - sq_abs (b : ℝ) / 4
          by_cases hbn : 0 ≤ b
          · simp only [z₀, ite_eq_left hbn]
            have hr' : r ^ 2 - (b : ℝ) * r + 1 = 0 := by
              rwa [abs_of_nonneg (show (0 : ℝ) ≤ b by exact_mod_cast hbn)] at hrq
            have hC : ((-r : ℝ) : ℂ) ^ 2 + (b : ℂ) * ((-r : ℝ) : ℂ) + 1 = 0 := by
              have hR : (-r) ^ 2 + (b : ℝ) * (-r) + 1 = 0 := by linarith
              exact_mod_cast hR
            simpa using hC
          · simp only [z₀, ite_eq_right hbn]
            have hr' : r ^ 2 + (b : ℝ) * r + 1 = 0 := by
              rw [abs_of_neg (show (b : ℝ) < 0 by exact_mod_cast (show b < 0 by omega))] at hrq; linarith
            exact_mod_cast hr'
        have hM_ge2 : 2 ≤ pmahler P := by
          unfold pmahler LehmerDobrowolski.mahler
          rw [hPmon.leadingCoeff, Int.cast_one, norm_one, one_mul,
            ← Multiset.cons_erase hz₀_mem, Multiset.map_cons, Multiset.prod_cons]
          have hrest : 1 ≤ ((((P.map (Int.castRingHom ℂ)).roots.erase z₀).map
              (fun z : ℂ => max (1 : ℝ) ‖z‖))).prod :=
            one_le_multiset_prod fun x hx => by
              rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact le_max_left 1 ‖z‖
          have hn : 2 ≤ max (1 : ℝ) ‖z₀‖ := by
            have : ‖z₀‖ = r := by dsimp [z₀]; split_ifs <;> simp [abs_of_nonneg (by linarith : 0 ≤ r)]
            rw [this]; exact hr2.trans (le_max_right _ _)
          nlinarith
        exact hlog2.trans (Real.log_le_log (by norm_num) hM_ge2)
    · -- `d = 4`: `P(X) = X^2 * R(X + X⁻¹)` where `R(Y) = Y^2 + a * Y + c`!
      set a : ℤ := P.coeff 1
      set c : ℤ := P.coeff 2 - 2
      have hc4 : P.coeff 4 = 1 := by
        have := hPmon.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg] at this
      have hc0 : P.coeff 0 = 1 := by have := h1 0 (by omega); rw [hdeg] at this; linarith
      have hc3 : P.coeff 3 = a := by have := h1 1 (by omega); rw [hdeg] at this; exact this.symm
      have hP_eval : ∀ z : ℂ, z ≠ 0 →
          (P.map (Int.castRingHom ℂ)).eval z =
            z ^ 2 * ((z + z⁻¹) ^ 2 + (a : ℂ) * (z + z⁻¹) + (c : ℂ)) := fun z hz0 => by
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, hdeg]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          hc0, hc3, hc4, show P.coeff 2 = c + 2 by omega, Int.coe_castRingHom]
        push_cast; field_simp [hz0]; ring
      have hR_ne : ∀ s : ℤ, s = 2 ∨ s = -2 → (s : ℝ) ^ 2 + (a : ℝ) * (s : ℝ) + (c : ℝ) ≠ 0 := by
        intro s hs h0
        apply hnot_root_ge2 (by omega) (s / 2)
        have hsd : (s / 2 : ℤ) = 1 ∨ (s / 2 : ℤ) = -1 := by rcases hs with rfl | rfl <;> norm_num
        have hne_s : ((s / 2 : ℤ) : ℂ) ≠ 0 := by rcases hsd with h | h <;> rw [h] <;> norm_num
        have hs_eq : ((s / 2 : ℤ) : ℂ) + ((s / 2 : ℤ) : ℂ)⁻¹ = (s : ℂ) := by
          rcases hs with rfl | rfl <;> norm_num
        have hev := hP_eval ((s / 2 : ℤ) : ℂ) hne_s
        rw [hs_eq, show (s : ℂ) ^ 2 + (a : ℂ) * (s : ℂ) + (c : ℂ) = 0 by exact_mod_cast h0, mul_zero] at hev
        have hC : ((P.eval (s / 2) : ℤ) : ℂ) = 0 := by
          simpa [Polynomial.eval_map, Polynomial.eval₂_at_intCast] using hev
        exact_mod_cast hC
      by_cases hdisc : a ^ 2 - 4 * c < 0
      · have hpos : (1 : ℝ) ≤ 4 * (c : ℝ) - (a : ℝ) ^ 2 := by exact_mod_cast (show (1 : ℤ) ≤ 4 * c - a ^ 2 by omega)
        set t : ℝ := Real.sqrt (4 * (c : ℝ) - (a : ℝ) ^ 2) / 2
        have ht_ge : (1 / 2 : ℝ) ≤ t := by
          have : 1 ≤ Real.sqrt (4 * (c : ℝ) - (a : ℝ) ^ 2) := by
            rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
          dsimp [t]; linarith
        set y : ℂ := ⟨-(a : ℝ) / 2, t⟩
        have hy_root : y ^ 2 + (a : ℂ) * y + (c : ℂ) = 0 := by
          have hsq : t ^ 2 = (4 * (c : ℝ) - (a : ℝ) ^ 2) / 4 := by
            dsimp [t]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
          apply Complex.ext
          · simp [sq, Complex.mul_re, y]; linarith
          · simp [sq, Complex.mul_im, y]; ring
        obtain ⟨α₀, hα₀_ne, hα₀_ge1, hα₀_q⟩ := exists_quad_root_ge_one y
        have hα₀_mem : α₀ ∈ (P.map (Int.castRingHom ℂ)).roots := by
          rw [Polynomial.mem_roots (hPmon.map _).ne_zero, Polynomial.IsRoot.def, hP_eval α₀ hα₀_ne,
            ← (abs_im_le_of_quad α₀ y hα₀_ne hα₀_q).1, hy_root, mul_zero]
        have hα₀_bar_ne : starRingEnd ℂ α₀ ≠ α₀ := fun hconj => by
          have hbar_q := congrArg (starRingEnd ℂ) hα₀_q
          simp only [map_add, map_sub, map_pow, map_mul, map_one, map_zero, hconj] at hbar_q
          have hy_eq : starRingEnd ℂ y = y :=
            sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hα₀_q - hbar_q :
              (starRingEnd ℂ y - y) * α₀ = 0)).resolve_right hα₀_ne)
          have him0 := congrArg Complex.im hy_eq; simp [y] at him0; linarith
        have hα₀_bar_mem : starRingEnd ℂ α₀ ∈ (P.map (Int.castRingHom ℂ)).roots.erase α₀ := by
          rw [Multiset.mem_erase_of_ne hα₀_bar_ne, Polynomial.mem_roots (hPmon.map _).ne_zero,
            Polynomial.IsRoot.def]
          have hconj := congrArg (starRingEnd ℂ)
            (Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hPmon.map _).ne_zero).mp hα₀_mem))
          rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at hconj ⊢
          simpa [map_sum, map_mul, map_pow, map_intCast] using hconj
        have hdiff : 1 / 2 ≤ ‖α₀‖ - ‖α₀‖⁻¹ := by
          have him := (abs_im_le_of_quad α₀ y hα₀_ne hα₀_q).2
          have hnn : 0 ≤ ‖α₀‖ - ‖α₀‖⁻¹ := by linarith [inv_le_one_of_one_le₀ hα₀_ge1]
          rw [show |y.im| = t by simp [y, abs_of_pos (by linarith : 0 < t)], abs_of_nonneg hnn] at him
          linarith
        have hα₀_lb : 1.25 ≤ ‖α₀‖ := by
          by_contra hlt; push Not at hlt
          have hinv : (0.8 : ℝ) < ‖α₀‖⁻¹ := (lt_inv_comm₀ (by norm_num) (by linarith)).mpr (by linarith)
          linarith
        have hM_ge : (1.25 : ℝ) ^ 2 ≤ pmahler P := by
          unfold pmahler LehmerDobrowolski.mahler
          rw [hPmon.leadingCoeff, Int.cast_one, norm_one, one_mul,
            ← Multiset.cons_erase hα₀_mem, ← Multiset.cons_erase hα₀_bar_mem,
            Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
          have hrest : 1 ≤ (((((P.map (Int.castRingHom ℂ)).roots.erase α₀).erase (starRingEnd ℂ α₀)).map
              (fun z : ℂ => max (1 : ℝ) ‖z‖))).prod :=
            one_le_multiset_prod fun x hx => by
              rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact le_max_left 1 ‖z‖
          have hn1 : 1.25 ≤ max (1 : ℝ) ‖α₀‖ := hα₀_lb.trans (le_max_right _ _)
          have hn2 : 1.25 ≤ max (1 : ℝ) ‖starRingEnd ℂ α₀‖ := by
            rw [Complex.norm_conj]; exact hα₀_lb.trans (le_max_right _ _)
          have h12 : (1.25 : ℝ) ^ 2 ≤ max (1 : ℝ) ‖α₀‖ * max (1 : ℝ) ‖starRingEnd ℂ α₀‖ := by
            rw [sq]; exact mul_le_mul hn1 hn2 (by norm_num) (by linarith)
          nlinarith
        have hlog125 : (0.18 : ℝ) ≤ Real.log ((1.25 : ℝ) ^ 2) := by
          have := log_ge_of_exp_pow_le (a := 9) (b := 50) (x := (1.25 : ℝ) ^ 2) (by norm_num) (by norm_num) (by norm_num)
          linarith
        exact hlog125.trans (Real.log_le_log (by norm_num) hM_ge)
      · push Not at hdisc
        have hdp : 0 ≤ (a : ℝ) ^ 2 - 4 * (c : ℝ) := by exact_mod_cast hdisc
        set y₁ : ℝ := (-(a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 - 4 * (c : ℝ))) / 2
        set y₂ : ℝ := (-(a : ℝ) - Real.sqrt ((a : ℝ) ^ 2 - 4 * (c : ℝ))) / 2
        have hR_fac : ∀ y : ℂ, y ^ 2 + (a : ℂ) * y + (c : ℂ) = (y - (y₁ : ℂ)) * (y - (y₂ : ℂ)) := fun y => by
          have hsq := Real.sq_sqrt hdp
          have hsC : (y₁ : ℂ) + (y₂ : ℂ) = -(a : ℂ) := by
            exact_mod_cast (show y₁ + y₂ = -(a : ℝ) by dsimp [y₁, y₂]; ring)
          have hpC : (y₁ : ℂ) * (y₂ : ℂ) = (c : ℂ) := by
            exact_mod_cast (show y₁ * y₂ = (c : ℝ) by dsimp [y₁, y₂]; nlinarith)
          linear_combination y * hsC - hpC
        have hsome_gt2 : 2 < |y₁| ∨ 2 < |y₂| := by
          by_contra hall; push Not at hall
          have hM1 := mahler_eq_one_of_roots_le_one P hPmon fun z hz => by
            have hev := Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hPmon.map _).ne_zero).mp hz)
            have hz0 : z ≠ 0 := fun h0 => by
              rw [h0] at hev
              have h00 : (P.coeff 0 : ℂ) = 0 := by simpa [Polynomial.eval_map, Polynomial.eval₂_at_intCast] using hev
              exact hP0 (by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact_mod_cast h00)
            rw [hP_eval z hz0, hR_fac] at hev
            rcases mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left (pow_ne_zero 2 hz0)) with hf | hf
            · have hq : z ^ 2 - (y₁ : ℂ) * z + 1 = 0 := by
                have := sub_eq_zero.mp hf; field_simp [hz0] at this; linear_combination this
              exact (norm_eq_one_of_quad_real z y₁ hall.1 hq).le
            · have hq : z ^ 2 - (y₂ : ℂ) * z + 1 = 0 := by
                have := sub_eq_zero.mp hf; field_simp [hz0] at this; linear_combination this
              exact (norm_eq_one_of_quad_real z y₂ hall.2 hq).le
          linarith
        have hM_ge : (1.25 : ℝ) ≤ pmahler P := by
          by_contra hlt; push Not at hlt
          have hbound_y : ∀ y : ℝ, y = y₁ ∨ y = y₂ → |y| < 2.05 := fun y hy => by
            obtain ⟨α, hα0, _, hαq⟩ := exists_quad_root_ge_one (y : ℂ)
            have hα_mem : ∀ z : ℂ, z ≠ 0 → z ^ 2 - (y : ℂ) * z + 1 = 0 →
                z ∈ (P.map (Int.castRingHom ℂ)).roots := fun z hz0 hzq => by
              rw [Polynomial.mem_roots (hPmon.map _).ne_zero, Polynomial.IsRoot.def, hP_eval z hz0, hR_fac,
                ← (abs_im_le_of_quad z (y : ℂ) hz0 hzq).1]
              rcases hy with rfl | rfl <;> simp
            have hnorm_le_M : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ pmahler P := fun z hz => by
              unfold pmahler LehmerDobrowolski.mahler
              rw [hPmon.leadingCoeff, Int.cast_one, norm_one, one_mul,
                ← Multiset.cons_erase hz, Multiset.map_cons, Multiset.prod_cons]
              have hrest : 1 ≤ ((((P.map (Int.castRingHom ℂ)).roots.erase z).map
                  (fun w : ℂ => max (1 : ℝ) ‖w‖))).prod :=
                one_le_multiset_prod fun x hx => by
                  rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩; exact le_max_left 1 ‖w‖
              have hmax := le_max_right (1 : ℝ) ‖z‖
              have hpos : 0 ≤ max (1 : ℝ) ‖z‖ := le_trans (by norm_num) (le_max_left 1 _)
              nlinarith
            have hn1 : ‖α‖ < 1.25 := (hnorm_le_M α (hα_mem α hα0 hαq)).trans_lt hlt
            have hn2 : ‖α⁻¹‖ < 1.25 := (hnorm_le_M α⁻¹ (hα_mem α⁻¹ (inv_ne_zero hα0) (by
              field_simp [hα0]; linear_combination hαq))).trans_lt hlt
            have h1 : |y| ≤ ‖α‖ + ‖α⁻¹‖ := by
              have := norm_add_le α α⁻¹
              rw [← (abs_im_le_of_quad α (y : ℂ) hα0 hαq).1, Complex.norm_real, Real.norm_eq_abs] at this
              exact this
            rw [norm_inv] at hn2 h1
            have hp : 0 < ‖α‖ := norm_pos_iff.mpr hα0
            have hgt : 0.8 < ‖α‖ := by linarith [(inv_lt_iff_one_lt_mul₀ hp).mp hn2]
            have : ‖α‖ * (‖α‖ + ‖α‖⁻¹) = ‖α‖ ^ 2 + 1 := by field_simp [hp.ne']
            nlinarith
          have hb1 : |y₁| < 2.05 := hbound_y y₁ (Or.inl rfl)
          have hb2 : |y₂| < 2.05 := hbound_y y₂ (Or.inr rfl)
          have hR_val : ∀ s : ℝ, s ^ 2 + (a : ℝ) * s + (c : ℝ) = (s - y₁) * (s - y₂) := fun s => by
            have := congrArg Complex.re (hR_fac (s : ℂ)); simpa [sq, Complex.mul_re] using this
          have hge_int : ∀ s : ℤ, s = 2 ∨ s = -2 → (1 : ℝ) ≤ |(s : ℝ) ^ 2 + (a : ℝ) * (s : ℝ) + (c : ℝ)| := by
            intro s hs
            exact_mod_cast Int.one_le_abs (show s ^ 2 + a * s + c ≠ 0 from fun h0 => hR_ne s hs (by exact_mod_cast h0))
          have hpair_bd : ∀ (y_big y_oth : ℝ), (y₁ = y_big ∧ y₂ = y_oth) ∨ (y₁ = y_oth ∧ y₂ = y_big) →
              2 < |y_big| → |y_big| < 2.05 → |y_oth| < 2.05 → False := by
            intro y_big y_oth hord hgt hbig hoth
            have hsym : ∀ s : ℝ, (s - y₁) * (s - y₂) = (s - y_big) * (s - y_oth) := fun s => by
              rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
            rcases lt_or_gt_of_ne (show y_big ≠ 0 by intro h0; rw [h0] at hgt; norm_num at hgt) with hneg | hpos
            · rw [abs_of_neg hneg] at hgt hbig
              have h1 : |-2 - y_big| < 0.05 := by rw [abs_lt]; constructor <;> linarith
              have h2 : |-2 - y_oth| < 4.05 := by rw [abs_lt]; constructor <;> linarith [abs_lt.mp hoth]
              have hlt1 : |((-2 : ℤ) : ℝ) ^ 2 + (a : ℝ) * ((-2 : ℤ) : ℝ) + (c : ℝ)| < 1 := by
                have := hR_val (-2); push_cast; rw [this, hsym (-2), abs_mul]
                nlinarith [abs_nonneg (-2 - y_big), abs_nonneg (-2 - y_oth)]
              linarith [hge_int (-2) (Or.inr rfl)]
            · rw [abs_of_pos hpos] at hgt hbig
              have h1 : |2 - y_big| < 0.05 := by rw [abs_lt]; constructor <;> linarith
              have h2 : |2 - y_oth| < 4.05 := by rw [abs_lt]; constructor <;> linarith [abs_lt.mp hoth]
              have hlt1 : |((2 : ℤ) : ℝ) ^ 2 + (a : ℝ) * ((2 : ℤ) : ℝ) + (c : ℝ)| < 1 := by
                have := hR_val 2; push_cast; rw [this, hsym 2, abs_mul]
                nlinarith [abs_nonneg (2 - y_big), abs_nonneg (2 - y_oth)]
              linarith [hge_int 2 (Or.inl rfl)]
          rcases hsome_gt2 with hgt | hgt
          · exact hpair_bd y₁ y₂ (Or.inl ⟨rfl, rfl⟩) hgt hb1 hb2
          · exact hpair_bd y₂ y₁ (Or.inr ⟨rfl, rfl⟩) hgt hb2 hb1
        have hlog125 : (0.18 : ℝ) ≤ Real.log 1.25 := by
          have := log_ge_of_exp_pow_le (a := 9) (b := 50) (x := 1.25) (by norm_num) (by norm_num) (by norm_num)
          linarith
        exact hlog125.trans (Real.log_le_log (by norm_num) hM_ge)
  · have h2 := not_antirecip_of_irred P hPirr (by omega)
    linarith [log_mahler_ge_of_nonrecip P hPmon.ne_zero hP0 h1 h2]

end UnitReducedCoordinates

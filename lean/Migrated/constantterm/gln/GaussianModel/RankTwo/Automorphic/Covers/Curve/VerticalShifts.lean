import GaussianModel.RankTwo.Automorphic.Covers.Defs

noncomputable section
namespace Automorphic.Curve
open GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors Complex ComplexConjugate MeasureTheory
variable {a b : ℝ → ℂ} {d e c c' y : ℝ} {P Q : Multiset ℝ} {ν ν' : ℝ → ℝ} {Λ Λ' : ℂ → ℂ}
private theorem shifted_lseries_term (x y : ℂ) (k : ℕ) (z : k ≠ 0) (τ : ℝ) (s : ℂ) : x * (y * exp (τ * Real.log k * I)) / (k : ℂ) ^ s = x * y / (k : ℂ) ^ (s - τ * I) := by have nz : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z; have em : exp (τ * Real.log k * I) = (k : ℂ) ^ ((τ : ℂ) * I) := (by rw [cpow_def_of_ne_zero nz, natCast_log, mul_comm (τ : ℂ) (log (k : ℂ)), mul_assoc]); rw [em, ← mul_assoc, cpow_sub _ _ nz, div_div_eq_mul_div]
theorem orderOne_mul (h : IsEntireOfOrderOne Λ) (k : IsEntireOfOrderOne Λ') (w : ℂ) : IsEntireOfOrderOne fun s => Λ (s - w) * Λ' s := by
  refine ⟨(h.1.comp (by fun_prop)).mul k.1, fun δ p => ?_⟩
  obtain ⟨A, a⟩ := h.2 _ (half_pos p)
  obtain ⟨B, b⟩ := k.2 _ (half_pos p)
  obtain ⟨C, c⟩ := rpow_le_add (K := (1 + ‖w‖) ^ (1 + δ / 2) + 1) (p := 1 + δ / 2) (q := 1 + δ) (by positivity) (by positivity) (by linarith)
  refine ⟨|A| * |B| * Real.exp C, fun s => (norm_mul_le_of_le ((a _).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)))
    ((b _).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)))).trans ?_⟩
  rw [mul_mul_mul_comm, mul_assoc (|A| * _), ← Real.exp_add, ← Real.exp_add]
  gcongr _ * Real.exp ?_
  refine le_trans ?_ (c _ (norm_nonneg s))
  rw [add_one_mul, ← Real.mul_rpow (by positivity) (by positivity)]
  gcongr <;> nlinarith [norm_sub_le s w, norm_nonneg s, norm_nonneg w]
private theorem shifted_pole (y τ t : ℝ) (m : ℕ) : (m : ℝ) * (2 * (y - 1 / 2) / ((y - 1 / 2) ^ 2 + t ^ 2)) = 2 * ((m : ℂ) * pole (t - τ) (up (y - τ * I)) * -I).re := by have e : up (y - τ * I) - (↑(t - τ) : ℂ) = -t - (y - 1 / 2 : ℂ) * I := (by unfold up; push_cast; linear_combination (τ : ℂ) * I_sq); rw [pole, e]; simp [normSq]; ring
theorem orderOne_one : IsEntireOfOrderOne 1 := ⟨differentiable_const 1, fun _ _ => ⟨1, fun _ => by simp; positivity⟩⟩
private theorem shifted_exp (s z X Y B A : ℂ) (r : ℕ) (l : 1 < s.re) : exp (r * (log s + log (s - 1)) + X + Y + B * z + A) * exp (-(B.im * I) * z - A) = (s * (s - 1)) ^ r * exp (X + Y + B.re * z) := by have e : exp (r * (log s + log (s - 1))) = (s * (s - 1)) ^ r := (by rw [exp_nat_mul, exp_add, exp_log (slitPlane_ne_zero (slit l).1), exp_log (slitPlane_ne_zero (slit l).2)]); rw [← e, ← exp_add, ← exp_add]; apply congrArg exp; linear_combination -z * re_add_im B
structure Counted (a : ℝ → ℂ) (d c : ℝ) (P : Multiset ℝ) (ν : ℝ → ℝ) : Prop where
  bound (ξ) : ‖a ξ‖ ≤ d
  completed : ∃ Λ, Completed a c P Λ
  count {y : ℝ} : 4 ≤ y → ∃ x, |x| ≤ 9 * d / y ∧ HasSum (fun t => ν t * (2 * (y - 1 / 2) / ((y - 1 / 2) ^ 2 + t ^ 2))) (2 * (c + (arch k1 a y).re + x))
set_option maxHeartbeats 400000 in private theorem shifted_primitive {n : ℝ → ℂ} (hn : Sparse n) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (mb : Measurable b) (hb : ∀ ξ, ‖b ξ‖ ≤ d) (r B : ℂ) (τ : ℝ) (first : ∀ s : ℂ, 1 < s.re → poles n (up (s - τ * I)) * -I = r * ((s - τ * I)⁻¹ + (s - τ * I - 1)⁻¹) - LSeries (LSeries.logMul (logCoeff a)) (s - τ * I) + arch k1 b s + B) : ∃ A : ℂ, ∀ s : ℂ, 1 < s.re → logProd n (up (s - τ * I)) = r * (log (s - τ * I) + log (s - τ * I - 1)) + LSeries (logCoeff a) (s - τ * I) + arch k0 b s + B * s + A := by have lt {s : ℂ} (l : 1 < s.re) : 1 < (s - τ * I).re := (by simpa); exact exists_const (fun s l => ((hn.hasDerivAt_logProd (up_im' (lt l))).comp _ (hasDerivAt_up _)).comp_sub_const s (τ * I)) fun s l => ((((((((hasDerivAt_id' _).clog (slit (lt l)).1).fun_add (((hasDerivAt_id' _).sub_const 1).clog (slit (lt l)).2)).const_mul r).fun_add (LSeries_hasDerivAt (abscissa_lt ha (lt l)))).comp_sub_const s (τ * I)).fun_add (hasDerivAt_archimedean_k0 mb hb (one_pos.trans l))).fun_add ((hasDerivAt_id' s).const_mul B)).congr_deriv (by rw [first s l]; ring)
theorem Counted.zero : Counted 0 0 0 0 0 := ⟨by simp, ⟨1, measurable_const, orderOne_one.1, orderOne_one.2, by simp, ⟨1, by simp⟩,
  by simp [logLocalFactorProduct, arch, LSeries, LSeries.term, logCoeff]⟩, by simp [arch, hasSum_zero]⟩
private theorem shifted_lseries (a : ℝ → ℂ) (τ : ℝ) (s : ℂ) : LSeries (logCoeff (fun ξ => a ξ * exp (τ * ξ * I))) s = LSeries (logCoeff a) (s - τ * I) := by unfold LSeries; refine tsum_congr fun k => ?_; obtain rfl | z := eq_or_ne k 0; rw [LSeries.term_zero, LSeries.term_zero]; rw [LSeries.term_of_ne_zero z, LSeries.term_of_ne_zero z]; exact shifted_lseries_term ((ArithmeticFunction.vonMangoldt k / Real.log k : ℝ) : ℂ) (a (Real.log k)) k z τ s
theorem Counted.add (h : Counted a d c P ν) (k : Counted b e c' Q ν') : Counted (a + b) (d + e) (c + c') (P + Q) (ν + ν') := by
  obtain ⟨Λ, u⟩ := h.completed
  obtain ⟨Λ', v⟩ := k.completed
  obtain ⟨ε, n, s⟩ := u.symm
  obtain ⟨ε', n', s'⟩ := v.symm
  have o := orderOne_mul ⟨u.entire, u.growth⟩ ⟨v.entire, v.growth⟩ 0
  simp only [sub_zero] at o
  have m := u.measurable.add v.measurable
  have le ξ : ‖(a + b) ξ‖ ≤ _ := norm_add_le_of_le (h.bound ξ) (k.bound ξ)
  refine ⟨le, ⟨_, m, o.1, o.2, fun s z => (mul_eq_zero.1 z).elim (u.riemann s) (v.riemann s),
    ⟨ε * ε', by simp [n, n'], fun z => by rw [s z, s' z, map_mul]; ring⟩, fun s l => ?_⟩, fun {y} l => ?_⟩
  · rw [u.eq s l, v.eq s l, mul_mul_mul_comm, ← exp_add, Multiset.map_add, Multiset.prod_add]
    have := logLocalFactorProduct_sub (a := a + b) m v.measurable le k.bound l
    rw [add_sub_cancel_right] at this
    rw [this]; congr 2; push_cast; ring
  obtain ⟨x, p, s⟩ := h.count l
  obtain ⟨x', q, t⟩ := k.count l
  refine ⟨x + x', by grw [abs_add_le, p, q]; exact le_of_eq (by ring), ?_⟩
  have pos : 0 < (y : ℂ).re := four_pos.trans_le l
  convert s.add t using 1
  · simp [add_mul]
  · simp only [arch, Pi.add_apply, add_mul, add_re,
      integral_add (dom_k1.integrable_mul u.measurable h.bound pos) (dom_k1.integrable_mul v.measurable k.bound pos)]; ring

theorem norm_primes_le (b : ∀ ξ, ‖a ξ‖ ≤ d) {s : ℂ} (l : 4 ≤ s.re) : ‖LSeries (LSeries.logMul (logCoeff a)) s‖ ≤ 6 * d / s.re := by
  have p := (norm_nonneg _).trans (b 0)
  refine (tsum_of_norm_bounded (hasSum_zeta_two.mul_left (2 * d / s.re)) fun n => ?_).trans (by
    grw [Real.pi_le_four]; rw [div_mul_eq_mul_div]; gcongr ?_ / _; linarith)
  obtain k | k := lt_or_ge n 2
  · interval_cases n <;> simp [LSeries.logMul]; positivity
  have k' : (2 : ℝ) ≤ n := mod_cast k
  have q := Real.log_pos (one_lt_two.trans_le k')
  have top : ‖LSeries.logMul (logCoeff a) n‖ ≤ n * (1 * d) := norm_mul_le_of_le (by
    rw [← natCast_log, Complex.norm_of_nonneg q.le]; exact Real.log_le_self n.cast_nonneg) (norm_mul_le_of_le (by
    rw [Complex.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg q.le), div_le_one q]; exact ArithmeticFunction.vonMangoldt_le_log) (b _))
  have low : s.re / 2 ≤ n ^ (s.re - (3 : ℕ)) := le_trans (by push_cast; linarith)
    ((one_add_mul_self_le_rpow_one_add (s := 1) (by simp) (by push_cast; linarith)).trans (Real.rpow_le_rpow (by simp) (by linarith) (by push_cast; linarith)))
  rw [Real.rpow_sub_natCast (by positivity), le_div_iff₀ (by positivity)] at low
  grw [LSeries.norm_term_eq, ite_eq_right (by omega), top, ← low]
  exact le_of_eq (by field_simp)
set_option maxHeartbeats 600000 in
theorem exists_shift {r : ℕ} {n : ℝ → ℕ} (h : Formula a d r fun t => n t) (le : r ≤ d) (τ : ℝ) :
    ∃ c, Counted (fun ξ => a ξ * exp (τ * ξ * I)) d c (.replicate r τ) fun t => n (t - τ) := by
  set b := fun ξ : ℝ => a ξ * exp (τ * ξ * I)
  have m : Measurable b := h.measurable.mul (by fun_prop)
  have bd ξ : ‖b ξ‖ ≤ d := by simpa [b, norm_exp] using h.bound ξ
  have lt {s : ℂ} (l : 1 < s.re) : 1 < (s - τ * I).re := by simpa
  obtain ⟨B₀, first⟩ := h.first
  obtain ⟨B₁, one⟩ := exists_const (fun s l => (hasDerivAt_archimedean_k1 h.measurable h.bound (one_pos.trans (lt l))).comp_sub_const s (τ * I)) fun s l =>
    (hasDerivAt_archimedean_k1 m bd (one_pos.trans l)).congr_deriv (congrArg (integral _) (funext fun ξ => by
      simp only [b, k2, show -(s - τ * I) * ξ = τ * ξ * I + -s * ξ by ring, exp_add]; ring))
  set B := B₀ + B₁
  obtain ⟨A, second⟩ := shifted_primitive h.sparse h.bound m bd (r : ℂ) B τ fun s l => by
    rw [first _ (lt l), one s l]
    dsimp only [B]
    ring

  have prod {u} := Sparse.product_eq_exp (n := fun t => n t) (u := u) h.sparse
  have o : IsEntireOfOrderOne fun s => product (fun t => n t) (up (s - τ * I)) * exp (-(B.im * I) * s - A) := by
    convert orderOne_mul (h.orderOne (-(B.im * I) * (τ * I) - A) (-(B.im * I))) orderOne_one (τ * I) using 2
    rw [Pi.one_apply, mul_one]; congr 2; ring
  refine ⟨B.re, bd, ⟨_, m, o.1, o.2, fun s z => by_contra fun off => by simp [prod (up_im (s := s - τ * I) (by simpa using off))] at z,
    ⟨exp (-A + conj A - B.im * I), by simp [norm_exp], fun s => ?_⟩, fun s l => ?_⟩, fun {y} l => ?_⟩
  · rw [map_mul, conj_product, ← exp_conj, show conj (up (1 - conj s - τ * I)) = up (s - τ * I) by simp [up, map_ofNat]; ring, mul_left_comm, ← exp_add]
    congr 2; simp; ring
  · have shift : LSeries (logCoeff b) s = LSeries (logCoeff a) (s - τ * I) :=
      shifted_lseries a τ s
    rw [prod (up_im' (lt l))]
    simp only [Int.cast_natCast, second s l, logLocalFactorProduct, shift,
      Multiset.map_replicate, Multiset.prod_replicate]
    exact shifted_exp (s - τ * I) s (LSeries (logCoeff a) (s - τ * I))
      (arch k0 b s) B A r (lt l)

  set s := y - τ * I
  have re : s.re = y := by simp [s]
  have sum := (hasSum_re ((h.sparse.summable_mul small_pole (up s)).hasSum.mul_right (-I))).mul_left 2
  have k : 1 < (y : ℂ).re := by rw [ofReal_re]; linarith
  rw [← poles, first _ (lt k), one _ k] at sum
  refine ⟨(r * (s⁻¹ + (s - 1)⁻¹) - LSeries (LSeries.logMul (logCoeff a)) s).re, ?_, ?_⟩
  · have u := re_le_norm s
    have v : y / 2 ≤ ‖s - 1‖ := le_trans (by simp [re]; linarith) (re_le_norm _)
    grw [abs_re_le_norm, norm_sub_le, norm_primes_le h.bound (re ▸ l), norm_mul, norm_add_le, norm_inv, norm_inv, ← v, ← re.ge.trans u, Complex.norm_natCast, le, re]
    exact le_of_eq (by field_simp; ring)
  convert (Equiv.subRight τ).hasSum_iff.2 sum using 1
  · exact funext fun t => shifted_pole y τ t (n (t - τ))
  · simp only [add_re, B, s]; ring

end Automorphic.Curve

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.

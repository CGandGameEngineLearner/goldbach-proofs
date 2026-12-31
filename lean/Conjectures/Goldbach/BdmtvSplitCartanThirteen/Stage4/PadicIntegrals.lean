import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Foundation 5: Iwasawa `log₇`, 7-Adic Product Formula, and Mordell-Weil Basis Logarithm Matrix

Builds on `Stage4/DiskSeries.lean` (convergent `ℤ_[7]` local parametrizations and tiny integrals
`intOmega`, `intEta` on all 11 residue disks `P0..P6, V0..V3`) to establish:
1. Convergent 7-adic logarithm `log7Unit` on `1 + 7 ℤ_[7]` with exact functional equation
   `log7Unit (u * v) = log7Unit u + log7Unit v` proved via elementary polynomial derivatives.
2. Full Iwasawa logarithm `log7 : ℚ_[7] → ℤ_[7]` and group homomorphism
   `log7Hom : ℚ_[7]ˣ →* Multiplicative ℤ_[7]` satisfying `log7 7 = 0`, `log7 (-1) = 0`,
   `log7 (x * y) = log7 x + log7 y`, `7 ∣ log7 x`, and the exact **7-adic product formula**
   on `ℚˣ` (`log7 (r) = ∑_{q ≠ 7} e_q * log7 q`).
3. Exact low-precision congruences for `log7` modulo `7^3` and `7^5`, including exact mod `7^5`
   values of `log7` on small integers `2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 17, 19`.
4. Power-series Hensel contraction lemma (`powerSeries_hensel_unique_root`) over `ℤ_[7]` and its
   application to the `Stage2/KhuriMakdisi.lean` `659 • D_k` readout quartics `fW_D1, fW_D2, fW_D4`,
   constructing `log7BasisMat : Matrix (Fin 3) (Fin 3) ℤ_[7]` with
   `det (log7BasisMat / 7) ≡ 1 (mod 7)`, invertibility of `log7BasisMat / 7` in
   `Matrix (Fin 3) (Fin 3) ℤ_[7]`, and Hecke `T₂` compatibility modulo `7^5`.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology

/-! ## Section 1: Convergent 7-Adic Logarithm on `1 + 7 ℤ_[7]` and Functional Equation -/

/-- `n`-th term `(-1)^n * (7 * a)^(n + 1) / (n + 1)` in `ℤ_[7]` of `log7 (1 + 7 * a)`. -/
noncomputable def log7OneAddTerm (a : ℤ_[7]) (n : ℕ) : ℤ_[7] :=
  (-1 : ℤ_[7]) ^ n * scaleDiv7Pow (n + 1) (Nat.succ_pos n) (a ^ (n + 1))

theorem summable_log7OneAddTerm (a : ℤ_[7]) : Summable (log7OneAddTerm a) := by
  refine Summable.of_norm_bounded summable_nat_mul_geom_seven_inv (fun n => ?_)
  unfold log7OneAddTerm
  rw [norm_mul]
  calc ‖(-1 : ℤ_[7]) ^ n‖ * ‖scaleDiv7Pow (n + 1) (Nat.succ_pos n) (a ^ (n + 1))‖
      ≤ 1 * (((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n + 1)) :=
        mul_le_mul (PadicInt.norm_le_one _)
          (norm_scaleDiv7Pow_le_linear_geom (n + 1) (Nat.succ_pos n) (a ^ (n + 1)))
          (norm_nonneg _) (by norm_num)
    _ = ((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n + 1) := one_mul _

/-- Convergent 7-adic logarithm `log7 (1 + 7 * a) = ∑' n, (-1)^n * (7 * a)^(n + 1) / (n + 1)` in `ℤ_[7]`. -/
noncomputable def log7OneAdd (a : ℤ_[7]) : ℤ_[7] :=
  ∑' n : ℕ, log7OneAddTerm a n

/-- Convergent 7-adic logarithm on principal units `u ≡ 1 (mod 7)` (extended by `0` outside). -/
noncomputable def log7Unit (u : ℤ_[7]) : ℤ_[7] :=
  @dite _ ((7 : ℤ_[7]) ∣ (u - 1)) (Classical.propDecidable _)
    (fun h => log7OneAdd (divSeven h)) (fun _ => 0)

theorem log7OneAdd_zero : log7OneAdd 0 = 0 := by
  unfold log7OneAdd
  have hfun : ∀ n : ℕ, log7OneAddTerm 0 n = 0 := fun n => by
    simp [log7OneAddTerm, zero_pow (Nat.succ_ne_zero n), scaleDiv7Pow_zero]
  simp_rw [hfun]
  exact tsum_zero

theorem log7Unit_one_add_seven_mul (a : ℤ_[7]) : log7Unit (1 + 7 * a) = log7OneAdd a := by
  have hd : (7 : ℤ_[7]) ∣ ((1 + 7 * a) - 1) := ⟨a, by ring⟩
  unfold log7Unit
  split_ifs with h
  · congr 1
    exact divSeven_unique (by ring)
  · exact absurd hd h

theorem log7Unit_one : log7Unit 1 = 0 := by
  have h := log7Unit_one_add_seven_mul 0
  simpa [log7OneAdd_zero] using h

theorem seven_dvd_log7OneAdd (a : ℤ_[7]) : (7 : ℤ_[7]) ∣ log7OneAdd a := by
  have h1 : (7 : ℤ_[7]) ^ 1 ∣ log7OneAdd a := by
    rw [← norm_le_seven_neg_pow_iff_dvd 1]
    refine norm_tsum_le_of_forall_norm_le (by positivity) (summable_log7OneAddTerm a) (fun n => ?_)
    have hd : (7 : ℤ_[7]) ^ 1 ∣ log7OneAddTerm a n :=
      dvd_mul_of_dvd_right
        (seven_pow_dvd_scaleDiv7Pow (k := n + 1) (N := 1) (Nat.succ_pos n) (by norm_num)
          (Nat.succ_pos n) (a ^ (n + 1))) _
    exact (norm_le_seven_neg_pow_iff_dvd 1 _).mpr hd
  simpa using h1

theorem seven_dvd_log7Unit (u : ℤ_[7]) : (7 : ℤ_[7]) ∣ log7Unit u := by
  unfold log7Unit
  split_ifs with h
  · exact seven_dvd_log7OneAdd (divSeven h)
  · exact dvd_zero 7

/-! ### Elementary Polynomial-Derivative Proof of `log7OneAdd (a + b + 7*a*b) = log7OneAdd a + log7OneAdd b` -/

private lemma padic_norm_sum_le_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℚ_[7])
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : ‖f a‖ ≤ B := hf a (Finset.mem_insert_self a s)
    have h2 : ‖∑ i ∈ s, f i‖ ≤ B := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ s, f i)).trans (max_le h1 h2)

private lemma poly_norm_coeff_add_le {p q : Polynomial ℚ_[7]} {A : ℝ}
    (hp : ∀ n, ‖p.coeff n‖ ≤ A) (hq : ∀ n, ‖q.coeff n‖ ≤ A) (n : ℕ) :
    ‖(p + q).coeff n‖ ≤ A := by
  rw [Polynomial.coeff_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hp n) (hq n))

private lemma poly_norm_coeff_sub_le {p q : Polynomial ℚ_[7]} {A : ℝ}
    (hp : ∀ n, ‖p.coeff n‖ ≤ A) (hq : ∀ n, ‖q.coeff n‖ ≤ A) (n : ℕ) :
    ‖(p - q).coeff n‖ ≤ A := by
  rw [Polynomial.coeff_sub]
  have hq' : ‖-q.coeff n‖ ≤ A := by rw [norm_neg]; exact hq n
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hp n) hq')

private lemma poly_norm_coeff_mul_le {p q : Polynomial ℚ_[7]} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ n, ‖p.coeff n‖ ≤ A) (hq : ∀ n, ‖q.coeff n‖ ≤ B) (n : ℕ) :
    ‖(p * q).coeff n‖ ≤ A * B := by
  rw [Polynomial.coeff_mul]
  refine padic_norm_sum_le_of_forall _ _ (mul_nonneg hA hB) fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hp x.1) (hq x.2) (norm_nonneg _) hA

private lemma poly_norm_coeff_pow_le_one {p : Polynomial ℚ_[7]} (hp : ∀ n, ‖p.coeff n‖ ≤ 1)
    (m n : ℕ) : ‖(p ^ m).coeff n‖ ≤ 1 := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ]
    simpa [mul_one] using poly_norm_coeff_mul_le (by norm_num) (by norm_num) ih hp n

private lemma poly_norm_coeff_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ_[7])
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, ∀ n, ‖(f i).coeff n‖ ≤ B) (n : ℕ) :
    ‖(∑ i ∈ s, f i).coeff n‖ ≤ B := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  exact padic_norm_sum_le_of_forall s (fun i => (f i).coeff n) hB fun i hi => hf i hi n

private noncomputable def polyLogTrunc (N : ℕ) (U : Polynomial ℚ_[7]) : Polynomial ℚ_[7] :=
  ∑ k ∈ Finset.range N,
    Polynomial.C ((-1 : ℚ_[7]) ^ k * ((k + 1 : ℕ) : ℚ_[7])⁻¹) * U ^ (k + 1)

private lemma deriv_polyLogTrunc (N : ℕ) (U : Polynomial ℚ_[7]) :
    (1 + U) * Polynomial.derivative (polyLogTrunc N U) =
      (1 - (-U) ^ N) * Polynomial.derivative U := by
  unfold polyLogTrunc
  rw [Polynomial.derivative_sum]
  have hterm : ∀ k : ℕ,
      Polynomial.derivative
        (Polynomial.C ((-1 : ℚ_[7]) ^ k * ((k + 1 : ℕ) : ℚ_[7])⁻¹) * U ^ (k + 1)) =
      (-U) ^ k * Polynomial.derivative U := by
    intro k
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
    have hk0 : ((k + 1 : ℕ) : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hmul :
        Polynomial.C ((-1 : ℚ_[7]) ^ k * ((k + 1 : ℕ) : ℚ_[7])⁻¹) *
          (Polynomial.C ((k + 1 : ℕ) : ℚ_[7]) * U ^ k * Polynomial.derivative U) =
        Polynomial.C ((-1 : ℚ_[7]) ^ k * (((k + 1 : ℕ) : ℚ_[7])⁻¹ * ((k + 1 : ℕ) : ℚ_[7]))) *
          U ^ k * Polynomial.derivative U := by
      simp only [map_mul]; ring
    rw [Nat.add_sub_cancel, hmul, inv_mul_cancel₀ hk0, mul_one, map_pow, map_neg, map_one,
      ← mul_pow, neg_one_mul]
  simp_rw [hterm, ← Finset.sum_mul]
  have hgeom := geom_sum_mul (-U) N
  have h1U : (1 + U) = -((-U) - 1) := by ring
  calc (1 + U) * ((∑ k ∈ Finset.range N, (-U) ^ k) * Polynomial.derivative U)
      = -((∑ k ∈ Finset.range N, (-U) ^ k) * ((-U) - 1)) * Polynomial.derivative U := by
        rw [h1U]; ring
    _ = -((-U) ^ N - 1) * Polynomial.derivative U := by rw [hgeom]
    _ = (1 - (-U) ^ N) * Polynomial.derivative U := by ring

private lemma poly_coeff_eq_zero_of_one_add_mul_eq_zero {Q P : Polynomial ℚ_[7]} {N : ℕ}
    (hQ0 : Q.coeff 0 = 0)
    (hmul : ∀ k < N, ((1 + Q) * P).coeff k = 0) :
    ∀ k < N, P.coeff k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have h0 := hmul k hk
    rw [add_mul, one_mul, Polynomial.coeff_add] at h0
    have hQP : (Q * P).coeff k = 0 := by
      rw [Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q.coeff i * P.coeff j)]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hi0 : i = 0
      · rw [hi0, hQ0, zero_mul]
      · have hsub : k - i < k := by omega
        rw [ih (k - i) hsub (lt_trans hsub hk), mul_zero]
    rw [hQP, add_zero] at h0
    exact h0

private lemma poly_coeff_zero_of_X_dvd {P : Polynomial ℚ_[7]} {k : ℕ}
    (hdvd : Polynomial.X ^ k ∣ P) : ∀ j < k, P.coeff j = 0 := by
  rcases hdvd with ⟨R, rfl⟩
  intro j hj
  rw [Polynomial.coeff_X_pow_mul']
  simp [not_le_of_gt hj]

private lemma polyLogTrunc_coeff_zero {N : ℕ} {U : Polynomial ℚ_[7]} (hU0 : U.coeff 0 = 0) :
    (polyLogTrunc N U).coeff 0 = 0 := by
  unfold polyLogTrunc
  rw [← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, hU0,
    zero_pow (Nat.succ_ne_zero k), mul_zero]

private lemma polyLogTrunc_norm_coeff_le {N : ℕ} {U : Polynomial ℚ_[7]}
    (hU : ∀ n, ‖U.coeff n‖ ≤ 1) (n : ℕ) :
    ‖(polyLogTrunc N U).coeff n‖ ≤ (N : ℝ) := by
  unfold polyLogTrunc
  refine poly_norm_coeff_sum_le (Finset.range N) _ (Nat.cast_nonneg N) (fun k hk m => ?_) n
  rw [Polynomial.coeff_C_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hk_lt : k < N := Finset.mem_range.mp hk
  have hkinv : ‖(((k + 1 : ℕ) : ℚ_[7])⁻¹)‖ ≤ (N : ℝ) :=
    (padic_norm_natCast_inv_le (k + 1) (Nat.succ_pos k)).trans (by exact_mod_cast (show k + 1 ≤ N by omega))
  calc ‖(((k + 1 : ℕ) : ℚ_[7])⁻¹)‖ * ‖(U ^ (k + 1)).coeff m‖
      ≤ (N : ℝ) * 1 := mul_le_mul hkinv (poly_norm_coeff_pow_le_one hU (k + 1) m) (norm_nonneg _) (Nat.cast_nonneg N)
    _ = (N : ℝ) := mul_one _

private lemma eval_seven_polyLogTrunc (N : ℕ) (c : ℤ_[7]) (U : Polynomial ℚ_[7])
    (hU : Polynomial.eval (7 : ℚ_[7]) U = (c : ℚ_[7]) * 7) :
    Polynomial.eval (7 : ℚ_[7]) (polyLogTrunc N U) =
      ∑ k ∈ Finset.range N, (log7OneAddTerm c k : ℚ_[7]) := by
  unfold polyLogTrunc
  change Polynomial.evalRingHom (7 : ℚ_[7]) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change Polynomial.eval (7 : ℚ_[7]) _ = _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hU]
  unfold log7OneAddTerm
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_one,
    coe_scaleDiv7Pow]
  rw [mul_pow, div_eq_mul_inv]
  ring

private lemma tendsto_coe_log7OneAdd (c : ℤ_[7]) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (log7OneAddTerm c k : ℚ_[7])) atTop
      (nhds (log7OneAdd c : ℚ_[7])) := by
  have hsum : HasSum (log7OneAddTerm c) (log7OneAdd c) := (summable_log7OneAddTerm c).hasSum
  let hcoe_hom : ℤ_[7] →+ ℚ_[7] :=
    { toFun := (↑·), map_zero' := PadicInt.coe_zero, map_add' := PadicInt.coe_add }
  have hcoe_cont : Continuous hcoe_hom :=
    Isometry.continuous fun x y => by
      simp only [edist_dist, dist_eq_norm, PadicInt.norm_def]
      rfl
  have hsum_q : HasSum (fun k => (log7OneAddTerm c k : ℚ_[7])) (log7OneAdd c : ℚ_[7]) :=
    hsum.map hcoe_hom hcoe_cont
  exact hsum_q.tendsto_sum_nat

/-- **Fundamental Functional Equation of `log7OneAdd`**:
  `(1 + 7*a) * (1 + 7*b) = 1 + 7*(a + b + 7*a*b)` implies
  `log7OneAdd (a + b + 7 * a * b) = log7OneAdd a + log7OneAdd b`. -/
theorem log7OneAdd_add_mul (a b : ℤ_[7]) :
    log7OneAdd (a + b + 7 * a * b) = log7OneAdd a + log7OneAdd b := by
  let U1 : Polynomial ℚ_[7] := Polynomial.C (a : ℚ_[7]) * Polynomial.X
  let U2 : Polynomial ℚ_[7] := Polynomial.C (b : ℚ_[7]) * Polynomial.X
  let U3 : Polynomial ℚ_[7] := U1 + U2 + U1 * U2
  have hU1_norm : ∀ n, ‖U1.coeff n‖ ≤ 1 := fun n => by
    simp only [U1, Polynomial.coeff_C_mul_X]
    split_ifs
    · rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one a
    · simp
  have hU2_norm : ∀ n, ‖U2.coeff n‖ ≤ 1 := fun n => by
    simp only [U2, Polynomial.coeff_C_mul_X]
    split_ifs
    · rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one b
    · simp
  have hU3_norm : ∀ n, ‖U3.coeff n‖ ≤ 1 := fun n =>
    poly_norm_coeff_add_le
      (poly_norm_coeff_add_le hU1_norm hU2_norm)
      (by simpa [mul_one] using poly_norm_coeff_mul_le (by norm_num) (by norm_num) hU1_norm hU2_norm) n
  have hU1_dvd : Polynomial.X ∣ U1 := dvd_mul_left _ _
  have hU2_dvd : Polynomial.X ∣ U2 := dvd_mul_left _ _
  have hU3_dvd : Polynomial.X ∣ U3 :=
    dvd_add (dvd_add hU1_dvd hU2_dvd) (dvd_mul_of_dvd_left hU1_dvd U2)
  have hU1_0 : U1.coeff 0 = 0 := by simp [U1]
  have hU2_0 : U2.coeff 0 = 0 := by simp [U2]
  have hU3_0 : U3.coeff 0 = 0 := by
    have := poly_coeff_zero_of_X_dvd (k := 1) (by simpa using hU3_dvd) 0 (by norm_num)
    exact this
  let D : ℕ → Polynomial ℚ_[7] := fun N =>
    polyLogTrunc N U3 - polyLogTrunc N U1 - polyLogTrunc N U2
  have hD_zero_le : ∀ N : ℕ, ∀ j ≤ N, (D N).coeff j = 0 := by
    intro N
    have h13 : (1 + U3) = (1 + U1) * (1 + U2) := by simp only [U3]; ring
    have hdU3 : Polynomial.derivative U3 =
        (1 + U2) * Polynomial.derivative U1 + (1 + U1) * Polynomial.derivative U2 := by
      simp only [U3, Polynomial.derivative_add, Polynomial.derivative_mul]
      ring
    have hprod_deriv : (1 + U3) * Polynomial.derivative (D N) =
        -(-U3) ^ N * Polynomial.derivative U3
        + (1 + U2) * (-U1) ^ N * Polynomial.derivative U1
        + (1 + U1) * (-U2) ^ N * Polynomial.derivative U2 := by
      have hdD : Polynomial.derivative (D N) =
          Polynomial.derivative (polyLogTrunc N U3)
          - Polynomial.derivative (polyLogTrunc N U1)
          - Polynomial.derivative (polyLogTrunc N U2) := by
        simp only [D, Polynomial.derivative_sub]
      rw [hdD]
      have h3 := deriv_polyLogTrunc N U3
      have h1 := deriv_polyLogTrunc N U1
      have h2 := deriv_polyLogTrunc N U2
      calc (1 + U3) * (Polynomial.derivative (polyLogTrunc N U3)
              - Polynomial.derivative (polyLogTrunc N U1)
              - Polynomial.derivative (polyLogTrunc N U2))
          = (1 + U3) * Polynomial.derivative (polyLogTrunc N U3)
            - (1 + U2) * ((1 + U1) * Polynomial.derivative (polyLogTrunc N U1))
            - (1 + U1) * ((1 + U2) * Polynomial.derivative (polyLogTrunc N U2)) := by
              rw [h13]; ring
        _ = (1 - (-U3) ^ N) * Polynomial.derivative U3
            - (1 + U2) * ((1 - (-U1) ^ N) * Polynomial.derivative U1)
            - (1 + U1) * ((1 - (-U2) ^ N) * Polynomial.derivative U2) := by rw [h3, h1, h2]
        _ = -(-U3) ^ N * Polynomial.derivative U3
            + (1 + U2) * (-U1) ^ N * Polynomial.derivative U1
            + (1 + U1) * (-U2) ^ N * Polynomial.derivative U2 := by
              rw [hdU3]; ring
    have hXN_dvd : Polynomial.X ^ N ∣ (1 + U3) * Polynomial.derivative (D N) := by
      rw [hprod_deriv]
      have hd1 : Polynomial.X ^ N ∣ (-U1) ^ N := pow_dvd_pow_of_dvd (dvd_neg.mpr hU1_dvd) N
      have hd2 : Polynomial.X ^ N ∣ (-U2) ^ N := pow_dvd_pow_of_dvd (dvd_neg.mpr hU2_dvd) N
      have hd3 : Polynomial.X ^ N ∣ (-U3) ^ N := pow_dvd_pow_of_dvd (dvd_neg.mpr hU3_dvd) N
      exact dvd_add
        (dvd_add
          (dvd_mul_of_dvd_left (dvd_neg.mpr hd3) _)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 _) _))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 _) _)
    have hderiv_zero : ∀ k < N, (Polynomial.derivative (D N)).coeff k = 0 :=
      poly_coeff_eq_zero_of_one_add_mul_eq_zero hU3_0 (poly_coeff_zero_of_X_dvd hXN_dvd)
    intro j hj
    cases j with
    | zero =>
      simp only [D, Polynomial.coeff_sub,
        polyLogTrunc_coeff_zero hU1_0, polyLogTrunc_coeff_zero hU2_0,
        polyLogTrunc_coeff_zero hU3_0, sub_self]
    | succ k =>
      have hk : k < N := by omega
      have hdk := hderiv_zero k hk
      rw [Polynomial.coeff_derivative] at hdk
      have hk0 : ((k : ℚ_[7]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      exact (mul_eq_zero.mp hdk).resolve_right hk0
  have hD_norm : ∀ N : ℕ, ‖Polynomial.eval (7 : ℚ_[7]) (D N)‖ ≤
      ((N + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (N + 1) := by
    intro N
    have hD_coeff : ∀ j, ‖(D N).coeff j‖ ≤ (N : ℝ) := fun j =>
      poly_norm_coeff_sub_le
        (poly_norm_coeff_sub_le
          (polyLogTrunc_norm_coeff_le hU3_norm) (polyLogTrunc_norm_coeff_le hU1_norm))
        (polyLogTrunc_norm_coeff_le hU2_norm) j
    rw [Polynomial.eval_eq_sum_range]
    refine padic_norm_sum_le_of_forall _ _ (by positivity) fun j _ => ?_
    by_cases hj : j ≤ N
    · rw [hD_zero_le N j hj, zero_mul, norm_zero]
      positivity
    · have hjN : N + 1 ≤ j := by omega
      rw [norm_mul, padic_norm_seven_pow]
      have hpow : (7 : ℝ) ^ (-(j : ℤ)) ≤ ((7 : ℝ)⁻¹) ^ (N + 1) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        exact pow_le_pow_of_le_one (a := (7 : ℝ)⁻¹) (by positivity) (by norm_num) hjN
      calc ‖(D N).coeff j‖ * (7 : ℝ) ^ (-(j : ℤ))
          ≤ (N : ℝ) * ((7 : ℝ)⁻¹) ^ (N + 1) :=
            mul_le_mul (hD_coeff j) hpow (by positivity) (Nat.cast_nonneg N)
        _ ≤ ((N + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (N + 1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) (by positivity)
  have hU1_ev : Polynomial.eval (7 : ℚ_[7]) U1 = (a : ℚ_[7]) * 7 := by simp [U1]
  have hU2_ev : Polynomial.eval (7 : ℚ_[7]) U2 = (b : ℚ_[7]) * 7 := by simp [U2]
  have hU3_ev : Polynomial.eval (7 : ℚ_[7]) U3 = ((a + b + 7 * a * b : ℤ_[7]) : ℚ_[7]) * 7 := by
    have h7c : ((7 : ℤ_[7]) : ℚ_[7]) = (7 : ℚ_[7]) := padicInt_coe_ofNat 7
    simp only [U3, Polynomial.eval_add, Polynomial.eval_mul, hU1_ev, hU2_ev,
      PadicInt.coe_add, PadicInt.coe_mul, h7c]
    ring
  have hD_ev : ∀ N : ℕ, Polynomial.eval (7 : ℚ_[7]) (D N) =
      (∑ k ∈ Finset.range N, (log7OneAddTerm (a + b + 7 * a * b) k : ℚ_[7]))
      - (∑ k ∈ Finset.range N, (log7OneAddTerm a k : ℚ_[7]))
      - (∑ k ∈ Finset.range N, (log7OneAddTerm b k : ℚ_[7])) := fun N => by
    simp only [D, Polynomial.eval_sub,
      eval_seven_polyLogTrunc N (a + b + 7 * a * b) U3 hU3_ev,
      eval_seven_polyLogTrunc N a U1 hU1_ev,
      eval_seven_polyLogTrunc N b U2 hU2_ev]
  have htend_val : Tendsto (fun N : ℕ => Polynomial.eval (7 : ℚ_[7]) (D N)) atTop
      (nhds ((log7OneAdd (a + b + 7 * a * b) : ℚ_[7]) - (log7OneAdd a : ℚ_[7]) - (log7OneAdd b : ℚ_[7]))) := by
    simp_rw [hD_ev]
    exact ((tendsto_coe_log7OneAdd (a + b + 7 * a * b)).sub (tendsto_coe_log7OneAdd a)).sub
      (tendsto_coe_log7OneAdd b)
  have htend_norm : Tendsto (fun N : ℕ => ‖Polynomial.eval (7 : ℚ_[7]) (D N)‖) atTop
      (nhds ‖(log7OneAdd (a + b + 7 * a * b) : ℚ_[7]) - (log7OneAdd a : ℚ_[7]) - (log7OneAdd b : ℚ_[7])‖) :=
    htend_val.norm
  have hbound_zero : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (N + 1)) atTop (nhds 0) :=
    summable_nat_mul_geom_seven_inv.tendsto_atTop_zero
  have hle0 : ‖(log7OneAdd (a + b + 7 * a * b) : ℚ_[7]) - (log7OneAdd a : ℚ_[7]) - (log7OneAdd b : ℚ_[7])‖ ≤ 0 :=
    le_of_tendsto_of_tendsto htend_norm hbound_zero (Eventually.of_forall hD_norm)
  have heq0 : ‖(log7OneAdd (a + b + 7 * a * b) : ℚ_[7]) - (log7OneAdd a : ℚ_[7]) - (log7OneAdd b : ℚ_[7])‖ = 0 :=
    le_antisymm hle0 (norm_nonneg _)
  have hsub0 : (log7OneAdd (a + b + 7 * a * b) : ℚ_[7]) - (log7OneAdd a : ℚ_[7]) - (log7OneAdd b : ℚ_[7]) = 0 :=
    norm_eq_zero.mp heq0
  apply PadicInt.coe_inj.mp
  rw [PadicInt.coe_add]
  linear_combination hsub0

/-- Multiplicativity of `log7Unit` on principal units `1 + 7 ℤ_[7]`. -/
theorem log7Unit_mul {u v : ℤ_[7]} (hu : PadicInt.toZMod u = 1) (hv : PadicInt.toZMod v = 1) :
    log7Unit (u * v) = log7Unit u + log7Unit v := by
  have hdu : (7 : ℤ_[7]) ∣ (u - 1) :=
    (toZMod_eq_zero_iff_dvd_seven _).mp (by rw [map_sub, hu, map_one, sub_self])
  have hdv : (7 : ℤ_[7]) ∣ (v - 1) :=
    (toZMod_eq_zero_iff_dvd_seven _).mp (by rw [map_sub, hv, map_one, sub_self])
  rcases hdu with ⟨a, ha⟩
  rcases hdv with ⟨b, hb⟩
  have hu_eq : u = 1 + 7 * a := by linear_combination ha
  have hv_eq : v = 1 + 7 * b := by linear_combination hb
  have huv_eq : u * v = 1 + 7 * (a + b + 7 * a * b) := by rw [hu_eq, hv_eq]; ring
  rw [huv_eq, hu_eq, hv_eq, log7Unit_one_add_seven_mul, log7Unit_one_add_seven_mul,
    log7Unit_one_add_seven_mul]
  exact log7OneAdd_add_mul a b

theorem log7Unit_pow {u : ℤ_[7]} (hu : PadicInt.toZMod u = 1) (n : ℕ) :
    log7Unit (u ^ n) = (n : ℤ_[7]) * log7Unit u := by
  induction n with
  | zero => simp [log7Unit_one]
  | succ k ih =>
    have huk : PadicInt.toZMod (u ^ k) = 1 := by rw [map_pow, hu, one_pow]
    rw [pow_succ, log7Unit_mul huk hu, ih]
    push_cast
    ring

/-! ## Section 2: Iwasawa `log7` on `ℚ_[7]` / `ℚ_[7]ˣ` and the 7-Adic Product Formula on `ℚˣ` -/

/-- Multiplicative inverse of `6` in `ℤ_[7]` (`6 * inv6Z7 = 1`, `inv6Z7 ≡ 14006 (mod 7^5)`). -/
noncomputable def inv6Z7 : ℤ_[7] :=
  invOfToZModNeZero (6 : ℤ_[7]) (by rw [map_ofNat]; decide)

theorem six_mul_inv6Z7 : (6 : ℤ_[7]) * inv6Z7 = 1 :=
  mul_invOfToZModNeZero (6 : ℤ_[7]) (by rw [map_ofNat]; decide)

theorem inv6Z7_mul_six : inv6Z7 * (6 : ℤ_[7]) = 1 := by
  rw [mul_comm, six_mul_inv6Z7]

theorem toZModPow5_inv6Z7 : PadicInt.toZModPow 5 inv6Z7 = 14006 := by
  have h1 : (6 : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 inv6Z7 = 1 := by
    have hm := congrArg (PadicInt.toZModPow 5) six_mul_inv6Z7
    simpa only [map_mul, map_ofNat, map_one] using hm
  have h2 : (6 : ZMod (7 ^ 5)) * 14006 = 1 := by decide
  have h3 : (14006 : ZMod (7 ^ 5)) * ((6 : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 inv6Z7) = 14006 := by
    rw [h1, mul_one]
  rw [← mul_assoc, mul_comm 14006, h2, one_mul] at h3
  exact h3

private lemma padic_norm_seven_zpow (n : ℤ) : ‖(7 : ℚ_[7]) ^ n‖ = (7 : ℝ) ^ (-n) := by
  simpa using Padic.norm_p_zpow (p := 7) n

/-- The canonical 7-adic unit part `u(x) = x * 7^(-v_7(x)) ∈ ℤ_[7]ˣ` of any `x ∈ ℚ_[7]ˣ`. -/
noncomputable def unitPart7 (x : ℚ_[7]) (hx : x ≠ 0) : ℤ_[7] :=
  ⟨x * (7 : ℚ_[7]) ^ (-x.valuation), by
    change ‖x * (7 : ℚ_[7]) ^ (-x.valuation)‖ ≤ 1
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hx, padic_norm_seven_zpow, neg_neg]
    have h7 : ((7 : ℕ) : ℝ) = (7 : ℝ) := by norm_num
    rw [h7, ← zpow_add₀ (by norm_num : (7 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]⟩

theorem coe_unitPart7 (x : ℚ_[7]) (hx : x ≠ 0) :
    (unitPart7 x hx : ℚ_[7]) = x * (7 : ℚ_[7]) ^ (-x.valuation) := rfl

theorem norm_unitPart7 (x : ℚ_[7]) (hx : x ≠ 0) : ‖unitPart7 x hx‖ = 1 := by
  rw [PadicInt.norm_def, coe_unitPart7, norm_mul, Padic.norm_eq_zpow_neg_valuation hx,
    padic_norm_seven_zpow, neg_neg]
  have h7 : ((7 : ℕ) : ℝ) = (7 : ℝ) := by norm_num
  rw [h7, ← zpow_add₀ (by norm_num : (7 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]

theorem isUnit_unitPart7 (x : ℚ_[7]) (hx : x ≠ 0) : IsUnit (unitPart7 x hx) :=
  PadicInt.isUnit_iff.mpr (norm_unitPart7 x hx)

theorem toZMod_unitPart7_ne_zero (x : ℚ_[7]) (hx : x ≠ 0) :
    PadicInt.toZMod (unitPart7 x hx) ≠ 0 :=
  (isUnit_iff_toZMod_ne_zero _).mp (isUnit_unitPart7 x hx)

theorem toZMod_unitPart7_pow_six (x : ℚ_[7]) (hx : x ≠ 0) :
    PadicInt.toZMod ((unitPart7 x hx) ^ 6) = 1 := by
  rw [map_pow]
  exact ZMod.pow_card_sub_one_eq_one (toZMod_unitPart7_ne_zero x hx)

theorem unitPart7_mul {x y : ℚ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) :
    unitPart7 (x * y) (mul_ne_zero hx hy) = unitPart7 x hx * unitPart7 y hy := by
  apply PadicInt.coe_inj.mp
  rw [PadicInt.coe_mul, coe_unitPart7, coe_unitPart7, coe_unitPart7,
    Padic.valuation_mul hx hy, neg_add, zpow_add₀ (by norm_num : (7 : ℚ_[7]) ≠ 0)]
  ring

theorem unitPart7_one : unitPart7 (1 : ℚ_[7]) one_ne_zero = 1 := by
  apply PadicInt.coe_inj.mp
  rw [coe_unitPart7, PadicInt.coe_one, Padic.valuation_one]
  simp

theorem unitPart7_seven : unitPart7 (7 : ℚ_[7]) (by norm_num) = 1 := by
  apply PadicInt.coe_inj.mp
  have hv : (7 : ℚ_[7]).valuation = 1 := by simp
  rw [coe_unitPart7, PadicInt.coe_one, hv, zpow_neg_one, mul_inv_cancel₀ (by norm_num)]

private lemma valuation_eq_zero_of_norm_eq_one {x : ℚ_[7]} (hx : ‖x‖ = 1) : x.valuation = 0 := by
  have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; norm_num at hx
  have h1 := Padic.norm_eq_zpow_neg_valuation hx0
  rw [hx] at h1
  have h7 : ((7 : ℕ) : ℝ) = (7 : ℝ) := by norm_num
  rw [h7] at h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgt1 : (1 : ℝ) < (7 : ℝ) ^ (-x.valuation) :=
      one_lt_zpow₀ (by norm_num : (1 : ℝ) < 7) (by omega)
    linarith
  · have hlt1 : (7 : ℝ) ^ (-x.valuation) < 1 :=
      zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 7) (by omega)
    linarith

theorem unitPart7_neg_one : unitPart7 (-1 : ℚ_[7]) (by norm_num) = -1 := by
  apply PadicInt.coe_inj.mp
  have hv : (-1 : ℚ_[7]).valuation = 0 := valuation_eq_zero_of_norm_eq_one (by simp)
  rw [coe_unitPart7, PadicInt.coe_neg, PadicInt.coe_one, hv, neg_zero, zpow_zero, mul_one]

theorem unitPart7_coe_unit {u : ℤ_[7]} (hu : PadicInt.toZMod u ≠ 0) :
    unitPart7 (u : ℚ_[7]) (by
      intro h0
      have hu0 : u = 0 := PadicInt.coe_inj.mp (by simpa using h0)
      rw [hu0, map_zero] at hu; exact hu rfl) = u := by
  apply PadicInt.coe_inj.mp
  have hn1 : ‖(u : ℚ_[7])‖ = 1 := by
    rw [PadicInt.norm_coe]
    exact PadicInt.isUnit_iff.mp ((isUnit_iff_toZMod_ne_zero u).mpr hu)
  have hv : (u : ℚ_[7]).valuation = 0 := valuation_eq_zero_of_norm_eq_one hn1
  rw [coe_unitPart7, hv, neg_zero, zpow_zero, mul_one]

/-- The Iwasawa 7-adic logarithm `log7 : ℚ_[7] → ℤ_[7]`, normalized by `log7 7 = 0` and
  `log7 x = (1/6) * log7Unit (unitPart7(x)^6)` for `x ≠ 0` (and `log7 0 = 0`). -/
noncomputable def log7 (x : ℚ_[7]) : ℤ_[7] :=
  @dite _ (x = 0) (Classical.propDecidable _)
    (fun _ => 0) (fun hx => inv6Z7 * log7Unit ((unitPart7 x hx) ^ 6))

theorem log7_zero : log7 0 = 0 := by
  unfold log7; simp

theorem log7_one : log7 1 = 0 := by
  unfold log7
  split_ifs with h
  · exact absurd h one_ne_zero
  · rw [unitPart7_one, one_pow, log7Unit_one, mul_zero]

theorem log7_seven : log7 7 = 0 := by
  unfold log7
  split_ifs with h
  · norm_num at h
  · rw [unitPart7_seven, one_pow, log7Unit_one, mul_zero]

theorem log7_neg_one : log7 (-1) = 0 := by
  unfold log7
  split_ifs with h
  · norm_num at h
  · rw [unitPart7_neg_one]
    have hneg6 : (-1 : ℤ_[7]) ^ 6 = 1 := by norm_num
    rw [hneg6, log7Unit_one, mul_zero]

theorem seven_dvd_log7 (x : ℚ_[7]) : (7 : ℤ_[7]) ∣ log7 x := by
  unfold log7
  split_ifs with hx
  · exact dvd_zero 7
  · exact dvd_mul_of_dvd_right (seven_dvd_log7Unit _) _

/-- Multiplicativity of Iwasawa `log7` on `ℚ_[7]ˣ`: `log7 (x * y) = log7 x + log7 y`. -/
theorem log7_mul {x y : ℚ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) :
    log7 (x * y) = log7 x + log7 y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  unfold log7
  simp only [hxy, hx, hy, ↓reduceDIte]
  rw [unitPart7_mul hx hy, mul_pow,
    log7Unit_mul (toZMod_unitPart7_pow_six x hx) (toZMod_unitPart7_pow_six y hy), mul_add]

theorem log7_neg (x : ℚ_[7]) : log7 (-x) = log7 x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hrew : -x = (-1 : ℚ_[7]) * x := by ring
    rw [hrew, log7_mul (by norm_num) hx, log7_neg_one, zero_add]

theorem log7_inv (x : ℚ_[7]) : log7 x⁻¹ = -log7 x := by
  by_cases hx : x = 0
  · simp [hx, log7_zero]
  · have h := log7_mul hx (inv_ne_zero hx)
    rw [mul_inv_cancel₀ hx, log7_one] at h
    linear_combination -h

theorem log7_div {x y : ℚ_[7]} (hx : x ≠ 0) (hy : y ≠ 0) :
    log7 (x / y) = log7 x - log7 y := by
  rw [div_eq_mul_inv, log7_mul hx (inv_ne_zero hy), log7_inv, sub_eq_add_neg]

theorem log7_pow {x : ℚ_[7]} (hx : x ≠ 0) (n : ℕ) :
    log7 (x ^ n) = (n : ℤ_[7]) * log7 x := by
  induction n with
  | zero => simp [log7_one]
  | succ k ih =>
    rw [pow_succ, log7_mul (pow_ne_zero k hx) hx, ih]
    push_cast
    ring

theorem log7_zpow {x : ℚ_[7]} (hx : x ≠ 0) (n : ℤ) :
    log7 (x ^ n) = (n : ℤ_[7]) * log7 x := by
  cases n with
  | ofNat k =>
    simpa [zpow_natCast] using log7_pow hx k
  | negSucc k =>
    rw [zpow_negSucc, log7_inv, log7_pow hx (k + 1)]
    push_cast
    ring

theorem log7_of_toZMod_eq_one {u : ℤ_[7]} (hu : PadicInt.toZMod u = 1) :
    log7 (u : ℚ_[7]) = log7Unit u := by
  have hu_ne : PadicInt.toZMod u ≠ 0 := by rw [hu]; decide
  have hcoe_ne : (u : ℚ_[7]) ≠ 0 := by
    intro h0
    have hu0 : u = 0 := PadicInt.coe_inj.mp (by simpa using h0)
    rw [hu0, map_zero] at hu_ne; exact hu_ne rfl
  unfold log7
  split_ifs with h
  · exact absurd h hcoe_ne
  · rw [unitPart7_coe_unit hu_ne, log7Unit_pow hu 6]
    have h6 : inv6Z7 * ((6 : ℤ_[7]) * log7Unit u) = (inv6Z7 * 6) * log7Unit u := by ring
    simpa [inv6Z7_mul_six] using h6

/-- Group homomorphism `log7Hom : ℚ_[7]ˣ →* Multiplicative ℤ_[7]`. -/
noncomputable def log7Hom : ℚ_[7]ˣ →* Multiplicative ℤ_[7] where
  toFun u := Multiplicative.ofAdd (log7 u.1)
  map_one' := by change Multiplicative.ofAdd (log7 1) = Multiplicative.ofAdd 0; rw [log7_one]
  map_mul' u v := by
    change Multiplicative.ofAdd (log7 (u.1 * v.1)) = Multiplicative.ofAdd (log7 u.1 + log7 v.1)
    rw [log7_mul u.ne_zero v.ne_zero]

theorem log7_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ_[7])
    (hf : ∀ i ∈ s, f i ≠ 0) :
    log7 (∏ i ∈ s, f i) = ∑ i ∈ s, log7 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log7_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [log7_mul ha0 hprod0, ih hs0]

/-- **7-Adic Product Formula for `ℚˣ` (explicit factorization form)**:
  for any `r = ± 7^a * ∏_{i ∈ s} (q i)^(e i)` in `ℚˣ`, the `7`-adic logarithm equals
  `∑_{i ∈ s} (e i) * log7 (q i)`. -/
theorem log7_rat_product_formula {ι : Type*} (s : Finset ι)
    (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) (a : ℤ)
    (q : ι → ℚ) (hq : ∀ i ∈ s, q i ≠ 0) (e : ι → ℤ)
    (r : ℚ) (hr : r = (sgn : ℚ) * (7 : ℚ) ^ a * ∏ i ∈ s, (q i) ^ (e i)) :
    log7 (r : ℚ_[7]) = ∑ i ∈ s, (e i : ℤ_[7]) * log7 (q i : ℚ_[7]) := by
  have hr_cast : (r : ℚ_[7]) =
      (sgn : ℚ_[7]) * (7 : ℚ_[7]) ^ a * ∏ i ∈ s, (q i : ℚ_[7]) ^ (e i) := by
    have := congrArg (Rat.cast (K := ℚ_[7])) hr
    simpa [Rat.cast_mul, Rat.cast_intCast, Rat.cast_zpow, Rat.cast_prod, Rat.cast_ofNat] using this
  have hsgn0 : (sgn : ℚ_[7]) ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have h7a0 : (7 : ℚ_[7]) ^ a ≠ 0 := zpow_ne_zero a (by norm_num)
  have hqi0 : ∀ i ∈ s, (q i : ℚ_[7]) ≠ 0 := fun i hi => Rat.cast_ne_zero.mpr (hq i hi)
  have hpow0 : ∀ i ∈ s, (q i : ℚ_[7]) ^ (e i) ≠ 0 := fun i hi => zpow_ne_zero (e i) (hqi0 i hi)
  have hprod0 : ∏ i ∈ s, (q i : ℚ_[7]) ^ (e i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpow0
  rw [hr_cast, log7_mul (mul_ne_zero hsgn0 h7a0) hprod0, log7_mul hsgn0 h7a0]
  have hsgn_log : log7 (sgn : ℚ_[7]) = 0 := by
    rcases hsgn with rfl | rfl
    · simpa using log7_one
    · simpa using log7_neg_one
  rw [hsgn_log, log7_zpow (by norm_num : (7 : ℚ_[7]) ≠ 0) a, log7_seven, mul_zero, zero_add,
    zero_add, log7_finset_prod s _ hpow0]
  refine Finset.sum_congr rfl fun i hi => log7_zpow (hqi0 i hi) (e i)

/-- **7-Adic Product Formula on `ℕ⁺`**: `log7 (n) = ∑_{p ∣ n, p ≠ 7} v_p(n) * log7(p)`. -/
theorem log7_nat_primeFactors (n : ℕ) (hn : n ≠ 0) :
    log7 (n : ℚ_[7]) =
      ∑ p ∈ n.factorization.support.erase 7,
        (n.factorization p : ℤ_[7]) * log7 (p : ℚ_[7]) := by
  have hfac := Nat.prod_factorization_pow_eq_self hn
  have hcast : (n : ℚ_[7]) = ∏ p ∈ n.factorization.support, (p : ℚ_[7]) ^ (n.factorization p) := by
    have := congrArg (Nat.cast (R := ℚ_[7])) hfac
    simpa [Finsupp.prod, Nat.cast_prod, Nat.cast_pow] using this.symm
  have hp0 : ∀ p ∈ n.factorization.support, (p : ℚ_[7]) ≠ 0 := fun p hp => by
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
    exact Nat.cast_ne_zero.mpr hprime.ne_zero
  have hpow0 : ∀ p ∈ n.factorization.support, (p : ℚ_[7]) ^ (n.factorization p) ≠ 0 :=
    fun p hp => pow_ne_zero _ (hp0 p hp)
  rw [hcast, log7_finset_prod _ _ hpow0]
  have hrew : (∑ p ∈ n.factorization.support, log7 ((p : ℚ_[7]) ^ (n.factorization p))) =
      ∑ p ∈ n.factorization.support, (n.factorization p : ℤ_[7]) * log7 (p : ℚ_[7]) :=
    Finset.sum_congr rfl fun p hp => log7_pow (hp0 p hp) (n.factorization p)
  rw [hrew]
  by_cases h7 : 7 ∈ n.factorization.support
  · rw [← Finset.add_sum_erase _ _ h7]
    have h70 : log7 ((7 : ℕ) : ℚ_[7]) = 0 := by simpa using log7_seven
    rw [h70, mul_zero, zero_add]
  · rw [Finset.erase_eq_of_notMem h7]

/-- **Canonical 7-Adic Product Formula on ALL `r ∈ ℚˣ`**:
  for any finite set `S : Finset ℕ` with `7 ∉ S` containing all `p ≠ 7` dividing `r.num` or `r.den`,
  `log7 (r : ℚ_[7]) = ∑ p ∈ S, (v_p(r.num) - v_p(r.den)) * log7 (p : ℚ_[7])`. -/
theorem log7_rat_primeFactors_formula (r : ℚ) (hr : r ≠ 0) (S : Finset ℕ)
    (h7S : 7 ∉ S)
    (hnum : r.num.natAbs.factorization.support.erase 7 ⊆ S)
    (hden : r.den.factorization.support.erase 7 ⊆ S) :
    log7 (r : ℚ_[7]) =
      ∑ p ∈ S,
        (((r.num.natAbs.factorization p : ℤ) - (r.den.factorization p : ℤ)) : ℤ_[7]) *
          log7 (p : ℚ_[7]) := by
  have hnum0 : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hr)
  have hden0 : r.den ≠ 0 := r.den_nz
  have hr_eq : (r : ℚ_[7]) = (r.num : ℚ_[7]) / (r.den : ℚ_[7]) := by
    have h := congrArg (Rat.cast (K := ℚ_[7])) (Rat.mul_den_eq_num r)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hden0) h
  have hrnum_log : log7 (r.num : ℚ_[7]) = log7 (r.num.natAbs : ℚ_[7]) := by
    rcases Int.natAbs_eq r.num with hpos | hneg
    · conv_lhs => rw [hpos]
      simp
    · conv_lhs => rw [hneg]
      simp [log7_neg]
  rw [hr_eq, log7_div (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hr)) (Nat.cast_ne_zero.mpr hden0),
    hrnum_log, log7_nat_primeFactors r.num.natAbs hnum0, log7_nat_primeFactors r.den hden0]
  have hsum_num :
      (∑ p ∈ r.num.natAbs.factorization.support.erase 7,
        (r.num.natAbs.factorization p : ℤ_[7]) * log7 (p : ℚ_[7])) =
      ∑ p ∈ S, (r.num.natAbs.factorization p : ℤ_[7]) * log7 (p : ℚ_[7]) := by
    refine Finset.sum_subset hnum fun p hpS hpnot => ?_
    have hp7 : p ≠ 7 := fun h => h7S (h ▸ hpS)
    have hnot : p ∉ r.num.natAbs.factorization.support := by
      intro hmem; exact hpnot (Finset.mem_erase.mpr ⟨hp7, hmem⟩)
    rw [Finsupp.notMem_support_iff.mp hnot, Nat.cast_zero, zero_mul]
  have hsum_den :
      (∑ p ∈ r.den.factorization.support.erase 7,
        (r.den.factorization p : ℤ_[7]) * log7 (p : ℚ_[7])) =
      ∑ p ∈ S, (r.den.factorization p : ℤ_[7]) * log7 (p : ℚ_[7]) := by
    refine Finset.sum_subset hden fun p hpS hpnot => ?_
    have hp7 : p ≠ 7 := fun h => h7S (h ▸ hpS)
    have hnot : p ∉ r.den.factorization.support := by
      intro hmem; exact hpnot (Finset.mem_erase.mpr ⟨hp7, hmem⟩)
    rw [Finsupp.notMem_support_iff.mp hnot, Nat.cast_zero, zero_mul]
  rw [hsum_num, hsum_den, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => by push_cast; ring

/-! ## Section 3: Exact Low-Precision Congruences for `log7` Modulo `7^3` and `7^5` -/

/-- Exact mod `7^3` formula: `log7 (1 + 7 * m) ≡ 7 * m - 49 * 4 * m^2 (mod 7^3)`. -/
theorem toZModPow3_log7OneAdd (m : ℤ_[7]) :
    PadicInt.toZModPow 3 (log7OneAdd m) =
      7 * PadicInt.toZModPow 3 m - 49 * 4 * (PadicInt.toZModPow 3 m) ^ 2 := by
  rw [log7OneAdd, toZModPow_tsum_range (N := 3) (summable_log7OneAddTerm m)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [log7OneAddTerm, pow_zero, one_mul, map_mul, map_neg, map_one, map_pow]
    have h1 := toZModPow_scaleDiv7Pow_small (k := 1) (N := 3) (by norm_num) m 1 (by decide)
    have h2 := toZModPow_scaleDiv7Pow_small (k := 2) (N := 3) (by norm_num) (m ^ 2) 172 (by decide)
    have h3 : PadicInt.toZModPow 3 (scaleDiv7Pow 3 (by norm_num) (m ^ 3)) = 0 :=
      toZModPow_scaleDiv7Pow_eq_zero (k := 3) (N := 3) (by norm_num) (by norm_num) le_rfl (m ^ 3)
    rw [pow_one, pow_one, h1, h2, h3, mul_zero, add_zero]
    simp only [map_pow]
    have c1 : (1 : ZMod (7 ^ 3)) * (7 : ZMod (7 ^ 3)) ^ 1 = 7 := by decide
    have c2 : (172 : ZMod (7 ^ 3)) * (7 : ZMod (7 ^ 3)) ^ 2 = 49 * 4 := by decide
    linear_combination
      (PadicInt.toZModPow 3 m) * c1 - ((PadicInt.toZModPow 3 m) ^ 2) * c2
  · intro n hn
    exact dvd_mul_of_dvd_right
      (seven_pow_dvd_scaleDiv7Pow (k := n + 1) (N := 3) (Nat.succ_pos n) (by norm_num) (by omega) _) _

theorem toZModPow3_log7_one_add_seven_mul (m : ℤ_[7]) :
    PadicInt.toZModPow 3 (log7 ((1 + 7 * m : ℤ_[7]) : ℚ_[7])) =
      7 * PadicInt.toZModPow 3 m - 49 * 4 * (PadicInt.toZModPow 3 m) ^ 2 := by
  have hu : PadicInt.toZMod (1 + 7 * m : ℤ_[7]) = 1 := by
    have h7 : (7 : ZMod 7) = 0 := by decide
    simp [map_add, map_mul, map_one, map_ofNat, h7]
  rw [log7_of_toZMod_eq_one hu, log7Unit_one_add_seven_mul]
  exact toZModPow3_log7OneAdd m

/-- Exact mod `7^5` formula for `log7 (1 + 7 * m)`. -/
theorem toZModPow5_log7OneAdd (m : ℤ_[7]) :
    let mm := PadicInt.toZModPow 5 m
    PadicInt.toZModPow 5 (log7OneAdd m) =
      7 * mm - 8428 * mm ^ 2 + 11319 * mm ^ 3 - 4802 * mm ^ 4 := by
  rw [log7OneAdd, toZModPow_tsum_range (N := 5) (summable_log7OneAddTerm m)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [log7OneAddTerm, map_mul, map_pow, map_neg, map_one]
    have h1 := toZModPow_scaleDiv7Pow_small (k := 1) (N := 5) (by norm_num) m 1 (by decide)
    have h2 := toZModPow_scaleDiv7Pow_small (k := 2) (N := 5) (by norm_num) (m ^ 2) 8404 (by decide)
    have h3 := toZModPow_scaleDiv7Pow_small (k := 3) (N := 5) (by norm_num) (m ^ 3) 11205 (by decide)
    have h4 := toZModPow_scaleDiv7Pow_small (k := 4) (N := 5) (by norm_num) (m ^ 4) 4202 (by decide)
    have h5 : PadicInt.toZModPow 5 (scaleDiv7Pow 5 (by norm_num) (m ^ 5)) = 0 :=
      toZModPow_scaleDiv7Pow_eq_zero (k := 5) (N := 5) (by norm_num) (by norm_num) le_rfl (m ^ 5)
    rw [pow_one, h1, h2, h3, h4, h5, mul_zero, add_zero]
    simp only [map_pow]
    have c1 : (1 : ZMod (7 ^ 5)) * (7 : ZMod (7 ^ 5)) ^ 1 = 7 := by decide
    have c2 : (8404 : ZMod (7 ^ 5)) * (7 : ZMod (7 ^ 5)) ^ 2 = 8428 := by decide
    have c3 : (11205 : ZMod (7 ^ 5)) * (7 : ZMod (7 ^ 5)) ^ 3 = 11319 := by decide
    have c4 : (4202 : ZMod (7 ^ 5)) * (7 : ZMod (7 ^ 5)) ^ 4 = 4802 := by decide
    linear_combination
      (PadicInt.toZModPow 5 m) * c1
      - ((PadicInt.toZModPow 5 m) ^ 2) * c2
      + ((PadicInt.toZModPow 5 m) ^ 3) * c3
      - ((PadicInt.toZModPow 5 m) ^ 4) * c4
  · intro n hn
    exact dvd_mul_of_dvd_right
      (seven_pow_dvd_scaleDiv7Pow (k := n + 1) (N := 5) (Nat.succ_pos n) (by norm_num) (by omega) _) _

/-- Computable mod `7^5` formula for `log7` on units in `ZMod (7^5)`. -/
def log7Mod5 (x : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  let t := x ^ 6 - 1
  14006 * (t - 8404 * t ^ 2 + 11205 * t ^ 3 - 4202 * t ^ 4)

/-- For EVERY `u : ℤ_[7]` with `PadicInt.toZMod u ≠ 0`, `log7 u (mod 7^5) = log7Mod5 (u mod 7^5)`. -/
theorem toZModPow5_log7_unit {u : ℤ_[7]} (hu : PadicInt.toZMod u ≠ 0) :
    PadicInt.toZModPow 5 (log7 (u : ℚ_[7])) = log7Mod5 (PadicInt.toZModPow 5 u) := by
  have hcoe_ne : (u : ℚ_[7]) ≠ 0 := by
    intro h0
    have hu0 : u = 0 := PadicInt.coe_inj.mp (by simpa using h0)
    rw [hu0, map_zero] at hu; exact hu rfl
  have hu6 : PadicInt.toZMod (u ^ 6) = 1 := by
    rw [map_pow]; exact ZMod.pow_card_sub_one_eq_one hu
  have hd : (7 : ℤ_[7]) ∣ (u ^ 6 - 1) :=
    (toZMod_eq_zero_iff_dvd_seven _).mp (by rw [map_sub, hu6, map_one, sub_self])
  rcases hd with ⟨m, hm⟩
  have hu6_eq : u ^ 6 = 1 + 7 * m := by linear_combination hm
  unfold log7
  split_ifs with h
  · exact absurd h hcoe_ne
  · rw [unitPart7_coe_unit hu, hu6_eq, log7Unit_one_add_seven_mul,
      map_mul, toZModPow5_inv6Z7, toZModPow5_log7OneAdd]
    have ht : (PadicInt.toZModPow 5 u) ^ 6 - 1 = 7 * PadicInt.toZModPow 5 m := by
      have := congrArg (PadicInt.toZModPow 5) hm
      simpa [map_sub, map_pow, map_one, map_mul, map_ofNat] using this
    unfold log7Mod5
    dsimp only
    rw [ht]
    have c2 : (8404 : ZMod (7 ^ 5)) * 7 ^ 2 = 8428 := by decide
    have c3 : (11205 : ZMod (7 ^ 5)) * 7 ^ 3 = 11319 := by decide
    have c4 : (4202 : ZMod (7 ^ 5)) * 7 ^ 4 = 4802 := by decide
    linear_combination
      (14006 * (PadicInt.toZModPow 5 m) ^ 2) * c2
      - (14006 * (PadicInt.toZModPow 5 m) ^ 3) * c3
      + (14006 * (PadicInt.toZModPow 5 m) ^ 4) * c4

private lemma toZModPow5_log7_nat {n : ℕ} (hn : (n : ZMod 7) ≠ 0) :
    PadicInt.toZModPow 5 (log7 (n : ℚ_[7])) = log7Mod5 (n : ZMod (7 ^ 5)) := by
  have hu : PadicInt.toZMod (n : ℤ_[7]) ≠ 0 := by rwa [map_natCast]
  have h := toZModPow5_log7_unit hu
  simpa [PadicInt.coe_natCast, map_natCast] using h

/-- Exact verified `log7` values modulo `7^5 = 16807` for small integers coprime to `7`. -/
theorem log7_small_ints_mod5 :
    PadicInt.toZModPow 5 (log7 (2 : ℚ_[7])) = 10570 ∧
    PadicInt.toZModPow 5 (log7 (3 : ℚ_[7])) = 15295 ∧
    PadicInt.toZModPow 5 (log7 (4 : ℚ_[7])) = 4333 ∧
    PadicInt.toZModPow 5 (log7 (5 : ℚ_[7])) = 15148 ∧
    PadicInt.toZModPow 5 (log7 (6 : ℚ_[7])) = 9058 ∧
    PadicInt.toZModPow 5 (log7 (8 : ℚ_[7])) = 14903 ∧
    PadicInt.toZModPow 5 (log7 (9 : ℚ_[7])) = 13783 ∧
    PadicInt.toZModPow 5 (log7 (10 : ℚ_[7])) = 8911 ∧
    PadicInt.toZModPow 5 (log7 (11 : ℚ_[7])) = 15127 ∧
    PadicInt.toZModPow 5 (log7 (13 : ℚ_[7])) = 574 ∧
    PadicInt.toZModPow 5 (log7 (17 : ℚ_[7])) = 1302 ∧
    PadicInt.toZModPow 5 (log7 (19 : ℚ_[7])) = 8918 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (toZModPow5_log7_nat (n := 2) (by decide)).trans (by decide)
  · simpa using (toZModPow5_log7_nat (n := 3) (by decide)).trans (by decide)
  · simpa using (toZModPow5_log7_nat (n := 4) (by decide)).trans (by decide)
  · simpa using (toZModPow5_log7_nat (n := 5) (by decide)).trans (by decide)
  · simpa using (toZModPow5_log7_nat (n := 6) (by decide)).trans (by decide)
  · simpa using (toZModPow5_log7_nat (n := 8) (by decide)).trans (by decide)
  · simpa using (toZModPow5_log7_nat (n := 9) (by decide)).trans (by decide)
  · simpa using (toZModPow5_log7_nat (n := 10) (by decide)).trans (by decide)
  · simpa using (toZModPow5_log7_nat (n := 11) (by decide)).trans (by decide)
  · simpa using (toZModPow5_log7_nat (n := 13) (by decide)).trans (by decide)
  · simpa using (toZModPow5_log7_nat (n := 17) (by decide)).trans (by decide)
  · simpa using (toZModPow5_log7_nat (n := 19) (by decide)).trans (by decide)

/-! ## Section 4: Power-Series Hensel Contraction Lemma Over `ℤ_[7]` -/

private lemma pow_sub_pow_eq_sub_mul_sum {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    a ^ (n + 1) - b ^ (n + 1) =
      (a - b) * ∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n - j) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hshift :
        ∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k + 1 - j) =
        b * ∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hshift, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ← ih]
    rw [pow_succ, pow_succ]
    ring

/-- Exact Taylor difference factorization for convergent power-series evaluation on `7 ℤ_[7]`:
  `F(7*m1) - F(7*m2) = 7 * (m1 - m2) * (F.coeff 1 + 7 * R)` for an explicit `R ∈ ℤ_[7]`. -/
theorem evalPS_sub_eq (F : PowerSeries ℤ_[7]) (m1 m2 : ℤ_[7]) :
    ∃ R : ℤ_[7],
      evalPS (7 * m1) (dvd_mul_right 7 m1) F - evalPS (7 * m2) (dvd_mul_right 7 m2) F =
        7 * (m1 - m2) * (PowerSeries.coeff 1 F + 7 * R) := by
  let termR : ℕ → ℤ_[7] := fun k =>
    PowerSeries.coeff (k + 2) F * (7 : ℤ_[7]) ^ k *
      ∑ j ∈ Finset.range (k + 2), m1 ^ j * m2 ^ (k + 1 - j)
  have hsumR : Summable termR := by
    refine Summable.of_norm_bounded summable_geom_seven_inv (fun k => ?_)
    dsimp only [termR]
    rw [norm_mul, norm_mul]
    have h7k : ‖(7 : ℤ_[7]) ^ k‖ = ((7 : ℝ)⁻¹) ^ k := by
      have h7c : ((7 : ℤ_[7]) : ℚ_[7]) = (7 : ℚ_[7]) := padicInt_coe_ofNat 7
      rw [PadicInt.norm_def, PadicInt.coe_pow, h7c, padic_norm_seven_pow, zpow_neg, zpow_natCast,
        inv_pow]
    rw [h7k]
    calc ‖PowerSeries.coeff (k + 2) F‖ * ((7 : ℝ)⁻¹) ^ k *
            ‖∑ j ∈ Finset.range (k + 2), m1 ^ j * m2 ^ (k + 1 - j)‖
        ≤ 1 * ((7 : ℝ)⁻¹) ^ k * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (by positivity))
            (PadicInt.norm_le_one _) (norm_nonneg _) (by positivity)
      _ = ((7 : ℝ)⁻¹) ^ k := by ring
  refine ⟨∑' k : ℕ, termR k, ?_⟩
  change evalPSFun (7 * m1) F - evalPSFun (7 * m2) F = _
  unfold evalPSFun
  have hs1 := summable_powerSeries_term F (dvd_mul_right 7 m1)
  have hs2 := summable_powerSeries_term F (dvd_mul_right 7 m2)
  have hsub := hs1.sub hs2
  rw [← hs1.tsum_sub hs2]
  rw [hsub.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsub).tsum_eq_zero_add]
  have h0 : PowerSeries.coeff 0 F * (7 * m1) ^ 0 - PowerSeries.coeff 0 F * (7 * m2) ^ 0 = 0 := by
    simp
  have h1 : PowerSeries.coeff 1 F * (7 * m1) ^ 1 - PowerSeries.coeff 1 F * (7 * m2) ^ 1 =
      7 * (m1 - m2) * PowerSeries.coeff 1 F := by ring
  have htail :
      (∑' k : ℕ, (PowerSeries.coeff (k + 2) F * (7 * m1) ^ (k + 2)
        - PowerSeries.coeff (k + 2) F * (7 * m2) ^ (k + 2))) =
      7 * (m1 - m2) * (7 * ∑' k : ℕ, termR k) := by
    rw [← mul_assoc, ← hsumR.tsum_mul_left (7 * (m1 - m2) * 7)]
    congr 1; funext k
    dsimp only [termR]
    rw [mul_pow, mul_pow, ← mul_sub, ← mul_sub, pow_sub_pow_eq_sub_mul_sum m1 m2 (k + 1)]
    have h7pow : (7 : ℤ_[7]) ^ (k + 2) = 7 * 7 * (7 : ℤ_[7]) ^ k := by ring
    rw [h7pow]; ring
  rw [h0, h1, htail]; ring

theorem seven_dvd_evalPS_of_dvd_coeff0 (F : PowerSeries ℤ_[7])
    (h0 : (7 : ℤ_[7]) ∣ PowerSeries.coeff 0 F) (m : ℤ_[7]) :
    (7 : ℤ_[7]) ∣ evalPS (7 * m) (dvd_mul_right 7 m) F := by
  rw [← toZMod_eq_zero_iff_dvd_seven, toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff,
    toZMod_eq_zero_iff_dvd_seven]
  exact h0

private lemma seven_ne_zero_padicInt : (7 : ℤ_[7]) ≠ 0 := by
  intro h0
  have := congrArg (fun z : ℤ_[7] => (z : ℚ_[7])) h0
  have h7c : ((7 : ℤ_[7]) : ℚ_[7]) = (7 : ℚ_[7]) := padicInt_coe_ofNat 7
  rw [h7c, PadicInt.coe_zero] at this
  norm_num at this

/-- **Power-Series Hensel Contraction Lemma Over `ℤ_[7]`**:
  any formal power series `F ∈ ℤ_[7][[T]]` with `7 ∣ F.coeff 0` and `F.coeff 1 ≢ 0 (mod 7)`
  has a **UNIQUE** root `m ∈ ℤ_[7]` of `F(7 * m) = 0`. -/
theorem powerSeries_hensel_unique_root (F : PowerSeries ℤ_[7])
    (h0 : (7 : ℤ_[7]) ∣ PowerSeries.coeff 0 F)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1 F) ≠ 0) :
    ∃! m : ℤ_[7], evalPS (7 * m) (dvd_mul_right 7 m) F = 0 := by
  let inv1 : ℤ_[7] := invOfToZModNeZero (PowerSeries.coeff 1 F) h1
  let G : ℤ_[7] → ℤ_[7] := fun m => m - inv1 * divSeven (seven_dvd_evalPS_of_dvd_coeff0 F h0 m)
  have hG_sub : ∀ m1 m2 : ℤ_[7], ∃ R : ℤ_[7], G m1 - G m2 = -(7 : ℤ_[7]) * inv1 * R * (m1 - m2) := by
    intro m1 m2
    rcases evalPS_sub_eq F m1 m2 with ⟨R, hR⟩
    refine ⟨R, ?_⟩
    have h7mul : (7 : ℤ_[7]) * (G m1 - G m2) =
        (7 : ℤ_[7]) * (-(7 : ℤ_[7]) * inv1 * R * (m1 - m2)) := by
      have hd1 := seven_mul_divSeven (seven_dvd_evalPS_of_dvd_coeff0 F h0 m1)
      have hd2 := seven_mul_divSeven (seven_dvd_evalPS_of_dvd_coeff0 F h0 m2)
      have hinv : inv1 * PowerSeries.coeff 1 F = 1 := invOfToZModNeZero_mul _ h1
      calc (7 : ℤ_[7]) * (G m1 - G m2)
          = 7 * (m1 - m2) - inv1 * (7 * divSeven (seven_dvd_evalPS_of_dvd_coeff0 F h0 m1)
              - 7 * divSeven (seven_dvd_evalPS_of_dvd_coeff0 F h0 m2)) := by dsimp [G]; ring
        _ = 7 * (m1 - m2) - inv1 * (7 * (m1 - m2) * (PowerSeries.coeff 1 F + 7 * R)) := by
              rw [hd1, hd2, hR]
        _ = 7 * (m1 - m2) * (1 - inv1 * PowerSeries.coeff 1 F - 7 * inv1 * R) := by ring
        _ = (7 : ℤ_[7]) * (-(7 : ℤ_[7]) * inv1 * R * (m1 - m2)) := by rw [hinv]; ring
    exact mul_left_cancel₀ seven_ne_zero_padicInt h7mul
  have hK : ContractingWith ⟨(7 : ℝ)⁻¹, by positivity⟩ G := by
    refine ⟨NNReal.coe_lt_coe.mp (by change (7 : ℝ)⁻¹ < 1; norm_num),
      LipschitzWith.of_dist_le_mul fun m1 m2 => ?_⟩
    rcases hG_sub m1 m2 with ⟨R, hR⟩
    rw [dist_eq_norm, dist_eq_norm, hR]
    change ‖-(7 : ℤ_[7]) * inv1 * R * (m1 - m2)‖ ≤ (7 : ℝ)⁻¹ * ‖m1 - m2‖
    rw [norm_mul, norm_mul, norm_mul, norm_neg]
    have h7n : ‖(7 : ℤ_[7])‖ = (7 : ℝ)⁻¹ := by
      have h7c : ((7 : ℤ_[7]) : ℚ_[7]) = (7 : ℚ_[7]) := padicInt_coe_ofNat 7
      rw [PadicInt.norm_def, h7c]
      simpa using padic_norm_seven_pow 1
    rw [h7n]
    calc (7 : ℝ)⁻¹ * ‖inv1‖ * ‖R‖ * ‖m1 - m2‖
        ≤ (7 : ℝ)⁻¹ * 1 * 1 * ‖m1 - m2‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply mul_le_mul (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity))
            (PadicInt.norm_le_one _) (norm_nonneg _) (by positivity)
      _ = (7 : ℝ)⁻¹ * ‖m1 - m2‖ := by ring
  have hfix_iff : ∀ m : ℤ_[7], Function.IsFixedPt G m ↔ evalPS (7 * m) (dvd_mul_right 7 m) F = 0 := by
    intro m
    constructor
    · intro hfix
      have h0' : inv1 * divSeven (seven_dvd_evalPS_of_dvd_coeff0 F h0 m) = 0 := by
        change m - inv1 * divSeven (seven_dvd_evalPS_of_dvd_coeff0 F h0 m) = m at hfix
        linear_combination -hfix
      have hd0 : divSeven (seven_dvd_evalPS_of_dvd_coeff0 F h0 m) = 0 := by
        have hm := congrArg (PowerSeries.coeff 1 F * ·) h0'
        rw [← mul_assoc, mul_invOfToZModNeZero _ h1, one_mul, mul_zero] at hm
        exact hm
      rw [← seven_mul_divSeven (seven_dvd_evalPS_of_dvd_coeff0 F h0 m), hd0, mul_zero]
    · intro hev
      have hd0 : divSeven (seven_dvd_evalPS_of_dvd_coeff0 F h0 m) = 0 := by
        apply mul_left_cancel₀ seven_ne_zero_padicInt
        rw [seven_mul_divSeven, mul_zero, hev]
      change m - inv1 * divSeven (seven_dvd_evalPS_of_dvd_coeff0 F h0 m) = m
      rw [hd0, mul_zero, sub_zero]
  refine ⟨ContractingWith.fixedPoint G hK, (hfix_iff _).mp (ContractingWith.fixedPoint_isFixedPt hK), ?_⟩
  intro y hy
  exact ContractingWith.fixedPoint_unique hK ((hfix_iff y).mpr hy)

/-- Exact mod `7^4` root identification: if `F(7*m) = 0` and `F(7*m0) ≡ 0 (mod 7^5)`
  with `F.coeff 1 ≢ 0 (mod 7)`, then `m ≡ m0 (mod 7^4)`. -/
theorem powerSeries_hensel_root_toZModPow4 (F : PowerSeries ℤ_[7])
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1 F) ≠ 0) {m m0 : ℤ_[7]}
    (hm : evalPS (7 * m) (dvd_mul_right 7 m) F = 0)
    (hm0 : PadicInt.toZModPow 5 (evalPS (7 * m0) (dvd_mul_right 7 m0) F) = 0) :
    PadicInt.toZModPow 4 m = PadicInt.toZModPow 4 m0 := by
  rcases evalPS_sub_eq F m m0 with ⟨R, hR⟩
  rw [hm, zero_sub] at hR
  have hd5 : (7 : ℤ_[7]) ^ 5 ∣ evalPS (7 * m0) (dvd_mul_right 7 m0) F :=
    (toZModPow_eq_zero_iff_dvd_seven_pow 5 _).mp hm0
  have hd5_rhs : (7 : ℤ_[7]) ^ 5 ∣ 7 * (m - m0) * (PowerSeries.coeff 1 F + 7 * R) := by
    rw [← hR]; exact dvd_neg.mpr hd5
  have hunit : IsUnit (PowerSeries.coeff 1 F + 7 * R) := by
    rw [isUnit_iff_toZMod_ne_zero, map_add, map_mul, map_ofNat]
    have h7 : (7 : ZMod 7) = 0 := by decide
    rw [h7, zero_mul, add_zero]
    exact h1
  have hd5' : (7 : ℤ_[7]) ^ 5 ∣ 7 * (m - m0) := hunit.dvd_mul_right.mp hd5_rhs
  have hd4 : (7 : ℤ_[7]) ^ 4 ∣ (m - m0) := by
    have hpow : (7 : ℤ_[7]) ^ 5 = 7 * (7 : ℤ_[7]) ^ 4 := by ring
    rw [hpow] at hd5'
    exact (mul_dvd_mul_iff_left seven_ne_zero_padicInt).mp hd5'
  have hz := (toZModPow_eq_zero_iff_dvd_seven_pow 4 _).mpr hd4
  rw [map_sub, sub_eq_zero] at hz
  exact hz

/-- Exact mod `7^5` evaluation of `evalPS (7 * m)` depends only on `toModSer5 F` and `m mod 7^5`. -/
def evalModSer5AtSevenMul (s : ModSer5) (mm : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  s.c0 + s.c1 * (7 * mm) + s.c2 * (7 * mm) ^ 2 + s.c3 * (7 * mm) ^ 3 + s.c4 * (7 * mm) ^ 4

theorem toZModPow5_evalPS_seven_mul (F : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    PadicInt.toZModPow 5 (evalPS (7 * m) (dvd_mul_right 7 m) F) =
      evalModSer5AtSevenMul (toModSer5 F) (PadicInt.toZModPow 5 m) := by
  change PadicInt.toZModPow 5 (evalPSFun (7 * m) F) = _
  rw [toZModPow_evalPSFun 5 F (dvd_mul_right 7 m)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [evalModSer5AtSevenMul, toModSer5, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    pow_zero, mul_one, pow_one, map_mul, map_ofNat]

/-- Universal congruence for Hensel roots: if `toModSer5 F1 = toModSer5 F2` and both have roots
  `m1, m2`, then `m1 ≡ m2 (mod 7^4)`. -/
theorem powerSeries_hensel_root_congr_mod4 {F1 F2 : PowerSeries ℤ_[7]}
    (heq : toModSer5 F1 = toModSer5 F2)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1 F1) ≠ 0) {m1 m2 : ℤ_[7]}
    (hm1 : evalPS (7 * m1) (dvd_mul_right 7 m1) F1 = 0)
    (hm2 : evalPS (7 * m2) (dvd_mul_right 7 m2) F2 = 0) :
    PadicInt.toZModPow 4 m1 = PadicInt.toZModPow 4 m2 := by
  refine powerSeries_hensel_root_toZModPow4 F1 h1 hm1 ?_
  rw [toZModPow5_evalPS_seven_mul, heq, ← toZModPow5_evalPS_seven_mul, hm2, map_zero]

/-! ## Section 5: Khuri-Makdisi Readout Space `S5_space`, Certificates, and `log7BasisMat` -/

/-- Dual numbers `(ZMod 7)[ε]/(ε^2)` for fast `O(T^2)` reduction mod `7` of `PowerSeries ℤ_[7]`. -/
structure DualZ7 where
  c0 : ZMod 7
  c1 : ZMod 7
  deriving DecidableEq

theorem DualZ7.ext {x y : DualZ7} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) : x = y := by
  cases x; cases y; cases h0; cases h1; rfl

namespace DualZ7

def zero : DualZ7 := ⟨0, 0⟩
def one : DualZ7 := ⟨1, 0⟩
def ofConst (a : ZMod 7) : DualZ7 := ⟨a, 0⟩
def neg (a : DualZ7) : DualZ7 := ⟨-a.c0, -a.c1⟩
def sum (a b : DualZ7) : DualZ7 := ⟨a.c0 + b.c0, a.c1 + b.c1⟩
def diff (a b : DualZ7) : DualZ7 := ⟨a.c0 - b.c0, a.c1 - b.c1⟩
def mul (a b : DualZ7) : DualZ7 := ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0⟩

instance : Zero DualZ7 := ⟨zero⟩
instance : One DualZ7 := ⟨one⟩
instance : Add DualZ7 := ⟨sum⟩
instance : Neg DualZ7 := ⟨neg⟩
instance : Sub DualZ7 := ⟨diff⟩
instance : Mul DualZ7 := ⟨mul⟩
instance : NatCast DualZ7 := ⟨fun n => ofConst n⟩
instance : IntCast DualZ7 := ⟨fun z => ofConst z⟩

@[simp] lemma zero_c0 : (0 : DualZ7).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : DualZ7).c1 = 0 := rfl
@[simp] lemma one_c0 : (1 : DualZ7).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : DualZ7).c1 = 0 := rfl
@[simp] lemma sum_c0 (a b : DualZ7) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma sum_c1 (a b : DualZ7) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma neg_c0 (a : DualZ7) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : DualZ7) : (-a).c1 = -a.c1 := rfl
@[simp] lemma sub_c0 (a b : DualZ7) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : DualZ7) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma mul_c0 (a b : DualZ7) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma mul_c1 (a b : DualZ7) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma ofConst_c0 (a : ZMod 7) : (ofConst a).c0 = a := rfl
@[simp] lemma ofConst_c1 (a : ZMod 7) : (ofConst a).c1 = 0 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : DualZ7).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : DualZ7).c1 = 0 := rfl
@[simp] lemma intCast_c0 (z : ℤ) : (z : DualZ7).c0 = z := rfl
@[simp] lemma intCast_c1 (z : ℤ) : (z : DualZ7).c1 = 0 := rfl

instance : CommRing DualZ7 :=
  { zero_add := fun a => by apply DualZ7.ext <;> simp, add_zero := fun a => by apply DualZ7.ext <;> simp,
    nsmul := nsmulRec, add_assoc := fun a b c => by apply DualZ7.ext <;> simp <;> ring,
    zsmul := zsmulRec, add_comm := fun a b => by apply DualZ7.ext <;> simp <;> ring,
    natCast := Nat.cast, natCast_zero := by apply DualZ7.ext <;> simp, natCast_succ := fun n => by apply DualZ7.ext <;> simp,
    intCast := Int.cast, intCast_ofNat := fun n => by apply DualZ7.ext <;> simp, intCast_negSucc := fun n => by apply DualZ7.ext <;> simp,
    neg_add_cancel := fun a => by apply DualZ7.ext <;> simp,
    left_distrib := fun a b c => by apply DualZ7.ext <;> simp <;> ring,
    right_distrib := fun a b c => by apply DualZ7.ext <;> simp <;> ring,
    zero_mul := fun a => by apply DualZ7.ext <;> simp, mul_zero := fun a => by apply DualZ7.ext <;> simp,
    mul_assoc := fun a b c => by apply DualZ7.ext <;> simp <;> ring,
    one_mul := fun a => by apply DualZ7.ext <;> simp, mul_one := fun a => by apply DualZ7.ext <;> simp,
    mul_comm := fun a b => by apply DualZ7.ext <;> simp <;> ring,
    sub_eq_add_neg := fun a b => by apply DualZ7.ext <;> simp [sub_eq_add_neg] }

def ofConstHom : ZMod 7 →+* DualZ7 where
  toFun := ofConst
  map_one' := rfl
  map_mul' a b := by apply DualZ7.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply DualZ7.ext <;> simp

@[simp] lemma ofConstHom_apply (a : ZMod 7) : ofConstHom a = ofConst a := rfl

end DualZ7

def modSer5OfConstHom : ZMod (7 ^ 5) →+* ModSer5 where
  toFun := ModSer5.ofConst
  map_one' := rfl
  map_mul' a b := by apply ModSer5.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply ModSer5.ext <;> simp

@[simp] lemma modSer5OfConstHom_apply (a : ZMod (7 ^ 5)) :
    modSer5OfConstHom a = ModSer5.ofConst a := rfl

def mod5To7 : ZMod (7 ^ 5) →+* ZMod 7 :=
  ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7)

def modSer5ToDualZ7 : ModSer5 →+* DualZ7 where
  toFun s := ⟨mod5To7 s.c0, mod5To7 s.c1⟩
  map_one' := by apply DualZ7.ext <;> simp [mod5To7]
  map_mul' a b := by apply DualZ7.ext <;> simp [mod5To7]
  map_zero' := by apply DualZ7.ext <;> simp [mod5To7]
  map_add' a b := by apply DualZ7.ext <;> simp [mod5To7]

/-- Canonical mod-`7` first-order truncation homomorphism `PowerSeries ℤ_[7] →+* DualZ7`. -/
noncomputable def toDualZ7 : PowerSeries ℤ_[7] →+* DualZ7 :=
  modSer5ToDualZ7.comp toModSer5

theorem toDualZ7_c0 (f : PowerSeries ℤ_[7]) :
    (toDualZ7 f).c0 = PadicInt.toZMod (PowerSeries.coeff 0 f) := by
  change mod5To7 (PadicInt.toZModPow 5 (PowerSeries.coeff 0 f)) = _
  exact toZMod_comp_toZModPow 5 (by omega) _

theorem toDualZ7_c1 (f : PowerSeries ℤ_[7]) :
    (toDualZ7 f).c1 = PadicInt.toZMod (PowerSeries.coeff 1 f) := by
  change mod5To7 (PadicInt.toZModPow 5 (PowerSeries.coeff 1 f)) = _
  exact toZMod_comp_toZModPow 5 (by omega) _

theorem toDualZ7_C (c : ℤ_[7]) :
    toDualZ7 (PowerSeries.C c) = DualZ7.ofConstHom (PadicInt.toZMod c) := by
  apply DualZ7.ext
  · rw [toDualZ7_c0]; simp
  · rw [toDualZ7_c1]; simp

/-- Basis conics of `W_B3 = H^0(2K - (P1 + P2 + P3))` in `Stage2.V 2 R` (`proto_km_logs.py`). -/
def b3Conic0 (R : Type*) [CommRing R] : Stage2.V 2 R :=
  Stage2.monToV 2 2 0 0 - Stage2.monToV 2 1 1 0 - Stage2.monToV 2 0 0 2

def b3Conic1 (R : Type*) [CommRing R] : Stage2.V 2 R :=
  Stage2.monToV 2 1 0 1 - Stage2.monToV 2 0 0 2

def b3Conic2 (R : Type*) [CommRing R] : Stage2.V 2 R :=
  Stage2.monToV 2 0 1 1

/-- Universal readout conic `q_ref = X^2 - X*Y + Y*Z - Z^2 = b3Conic0 + b3Conic2`. -/
def qRefConic (R : Type*) [CommRing R] : Stage2.V 2 R :=
  b3Conic0 R + b3Conic2 R

/-- 3-dimensional conic space `W_B3 ≤ V 2 R` vanishing at `B3 = (P1, P2, P3)`. -/
def W_B3 (R : Type*) [CommRing R] : Submodule R (Stage2.V 2 R) :=
  Submodule.span R {b3Conic0 R, b3Conic1 R, b3Conic2 R}

/-- Residual 5-point readout quartic subspace `S5_space R = (qRefConic * V_4 : W_B3) ≤ V 4 R`. -/
def S5_space (R : Type*) [CommRing R] : Submodule R (Stage2.V 4 R) :=
  Stage2.colonSubspace 4 2 (W_B3 R) (Stage2.principalMulRight 4 2 (qRefConic R))

/-- Canonical mod-`7` readout quartic `u0_L0L1 * qRefConic ∈ V 4 R`. -/
def u0qRef (R : Type*) [CommRing R] : Stage2.V 4 R :=
  Stage2.mulV 2 2 (Stage2.u0_L0L1_conic R) (qRefConic R)

/-- All three basis conics `b3Conic0, b3Conic1, b3Conic2` vanish on `B3 = (P1, P2, P3)`. -/
theorem evalV_b3Conics_zero_at_B3 (R : Type*) [CommRing R] :
    Stage2.evalV 2 (b3Conic0 R) 0 1 0 = 0 ∧
    Stage2.evalV 2 (b3Conic0 R) 1 1 0 = 0 ∧
    Stage2.evalV 2 (b3Conic0 R) 1 0 1 = 0 ∧
    Stage2.evalV 2 (b3Conic1 R) 0 1 0 = 0 ∧
    Stage2.evalV 2 (b3Conic1 R) 1 1 0 = 0 ∧
    Stage2.evalV 2 (b3Conic1 R) 1 0 1 = 0 ∧
    Stage2.evalV 2 (b3Conic2 R) 0 1 0 = 0 ∧
    Stage2.evalV 2 (b3Conic2 R) 1 1 0 = 0 ∧
    Stage2.evalV 2 (b3Conic2 R) 1 0 1 = 0 := by
  have hP1 : qfPoly (0 : R) 1 0 = 0 := by unfold qfPoly; ring
  have hP2 : qfPoly (1 : R) 1 0 = 0 := by unfold qfPoly; ring
  have hP3 : qfPoly (1 : R) 0 1 = 0 := by unfold qfPoly; ring
  have hsub : ∀ u v : Stage2.V 2 R, ∀ x y z : R,
      Stage2.evalV 2 (u - v) x y z = Stage2.evalV 2 u x y z - Stage2.evalV 2 v x y z := by
    intro u v x y z
    have h := Stage2.evalV_add 2 (u - v) v x y z
    rw [sub_add_cancel] at h
    linear_combination -h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [b3Conic0, b3Conic1, b3Conic2, hsub,
      Stage2.evalV_monToV (by decide : 2 + 0 + 0 = 2) _ _ _ hP1,
      Stage2.evalV_monToV (by decide : 1 + 1 + 0 = 2) _ _ _ hP1,
      Stage2.evalV_monToV (by decide : 0 + 0 + 2 = 2) _ _ _ hP1,
      Stage2.evalV_monToV (by decide : 1 + 0 + 1 = 2) _ _ _ hP1,
      Stage2.evalV_monToV (by decide : 0 + 1 + 1 = 2) _ _ _ hP1,
      Stage2.evalV_monToV (by decide : 2 + 0 + 0 = 2) _ _ _ hP2,
      Stage2.evalV_monToV (by decide : 1 + 1 + 0 = 2) _ _ _ hP2,
      Stage2.evalV_monToV (by decide : 0 + 0 + 2 = 2) _ _ _ hP2,
      Stage2.evalV_monToV (by decide : 1 + 0 + 1 = 2) _ _ _ hP2,
      Stage2.evalV_monToV (by decide : 0 + 1 + 1 = 2) _ _ _ hP2,
      Stage2.evalV_monToV (by decide : 2 + 0 + 0 = 2) _ _ _ hP3,
      Stage2.evalV_monToV (by decide : 1 + 1 + 0 = 2) _ _ _ hP3,
      Stage2.evalV_monToV (by decide : 0 + 0 + 2 = 2) _ _ _ hP3,
      Stage2.evalV_monToV (by decide : 1 + 0 + 1 = 2) _ _ _ hP3,
      Stage2.evalV_monToV (by decide : 0 + 1 + 1 = 2) _ _ _ hP3] <;> ring

/-- Explicit cofactor membership criterion for `f ∈ S5_space R`. -/
theorem mem_S5_space_of_cofactors {R : Type*} [CommRing R] {f g0 g1 g2 : Stage2.V 4 R}
    (h0 : Stage2.mulV 4 2 f (b3Conic0 R) = Stage2.mulV 4 2 g0 (qRefConic R))
    (h1 : Stage2.mulV 4 2 f (b3Conic1 R) = Stage2.mulV 4 2 g1 (qRefConic R))
    (h2 : Stage2.mulV 4 2 f (b3Conic2 R) = Stage2.mulV 4 2 g2 (qRefConic R)) :
    f ∈ S5_space R := by
  rw [S5_space, Stage2.mem_colonSubspace_iff]
  intro c hc
  refine Submodule.span_induction
    (p := fun c' _ => Stage2.mulV 4 2 f c' ∈ Stage2.principalMulRight 4 2 (qRefConic R))
    ?_ ?_ ?_ ?_ hc
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨g0, h0.symm⟩
    · exact ⟨g1, h1.symm⟩
    · exact ⟨g2, h2.symm⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ ihx ihy; rw [map_add]; exact Submodule.add_mem _ ihx ihy
  · intro r x _ ihx; rw [map_smul]; exact Submodule.smul_mem _ r ihx

/-- Construct a vector in `Stage2.V 4 R` from its 14 coefficients in `BASIS[4]` order:
  `(4,0,0), (3,1,0), (2,2,0), (2,1,1), (2,0,2), (1,3,0), (1,2,1), (1,1,2), (1,0,3),
   (0,4,0), (0,3,1), (0,2,2), (0,1,3), (0,0,4)`. -/
def mkV4 {R : Type*} [CommRing R]
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : R) : Stage2.V 4 R :=
  fun m =>
    match m.1 with
    | (4, 0, 0) => c0
    | (3, 1, 0) => c1
    | (2, 2, 0) => c2
    | (2, 1, 1) => c3
    | (2, 0, 2) => c4
    | (1, 3, 0) => c5
    | (1, 2, 1) => c6
    | (1, 1, 2) => c7
    | (1, 0, 3) => c8
    | (0, 4, 0) => c9
    | (0, 3, 1) => c10
    | (0, 2, 2) => c11
    | (0, 1, 3) => c12
    | (0, 0, 4) => c13
    | _ => 0

theorem mapV_mkV4 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : R) :
    Stage2.mapV 4 φ (mkV4 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13) =
      mkV4 (φ c0) (φ c1) (φ c2) (φ c3) (φ c4) (φ c5) (φ c6) (φ c7)
        (φ c8) (φ c9) (φ c10) (φ c11) (φ c12) (φ c13) := by
  ext ⟨⟨a, b, c⟩, _⟩
  simp only [Stage2.mapV, mkV4]
  split <;> simp

/-- Formal power-series pullback of a quartic `f ∈ V 4 ℤ_[7]` along `diskSpec Q`. -/
noncomputable def evalV4_PS (f : Stage2.V 4 ℤ_[7]) (Q : Disk11) : PowerSeries ℤ_[7] :=
  Stage2.evalV 4 (Stage2.mapV 4 PowerSeries.C f) (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS

theorem evalPS_evalV4_PS (f : Stage2.V 4 ℤ_[7]) (Q : Disk11) (m : ℤ_[7]) :
    evalPS (7 * m) (dvd_mul_right 7 m) (evalV4_PS f Q) =
      Stage2.evalV 4 f (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 := by
  unfold evalV4_PS
  rw [Stage2.mapV_evalV 4 (evalPS (7 * m) (dvd_mul_right 7 m))]
  have hmap : Stage2.mapV 4 (evalPS (7 * m) (dvd_mul_right 7 m)) (Stage2.mapV 4 PowerSeries.C f) = f := by
    ext t; simp [Stage2.mapV, evalPS_C]
  rw [hmap]
  rfl

theorem toModSer5_evalV4_PS (f : Stage2.V 4 ℤ_[7]) (Q : Disk11) :
    toModSer5 (evalV4_PS f Q) =
      Stage2.evalV 4 (Stage2.mapV 4 modSer5OfConstHom (Stage2.mapV 4 (PadicInt.toZModPow 5) f))
        (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
  unfold evalV4_PS
  rw [Stage2.mapV_evalV 4 toModSer5]
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  rw [hx, hy, hz]
  congr 1
  funext t
  simp only [Stage2.mapV, toModSer5_C, modSer5OfConstHom_apply]

theorem toDualZ7_evalV4_PS (f : Stage2.V 4 ℤ_[7]) (Q : Disk11) :
    toDualZ7 (evalV4_PS f Q) =
      Stage2.evalV 4 (Stage2.mapV 4 DualZ7.ofConstHom (Stage2.mapV 4 PadicInt.toZMod f))
        (modSer5ToDualZ7 (diskX5 Q)) (modSer5ToDualZ7 (diskY5 Q)) (modSer5ToDualZ7 (diskZ5 Q)) := by
  unfold evalV4_PS
  rw [Stage2.mapV_evalV 4 toDualZ7]
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  have hdx : toDualZ7 (diskSpec Q).xPS = modSer5ToDualZ7 (diskX5 Q) := congrArg modSer5ToDualZ7 hx
  have hdy : toDualZ7 (diskSpec Q).yPS = modSer5ToDualZ7 (diskY5 Q) := congrArg modSer5ToDualZ7 hy
  have hdz : toDualZ7 (diskSpec Q).zPS = modSer5ToDualZ7 (diskZ5 Q) := congrArg modSer5ToDualZ7 hz
  rw [hdx, hdy, hdz]
  congr 1
  funext t
  simp [Stage2.mapV, toDualZ7_C]

/-- Transversality of `u0qRef` at the three readout basepoints `B3 = (P1, P2, P3)` modulo `7`:
  `u0qRef` has a simple zero (`c0 = 0`, `c1 ≠ 0`) on each of the three disks `P1, P2, P3`. -/
theorem toDualZ7_u0qRef_at_B3 :
    Stage2.evalV 4 (Stage2.mapV 4 DualZ7.ofConstHom (u0qRef (ZMod 7)))
      (modSer5ToDualZ7 (diskX5 .P1)) (modSer5ToDualZ7 (diskY5 .P1)) (modSer5ToDualZ7 (diskZ5 .P1)) = ⟨0, 1⟩ ∧
    Stage2.evalV 4 (Stage2.mapV 4 DualZ7.ofConstHom (u0qRef (ZMod 7)))
      (modSer5ToDualZ7 (diskX5 .P2)) (modSer5ToDualZ7 (diskY5 .P2)) (modSer5ToDualZ7 (diskZ5 .P2)) = ⟨0, 3⟩ ∧
    Stage2.evalV 4 (Stage2.mapV 4 DualZ7.ofConstHom (u0qRef (ZMod 7)))
      (modSer5ToDualZ7 (diskX5 .P3)) (modSer5ToDualZ7 (diskY5 .P3)) (modSer5ToDualZ7 (diskZ5 .P3)) = ⟨0, 1⟩ := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem evalV4_PS_hensel_hyps {f : Stage2.V 4 ℤ_[7]}
    (hf7 : Stage2.mapV 4 PadicInt.toZMod f = u0qRef (ZMod 7))
    {Q : Disk11} (hQ : Q = .P1 ∨ Q = .P2 ∨ Q = .P3) :
    (7 : ℤ_[7]) ∣ PowerSeries.coeff 0 (evalV4_PS f Q) ∧
    PadicInt.toZMod (PowerSeries.coeff 1 (evalV4_PS f Q)) ≠ 0 := by
  have hd := toDualZ7_evalV4_PS f Q
  rw [hf7] at hd
  rcases toDualZ7_u0qRef_at_B3 with ⟨hP1, hP2, hP3⟩
  rcases hQ with rfl | rfl | rfl
  · rw [hP1] at hd
    refine ⟨(toZMod_eq_zero_iff_dvd_seven _).mp ?_, ?_⟩
    · rw [← toDualZ7_c0, hd]
    · rw [← toDualZ7_c1, hd]; decide
  · rw [hP2] at hd
    refine ⟨(toZMod_eq_zero_iff_dvd_seven _).mp ?_, ?_⟩
    · rw [← toDualZ7_c0, hd]
    · rw [← toDualZ7_c1, hd]; decide
  · rw [hP3] at hd
    refine ⟨(toZMod_eq_zero_iff_dvd_seven _).mp ?_, ?_⟩
    · rw [← toDualZ7_c0, hd]
    · rw [← toDualZ7_c1, hd]; decide

/-- **Khuri-Makdisi Readout Root Existence & Uniqueness**:
  for EVERY `f : Stage2.V 4 ℤ_[7]` reducing to `u0qRef (ZMod 7)` modulo `7`, and each
  `Q ∈ {P1, P2, P3}`, `f` vanishes at a UNIQUE point `diskParam Q m` in the residue disk of `Q`. -/
theorem km_readout_unique_root {f : Stage2.V 4 ℤ_[7]}
    (hf7 : Stage2.mapV 4 PadicInt.toZMod f = u0qRef (ZMod 7))
    {Q : Disk11} (hQ : Q = .P1 ∨ Q = .P2 ∨ Q = .P3) :
    ∃! m : ℤ_[7], Stage2.evalV 4 f (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 = 0 := by
  rcases evalV4_PS_hensel_hyps hf7 hQ with ⟨h0, h1⟩
  have huniq := powerSeries_hensel_unique_root (evalV4_PS f Q) h0 h1
  simpa only [evalPS_evalV4_PS] using huniq

/-- The unique 7-adic readout root `m ∈ ℤ_[7]` of `f` on disk `Q ∈ {P1, P2, P3}`. -/
noncomputable def kmReadoutRoot (f : Stage2.V 4 ℤ_[7])
    (hf7 : Stage2.mapV 4 PadicInt.toZMod f = u0qRef (ZMod 7))
    (Q : Disk11) (hQ : Q = .P1 ∨ Q = .P2 ∨ Q = .P3) : ℤ_[7] :=
  Classical.choose (km_readout_unique_root hf7 hQ).exists

theorem kmReadoutRoot_spec (f : Stage2.V 4 ℤ_[7])
    (hf7 : Stage2.mapV 4 PadicInt.toZMod f = u0qRef (ZMod 7))
    (Q : Disk11) (hQ : Q = .P1 ∨ Q = .P2 ∨ Q = .P3) :
    Stage2.evalV 4 f
      (diskParam Q (kmReadoutRoot f hf7 Q hQ)).1
      (diskParam Q (kmReadoutRoot f hf7 Q hQ)).2.1
      (diskParam Q (kmReadoutRoot f hf7 Q hQ)).2.2 = 0 :=
  Classical.choose_spec (km_readout_unique_root hf7 hQ).exists

/-- The Khuri-Makdisi formal-group logarithm `log₇(D) ∈ (ℤ_[7])^3` read off from a readout quartic
  `f ∈ V 4 ℤ_[7]` (`f ≡ u0qRef mod 7`), defined as
  `-(∫_{P1}^{R1} ω_i + ∫_{P2}^{R2} ω_i + ∫_{P3}^{R3} ω_i)` where `R_k = diskParam P_k (m_k)`. -/
noncomputable def kmReadoutLog (f : Stage2.V 4 ℤ_[7])
    (hf7 : Stage2.mapV 4 PadicInt.toZMod f = u0qRef (ZMod 7)) (i : Fin 3) : ℤ_[7] :=
  -(intOmega .P1 i (kmReadoutRoot f hf7 .P1 (Or.inl rfl))
    + intOmega .P2 i (kmReadoutRoot f hf7 .P2 (Or.inr (Or.inl rfl)))
    + intOmega .P3 i (kmReadoutRoot f hf7 .P3 (Or.inr (Or.inr rfl))))

theorem seven_dvd_kmReadoutLog (f : Stage2.V 4 ℤ_[7])
    (hf7 : Stage2.mapV 4 PadicInt.toZMod f = u0qRef (ZMod 7)) (i : Fin 3) :
    (7 : ℤ_[7]) ∣ kmReadoutLog f hf7 i :=
  dvd_neg.mpr (dvd_add (dvd_add (seven_dvd_intOmega _ _ _) (seven_dvd_intOmega _ _ _))
    (seven_dvd_intOmega _ _ _))

/-- Exact `659 • D1 = 659 • [P1 - P0]` Khuri-Makdisi readout quartic (`proto_km_logs.py`). -/
def fW_D1_vec (R : Type*) [CommRing R] : Stage2.V 4 R :=
  mkV4 0 1 3209 12524 5948 3384 11057 2548 12881 7070 14722 14133 435 12930

/-- Exact `659 • D2 = 659 • [P2 - P0]` Khuri-Makdisi readout quartic (`proto_km_logs.py`). -/
def fW_D2_vec (R : Type*) [CommRing R] : Stage2.V 4 R :=
  mkV4 0 1 7738 14568 7586 15242 12583 3129 7218 4613 6497 9632 10984 1051

/-- Exact `659 • D4 = 659 • [P4 - P0]` Khuri-Makdisi readout quartic (`proto_km_logs.py`). -/
def fW_D4_vec (R : Type*) [CommRing R] : Stage2.V 4 R :=
  mkV4 0 1 12176 6406 4163 10958 3301 16149 12244 16310 4453 8778 12454 10256

private def g0_D1_mod5 : Stage2.V 4 (ZMod (7 ^ 5)) :=
  mkV4 0 1 3209 12286 15279 3622 8557 14130 11026 0 0 16026 13683 3599
private def g1_D1_mod5 : Stage2.V 4 (ZMod (7 ^ 5)) :=
  mkV4 0 0 0 9976 5701 6832 7484 11938 16758 0 9737 1847 11938 1824
private def g2_D1_mod5 : Stage2.V 4 (ZMod (7 ^ 5)) :=
  mkV4 0 0 0 238 7476 16569 2500 5225 1855 7070 14722 14914 3559 9331

private def g0_D2_mod5 : Stage2.V 4 (ZMod (7 ^ 5)) :=
  mkV4 0 1 7738 6945 8062 6058 9096 5415 6266 0 0 9026 432 575
private def g1_D2_mod5 : Stage2.V 4 (ZMod (7 ^ 5)) :=
  mkV4 0 0 0 3011 12960 13797 14596 15487 6167 0 12194 2687 5932 14011
private def g2_D2_mod5 : Stage2.V 4 (ZMod (7 ^ 5)) :=
  mkV4 0 0 0 7623 16331 9184 3487 14521 952 4613 6497 606 10552 476

private def g0_D4_mod5 : Stage2.V 4 (ZMod (7 ^ 5)) :=
  mkV4 0 1 12176 1415 16042 15949 2740 12982 5293 0 0 633 9259 15184
private def g1_D4_mod5 : Stage2.V 4 (ZMod (7 ^ 5)) :=
  mkV4 0 0 0 5489 13149 11319 4516 14409 1988 0 497 7363 1900 6598
private def g2_D4_mod5 : Stage2.V 4 (ZMod (7 ^ 5)) :=
  mkV4 0 0 0 4991 4928 11816 561 3167 6951 16310 4453 8145 3195 11879

/-- All three `659 • D_k` readout quartics lie in `S5_space (ZMod (7^5))` (certified via exact cofactors). -/
theorem fW_D1_mem_S5_mod5 : fW_D1_vec (ZMod (7 ^ 5)) ∈ S5_space (ZMod (7 ^ 5)) :=
  mem_S5_space_of_cofactors (g0 := g0_D1_mod5) (g1 := g1_D1_mod5) (g2 := g2_D1_mod5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem fW_D2_mem_S5_mod5 : fW_D2_vec (ZMod (7 ^ 5)) ∈ S5_space (ZMod (7 ^ 5)) :=
  mem_S5_space_of_cofactors (g0 := g0_D2_mod5) (g1 := g1_D2_mod5) (g2 := g2_D2_mod5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem fW_D4_mem_S5_mod5 : fW_D4_vec (ZMod (7 ^ 5)) ∈ S5_space (ZMod (7 ^ 5)) :=
  mem_S5_space_of_cofactors (g0 := g0_D4_mod5) (g1 := g1_D4_mod5) (g2 := g2_D4_mod5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- All three `659 • D_k` readout quartics reduce modulo `7` to `u0qRef (ZMod 7)`. -/
theorem mapV_toZMod_fW_D1 : Stage2.mapV 4 PadicInt.toZMod (fW_D1_vec ℤ_[7]) = u0qRef (ZMod 7) := by
  rw [fW_D1_vec, mapV_mkV4]
  simp only [map_zero, map_one, map_ofNat]
  decide +kernel

theorem mapV_toZMod_fW_D2 : Stage2.mapV 4 PadicInt.toZMod (fW_D2_vec ℤ_[7]) = u0qRef (ZMod 7) := by
  rw [fW_D2_vec, mapV_mkV4]
  simp only [map_zero, map_one, map_ofNat]
  decide +kernel

theorem mapV_toZMod_fW_D4 : Stage2.mapV 4 PadicInt.toZMod (fW_D4_vec ℤ_[7]) = u0qRef (ZMod 7) := by
  rw [fW_D4_vec, mapV_mkV4]
  simp only [map_zero, map_one, map_ofNat]
  decide +kernel

theorem mapV_toZModPow5_fW_D1 :
    Stage2.mapV 4 (PadicInt.toZModPow 5) (fW_D1_vec ℤ_[7]) = fW_D1_vec (ZMod (7 ^ 5)) := by
  rw [fW_D1_vec, fW_D1_vec, mapV_mkV4]; simp only [map_zero, map_one, map_ofNat]

theorem mapV_toZModPow5_fW_D2 :
    Stage2.mapV 4 (PadicInt.toZModPow 5) (fW_D2_vec ℤ_[7]) = fW_D2_vec (ZMod (7 ^ 5)) := by
  rw [fW_D2_vec, fW_D2_vec, mapV_mkV4]; simp only [map_zero, map_one, map_ofNat]

theorem mapV_toZModPow5_fW_D4 :
    Stage2.mapV 4 (PadicInt.toZModPow 5) (fW_D4_vec ℤ_[7]) = fW_D4_vec (ZMod (7 ^ 5)) := by
  rw [fW_D4_vec, fW_D4_vec, mapV_mkV4]; simp only [map_zero, map_one, map_ofNat]

private lemma kmReadoutRoot_toZModPow4_of_eval5
    {f : Stage2.V 4 ℤ_[7]} (hf7 : Stage2.mapV 4 PadicInt.toZMod f = u0qRef (ZMod 7))
    {f5 : Stage2.V 4 (ZMod (7 ^ 5))} (hf5 : Stage2.mapV 4 (PadicInt.toZModPow 5) f = f5)
    {Q : Disk11} (hQ : Q = .P1 ∨ Q = .P2 ∨ Q = .P3) {c : ℕ}
    (hzero : evalModSer5AtSevenMul
      (Stage2.evalV 4 (Stage2.mapV 4 modSer5OfConstHom f5) (diskX5 Q) (diskY5 Q) (diskZ5 Q))
      (c : ZMod (7 ^ 5)) = 0) :
    PadicInt.toZModPow 4 (kmReadoutRoot f hf7 Q hQ) = (c : ZMod (7 ^ 4)) := by
  have h1 := (evalV4_PS_hensel_hyps hf7 hQ).2
  have hm : evalPS (7 * kmReadoutRoot f hf7 Q hQ) (dvd_mul_right 7 _) (evalV4_PS f Q) = 0 := by
    rw [evalPS_evalV4_PS]; exact kmReadoutRoot_spec f hf7 Q hQ
  have hm0 : PadicInt.toZModPow 5 (evalPS (7 * (c : ℤ_[7])) (dvd_mul_right 7 _) (evalV4_PS f Q)) = 0 := by
    rw [toZModPow5_evalPS_seven_mul, toModSer5_evalV4_PS, hf5, map_natCast]
    exact hzero
  simpa [map_natCast] using powerSeries_hensel_root_toZModPow4 (evalV4_PS f Q) h1 hm hm0

/-- Exact mod `7^4` values of the 3 unique Hensel readout roots for ANY `ℤ_[7]` lift of `fW_D1`. -/
theorem kmReadoutRoots_D1_mod4 {f : Stage2.V 4 ℤ_[7]}
    (hf5 : Stage2.mapV 4 (PadicInt.toZModPow 5) f = fW_D1_vec (ZMod (7 ^ 5)))
    (hf7 : Stage2.mapV 4 PadicInt.toZMod f = u0qRef (ZMod 7)) :
    PadicInt.toZModPow 4 (kmReadoutRoot f hf7 .P1 (Or.inl rfl)) = 439 ∧
    PadicInt.toZModPow 4 (kmReadoutRoot f hf7 .P2 (Or.inr (Or.inl rfl))) = 1965 ∧
    PadicInt.toZModPow 4 (kmReadoutRoot f hf7 .P3 (Or.inr (Or.inr rfl))) = 1070 :=
  ⟨kmReadoutRoot_toZModPow4_of_eval5 hf7 hf5 (Or.inl rfl) (by decide +kernel),
   kmReadoutRoot_toZModPow4_of_eval5 hf7 hf5 (Or.inr (Or.inl rfl)) (by decide +kernel),
   kmReadoutRoot_toZModPow4_of_eval5 hf7 hf5 (Or.inr (Or.inr rfl)) (by decide +kernel)⟩

/-- Exact mod `7^4` values of the 3 unique Hensel readout roots for ANY `ℤ_[7]` lift of `fW_D2`. -/
theorem kmReadoutRoots_D2_mod4 {f : Stage2.V 4 ℤ_[7]}
    (hf5 : Stage2.mapV 4 (PadicInt.toZModPow 5) f = fW_D2_vec (ZMod (7 ^ 5)))
    (hf7 : Stage2.mapV 4 PadicInt.toZMod f = u0qRef (ZMod 7)) :
    PadicInt.toZModPow 4 (kmReadoutRoot f hf7 .P1 (Or.inl rfl)) = 909 ∧
    PadicInt.toZModPow 4 (kmReadoutRoot f hf7 .P2 (Or.inr (Or.inl rfl))) = 422 ∧
    PadicInt.toZModPow 4 (kmReadoutRoot f hf7 .P3 (Or.inr (Or.inr rfl))) = 1655 :=
  ⟨kmReadoutRoot_toZModPow4_of_eval5 hf7 hf5 (Or.inl rfl) (by decide +kernel),
   kmReadoutRoot_toZModPow4_of_eval5 hf7 hf5 (Or.inr (Or.inl rfl)) (by decide +kernel),
   kmReadoutRoot_toZModPow4_of_eval5 hf7 hf5 (Or.inr (Or.inr rfl)) (by decide +kernel)⟩

/-- Exact mod `7^4` values of the 3 unique Hensel readout roots for ANY `ℤ_[7]` lift of `fW_D4`. -/
theorem kmReadoutRoots_D4_mod4 {f : Stage2.V 4 ℤ_[7]}
    (hf5 : Stage2.mapV 4 (PadicInt.toZModPow 5) f = fW_D4_vec (ZMod (7 ^ 5)))
    (hf7 : Stage2.mapV 4 PadicInt.toZMod f = u0qRef (ZMod 7)) :
    PadicInt.toZModPow 4 (kmReadoutRoot f hf7 .P1 (Or.inl rfl)) = 1667 ∧
    PadicInt.toZModPow 4 (kmReadoutRoot f hf7 .P2 (Or.inr (Or.inl rfl))) = 2352 ∧
    PadicInt.toZModPow 4 (kmReadoutRoot f hf7 .P3 (Or.inr (Or.inr rfl))) = 1378 :=
  ⟨kmReadoutRoot_toZModPow4_of_eval5 hf7 hf5 (Or.inl rfl) (by decide +kernel),
   kmReadoutRoot_toZModPow4_of_eval5 hf7 hf5 (Or.inr (Or.inl rfl)) (by decide +kernel),
   kmReadoutRoot_toZModPow4_of_eval5 hf7 hf5 (Or.inr (Or.inr rfl)) (by decide +kernel)⟩

/-- Because every term of `intOmega Q i m` is divisible by `7`, `toZModPow 5 (intOmega Q i m)`
  depends only on `m (mod 7^4)`. -/
theorem toZModPow5_intOmega_of_toZModPow4 (Q : Disk11) (i : Fin 3) {m : ℤ_[7]} {c : ℕ}
    (hm : PadicInt.toZModPow 4 m = (c : ZMod (7 ^ 4))) :
    let om := diskOmega5 Q i
    let cc : ZMod (7 ^ 5) := (c : ZMod (7 ^ 5))
    PadicInt.toZModPow 5 (intOmega Q i m) =
      (7 * om.c0) * cc + (8428 * om.c1) * cc ^ 2 + (11319 * om.c2) * cc ^ 3
        + (4802 * om.c3) * cc ^ 4 := by
  have hd4 : (7 : ℤ_[7]) ^ 4 ∣ (m - (c : ℤ_[7])) :=
    (toZModPow_eq_zero_iff_dvd_seven_pow 4 _).mp (by rw [map_sub, map_natCast, hm, sub_self])
  rcases hd4 with ⟨d, hd⟩
  have hm_eq : m = (c : ℤ_[7]) + (7 : ℤ_[7]) ^ 4 * d := by linear_combination hd
  set cc : ZMod (7 ^ 5) := (c : ZMod (7 ^ 5))
  set dd : ZMod (7 ^ 5) := PadicInt.toZModPow 5 d
  have hmm : PadicInt.toZModPow 5 m = cc + (7 : ZMod (7 ^ 5)) ^ 4 * dd := by
    rw [hm_eq, map_add, map_natCast, map_mul, map_pow, map_ofNat]
  have h75 : (7 : ZMod (7 ^ 5)) * (7 : ZMod (7 ^ 5)) ^ 4 = 0 := by decide
  have h7_1 : (7 : ZMod (7 ^ 5)) * (cc + 7 ^ 4 * dd) = 7 * cc := by
    linear_combination dd * h75
  have h7_2 : (7 : ZMod (7 ^ 5)) * (cc + 7 ^ 4 * dd) ^ 2 = 7 * cc ^ 2 := by
    linear_combination (2 * cc * dd + 7 ^ 4 * dd ^ 2) * h75
  have h7_3 : (7 : ZMod (7 ^ 5)) * (cc + 7 ^ 4 * dd) ^ 3 = 7 * cc ^ 3 := by
    linear_combination (3 * cc ^ 2 * dd + 3 * cc * 7 ^ 4 * dd ^ 2 + 7 ^ 8 * dd ^ 3) * h75
  have h7_4 : (7 : ZMod (7 ^ 5)) * (cc + 7 ^ 4 * dd) ^ 4 = 7 * cc ^ 4 := by
    linear_combination
      (4 * cc ^ 3 * dd + 6 * cc ^ 2 * 7 ^ 4 * dd ^ 2 + 4 * cc * 7 ^ 8 * dd ^ 3 + 7 ^ 12 * dd ^ 4) * h75
  have h8428 : (8428 : ZMod (7 ^ 5)) = 1204 * 7 := by decide
  have h11319 : (11319 : ZMod (7 ^ 5)) = 1617 * 7 := by decide
  have h4802 : (4802 : ZMod (7 ^ 5)) = 686 * 7 := by decide
  rw [toZModPow5_intOmega, hmm]
  set om := diskOmega5 Q i
  calc (7 * om.c0) * (cc + 7 ^ 4 * dd)
        + (8428 * om.c1) * (cc + 7 ^ 4 * dd) ^ 2
        + (11319 * om.c2) * (cc + 7 ^ 4 * dd) ^ 3
        + (4802 * om.c3) * (cc + 7 ^ 4 * dd) ^ 4
      = om.c0 * (7 * (cc + 7 ^ 4 * dd))
        + (1204 * om.c1) * (7 * (cc + 7 ^ 4 * dd) ^ 2)
        + (1617 * om.c2) * (7 * (cc + 7 ^ 4 * dd) ^ 3)
        + (686 * om.c3) * (7 * (cc + 7 ^ 4 * dd) ^ 4) := by
          rw [h8428, h11319, h4802]; ring
    _ = om.c0 * (7 * cc) + (1204 * om.c1) * (7 * cc ^ 2)
        + (1617 * om.c2) * (7 * cc ^ 3) + (686 * om.c3) * (7 * cc ^ 4) := by
          rw [h7_1, h7_2, h7_3, h7_4]
    _ = (7 * om.c0) * cc + (8428 * om.c1) * cc ^ 2
        + (11319 * om.c2) * cc ^ 3 + (4802 * om.c3) * cc ^ 4 := by
          rw [h8428, h11319, h4802]; ring

/-- Multiplicative inverse of `659` in `ℤ_[7]` (`659 * inv659Z7 = 1`, `inv659Z7 ≡ 10074 (mod 7^5)`). -/
noncomputable def inv659Z7 : ℤ_[7] :=
  invOfToZModNeZero (659 : ℤ_[7]) (by rw [map_ofNat]; decide)

theorem mul_inv659Z7 : (659 : ℤ_[7]) * inv659Z7 = 1 :=
  mul_invOfToZModNeZero (659 : ℤ_[7]) (by rw [map_ofNat]; decide)

theorem toZModPow5_inv659Z7 : PadicInt.toZModPow 5 inv659Z7 = 10074 := by
  have h1 : (659 : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 inv659Z7 = 1 := by
    have hm := congrArg (PadicInt.toZModPow 5) mul_inv659Z7
    simpa only [map_mul, map_ofNat, map_one] using hm
  have h2 : (659 : ZMod (7 ^ 5)) * 10074 = 1 := by decide
  have h3 : (10074 : ZMod (7 ^ 5)) * ((659 : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 inv659Z7) = 10074 := by
    rw [h1, mul_one]
  rw [← mul_assoc, mul_comm 10074, h2, one_mul] at h3
  exact h3

/-- The `3 × 3` matrix of `log₇(659 • D_k)` on the Mordell-Weil basis `(D1, D2, D4)`
  (rows `0, 1, 2` correspond to `D1, D2, D4`; columns `0, 1, 2` to `ω_0, ω_1, ω_2`). -/
noncomputable def log7BasisMat659 : Matrix (Fin 3) (Fin 3) ℤ_[7] :=
  Matrix.of fun k i =>
    match k with
    | 0 => kmReadoutLog (fW_D1_vec ℤ_[7]) mapV_toZMod_fW_D1 i
    | 1 => kmReadoutLog (fW_D2_vec ℤ_[7]) mapV_toZMod_fW_D2 i
    | 2 => kmReadoutLog (fW_D4_vec ℤ_[7]) mapV_toZMod_fW_D4 i

/-- The `3 × 3` 7-adic logarithm matrix `log7BasisMat = (1/659) * log₇(659 • D_k)` on `(D1, D2, D4)`. -/
noncomputable def log7BasisMat : Matrix (Fin 3) (Fin 3) ℤ_[7] :=
  inv659Z7 • log7BasisMat659

theorem seven_dvd_log7BasisMat659 (k i : Fin 3) :
    (7 : ℤ_[7]) ∣ log7BasisMat659 k i := by
  fin_cases k
  · exact seven_dvd_kmReadoutLog _ _ i
  · exact seven_dvd_kmReadoutLog _ _ i
  · exact seven_dvd_kmReadoutLog _ _ i

theorem seven_dvd_log7BasisMat (k i : Fin 3) :
    (7 : ℤ_[7]) ∣ log7BasisMat k i :=
  dvd_mul_of_dvd_right (seven_dvd_log7BasisMat659 k i) inv659Z7

/-- Exact scaled `ℤ_[7]` matrix `log7BasisMat659 / 7`. -/
noncomputable def log7BasisMat659Div7 : Matrix (Fin 3) (Fin 3) ℤ_[7] :=
  Matrix.of fun k i => divSeven (seven_dvd_log7BasisMat659 k i)

/-- Exact scaled `ℤ_[7]` matrix `log7BasisMat / 7` (satisfying `log7BasisMat = 7 • log7BasisMatDiv7`). -/
noncomputable def log7BasisMatDiv7 : Matrix (Fin 3) (Fin 3) ℤ_[7] :=
  Matrix.of fun k i => divSeven (seven_dvd_log7BasisMat k i)

theorem log7BasisMat_eq_seven_smul_div7 :
    log7BasisMat = (7 : ℤ_[7]) • log7BasisMatDiv7 := by
  apply Matrix.ext; intro k i
  exact (seven_mul_divSeven (seven_dvd_log7BasisMat k i)).symm

theorem log7BasisMat659_eq_seven_smul_div7 :
    log7BasisMat659 = (7 : ℤ_[7]) • log7BasisMat659Div7 := by
  apply Matrix.ext; intro k i
  exact (seven_mul_divSeven (seven_dvd_log7BasisMat659 k i)).symm

/-- Universal mod `7^5` readout logarithm for ANY `ℤ_[7]` lifts of `fW_D1, fW_D2, fW_D4`. -/
theorem toZModPow5_kmReadoutLog_D1 {f : Stage2.V 4 ℤ_[7]}
    (hf5 : Stage2.mapV 4 (PadicInt.toZModPow 5) f = fW_D1_vec (ZMod (7 ^ 5)))
    (hf7 : Stage2.mapV 4 PadicInt.toZMod f = u0qRef (ZMod 7)) :
    PadicInt.toZModPow 5 (kmReadoutLog f hf7 0) = 13419 ∧
    PadicInt.toZModPow 5 (kmReadoutLog f hf7 1) = 3899 ∧
    PadicInt.toZModPow 5 (kmReadoutLog f hf7 2) = 11690 := by
  rcases kmReadoutRoots_D1_mod4 hf5 hf7 with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [kmReadoutLog, map_neg, map_add,
      toZModPow5_intOmega_of_toZModPow4 .P1 _ h1,
      toZModPow5_intOmega_of_toZModPow4 .P2 _ h2,
      toZModPow5_intOmega_of_toZModPow4 .P3 _ h3] <;>
    decide

theorem toZModPow5_kmReadoutLog_D2 {f : Stage2.V 4 ℤ_[7]}
    (hf5 : Stage2.mapV 4 (PadicInt.toZModPow 5) f = fW_D2_vec (ZMod (7 ^ 5)))
    (hf7 : Stage2.mapV 4 PadicInt.toZMod f = u0qRef (ZMod 7)) :
    PadicInt.toZModPow 5 (kmReadoutLog f hf7 0) = 9016 ∧
    PadicInt.toZModPow 5 (kmReadoutLog f hf7 1) = 15085 ∧
    PadicInt.toZModPow 5 (kmReadoutLog f hf7 2) = 2170 := by
  rcases kmReadoutRoots_D2_mod4 hf5 hf7 with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [kmReadoutLog, map_neg, map_add,
      toZModPow5_intOmega_of_toZModPow4 .P1 _ h1,
      toZModPow5_intOmega_of_toZModPow4 .P2 _ h2,
      toZModPow5_intOmega_of_toZModPow4 .P3 _ h3] <;>
    decide

theorem toZModPow5_kmReadoutLog_D4 {f : Stage2.V 4 ℤ_[7]}
    (hf5 : Stage2.mapV 4 (PadicInt.toZModPow 5) f = fW_D4_vec (ZMod (7 ^ 5)))
    (hf7 : Stage2.mapV 4 PadicInt.toZMod f = u0qRef (ZMod 7)) :
    PadicInt.toZModPow 5 (kmReadoutLog f hf7 0) = 11690 ∧
    PadicInt.toZModPow 5 (kmReadoutLog f hf7 1) = 6069 ∧
    PadicInt.toZModPow 5 (kmReadoutLog f hf7 2) = 3899 := by
  rcases kmReadoutRoots_D4_mod4 hf5 hf7 with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [kmReadoutLog, map_neg, map_add,
      toZModPow5_intOmega_of_toZModPow4 .P1 _ h1,
      toZModPow5_intOmega_of_toZModPow4 .P2 _ h2,
      toZModPow5_intOmega_of_toZModPow4 .P3 _ h3] <;>
    decide

/-- Exact mod `7^5` entries of `log7BasisMat659`. -/
theorem toZModPow5_log7BasisMat659 :
    (PadicInt.toZModPow 5).mapMatrix log7BasisMat659 =
      !![13419, 3899, 11690;
          9016, 15085, 2170;
         11690, 6069, 3899] := by
  rcases toZModPow5_kmReadoutLog_D1 mapV_toZModPow5_fW_D1 mapV_toZMod_fW_D1 with ⟨a0, a1, a2⟩
  rcases toZModPow5_kmReadoutLog_D2 mapV_toZModPow5_fW_D2 mapV_toZMod_fW_D2 with ⟨b0, b1, b2⟩
  rcases toZModPow5_kmReadoutLog_D4 mapV_toZModPow5_fW_D4 mapV_toZMod_fW_D4 with ⟨c0, c1, c2⟩
  ext k i
  fin_cases k <;> fin_cases i <;>
    simp [log7BasisMat659, a0, a1, a2, b0, b1, b2, c0, c1, c2]

/-- Exact mod `7^5` entries of `log7BasisMat = (1/659) * log₇(659 • D_k)`, matching
  `proto_global_G.py` and `proto_all11_clean.py`. -/
theorem toZModPow5_log7BasisMat :
    (PadicInt.toZModPow 5).mapMatrix log7BasisMat =
      !![4305, 567, 15218;
         2156, 14203, 11480;
         15218, 12047, 567] := by
  have h659 := toZModPow5_log7BasisMat659
  ext k i
  have hent := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 5)) => M k i) h659
  change PadicInt.toZModPow 5 (inv659Z7 * log7BasisMat659 k i) = _
  rw [map_mul, toZModPow5_inv659Z7]
  change (10074 : ZMod (7 ^ 5)) * ((PadicInt.toZModPow 5).mapMatrix log7BasisMat659 k i) = _
  rw [hent]
  fin_cases k <;> fin_cases i <;> decide

private lemma toZModPow4_divSeven {x : ℤ_[7]} (hx : (7 : ℤ_[7]) ∣ x) {c : ℕ}
    (h5 : PadicInt.toZModPow 5 x = (7 * c : ZMod (7 ^ 5))) :
    PadicInt.toZModPow 4 (divSeven hx) = (c : ZMod (7 ^ 4)) := by
  have hsub : (7 : ℤ_[7]) * (divSeven hx - (c : ℤ_[7])) = x - 7 * (c : ℤ_[7]) := by
    rw [mul_sub, seven_mul_divSeven]
  have hd5 : (7 : ℤ_[7]) ^ 5 ∣ (7 : ℤ_[7]) * (divSeven hx - (c : ℤ_[7])) := by
    rw [hsub, ← toZModPow_eq_zero_iff_dvd_seven_pow, map_sub, map_mul, map_ofNat, map_natCast, h5,
      sub_self]
  have hd4 : (7 : ℤ_[7]) ^ 4 ∣ (divSeven hx - (c : ℤ_[7])) := by
    have hpow : (7 : ℤ_[7]) ^ 5 = 7 * (7 : ℤ_[7]) ^ 4 := by ring
    rw [hpow] at hd5
    exact (mul_dvd_mul_iff_left seven_ne_zero_padicInt).mp hd5
  have hz := (toZModPow_eq_zero_iff_dvd_seven_pow 4 _).mpr hd4
  rw [map_sub, map_natCast, sub_eq_zero] at hz
  exact hz

/-- Exact mod `7^4` entries of `log7BasisMat659 / 7`. -/
theorem toZModPow4_log7BasisMat659Div7 :
    (PadicInt.toZModPow 4).mapMatrix log7BasisMat659Div7 =
      !![1917, 557, 1670;
         1288, 2155, 310;
         1670, 867, 557] := by
  have h5 := toZModPow5_log7BasisMat659
  ext k i
  have hent := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 5)) => M k i) h5
  change PadicInt.toZModPow 4 (divSeven (seven_dvd_log7BasisMat659 k i)) = _
  fin_cases k <;> fin_cases i <;>
    exact toZModPow4_divSeven _ (by simpa using hent.trans (by decide))

/-- Exact mod `7^4` entries of `log7BasisMat / 7`. -/
theorem toZModPow4_log7BasisMatDiv7 :
    (PadicInt.toZModPow 4).mapMatrix log7BasisMatDiv7 =
      !![615, 81, 2174;
         308, 2029, 1640;
         2174, 1721, 81] := by
  have h5 := toZModPow5_log7BasisMat
  ext k i
  have hent := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 5)) => M k i) h5
  change PadicInt.toZModPow 4 (divSeven (seven_dvd_log7BasisMat k i)) = _
  fin_cases k <;> fin_cases i <;>
    exact toZModPow4_divSeven _ (by simpa using hent.trans (by decide))

/-- Exact mod `7` entries of `log7BasisMat / 7`. -/
theorem toZMod_log7BasisMatDiv7 :
    PadicInt.toZMod.mapMatrix log7BasisMatDiv7 =
      !![6, 4, 4;
         0, 6, 2;
         4, 6, 4] := by
  have h4 := toZModPow4_log7BasisMatDiv7
  ext k i
  have hent := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 4)) => M k i) h4
  change PadicInt.toZMod (log7BasisMatDiv7 k i) = _
  rw [← toZMod_comp_toZModPow 4 (by omega) (log7BasisMatDiv7 k i)]
  change ZMod.castHom _ (ZMod 7) ((PadicInt.toZModPow 4).mapMatrix log7BasisMatDiv7 k i) = _
  rw [hent]
  fin_cases k <;> fin_cases i <;> decide

/-- **`det(log7BasisMat659 / 7) ≡ 113 (mod 7^4)`**. -/
theorem det_log7BasisMat659Div7_mod4 :
    PadicInt.toZModPow 4 log7BasisMat659Div7.det = 113 := by
  rw [RingHom.map_det, toZModPow4_log7BasisMat659Div7]
  decide

/-- **`det(log7BasisMat / 7) ≡ 2304 (mod 7^4)`**. -/
theorem det_log7BasisMatDiv7_mod4 :
    PadicInt.toZModPow 4 log7BasisMatDiv7.det = 2304 := by
  rw [RingHom.map_det, toZModPow4_log7BasisMatDiv7]
  decide

/-- **Key Non-Degeneracy Theorem**: `det(log7BasisMat / 7) ≡ 1 (mod 7)`. -/
theorem det_log7BasisMatDiv7_mod7 :
    PadicInt.toZMod log7BasisMatDiv7.det = 1 := by
  rw [RingHom.map_det, toZMod_log7BasisMatDiv7]
  decide

/-- `det(log7BasisMat / 7)` is a unit in `ℤ_[7]`. -/
theorem isUnit_det_log7BasisMatDiv7 : IsUnit log7BasisMatDiv7.det :=
  (isUnit_iff_toZMod_ne_zero _).mpr (by rw [det_log7BasisMatDiv7_mod7]; decide)

/-- **`log7BasisMat / 7` is invertible in `Matrix (Fin 3) (Fin 3) ℤ_[7]`**. -/
theorem isUnit_log7BasisMatDiv7 : IsUnit log7BasisMatDiv7 :=
  (Matrix.isUnit_iff_isUnit_det log7BasisMatDiv7).mpr isUnit_det_log7BasisMatDiv7

/-- Explicit inverse `(log7BasisMat / 7)⁻¹` in `Matrix (Fin 3) (Fin 3) ℤ_[7]`. -/
noncomputable def log7BasisMatDiv7Inv : Matrix (Fin 3) (Fin 3) ℤ_[7] :=
  invOfToZModNeZero log7BasisMatDiv7.det (by rw [det_log7BasisMatDiv7_mod7]; decide) •
    log7BasisMatDiv7.adjugate

theorem log7BasisMatDiv7_mul_inv :
    log7BasisMatDiv7 * log7BasisMatDiv7Inv = 1 := by
  unfold log7BasisMatDiv7Inv
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, invOfToZModNeZero_mul, one_smul]

theorem log7BasisMatDiv7_inv_mul :
    log7BasisMatDiv7Inv * log7BasisMatDiv7 = 1 := by
  unfold log7BasisMatDiv7Inv
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, invOfToZModNeZero_mul, one_smul]

/-- Hecke `T₂` consistency on `log7BasisMat` modulo `7^5`:
  `MT2 * log₇(D1) ≡ -log₇(D4)` and `MT2 * log₇(D4) ≡ -log₇(D2) - log₇(D4) (mod 7^5)`. -/
theorem hecke_T2_log7BasisMat_mod5 :
    let MT2 : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 5)) :=
      !![0, 0, -1; 1, -2, -1; 0, -1, 0]
    let L := (PadicInt.toZModPow 5).mapMatrix log7BasisMat
    MT2.mulVec (L 0) = -(L 2) ∧ MT2.mulVec (L 2) = -(L 1) - (L 2) := by
  dsimp only
  rw [toZModPow5_log7BasisMat]
  refine ⟨by decide, by decide⟩

end BdmtvSplitCartan13.Stage4

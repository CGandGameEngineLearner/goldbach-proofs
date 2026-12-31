import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimBaseHeights
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination: Convergent Series Algebra, Rational Base-Height Laws, Vacant-Disk Pairings & Chow-Form Bridge

Provides the unified analytic and algebraic infrastructure shared by all 11 residue-disk
certificates (`DiskElimCertsVacant`, `DiskElimCertsOcc1`, `DiskElimCertsOcc2`), with ZERO
imports from `AwayInter*`:
1. `QcSeries` & `StrongSeries` convergent power-series algebra over `ℤ_[7]`, Cauchy products,
   automatic `‖c 1‖ = 7⁻¹` extraction, and 1-line bridges to `UltrametricRoots`.
2. `aCoordsDisk4` and exact mod-`7^5` + `QcSeries` evaluation of `trueGlobalQ1` / `trueGlobalQ2`.
3. Exact rational base-height away law (`rW_rat`, `h7LocQ7_baseDiv0Q7_WBasis_add_hGlob`) on
   `P0..P6` and the 6-line Riemann–Roch lemma `divHomRatio_eq_of_mkPic0_eq_and_rank`.
4. All 4 vacant-disk degree-1 lines (`L_tan(V0), L_tan(V1), L_tan(V2), L_sec(P4,P6)`) and
   unified collision-free `toZModPow5_h7LocQ7_base_tiny` + `qcSeries_h7LocQ7_base_tiny_rat`.
5. `homSpace` verifiers, tangent-residual moving cubics (`tanCubic_moving_v3`), exact
   `curvX/Y_half_eq` `normRes` cancellation, and `Dual` / `TruncSerQ` exact-rational helpers.
6. Zero-coupling `IsChowWDiv` interface + local defeq copies of `t2ChowW`, `t3ChowW`,
   `F4_prim`, `G5_prim`, `Hess_prim`, `psi1Prim`, `psi2Prim`, and `chow_direct_split_3`.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Classical Matrix

/-! ## Section 1: `QcSeries` & `StrongSeries` Convergent Series Algebra + `UltrametricRoots` Bridges -/

/-- A convergent 7-adic power series `f(m) = ∑' n, c n * m ^ n` on `ℤ_[7]` with `7 ∣ c n` (`n ≥ 2`)
and `49 ∣ c n` (`n ≥ 3`), matching the hypotheses of `UltrametricRoots.occupied_disk_unique_zero`. -/
structure QcSeries (f : ℤ_[7] → ℤ_[7]) where
  c : ℕ → ℤ_[7]
  hsumm : ∀ m : ℤ_[7], Summable (fun n : ℕ => c n * m ^ n)
  heq : ∀ m : ℤ_[7], f m = ∑' n : ℕ, c n * m ^ n
  hdvd2 : ∀ n : ℕ, 2 ≤ n → (7 : ℤ_[7]) ∣ c n
  hdvd3 : ∀ n : ℕ, 3 ≤ n → (7 : ℤ_[7]) ^ 2 ∣ c n

/-- An exponentially decaying convergent series `f(m) = ∑' n, c n * m ^ n` with `7 ∣ c n` (`n ≥ 2`),
closed under Cauchy products (`mul_seven_qcSeries`) for the quadratic global height forms. -/
structure StrongSeries (f : ℤ_[7] → ℤ_[7]) where
  c : ℕ → ℤ_[7]
  C : ℝ
  hC : 0 ≤ C
  hnorm : ∀ n : ℕ, ‖c n‖ ≤ C * ((4 : ℝ) / 7) ^ n
  heq : ∀ m : ℤ_[7], f m = ∑' n : ℕ, c n * m ^ n
  hdvd2 : ∀ n : ℕ, 2 ≤ n → (7 : ℤ_[7]) ∣ c n

namespace StrongSeries

lemma summable_norm {f : ℤ_[7] → ℤ_[7]} (S : StrongSeries f) (m : ℤ_[7]) :
    Summable (fun n : ℕ => ‖S.c n * m ^ n‖) := by
  have hgeom : Summable (fun n : ℕ => S.C * ((4 : ℝ) / 7) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left S.C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
  rw [norm_mul, norm_pow]
  calc ‖S.c n‖ * ‖m‖ ^ n ≤ (S.C * ((4 : ℝ) / 7) ^ n) * 1 :=
        mul_le_mul (S.hnorm n) (pow_le_one₀ (norm_nonneg m) (PadicInt.norm_le_one m))
          (by positivity) (mul_nonneg S.hC (by positivity))
    _ = S.C * ((4 : ℝ) / 7) ^ n := mul_one _

lemma summable {f : ℤ_[7] → ℤ_[7]} (S : StrongSeries f) (m : ℤ_[7]) :
    Summable (fun n : ℕ => S.c n * m ^ n) :=
  (S.summable_norm m).of_norm

/-- Constant strong series `m ↦ a`. -/
noncomputable def const (a : ℤ_[7]) : StrongSeries (fun _ => a) where
  c := fun n => if n = 0 then a else 0
  C := 1
  hC := by norm_num
  hnorm := fun n => by
    cases n with
    | zero => simpa using PadicInt.norm_le_one a
    | succ k => simp; positivity
  heq := fun m => by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  hdvd2 := fun n hn => by simp [show n ≠ 0 by omega]

/-- Sum of two strong series. -/
noncomputable def add {f g : ℤ_[7] → ℤ_[7]} (A : StrongSeries f) (B : StrongSeries g) :
    StrongSeries (fun m => f m + g m) where
  c := fun n => A.c n + B.c n
  C := A.C + B.C
  hC := add_nonneg A.hC B.hC
  hnorm := fun n => by
    have h1 := PadicInt.nonarchimedean (A.c n) (B.c n)
    have h2 : max ‖A.c n‖ ‖B.c n‖ ≤ ‖A.c n‖ + ‖B.c n‖ := max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
    calc ‖A.c n + B.c n‖ ≤ ‖A.c n‖ + ‖B.c n‖ := h1.trans h2
      _ ≤ A.C * ((4 : ℝ) / 7) ^ n + B.C * ((4 : ℝ) / 7) ^ n := add_le_add (A.hnorm n) (B.hnorm n)
      _ = (A.C + B.C) * ((4 : ℝ) / 7) ^ n := by ring
  heq := fun m => by
    simp only [add_mul, (A.summable m).tsum_add (B.summable m), ← A.heq m, ← B.heq m]
  hdvd2 := fun n hn => dvd_add (A.hdvd2 n hn) (B.hdvd2 n hn)

/-- Scalar multiple of a strong series by `a : ℤ_[7]`. -/
noncomputable def mulConst {f : ℤ_[7] → ℤ_[7]} (a : ℤ_[7]) (A : StrongSeries f) :
    StrongSeries (fun m => a * f m) where
  c := fun n => a * A.c n
  C := A.C
  hC := A.hC
  hnorm := fun n => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one a)).trans (A.hnorm n)
  heq := fun m => by
    rw [A.heq m, ← ((A.summable m).hasSum.mul_left a).tsum_eq]
    refine tsum_congr fun n => by ring
  hdvd2 := fun n hn => dvd_mul_of_dvd_right (A.hdvd2 n hn) a

private lemma nat_succ_le_four_pow (r : ℕ) : ((r + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (r + 1) := by
  induction r with
  | zero => norm_num
  | succ j ih =>
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
    push_cast at ih ⊢; rw [pow_succ]; linarith

private lemma nat_succ_le_two_mul_three_halves_pow (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ≤ 2 * ((3 : ℝ) / 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ k := one_le_pow₀ (by norm_num)
    push_cast at ih ⊢; rw [pow_succ]; linarith

private lemma eq_of_forall_toZModPow {x y : ℤ_[7]}
    (h : ∀ k : ℕ, PadicInt.toZModPow k x = PadicInt.toZModPow k y) : x = y := by
  by_contra hne
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hne
  have h0 : PadicInt.toZModPow ((x - y).valuation + 1) (x - y) = 0 := by
    rw [map_sub, h, sub_self]
  have hdvd : (7 : ℤ_[7]) ^ ((x - y).valuation + 1) ∣ (x - y) :=
    (toZModPow_eq_zero_iff_dvd_seven_pow _ _).mp h0
  have hle : ‖x - y‖ ≤ (7 : ℝ) ^ (-(((x - y).valuation + 1 : ℕ) : ℤ)) :=
    (norm_le_seven_neg_pow_iff_dvd _ _).mpr hdvd
  rw [PadicInt.norm_eq_zpow_neg_valuation hd] at hle
  have hlt : (7 : ℝ) ^ (-(((x - y).valuation + 1 : ℕ) : ℤ)) < (7 : ℝ) ^ (-((x - y).valuation : ℤ)) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 7) (by omega)
  push_cast at hle hlt; linarith

/-- Divided integral `m ↦ divSeven (intPS g m)` as a `StrongSeries` with `c 0 = 0`! -/
noncomputable def ofDivSevenIntPS (g : PowerSeries ℤ_[7])
    (h7 : ∀ m : ℤ_[7], (7 : ℤ_[7]) ∣ intPS g m) :
    StrongSeries (fun m => divSeven (h7 m)) where
  c := fun n => match n with
    | 0 => 0
    | k + 1 => divSeven (seven_dvd_intPSCoeff g (k + 1))
  C := 7
  hC := by norm_num
  hnorm := fun n => by
    cases n with
    | zero => simp
    | succ k =>
      have h7n : ‖(7 : ℤ_[7])‖ = (7 : ℝ)⁻¹ := by
        rw [PadicInt.norm_def, show ((7 : ℤ_[7]) : ℚ_[7]) = (7 : ℚ_[7]) from rfl]
        simpa using padic_norm_seven_pow 1
      have hmul : (7 : ℝ)⁻¹ * ‖divSeven (seven_dvd_intPSCoeff g (k + 1))‖ = ‖intPSCoeff g (k + 1)‖ := by
        rw [← h7n, ← norm_mul, seven_mul_divSeven]
      have hle := norm_scaleDiv7Pow_le_linear_geom (k + 1) (Nat.succ_pos k) (PowerSeries.coeff k g)
      have hsc : ‖intPSCoeff g (k + 1)‖ ≤ ((4 : ℝ) / 7) ^ (k + 1) := by
        change ‖scaleDiv7Pow (k + 1) (Nat.succ_pos k) (PowerSeries.coeff k g)‖ ≤ _
        calc _ ≤ ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (k + 1) := hle
          _ ≤ (4 : ℝ) ^ (k + 1) * ((7 : ℝ)⁻¹) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (nat_succ_le_four_pow k) (by positivity)
          _ = ((4 : ℝ) / 7) ^ (k + 1) := by rw [← mul_pow]; ring_nf
      linarith
  heq := fun m => by
    have h7ne : (7 : ℤ_[7]) ≠ 0 := fun h => by
      have := congrArg (algebraMap ℤ_[7] ℚ_[7]) h; norm_num at this
    have hs : Summable (fun n : ℕ =>
        (match n with | 0 => (0 : ℤ_[7]) | k + 1 => divSeven (seven_dvd_intPSCoeff g (k + 1))) * m ^ n) := by
      have hgeom : Summable (fun n : ℕ => (7 : ℝ) * ((4 : ℝ) / 7) ^ n) :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 7
      refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom).of_norm
      cases n with
      | zero => simp
      | succ k =>
        rw [norm_mul, norm_pow]
        have h7n : ‖(7 : ℤ_[7])‖ = (7 : ℝ)⁻¹ := by
          rw [PadicInt.norm_def, show ((7 : ℤ_[7]) : ℚ_[7]) = (7 : ℚ_[7]) from rfl]
          simpa using padic_norm_seven_pow 1
        have hmul : (7 : ℝ)⁻¹ * ‖divSeven (seven_dvd_intPSCoeff g (k + 1))‖ = ‖intPSCoeff g (k + 1)‖ := by
          rw [← h7n, ← norm_mul, seven_mul_divSeven]
        have hle := norm_scaleDiv7Pow_le_linear_geom (k + 1) (Nat.succ_pos k) (PowerSeries.coeff k g)
        have hsc : ‖intPSCoeff g (k + 1)‖ ≤ ((4 : ℝ) / 7) ^ (k + 1) := by
          change ‖scaleDiv7Pow (k + 1) (Nat.succ_pos k) (PowerSeries.coeff k g)‖ ≤ _
          calc _ ≤ ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (k + 1) := hle
            _ ≤ (4 : ℝ) ^ (k + 1) * ((7 : ℝ)⁻¹) ^ (k + 1) :=
                mul_le_mul_of_nonneg_right (nat_succ_le_four_pow k) (by positivity)
            _ = ((4 : ℝ) / 7) ^ (k + 1) := by rw [← mul_pow]; ring_nf
        have hbn : ‖divSeven (seven_dvd_intPSCoeff g (k + 1))‖ ≤ 7 * ((4 : ℝ) / 7) ^ (k + 1) := by linarith
        calc ‖divSeven (seven_dvd_intPSCoeff g (k + 1))‖ * ‖m‖ ^ (k + 1)
            ≤ (7 * ((4 : ℝ) / 7) ^ (k + 1)) * 1 :=
              mul_le_mul hbn (pow_le_one₀ (norm_nonneg m) (PadicInt.norm_le_one m)) (by positivity) (by positivity)
          _ = 7 * ((4 : ℝ) / 7) ^ (k + 1) := mul_one _
    apply mul_left_cancel₀ h7ne
    rw [seven_mul_divSeven, ← (hs.hasSum.mul_left 7).tsum_eq]
    unfold intPS
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [intPSCoeff_zero]
    | succ k => rw [← mul_assoc, seven_mul_divSeven]
  hdvd2 := fun n hn => by
    cases n with
    | zero => omega
    | succ k =>
      rcases seven_sq_dvd_intPSCoeff_ge_two g hn with ⟨q, hq⟩
      have h7ne : (7 : ℤ_[7]) ≠ 0 := fun h => by
        have := congrArg (algebraMap ℤ_[7] ℚ_[7]) h; norm_num at this
      refine ⟨q, mul_left_cancel₀ h7ne ?_⟩
      rw [seven_mul_divSeven, hq]; ring

/-- Cauchy product of two `StrongSeries` scaled by `c` with `7 ∣ c` yields a `QcSeries`! -/
noncomputable def mulSevenQc {f g : ℤ_[7] → ℤ_[7]} (c : ℤ_[7]) (hc7 : (7 : ℤ_[7]) ∣ c)
    (A : StrongSeries f) (B : StrongSeries g) : QcSeries (fun m => c * (f m * g m)) :=
  let d : ℕ → ℤ_[7] := fun n => c * ∑ i ∈ Finset.range (n + 1), A.c i * B.c (n - i)
  have hd_norm : ∀ n : ℕ, ‖d n‖ ≤ (2 * A.C * B.C) * ((6 : ℝ) / 7) ^ n := fun n => by
    have hsum : ‖∑ i ∈ Finset.range (n + 1), A.c i * B.c (n - i)‖ ≤
        ∑ i ∈ Finset.range (n + 1), ‖A.c i * B.c (n - i)‖ := norm_sum_le _ _
    have hterm : ∀ i ∈ Finset.range (n + 1),
        ‖A.c i * B.c (n - i)‖ ≤ A.C * B.C * ((4 : ℝ) / 7) ^ n := fun i hi => by
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul]
      calc ‖A.c i‖ * ‖B.c (n - i)‖
          ≤ (A.C * ((4 : ℝ) / 7) ^ i) * (B.C * ((4 : ℝ) / 7) ^ (n - i)) :=
            mul_le_mul (A.hnorm i) (B.hnorm (n - i)) (norm_nonneg _) (mul_nonneg A.hC (by positivity))
        _ = A.C * B.C * (((4 : ℝ) / 7) ^ i * ((4 : ℝ) / 7) ^ (n - i)) := by ring
        _ = A.C * B.C * ((4 : ℝ) / 7) ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
    have h1 : ‖d n‖ ≤ ‖∑ i ∈ Finset.range (n + 1), A.c i * B.c (n - i)‖ := by
      dsimp only [d]; rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one c)
    calc ‖d n‖ ≤ ∑ i ∈ Finset.range (n + 1), (A.C * B.C * ((4 : ℝ) / 7) ^ n) :=
          h1.trans (hsum.trans (Finset.sum_le_sum hterm))
      _ = ((n + 1 : ℕ) : ℝ) * (A.C * B.C * ((4 : ℝ) / 7) ^ n) := by simp
      _ ≤ (2 * ((3 : ℝ) / 2) ^ n) * (A.C * B.C * ((4 : ℝ) / 7) ^ n) :=
          mul_le_mul_of_nonneg_right (nat_succ_le_two_mul_three_halves_pow n)
            (mul_nonneg (mul_nonneg A.hC B.hC) (by positivity))
      _ = (2 * A.C * B.C) * (((3 : ℝ) / 2) * ((4 : ℝ) / 7)) ^ n := by rw [mul_pow]; ring
      _ = (2 * A.C * B.C) * ((6 : ℝ) / 7) ^ n := by norm_num
  have hdsumm : ∀ m : ℤ_[7], Summable (fun n : ℕ => d n * m ^ n) := fun m => by
    have hgeom : Summable (fun n : ℕ => (2 * A.C * B.C) * ((6 : ℝ) / 7) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (2 * A.C * B.C)
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom).of_norm
    rw [norm_mul, norm_pow]
    calc ‖d n‖ * ‖m‖ ^ n ≤ ((2 * A.C * B.C) * ((6 : ℝ) / 7) ^ n) * 1 :=
          mul_le_mul (hd_norm n) (pow_le_one₀ (norm_nonneg m) (PadicInt.norm_le_one m))
            (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) A.hC) B.hC) (by positivity))
      _ = (2 * A.C * B.C) * ((6 : ℝ) / 7) ^ n := mul_one _
  { c := d
    hsumm := hdsumm
    heq := fun m => by
      apply eq_of_forall_toZModPow; intro k
      have hpos : (0 : ℝ) < (7 : ℝ) ^ (-(k : ℤ)) := by positivity
      have htA : Filter.Tendsto (fun n : ℕ => A.C * ((4 : ℝ) / 7) ^ n) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (4 : ℝ) / 7 < 1)).const_mul A.C
      have htB : Filter.Tendsto (fun n : ℕ => B.C * ((4 : ℝ) / 7) ^ n) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (4 : ℝ) / 7 < 1)).const_mul B.C
      have htD : Filter.Tendsto (fun n : ℕ => (2 * A.C * B.C) * ((6 : ℝ) / 7) ^ n) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (6 : ℝ) / 7 < 1)).const_mul (2 * A.C * B.C)
      obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (htA.eventually (gt_mem_nhds hpos))
      obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (htB.eventually (gt_mem_nhds hpos))
      obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.mp (htD.eventually (gt_mem_nhds hpos))
      set N := max (max N1 N2) N3 + 1
      have hA0 : ∀ n ≥ N, (7 : ℤ_[7]) ^ k ∣ A.c n := fun n hn =>
        (norm_le_seven_neg_pow_iff_dvd k _).mp ((A.hnorm n).trans (le_of_lt (hN1 n (by omega))))
      have hB0 : ∀ n ≥ N, (7 : ℤ_[7]) ^ k ∣ B.c n := fun n hn =>
        (norm_le_seven_neg_pow_iff_dvd k _).mp ((B.hnorm n).trans (le_of_lt (hN2 n (by omega))))
      have hD0 : ∀ n ≥ N, (7 : ℤ_[7]) ^ k ∣ d n := fun n hn =>
        (norm_le_seven_neg_pow_iff_dvd k _).mp ((hd_norm n).trans (le_of_lt (hN3 n (by omega))))
      have htrunc : ∀ (u : ℕ → ℤ_[7]) (hu : Summable (fun n => u n * m ^ n)) (M : ℕ),
          (∀ n ≥ M, (7 : ℤ_[7]) ^ k ∣ u n) →
          PadicInt.toZModPow k (∑' n : ℕ, u n * m ^ n) =
            ∑ n ∈ Finset.range M, PadicInt.toZModPow k (u n * m ^ n) := fun u hu M hM => by
        rw [← hu.sum_add_tsum_nat_add M, map_add, map_sum]
        have htail : (7 : ℤ_[7]) ^ k ∣ ∑' n : ℕ, u (n + M) * m ^ (n + M) := by
          rw [← norm_le_seven_neg_pow_iff_dvd]
          refine norm_tsum_le_of_forall_norm_le (by positivity) ((summable_nat_add_iff M).mpr hu) fun n => ?_
          rw [norm_le_seven_neg_pow_iff_dvd]
          exact dvd_mul_of_dvd_left (hM (n + M) (by omega)) _
        rw [(toZModPow_eq_zero_iff_dvd_seven_pow k _).mpr htail, add_zero]
      rw [A.heq m, B.heq m, map_mul, map_mul,
        htrunc A.c (A.summable m) N hA0, htrunc B.c (B.summable m) N hB0,
        htrunc d (hdsumm m) (2 * N) (fun n hn => hD0 n (by omega))]
      have hR : ∑ n ∈ Finset.range (2 * N), PadicInt.toZModPow k (d n * m ^ n) =
          PadicInt.toZModPow k c *
          ∑ n ∈ Finset.range (2 * N), ∑ i ∈ Finset.range (n + 1),
            PadicInt.toZModPow k (A.c i * m ^ i) * PadicInt.toZModPow k (B.c (n - i) * m ^ (n - i)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [d]; rw [map_mul, map_mul, map_sum, mul_assoc, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [map_mul, map_pow]
        have hmp : (PadicInt.toZModPow k m) ^ n = (PadicInt.toZModPow k m) ^ i * (PadicInt.toZModPow k m) ^ (n - i) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [hmp]; ring
      rw [hR]; congr 1
      set aZ : ℕ → ZMod (7 ^ k) := fun i => PadicInt.toZModPow k (A.c i * m ^ i)
      set bZ : ℕ → ZMod (7 ^ k) := fun j => PadicInt.toZModPow k (B.c j * m ^ j)
      have haZ0 : ∀ i ≥ N, aZ i = 0 := fun i hi =>
        (toZModPow_eq_zero_iff_dvd_seven_pow k _).mpr (dvd_mul_of_dvd_left (hA0 i hi) _)
      have hbZ0 : ∀ j ≥ N, bZ j = 0 := fun j hj =>
        (toZModPow_eq_zero_iff_dvd_seven_pow k _).mpr (dvd_mul_of_dvd_left (hB0 j hj) _)
      have hprod : (∑ i ∈ Finset.range N, aZ i) * (∑ j ∈ Finset.range N, bZ j) =
          ∑ n ∈ Finset.range (2 * N), ∑ i ∈ Finset.range (n + 1), aZ i * bZ (n - i) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hdiag : ∑ n ∈ Finset.range (2 * N), ∑ i ∈ Finset.range (n + 1), aZ i * bZ (n - i) =
            ∑ q ∈ ((Finset.range (2 * N)).sigma (fun n => Finset.range (n + 1))).filter
                (fun q => q.2 < N ∧ q.1 - q.2 < N), aZ q.2 * bZ (q.1 - q.2) := by
          have hsig := Finset.sum_sigma (Finset.range (2 * N)) (fun n => Finset.range (n + 1))
            (fun q : Σ _ : ℕ, ℕ => aZ q.2 * bZ (q.1 - q.2))
          rw [← hsig]
          refine (Finset.sum_filter_of_ne fun q _ hnz => ?_).symm
          by_contra hnot
          apply hnz
          by_cases h1 : q.2 < N
          · have h2 : N ≤ q.1 - q.2 := by omega
            rw [hbZ0 _ h2, mul_zero]
          · rw [haZ0 _ (by omega), zero_mul]
        rw [hdiag]
        refine Finset.sum_nbij' (fun p => ⟨p.1 + p.2, p.1⟩) (fun q => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          rw [Finset.mem_range] at h1 h2
          rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
          dsimp only
          exact ⟨⟨by omega, by omega⟩, h1, by omega⟩
        · intro q hq
          rw [Finset.mem_filter] at hq
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq.2.1, Finset.mem_range.mpr hq.2.2⟩
        · intro p _; exact Prod.ext rfl (by dsimp; omega)
        · intro q hq
          rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
          exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
        · intro p _; simp
      exact hprod
    hdvd2 := fun _ _ => dvd_mul_of_dvd_left hc7 _
    hdvd3 := fun n hn => by
      rcases hc7 with ⟨c', rfl⟩
      have hsum : (7 : ℤ_[7]) ∣ ∑ i ∈ Finset.range (n + 1), A.c i * B.c (n - i) := by
        refine Finset.dvd_sum fun i hi => ?_
        have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hi2 : 2 ≤ i
        · exact dvd_mul_of_dvd_left (A.hdvd2 i hi2) _
        · exact dvd_mul_of_dvd_right (B.hdvd2 (n - i) (by omega)) _
      rcases hsum with ⟨s, hs⟩
      dsimp only [d]; rw [hs]; exact ⟨c' * s, by ring⟩ }

/-- Linear multiple of a `StrongSeries` by `c` with `7 ∣ c` yields a `QcSeries`. -/
noncomputable def toSevenQc {f : ℤ_[7] → ℤ_[7]} (c : ℤ_[7]) (hc7 : (7 : ℤ_[7]) ∣ c)
    (A : StrongSeries f) : QcSeries (fun m => c * f m) where
  c := fun n => c * A.c n
  hsumm := fun m => ((A.summable m).mul_left c).congr fun n => by ring
  heq := fun m => by
    rw [A.heq m, ← ((A.summable m).hasSum.mul_left c).tsum_eq]
    refine tsum_congr fun n => by ring
  hdvd2 := fun n _ => dvd_mul_of_dvd_left hc7 _
  hdvd3 := fun n hn => by
    rcases hc7 with ⟨c', rfl⟩
    rcases A.hdvd2 n (by omega) with ⟨q, hq⟩
    rw [hq]; exact ⟨c' * q, by ring⟩

end StrongSeries

namespace QcSeries

/-- Cast a `QcSeries` along function equality. -/
noncomputable def cast {f1 f2 : ℤ_[7] → ℤ_[7]} (S : QcSeries f1) (h : f1 = f2) : QcSeries f2 where
  c := S.c
  hsumm := S.hsumm
  heq := fun m => h ▸ S.heq m
  hdvd2 := S.hdvd2
  hdvd3 := S.hdvd3

/-- Constant `QcSeries`. -/
noncomputable def const (a : ℤ_[7]) : QcSeries (fun _ => a) where
  c := fun n => if n = 0 then a else 0
  hsumm := fun m => by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp [Finset.mem_singleton.not.mp hn]
  heq := fun m => by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  hdvd2 := fun n hn => by simp [show n ≠ 0 by omega]
  hdvd3 := fun n hn => by simp [show n ≠ 0 by omega]

/-- Addition of `QcSeries`. -/
noncomputable def add {f g : ℤ_[7] → ℤ_[7]} (A : QcSeries f) (B : QcSeries g) :
    QcSeries (fun m => f m + g m) where
  c := fun n => A.c n + B.c n
  hsumm := fun m => ((A.hsumm m).add (B.hsumm m)).congr fun n => by ring
  heq := fun m => by
    simp only [add_mul, (A.hsumm m).tsum_add (B.hsumm m), ← A.heq m, ← B.heq m]
  hdvd2 := fun n hn => dvd_add (A.hdvd2 n hn) (B.hdvd2 n hn)
  hdvd3 := fun n hn => dvd_add (A.hdvd3 n hn) (B.hdvd3 n hn)

/-- Negation of `QcSeries`. -/
noncomputable def neg {f : ℤ_[7] → ℤ_[7]} (A : QcSeries f) : QcSeries (fun m => -f m) where
  c := fun n => -A.c n
  hsumm := fun m => (A.hsumm m).neg.congr fun n => by ring
  heq := fun m => by rw [A.heq m, ← tsum_neg]; refine tsum_congr fun n => by ring
  hdvd2 := fun n hn => dvd_neg.mpr (A.hdvd2 n hn)
  hdvd3 := fun n hn => dvd_neg.mpr (A.hdvd3 n hn)

/-- Subtraction of `QcSeries`. -/
noncomputable def sub {f g : ℤ_[7] → ℤ_[7]} (A : QcSeries f) (B : QcSeries g) :
    QcSeries (fun m => f m - g m) :=
  (A.add B.neg).cast (by funext m; ring)

/-- Integer scalar multiple of `QcSeries`. -/
noncomputable def zsmul {f : ℤ_[7] → ℤ_[7]} (k : ℤ) (A : QcSeries f) :
    QcSeries (fun m => (k : ℤ_[7]) * f m) where
  c := fun n => (k : ℤ_[7]) * A.c n
  hsumm := fun m => ((A.hsumm m).mul_left (k : ℤ_[7])).congr fun n => by ring
  heq := fun m => by
    rw [A.heq m, ← ((A.hsumm m).hasSum.mul_left (k : ℤ_[7])).tsum_eq]
    refine tsum_congr fun n => by ring
  hdvd2 := fun n hn => dvd_mul_of_dvd_right (A.hdvd2 n hn) _
  hdvd3 := fun n hn => dvd_mul_of_dvd_right (A.hdvd3 n hn) _

/-- `ℤ_[7]` scalar multiple of `QcSeries`. -/
noncomputable def smulZ7 {f : ℤ_[7] → ℤ_[7]} (a : ℤ_[7]) (A : QcSeries f) :
    QcSeries (fun m => a * f m) where
  c := fun n => a * A.c n
  hsumm := fun m => ((A.hsumm m).mul_left a).congr fun n => by ring
  heq := fun m => by
    rw [A.heq m, ← ((A.hsumm m).hasSum.mul_left a).tsum_eq]
    refine tsum_congr fun n => by ring
  hdvd2 := fun n hn => dvd_mul_of_dvd_right (A.hdvd2 n hn) _
  hdvd3 := fun n hn => dvd_mul_of_dvd_right (A.hdvd3 n hn) _

/-- Sum of three `QcSeries` indexed by `Fin 3`. -/
noncomputable def fin3Sum (F : Fin 3 → ℤ_[7] → ℤ_[7]) (S : ∀ i : Fin 3, QcSeries (F i)) :
    QcSeries (fun m => ∑ i : Fin 3, F i m) :=
  ((S 0).add ((S 1).add (S 2))).cast (by funext m; rw [Fin.sum_univ_three]; ring)

/-- Finite sum of `QcSeries` indexed by `Fin k`. -/
noncomputable def finSum : ∀ {k : ℕ} (F : Fin k → ℤ_[7] → ℤ_[7]) (_ : ∀ i, QcSeries (F i)),
    QcSeries (fun m => ∑ i : Fin k, F i m)
  | 0, _, _ => (const 0).cast (by funext m; simp)
  | k + 1, F, S =>
    ((S 0).add (finSum (fun i : Fin k => F i.succ) (fun i => S i.succ))).cast (by
      funext m; rw [Fin.sum_univ_succ])

/-- Integral `m ↦ intPS g m` as a `QcSeries` with `c 0 = 0`! -/
noncomputable def ofIntPS (g : PowerSeries ℤ_[7]) : QcSeries (intPS g) where
  c := intPSCoeff g
  hsumm := summable_intPS_term g
  heq := fun _ => rfl
  hdvd2 := fun n hn => seven_dvd_intPSCoeff g n
  hdvd3 := fun n hn => seven_sq_dvd_intPSCoeff_ge_two g (by omega)

@[simp] lemma ofIntPS_c0 (g : PowerSeries ℤ_[7]) : (ofIntPS g).c 0 = 0 := intPSCoeff_zero g

/-- Ratio of unit power series `m ↦ log7(p(7m) / q(7m))` as a `QcSeries`. -/
noncomputable def ofLog7UnitDiv (p q : PowerSeries ℤ_[7])
    (hp : PadicInt.toZMod (PowerSeries.constantCoeff p) ≠ 0)
    (hq : PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0) :
    QcSeries (fun m => log7 ((evalPS (7 * m) (dvd_mul_right 7 m) p : ℚ_[7]) /
                             (evalPS (7 * m) (dvd_mul_right 7 m) q : ℚ_[7]))) :=
  ((const (log7 ((evalPS 0 (dvd_zero 7) p : ℚ_[7]) / (evalPS 0 (dvd_zero 7) q : ℚ_[7])))).add
    (ofIntPS (derivPS p * invUnitPS p hp - derivPS q * invUnitPS q hq))).cast
    (by funext m; exact (log7_evalPS_unit_div_eq_intPS p q hp hq m).symm)

lemma ofLog7UnitDiv_c0 (p q : PowerSeries ℤ_[7])
    (hp : PadicInt.toZMod (PowerSeries.constantCoeff p) ≠ 0)
    (hq : PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0) :
    (ofLog7UnitDiv p q hp hq).c 0 =
      log7 ((evalPS 0 (dvd_zero 7) p : ℚ_[7]) / (evalPS 0 (dvd_zero 7) q : ℚ_[7])) := by
  change (const _).c 0 +
    intPSCoeff (derivPS p * invUnitPS p hp - derivPS q * invUnitPS q hq) 0 = _
  rw [intPSCoeff_zero, add_zero]; rfl

/-- Shifted composed bidifferential pairing as a `QcSeries` with `c 0 = 0`! -/
noncomputable def ofPairThirdKindShifted (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (m0 : ℤ_[7]) (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    let sTilde := divXPowPS 1 s (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; rwa [PowerSeries.coeff_zero_eq_constantCoeff])
    QcSeries (fun m =>
      pairThirdKindAll Q₁ (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0 Q₂ hne m 0) :=
  let h := pairThirdKindAll_shifted_compPS_series Q₁ Q₂ hne m0 s hs
  { c := compBidiffShiftCoeff Q₁ Q₂ hne m0 s hs
    hsumm := h.1
    heq := h.2.2.2.2.2.1
    hdvd2 := fun n hn => dvd_trans (dvd_pow_self 7 (by decide : 2 ≠ 0)) (h.2.2.2.1 n hn)
    hdvd3 := fun n hn => dvd_trans (pow_dvd_pow 7 (by decide : 2 ≤ 3)) (h.2.2.2.2.1 n hn) }

lemma ofPairThirdKindShifted_c0 (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (m0 : ℤ_[7]) (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    (ofPairThirdKindShifted Q₁ Q₂ hne m0 s hs).c 0 = 0 := by
  simp [ofPairThirdKindShifted, compBidiffShiftCoeff]

/-- Shifted composed integral `m ↦ intPS g (m0 + m * sTilde(7m)) - intPS g m0` as a `QcSeries` with `c 0 = 0`! -/
noncomputable def ofIntPSShiftedComp (g : PowerSeries ℤ_[7]) (m0 : ℤ_[7])
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    let sTilde := divXPowPS 1 s (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; rwa [PowerSeries.coeff_zero_eq_constantCoeff])
    QcSeries (fun m =>
      intPS g (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) - intPS g m0) :=
  (ofIntPS (compPS (shiftPS m0 g) s hs * derivPS s)).cast (by
    funext m
    exact (intPS_shifted_compPS_eq g s hs m0 m).symm)

lemma ofIntPSShiftedComp_c0 (g : PowerSeries ℤ_[7]) (m0 : ℤ_[7])
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    (ofIntPSShiftedComp g m0 s hs).c 0 = 0 :=
  intPSCoeff_zero (compPS (shiftPS m0 g) s hs * derivPS s)

/-- Constant term equals `f 0`! -/
theorem c0_eq_eval_zero {f : ℤ_[7] → ℤ_[7]} (S : QcSeries f) : S.c 0 = f 0 := by
  rw [S.heq 0, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Automatic `‖S.c 1‖ = 7⁻¹` extraction from `S.c 0 = 0` and mod-49 values at `m = 1` and `m = -1`! -/
theorem norm_c1_eq_inv_seven_of_mod49 {f : ℤ_[7] → ℤ_[7]} (S : QcSeries f) (hc0 : S.c 0 = 0)
    (a1 : ZMod (7 ^ 2)) (ha1 : mod49To7 a1 ≠ 0)
    (hdiff : PadicInt.toZModPow 2 (f 1) - PadicInt.toZModPow 2 (f (-1)) = 7 * (2 * a1)) :
    ‖S.c 1‖ = (7 : ℝ)⁻¹ := by
  have htail : ∀ m : ℤ_[7], PadicInt.toZModPow 2 (f m) =
      PadicInt.toZModPow 2 (S.c 1 * m) + PadicInt.toZModPow 2 (S.c 2 * m ^ 2) := fun m => by
    rw [S.heq m, ← (S.hsumm m).sum_add_tsum_nat_add 3, map_add, map_sum,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hc0, zero_mul, map_zero, zero_add, pow_one]
    have ht : (7 : ℤ_[7]) ^ 2 ∣ ∑' n : ℕ, S.c (n + 3) * m ^ (n + 3) := by
      rw [← norm_le_seven_neg_pow_iff_dvd]
      refine norm_tsum_le_of_forall_norm_le (by positivity)
        ((summable_nat_add_iff 3).mpr (S.hsumm m)) fun n => ?_
      rw [norm_le_seven_neg_pow_iff_dvd]
      exact dvd_mul_of_dvd_left (S.hdvd3 (n + 3) (by omega)) _
    rw [(toZModPow_eq_zero_iff_dvd_seven_pow 2 _).mpr ht, add_zero]
  have h1 := htail 1
  have hm1 := htail (-1)
  simp only [mul_one, one_pow, mul_neg, neg_sq, map_neg] at h1 hm1
  have h2c : (2 : ZMod (7 ^ 2)) * PadicInt.toZModPow 2 (S.c 1) = 7 * (2 * a1) := by
    rw [← hdiff, h1, hm1]; ring
  have hinv2 : (25 : ZMod (7 ^ 2)) * 2 = 1 := by decide
  have hc1_mod49 : PadicInt.toZModPow 2 (S.c 1) = 7 * a1 := by
    linear_combination 25 * h2c - (PadicInt.toZModPow 2 (S.c 1) - 7 * a1) * hinv2
  have hdvd7 : (7 : ℤ_[7]) ∣ S.c 1 := by
    rw [← toZMod_eq_zero_iff_dvd_seven, ← mod49To7_toZModPow2, hc1_mod49, map_mul]
    have h7z : mod49To7 (7 : ZMod (7 ^ 2)) = 0 := by decide
    rw [h7z, zero_mul]
  have hndvd49 : ¬ ((7 : ℤ_[7]) ^ 2 ∣ S.c 1) := by
    rw [← toZModPow_eq_zero_iff_dvd_seven_pow 2, hc1_mod49, seven_mul_eq_zero_iff_mod7]
    exact ha1
  have hle : ‖S.c 1‖ ≤ (7 : ℝ)⁻¹ := by
    have := (norm_le_seven_neg_pow_iff_dvd 1 (S.c 1)).mpr (by simpa using hdvd7)
    simpa using this
  have hgt : ¬ (‖S.c 1‖ ≤ (7 : ℝ) ^ (-(2 : ℕ) : ℤ)) := by
    rw [norm_le_seven_neg_pow_iff_dvd 2]; exact hndvd49
  have hne : S.c 1 ≠ 0 := fun h0 => hndvd49 (by rw [h0]; exact dvd_zero _)
  have hnorm_v := PadicInt.norm_eq_zpow_neg_valuation hne
  rw [hnorm_v] at hle hgt ⊢
  have hv_ge : (1 : ℕ) ≤ (S.c 1).valuation := by
    by_contra hlt; push Not at hlt
    have hv0 : (S.c 1).valuation = 0 := by omega
    rw [hv0] at hle; norm_num at hle
  have hv_lt : (S.c 1).valuation < 2 := by
    by_contra hge; push Not at hge
    apply hgt
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 7) (by omega)
  have hv1 : (S.c 1).valuation = 1 := by omega
  rw [hv1]; norm_num

end QcSeries

/-! ### 1-Line Bridges from Mod-`7^5` Formulas to `UltrametricRoots` Exclusion & Unique-Zero Theorems -/

/-- Reduction hom `ZMod (7^5) →+* ZMod (7^2)`. -/
def mod5To49 : ZMod (7 ^ 5) →+* ZMod (7 ^ 2) :=
  ZMod.castHom (by decide : 7 ^ 2 ∣ 7 ^ 5) (ZMod (7 ^ 2))

/-- Reduction hom `ZMod (7^5) →+* ZMod (7^3)`. -/
def mod5To343 : ZMod (7 ^ 5) →+* ZMod (7 ^ 3) :=
  ZMod.castHom (by decide : 7 ^ 3 ∣ 7 ^ 5) (ZMod (7 ^ 3))

lemma mod5To49_toZModPow5 (x : ℤ_[7]) :
    mod5To49 (PadicInt.toZModPow 5 x) = PadicInt.toZModPow 2 x :=
  congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow (p := 7) 2 5 (by omega))) x

lemma mod5To343_toZModPow5 (x : ℤ_[7]) :
    mod5To343 (PadicInt.toZModPow 5 x) = PadicInt.toZModPow 3 x :=
  congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow (p := 7) 3 5 (by omega))) x

/-- Vacant disk exclusion mod `49` directly from mod-`7^5` polynomials (`V0`, `V3`). -/
theorem vacant_elim_mod49_from_mod5
    (f1 f2 : ℤ_[7] → ℤ_[7]) (P1 P2 : ZMod (7 ^ 5) → ZMod (7 ^ 5))
    (a0 a1 a2 b0 b1 b2 : ZMod (7 ^ 2))
    (hf1 : ∀ m : ℤ_[7], PadicInt.toZModPow 5 (f1 m) = P1 (PadicInt.toZModPow 5 m))
    (hf2 : ∀ m : ℤ_[7], PadicInt.toZModPow 5 (f2 m) = P2 (PadicInt.toZModPow 5 m))
    (hP1 : ∀ x : ZMod (7 ^ 5), mod5To49 (P1 x) = 7 * evalQuad a0 a1 a2 (mod5To49 x))
    (hP2 : ∀ x : ZMod (7 ^ 5), mod5To49 (P2 x) = 7 * evalQuad b0 b1 b2 (mod5To49 x))
    (hno : ∀ r : ZMod 7,
      ¬ (evalQuad (mod49To7 a0) (mod49To7 a1) (mod49To7 a2) r = 0 ∧
         evalQuad (mod49To7 b0) (mod49To7 b1) (mod49To7 b2) r = 0))
    (m : ℤ_[7]) (h : f1 m = 0 ∧ f2 m = 0) : False :=
  vacant_disk_exclusion_mod49_zmod f1 f2 a0 a1 a2 b0 b1 b2
    (fun x => by rw [← mod5To49_toZModPow5, hf1 x, hP1, mod5To49_toZModPow5])
    (fun x => by rw [← mod5To49_toZModPow5, hf2 x, hP2, mod5To49_toZModPow5]) hno m h

/-- Single-equation vacant disk exclusion mod `49` (`V2`). -/
theorem vacant_elim_single_mod49_from_mod5
    (f : ℤ_[7] → ℤ_[7]) (P : ZMod (7 ^ 5) → ZMod (7 ^ 5))
    (a0 a1 a2 : ZMod (7 ^ 2))
    (hf : ∀ m : ℤ_[7], PadicInt.toZModPow 5 (f m) = P (PadicInt.toZModPow 5 m))
    (hP : ∀ x : ZMod (7 ^ 5), mod5To49 (P x) = 7 * evalQuad a0 a1 a2 (mod5To49 x))
    (hno : ∀ r : ZMod 7, evalQuad (mod49To7 a0) (mod49To7 a1) (mod49To7 a2) r ≠ 0)
    (m : ℤ_[7]) (h : f m = 0) : False :=
  vacant_elim_mod49_from_mod5 f f P P a0 a1 a2 a0 a1 a2 hf hf hP hP
    (fun r hr => hno r hr.1) m ⟨h, h⟩

/-- Single-equation vacant disk exclusion mod `343` (`V1`). -/
theorem vacant_elim_single_mod343_from_mod5
    (f : ℤ_[7] → ℤ_[7]) (P : ZMod (7 ^ 5) → ZMod (7 ^ 5))
    (a0 a1 a2 a3 a4 : ZMod (7 ^ 3))
    (hf : ∀ m : ℤ_[7], PadicInt.toZModPow 5 (f m) = P (PadicInt.toZModPow 5 m))
    (hP : ∀ x : ZMod (7 ^ 5), mod5To343 (P x) = 7 * evalQuartic a0 a1 a2 a3 a4 (mod5To343 x))
    (hno : ∀ r : ZMod (7 ^ 2),
      evalQuartic (mod343To49 a0) (mod343To49 a1) (mod343To49 a2) (mod343To49 a3) (mod343To49 a4) r ≠ 0)
    (m : ℤ_[7]) (h : f m = 0) : False :=
  vacant_disk_exclusion_mod343_zmod f f a0 a1 a2 a3 a4 a0 a1 a2 a3 a4
    (fun x => by rw [← mod5To343_toZModPow5, hf x, hP, mod5To343_toZModPow5])
    (fun x => by rw [← mod5To343_toZModPow5, hf x, hP, mod5To343_toZModPow5])
    (fun r hr => hno r hr.1) m ⟨h, h⟩

/-- Occupied disk unique-zero theorem mod `49` with a `QcSeries` (`P1, P2, P3, P4`, and `P0` with `f1 = f2`). -/
theorem occupied_elim_mod49_from_mod5
    (f1 f2 g : ℤ_[7] → ℤ_[7]) (S : QcSeries g) (hc0 : S.c 0 = 0)
    (huse : ∀ m : ℤ_[7], m ≠ 0 → f1 m = 0 ∧ f2 m = 0 → g m = 0)
    (P1 P2 : ZMod (7 ^ 5) → ZMod (7 ^ 5))
    (a0 a1 a2 b0 b1 b2 g1 : ZMod (7 ^ 2))
    (hf1 : ∀ m : ℤ_[7], m ≠ 0 → PadicInt.toZModPow 5 (f1 m) = P1 (PadicInt.toZModPow 5 m))
    (hf2 : ∀ m : ℤ_[7], m ≠ 0 → PadicInt.toZModPow 5 (f2 m) = P2 (PadicInt.toZModPow 5 m))
    (hP1 : ∀ x : ZMod (7 ^ 5), mod5To49 (P1 x) = 7 * evalQuad a0 a1 a2 (mod5To49 x))
    (hP2 : ∀ x : ZMod (7 ^ 5), mod5To49 (P2 x) = 7 * evalQuad b0 b1 b2 (mod5To49 x))
    (huniq : ∀ r : ZMod 7,
      evalQuad (mod49To7 a0) (mod49To7 a1) (mod49To7 a2) r = 0 ∧
      evalQuad (mod49To7 b0) (mod49To7 b1) (mod49To7 b2) r = 0 → r = 0)
    (hg1 : mod49To7 g1 ≠ 0)
    (hgdiff : PadicInt.toZModPow 2 (g 1) - PadicInt.toZModPow 2 (g (-1)) = 7 * (2 * g1))
    (m : ℤ_[7]) (h : m ≠ 0 → f1 m = 0 ∧ f2 m = 0) : m = 0 := by
  by_contra hm0
  have h12 := h hm0
  have h1 : (7 : ZMod (7 ^ 2)) * evalQuad a0 a1 a2 (PadicInt.toZModPow 2 m) = 0 := by
    rw [← mod5To49_toZModPow5, ← hP1, ← hf1 m hm0, mod5To49_toZModPow5, h12.1, map_zero]
  have h2 : (7 : ZMod (7 ^ 2)) * evalQuad b0 b1 b2 (PadicInt.toZModPow 2 m) = 0 := by
    rw [← mod5To49_toZModPow5, ← hP2, ← hf2 m hm0, mod5To49_toZModPow5, h12.2, map_zero]
  rw [seven_mul_eq_zero_iff_mod7] at h1 h2
  simp only [evalQuad, map_add, map_mul, map_pow, mod49To7_toZModPow2] at h1 h2
  have hm7 : (7 : ℤ_[7]) ∣ m := (toZMod_eq_zero_iff_dvd_seven m).mp (huniq (PadicInt.toZMod m) ⟨h1, h2⟩)
  have hc1_norm : ‖S.c 1‖ = (7 : ℝ)⁻¹ := S.norm_c1_eq_inv_seven_of_mod49 hc0 g1 hg1 hgdiff
  exact hm0 (occupied_disk_no_nonzero_multiple_of_seven S.c m (S.hsumm m) hc0 hc1_norm S.hdvd2 hm7
    (S.heq m ▸ huse m hm0 h12))

/-- Occupied disk unique-zero theorem mod `343` with a `QcSeries` (`P5`, `P6`). -/
theorem occupied_elim_mod343_from_mod5
    (f1 f2 g : ℤ_[7] → ℤ_[7]) (S : QcSeries g) (hc0 : S.c 0 = 0)
    (huse : ∀ m : ℤ_[7], m ≠ 0 → f1 m = 0 ∧ f2 m = 0 → g m = 0)
    (P1 P2 : ZMod (7 ^ 5) → ZMod (7 ^ 5))
    (a0 a1 a2 a3 b0 b1 b2 b3 : ZMod (7 ^ 3)) (g1 : ZMod (7 ^ 2))
    (hf1 : ∀ m : ℤ_[7], m ≠ 0 → PadicInt.toZModPow 5 (f1 m) = P1 (PadicInt.toZModPow 5 m))
    (hf2 : ∀ m : ℤ_[7], m ≠ 0 → PadicInt.toZModPow 5 (f2 m) = P2 (PadicInt.toZModPow 5 m))
    (hP1 : ∀ x : ZMod (7 ^ 5), mod5To343 (P1 x) = 7 * evalCubic a0 a1 a2 a3 (mod5To343 x))
    (hP2 : ∀ x : ZMod (7 ^ 5), mod5To343 (P2 x) = 7 * evalCubic b0 b1 b2 b3 (mod5To343 x))
    (huniq : ∀ r : ZMod (7 ^ 2),
      evalCubic (mod343To49 a0) (mod343To49 a1) (mod343To49 a2) (mod343To49 a3) r = 0 ∧
      evalCubic (mod343To49 b0) (mod343To49 b1) (mod343To49 b2) (mod343To49 b3) r = 0 → mod49To7 r = 0)
    (hg1 : mod49To7 g1 ≠ 0)
    (hgdiff : PadicInt.toZModPow 2 (g 1) - PadicInt.toZModPow 2 (g (-1)) = 7 * (2 * g1))
    (m : ℤ_[7]) (h : m ≠ 0 → f1 m = 0 ∧ f2 m = 0) : m = 0 := by
  by_contra hm0
  have h12 := h hm0
  have h1 : (7 : ZMod (7 ^ 3)) * evalCubic a0 a1 a2 a3 (PadicInt.toZModPow 3 m) = 0 := by
    rw [← mod5To343_toZModPow5, ← hP1, ← hf1 m hm0, mod5To343_toZModPow5, h12.1, map_zero]
  have h2 : (7 : ZMod (7 ^ 3)) * evalCubic b0 b1 b2 b3 (PadicInt.toZModPow 3 m) = 0 := by
    rw [← mod5To343_toZModPow5, ← hP2, ← hf2 m hm0, mod5To343_toZModPow5, h12.2, map_zero]
  rw [seven_mul_eq_zero_iff_mod49] at h1 h2
  simp only [evalCubic, map_add, map_mul, map_pow, mod343To49_toZModPow3] at h1 h2
  have hm7 : (7 : ℤ_[7]) ∣ m := (toZMod_eq_zero_iff_dvd_seven m).mp (by
    rw [← mod49To7_toZModPow2]; exact huniq (PadicInt.toZModPow 2 m) ⟨h1, h2⟩)
  have hc1_norm : ‖S.c 1‖ = (7 : ℝ)⁻¹ := S.norm_c1_eq_inv_seven_of_mod49 hc0 g1 hg1 hgdiff
  exact hm0 (occupied_disk_no_nonzero_multiple_of_seven S.c m (S.hsumm m) hc0 hc1_norm S.hdvd2 hm7
    (S.heq m ▸ huse m hm0 h12))

/-! ## Section 2: `aCoordsQ7` Mod `7^4` and `trueGlobalQ1` / `trueGlobalQ2` Mod `7^5` + `QcSeries` -/

theorem seven_dvd_trueGmat (i j : Fin 3) : (7 : ℤ_[7]) ∣ trueGmat i j := by
  rw [← toZMod_eq_zero_iff_dvd_seven, ← toZMod_comp_toZModPow 5 (by omega)]
  have h5 : PadicInt.toZModPow 5 (trueGmat i j) = Gmat i j := by
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using congrFun (congrFun toZModPow5_trueGmat i) j
  rw [h5]; fin_cases i <;> fin_cases j <;> decide

/-- Exact mod-`7^4` base coordinates `aCoordsQ7 (jEmb (diskParamPt Q 0)) mod 7^4` for all 11 disks. -/
def aBase4 : Disk11 → Fin 3 → ZMod (7 ^ 4)
  | .P0 => ![0, 0, 0]
  | .P1 => ![1, 0, 0]
  | .P2 => ![0, 1, 0]
  | .P3 => ![-2, -1, 3]
  | .P4 => ![0, 0, 1]
  | .P5 => ![2, 2, -4]
  | .P6 => ![3, 0, -3]
  | .V0 => ![2369, 648, 2013]
  | .V1 => ![35, 1755, 385]
  | .V2 => ![1707, 747, 1729]
  | .V3 => ![240, 6, 289]

theorem toZModPow4_aCoordsQ7_base (Q : Disk11) (j : Fin 3) :
    PadicInt.toZModPow 4 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q 0)) j) = aBase4 Q j := by
  cases Q with
  | P0 => rw [aCoordsQ7_P0]; fin_cases j <;> simp [aBase4]
  | P1 => rw [aCoordsQ7_P1]; fin_cases j <;> simp [aBase4]
  | P2 => rw [aCoordsQ7_P2]; fin_cases j <;> simp [aBase4]
  | P3 => rw [aCoordsQ7_P3]; fin_cases j <;> simp [aBase4, map_neg, map_ofNat]
  | P4 => rw [aCoordsQ7_P4]; fin_cases j <;> simp [aBase4]
  | P5 => rw [aCoordsQ7_P5]; fin_cases j <;> simp [aBase4, map_neg, map_ofNat]
  | P6 => rw [aCoordsQ7_P6]; fin_cases j <;> simp [aBase4, map_neg, map_ofNat]
  | V0 => exact toZModPow4_aCoordsQ7_V0 j
  | V1 => exact toZModPow4_aCoordsQ7_V1 j
  | V2 => exact toZModPow4_aCoordsQ7_V2 j
  | V3 => exact toZModPow4_aCoordsQ7_V3 j

/-- Exact mod-`7^4` coordinates `aCoordsQ7 (jEmb (diskParamPt Q m)) mod 7^4` from `cm = m mod 7^4`. -/
def aCoordsDisk4 (Q : Disk11) (cm : ZMod (7 ^ 4)) : Fin 3 → ZMod (7 ^ 4) :=
  fun j => aBase4 Q j + aCoordsTiny4 Q cm j

theorem toZModPow4_aCoordsQ7_disk (Q : Disk11) (m : ℤ_[7]) (j : Fin 3) :
    PadicInt.toZModPow 4 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q m)) j) =
      aCoordsDisk4 Q (PadicInt.toZModPow 4 m) j := by
  have hsplit : Stage2.jEmb (diskParamPt Q m) =
      Stage2.jEmb (diskParamPt Q 0) + (Stage2.jEmb (diskParamPt Q m) - Stage2.jEmb (diskParamPt Q 0)) := by abel
  rw [hsplit, map_add, Pi.add_apply, map_add, toZModPow4_aCoordsQ7_base, toZModPow4_aCoordsQ7_tiny]; rfl

/-- Reduction hom `ZMod (7^5) →+* ZMod (7^4)`. -/
def mod5To4 : ZMod (7 ^ 5) →+* ZMod (7 ^ 4) :=
  ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4))

lemma mod5To4_toZModPow5 (x : ℤ_[7]) :
    mod5To4 (PadicInt.toZModPow 5 x) = PadicInt.toZModPow 4 x :=
  congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow (p := 7) 4 5 (by omega))) x

/-- Lift a `ZMod (7^4)` coordinate vector into `ZMod (7^5)` for evaluating `globalQ1/Q2`. -/
def liftVec4To5 (a4 : Fin 3 → ZMod (7 ^ 4)) : Fin 3 → ZMod (7 ^ 5) :=
  fun j => ((a4 j).val : ZMod (7 ^ 5))

/-- Computable mod-`7^5` global height quadratic forms on `diskParamPt Q m` from `cm = m mod 7^5`. -/
def globalQ1Disk5 (Q : Disk11) (cm : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  globalQ1 (liftVec4To5 (aCoordsDisk4 Q (mod5To4 cm)))

def globalQ2Disk5 (Q : Disk11) (cm : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  globalQ2 (liftVec4To5 (aCoordsDisk4 Q (mod5To4 cm)))

private lemma seven_mul_toZModPow5_eq_val4_s (x : ℤ_[7]) :
    (7 : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 x =
      (7 : ZMod (7 ^ 5)) * ((PadicInt.toZModPow 4 x).val : ZMod (7 ^ 5)) := by
  have hc : mod5To4 (PadicInt.toZModPow 5 x - ((PadicInt.toZModPow 4 x).val : ZMod (7 ^ 5))) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, mod5To4_toZModPow5, sub_self]
  set d := PadicInt.toZModPow 5 x - ((PadicInt.toZModPow 4 x).val : ZMod (7 ^ 5))
  have hd : (7 ^ 4 : ℕ) ∣ d.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast mod5To4, ZMod.natCast_zmod_val]; exact hc
  rcases hd with ⟨q, hq⟩
  have h0 : (7 : ZMod (7 ^ 5)) * d = 0 := by
    rw [← ZMod.natCast_zmod_val d, hq, Nat.cast_mul, ← mul_assoc,
      show (7 : ZMod (7 ^ 5)) * ((7 ^ 4 : ℕ) : ZMod (7 ^ 5)) = 0 by decide +kernel, zero_mul]
  dsimp only [d] at h0; linear_combination h0

private lemma Gmat_mul_vec_eq_lift4 (M : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 5)))
    (h7 : ∀ i j : Fin 3, ∃ q : ZMod (7 ^ 5), M i j = 7 * q) (a : Fin 3 → ℤ_[7]) :
    dotProduct (fun i => PadicInt.toZModPow 5 (a i)) (M.mulVec (fun j => PadicInt.toZModPow 5 (a j))) =
      dotProduct (liftVec4To5 (fun i => PadicInt.toZModPow 4 (a i)))
        (M.mulVec (liftVec4To5 (fun j => PadicInt.toZModPow 4 (a j)))) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases h7 i j with ⟨q, hq⟩
  rw [hq]
  have hi := seven_mul_toZModPow5_eq_val4_s (a i)
  have hj := seven_mul_toZModPow5_eq_val4_s (a j)
  dsimp only [liftVec4To5]
  calc PadicInt.toZModPow 5 (a i) * (7 * q * PadicInt.toZModPow 5 (a j))
      = q * (7 * PadicInt.toZModPow 5 (a i)) * PadicInt.toZModPow 5 (a j) := by ring
    _ = q * (7 * ((PadicInt.toZModPow 4 (a i)).val : ZMod (7 ^ 5))) * PadicInt.toZModPow 5 (a j) := by rw [hi]
    _ = q * ((PadicInt.toZModPow 4 (a i)).val : ZMod (7 ^ 5)) * (7 * PadicInt.toZModPow 5 (a j)) := by ring
    _ = q * ((PadicInt.toZModPow 4 (a i)).val : ZMod (7 ^ 5)) * (7 * ((PadicInt.toZModPow 4 (a j)).val : ZMod (7 ^ 5))) := by rw [hj]
    _ = ((PadicInt.toZModPow 4 (a i)).val : ZMod (7 ^ 5)) * (7 * q * ((PadicInt.toZModPow 4 (a j)).val : ZMod (7 ^ 5))) := by ring

private lemma Gmat_mul_const_eq_lift4 (v : Fin 3 → ZMod (7 ^ 5)) (a : Fin 3 → ℤ_[7]) :
    dotProduct (fun i => PadicInt.toZModPow 5 (a i)) (Gmat.mulVec v) =
      dotProduct (liftVec4To5 (fun i => PadicInt.toZModPow 4 (a i))) (Gmat.mulVec v) := by
  have h7 : ∀ i j : Fin 3, ∃ q : ZMod (7 ^ 5), Gmat i j = 7 * q := fun i j => by
    rcases seven_dvd_trueGmat i j with ⟨q, hq⟩
    have h5 : PadicInt.toZModPow 5 (trueGmat i j) = Gmat i j := by
      simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using congrFun (congrFun toZModPow5_trueGmat i) j
    refine ⟨PadicInt.toZModPow 5 q, ?_⟩
    rw [← h5, hq, map_mul, map_ofNat]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases h7 i j with ⟨q, hq⟩
  rw [hq]
  have hi := seven_mul_toZModPow5_eq_val4_s (a i)
  dsimp only [liftVec4To5]
  calc PadicInt.toZModPow 5 (a i) * (7 * q * v j)
      = q * v j * (7 * PadicInt.toZModPow 5 (a i)) := by ring
    _ = q * v j * (7 * ((PadicInt.toZModPow 4 (a i)).val : ZMod (7 ^ 5))) := by rw [hi]
    _ = ((PadicInt.toZModPow 4 (a i)).val : ZMod (7 ^ 5)) * (7 * q * v j) := by ring

private lemma toZModPow5_trueGlobalQ1 (a : Fin 3 → ℤ_[7]) :
    PadicInt.toZModPow 5 (trueGlobalQ1 a) =
      globalQ1 (liftVec4To5 (fun i => PadicInt.toZModPow 4 (a i))) := by
  have hGA : (PadicInt.toZModPow 5).mapMatrix (trueGmat * A1matInt.map (Int.cast : ℤ → ℤ_[7])) = GA1mat := by
    rw [map_mul, toZModPow5_trueGmat]; unfold GA1mat; congr 1; ext i j; simp [A1mat]
  have h7GA : ∀ i j : Fin 3, ∃ q : ZMod (7 ^ 5), GA1mat i j = 7 * q := fun i j => by
    have hmul : (7 : ℤ_[7]) ∣ (trueGmat * A1matInt.map (Int.cast : ℤ → ℤ_[7])) i j := by
      rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (seven_dvd_trueGmat i k) _
    rcases hmul with ⟨q, hq⟩
    have h5 := congrFun (congrFun hGA i) j
    refine ⟨PadicInt.toZModPow 5 q, ?_⟩
    rw [← h5, RingHom.mapMatrix_apply, Matrix.map_apply, hq, map_mul, map_ofNat]
  unfold trueGlobalQ1 globalQ1
  rw [map_add, ← Gmat_mul_vec_eq_lift4 GA1mat h7GA a, ← Gmat_mul_const_eq_lift4 c1Vec a]
  congr 1
  · simp only [dotProduct, Matrix.mulVec, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    have hij := congrFun (congrFun hGA i) j
    rw [← hij, RingHom.mapMatrix_apply, Matrix.map_apply]
  · simp only [dotProduct, Matrix.mulVec, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    have hij := congrFun (congrFun toZModPow5_trueGmat i) j
    have hc : PadicInt.toZModPow 5 ((![2, -1, 3] : Fin 3 → ℤ_[7]) j) = c1Vec j := by
      fin_cases j <;> simp [c1Vec, map_ofNat]
    rw [hc, ← hij, RingHom.mapMatrix_apply, Matrix.map_apply]

private lemma toZModPow5_trueGlobalQ2 (a : Fin 3 → ℤ_[7]) :
    PadicInt.toZModPow 5 (trueGlobalQ2 a) =
      globalQ2 (liftVec4To5 (fun i => PadicInt.toZModPow 4 (a i))) := by
  have hGA : (PadicInt.toZModPow 5).mapMatrix (trueGmat * A2matInt.map (Int.cast : ℤ → ℤ_[7])) = GA2mat := by
    rw [map_mul, toZModPow5_trueGmat]; unfold GA2mat; congr 1; ext i j; simp [A2mat]
  have h7GA : ∀ i j : Fin 3, ∃ q : ZMod (7 ^ 5), GA2mat i j = 7 * q := fun i j => by
    have hmul : (7 : ℤ_[7]) ∣ (trueGmat * A2matInt.map (Int.cast : ℤ → ℤ_[7])) i j := by
      rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (seven_dvd_trueGmat i k) _
    rcases hmul with ⟨q, hq⟩
    have h5 := congrFun (congrFun hGA i) j
    refine ⟨PadicInt.toZModPow 5 q, ?_⟩
    rw [← h5, RingHom.mapMatrix_apply, Matrix.map_apply, hq, map_mul, map_ofNat]
  unfold trueGlobalQ2 globalQ2
  rw [map_add, ← Gmat_mul_vec_eq_lift4 GA2mat h7GA a, ← Gmat_mul_const_eq_lift4 c2Vec a]
  congr 1
  · simp only [dotProduct, Matrix.mulVec, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    have hij := congrFun (congrFun hGA i) j
    rw [← hij, RingHom.mapMatrix_apply, Matrix.map_apply]
  · simp only [dotProduct, Matrix.mulVec, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    have hij := congrFun (congrFun toZModPow5_trueGmat i) j
    have hc : PadicInt.toZModPow 5 ((![-1, 2, -2] : Fin 3 → ℤ_[7]) j) = c2Vec j := by
      fin_cases j <;> simp [c2Vec, map_ofNat]
    rw [hc, ← hij, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem toZModPow5_trueGlobalQ1_disk (Q : Disk11) (m : ℤ_[7]) :
    PadicInt.toZModPow 5 (trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q m)))) =
      globalQ1Disk5 Q (PadicInt.toZModPow 5 m) := by
  rw [toZModPow5_trueGlobalQ1]; unfold globalQ1Disk5; congr 1; funext j
  rw [liftVec4To5, liftVec4To5, toZModPow4_aCoordsQ7_disk, mod5To4_toZModPow5]

theorem toZModPow5_trueGlobalQ2_disk (Q : Disk11) (m : ℤ_[7]) :
    PadicInt.toZModPow 5 (trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q m)))) =
      globalQ2Disk5 Q (PadicInt.toZModPow 5 m) := by
  rw [toZModPow5_trueGlobalQ2]; unfold globalQ2Disk5; congr 1; funext j
  rw [liftVec4To5, liftVec4To5, toZModPow4_aCoordsQ7_disk, mod5To4_toZModPow5]

/-- Every coordinate `m ↦ aCoordsQ7 (jEmb (diskParamPt Q m)) j` is a `StrongSeries`! -/
noncomputable def strongSeries_aCoordsDisk (Q : Disk11) (j : Fin 3) :
    StrongSeries (fun m => aCoordsQ7 (Stage2.jEmb (diskParamPt Q m)) j) := by
  have hfun : (fun m => aCoordsQ7 (Stage2.jEmb (diskParamPt Q m)) j) =
      fun m => aCoordsQ7 (Stage2.jEmb (diskParamPt Q 0)) j +
        (trueLog7BasisMatDiv7Inv 0 j * divSeven (seven_dvd_intOmega Q 0 m) +
         (trueLog7BasisMatDiv7Inv 1 j * divSeven (seven_dvd_intOmega Q 1 m) +
          trueLog7BasisMatDiv7Inv 2 j * divSeven (seven_dvd_intOmega Q 2 m))) := by
    funext m
    have hsplit : Stage2.jEmb (diskParamPt Q m) =
        Stage2.jEmb (diskParamPt Q 0) + (Stage2.jEmb (diskParamPt Q m) - Stage2.jEmb (diskParamPt Q 0)) := by abel
    rw [hsplit, map_add, Pi.add_apply]; congr 1
    change (((fun i => divSeven (seven_dvd_log7Pic0Q7 (Stage2.jEmb (diskParamPt Q m) - Stage2.jEmb (diskParamPt Q 0)) i)) ᵥ*
      trueLog7BasisMatDiv7Inv) j) = _
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    have h7ne : (7 : ℤ_[7]) ≠ 0 := fun h => by
      have := congrArg (algebraMap ℤ_[7] ℚ_[7]) h; norm_num at this
    have hdiv : ∀ i : Fin 3,
        divSeven (seven_dvd_log7Pic0Q7 (Stage2.jEmb (diskParamPt Q m) - Stage2.jEmb (diskParamPt Q 0)) i) =
        divSeven (seven_dvd_intOmega Q i m) := fun i => mul_left_cancel₀ h7ne (by
      rw [seven_mul_divSeven, seven_mul_divSeven, log7Pic0Q7_tiny, intOmega, intOmega, intPS_zero, sub_zero])
    rw [hdiv 0, hdiv 1, hdiv 2]; ring
  rw [hfun]
  exact (StrongSeries.const _).add
    (((StrongSeries.ofDivSevenIntPS _ (seven_dvd_intOmega Q 0)).mulConst _).add
     (((StrongSeries.ofDivSevenIntPS _ (seven_dvd_intOmega Q 1)).mulConst _).add
      ((StrongSeries.ofDivSevenIntPS _ (seven_dvd_intOmega Q 2)).mulConst _)))

private noncomputable def qcSeries_quadLinear (A : Fin 3 → ℤ_[7] → ℤ_[7])
    (S : ∀ i : Fin 3, StrongSeries (A i))
    (M : Matrix (Fin 3) (Fin 3) ℤ_[7]) (hM : ∀ i j : Fin 3, (7 : ℤ_[7]) ∣ M i j)
    (v : Fin 3 → ℤ_[7]) (hv : ∀ i : Fin 3, (7 : ℤ_[7]) ∣ v i) :
    QcSeries (fun m => dotProduct (fun i => A i m) (M.mulVec (fun j => A j m)) +
                       dotProduct (fun i => A i m) v) :=
  let qPart := QcSeries.fin3Sum
    (fun i : Fin 3 => fun m => ∑ j : Fin 3, M i j * (A i m * A j m))
    (fun i => QcSeries.fin3Sum
      (fun j : Fin 3 => fun m => M i j * (A i m * A j m))
      (fun j => StrongSeries.mulSevenQc (M i j) (hM i j) (S i) (S j)))
  let lPart := QcSeries.fin3Sum
    (fun i : Fin 3 => fun m => v i * A i m)
    (fun i => StrongSeries.toSevenQc (v i) (hv i) (S i))
  (qPart.add lPart).cast (by
    funext m
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun i _ => mul_comm _ _)

/-- `m ↦ trueGlobalQ1 (aCoordsQ7 (jEmb (diskParamPt Q m)))` as a `QcSeries`! -/
noncomputable def qcSeries_trueGlobalQ1 (Q : Disk11) :
    QcSeries (fun m => trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q m)))) :=
  qcSeries_quadLinear
    (fun i m => aCoordsQ7 (Stage2.jEmb (diskParamPt Q m)) i)
    (strongSeries_aCoordsDisk Q)
    (trueGmat * A1matInt.map (Int.cast : ℤ → ℤ_[7]))
    (fun i j => by
      rw [Matrix.mul_apply]
      exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (seven_dvd_trueGmat i k) _)
    (trueGmat.mulVec ![2, -1, 3])
    (fun i => by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (seven_dvd_trueGmat i k) _)

/-- `m ↦ trueGlobalQ2 (aCoordsQ7 (jEmb (diskParamPt Q m)))` as a `QcSeries`! -/
noncomputable def qcSeries_trueGlobalQ2 (Q : Disk11) :
    QcSeries (fun m => trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q m)))) :=
  qcSeries_quadLinear
    (fun i m => aCoordsQ7 (Stage2.jEmb (diskParamPt Q m)) i)
    (strongSeries_aCoordsDisk Q)
    (trueGmat * A2matInt.map (Int.cast : ℤ → ℤ_[7]))
    (fun i j => by
      rw [Matrix.mul_apply]
      exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (seven_dvd_trueGmat i k) _)
    (trueGmat.mulVec ![-1, 2, -2])
    (fun i => by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (seven_dvd_trueGmat i k) _)

/-! ## Section 3: Exact Rational Base-Height Away Law (`P0..P6`) & 6-Line Riemann–Roch Lemma -/

/-- Exact rational away-height factor `rW_rat Q k ∈ ℚˣ` for rational disks `P0..P6`, satisfying
`-h7LocQ7 (baseDiv0Q7 Q) (WBasisQ7 k) - hGlob (jEmb_Q Q) (mwBasis k) = -log7 (rW_rat Q k)`! -/
def rW_rat : Disk11 → Fin 3 → ℚ
  | .P0 => ![1, 1, 1]
  | .P1 => ![1 / 3, 1, 1]
  | .P2 => ![1, 1 / 2, 1 / 2]
  | .P3 => ![3 / 2, 3 / 2, 3]
  | .P4 => ![2, 4, 4 / 3]
  | .P5 => ![1, -2 / 3, -2]
  | .P6 => ![-9, 9 / 2, 9 / 4]
  | _ => ![1, 1, 1]

lemma rW_rat_ne_zero (Q : Disk11) (k : Fin 3) : rW_rat Q k ≠ 0 := by
  cases Q <;> fin_cases k <;> norm_num [rW_rat]

private lemma evalVd_quot_monToV_of_reduced {d : ℕ} (p xQ yQ zQ : Fin 3 → ℚ)
    (i j k : ℕ) (h : i + j + k = d) (hred : ¬ (3 ≤ i ∧ 1 ≤ k)) :
    evalVd_quot p (Stage2.monToV d i j k) xQ yQ zQ =
      quotMul p (quotMul p (quotPow p xQ i) (quotPow p yQ j)) (quotPow p zQ k) := by
  ext t; unfold evalVd_quot
  let m0 : Stage2.ReducedMon d := ⟨(i, j, k), h, hred⟩
  rw [Finset.sum_eq_single m0]
  · simp [Stage2.monToV, Stage2.redMonCoeff_of_reduced hred, m0]
  · intro m _ hm
    have hne : (i, j, k) ≠ m.1 := fun heq => hm (Subtype.ext heq.symm)
    simp [Stage2.monToV, Stage2.redMonCoeff_of_reduced hred, hne]
  · intro hnot; exact absurd (Finset.mem_univ m0) hnot

private lemma quotMul_quotOne_right_3 (p x : Fin 3 → ℚ) : quotMul p x (quotOne : Fin 3 → ℚ) = x := by
  ext t; fin_cases t <;>
    simp [quotMul, quotMulWPow, quotMulW, quotOne, quotConst, Fin.sum_univ_three]

private lemma quotMul_quotOne_left_3 (p x : Fin 3 → ℚ) : quotMul p (quotOne : Fin 3 → ℚ) x = x := by
  ext t; fin_cases t <;>
    simp [quotMul, quotMulWPow, quotOne, quotConst]

private lemma det_gold_Q_u5 (l : Fin 4) :
    let A : Stage2.V 2 ℚ := Stage2.monToV 2 0 2 0 - Stage2.monToV 2 1 0 1
    let B : Stage2.V 2 ℚ := Stage2.monToV 2 0 0 2
    (quotMulMat (goldCubicP ℚ l) (evalVd_quot (goldCubicP ℚ l) A (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ))).det =
      (![-512, -32 / 9, 3 / 4, 81 / 4] : Fin 4 → ℚ) l ∧
    (quotMulMat (goldCubicP ℚ l) (evalVd_quot (goldCubicP ℚ l) B (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ))).det = 1 := by
  intro A B
  have hsub : evalVd_quot (goldCubicP ℚ l) A (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ) =
      evalVd_quot (goldCubicP ℚ l) (Stage2.monToV 2 0 2 0) (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ) -
      evalVd_quot (goldCubicP ℚ l) (Stage2.monToV 2 1 0 1) (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ) := by
    ext t; simp only [A, evalVd_quot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hA : evalVd_quot (goldCubicP ℚ l) A (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ) =
      quotMul (goldCubicP ℚ l) (goldCubicY ℚ l) (goldCubicY ℚ l) - goldCubicX ℚ l := by
    rw [hsub, evalVd_quot_monToV_of_reduced _ _ _ _ 0 2 0 rfl (by decide),
      evalVd_quot_monToV_of_reduced _ _ _ _ 1 0 1 rfl (by decide)]
    simp only [quotPow, quotMul_quotOne_left_3, quotMul_quotOne_right_3]
  have hB : evalVd_quot (goldCubicP ℚ l) B (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ) = quotOne := by
    dsimp only [B]; rw [evalVd_quot_monToV_of_reduced _ _ _ _ 0 0 2 rfl (by decide)]
    simp only [quotPow, quotMul_quotOne_right_3]
  rw [hA, hB]
  constructor
  · fin_cases l <;>
      (simp only [Matrix.det_fin_three, quotMulMat, Matrix.of_apply, goldCubicP, goldCubicX, goldCubicY,
        quotMul, quotMulWPow, quotMulW, Pi.sub_apply, Fin.sum_univ_three]; norm_num)
  · fin_cases l <;>
      (simp only [Matrix.det_fin_three, quotMulMat, Matrix.of_apply, goldCubicP,
        quotMul, quotMulWPow, quotMulW, quotOne, quotConst, Fin.sum_univ_three]; norm_num)

private lemma det_gold_Q_lin (a b c : ℚ) (l : Fin 4) :
    evalVd_quot (goldCubicP ℚ l) (Stage2.linFormV1 a b c) (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ) =
      a • goldCubicX ℚ l + b • goldCubicY ℚ l + c • (quotOne : Fin 3 → ℚ) := by
  have h1 : ∀ (i : Fin 3),
      evalVd_quot (goldCubicP ℚ l) (Stage2.linFormV1 a b c) (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ) i =
      a * evalVd_quot (goldCubicP ℚ l) (Stage2.monToV 1 1 0 0) (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ) i +
      b * evalVd_quot (goldCubicP ℚ l) (Stage2.monToV 1 0 1 0) (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ) i +
      c * evalVd_quot (goldCubicP ℚ l) (Stage2.monToV 1 0 0 1) (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ) i := fun i => by
    simp only [Stage2.linFormV1, evalVd_quot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  ext t; rw [h1, evalVd_quot_monToV_of_reduced _ _ _ _ 1 0 0 rfl (by decide),
    evalVd_quot_monToV_of_reduced _ _ _ _ 0 1 0 rfl (by decide),
    evalVd_quot_monToV_of_reduced _ _ _ _ 0 0 1 rfl (by decide)]
  simp only [quotPow, quotMul_quotOne_left_3, quotMul_quotOne_right_3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma evalDiv_WBasisQ7_of_Q {m : ℕ} (A B : Stage2.V m ℚ) (k : Fin 3)
    (v0 vk : ℚ) (hv0 : v0 ≠ 0) (hvk : vk ≠ 0)
    (hdetA0 : (quotMulMat (goldCubicP ℚ 0) (evalVd_quot (goldCubicP ℚ 0) A (goldCubicX ℚ 0) (goldCubicY ℚ 0) (quotOne : Fin 3 → ℚ))).det = v0)
    (hdetB0 : (quotMulMat (goldCubicP ℚ 0) (evalVd_quot (goldCubicP ℚ 0) B (goldCubicX ℚ 0) (goldCubicY ℚ 0) (quotOne : Fin 3 → ℚ))).det = 1)
    (hdetAk : (quotMulMat (goldCubicP ℚ k.succ) (evalVd_quot (goldCubicP ℚ k.succ) A (goldCubicX ℚ k.succ) (goldCubicY ℚ k.succ) (quotOne : Fin 3 → ℚ))).det = vk)
    (hdetBk : (quotMulMat (goldCubicP ℚ k.succ) (evalVd_quot (goldCubicP ℚ k.succ) B (goldCubicX ℚ k.succ) (goldCubicY ℚ k.succ) (quotOne : Fin 3 → ℚ))).det = 1)
    (hAQ : Stage2.mapV m (algebraMap ℚ ℚ_[7]) A ≠ 0)
    (hBQ : Stage2.mapV m (algebraMap ℚ ℚ_[7]) B ≠ 0) :
    let u := Stage2.toFuncFieldUnit m (Stage2.mapV m (algebraMap ℚ ℚ_[7]) A) hAQ /
             Stage2.toFuncFieldUnit m (Stage2.mapV m (algebraMap ℚ ℚ_[7]) B) hBQ
    Disjoint (Stage2.divFuncRaw u).support (WBasisQ7 k).1.support ∧
    Stage2.evalDiv u (WBasisQ7 k).1 = ((v0 / vk : ℚ) : ℚ_[7]) := by
  intro u
  have hmap_det : ∀ (l : Fin 4) (E : Stage2.V m ℚ),
      (quotMulMat (goldCubicP ℚ_[7] l)
        (evalVd_quot (goldCubicP ℚ_[7] l) (Stage2.mapV m (algebraMap ℚ ℚ_[7]) E)
          (goldCubicX ℚ_[7] l) (goldCubicY ℚ_[7] l) (quotOne : Fin 3 → ℚ_[7]))).det =
      ((quotMulMat (goldCubicP ℚ l)
        (evalVd_quot (goldCubicP ℚ l) E (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ))).det : ℚ_[7]) := by
    intro l E
    have hmat : (algebraMap ℚ ℚ_[7]).mapMatrix
        (quotMulMat (goldCubicP ℚ l) (evalVd_quot (goldCubicP ℚ l) E (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ))) =
        quotMulMat (goldCubicP ℚ_[7] l)
          (evalVd_quot (goldCubicP ℚ_[7] l) (Stage2.mapV m (algebraMap ℚ ℚ_[7]) E)
            (goldCubicX ℚ_[7] l) (goldCubicY ℚ_[7] l) (quotOne : Fin 3 → ℚ_[7])) := by
      change (quotMulMat (goldCubicP ℚ l) _).map (algebraMap ℚ ℚ_[7]) = _
      rw [map_quotMulMat]
      have hm := map_evalVd_quot (algebraMap ℚ ℚ_[7]) (goldCubicP ℚ l) E (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ)
      have hq1 : (algebraMap ℚ ℚ_[7]) ∘ (quotOne : Fin 3 → ℚ) = (quotOne : Fin 3 → ℚ_[7]) := map_quotOne _
      have hp : (algebraMap ℚ ℚ_[7]) ∘ goldCubicP ℚ l = goldCubicP ℚ_[7] l := by
        fin_cases l <;> (ext i; fin_cases i <;> simp [goldCubicP])
      have hx : (algebraMap ℚ ℚ_[7]) ∘ goldCubicX ℚ l = goldCubicX ℚ_[7] l := by
        fin_cases l <;> (ext i; fin_cases i <;> simp [goldCubicX])
      have hy : (algebraMap ℚ ℚ_[7]) ∘ goldCubicY ℚ l = goldCubicY ℚ_[7] l := by
        fin_cases l <;> (ext i; fin_cases i <;> simp [goldCubicY])
      rw [hq1, hp, hx, hy] at hm
      rw [show (algebraMap ℚ ℚ_[7]) ∘ evalVd_quot _ _ _ _ _ = _ from hm, hp]
    rw [← hmat, ← RingHom.map_det]; rfl
  have hdA0 : (quotMulMat (goldCubicP ℚ_[7] 0) (evalVd_quot (goldCubicP ℚ_[7] 0)
      (Stage2.mapV m (algebraMap ℚ ℚ_[7]) A) (goldCubicX ℚ_[7] 0) (goldCubicY ℚ_[7] 0) (quotOne : Fin 3 → ℚ_[7]))).det = (v0 : ℚ_[7]) := by
    rw [hmap_det, hdetA0]
  have hdB0 : (quotMulMat (goldCubicP ℚ_[7] 0) (evalVd_quot (goldCubicP ℚ_[7] 0)
      (Stage2.mapV m (algebraMap ℚ ℚ_[7]) B) (goldCubicX ℚ_[7] 0) (goldCubicY ℚ_[7] 0) (quotOne : Fin 3 → ℚ_[7]))).det = 1 := by
    rw [hmap_det, hdetB0, Rat.cast_one]
  have hdAk : (quotMulMat (goldCubicP ℚ_[7] k.succ) (evalVd_quot (goldCubicP ℚ_[7] k.succ)
      (Stage2.mapV m (algebraMap ℚ ℚ_[7]) A) (goldCubicX ℚ_[7] k.succ) (goldCubicY ℚ_[7] k.succ) (quotOne : Fin 3 → ℚ_[7]))).det = (vk : ℚ_[7]) := by
    rw [hmap_det, hdetAk]
  have hdBk : (quotMulMat (goldCubicP ℚ_[7] k.succ) (evalVd_quot (goldCubicP ℚ_[7] k.succ)
      (Stage2.mapV m (algebraMap ℚ ℚ_[7]) B) (goldCubicX ℚ_[7] k.succ) (goldCubicY ℚ_[7] k.succ) (quotOne : Fin 3 → ℚ_[7]))).det = 1 := by
    rw [hmap_det, hdetBk, Rat.cast_one]
  obtain ⟨hd0, hev0⟩ := evalDiv_RLineQ7_eq_det 0 _ _ (by rw [hdA0]; exact Rat.cast_ne_zero.mpr hv0) (by rw [hdB0]; exact one_ne_zero)
  obtain ⟨hdk, hevk⟩ := evalDiv_RLineQ7_eq_det k.succ _ _ (by rw [hdAk]; exact Rat.cast_ne_zero.mpr hvk) (by rw [hdBk]; exact one_ne_zero)
  have hdisjW : Disjoint (Stage2.divFuncRaw u).support (WBasisQ7 k).1.support :=
    Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨hd0, hdk⟩)
  refine ⟨hdisjW, ?_⟩
  have hord0 : ∀ v ∈ (RLineF ℚ_[7] 0).support, Stage2.ordAt v u = 0 := fun v hv => by
    simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hd0 hv)
  have hordk : ∀ v ∈ (RLineF ℚ_[7] k.succ).support, Stage2.ordAt v u = 0 := fun v hv => by
    simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdk hv)
  have hordkn : ∀ v ∈ (-(RLineF ℚ_[7] k.succ)).support, Stage2.ordAt v u = 0 := fun v hv =>
    hordk v (by rwa [Finsupp.support_neg] at hv)
  change Stage2.evalDiv u (RLineF ℚ_[7] 0 - RLineF ℚ_[7] k.succ) = _
  rw [sub_eq_add_neg, Stage2.evalDiv_add u hord0 hordkn,
    show -(RLineF ℚ_[7] k.succ) = (-1 : ℤ) • RLineF ℚ_[7] k.succ by simp,
    Stage2.evalDiv_zsmul u (-1) hordk, zpow_neg_one, hev0, hevk, hdA0, hdB0, hdAk, hdBk,
    div_one, div_one, ← div_eq_mul_inv, Rat.cast_div]

/-- Rational Jacobian class `jEmb_Q Q ∈ Pic0 ℚ` for rational disks `P0..P6`. -/
noncomputable def rat_pt_jEmbQ (Q : Disk11) : Stage2.Pic0 ℚ :=
  match Q with
  | .P0 => 0
  | .P1 => Stage2.D1_pic0 ℚ
  | .P2 => Stage2.D2_pic0 ℚ
  | .P3 => Stage2.D3_pic0 ℚ
  | .P4 => Stage2.D4_pic0 ℚ
  | .P5 => Stage2.D5_pic0 ℚ
  | .P6 => Stage2.D6_pic0 ℚ
  | _ => 0

private lemma not_mem_RLineQ_goldBasePt (l j : Fin 4) :
    ptPlace (goldBasePt ℚ j) ∉ (RLineF ℚ l).support := by
  have hQ0 : qfPoly (1 : ℚ) 0 0 = 0 := by unfold qfPoly; ring
  have hQ1 : qfPoly (0 : ℚ) 1 0 = 0 := by unfold qfPoly; ring
  have hQ2 : qfPoly (1 : ℚ) 1 0 = 0 := by unfold qfPoly; ring
  have hQ4 : qfPoly (1 : ℚ) 1 1 = 0 := by unfold qfPoly; ring
  have hne_pt : ∀ {a b : Fin 4}, a ≠ b → ptPlace (goldBasePt ℚ a) ≠ ptPlace (goldBasePt ℚ b) := by
    intro a b hab heq
    have hpt := ptPlace_injective ℚ heq
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | (dsimp only [goldBasePt, P0_pt, P1_pt, P2_pt, P4_pt] at hpt
         rcases mkPt_eq_iff.mp hpt with ⟨c, hc, hx, hy, hz⟩; linarith)
  have hdiv_congr : ∀ {u v : Stage2.V 1 ℚ} (h : u = v) (hu : u ≠ 0) (hv : v ≠ 0),
      divHom 1 u hu = divHom 1 v hv := by rintro _ _ rfl _ _; rfl
  rw [Finsupp.mem_support_iff]; push Not
  by_cases hlj : j = l
  · subst hlj
    change divHom 1 (goldLine (R := ℚ) j) (goldLine_ne_zero j) (ptPlace (goldBasePt ℚ j)) -
      Finsupp.single (ptPlace (goldBasePt ℚ j)) 1 (ptPlace (goldBasePt ℚ j)) = 0
    rw [Finsupp.single_eq_same]
    have h1 : divHom 1 (goldLine (R := ℚ) j) (goldLine_ne_zero j) (ptPlace (goldBasePt ℚ j)) = 1 := by
      match j with
      | 0 =>
        rw [hdiv_congr (goldLine_eq (R := ℚ) 0) _ (goldLine_eq (R := ℚ) 0 ▸ goldLine_ne_zero 0)]
        exact divHom_lin_at_P0_eq_one 1 3 one_ne_zero _
      | 1 =>
        rw [hdiv_congr (goldLine_eq (R := ℚ) 1) _ (goldLine_eq (R := ℚ) 1 ▸ goldLine_ne_zero 1)]
        exact divHom_lin_at_P1_eq_one 1 (-3) (by norm_num) _
      | 2 =>
        rw [hdiv_congr (goldLine_eq (R := ℚ) 2) _ (goldLine_eq (R := ℚ) 2 ▸ goldLine_ne_zero 2)]
        exact divHom_lin_at_P2_eq_one 1 1 (by norm_num) _
      | 3 =>
        have h3eq : goldLine (R := ℚ) 3 = linFormV1 1 1 (-(1 + 1)) := by rw [goldLine_eq (R := ℚ) 3]; norm_num
        rw [hdiv_congr h3eq _ (h3eq ▸ goldLine_ne_zero 3)]
        exact divHom_lin_at_P4_eq_one 1 1 (by norm_num) _
    rw [h1, sub_self]
  · change divHom 1 (goldLine (R := ℚ) l) (goldLine_ne_zero l) (ptPlace (goldBasePt ℚ j)) -
      Finsupp.single (ptPlace (goldBasePt ℚ l)) 1 (ptPlace (goldBasePt ℚ j)) = 0
    rw [Finsupp.single_eq_of_ne (hne_pt hlj), sub_zero]
    by_contra hnz
    have hpos : (0 : ℤ) < divHom 1 (goldLine (R := ℚ) l) (goldLine_ne_zero l) (ptPlace (goldBasePt ℚ j)) :=
      lt_of_le_of_ne (divHom_nonneg 1 _ _ _) (Ne.symm hnz)
    fin_cases l <;> fin_cases j <;> first
      | exact absurd rfl hlj
      | (dsimp only [goldBasePt, P0_pt, P1_pt, P2_pt, P4_pt] at hpos
         rw [divHom_ptPlace_pos_iff, goldLine_eq, evalV_linFormV1 _ _ _ _ _ _ (by first | exact hQ0 | exact hQ1 | exact hQ2 | exact hQ4)] at hpos
         norm_num at hpos)

private lemma log7_rat_linear {n : ℕ} (r : Fin n → ℚ) (e : Fin n → ℤ)
    (hr : ∀ i, r i ≠ 0) (hprod : ∏ i : Fin n, (r i) ^ (e i) = 1 ∨ ∏ i : Fin n, (r i) ^ (e i) = -1) :
    ∑ i : Fin n, (e i : ℤ_[7]) * log7 ((r i : ℚ) : ℚ_[7]) = 0 := by
  have hcast : ∀ i : Fin n, (((r i) ^ (e i) : ℚ) : ℚ_[7]) = ((r i : ℚ) : ℚ_[7]) ^ (e i) := fun i => Rat.cast_zpow _ _
  have hsum : ∀ (s : Finset (Fin n)),
      log7 (∏ i ∈ s, ((r i : ℚ) : ℚ_[7]) ^ (e i)) = ∑ i ∈ s, (e i : ℤ_[7]) * log7 ((r i : ℚ) : ℚ_[7]) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [log7_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        log7_mul (zpow_ne_zero _ (Rat.cast_ne_zero.mpr (hr a)))
          (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Rat.cast_ne_zero.mpr (hr i))),
        log7_zpow (Rat.cast_ne_zero.mpr (hr a)), ih]
  rw [← hsum Finset.univ]
  have hp : (∏ i : Fin n, ((r i : ℚ) : ℚ_[7]) ^ (e i)) = (((∏ i : Fin n, (r i) ^ (e i) : ℚ) : ℚ_[7])) := by
    rw [Rat.cast_prod]; exact Finset.prod_congr rfl fun i _ => (hcast i).symm
  rw [hp]
  rcases hprod with h1 | hm1
  · rw [h1, Rat.cast_one, log7_one]
  · rw [hm1, Rat.cast_neg, Rat.cast_one, log7_neg_one]

private lemma log7_rat_linear5 (r0 r1 r2 r3 r4 : ℚ) (e0 e1 e2 e3 e4 : ℤ)
    (h0 : r0 ≠ 0) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (h3 : r3 ≠ 0) (h4 : r4 ≠ 0)
    (hprod : r0 ^ e0 * r1 ^ e1 * r2 ^ e2 * r3 ^ e3 * r4 ^ e4 = 1) :
    (e0 : ℤ_[7]) * log7 (r0 : ℚ_[7]) + (e1 : ℤ_[7]) * log7 (r1 : ℚ_[7]) +
    (e2 : ℤ_[7]) * log7 (r2 : ℚ_[7]) + (e3 : ℤ_[7]) * log7 (r3 : ℚ_[7]) +
    (e4 : ℤ_[7]) * log7 (r4 : ℚ_[7]) = 0 := by
  have hz : ∀ (r : ℚ) (e : ℤ), r ≠ 0 → ((r : ℚ_[7]) ^ e) ≠ 0 :=
    fun r e hr => zpow_ne_zero e (Rat.cast_ne_zero.mpr hr)
  have hp : ((r0 : ℚ_[7]) ^ e0 * (r1 : ℚ_[7]) ^ e1 * (r2 : ℚ_[7]) ^ e2 * (r3 : ℚ_[7]) ^ e3 * (r4 : ℚ_[7]) ^ e4) = 1 := by
    have := congrArg (algebraMap ℚ ℚ_[7]) hprod
    simpa [Rat.cast_mul, Rat.cast_zpow, Rat.cast_one] using this
  have hlog := congrArg log7 hp
  rw [log7_one,
    log7_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (hz r0 e0 h0) (hz r1 e1 h1)) (hz r2 e2 h2)) (hz r3 e3 h3)) (hz r4 e4 h4),
    log7_mul (mul_ne_zero (mul_ne_zero (hz r0 e0 h0) (hz r1 e1 h1)) (hz r2 e2 h2)) (hz r3 e3 h3),
    log7_mul (mul_ne_zero (hz r0 e0 h0) (hz r1 e1 h1)) (hz r2 e2 h2),
    log7_mul (hz r0 e0 h0) (hz r1 e1 h1),
    log7_zpow (Rat.cast_ne_zero.mpr h0), log7_zpow (Rat.cast_ne_zero.mpr h1),
    log7_zpow (Rat.cast_ne_zero.mpr h2), log7_zpow (Rat.cast_ne_zero.mpr h3),
    log7_zpow (Rat.cast_ne_zero.mpr h4)] at hlog
  exact hlog

private lemma hlog_P5_rat (k : Fin 3) :
    -log7 (((-512 / (![-32 / 9, 3 / 4, 81 / 4] : Fin 3 → ℚ) k : ℚ) : ℚ_[7])) +
    4 * log7 ((rW_rat .P4 k : ℚ) : ℚ_[7]) - 2 * log7 ((rW_rat .P1 k : ℚ) : ℚ_[7]) -
    2 * log7 ((rW_rat .P2 k : ℚ) : ℚ_[7]) = -log7 ((rW_rat .P5 k : ℚ) : ℚ_[7]) := by
  match k with
  | 0 =>
    have h := log7_rat_linear5 (-512 / (-32 / 9)) 2 (1 / 3) 1 1 (-1) 4 (-2) (-2) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [zpow_neg, zpow_one, Int.reduceNeg]; norm_num)
    simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] at h
    change -log7 (((-512 / (-32 / 9) : ℚ) : ℚ_[7])) + 4 * log7 ((2 : ℚ) : ℚ_[7]) -
      2 * log7 (((1 / 3 : ℚ) : ℚ_[7])) - 2 * log7 ((1 : ℚ) : ℚ_[7]) = -log7 ((1 : ℚ) : ℚ_[7])
    linear_combination h
  | 1 =>
    have h := log7_rat_linear5 (-512 / (3 / 4)) 4 1 (1 / 2) (-2 / 3) (-1) 4 (-2) (-2) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [zpow_neg, zpow_one, Int.reduceNeg]; norm_num)
    simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] at h
    change -log7 (((-512 / (3 / 4) : ℚ) : ℚ_[7])) + 4 * log7 ((4 : ℚ) : ℚ_[7]) -
      2 * log7 ((1 : ℚ) : ℚ_[7]) - 2 * log7 (((1 / 2 : ℚ) : ℚ_[7])) = -log7 (((-2 / 3 : ℚ) : ℚ_[7]))
    linear_combination h
  | 2 =>
    have h := log7_rat_linear5 (-512 / (81 / 4)) (4 / 3) 1 (1 / 2) (-2) (-1) 4 (-2) (-2) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [zpow_neg, zpow_one, Int.reduceNeg]; norm_num)
    simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] at h
    change -log7 (((-512 / (81 / 4) : ℚ) : ℚ_[7])) + 4 * log7 (((4 / 3 : ℚ) : ℚ_[7])) -
      2 * log7 ((1 : ℚ) : ℚ_[7]) - 2 * log7 (((1 / 2 : ℚ) : ℚ_[7])) = -log7 (((-2 : ℚ) : ℚ_[7]))
    linear_combination h

private lemma hlog_P3_rat (k : Fin 3) :
    -log7 (((24 / (![8, -3, -3 / 2] : Fin 3 → ℚ) k : ℚ) : ℚ_[7])) +
    log7 ((rW_rat .P4 k : ℚ) : ℚ_[7]) + log7 ((rW_rat .P5 k : ℚ) : ℚ_[7]) -
    log7 ((rW_rat .P2 k : ℚ) : ℚ_[7]) = -log7 ((rW_rat .P3 k : ℚ) : ℚ_[7]) := by
  match k with
  | 0 =>
    have h := log7_rat_linear5 (24 / 8) 2 1 1 (3 / 2) (-1) 1 1 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [zpow_neg, zpow_one]; norm_num)
    simp only [Int.cast_neg, Int.cast_one] at h
    change -log7 (((24 / 8 : ℚ) : ℚ_[7])) + log7 ((2 : ℚ) : ℚ_[7]) +
      log7 ((1 : ℚ) : ℚ_[7]) - log7 ((1 : ℚ) : ℚ_[7]) = -log7 (((3 / 2 : ℚ) : ℚ_[7]))
    linear_combination h
  | 1 =>
    have h := log7_rat_linear5 (24 / (-3)) 4 (-2 / 3) (1 / 2) (3 / 2) (-1) 1 1 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [zpow_neg, zpow_one]; norm_num)
    simp only [Int.cast_neg, Int.cast_one] at h
    change -log7 (((24 / (-3) : ℚ) : ℚ_[7])) + log7 ((4 : ℚ) : ℚ_[7]) +
      log7 (((-2 / 3 : ℚ) : ℚ_[7])) - log7 (((1 / 2 : ℚ) : ℚ_[7])) = -log7 (((3 / 2 : ℚ) : ℚ_[7]))
    linear_combination h
  | 2 =>
    have h := log7_rat_linear5 (24 / (-3 / 2)) (4 / 3) (-2) (1 / 2) 3 (-1) 1 1 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [zpow_neg, zpow_one]; norm_num)
    simp only [Int.cast_neg, Int.cast_one] at h
    change -log7 (((24 / (-3 / 2) : ℚ) : ℚ_[7])) + log7 (((4 / 3 : ℚ) : ℚ_[7])) +
      log7 (((-2 : ℚ) : ℚ_[7])) - log7 (((1 / 2 : ℚ) : ℚ_[7])) = -log7 ((3 : ℚ) : ℚ_[7])
    linear_combination h

private lemma hlog_P6_rat (k : Fin 3) :
    -log7 (((-27 / (![2 / 3, -8, -8] : Fin 3 → ℚ) k : ℚ) : ℚ_[7])) +
    log7 ((rW_rat .P3 k : ℚ) : ℚ_[7]) + log7 ((rW_rat .P2 k : ℚ) : ℚ_[7]) -
    log7 ((rW_rat .P1 k : ℚ) : ℚ_[7]) = -log7 ((rW_rat .P6 k : ℚ) : ℚ_[7]) := by
  match k with
  | 0 =>
    have h := log7_rat_linear5 (-27 / (2 / 3)) (3 / 2) 1 (1 / 3) (-9) (-1) 1 1 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [zpow_neg, zpow_one]; norm_num)
    simp only [Int.cast_neg, Int.cast_one] at h
    change -log7 (((-27 / (2 / 3) : ℚ) : ℚ_[7])) + log7 (((3 / 2 : ℚ) : ℚ_[7])) +
      log7 ((1 : ℚ) : ℚ_[7]) - log7 (((1 / 3 : ℚ) : ℚ_[7])) = -log7 (((-9 : ℚ) : ℚ_[7]))
    linear_combination h
  | 1 =>
    have h := log7_rat_linear5 (-27 / (-8)) (3 / 2) (1 / 2) 1 (9 / 2) (-1) 1 1 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [zpow_neg, zpow_one]; norm_num)
    simp only [Int.cast_neg, Int.cast_one] at h
    change -log7 (((-27 / (-8) : ℚ) : ℚ_[7])) + log7 (((3 / 2 : ℚ) : ℚ_[7])) +
      log7 (((1 / 2 : ℚ) : ℚ_[7])) - log7 ((1 : ℚ) : ℚ_[7]) = -log7 (((9 / 2 : ℚ) : ℚ_[7]))
    linear_combination h
  | 2 =>
    have h := log7_rat_linear5 (-27 / (-8)) 3 (1 / 2) 1 (9 / 4) (-1) 1 1 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [zpow_neg, zpow_one]; norm_num)
    simp only [Int.cast_neg, Int.cast_one] at h
    change -log7 (((-27 / (-8) : ℚ) : ℚ_[7])) + log7 ((3 : ℚ) : ℚ_[7]) +
      log7 (((1 / 2 : ℚ) : ℚ_[7])) - log7 ((1 : ℚ) : ℚ_[7]) = -log7 (((9 / 4 : ℚ) : ℚ_[7]))
    linear_combination h

private lemma neg_h7LocQ7_base_WBasis_P124 (i k : Fin 3) :
    -h7LocQ7 (baseDiv0Q7 (basisDisk i)) (WBasisQ7 k) - hGlob (mwBasis i) (mwBasis k) =
      -log7 ((rW_rat (basisDisk i) k : ℚ) : ℚ_[7]) := by
  let bQ : Stage2.Div0 ℚ := ⟨Finsupp.single (ptPlace (goldBasePt ℚ i.succ)) 1 - Finsupp.single (ptPlace (P0_pt ℚ)) 1, by
    change degDiv _ = 0; simp [degDiv_single, placeDeg_ptPlace]⟩
  have hsm : SmoothAt13 bQ.1 := fun hmem => by
    rcases Finset.mem_union.mp (redPts13_sub_subset _ _ hmem) with h1 | h2
    · exact smoothAt13_ratPt (goldBasePt ℚ i.succ) h1
    · exact smoothAt13_ratPt (P0_pt ℚ) h2
  have hdisj : Disjoint bQ.1.support (WBasisQ k).1.support := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have h1 : v = ptPlace (goldBasePt ℚ i.succ) ∨ v = ptPlace (goldBasePt ℚ 0) := by
      by_contra hnot; push Not at hnot; rw [Finsupp.mem_support_iff] at hv1
      have hne1 : v ≠ ptPlace (goldBasePt ℚ i.succ) := hnot.1
      have hne2 : v ≠ ptPlace (P0_pt ℚ) := hnot.2
      apply hv1; change ((Finsupp.single (ptPlace (goldBasePt ℚ i.succ)) (1 : ℤ) - Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ)) : Stage2.Div ℚ) v = 0
      rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2, sub_self]
    rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with h2 | h2
    · rcases h1 with rfl | rfl
      · exact not_mem_RLineQ_goldBasePt 0 i.succ h2
      · exact not_mem_RLineQ_goldBasePt 0 0 h2
    · rcases h1 with rfl | rfl
      · exact not_mem_RLineQ_goldBasePt k.succ i.succ h2
      · exact not_mem_RLineQ_goldBasePt k.succ 0 h2
  have hglob := hGlob_eq_decomp hsm hdisj
  have hmkL : mkPic0 bQ.1 bQ.2 = mwBasis i := by
    fin_cases i <;> simp only [bQ, goldBasePt, mwBasis, D1_pic0, D2_pic0, D4_pic0, jEmb, ptPlace_P0] <;> rfl
  have hmkR : mkPic0 (WBasisQ k).1 (WBasisQ k).2 = mwBasis k := by
    let bQk : Stage2.Div0 ℚ := ⟨Finsupp.single (ptPlace (goldBasePt ℚ k.succ)) 1 - Finsupp.single (ptPlace (P0_pt ℚ)) 1, by
      change degDiv _ = 0; simp [degDiv_single, placeDeg_ptPlace]⟩
    have hW : (WBasisQ k).1 - bQk.1 = divFuncRaw (uGoldRatioF ℚ k) := by
      have hdiv : divFuncRaw (uGoldRatioF ℚ k) =
          divHom 1 (goldLine 0) (goldLine_ne_zero 0) - divHom 1 (goldLine k.succ) (goldLine_ne_zero k.succ) := by
        ext v; simp only [uGoldRatioF, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
      change (RLineF ℚ 0 - RLineF ℚ k.succ) - _ = _; rw [RLineF, RLineF, hdiv]; dsimp only [bQk, goldBasePt]; abel
    rw [(mkPic0_eq_iff (WBasisQ k).2 bQk.2).mpr ⟨uGoldRatioF ℚ k, hW.symm⟩]
    fin_cases k <;> simp only [bQk, goldBasePt, mwBasis, D1_pic0, D2_pic0, D4_pic0, jEmb, ptPlace_P0] <;> rfl
  have hmapL : mapDiv0Q7 bQ = baseDiv0Q7 (basisDisk i) := by
    apply Subtype.ext
    change mapDiv (algebraMap ℚ ℚ_[7]) _ = _
    rw [map_sub, mapDiv_ptPlace, mapDiv_ptPlace,
      show mapPt (algebraMap ℚ ℚ_[7]) (P0_pt ℚ) = P0_pt ℚ_[7] from mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩,
      ptPlace_P0]
    congr 3; match i with
    | 0 => change mapPt (algebraMap ℚ ℚ_[7]) (P1_pt ℚ) = diskParamPt .P1 0; rw [diskParamPt_rat_eq .P1]; exact mapPt_P1 _
    | 1 => change mapPt (algebraMap ℚ ℚ_[7]) (P2_pt ℚ) = diskParamPt .P2 0; rw [diskParamPt_rat_eq .P2]; exact mapPt_P2 _
    | 2 => change mapPt (algebraMap ℚ ℚ_[7]) (P4_pt ℚ) = diskParamPt .P4 0; rw [diskParamPt_rat_eq .P4]; exact mapPt_P4 _
  have h7_eq : h7Loc bQ (WBasisQ k) = h7LocQ7 (baseDiv0Q7 (basisDisk i)) (WBasisQ7 k) := by
    change h7LocQ7 (mapDiv0Q7 bQ) (mapDiv0Q7 (WBasisQ k)) = _
    rw [hmapL, mapDiv0Q7_WBasisQ]
  have haw : hAwaySum bQ (WBasisQ k) = log7 ((rW_rat (basisDisk i) k : ℚ) : ℚ_[7]) := by
    have ha : hAwaySum bQ (WBasisQ k) =
        (inter2_W i k : ℤ_[7]) * log7 (2 : ℚ_[7]) + (inter3_W i k : ℤ_[7]) * log7 (3 : ℚ_[7]) :=
      hAwaySum_basis_WBasis i k
    rw [ha]
    have hlin := log7_rat_linear ![2, 3, rW_rat (basisDisk i) k] ![inter2_W i k, inter3_W i k, -1]
      (fun j => by fin_cases i <;> fin_cases k <;> fin_cases j <;> norm_num [rW_rat, basisDisk])
      (Or.inl (by fin_cases i <;> fin_cases k <;> norm_num [inter2_W, inter3_W, basisDisk, rW_rat, Fin.prod_univ_three]))
    rw [Fin.sum_univ_three] at hlin
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Rat.cast_ofNat, Int.cast_neg, Int.cast_one] at hlin
    linear_combination hlin
  rw [hmkL, hmkR, h7_eq, haw] at hglob
  linear_combination -hglob

private lemma neg_h7LocQ7_base_WBasis_P5 (k : Fin 3) :
    -h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 k) - hGlob (rat_pt_jEmbQ .P5) (mwBasis k) =
      -log7 ((rW_rat .P5 k : ℚ) : ℚ_[7]) := by
  have hP1 : -h7LocQ7 (baseDiv0Q7 .P1) (WBasisQ7 k) - hGlob (mwBasis 0) (mwBasis k) =
      -log7 ((rW_rat .P1 k : ℚ) : ℚ_[7]) := neg_h7LocQ7_base_WBasis_P124 0 k
  have hP2 : -h7LocQ7 (baseDiv0Q7 .P2) (WBasisQ7 k) - hGlob (mwBasis 1) (mwBasis k) =
      -log7 ((rW_rat .P2 k : ℚ) : ℚ_[7]) := neg_h7LocQ7_base_WBasis_P124 1 k
  have hP4 : -h7LocQ7 (baseDiv0Q7 .P4) (WBasisQ7 k) - hGlob (mwBasis 2) (mwBasis k) =
      -log7 ((rW_rat .P4 k : ℚ) : ℚ_[7]) := neg_h7LocQ7_base_WBasis_P124 2 k
  have hd := fun D => disjoint_baseDiv0Q7_WBasisQ7 D k
  have hda : ∀ {A B : Div0 ℚ_[7]}, Disjoint A.1.support (WBasisQ7 k).1.support →
      Disjoint B.1.support (WBasisQ7 k).1.support → Disjoint (A + B).1.support (WBasisQ7 k).1.support :=
    fun hA hB => Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr ⟨hA, hB⟩)
  have hds : ∀ {A B : Div0 ℚ_[7]}, Disjoint A.1.support (WBasisQ7 k).1.support →
      Disjoint B.1.support (WBasisQ7 k).1.support → Disjoint (A - B).1.support (WBasisQ7 k).1.support :=
    fun hA hB => Disjoint.mono_left Finsupp.support_sub (Finset.disjoint_union_left.mpr ⟨hA, hB⟩)
  let A5 : Stage2.V 2 ℚ := Stage2.monToV 2 0 2 0 - Stage2.monToV 2 1 0 1
  let B5 : Stage2.V 2 ℚ := Stage2.monToV 2 0 0 2
  have hA5_ne : Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) A5 ≠ 0 := fun h0 => by
    have hm : Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) A5 =
        Stage2.monToV 2 0 2 0 + (-Stage2.monToV 2 1 0 1) := by
      ext m; simp [A5, Stage2.mapV, Stage2.monToV, sub_eq_add_neg]
    have h : Stage2.evalV 2 (Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) A5) 1 0 1 = -1 := by
      rw [hm, Stage2.evalV_add,
        show Stage2.evalV 2 (-Stage2.monToV 2 1 0 1) (1 : ℚ_[7]) 0 1 = -Stage2.evalV 2 (Stage2.monToV 2 1 0 1) 1 0 1 by simp [Stage2.evalV],
        Stage2.evalV_monToV (by decide) 1 0 1 (by unfold qfPoly; ring),
        Stage2.evalV_monToV (by decide) 1 0 1 (by unfold qfPoly; ring)]; ring
    rw [h0, Stage2.evalV_zero] at h; norm_num at h
  have hB5_ne : Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) B5 ≠ 0 := fun h0 => by
    have h := Stage2.evalV_monToV (R := ℚ_[7]) (by decide : 0 + 0 + 2 = 2) 1 0 1 (by unfold qfPoly; ring)
    rw [show Stage2.monToV 2 0 0 2 = Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) B5 by simp [B5, Stage2.mapV_monToV],
      h0, Stage2.evalV_zero] at h; norm_num at h
  obtain ⟨hdisj5, hev5⟩ := evalDiv_WBasisQ7_of_Q A5 B5 k (-512)
    ((![-32 / 9, 3 / 4, 81 / 4] : Fin 3 → ℚ) k) (by norm_num) (by fin_cases k <;> norm_num)
    (det_gold_Q_u5 0).1 (det_gold_Q_u5 0).2
    (by simpa using (det_gold_Q_u5 k.succ).1) (det_gold_Q_u5 k.succ).2 hA5_ne hB5_ne
  let u5 := Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) A5) hA5_ne /
            Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) B5) hB5_ne
  have hP0_map : mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.Place.inf .P0) 1 := by
    rw [mapDiv_ptPlace, show mapPt (algebraMap ℚ ℚ_[7]) (P0_pt ℚ) = P0_pt ℚ_[7] from
      mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩, ptPlace_P0]
  have h4m : mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace (P4_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (ptPlace (diskParamPt .P4 0)) 1 := by
    rw [mapDiv_ptPlace, diskParamPt_rat_eq .P4, mapPt_P4]
  have h5m : mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace (P5_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (ptPlace (diskParamPt .P5 0)) 1 := by
    rw [mapDiv_ptPlace, diskParamPt_rat_eq .P5, mapPt_P5]
  have hsum5 : divFunc u5 =
      baseDiv0Q7 .P5 + ((baseDiv0Q7 .P4 + baseDiv0Q7 .P4) + (baseDiv0Q7 .P4 + baseDiv0Q7 .P4)) -
      (baseDiv0Q7 .P1 + baseDiv0Q7 .P1) - (baseDiv0Q7 .P2 + baseDiv0Q7 .P2) := by
    apply Subtype.ext; change divFuncRaw u5 = _
    have hB1 : Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) B5) hB5_ne = 1 := by
      ext; rw [toFuncFieldUnit, Units.val_mk0, Units.val_one,
        show Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) B5 = Stage2.monToV 2 0 0 2 by simp [B5, Stage2.mapV_monToV],
        toFuncField_eq_evalV, mapV_monToV, evalV_monToV (by decide : 0 + 0 + 2 = 2) _ _ _ (qfPoly_affXK_affYK ℚ_[7])]; ring
    have hA_eq : A5 = certConicY2mXZ_V2 := rfl
    have hC_ne : certConicY2mXZ_V2 ≠ 0 := fun h0 => hA5_ne (by rw [hA_eq, h0]; ext m; simp [mapV])
    have h1 : divFuncRaw u5 = divHom 2 (mapV 2 (algebraMap ℚ ℚ_[7]) certConicY2mXZ_V2) hA5_ne - (2 : ℕ) • H_Z ℚ_[7] := by
      have hu1 : u5 = toFuncFieldUnit 2 (mapV 2 (algebraMap ℚ ℚ_[7]) certConicY2mXZ_V2) hA5_ne := by
        ext; simp [u5, hB1, hA_eq]
      rw [hu1]; ext v; simp only [divHom, Finsupp.sub_apply, Finsupp.add_apply]; ring
    rw [h1, ← mapDiv_divHom (algebraMap ℚ ℚ_[7]) _ hC_ne, divHom_certConicY2mXZ, map_add, map_add,
      map_zsmul, map_zsmul, hP0_map, h4m, h5m]
    have hHZ : H_Z ℚ_[7] = (2 : ℤ) • Finsupp.single (Stage2.Place.inf .P0) 1 +
        Finsupp.single (ptPlace (diskParamPt .P1 0)) 1 + Finsupp.single (ptPlace (diskParamPt .P2 0)) 1 := by
      rw [H_Z, ← ptPlace_diskParamPt_inf .P1, ← ptPlace_diskParamPt_inf .P2]; rfl
    rw [hHZ]; ext v; simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, baseDiv0Q7, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]; ring
  have hh5 := congrArg (fun D => h7LocQ7 D (WBasisQ7 k)) hsum5
  rw [h7LocQ7_divFunc u5 (WBasisQ7 k) hdisj5, hev5,
    h7LocQ7_sub_left (hds (hda (hd .P5) (hda (hda (hd .P4) (hd .P4)) (hda (hd .P4) (hd .P4)))) (hda (hd .P1) (hd .P1))) (hda (hd .P2) (hd .P2)),
    h7LocQ7_sub_left (hda (hd .P5) (hda (hda (hd .P4) (hd .P4)) (hda (hd .P4) (hd .P4)))) (hda (hd .P1) (hd .P1)),
    h7LocQ7_add_left (hd .P5) (hda (hda (hd .P4) (hd .P4)) (hda (hd .P4) (hd .P4))),
    h7LocQ7_add_left (hda (hd .P4) (hd .P4)) (hda (hd .P4) (hd .P4)),
    h7LocQ7_add_left (hd .P4) (hd .P4), h7LocQ7_add_left (hd .P1) (hd .P1), h7LocQ7_add_left (hd .P2) (hd .P2)] at hh5
  have hg5 : hGlob (rat_pt_jEmbQ .P5) (mwBasis k) =
      2 * hGlob (mwBasis 0) (mwBasis k) + 2 * hGlob (mwBasis 1) (mwBasis k) - 4 * hGlob (mwBasis 2) (mwBasis k) := by
    change hGlob (D5_pic0 ℚ) (mwBasis k) = _
    rw [D5_pic0_eq, map_sub, map_add, map_zsmul, map_zsmul, map_zsmul]
    simp [mwBasis, zsmul_eq_mul]
  linear_combination hh5 - 4 * hP4 + 2 * hP1 + 2 * hP2 - hg5 + hlog_P5_rat k

private lemma neg_h7LocQ7_base_WBasis_P3 (k : Fin 3) :
    -h7LocQ7 (baseDiv0Q7 .P3) (WBasisQ7 k) - hGlob (rat_pt_jEmbQ .P3) (mwBasis k) =
      -log7 ((rW_rat .P3 k : ℚ) : ℚ_[7]) := by
  have hP2 : -h7LocQ7 (baseDiv0Q7 .P2) (WBasisQ7 k) - hGlob (mwBasis 1) (mwBasis k) =
      -log7 ((rW_rat .P2 k : ℚ) : ℚ_[7]) := neg_h7LocQ7_base_WBasis_P124 1 k
  have hP4 : -h7LocQ7 (baseDiv0Q7 .P4) (WBasisQ7 k) - hGlob (mwBasis 2) (mwBasis k) =
      -log7 ((rW_rat .P4 k : ℚ) : ℚ_[7]) := neg_h7LocQ7_base_WBasis_P124 2 k
  have hP5 := neg_h7LocQ7_base_WBasis_P5 k
  have hd := fun D => disjoint_baseDiv0Q7_WBasisQ7 D k
  have hda : ∀ {A B : Div0 ℚ_[7]}, Disjoint A.1.support (WBasisQ7 k).1.support →
      Disjoint B.1.support (WBasisQ7 k).1.support → Disjoint (A + B).1.support (WBasisQ7 k).1.support :=
    fun hA hB => Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr ⟨hA, hB⟩)
  let A3 : Stage2.V 1 ℚ := Stage2.linFormV1 1 0 (-1)
  let B3 : Stage2.V 1 ℚ := Stage2.linFormV1 0 0 1
  have hA3_ne : Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) A3 ≠ 0 := fun h0 => by
    have h := Stage2.evalV_linFormV1 (1 : ℚ_[7]) 0 (-1) 1 0 0 (by unfold qfPoly; ring)
    rw [show Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1) = Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) A3 by
      simp [A3, mapV_linFormV1], h0, Stage2.evalV_zero] at h; norm_num at h
  have hB3_ne : Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) B3 ≠ 0 := fun h0 => by
    have h := Stage2.evalV_linFormV1 (0 : ℚ_[7]) 0 1 1 0 1 (by unfold qfPoly; ring)
    rw [show Stage2.linFormV1 (0 : ℚ_[7]) 0 1 = Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) B3 by
      simp [B3, mapV_linFormV1], h0, Stage2.evalV_zero] at h; norm_num at h
  have hdet3 : ∀ l : Fin 4,
      (quotMulMat (goldCubicP ℚ l) (evalVd_quot (goldCubicP ℚ l) A3 (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ))).det =
        (![24, 8, -3, -3 / 2] : Fin 4 → ℚ) l ∧
      (quotMulMat (goldCubicP ℚ l) (evalVd_quot (goldCubicP ℚ l) B3 (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ))).det = 1 := fun l => by
    rw [det_gold_Q_lin, det_gold_Q_lin]
    constructor <;> (fin_cases l <;>
      (simp only [Matrix.det_fin_three, quotMulMat, Matrix.of_apply, goldCubicP, goldCubicX, goldCubicY,
        quotMul, quotMulWPow, quotMulW, quotOne, quotConst, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Fin.sum_univ_three]; norm_num))
  obtain ⟨hdisj3, hev3⟩ := evalDiv_WBasisQ7_of_Q A3 B3 k 24
    ((![8, -3, -3 / 2] : Fin 3 → ℚ) k) (by norm_num) (by fin_cases k <;> norm_num)
    (hdet3 0).1 (hdet3 0).2 (by simpa using (hdet3 k.succ).1) (hdet3 k.succ).2 hA3_ne hB3_ne
  let u3 := Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) A3) hA3_ne /
            Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) B3) hB3_ne
  have hP0_map : mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.Place.inf .P0) 1 := by
    rw [mapDiv_ptPlace, show mapPt (algebraMap ℚ ℚ_[7]) (P0_pt ℚ) = P0_pt ℚ_[7] from
      mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩, ptPlace_P0]
  have hHZ_map : mapDiv (algebraMap ℚ ℚ_[7]) (H_Z ℚ) = (2 : ℤ) • Finsupp.single (Stage2.Place.inf .P0) 1 +
      Finsupp.single (ptPlace (diskParamPt .P1 0)) 1 + Finsupp.single (ptPlace (diskParamPt .P2 0)) 1 := by
    rw [H_Z, ← ptPlace_P0, ← ptPlace_P1, ← ptPlace_P2]
    simp only [map_add, map_nsmul, hP0_map, mapDiv_ptPlace, diskParamPt_rat_eq .P1, diskParamPt_rat_eq .P2,
      mapPt_P1, mapPt_P2]; ext v; simp
  have hsum3 : divFunc u3 = baseDiv0Q7 .P3 + baseDiv0Q7 .P4 + baseDiv0Q7 .P5 - baseDiv0Q7 .P2 := by
    apply Subtype.ext; change divFuncRaw u3 = _
    have hA_eq : A3 = certLineXmZ_V1 := by
      ext m; simp only [A3, certLineXmZ_V1, linFormV1, monToV, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Stage2.redMonCoeff_of_reduced (by decide : ¬(3 ≤ 1 ∧ 1 ≤ 0)),
        Stage2.redMonCoeff_of_reduced (by decide : ¬(3 ≤ 0 ∧ 1 ≤ 0)),
        Stage2.redMonCoeff_of_reduced (by decide : ¬(3 ≤ 0 ∧ 1 ≤ 1))]
    have hB_eq : B3 = certLineZ_V1 := by
      ext m; simp only [B3, certLineZ_V1, linFormV1, monToV, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Stage2.redMonCoeff_of_reduced (by decide : ¬(3 ≤ 1 ∧ 1 ≤ 0)),
        Stage2.redMonCoeff_of_reduced (by decide : ¬(3 ≤ 0 ∧ 1 ≤ 0)),
        Stage2.redMonCoeff_of_reduced (by decide : ¬(3 ≤ 0 ∧ 1 ≤ 1))]
    have hL1_ne : certLineXmZ_V1 ≠ 0 := fun h0 => hA3_ne (by rw [hA_eq, h0]; ext m; simp [mapV])
    have hLZ_ne : certLineZ_V1 ≠ 0 := fun h0 => hB3_ne (by rw [hB_eq, h0]; ext m; simp [mapV])
    have h1 : divFuncRaw u3 = divHom 1 (mapV 1 (algebraMap ℚ ℚ_[7]) certLineXmZ_V1) (hA_eq ▸ hA3_ne) -
        divHom 1 (mapV 1 (algebraMap ℚ ℚ_[7]) certLineZ_V1) (hB_eq ▸ hB3_ne) := by
      have hcongr : ∀ {x1 x2 : V 1 ℚ_[7]} (h : x1 = x2) (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0),
          divHom 1 x1 hx1 = divHom 1 x2 hx2 := by rintro _ _ rfl _ _; rfl
      have hu : divFuncRaw u3 = divHom 1 (mapV 1 (algebraMap ℚ ℚ_[7]) A3) hA3_ne -
          divHom 1 (mapV 1 (algebraMap ℚ ℚ_[7]) B3) hB3_ne := by
        ext v; simp only [u3, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
      rw [hu, hcongr (by rw [hA_eq]) hA3_ne (hA_eq ▸ hA3_ne), hcongr (by rw [hB_eq]) hB3_ne (hB_eq ▸ hB3_ne)]
    rw [h1, ← mapDiv_divHom (algebraMap ℚ ℚ_[7]) _ hL1_ne, ← mapDiv_divHom (algebraMap ℚ ℚ_[7]) _ hLZ_ne,
      divHom_certLineXmZ, divHom_certLineZ]
    have h1m : mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace (P1_pt ℚ)) (1 : ℤ)) =
        Finsupp.single (ptPlace (diskParamPt .P1 0)) 1 := by rw [mapDiv_ptPlace, diskParamPt_rat_eq .P1, mapPt_P1]
    have h3m : mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace (P3_pt ℚ)) (1 : ℤ)) =
        Finsupp.single (ptPlace (diskParamPt .P3 0)) 1 := by rw [mapDiv_ptPlace, diskParamPt_rat_eq .P3, mapPt_P3]
    have h4m : mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace (P4_pt ℚ)) (1 : ℤ)) =
        Finsupp.single (ptPlace (diskParamPt .P4 0)) 1 := by rw [mapDiv_ptPlace, diskParamPt_rat_eq .P4, mapPt_P4]
    have h5m : mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace (P5_pt ℚ)) (1 : ℤ)) =
        Finsupp.single (ptPlace (diskParamPt .P5 0)) 1 := by rw [mapDiv_ptPlace, diskParamPt_rat_eq .P5, mapPt_P5]
    simp only [map_add, h1m, h3m, h4m, h5m, hHZ_map]
    ext v; simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, baseDiv0Q7, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.smul_apply, smul_eq_mul]; ring
  have hh3 := congrArg (fun D => h7LocQ7 D (WBasisQ7 k)) hsum3
  rw [h7LocQ7_divFunc u3 (WBasisQ7 k) hdisj3, hev3,
    h7LocQ7_sub_left (hda (hda (hd .P3) (hd .P4)) (hd .P5)) (hd .P2),
    h7LocQ7_add_left (hda (hd .P3) (hd .P4)) (hd .P5), h7LocQ7_add_left (hd .P3) (hd .P4)] at hh3
  have hg3 : hGlob (rat_pt_jEmbQ .P3) (mwBasis k) =
      hGlob (mwBasis 1) (mwBasis k) - hGlob (mwBasis 2) (mwBasis k) - hGlob (rat_pt_jEmbQ .P5) (mwBasis k) := by
    change hGlob (D3_pic0 ℚ) (mwBasis k) = hGlob (D2_pic0 ℚ) (mwBasis k) - hGlob (D4_pic0 ℚ) (mwBasis k) - hGlob (D5_pic0 ℚ) (mwBasis k)
    rw [D3_pic0_eq, D5_pic0_eq]; simp only [map_add, map_sub, map_zsmul, AddMonoidHom.add_apply,
      AddMonoidHom.sub_apply, AddMonoidHom.zsmul_apply, zsmul_eq_mul]; ring
  linear_combination hh3 - hP4 - hP5 + hP2 - hg3 + hlog_P3_rat k

private lemma neg_h7LocQ7_base_WBasis_P6 (k : Fin 3) :
    -h7LocQ7 (baseDiv0Q7 .P6) (WBasisQ7 k) - hGlob (rat_pt_jEmbQ .P6) (mwBasis k) =
      -log7 ((rW_rat .P6 k : ℚ) : ℚ_[7]) := by
  have hP1 : -h7LocQ7 (baseDiv0Q7 .P1) (WBasisQ7 k) - hGlob (mwBasis 0) (mwBasis k) =
      -log7 ((rW_rat .P1 k : ℚ) : ℚ_[7]) := neg_h7LocQ7_base_WBasis_P124 0 k
  have hP2 : -h7LocQ7 (baseDiv0Q7 .P2) (WBasisQ7 k) - hGlob (mwBasis 1) (mwBasis k) =
      -log7 ((rW_rat .P2 k : ℚ) : ℚ_[7]) := neg_h7LocQ7_base_WBasis_P124 1 k
  have hP3 := neg_h7LocQ7_base_WBasis_P3 k
  have hd := fun D => disjoint_baseDiv0Q7_WBasisQ7 D k
  have hda : ∀ {A B : Div0 ℚ_[7]}, Disjoint A.1.support (WBasisQ7 k).1.support →
      Disjoint B.1.support (WBasisQ7 k).1.support → Disjoint (A + B).1.support (WBasisQ7 k).1.support :=
    fun hA hB => Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr ⟨hA, hB⟩)
  let A6 : Stage2.V 1 ℚ := Stage2.linFormV1 1 (-1) (-1)
  let B6 : Stage2.V 1 ℚ := Stage2.linFormV1 0 0 1
  have hA6_ne : Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) A6 ≠ 0 := fun h0 => by
    have h := Stage2.evalV_linFormV1 (1 : ℚ_[7]) (-1) (-1) 1 0 0 (by unfold qfPoly; ring)
    rw [show Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1) = Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) A6 by
      simp [A6, mapV_linFormV1], h0, Stage2.evalV_zero] at h; norm_num at h
  have hB6_ne : Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) B6 ≠ 0 := fun h0 => by
    have h := Stage2.evalV_linFormV1 (0 : ℚ_[7]) 0 1 1 0 1 (by unfold qfPoly; ring)
    rw [show Stage2.linFormV1 (0 : ℚ_[7]) 0 1 = Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) B6 by
      simp [B6, mapV_linFormV1], h0, Stage2.evalV_zero] at h; norm_num at h
  have hdet6 : ∀ l : Fin 4,
      (quotMulMat (goldCubicP ℚ l) (evalVd_quot (goldCubicP ℚ l) A6 (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ))).det =
        (![-27, 2 / 3, -8, -8] : Fin 4 → ℚ) l ∧
      (quotMulMat (goldCubicP ℚ l) (evalVd_quot (goldCubicP ℚ l) B6 (goldCubicX ℚ l) (goldCubicY ℚ l) (quotOne : Fin 3 → ℚ))).det = 1 := fun l => by
    rw [det_gold_Q_lin, det_gold_Q_lin]
    constructor <;> (fin_cases l <;>
      (simp only [Matrix.det_fin_three, quotMulMat, Matrix.of_apply, goldCubicP, goldCubicX, goldCubicY,
        quotMul, quotMulWPow, quotMulW, quotOne, quotConst, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Fin.sum_univ_three]; norm_num))
  obtain ⟨hdisj6, hev6⟩ := evalDiv_WBasisQ7_of_Q A6 B6 k (-27)
    ((![2 / 3, -8, -8] : Fin 3 → ℚ) k) (by norm_num) (by fin_cases k <;> norm_num)
    (hdet6 0).1 (hdet6 0).2 (by simpa using (hdet6 k.succ).1) (hdet6 k.succ).2 hA6_ne hB6_ne
  let u6 := Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) A6) hA6_ne /
            Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) B6) hB6_ne
  have hP0_map : mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.Place.inf .P0) 1 := by
    rw [mapDiv_ptPlace, show mapPt (algebraMap ℚ ℚ_[7]) (P0_pt ℚ) = P0_pt ℚ_[7] from
      mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩, ptPlace_P0]
  have hHZ_map : mapDiv (algebraMap ℚ ℚ_[7]) (H_Z ℚ) = (2 : ℤ) • Finsupp.single (Stage2.Place.inf .P0) 1 +
      Finsupp.single (ptPlace (diskParamPt .P1 0)) 1 + Finsupp.single (ptPlace (diskParamPt .P2 0)) 1 := by
    rw [H_Z, ← ptPlace_P0, ← ptPlace_P1, ← ptPlace_P2]
    simp only [map_add, map_nsmul, hP0_map, mapDiv_ptPlace, diskParamPt_rat_eq .P1, diskParamPt_rat_eq .P2,
      mapPt_P1, mapPt_P2]; ext v; simp
  have hsum6 : divFunc u6 = baseDiv0Q7 .P6 + baseDiv0Q7 .P3 + baseDiv0Q7 .P2 - baseDiv0Q7 .P1 := by
    apply Subtype.ext; change divFuncRaw u6 = _
    have hA_eq : A6 = certLineXmYmZ_V1 := by
      ext m; simp only [A6, certLineXmYmZ_V1, linFormV1, monToV, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Stage2.redMonCoeff_of_reduced (by decide : ¬(3 ≤ 1 ∧ 1 ≤ 0)),
        Stage2.redMonCoeff_of_reduced (by decide : ¬(3 ≤ 0 ∧ 1 ≤ 0)),
        Stage2.redMonCoeff_of_reduced (by decide : ¬(3 ≤ 0 ∧ 1 ≤ 1))]
    have hB_eq : B6 = certLineZ_V1 := by
      ext m; simp only [B6, certLineZ_V1, linFormV1, monToV, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Stage2.redMonCoeff_of_reduced (by decide : ¬(3 ≤ 1 ∧ 1 ≤ 0)),
        Stage2.redMonCoeff_of_reduced (by decide : ¬(3 ≤ 0 ∧ 1 ≤ 0)),
        Stage2.redMonCoeff_of_reduced (by decide : ¬(3 ≤ 0 ∧ 1 ≤ 1))]
    have hL2_ne : certLineXmYmZ_V1 ≠ 0 := fun h0 => hA6_ne (by rw [hA_eq, h0]; ext m; simp [mapV])
    have hLZ_ne : certLineZ_V1 ≠ 0 := fun h0 => hB6_ne (by rw [hB_eq, h0]; ext m; simp [mapV])
    have h1 : divFuncRaw u6 = divHom 1 (mapV 1 (algebraMap ℚ ℚ_[7]) certLineXmYmZ_V1) (hA_eq ▸ hA6_ne) -
        divHom 1 (mapV 1 (algebraMap ℚ ℚ_[7]) certLineZ_V1) (hB_eq ▸ hB6_ne) := by
      have hcongr : ∀ {x1 x2 : V 1 ℚ_[7]} (h : x1 = x2) (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0),
          divHom 1 x1 hx1 = divHom 1 x2 hx2 := by rintro _ _ rfl _ _; rfl
      have hu : divFuncRaw u6 = divHom 1 (mapV 1 (algebraMap ℚ ℚ_[7]) A6) hA6_ne -
          divHom 1 (mapV 1 (algebraMap ℚ ℚ_[7]) B6) hB6_ne := by
        ext v; simp only [u6, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
      rw [hu, hcongr (by rw [hA_eq]) hA6_ne (hA_eq ▸ hA6_ne), hcongr (by rw [hB_eq]) hB6_ne (hB_eq ▸ hB6_ne)]
    rw [h1, ← mapDiv_divHom (algebraMap ℚ ℚ_[7]) _ hL2_ne, ← mapDiv_divHom (algebraMap ℚ ℚ_[7]) _ hLZ_ne,
      divHom_certLineXmYmZ, divHom_certLineZ]
    have h2m : mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace (P2_pt ℚ)) (1 : ℤ)) =
        Finsupp.single (ptPlace (diskParamPt .P2 0)) 1 := by rw [mapDiv_ptPlace, diskParamPt_rat_eq .P2, mapPt_P2]
    have h3m : mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace (P3_pt ℚ)) (1 : ℤ)) =
        Finsupp.single (ptPlace (diskParamPt .P3 0)) 1 := by rw [mapDiv_ptPlace, diskParamPt_rat_eq .P3, mapPt_P3]
    have h6m : mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace (P6_pt ℚ)) (1 : ℤ)) =
        Finsupp.single (ptPlace (diskParamPt .P6 0)) 1 := by rw [mapDiv_ptPlace, diskParamPt_rat_eq .P6, mapPt_P6]
    simp only [map_add, map_zsmul, h2m, h3m, h6m, hHZ_map]
    ext v; simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, baseDiv0Q7, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.smul_apply, smul_eq_mul]; ring
  have hh6 := congrArg (fun D => h7LocQ7 D (WBasisQ7 k)) hsum6
  rw [h7LocQ7_divFunc u6 (WBasisQ7 k) hdisj6, hev6,
    h7LocQ7_sub_left (hda (hda (hd .P6) (hd .P3)) (hd .P2)) (hd .P1),
    h7LocQ7_add_left (hda (hd .P6) (hd .P3)) (hd .P2), h7LocQ7_add_left (hd .P6) (hd .P3)] at hh6
  have hg6 : hGlob (rat_pt_jEmbQ .P6) (mwBasis k) =
      hGlob (mwBasis 0) (mwBasis k) - hGlob (rat_pt_jEmbQ .P3) (mwBasis k) - hGlob (mwBasis 1) (mwBasis k) := by
    change hGlob (D6_pic0 ℚ) (mwBasis k) = hGlob (D1_pic0 ℚ) (mwBasis k) - hGlob (D3_pic0 ℚ) (mwBasis k) - hGlob (D2_pic0 ℚ) (mwBasis k)
    rw [D6_pic0_eq, D3_pic0_eq]; simp only [map_add, map_sub, map_zsmul, AddMonoidHom.add_apply,
      AddMonoidHom.sub_apply, AddMonoidHom.zsmul_apply, zsmul_eq_mul]; ring
  linear_combination hh6 - hP3 - hP2 + hP1 - hg6 + hlog_P6_rat k

/-- **Exact Rational Base-Height Away Law**: for every rational disk `Q ∈ {P0..P6}` and `k : Fin 3`,
`-h7LocQ7 (baseDiv0Q7 Q) (WBasisQ7 k) - hGlob (rat_pt_jEmbQ Q) (mwBasis k) = -log7 (rW_rat Q k)`! -/
theorem neg_h7LocQ7_base_WBasis_sub_hGlob (Q : Disk11)
    (hQ : Q = .P0 ∨ Q = .P1 ∨ Q = .P2 ∨ Q = .P3 ∨ Q = .P4 ∨ Q = .P5 ∨ Q = .P6) (k : Fin 3) :
    -h7LocQ7 (baseDiv0Q7 Q) (WBasisQ7 k) - hGlob (rat_pt_jEmbQ Q) (mwBasis k) =
      -log7 ((rW_rat Q k : ℚ) : ℚ_[7]) := by
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hz : baseDiv0Q7 .P0 = 0 := Subtype.ext (by
      change Finsupp.single (ptPlace (diskParamPt .P0 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1 = 0
      rw [← ptPlace_diskParamPt_inf .P0]; exact sub_self _)
    have hr : rW_rat .P0 k = 1 := by fin_cases k <;> rfl
    rw [hz, h7LocQ7_zero_left, hr, Rat.cast_one, log7_one]; simp [rat_pt_jEmbQ]
  · exact neg_h7LocQ7_base_WBasis_P124 0 k
  · exact neg_h7LocQ7_base_WBasis_P124 1 k
  · exact neg_h7LocQ7_base_WBasis_P3 k
  · exact neg_h7LocQ7_base_WBasis_P124 2 k
  · exact neg_h7LocQ7_base_WBasis_P5 k
  · exact neg_h7LocQ7_base_WBasis_P6 k

/-- **Exact `ℤ_[7]` Cancellation of Base Height & Global Height on Occupied Disks**:
for any `Q ∈ {P0..P6}` and integer vector `n : Fin 3 → ℤ` with `∑ k, n k • mwBasis k = y`:
`-(∑ k, n k * h7LocQ7 (baseDiv0Q7 Q) (WBasisQ7 k)) - hGlob (rat_pt_jEmbQ Q) y = -log7 (∏ k, (rW_rat Q k) ^ (n k))`! -/
theorem neg_sum_h7LocQ7_base_WBasis_sub_hGlob (Q : Disk11)
    (hQ : Q = .P0 ∨ Q = .P1 ∨ Q = .P2 ∨ Q = .P3 ∨ Q = .P4 ∨ Q = .P5 ∨ Q = .P6)
    (n : Fin 3 → ℤ) (y : Stage2.Pic0 ℚ)
    (hy : y = ∑ k : Fin 3, n k • mwBasis k) :
    -(∑ k : Fin 3, (n k : ℤ_[7]) * h7LocQ7 (baseDiv0Q7 Q) (WBasisQ7 k)) - hGlob (rat_pt_jEmbQ Q) y =
      -log7 (((∏ k : Fin 3, (rW_rat Q k) ^ (n k) : ℚ) : ℚ_[7])) := by
  rw [hy, map_sum]
  have hlog_prod : log7 (((∏ k : Fin 3, (rW_rat Q k) ^ (n k) : ℚ) : ℚ_[7])) =
      ∑ k : Fin 3, (n k : ℤ_[7]) * log7 ((rW_rat Q k : ℚ) : ℚ_[7]) := by
    rw [Rat.cast_prod, Fin.prod_univ_three, Fin.sum_univ_three]
    have hnz : ∀ k : Fin 3, ((rW_rat Q k : ℚ) : ℚ_[7]) ≠ 0 := fun k => Rat.cast_ne_zero.mpr (rW_rat_ne_zero Q k)
    have hzp : ∀ k : Fin 3, ((rW_rat Q k ^ n k : ℚ) : ℚ_[7]) = ((rW_rat Q k : ℚ) : ℚ_[7]) ^ (n k) :=
      fun k => Rat.cast_zpow _ _
    simp only [hzp]
    rw [log7_mul (mul_ne_zero (zpow_ne_zero _ (hnz 0)) (zpow_ne_zero _ (hnz 1))) (zpow_ne_zero _ (hnz 2)),
      log7_mul (zpow_ne_zero _ (hnz 0)) (zpow_ne_zero _ (hnz 1)),
      log7_zpow (hnz 0), log7_zpow (hnz 1), log7_zpow (hnz 2)]
  rw [hlog_prod, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  have hk := neg_h7LocQ7_base_WBasis_sub_hGlob Q hQ k
  linear_combination (n k : ℤ_[7]) * hk

/-- **6-Line Riemann–Roch Principal-Divisor Lemma**:
if `D1, D2 ≥ 0` over `ℚ` satisfy `mkPic0 (D1 - D2) = 0`, `A, B ∈ V d ℚ` are nonzero with
`D1 ≤ divHom d A`, `D2 ≤ divHom d B`, and `homSpace d D1` is 1-dimensional (`span {A}`),
then `divFuncRaw (A / B) = D1 - D2` WITHOUT needing to factor or compute the residual divisor! -/
theorem divHomRatio_eq_of_mkPic0_eq_and_rank {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {d : ℕ} {D1 D2 : Stage2.Div F} (hD1 : 0 ≤ D1) (_hD2 : 0 ≤ D2)
    (hdeg : Stage2.degDiv (D1 - D2) = 0)
    (hpic : Stage2.mkPic0 (D1 - D2) hdeg = 0)
    {A B : Stage2.V d F} (hA : A ≠ 0) (hB : B ≠ 0)
    (_hA_le : D1 ≤ Stage2.divHom d A hA) (hB_le : D2 ≤ Stage2.divHom d B hB)
    (hdim1 : ∀ f : Stage2.V d F, f ∈ Stage2.homSpace d D1 → ∃ c : F, f = c • A) :
    Stage2.divFuncRaw (Stage2.toFuncFieldUnit d A hA / Stage2.toFuncFieldUnit d B hB) = D1 - D2 := by
  obtain ⟨g, hg⟩ := (Stage2.mkPic0_eq_zero_iff hdeg).mp hpic
  set h := g * Stage2.toFuncFieldUnit d B hB
  have hdiv_h : Stage2.divFuncRaw h + d • Stage2.H_Z F = D1 + (Stage2.divHom d B hB - D2) := by
    have h1 : Stage2.divFuncRaw h = Stage2.divFuncRaw g + Stage2.divFuncRaw (Stage2.toFuncFieldUnit d B hB) :=
      Stage2.divFuncRaw_mul g _
    rw [h1, hg]; change D1 - D2 + Stage2.divFuncRaw (Stage2.toFuncFieldUnit d B hB) + d • Stage2.H_Z F = _
    unfold Stage2.divHom; abel
  have hrr : h.val ∈ Stage2.rrSpace (d • Stage2.H_Z F) := by
    intro hne v
    have h1 := congrFun (congrArg DFunLike.coe hdiv_h) v
    simp only [Finsupp.add_apply, Stage2.divFuncRaw_apply, Finsupp.sub_apply] at h1
    have hnn1 : 0 ≤ D1 v := hD1 v
    have hnn2 : 0 ≤ Stage2.divHom d B hB v - D2 v := sub_nonneg.mpr (hB_le v)
    change -(d • Stage2.H_Z F) v ≤ Stage2.ordAt v (Units.mk0 h.val hne)
    rw [show Units.mk0 h.val hne = h by ext; rfl]; omega
  obtain ⟨A', hA'_eq⟩ := Stage2.toFuncField_surj_rrSpace d hrr
  have hA'_ne : A' ≠ 0 := fun h0 => h.ne_zero (by rw [← hA'_eq, h0, map_zero])
  have huA' : Stage2.toFuncFieldUnit d A' hA'_ne = h := by ext; exact hA'_eq
  have hdivA' : Stage2.divHom d A' hA'_ne = D1 + (Stage2.divHom d B hB - D2) := by
    unfold Stage2.divHom; rw [huA']; exact hdiv_h
  have hA'_mem : A' ∈ Stage2.homSpace d D1 := fun hne v => by
    rw [show Stage2.divHom d A' hne = Stage2.divHom d A' hA'_ne from rfl, hdivA', Finsupp.add_apply, Finsupp.sub_apply]
    have := hB_le v; omega
  obtain ⟨c, hc⟩ := hdim1 A' hA'_mem
  have hc_ne : c ≠ 0 := fun h0 => hA'_ne (by rw [hc, h0, zero_smul])
  have hdiv_eq : Stage2.divHom d A hA = Stage2.divHom d A' hA'_ne := by
    have hff : Stage2.toFuncField d A' = algebraMap F (Stage2.QfFuncField F) c * Stage2.toFuncField d A := by
      rw [hc, map_smul, Algebra.smul_def]
    have hc_ff : algebraMap F (Stage2.QfFuncField F) c ≠ 0 := fun h0 =>
      hc_ne ((algebraMap F (Stage2.QfFuncField F)).injective (h0.trans (map_zero _).symm))
    have hu_eq : Stage2.toFuncFieldUnit d A' hA'_ne =
        Units.mk0 (algebraMap F (Stage2.QfFuncField F) c) hc_ff * Stage2.toFuncFieldUnit d A hA := by
      ext; exact hff
    ext v; simp only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply, hu_eq, Stage2.ordAt_mul,
      Stage2.ordAt_const v hc_ne, zero_add]
  have hrat := Stage2.divHomRatio_val d A B hA hB
  change Stage2.divFuncRaw (Stage2.toFuncFieldUnit d A hA / Stage2.toFuncFieldUnit d B hB) = _ at hrat
  rw [hrat, hdiv_eq, hdivA']; abel

end BdmtvSplitCartan13.Stage4

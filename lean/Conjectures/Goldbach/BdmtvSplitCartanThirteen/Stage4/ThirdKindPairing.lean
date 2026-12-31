import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCerts

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Foundation 6c: Exact 7-Adic Third-Kind Differentials, Dual-Chart Pairing, and Reciprocity

Constructs the exact third-kind differential `ω^{(W)}_{R-P}` (`thirdKindData`) for any two points
`R = diskParam Q m₁`, `P = diskParam Q m₀` in a residue disk `Q` of `Q_f(ℤ_[7])`, defines the
dual-chart regular tiny 7-adic pairing `pairThirdKind` on ALL disjoint pairs of disks `Q₂ ≠ Q₁`,
and proves:
1. Symmetry/vanishing/divisibility of `thirdKindData` (`thirdKindData_self`, `thirdKindData_swap`,
   `seven_dvd_thirdKindData`).
2. Full cocycle laws in BOTH variables (`pairThirdKind_add_right`, `pairThirdKind_add_left`,
   `pairThirdKind_swap_right`, `pairThirdKind_swap_left`) via `cocycle_poly_identity_universal`.
3. Identification of `pairThirdKind` with the canonical symmetric double integral `doubleIntBidiff`
   of the bidifferential `B^{(W)}`, yielding **EXACT Reciprocity**:
   `pairThirdKind Q₁ hQ₁ m₁ m₀ Q₂ hne n₁ n₀ = pairThirdKind Q₂ hQ₂ n₁ n₀ Q₁ hne.symm m₁ m₀`.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology

/-! ## Section 0: Formal Power Series Derivatives, 7-Adic Analytic Identity, and `evalSer2PS` -/

/-- Formal derivative of a power series `f ∈ R[[T]]`. -/
noncomputable def derivPS {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f

theorem coeff_derivPS {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (derivPS f) = ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f :=
  PowerSeries.coeff_mk n _

theorem derivPS_C {R : Type*} [CommRing R] (c : R) : derivPS (PowerSeries.C c) = 0 := by
  apply PowerSeries.ext; intro n; rw [coeff_derivPS, PowerSeries.coeff_C]; simp

theorem derivPS_one {R : Type*} [CommRing R] : derivPS (1 : PowerSeries R) = 0 := by
  simpa using derivPS_C (1 : R)

theorem derivPS_X {R : Type*} [CommRing R] : derivPS (PowerSeries.X : PowerSeries R) = 1 := by
  apply PowerSeries.ext; intro n
  rw [coeff_derivPS, PowerSeries.coeff_X, PowerSeries.coeff_one]
  cases n <;> simp

theorem derivPS_add {R : Type*} [CommRing R] (f g : PowerSeries R) :
    derivPS (f + g) = derivPS f + derivPS g := by
  apply PowerSeries.ext; intro n
  simp only [coeff_derivPS, map_add, mul_add]

theorem derivPS_neg {R : Type*} [CommRing R] (f : PowerSeries R) :
    derivPS (-f) = -derivPS f := by
  apply PowerSeries.ext; intro n
  simp only [coeff_derivPS, map_neg, mul_neg]

theorem derivPS_sub {R : Type*} [CommRing R] (f g : PowerSeries R) :
    derivPS (f - g) = derivPS f - derivPS g := by
  rw [sub_eq_add_neg, derivPS_add, derivPS_neg, ← sub_eq_add_neg]

theorem derivPS_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    derivPS (f * g) = derivPS f * g + f * derivPS g := by
  apply PowerSeries.ext; intro n
  rw [coeff_derivPS, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (derivPS f) * PowerSeries.coeff j g),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j (derivPS g))]
  simp only [coeff_derivPS]
  rw [Finset.mul_sum]
  have hL :
      ∑ k ∈ Finset.range (n + 2), ((n + 1 : ℕ) : R) * (PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) =
      (∑ k ∈ Finset.range (n + 2), (k : R) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) +
      (∑ k ∈ Finset.range (n + 2), ((n + 1 - k : ℕ) : R) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnat : ((k : ℕ) : R) + ((n + 1 - k : ℕ) : R) = ((n + 1 : ℕ) : R) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hkle]
    linear_combination -(PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) * hnat
  have h1 :
      ∑ k ∈ Finset.range (n + 2), (k : R) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g =
      ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n - k) g := by
    rw [Finset.sum_range_succ']
    simp
  have h2 :
      ∑ k ∈ Finset.range (n + 2), ((n + 1 - k : ℕ) : R) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * (((n - k + 1 : ℕ) : R) * PowerSeries.coeff (n - k + 1) g) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - k = n - k + 1 := by omega
    rw [hsub]; ring
  rw [hL, h1, h2]

theorem derivPS_pow {R : Type*} [CommRing R] (f : PowerSeries R) (k : ℕ) :
    derivPS (f ^ k) = (k : PowerSeries R) * f ^ (k - 1) * derivPS f := by
  induction k with
  | zero => simp [derivPS_one]
  | succ m ih =>
    rw [pow_succ, derivPS_mul, ih]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      rw [pow_succ]
      ring

theorem derivPS_C_mul {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    derivPS (PowerSeries.C c * f) = PowerSeries.C c * derivPS f := by
  rw [derivPS_mul, derivPS_C, zero_mul, zero_add]

theorem derivPS_ofNat {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    derivPS (OfNat.ofNat n : PowerSeries R) = 0 := by
  rw [← map_ofNat PowerSeries.C n, derivPS_C]

theorem derivPS_ofNat_mul {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] (f : PowerSeries R) :
    derivPS (OfNat.ofNat n * f) = OfNat.ofNat n * derivPS f := by
  rw [derivPS_mul, derivPS_ofNat, zero_mul, zero_add]

/-- Chain rule for `qfPoly` in `PowerSeries R`. -/
theorem derivPS_qfPoly {R : Type*} [CommRing R] (X Y Z : PowerSeries R) :
    derivPS (qfPoly X Y Z) = qfDx X Y Z * derivPS X + qfDy X Y Z * derivPS Y + qfDz X Y Z * derivPS Z := by
  unfold qfPoly qfDx qfDy qfDz
  simp only [derivPS_add, derivPS_sub, derivPS_mul, derivPS_ofNat 2, derivPS_ofNat 3, derivPS_pow]
  ring

/-- Euler homogeneity identity `x*Q_x + y*Q_y + z*Q_z = 4*Q_f`. -/
theorem qfPoly_euler {R : Type*} [CommRing R] (x y z : R) :
    x * qfDx x y z + y * qfDy x y z + z * qfDz x y z = 4 * qfPoly x y z := by
  unfold qfPoly qfDx qfDy qfDz; ring

/-- Implicit differentiation identity on every `DiskSpec`. -/
theorem derivPS_implicitPS_eq (S : DiskSpec) :
    match S.chart with
    | .chartXParamY => qfDz S.xPS S.yPS S.zPS * derivPS S.implicitPS + qfDy S.xPS S.yPS S.zPS = 0
    | .chartXParamZ => qfDy S.xPS S.yPS S.zPS * derivPS S.implicitPS + qfDz S.xPS S.yPS S.zPS = 0
    | .chartYParamZ => qfDx S.xPS S.yPS S.zPS * derivPS S.implicitPS + qfDz S.xPS S.yPS S.zPS = 0 := by
  have h0 := congrArg derivPS S.qfPoly_PS
  rw [derivPS_qfPoly, show derivPS (0 : PowerSeries ℤ_[7]) = 0 by simpa using derivPS_C (0 : ℤ_[7])] at h0
  cases hc : S.chart <;>
    simp only [DiskSpec.xPS, DiskSpec.yPS, DiskSpec.zPS, DiskSpec.coordsFromW, hc,
      derivPS_one, derivPS_add, derivPS_C, derivPS_X, zero_add, mul_zero, mul_one, add_zero] at h0 ⊢
  · linear_combination h0
  · linear_combination h0
  · linear_combination h0

/-! ### 7-Adic Analytic Identity Lemma and Difference-Quotient Convergence -/

private lemma padic_norm_coe_nat_le_one (n : ℕ) : ‖(n : ℚ_[7])‖ ≤ 1 := by
  have h : (n : ℚ_[7]) = ((n : ℤ_[7]) : ℚ_[7]) := (PadicInt.coe_natCast n).symm
  rw [h, PadicInt.norm_coe]
  exact PadicInt.norm_le_one _

private lemma padic_norm_nat_succ_mul_seven_inv_pow_le_two (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ n ≤ 2 := by
  have h2pow : (n + 1 : ℝ) ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      push_cast at ih ⊢
      rw [pow_succ]; linarith
  have hle1 : ((2 : ℝ) / 7) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  calc ((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ n
      = (n + 1 : ℝ) * ((7 : ℝ)⁻¹) ^ n := by push_cast; rfl
    _ ≤ 2 ^ n * ((7 : ℝ)⁻¹) ^ n := mul_le_mul_of_nonneg_right h2pow (by positivity)
    _ = ((2 : ℝ) / 7) ^ n := by rw [← mul_pow]; ring_nf
    _ ≤ 1 := hle1
    _ ≤ 2 := by norm_num

private lemma pow_add_sub_linear_dvd_sq {R : Type*} [CommRing R] (m δ : R) (k : ℕ) :
    δ ^ 2 ∣ ((m + δ) ^ k - m ^ k - (k : R) * m ^ (k - 1) * δ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ r =>
      rcases ih with ⟨q, hq⟩
      refine ⟨(m + δ) * q + ((r + 1 : ℕ) : R) * m ^ r, ?_⟩
      have hpow : (m + δ) ^ (r + 2) = (m + δ) * (m + δ) ^ (r + 1) := pow_succ' _ _
      have hprev : (m + δ) ^ (r + 1) = m ^ (r + 1) + ((r + 1 : ℕ) : R) * m ^ r * δ + δ ^ 2 * q := by
        simp only [Nat.succ_sub_one] at hq
        linear_combination hq
      rw [hpow, hprev]
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      rw [pow_succ']
      ring

/-- Ultrametric `tsum` norm bound in `ℚ_[7]`. -/
theorem padic_norm_tsum_le_of_forall {f : ℕ → ℚ_[7]} {B : ℝ} (hB : 0 ≤ B)
    (hsum : Summable f) (hb : ∀ n, ‖f n‖ ≤ B) : ‖∑' n, f n‖ ≤ B := by
  have htend : Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop (nhds (∑' n, f n)) :=
    hsum.hasSum.tendsto_sum_nat
  have hle : ∀ N : ℕ, ‖∑ n ∈ Finset.range N, f n‖ ≤ B := fun N => by
    induction N with
    | zero => simpa using hB
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (hb k))
  exact le_of_tendsto htend.norm (Eventually.of_forall hle)

/-- **7-Adic Analytic Identity Lemma**: if a bounded power series `∑' k, c k * m^k` vanishes
  at EVERY `m : ℤ_[7]`, then EVERY coefficient `c k` is zero! -/
theorem padic_analytic_coeff_eq_zero {c : ℕ → ℚ_[7]} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ k, ‖c k‖ ≤ B)
    (hsum : ∀ m : ℤ_[7], Summable (fun k : ℕ => c k * (m : ℚ_[7]) ^ k))
    (hzero : ∀ m : ℤ_[7], ∑' k : ℕ, c k * (m : ℚ_[7]) ^ k = 0) :
    ∀ k : ℕ, c k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hnorm_le : ∀ N : ℕ, 1 ≤ N → ‖c k‖ ≤ B * ((7 : ℝ)⁻¹) ^ N := by
      intro N hN
      set m : ℤ_[7] := (7 : ℤ_[7]) ^ N
      have hm_coe : (m : ℚ_[7]) = (7 : ℚ_[7]) ^ N := by
        simp [m, PadicInt.coe_pow, padicInt_coe_ofNat 7]
      have h0 := hzero m
      have hsm := hsum m
      rw [← hsm.sum_add_tsum_nat_add (k + 1)] at h0
      have hhead : ∑ j ∈ Finset.range (k + 1), c j * (m : ℚ_[7]) ^ j = c k * (m : ℚ_[7]) ^ k := by
        rw [Finset.sum_range_succ]
        have hprev : ∑ j ∈ Finset.range k, c j * (m : ℚ_[7]) ^ j = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [ih j (Finset.mem_range.mp hj), zero_mul]
        rw [hprev, zero_add]
      rw [hhead, hm_coe] at h0
      have h7ne : ((7 : ℚ_[7]) ^ N) ^ k ≠ 0 := pow_ne_zero k (pow_ne_zero N (by norm_num))
      have htail_sum : Summable (fun i : ℕ => c (i + (k + 1)) * ((7 : ℚ_[7]) ^ N) ^ (i + 1)) := by
        have hs1 : Summable (fun i : ℕ => c (i + (k + 1)) * ((7 : ℚ_[7]) ^ N) ^ (i + (k + 1))) := by
          simpa [hm_coe] using (summable_nat_add_iff (k + 1)).mpr hsm
        have hmul := hs1.mul_right (((7 : ℚ_[7]) ^ N) ^ k)⁻¹
        refine hmul.congr fun i => ?_
        rw [mul_assoc, show ((7 : ℚ_[7]) ^ N) ^ (i + (k + 1)) = ((7 : ℚ_[7]) ^ N) ^ (i + 1) * ((7 : ℚ_[7]) ^ N) ^ k by
          rw [← pow_add]; congr 1; omega, mul_assoc, mul_inv_cancel₀ h7ne, mul_one]
      have hck : c k = -(∑' i : ℕ, c (i + (k + 1)) * ((7 : ℚ_[7]) ^ N) ^ (i + 1)) := by
        have hfac : ∑' i : ℕ, c (i + (k + 1)) * ((7 : ℚ_[7]) ^ N) ^ (i + (k + 1)) =
            (∑' i : ℕ, c (i + (k + 1)) * ((7 : ℚ_[7]) ^ N) ^ (i + 1)) * ((7 : ℚ_[7]) ^ N) ^ k := by
          rw [← tsum_mul_right]
          congr 1; ext i
          rw [mul_assoc, ← pow_add]; congr 2; omega
        rw [hfac] at h0
        have hmul0 : (c k + ∑' i : ℕ, c (i + (k + 1)) * ((7 : ℚ_[7]) ^ N) ^ (i + 1)) * ((7 : ℚ_[7]) ^ N) ^ k = 0 := by
          linear_combination h0
        have hadd0 := (mul_eq_zero.mp hmul0).resolve_right h7ne
        linear_combination hadd0
      rw [hck, norm_neg]
      refine padic_norm_tsum_le_of_forall (by positivity) htail_sum fun i => ?_
      rw [norm_mul, norm_pow, padic_norm_seven_pow, zpow_neg, zpow_natCast, ← inv_pow]
      have hpow_le : (((7 : ℝ)⁻¹) ^ N) ^ (i + 1) ≤ ((7 : ℝ)⁻¹) ^ N := by
        rw [pow_succ']
        calc ((7 : ℝ)⁻¹) ^ N * (((7 : ℝ)⁻¹) ^ N) ^ i
            ≤ ((7 : ℝ)⁻¹) ^ N * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by norm_num)))
                (by positivity)
          _ = ((7 : ℝ)⁻¹) ^ N := mul_one _
      exact mul_le_mul (hbound _) hpow_le (by positivity) hB
    have htend : Tendsto (fun N : ℕ => B * ((7 : ℝ)⁻¹) ^ N) atTop (nhds 0) := by
      simpa using (summable_geom_seven_inv.tendsto_atTop_zero.const_mul B)
    have hle0 : ‖c k‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend
        (eventually_atTop.mpr ⟨1, fun N hN => hnorm_le N hN⟩)
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-- Exact difference-quotient derivative of ANY analytic series `∑' k, c k * m^k` with
  `‖c k‖ ≤ B * (k + 1) * (7⁻¹)^k`. -/
theorem tendsto_analytic_diffQuot {c : ℕ → ℚ_[7]} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ k, ‖c k‖ ≤ B * ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k) (m : ℤ_[7]) :
    Summable (fun k : ℕ => c k * (m : ℚ_[7]) ^ k) ∧
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℚ_[7]) * c (k + 1) * (m : ℚ_[7]) ^ k) ∧
    Tendsto (fun h : ℕ =>
      ((∑' k : ℕ, c k * ((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ k) -
       (∑' k : ℕ, c k * (m : ℚ_[7]) ^ k)) / ((7 : ℚ_[7]) ^ h))
      atTop (nhds (∑' k : ℕ, ((k + 1 : ℕ) : ℚ_[7]) * c (k + 1) * (m : ℚ_[7]) ^ k)) := by
  have hsum_m : ∀ x : ℤ_[7], Summable (fun k : ℕ => c k * (x : ℚ_[7]) ^ k) := fun x => by
    have hmaj : Summable (fun k : ℕ => (7 * B) * (((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (k + 1))) :=
      summable_nat_mul_geom_seven_inv.mul_left (7 * B)
    refine Summable.of_norm_bounded hmaj fun k => ?_
    rw [norm_mul, norm_pow, PadicInt.norm_coe]
    calc ‖c k‖ * ‖x‖ ^ k
        ≤ (B * ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k) * 1 :=
          mul_le_mul (hbound k) (pow_le_one₀ (norm_nonneg x) (PadicInt.norm_le_one x))
            (by positivity) (by positivity)
      _ = (7 * B) * (((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (k + 1)) := by
          rw [pow_succ]; ring
  have hsum_d : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℚ_[7]) * c (k + 1) * (m : ℚ_[7]) ^ k) := by
    have hmaj : Summable (fun k : ℕ => (2 * B) * (((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (k + 1))) :=
      summable_nat_mul_geom_seven_inv.mul_left (2 * B)
    refine Summable.of_norm_bounded hmaj fun k => ?_
    rw [norm_mul, norm_mul, norm_pow, PadicInt.norm_coe]
    have hle2 : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc ‖((k + 1 : ℕ) : ℚ_[7])‖ * ‖c (k + 1)‖ * ‖m‖ ^ k
        ≤ 1 * (B * ((k + 2 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (k + 1)) * 1 :=
          mul_le_mul (mul_le_mul (padic_norm_coe_nat_le_one _) (hbound (k + 1)) (norm_nonneg _) (by norm_num))
            (pow_le_one₀ (norm_nonneg m) (PadicInt.norm_le_one m)) (by positivity) (by positivity)
      _ = B * ((k + 2 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (k + 1) := by ring
      _ ≤ B * (2 * ((k + 1 : ℕ) : ℝ)) * ((7 : ℝ)⁻¹) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 hB) (by positivity)
      _ = (2 * B) * (((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (k + 1)) := by ring
  refine ⟨hsum_m m, hsum_d, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hrem_le : ∀ h : ℕ,
      ‖((∑' k : ℕ, c k * ((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ k) -
        (∑' k : ℕ, c k * (m : ℚ_[7]) ^ k)) / ((7 : ℚ_[7]) ^ h) -
       (∑' k : ℕ, ((k + 1 : ℕ) : ℚ_[7]) * c (k + 1) * (m : ℚ_[7]) ^ k)‖ ≤ (2 * B) * ((7 : ℝ)⁻¹) ^ h := by
    intro h
    have h7ne : (7 : ℚ_[7]) ^ h ≠ 0 := pow_ne_zero h (by norm_num)
    have hs1 := (summable_nat_add_iff 1).mpr (hsum_m (m + (7 : ℤ_[7]) ^ h))
    have hs2 := (summable_nat_add_iff 1).mpr (hsum_m m)
    have hsplit1 := (hsum_m (m + (7 : ℤ_[7]) ^ h)).tsum_eq_zero_add
    have hsplit2 := (hsum_m m).tsum_eq_zero_add
    have hsub : (∑' k : ℕ, c k * ((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ k) -
        (∑' k : ℕ, c k * (m : ℚ_[7]) ^ k) =
        ∑' k : ℕ, c (k + 1) * (((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ (k + 1) - (m : ℚ_[7]) ^ (k + 1)) := by
      rw [hsplit1, hsplit2]
      simp only [pow_zero, mul_one, add_sub_add_left_eq_sub]
      rw [← hs1.tsum_sub hs2]
      congr 1; ext k; ring
    have hdiv : ((∑' k : ℕ, c k * ((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ k) -
        (∑' k : ℕ, c k * (m : ℚ_[7]) ^ k)) / ((7 : ℚ_[7]) ^ h) -
        (∑' k : ℕ, ((k + 1 : ℕ) : ℚ_[7]) * c (k + 1) * (m : ℚ_[7]) ^ k) =
        ∑' k : ℕ, c (k + 1) *
          ((((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ (k + 1) - (m : ℚ_[7]) ^ (k + 1) -
            ((k + 1 : ℕ) : ℚ_[7]) * (m : ℚ_[7]) ^ k * (7 : ℚ_[7]) ^ h) / ((7 : ℚ_[7]) ^ h)) := by
      rw [hsub, div_eq_mul_inv, ← tsum_mul_right]
      have hs_div : Summable (fun k : ℕ =>
          c (k + 1) * (((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ (k + 1) - (m : ℚ_[7]) ^ (k + 1)) * ((7 : ℚ_[7]) ^ h)⁻¹) :=
        ((hs1.sub hs2).congr fun k => by ring).mul_right ((7 : ℚ_[7]) ^ h)⁻¹
      rw [← hs_div.tsum_sub hsum_d]
      congr 1; ext k
      field_simp [h7ne]
    rw [hdiv]
    have hsum_rem : Summable (fun k : ℕ => c (k + 1) *
        ((((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ (k + 1) - (m : ℚ_[7]) ^ (k + 1) -
          ((k + 1 : ℕ) : ℚ_[7]) * (m : ℚ_[7]) ^ k * (7 : ℚ_[7]) ^ h) / ((7 : ℚ_[7]) ^ h))) := by
      have hs_div : Summable (fun k : ℕ =>
          c (k + 1) * (((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ (k + 1) - (m : ℚ_[7]) ^ (k + 1)) * ((7 : ℚ_[7]) ^ h)⁻¹) :=
        ((hs1.sub hs2).congr fun k => by ring).mul_right ((7 : ℚ_[7]) ^ h)⁻¹
      refine (hs_div.sub hsum_d).congr fun k => ?_
      field_simp [h7ne]
    refine padic_norm_tsum_le_of_forall (by positivity) hsum_rem fun k => ?_
    rcases pow_add_sub_linear_dvd_sq m ((7 : ℤ_[7]) ^ h) (k + 1) with ⟨q, hq⟩
    have hq_coe :
        (((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ (k + 1) - (m : ℚ_[7]) ^ (k + 1) -
          ((k + 1 : ℕ) : ℚ_[7]) * (m : ℚ_[7]) ^ k * (7 : ℚ_[7]) ^ h) =
        ((7 : ℚ_[7]) ^ h) ^ 2 * (q : ℚ_[7]) := by
      have h1 := congrArg (fun a : ℤ_[7] => (a : ℚ_[7])) hq
      simpa [Nat.succ_sub_one, PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul,
        PadicInt.coe_pow, PadicInt.coe_natCast, padicInt_coe_ofNat 7] using h1
    rw [hq_coe, sq, mul_assoc, mul_div_cancel_left₀ _ h7ne, norm_mul, norm_mul,
      padic_norm_seven_pow, zpow_neg, zpow_natCast, ← inv_pow, PadicInt.norm_coe]
    have hck : ‖c (k + 1)‖ ≤ 2 * B := by
      calc ‖c (k + 1)‖
          ≤ B * ((k + 2 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (k + 1) := hbound (k + 1)
        _ = B * (((k + 1 + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (k + 1)) := by ring
        _ ≤ B * 2 := mul_le_mul_of_nonneg_left (padic_norm_nat_succ_mul_seven_inv_pow_le_two (k + 1)) hB
        _ = 2 * B := by ring
    calc ‖c (k + 1)‖ * (((7 : ℝ)⁻¹) ^ h * ‖q‖)
        ≤ (2 * B) * (((7 : ℝ)⁻¹) ^ h * 1) :=
          mul_le_mul hck (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q) (by positivity))
            (by positivity) (by positivity)
      _ = (2 * B) * ((7 : ℝ)⁻¹) ^ h := by ring
  have htend0 : Tendsto (fun h : ℕ => (2 * B) * ((7 : ℝ)⁻¹) ^ h) atTop (nhds 0) := by
    simpa using (summable_geom_seven_inv.tendsto_atTop_zero.const_mul (2 * B))
  rw [Metric.tendsto_atTop] at htend0
  rcases htend0 ε hε with ⟨N, hN⟩
  refine ⟨N, fun h hh => ?_⟩
  rw [dist_eq_norm]
  have hlt : (2 * B) * ((7 : ℝ)⁻¹) ^ h < ε := by
    have h1 := hN h hh
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  exact lt_of_le_of_lt (hrem_le h) hlt

/-- **Analytic Zero-Derivative Uniqueness Lemma**: if `F(m) = ∑' k, c k * m^k` satisfies `c 0 = 0`,
  `‖c k‖ ≤ B * (k + 1) * (7⁻¹)^k`, and `(F(m + 7^h) - F(m)) / (7 * 7^h) → 0` for EVERY `m : ℤ_[7]`,
  then `F(m) = 0` for EVERY `m : ℤ_[7]`! -/
theorem analytic_eq_zero_of_diffQuot_zero {c : ℕ → ℚ_[7]} {B : ℝ} (hB : 0 ≤ B)
    (hc0 : c 0 = 0)
    (hbound : ∀ k, ‖c k‖ ≤ B * ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k)
    (hderiv0 : ∀ m : ℤ_[7],
      Tendsto (fun h : ℕ =>
        ((∑' k : ℕ, c k * ((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ k) -
         (∑' k : ℕ, c k * (m : ℚ_[7]) ^ k)) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h))
        atTop (nhds 0)) :
    ∀ m : ℤ_[7], ∑' k : ℕ, c k * (m : ℚ_[7]) ^ k = 0 := by
  have hd_zero : ∀ m : ℤ_[7], ∑' k : ℕ, ((k + 1 : ℕ) : ℚ_[7]) * c (k + 1) * (m : ℚ_[7]) ^ k = 0 := by
    intro m
    have h1 := (tendsto_analytic_diffQuot hB hbound m).2.2
    have h2 : Tendsto (fun h : ℕ =>
        ((∑' k : ℕ, c k * ((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ k) -
         (∑' k : ℕ, c k * (m : ℚ_[7]) ^ k)) / ((7 : ℚ_[7]) ^ h)) atTop (nhds 0) := by
      have hm := (hderiv0 m).const_mul (7 : ℚ_[7])
      simp only [mul_zero] at hm
      refine hm.congr fun h => ?_
      have h7ne : (7 : ℚ_[7]) ≠ 0 := by norm_num
      field_simp [h7ne]
    exact tendsto_nhds_unique h1 h2
  have hc_succ : ∀ k : ℕ, ((k + 1 : ℕ) : ℚ_[7]) * c (k + 1) = 0 := by
    refine padic_analytic_coeff_eq_zero (B := 2 * B) (by positivity) (fun k => ?_)
      (fun m => (tendsto_analytic_diffQuot hB hbound m).2.1) hd_zero
    rw [norm_mul]
    calc ‖((k + 1 : ℕ) : ℚ_[7])‖ * ‖c (k + 1)‖
        ≤ 1 * (B * ((k + 2 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (k + 1)) :=
          mul_le_mul (padic_norm_coe_nat_le_one _) (hbound (k + 1)) (norm_nonneg _) (by norm_num)
      _ = B * (((k + 1 + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (k + 1)) := by ring
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left (padic_norm_nat_succ_mul_seven_inv_pow_le_two (k + 1)) hB
      _ = 2 * B := by ring
  have hc_all : ∀ k : ℕ, c k = 0 := fun k => by
    cases k with
    | zero => exact hc0
    | succ r =>
      have hr0 : ((r + 1 : ℕ) : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      exact (mul_eq_zero.mp (hc_succ r)).resolve_left hr0
  intro m
  simp_rw [hc_all, zero_mul]
  exact tsum_zero

/-- Exact difference-quotient derivative of `intPS f`: `(intPS f (m + 7^h) - intPS f m) / (7 * 7^h) → evalPS (7*m) f`. -/
theorem tendsto_intPS_diffQuot (f : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    Tendsto (fun h : ℕ =>
      ((intPS f (m + (7 : ℤ_[7]) ^ h) - intPS f m : ℤ_[7]) : ℚ_[7]) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h))
      atTop (nhds ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℤ_[7]) : ℚ_[7])) := by
  let c : ℕ → ℚ_[7] := fun k => (intPSCoeff f k : ℚ_[7])
  have hbound : ∀ k, ‖c k‖ ≤ 1 * ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k := fun k => by
    cases k with
    | zero => simp [c, intPSCoeff]
    | succ r =>
      rw [one_mul]
      dsimp only [c]
      rw [PadicInt.norm_coe]
      calc ‖intPSCoeff f (r + 1)‖
          ≤ ((r + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (r + 1) :=
            norm_scaleDiv7Pow_le_linear_geom (r + 1) (Nat.succ_pos r) _
        _ ≤ ((r + 2 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (r + 1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (r + 1)) (by positivity)
  let hcoe_hom : ℤ_[7] →+ ℚ_[7] :=
    { toFun := (↑·), map_zero' := PadicInt.coe_zero, map_add' := PadicInt.coe_add }
  have hcoe_cont : Continuous hcoe_hom :=
    Isometry.continuous fun x y => by
      simp only [edist_dist, dist_eq_norm, PadicInt.norm_def, hcoe_hom, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, ← PadicInt.coe_sub]
  have hint_coe : ∀ x : ℤ_[7], (intPS f x : ℚ_[7]) = ∑' k : ℕ, c k * (x : ℚ_[7]) ^ k := fun x => by
    have hs : HasSum (fun k => (intPSCoeff f k * x ^ k : ℤ_[7])) (intPS f x) :=
      (summable_intPS_term f x).hasSum
    have hs' := hs.map hcoe_hom hcoe_cont
    have heq := hs'.tsum_eq.symm
    change (intPS f x : ℚ_[7]) = ∑' k : ℕ, ((intPSCoeff f k * x ^ k : ℤ_[7]) : ℚ_[7]) at heq
    simpa [c, PadicInt.coe_mul, PadicInt.coe_pow] using heq
  have hev_coe : ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℤ_[7]) : ℚ_[7]) =
      ∑' k : ℕ, ((PowerSeries.coeff k f : ℤ_[7]) : ℚ_[7]) * (7 : ℚ_[7]) ^ k * (m : ℚ_[7]) ^ k := by
    have hs : HasSum (fun k => PowerSeries.coeff k f * (7 * m) ^ k) (evalPS (7 * m) (dvd_mul_right 7 m) f) :=
      (summable_powerSeries_term f (dvd_mul_right 7 m)).hasSum
    have hs' := hs.map hcoe_hom hcoe_cont
    have heq := hs'.tsum_eq.symm
    change ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℤ_[7]) : ℚ_[7]) =
      ∑' k : ℕ, ((PowerSeries.coeff k f * (7 * m) ^ k : ℤ_[7]) : ℚ_[7]) at heq
    rw [heq]
    congr 1; ext k
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, padicInt_coe_ofNat 7, mul_pow]
    ring
  have hlim := ((tendsto_analytic_diffQuot (by norm_num : (0 : ℝ) ≤ 1) hbound m).2.2).div_const (7 : ℚ_[7])
  have hrhs : (∑' k : ℕ, ((k + 1 : ℕ) : ℚ_[7]) * c (k + 1) * (m : ℚ_[7]) ^ k) / (7 : ℚ_[7]) =
      ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℤ_[7]) : ℚ_[7]) := by
    rw [hev_coe, div_eq_mul_inv, ← tsum_mul_right]
    congr 1; ext k
    have hk0 : ((k + 1 : ℕ) : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have h7ne : (7 : ℚ_[7]) ≠ 0 := by norm_num
    dsimp only [c, intPSCoeff]
    rw [coe_scaleDiv7Pow, pow_succ]
    field_simp [hk0, h7ne]
  rw [hrhs] at hlim
  refine hlim.congr fun h => ?_
  rw [PadicInt.coe_sub, hint_coe, hint_coe, div_div, mul_comm ((7 : ℚ_[7]) ^ h) 7]

/-! ### Convergent Evaluation Ring Homomorphism `evalSer2PS : PowerSeries Ser2Z7 →+* Ser2Z7` -/

/-- Project a `PowerSeries Ser2Z7` onto its 8 coordinate power series in `PowerSeries ℤ_[7]`. -/
private noncomputable def psAInfC0 (F : PowerSeries AInfZ7) : PowerSeries ℤ_[7] :=
  PowerSeries.mk fun n => (PowerSeries.coeff n F).c0
private noncomputable def psAInfC1 (F : PowerSeries AInfZ7) : PowerSeries ℤ_[7] :=
  PowerSeries.mk fun n => (PowerSeries.coeff n F).c1
private noncomputable def psAInfC2 (F : PowerSeries AInfZ7) : PowerSeries ℤ_[7] :=
  PowerSeries.mk fun n => (PowerSeries.coeff n F).c2
private noncomputable def psAInfC3 (F : PowerSeries AInfZ7) : PowerSeries ℤ_[7] :=
  PowerSeries.mk fun n => (PowerSeries.coeff n F).c3

private noncomputable def evalAInfPSFun (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t)
    (F : PowerSeries AInfZ7) : AInfZ7 :=
  ⟨evalPS t ht (psAInfC0 F), evalPS t ht (psAInfC1 F),
   evalPS t ht (psAInfC2 F), evalPS t ht (psAInfC3 F)⟩

private lemma evalAInfPSFun_add (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) (F G : PowerSeries AInfZ7) :
    evalAInfPSFun t ht (F + G) = evalAInfPSFun t ht F + evalAInfPSFun t ht G := by
  have h0 : psAInfC0 (F + G) = psAInfC0 F + psAInfC0 G := by
    apply PowerSeries.ext; intro n; simp [psAInfC0]
  have h1 : psAInfC1 (F + G) = psAInfC1 F + psAInfC1 G := by
    apply PowerSeries.ext; intro n; simp [psAInfC1]
  have h2 : psAInfC2 (F + G) = psAInfC2 F + psAInfC2 G := by
    apply PowerSeries.ext; intro n; simp [psAInfC2]
  have h3 : psAInfC3 (F + G) = psAInfC3 F + psAInfC3 G := by
    apply PowerSeries.ext; intro n; simp [psAInfC3]
  apply AInfZ7.ext <;> simp [evalAInfPSFun, h0, h1, h2, h3]

private lemma evalAInfPSFun_mul (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) (F G : PowerSeries AInfZ7) :
    evalAInfPSFun t ht (F * G) = evalAInfPSFun t ht F * evalAInfPSFun t ht G := by
  let a0 := psAInfC0 F; let a1 := psAInfC1 F; let a2 := psAInfC2 F; let a3 := psAInfC3 F
  let b0 := psAInfC0 G; let b1 := psAInfC1 G; let b2 := psAInfC2 G; let b3 := psAInfC3 G
  have hsum_c : ∀ (p : AInfZ7 →+ ℤ_[7]) (n : ℕ),
      p (PowerSeries.coeff n (F * G)) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, p (PowerSeries.coeff ij.1 F * PowerSeries.coeff ij.2 G) := by
    intro p n; rw [PowerSeries.coeff_mul, map_sum]
  have hc0 : psAInfC0 (F * G) =
      a0 * b0 + PowerSeries.C (5 * inv4Z7) * (a1 * b3 + a2 * b2 + a3 * b1)
      - PowerSeries.C (5 * inv16Z7) * (a2 * b3 + a3 * b2)
      + PowerSeries.C (265 * inv64Z7) * (a3 * b3) := by
    apply PowerSeries.ext; intro n
    have hp : (PowerSeries.coeff n (F * G)).c0 =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (PowerSeries.coeff ij.1 F * PowerSeries.coeff ij.2 G).c0 :=
      hsum_c { toFun := AInfZ7.c0, map_zero' := rfl, map_add' := fun _ _ => rfl } n
    simp only [psAInfC0, PowerSeries.coeff_mk]
    rw [hp]
    simp only [AInfZ7.mul_c0, map_add, map_sub, PowerSeries.coeff_C_mul]
    simp only [PowerSeries.coeff_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      a0, a1, a2, a3, b0, b1, b2, b3, psAInfC0, psAInfC1, psAInfC2, psAInfC3, PowerSeries.coeff_mk]
  have hc1 : psAInfC1 (F * G) =
      a0 * b1 + a1 * b0 + PowerSeries.C (17 * inv4Z7) * (a1 * b3 + a2 * b2 + a3 * b1)
      + PowerSeries.C (3 * inv16Z7) * (a2 * b3 + a3 * b2)
      + PowerSeries.C (881 * inv64Z7) * (a3 * b3) := by
    apply PowerSeries.ext; intro n
    have hp : (PowerSeries.coeff n (F * G)).c1 =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (PowerSeries.coeff ij.1 F * PowerSeries.coeff ij.2 G).c1 :=
      hsum_c { toFun := AInfZ7.c1, map_zero' := rfl, map_add' := fun _ _ => rfl } n
    simp only [psAInfC1, PowerSeries.coeff_mk]
    rw [hp]
    simp only [AInfZ7.mul_c1, map_add, PowerSeries.coeff_C_mul]
    simp only [PowerSeries.coeff_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      a0, a1, a2, a3, b0, b1, b2, b3, psAInfC0, psAInfC1, psAInfC2, psAInfC3, PowerSeries.coeff_mk]
  have hc2 : psAInfC2 (F * G) =
      a0 * b2 + a1 * b1 + a2 * b0 + PowerSeries.C (13 * inv4Z7) * (a1 * b3 + a2 * b2 + a3 * b1)
      + PowerSeries.C (55 * inv16Z7) * (a2 * b3 + a3 * b2)
      + PowerSeries.C (701 * inv64Z7) * (a3 * b3) := by
    apply PowerSeries.ext; intro n
    have hp : (PowerSeries.coeff n (F * G)).c2 =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (PowerSeries.coeff ij.1 F * PowerSeries.coeff ij.2 G).c2 :=
      hsum_c { toFun := AInfZ7.c2, map_zero' := rfl, map_add' := fun _ _ => rfl } n
    simp only [psAInfC2, PowerSeries.coeff_mk]
    rw [hp]
    simp only [AInfZ7.mul_c2, map_add, PowerSeries.coeff_C_mul]
    simp only [PowerSeries.coeff_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      a0, a1, a2, a3, b0, b1, b2, b3, psAInfC0, psAInfC1, psAInfC2, psAInfC3, PowerSeries.coeff_mk]
  have hc3 : psAInfC3 (F * G) =
      a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
      - PowerSeries.C inv4Z7 * (a1 * b3 + a2 * b2 + a3 * b1)
      + PowerSeries.C (53 * inv16Z7) * (a2 * b3 + a3 * b2)
      + PowerSeries.C (167 * inv64Z7) * (a3 * b3) := by
    apply PowerSeries.ext; intro n
    have hp : (PowerSeries.coeff n (F * G)).c3 =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (PowerSeries.coeff ij.1 F * PowerSeries.coeff ij.2 G).c3 :=
      hsum_c { toFun := AInfZ7.c3, map_zero' := rfl, map_add' := fun _ _ => rfl } n
    simp only [psAInfC3, PowerSeries.coeff_mk]
    rw [hp]
    simp only [AInfZ7.mul_c3, map_add, map_sub, PowerSeries.coeff_C_mul]
    simp only [PowerSeries.coeff_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      a0, a1, a2, a3, b0, b1, b2, b3, psAInfC0, psAInfC1, psAInfC2, psAInfC3, PowerSeries.coeff_mk]
  apply AInfZ7.ext
  · simp only [evalAInfPSFun, hc0, AInfZ7.mul_c0, map_add, map_sub, map_mul, evalPS_C]; rfl
  · simp only [evalAInfPSFun, hc1, AInfZ7.mul_c1, map_add, map_mul, evalPS_C]; rfl
  · simp only [evalAInfPSFun, hc2, AInfZ7.mul_c2, map_add, map_mul, evalPS_C]; rfl
  · simp only [evalAInfPSFun, hc3, AInfZ7.mul_c3, map_add, map_sub, map_mul, evalPS_C]; rfl

/-- Convergent evaluation ring homomorphism `PowerSeries Ser2Z7 →+* Ser2Z7` at `t ∈ 7 ℤ_[7]`. -/
noncomputable def evalSer2PS (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) : PowerSeries Ser2Z7 →+* Ser2Z7 where
  toFun F :=
    ⟨evalAInfPSFun t ht (PowerSeries.mk fun n => (PowerSeries.coeff n F).s0),
     evalAInfPSFun t ht (PowerSeries.mk fun n => (PowerSeries.coeff n F).s1)⟩
  map_one' := by
    have h1 : (PowerSeries.mk fun n => if n = 0 then (1 : ℤ_[7]) else 0) = 1 := by
      apply PowerSeries.ext; intro n; simp [PowerSeries.coeff_one]
    have h0 : (PowerSeries.mk fun _ : ℕ => (0 : ℤ_[7])) = 0 := by apply PowerSeries.ext; intro n; simp
    apply Ser2Z7.ext <;> apply AInfZ7.ext <;>
      simp [evalAInfPSFun, psAInfC0, psAInfC1, psAInfC2, psAInfC3, PowerSeries.coeff_one,
        apply_ite Ser2Z7.s0, apply_ite Ser2Z7.s1, apply_ite AInfZ7.c0, apply_ite AInfZ7.c1,
        apply_ite AInfZ7.c2, apply_ite AInfZ7.c3, h1, h0]
  map_mul' F G := by
    let F0 : PowerSeries AInfZ7 := PowerSeries.mk fun n => (PowerSeries.coeff n F).s0
    let F1 : PowerSeries AInfZ7 := PowerSeries.mk fun n => (PowerSeries.coeff n F).s1
    let G0 : PowerSeries AInfZ7 := PowerSeries.mk fun n => (PowerSeries.coeff n G).s0
    let G1 : PowerSeries AInfZ7 := PowerSeries.mk fun n => (PowerSeries.coeff n G).s1
    have hs0 : (PowerSeries.mk fun n => (PowerSeries.coeff n (F * G)).s0) = F0 * G0 := by
      apply PowerSeries.ext; intro n
      have hp : (PowerSeries.coeff n (F * G)).s0 =
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (PowerSeries.coeff ij.1 F * PowerSeries.coeff ij.2 G).s0 := by
        rw [PowerSeries.coeff_mul]
        exact map_sum ({ toFun := Ser2Z7.s0, map_zero' := rfl, map_add' := fun _ _ => rfl } : Ser2Z7 →+ AInfZ7) _ _
      simp only [PowerSeries.coeff_mk]
      rw [hp]
      simp [PowerSeries.coeff_mul, F0, G0]
    have hs1 : (PowerSeries.mk fun n => (PowerSeries.coeff n (F * G)).s1) = F0 * G1 + F1 * G0 := by
      apply PowerSeries.ext; intro n
      have hp : (PowerSeries.coeff n (F * G)).s1 =
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (PowerSeries.coeff ij.1 F * PowerSeries.coeff ij.2 G).s1 := by
        rw [PowerSeries.coeff_mul]
        exact map_sum ({ toFun := Ser2Z7.s1, map_zero' := rfl, map_add' := fun _ _ => rfl } : Ser2Z7 →+ AInfZ7) _ _
      simp only [PowerSeries.coeff_mk]
      rw [hp]
      simp [PowerSeries.coeff_mul, Finset.sum_add_distrib, F0, F1, G0, G1]
    apply Ser2Z7.ext
    · simp only [Ser2Z7.mul_s0, hs0, evalAInfPSFun_mul]; rfl
    · simp only [Ser2Z7.mul_s1, hs1, evalAInfPSFun_add, evalAInfPSFun_mul]; rfl
  map_zero' := by
    have h0 : (PowerSeries.mk fun _ : ℕ => (0 : ℤ_[7])) = 0 := by apply PowerSeries.ext; intro n; simp
    apply Ser2Z7.ext <;> apply AInfZ7.ext <;>
      simp [evalAInfPSFun, psAInfC0, psAInfC1, psAInfC2, psAInfC3, h0]
  map_add' F G := by
    have h0 : (PowerSeries.mk fun n => (PowerSeries.coeff n (F + G)).s0) =
        (PowerSeries.mk fun n => (PowerSeries.coeff n F).s0) +
        (PowerSeries.mk fun n => (PowerSeries.coeff n G).s0) := by
      apply PowerSeries.ext; intro n; simp
    have h1 : (PowerSeries.mk fun n => (PowerSeries.coeff n (F + G)).s1) =
        (PowerSeries.mk fun n => (PowerSeries.coeff n F).s1) +
        (PowerSeries.mk fun n => (PowerSeries.coeff n G).s1) := by
      apply PowerSeries.ext; intro n; simp
    apply Ser2Z7.ext
    · simp only [Ser2Z7.sum_s0, h0, evalAInfPSFun_add]
    · simp only [Ser2Z7.sum_s1, h1, evalAInfPSFun_add]

theorem evalSer2PS_C (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) (a : Ser2Z7) :
    evalSer2PS t ht (PowerSeries.C a) = a := by
  have hC : ∀ c : ℤ_[7], (PowerSeries.mk fun n => if n = 0 then c else 0) = PowerSeries.C c := fun c => by
    apply PowerSeries.ext; intro n; simp [PowerSeries.coeff_C]
  apply Ser2Z7.ext <;> apply AInfZ7.ext <;>
    (dsimp only [evalSer2PS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk];
     simp [evalAInfPSFun, psAInfC0, psAInfC1, psAInfC2, psAInfC3, PowerSeries.coeff_C,
       apply_ite AInfZ7.c0, apply_ite AInfZ7.c1, apply_ite AInfZ7.c2, apply_ite AInfZ7.c3,
       apply_ite Ser2Z7.s0, apply_ite Ser2Z7.s1, hC, evalPS_C])

private lemma ser2Z7_ofZ7Hom_apply (c : ℤ_[7]) : Ser2Z7.ofZ7Hom c = Ser2Z7.ofZ7 c := rfl

theorem evalSer2PS_map_ofZ7Hom (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) (f : PowerSeries ℤ_[7]) :
    evalSer2PS t ht (PowerSeries.map Ser2Z7.ofZ7Hom f) = Ser2Z7.ofZ7 (evalPS t ht f) := by
  have h0 : (PowerSeries.mk fun _ : ℕ => (0 : ℤ_[7])) = 0 := by apply PowerSeries.ext; intro n; simp
  have hf : (PowerSeries.mk fun n => PowerSeries.coeff n f) = f := by apply PowerSeries.ext; intro n; simp
  apply Ser2Z7.ext <;> apply AInfZ7.ext <;>
    (dsimp only [evalSer2PS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk];
     simp [evalAInfPSFun, psAInfC0, psAInfC1, psAInfC2, psAInfC3, PowerSeries.coeff_map,
       ser2Z7_ofZ7Hom_apply, Ser2Z7.ofZ7, Ser2Z7.ofAInf, AInfZ7.ofZ7, h0, hf])

theorem cupInf2Z7_evalSer2PS (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) (F : PowerSeries Ser2Z7) (j : Fin 3) :
    cupInf2Z7 (evalSer2PS t ht F) j =
      evalPS t ht (PowerSeries.mk fun n => cupInf2Z7 (PowerSeries.coeff n F) j) := by
  let F0 : PowerSeries AInfZ7 := PowerSeries.mk fun n => (PowerSeries.coeff n F).s0
  let F1 : PowerSeries AInfZ7 := PowerSeries.mk fun n => (PowerSeries.coeff n F).s1
  let P : PowerSeries AInfZ7 := F0 * PowerSeries.C (etaSer2Z7 j).s1 +
    PowerSeries.C (AInfZ7.ofZ7 inv2Z7) * (F1 * PowerSeries.C (etaSer2Z7 j).s0)
  have hlin : PowerSeries.mk (fun n => cupInf2Z7 (PowerSeries.coeff n F) j) =
      PowerSeries.C 4 * psAInfC0 P - PowerSeries.C inv4Z7 * psAInfC1 P +
      PowerSeries.C (105 * inv16Z7) * psAInfC2 P + PowerSeries.C (659 * inv64Z7) * psAInfC3 P := by
    apply PowerSeries.ext; intro n
    have hmulC : ∀ (A : PowerSeries AInfZ7) (b : AInfZ7),
        PowerSeries.coeff n (A * PowerSeries.C b) = PowerSeries.coeff n A * b := fun A b => by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => PowerSeries.coeff i A * PowerSeries.coeff k (PowerSeries.C b)) n]
      rw [Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_C]
      simp only [ite_true]
      have h0 : ∑ k ∈ Finset.range n, PowerSeries.coeff k A * PowerSeries.coeff (n - k) (PowerSeries.C b) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hne : n - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
          simp [PowerSeries.coeff_C, hne]
      rw [h0, zero_add]
    have hCmul : ∀ (c : AInfZ7) (A : PowerSeries AInfZ7),
        PowerSeries.coeff n (PowerSeries.C c * A) = c * PowerSeries.coeff n A := fun c A => by
      rw [mul_comm, hmulC, mul_comm]
    have hPn : PowerSeries.coeff n P =
        (PowerSeries.coeff n F).s0 * (etaSer2Z7 j).s1 +
        AInfZ7.ofZ7 inv2Z7 * ((PowerSeries.coeff n F).s1 * (etaSer2Z7 j).s0) := by
      dsimp only [P]
      rw [map_add, hmulC, hCmul, hmulC]
      simp [F0, F1]
    simp only [cupInf2Z7, AInfZ7.trace, AInfZ7.scale_eq_ofZ7_mul, PowerSeries.coeff_mk,
      psAInfC0, psAInfC1, psAInfC2, psAInfC3, map_add, map_sub, PowerSeries.coeff_C_mul, hPn]
  rw [hlin]
  have hevC : ∀ a : AInfZ7, evalAInfPSFun t ht (PowerSeries.C a) = a := fun a => by
    have hC : ∀ c : ℤ_[7], (PowerSeries.mk fun n => if n = 0 then c else 0) = PowerSeries.C c := fun c => by
      apply PowerSeries.ext; intro n; simp [PowerSeries.coeff_C]
    apply AInfZ7.ext <;>
      simp [evalAInfPSFun, psAInfC0, psAInfC1, psAInfC2, psAInfC3, PowerSeries.coeff_C,
        apply_ite AInfZ7.c0, apply_ite AInfZ7.c1, apply_ite AInfZ7.c2, apply_ite AInfZ7.c3, hC, evalPS_C]
  have hs0_eq : (evalSer2PS t ht F).s0 = evalAInfPSFun t ht F0 := rfl
  have hs1_eq : (evalSer2PS t ht F).s1 = evalAInfPSFun t ht F1 := rfl
  have hevP : evalAInfPSFun t ht P =
      (evalSer2PS t ht F).s0 * (etaSer2Z7 j).s1 +
      AInfZ7.scale inv2Z7 ((evalSer2PS t ht F).s1 * (etaSer2Z7 j).s0) := by
    rw [hs0_eq, hs1_eq, AInfZ7.scale_eq_ofZ7_mul]
    dsimp only [P]
    rw [evalAInfPSFun_add, evalAInfPSFun_mul, evalAInfPSFun_mul, evalAInfPSFun_mul, hevC, hevC, hevC]
  change AInfZ7.trace ((evalSer2PS t ht F).s0 * (etaSer2Z7 j).s1 +
      AInfZ7.scale inv2Z7 ((evalSer2PS t ht F).s1 * (etaSer2Z7 j).s0)) =
    evalPS t ht (PowerSeries.C 4 * psAInfC0 P - PowerSeries.C inv4Z7 * psAInfC1 P +
      PowerSeries.C (105 * inv16Z7) * psAInfC2 P + PowerSeries.C (659 * inv64Z7) * psAInfC3 P)
  rw [← hevP, AInfZ7.trace]
  simp only [evalAInfPSFun, map_add, map_sub, map_mul, evalPS_C]

/-! ## Section 1: Exact Third-Kind Differential `thirdKindData` on Every Good Disk -/

/-- The 10 good residue disks `Q ≠ V3` (all 7 rational disks `P0..P6` and `V0, V1, V2`).
  Note: our monic-secant construction even works uniformly on ALL 11 disks! -/
def IsGoodDisk (Q : Disk11) : Prop := Q ≠ Disk11.V3

instance : DecidablePred IsGoodDisk := fun Q => inferInstanceAs (Decidable (Q ≠ Disk11.V3))

/-- `k`-th term of the analytic secant slope `slopeW S m₁ m₀ = (w(7 m₁) - w(7 m₀)) / (7 (m₁ - m₀))`. -/
noncomputable def slopeWTerm (S : DiskSpec) (m₁ m₀ : ℤ_[7]) (k : ℕ) : ℤ_[7] :=
  PowerSeries.coeff (k + 1) S.implicitPS * (7 : ℤ_[7]) ^ k *
    ∑ j ∈ Finset.range (k + 1), m₁ ^ j * m₀ ^ (k - j)

private lemma norm_finset_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → ℤ_[7]) :
    ‖∑ i ∈ s, f i‖ ≤ 1 :=
  PadicInt.norm_le_one _

theorem summable_slopeWTerm (S : DiskSpec) (m₁ m₀ : ℤ_[7]) :
    Summable (slopeWTerm S m₁ m₀) := by
  refine Summable.of_norm_bounded summable_geom_seven_inv fun k => ?_
  unfold slopeWTerm
  rw [norm_mul, norm_mul, norm_pow]
  have h7 : ‖(7 : ℤ_[7])‖ = (7 : ℝ)⁻¹ := by
    rw [PadicInt.norm_def, padicInt_coe_ofNat 7, ← pow_one (7 : ℚ_[7]), padic_norm_seven_pow]
    norm_num
  rw [h7]
  calc ‖PowerSeries.coeff (k + 1) S.implicitPS‖ * ((7 : ℝ)⁻¹) ^ k *
          ‖∑ j ∈ Finset.range (k + 1), m₁ ^ j * m₀ ^ (k - j)‖
      ≤ 1 * ((7 : ℝ)⁻¹) ^ k * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (by positivity))
          (PadicInt.norm_le_one _) (norm_nonneg _) (by positivity)
    _ = ((7 : ℝ)⁻¹) ^ k := by ring

/-- Analytic secant slope `slopeW S m₁ m₀ ∈ ℤ_[7]` (regular even on the diagonal `m₁ = m₀`!). -/
noncomputable def slopeW (S : DiskSpec) (m₁ m₀ : ℤ_[7]) : ℤ_[7] :=
  ∑' k : ℕ, slopeWTerm S m₁ m₀ k

/-- Shift power series `(w(T) - w(0)) / T ∈ PowerSeries ℤ_[7]`. -/
noncomputable def slopeWPS (S : DiskSpec) : PowerSeries ℤ_[7] :=
  PowerSeries.mk fun k => PowerSeries.coeff (k + 1) S.implicitPS

private lemma sub_mul_geom_sum {R : Type*} [CommRing R] (a b : R) (k : ℕ) :
    (a - b) * ∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j) = a ^ (k + 1) - b ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hrew : ∑ j ∈ Finset.range (r + 1), a ^ j * b ^ (r + 1 - j) =
        b * ∑ j ∈ Finset.range (r + 1), a ^ j * b ^ (r - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show r + 1 - j = (r - j) + 1 by omega, pow_succ]
      ring
    rw [hrew, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ih]
    rw [pow_succ, pow_succ]
    ring

theorem slopeW_symm (S : DiskSpec) (m₁ m₀ : ℤ_[7]) : slopeW S m₁ m₀ = slopeW S m₀ m₁ := by
  unfold slopeW slopeWTerm
  congr 1; funext k; congr 1
  have hrefl := Finset.sum_range_reflect (fun j => m₁ ^ j * m₀ ^ (k - j)) (k + 1)
  rw [← hrefl]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : k + 1 - 1 - j = k - j := by omega
  have h2 : k - (k - j) = j := by omega
  rw [h1, h2, mul_comm]

theorem w_sub_eq_seven_mul_slopeW (S : DiskSpec) (m₁ m₀ : ℤ_[7]) :
    evalPS (7 * m₁) (dvd_mul_right 7 m₁) S.implicitPS -
      evalPS (7 * m₀) (dvd_mul_right 7 m₀) S.implicitPS =
    7 * (m₁ - m₀) * slopeW S m₁ m₀ := by
  change evalPSFun (7 * m₁) S.implicitPS - evalPSFun (7 * m₀) S.implicitPS = _
  rw [evalPSFun, evalPSFun,
    (summable_powerSeries_term S.implicitPS (dvd_mul_right 7 m₁)).tsum_eq_zero_add,
    (summable_powerSeries_term S.implicitPS (dvd_mul_right 7 m₀)).tsum_eq_zero_add]
  simp only [pow_zero, mul_one, add_sub_add_left_eq_sub]
  have hs1 := (summable_nat_add_iff 1).mpr (summable_powerSeries_term S.implicitPS (dvd_mul_right 7 m₁))
  have hs0 := (summable_nat_add_iff 1).mpr (summable_powerSeries_term S.implicitPS (dvd_mul_right 7 m₀))
  rw [← hs1.tsum_sub hs0, slopeW, ← (summable_slopeWTerm S m₁ m₀).tsum_mul_left]
  congr 1; funext k
  unfold slopeWTerm
  have hgeom := sub_mul_geom_sum m₁ m₀ k
  rw [mul_pow, mul_pow, pow_succ]
  linear_combination -(PowerSeries.coeff (k + 1) S.implicitPS * (7 : ℤ_[7]) ^ k * 7) * hgeom

theorem slopeW_diag (S : DiskSpec) (m : ℤ_[7]) :
    slopeW S m m = evalPS (7 * m) (dvd_mul_right 7 m) (derivPS S.implicitPS) := by
  change ∑' k : ℕ, slopeWTerm S m m k = ∑' k : ℕ, PowerSeries.coeff k (derivPS S.implicitPS) * (7 * m) ^ k
  congr 1; ext k
  rw [slopeWTerm, coeff_derivPS, mul_pow]
  have hsum : ∑ j ∈ Finset.range (k + 1), m ^ j * m ^ (k - j) = ((k + 1 : ℕ) : ℤ_[7]) * m ^ k := by
    have hterm : ∀ j ∈ Finset.range (k + 1), m ^ j * m ^ (k - j) = m ^ k := fun j hj => by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]; ring

theorem slopeW_zero_right (S : DiskSpec) (m : ℤ_[7]) :
    slopeW S m 0 = evalPS (7 * m) (dvd_mul_right 7 m) (slopeWPS S) := by
  change ∑' k : ℕ, slopeWTerm S m 0 k = ∑' k : ℕ, PowerSeries.coeff k (slopeWPS S) * (7 * m) ^ k
  congr 1; ext k
  rw [slopeWTerm, slopeWPS, PowerSeries.coeff_mk, mul_pow, Finset.sum_range_succ, Nat.sub_self,
    pow_zero, mul_one]
  have hprev : ∑ j ∈ Finset.range k, m ^ j * (0 : ℤ_[7]) ^ (k - j) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [zero_pow (by have := Finset.mem_range.mp hj; omega), mul_zero]
  rw [hprev, zero_add]; ring

theorem toZMod_slopeW (S : DiskSpec) (m₁ m₀ : ℤ_[7]) :
    PadicInt.toZMod (slopeW S m₁ m₀) = PadicInt.toZMod (PowerSeries.coeff 1 S.implicitPS) := by
  rw [← toZMod_comp_toZModPow 1 le_rfl, slopeW,
    toZModPow_tsum_range (N := 1) (summable_slopeWTerm S m₁ m₀)]
  · rw [Finset.sum_range_one]
    simp only [slopeWTerm, zero_add, pow_zero, mul_one, Finset.sum_range_one, Nat.sub_self]
    exact toZMod_comp_toZModPow 1 le_rfl _
  · intro n hn
    unfold slopeWTerm
    have hp : (7 : ℤ_[7]) ^ 1 ∣ (7 : ℤ_[7]) ^ n := pow_dvd_pow 7 hn
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp _) _

/-- Exact `7⁻¹`-Lipschitz bound for `slopeW` in its first argument. -/
theorem seven_pow_dvd_slopeW_sub (S : DiskSpec) (m : ℤ_[7]) (h : ℕ) :
    (7 : ℤ_[7]) ^ (h + 1) ∣ (slopeW S (m + (7 : ℤ_[7]) ^ h) m - slopeW S m m) := by
  rw [← norm_le_seven_neg_pow_iff_dvd, slopeW, slopeW,
    ← (summable_slopeWTerm S (m + 7 ^ h) m).tsum_sub (summable_slopeWTerm S m m)]
  refine norm_tsum_le_of_forall_norm_le (by positivity)
    ((summable_slopeWTerm S (m + 7 ^ h) m).sub (summable_slopeWTerm S m m)) fun k => ?_
  rw [norm_le_seven_neg_pow_iff_dvd]
  cases k with
  | zero => simp [slopeWTerm]
  | succ r =>
    unfold slopeWTerm
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have h7r : (7 : ℤ_[7]) ∣ (7 : ℤ_[7]) ^ (r + 1) := dvd_pow_self 7 (Nat.succ_ne_zero r)
    have hsum_dvd : (7 : ℤ_[7]) ^ h ∣
        ∑ j ∈ Finset.range (r + 2), ((m + (7 : ℤ_[7]) ^ h) ^ j * m ^ (r + 1 - j) - m ^ j * m ^ (r + 1 - j)) := by
      refine Finset.dvd_sum fun j _ => ?_
      rw [← sub_mul]
      have hd : ((m + (7 : ℤ_[7]) ^ h) - m) ∣ ((m + (7 : ℤ_[7]) ^ h) ^ j - m ^ j) :=
        sub_dvd_pow_sub_pow _ _ j
      simpa using dvd_mul_of_dvd_left hd (m ^ (r + 1 - j))
    rw [pow_succ']
    exact mul_dvd_mul (dvd_mul_of_dvd_right h7r _) hsum_dvd

/-- Permute `(x, y, z)` into the chart coordinates `(u, v, w)` where `u = 1`, `v = v0 + T`, `w = w(T)`. -/
def toUVW {R : Type*} (c : DiskChart) (x y z : R) : R × R × R :=
  match c with
  | .chartXParamY => (x, y, z)
  | .chartXParamZ => (x, z, y)
  | .chartYParamZ => (y, z, x)

/-- Inverse permutation mapping linear coefficients `(cu, cv, cw)` in `(u, v, w)` back to `(X, Y, Z)`. -/
def fromUVW {R : Type*} (c : DiskChart) (cu cv cw : R) : R × R × R :=
  match c with
  | .chartXParamY => (cu, cv, cw)
  | .chartXParamZ => (cu, cw, cv)
  | .chartYParamZ => (cw, cu, cv)

theorem fromUVW_dot_eq {R : Type*} [CommRing R] (c : DiskChart) (cu cv cw x y z : R) :
    let uvw := toUVW c x y z
    let xyz := fromUVW c cu cv cw
    cu * uvw.1 + cv * uvw.2.1 + cw * uvw.2.2 = xyz.1 * x + xyz.2.1 * y + xyz.2.2 * z := by
  cases c <;> simp [toUVW, fromUVW] <;> ring

/-- Exact `Deg4Form ℤ_[7]` representation of `qfPoly` in each of the 3 charts `(u, v, w)`. -/
noncomputable def chartDeg4 (c : DiskChart) : Deg4Form ℤ_[7] :=
  match c with
  | .chartXParamY => ⟨1, 1, -3, 1, 2, -3, 0, 0, 0, 1, 0, 1, -1, 0, 0⟩
  | .chartXParamZ => ⟨0, 1, 0, 1, 0, -1, -3, 2, 0, 0, 1, 1, -3, 1, 0⟩
  | .chartYParamZ => ⟨0, 0, 1, -3, 0, -1, 1, 2, 0, 1, 1, -3, 1, 0, 0⟩

theorem chartDeg4_eval_eq_qfPoly {S : Type*} [CommRing S] (φ : ℤ_[7] →+* S)
    (c : DiskChart) (x y z : S) :
    let uvw := toUVW c x y z
    (chartDeg4 c).eval φ uvw.1 uvw.2.1 uvw.2.2 = qfPoly x y z := by
  cases c <;>
    simp only [chartDeg4, Deg4Form.eval, toUVW, qfPoly, map_zero, map_one, map_neg, map_ofNat] <;> ring

/-- Quotient cubic `H(u, v, w)` when dividing `Q(u, v, w)` by `w - a*v - b*u`. -/
def Deg4Form.cubicH {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (Q : Deg4Form R) (a b : R) (u v w : S) : S :=
  let r := φ a * v + φ b * u
  φ Q.q4 * (w ^ 3 + r * w ^ 2 + r ^ 2 * w + r ^ 3)
  + (φ Q.q3u * u + φ Q.q3v * v) * (w ^ 2 + r * w + r ^ 2)
  + (φ Q.q22 * v ^ 2 + φ Q.q21 * u * v + φ Q.q20 * u ^ 2) * (w + r)
  + (φ Q.q13 * v ^ 3 + φ Q.q12 * u * v ^ 2 + φ Q.q11 * u ^ 2 * v + φ Q.q10 * u ^ 3)

/-- Coefficients `(d4, d3, d2, d1, d0)` of the restricted binary quartic `Q(1, T, a*T + b)`. -/
def Deg4Form.quarticOnLine {R : Type*} [CommRing R] (Q : Deg4Form R) (a b : R) :
    R × R × R × R × R :=
  let d4 := Q.q4 * a ^ 4 + Q.q3v * a ^ 3 + Q.q22 * a ^ 2 + Q.q13 * a + Q.q04
  let d3 := 4 * Q.q4 * a ^ 3 * b + Q.q3u * a ^ 3 + 3 * Q.q3v * a ^ 2 * b + Q.q21 * a ^ 2
    + 2 * Q.q22 * a * b + Q.q12 * a + Q.q13 * b + Q.q03
  let d2 := 6 * Q.q4 * a ^ 2 * b ^ 2 + 3 * Q.q3u * a ^ 2 * b + 3 * Q.q3v * a * b ^ 2
    + Q.q20 * a ^ 2 + 2 * Q.q21 * a * b + Q.q22 * b ^ 2 + Q.q11 * a + Q.q12 * b + Q.q02
  let d1 := 4 * Q.q4 * a * b ^ 3 + 3 * Q.q3u * a * b ^ 2 + Q.q3v * b ^ 3 + 2 * Q.q20 * a * b
    + Q.q21 * b ^ 2 + Q.q10 * a + Q.q11 * b + Q.q01
  let d0 := Q.q4 * b ^ 4 + Q.q3u * b ^ 3 + Q.q20 * b ^ 2 + Q.q10 * b + Q.q00
  (d4, d3, d2, d1, d0)

/-- Residual quadratic form `C_raw(u, v)` obtained by dividing `Q(1, T, a*T + b)` by `(T - v1)*(T - v2)`. -/
def Deg4Form.rawConic {R : Type*} [CommRing R] (Q : Deg4Form R) (a b v1 v2 : R) : QuadForm2 R :=
  let d := Q.quarticOnLine a b
  let s := v1 + v2
  let p := v1 * v2
  let c2 := d.1
  let c1 := d.2.1 + s * d.1
  let c0 := d.2.2.1 + s * c1 - p * d.1
  ⟨c2, c1, c0⟩

theorem Deg4Form.rawConic_symm {R : Type*} [CommRing R] (Q : Deg4Form R) (a b v1 v2 : R) :
    Q.rawConic a b v1 v2 = Q.rawConic a b v2 v1 := by
  simp only [Deg4Form.rawConic, add_comm v1 v2, mul_comm v1 v2]

/-- Exact universal synthetic division identity in `w` and `(v - v1*u)*(v - v2*u)` whenever the
  two scalar remainders `(r1, r0)` vanish. -/
theorem Deg4Form.eval_eq_line_mul_H_add_B_mul_C {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (Q : Deg4Form R) (a b v1 v2 : R)
    (hr1 : let d := Q.quarticOnLine a b; let C := Q.rawConic a b v1 v2;
      d.2.2.2.1 + (v1 + v2) * C.c0 - (v1 * v2) * C.c1 = 0)
    (hr0 : let d := Q.quarticOnLine a b; let C := Q.rawConic a b v1 v2;
      d.2.2.2.2 - (v1 * v2) * C.c0 = 0)
    (u v w : S) :
    Q.eval φ u v w = (w - φ a * v - φ b * u) * Q.cubicH φ a b u v w +
      (v - φ v1 * u) * (v - φ v2 * u) * (Q.rawConic a b v1 v2).eval φ u v := by
  have hr1S : φ (Q.quarticOnLine a b).2.2.2.1 + φ (v1 + v2) * φ (Q.rawConic a b v1 v2).c0 -
      φ (v1 * v2) * φ (Q.rawConic a b v1 v2).c1 = 0 := by
    have := congrArg φ hr1
    simpa only [map_add, map_sub, map_mul, map_zero] using this
  have hr0S : φ (Q.quarticOnLine a b).2.2.2.2 - φ (v1 * v2) * φ (Q.rawConic a b v1 v2).c0 = 0 := by
    have := congrArg φ hr0
    simpa only [map_sub, map_mul, map_zero] using this
  have hid : Q.eval φ u v w - (w - φ a * v - φ b * u) * Q.cubicH φ a b u v w -
      (v - φ v1 * u) * (v - φ v2 * u) * (Q.rawConic a b v1 v2).eval φ u v =
      (φ (Q.quarticOnLine a b).2.2.2.1 + φ (v1 + v2) * φ (Q.rawConic a b v1 v2).c0 -
        φ (v1 * v2) * φ (Q.rawConic a b v1 v2).c1) * u ^ 3 * v +
      (φ (Q.quarticOnLine a b).2.2.2.2 - φ (v1 * v2) * φ (Q.rawConic a b v1 v2).c0) * u ^ 4 := by
    unfold Deg4Form.eval Deg4Form.cubicH Deg4Form.rawConic Deg4Form.quarticOnLine QuadForm2.eval
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hr1S, hr0S, zero_mul, zero_mul, zero_mul, add_zero] at hid
  linear_combination hid

/-- Coordinate `v(7 * m) = v0 + 7 * m` on a `DiskSpec`. -/
noncomputable def DiskSpec.paramV (S : DiskSpec) (m : ℤ_[7]) : ℤ_[7] :=
  (match S.chart with | .chartXParamY => S.y0 | .chartXParamZ => S.z0 | .chartYParamZ => S.z0) + 7 * m

/-- Coordinate `w(7 * m) = evalPS (7 * m) _ S.implicitPS` on a `DiskSpec`. -/
noncomputable def DiskSpec.paramW (S : DiskSpec) (m : ℤ_[7]) : ℤ_[7] :=
  evalPS (7 * m) (dvd_mul_right 7 m) S.implicitPS

theorem DiskSpec.toUVW_param (S : DiskSpec) (m : ℤ_[7]) :
    toUVW S.chart (S.param m).1 (S.param m).2.1 (S.param m).2.2 = (1, S.paramV m, S.paramW m) := by
  cases hc : S.chart <;>
    simp [toUVW, DiskSpec.param, DiskSpec.xPS, DiskSpec.yPS, DiskSpec.zPS, DiskSpec.coordsFromW,
      DiskSpec.paramV, DiskSpec.paramW, hc, evalPS_C, evalPS_X]

theorem DiskSpec.chartDeg4_param (S : DiskSpec) (m : ℤ_[7]) :
    (chartDeg4 S.chart).eval (RingHom.id ℤ_[7]) 1 (S.paramV m) (S.paramW m) = 0 := by
  have h1 := chartDeg4_eval_eq_qfPoly (RingHom.id ℤ_[7]) S.chart (S.param m).1 (S.param m).2.1 (S.param m).2.2
  rw [S.toUVW_param m] at h1
  exact h1.trans (S.qfPoly_param m)

/-- Monic secant line parameters `(a, b)` for `L_sec(u, v, w) = w - a*v - b*u`. -/
noncomputable def secantA (S : DiskSpec) (m₁ m₀ : ℤ_[7]) : ℤ_[7] := slopeW S m₁ m₀

noncomputable def secantB (S : DiskSpec) (m₁ m₀ : ℤ_[7]) : ℤ_[7] :=
  S.paramW m₀ - secantA S m₁ m₀ * S.paramV m₀

theorem secantA_symm (S : DiskSpec) (m₁ m₀ : ℤ_[7]) : secantA S m₁ m₀ = secantA S m₀ m₁ :=
  slopeW_symm S m₁ m₀

theorem secant_incidence_left (S : DiskSpec) (m₁ m₀ : ℤ_[7]) :
    secantA S m₁ m₀ * S.paramV m₁ + secantB S m₁ m₀ = S.paramW m₁ := by
  unfold secantB secantA
  have hdv : S.paramV m₁ - S.paramV m₀ = 7 * (m₁ - m₀) := by
    cases hc : S.chart <;> simp [DiskSpec.paramV, hc] <;> ring
  have hdw := w_sub_eq_seven_mul_slopeW S m₁ m₀
  change S.paramW m₁ - S.paramW m₀ = 7 * (m₁ - m₀) * slopeW S m₁ m₀ at hdw
  linear_combination slopeW S m₁ m₀ * hdv - hdw

theorem secant_incidence_right (S : DiskSpec) (m₁ m₀ : ℤ_[7]) :
    secantA S m₁ m₀ * S.paramV m₀ + secantB S m₁ m₀ = S.paramW m₀ := by
  unfold secantB; ring

theorem secantB_symm (S : DiskSpec) (m₁ m₀ : ℤ_[7]) : secantB S m₁ m₀ = secantB S m₀ m₁ := by
  have h1 := secant_incidence_left S m₁ m₀
  have h2 := secant_incidence_right S m₀ m₁
  rw [secantA_symm S m₀ m₁] at h2
  linear_combination h1 - h2

/-- Secant line linear form `w - a*v - b*u` evaluated via any ring hom `φ : ℤ_[7] →+* R`. -/
noncomputable def secantLineHom {R : Type*} [CommRing R] (φ : ℤ_[7] →+* R)
    (S : DiskSpec) (m₁ m₀ : ℤ_[7]) (x y z : R) : R :=
  let uvw := toUVW S.chart x y z
  uvw.2.2 - φ (secantA S m₁ m₀) * uvw.2.1 - φ (secantB S m₁ m₀) * uvw.1

theorem secantLineHom_symm {R : Type*} [CommRing R] (φ : ℤ_[7] →+* R)
    (S : DiskSpec) (m₁ m₀ : ℤ_[7]) (x y z : R) :
    secantLineHom φ S m₁ m₀ x y z = secantLineHom φ S m₀ m₁ x y z := by
  simp only [secantLineHom, secantA_symm S m₁ m₀, secantB_symm S m₁ m₀]

/-- Residual conic `C_raw` for the secant line through `S.param m₁` and `S.param m₀`. -/
noncomputable def rawConic (S : DiskSpec) (m₁ m₀ : ℤ_[7]) : QuadForm2 ℤ_[7] :=
  (chartDeg4 S.chart).rawConic (secantA S m₁ m₀) (secantB S m₁ m₀) (S.paramV m₁) (S.paramV m₀)

theorem rawConic_symm (S : DiskSpec) (m₁ m₀ : ℤ_[7]) : rawConic S m₁ m₀ = rawConic S m₀ m₁ := by
  unfold rawConic
  rw [secantA_symm S m₁ m₀, secantB_symm S m₁ m₀, Deg4Form.rawConic_symm]

/-- Both synthetic-division remainders vanish identically for ALL `m₁, m₀ ∈ ℤ_[7]` (including `m₁ = m₀`!). -/
theorem rawConic_rem_zero (S : DiskSpec) (m₁ m₀ : ℤ_[7]) :
    let Q := chartDeg4 S.chart
    let a := secantA S m₁ m₀
    let b := secantB S m₁ m₀
    let v1 := S.paramV m₁
    let v2 := S.paramV m₀
    let d := Q.quarticOnLine a b
    let C := Q.rawConic a b v1 v2
    d.2.2.2.1 + (v1 + v2) * C.c0 - (v1 * v2) * C.c1 = 0 ∧
    d.2.2.2.2 - (v1 * v2) * C.c0 = 0 := by
  dsimp only
  set Q := chartDeg4 S.chart
  set a := secantA S m₁ m₀
  set b := secantB S m₁ m₀
  set v1 := S.paramV m₁
  set v2 := S.paramV m₀
  set d := Q.quarticOnLine a b
  set C := Q.rawConic a b v1 v2
  set r1 := d.2.2.2.1 + (v1 + v2) * C.c0 - (v1 * v2) * C.c1
  set r0 := d.2.2.2.2 - (v1 * v2) * C.c0
  have hev : ∀ t : ℤ_[7],
      Q.eval (RingHom.id ℤ_[7]) 1 t (a * t + b) =
        (t - v1) * (t - v2) * C.eval (RingHom.id ℤ_[7]) 1 t + r1 * t + r0 := fun t => by
    dsimp only [r1, r0, C, d, Deg4Form.eval, Deg4Form.rawConic, Deg4Form.quarticOnLine, QuadForm2.eval]
    simp only [RingHom.id_apply]; ring
  have h1 : r1 * v1 + r0 = 0 := by
    have hq := S.chartDeg4_param m₁
    rw [← secant_incidence_left S m₁ m₀] at hq
    have he := hev v1
    rw [hq, sub_self, zero_mul, zero_mul, zero_add] at he
    exact he.symm
  have h2 : r1 * v2 + r0 = 0 := by
    have hq := S.chartDeg4_param m₀
    rw [← secant_incidence_right S m₁ m₀] at hq
    have he := hev v2
    rw [hq, sub_self, mul_zero, zero_mul, zero_add] at he
    exact he.symm
  by_cases hne : m₁ ≠ m₀
  · have hvne : v1 - v2 ≠ 0 := by
      have hdv : v1 - v2 = 7 * (m₁ - m₀) := by
        cases hc : S.chart <;> simp [v1, v2, DiskSpec.paramV, hc] <;> ring
      rw [hdv]
      have h7ne : (7 : ℤ_[7]) ≠ 0 := by
        intro h0; have := congrArg (fun z : ℤ_[7] => (z : ℚ_[7])) h0; norm_num at this
      exact mul_ne_zero h7ne (sub_ne_zero.mpr hne)
    have hr1_mul : r1 * (v1 - v2) = 0 := by linear_combination h1 - h2
    have hr1 : r1 = 0 := (mul_eq_zero.mp hr1_mul).resolve_right hvne
    have hr0 : r0 = 0 := by rw [hr1, zero_mul, zero_add] at h1; exact h1
    exact ⟨hr1, hr0⟩
  · push Not at hne
    subst hne
    -- On the diagonal m₁ = m₀, differentiate Q(1, T, a*T + b) at T = v1!
    have hderiv_poly :
        (4 * Q.q4 * (a * v1 + b) ^ 3 + 3 * (Q.q3u + Q.q3v * v1) * (a * v1 + b) ^ 2 +
          2 * (Q.q22 * v1 ^ 2 + Q.q21 * v1 + Q.q20) * (a * v1 + b) +
          (Q.q13 * v1 ^ 3 + Q.q12 * v1 ^ 2 + Q.q11 * v1 + Q.q10)) * a +
        (Q.q3v * (a * v1 + b) ^ 3 + (2 * Q.q22 * v1 + Q.q21) * (a * v1 + b) ^ 2 +
          (3 * Q.q13 * v1 ^ 2 + 2 * Q.q12 * v1 + Q.q11) * (a * v1 + b) +
          (4 * Q.q04 * v1 ^ 3 + 3 * Q.q03 * v1 ^ 2 + 2 * Q.q02 * v1 + Q.q01)) = r1 := by
      dsimp only [r1, C, d, Deg4Form.rawConic, Deg4Form.quarticOnLine]
      have hv : v2 = v1 := rfl
      rw [hv]; ring
    have ha_eq : a = evalPS (7 * m₁) (dvd_mul_right 7 m₁) (derivPS S.implicitPS) :=
      slopeW_diag S m₁
    have hrel0 := derivPS_implicitPS_eq S
    have hw_eq : a * v1 + b = S.paramW m₁ := secant_incidence_left S m₁ m₁
    have hpx := S.toUVW_param m₁
    have hr1 : r1 = 0 := by
      rw [← hderiv_poly, hw_eq]
      cases hc : S.chart <;>
        simp only [Q, chartDeg4, hc] at hrel0 hpx ⊢
      · have hrel := congrArg (evalPS (7 * m₁) (dvd_mul_right 7 m₁)) hrel0
        have h1' : S.param m₁ = (1, v1, S.paramW m₁) := by
          simpa [toUVW, hc] using hpx
        rw [map_add, map_mul, Stage2.map_qfDz, Stage2.map_qfDy, map_zero] at hrel
        change qfDz (S.param m₁).1 (S.param m₁).2.1 (S.param m₁).2.2 *
            evalPS (7 * m₁) (dvd_mul_right 7 m₁) (derivPS S.implicitPS) +
            qfDy (S.param m₁).1 (S.param m₁).2.1 (S.param m₁).2.2 = 0 at hrel
        rw [h1', ← ha_eq] at hrel
        unfold qfDz qfDy at hrel
        linear_combination hrel
      · have hrel := congrArg (evalPS (7 * m₁) (dvd_mul_right 7 m₁)) hrel0
        have h1' : (S.param m₁).1 = 1 ∧ (S.param m₁).2.2 = v1 ∧ (S.param m₁).2.1 = S.paramW m₁ := by
          simp only [toUVW, Prod.mk.injEq] at hpx
          exact ⟨hpx.1, hpx.2.1, hpx.2.2⟩
        rw [map_add, map_mul, Stage2.map_qfDy, Stage2.map_qfDz, map_zero] at hrel
        change qfDy (S.param m₁).1 (S.param m₁).2.1 (S.param m₁).2.2 *
            evalPS (7 * m₁) (dvd_mul_right 7 m₁) (derivPS S.implicitPS) +
            qfDz (S.param m₁).1 (S.param m₁).2.1 (S.param m₁).2.2 = 0 at hrel
        rw [h1'.1, h1'.2.1, h1'.2.2, ← ha_eq] at hrel
        unfold qfDy qfDz at hrel
        linear_combination hrel
      · have hrel := congrArg (evalPS (7 * m₁) (dvd_mul_right 7 m₁)) hrel0
        have h1' : (S.param m₁).2.1 = 1 ∧ (S.param m₁).2.2 = v1 ∧ (S.param m₁).1 = S.paramW m₁ := by
          simp only [toUVW, Prod.mk.injEq] at hpx
          exact ⟨hpx.1, hpx.2.1, hpx.2.2⟩
        rw [map_add, map_mul, Stage2.map_qfDx, Stage2.map_qfDz, map_zero] at hrel
        change qfDx (S.param m₁).1 (S.param m₁).2.1 (S.param m₁).2.2 *
            evalPS (7 * m₁) (dvd_mul_right 7 m₁) (derivPS S.implicitPS) +
            qfDz (S.param m₁).1 (S.param m₁).2.1 (S.param m₁).2.2 = 0 at hrel
        rw [h1'.1, h1'.2.1, h1'.2.2, ← ha_eq] at hrel
        unfold qfDx qfDz at hrel
        linear_combination hrel
    have hr0 : r0 = 0 := by rw [hr1, zero_mul, zero_add] at h1; exact h1
    exact ⟨hr1, hr0⟩

/-- Universal exact secant decomposition of `qfPoly` over ANY ring hom `φ : ℤ_[7] →+* R`. -/
theorem qfPoly_eq_secant_mul_H_add_B_mul_C {R : Type*} [CommRing R] (φ : ℤ_[7] →+* R)
    (S : DiskSpec) (m₁ m₀ : ℤ_[7]) (x y z : R) :
    let uvw := toUVW S.chart x y z
    qfPoly x y z =
      secantLineHom φ S m₁ m₀ x y z *
        (chartDeg4 S.chart).cubicH φ (secantA S m₁ m₀) (secantB S m₁ m₀) uvw.1 uvw.2.1 uvw.2.2 +
      (uvw.2.1 - φ (S.paramV m₁) * uvw.1) * (uvw.2.1 - φ (S.paramV m₀) * uvw.1) *
        (rawConic S m₁ m₀).eval φ uvw.1 uvw.2.1 := by
  rcases rawConic_rem_zero S m₁ m₀ with ⟨hr1, hr0⟩
  rw [← chartDeg4_eval_eq_qfPoly φ S.chart x y z]
  exact Deg4Form.eval_eq_line_mul_H_add_B_mul_C φ (chartDeg4 S.chart)
    (secantA S m₁ m₀) (secantB S m₁ m₀) (S.paramV m₁) (S.paramV m₀) hr1 hr0 _ _ _

/-- Polynomial-ring specialization of `qfPoly_eq_secant_mul_H_add_B_mul_C` (matches `cocycle_poly_identity_universal`!). -/
theorem rawConic_poly_factor (S : DiskSpec) (m₁ m₀ : ℤ_[7]) :
    (chartDeg4 S.chart).eval Polynomial.C 1 Polynomial.X
        (Polynomial.C (secantA S m₁ m₀) * Polynomial.X + Polynomial.C (secantB S m₁ m₀)) =
      (Polynomial.X - Polynomial.C (S.paramV m₁)) * (Polynomial.X - Polynomial.C (S.paramV m₀)) *
        (rawConic S m₁ m₀).eval Polynomial.C 1 Polynomial.X := by
  rcases rawConic_rem_zero S m₁ m₀ with ⟨hr1, hr0⟩
  have h := Deg4Form.eval_eq_line_mul_H_add_B_mul_C Polynomial.C (chartDeg4 S.chart)
    (secantA S m₁ m₀) (secantB S m₁ m₀) (S.paramV m₁) (S.paramV m₀) hr1 hr0
    1 Polynomial.X (Polynomial.C (secantA S m₁ m₀) * Polynomial.X + Polynomial.C (secantB S m₁ m₀))
  have h0 : (Polynomial.C (secantA S m₁ m₀) * Polynomial.X + Polynomial.C (secantB S m₁ m₀)) -
      Polynomial.C (secantA S m₁ m₀) * Polynomial.X - Polynomial.C (secantB S m₁ m₀) * 1 = 0 := by ring
  rw [h0, zero_mul, zero_add] at h
  simpa only [rawConic, mul_one] using h

/-! ### Invertibility of `secantLine` at Infinity (`L_1 = 0`) on ALL 11 Disks -/

/-- Exact mod `7` reduction of `(v0, w0, a0, b0)` for each of the 11 disks. -/
def diskMod7Coords (Q : Disk11) : ZMod 7 × ZMod 7 × ZMod 7 :=
  let c := ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7)
  (c (diskX5 Q).c0, c (diskY5 Q).c0, c (diskZ5 Q).c0)

def diskMod7Slope (Q : Disk11) : ZMod 7 :=
  ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (diskW5 Q).c1

theorem toZMod_diskSpec_coords (Q : Disk11) :
    PadicInt.toZMod (diskSpec Q).x0 = (diskMod7Coords Q).1 ∧
    PadicInt.toZMod (diskSpec Q).y0 = (diskMod7Coords Q).2.1 ∧
    PadicInt.toZMod (diskSpec Q).z0 = (diskMod7Coords Q).2.2 := by
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  rcases (diskSpec Q).coeff0_coords with ⟨cx, cy, cz⟩
  have hx0 : PadicInt.toZModPow 5 (PowerSeries.coeff 0 (diskSpec Q).xPS) = (diskX5 Q).c0 := congrArg ModSer5.c0 hx
  have hy0 : PadicInt.toZModPow 5 (PowerSeries.coeff 0 (diskSpec Q).yPS) = (diskY5 Q).c0 := congrArg ModSer5.c0 hy
  have hz0 : PadicInt.toZModPow 5 (PowerSeries.coeff 0 (diskSpec Q).zPS) = (diskZ5 Q).c0 := congrArg ModSer5.c0 hz
  refine ⟨?_, ?_, ?_⟩
  · rw [← cx, ← toZMod_comp_toZModPow 5 (by norm_num), hx0]; rfl
  · rw [← cy, ← toZMod_comp_toZModPow 5 (by norm_num), hy0]; rfl
  · rw [← cz, ← toZMod_comp_toZModPow 5 (by norm_num), hz0]; rfl

theorem toZMod_secantA (Q : Disk11) (m₁ m₀ : ℤ_[7]) :
    PadicInt.toZMod (secantA (diskSpec Q) m₁ m₀) = diskMod7Slope Q := by
  rw [secantA, toZMod_slopeW, ← toZMod_comp_toZModPow 5 (by norm_num)]
  have hw : PadicInt.toZModPow 5 (PowerSeries.coeff 1 (diskSpec Q).implicitPS) = (diskW5 Q).c1 :=
    congrArg ModSer5.c1 (toModSer5_implicitPS Q)
  rw [hw]; rfl

theorem toZMod_paramV (Q : Disk11) (m : ℤ_[7]) :
    PadicInt.toZMod ((diskSpec Q).paramV m) =
      (toUVW (diskSpec Q).chart (diskMod7Coords Q).1 (diskMod7Coords Q).2.1 (diskMod7Coords Q).2.2).2.1 := by
  rcases toZMod_diskSpec_coords Q with ⟨hx, hy, hz⟩
  have h7 : PadicInt.toZMod (7 : ℤ_[7]) = 0 := by
    rw [toZMod_eq_zero_iff_dvd_seven]
  cases hc : (diskSpec Q).chart <;>
    simp [DiskSpec.paramV, toUVW, hc, h7, hy, hz]

theorem toZMod_paramW (Q : Disk11) (m : ℤ_[7]) :
    PadicInt.toZMod ((diskSpec Q).paramW m) =
      (toUVW (diskSpec Q).chart (diskMod7Coords Q).1 (diskMod7Coords Q).2.1 (diskMod7Coords Q).2.2).2.2 := by
  rcases toZMod_diskSpec_coords Q with ⟨hx, hy, hz⟩
  rcases (diskSpec Q).coeff0_coords with ⟨cx, cy, cz⟩
  rw [DiskSpec.paramW, toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff]
  cases hc : (diskSpec Q).chart <;>
    simp only [DiskSpec.xPS, DiskSpec.yPS, DiskSpec.zPS, DiskSpec.coordsFromW, hc] at cx cy cz <;>
    simp only [toUVW, cx, cy, cz, hx, hy, hz]

theorem toZMod_secantB (Q : Disk11) (m₁ m₀ : ℤ_[7]) :
    PadicInt.toZMod (secantB (diskSpec Q) m₁ m₀) =
      let uvw := toUVW (diskSpec Q).chart (diskMod7Coords Q).1 (diskMod7Coords Q).2.1 (diskMod7Coords Q).2.2
      uvw.2.2 - diskMod7Slope Q * uvw.2.1 := by
  rw [secantB, map_sub, map_mul, toZMod_paramW, toZMod_secantA, toZMod_paramV]

theorem toAInfF7_inf_coords :
    toAInfF7 xSer2Z7.s0 = ⟨0, 1, 0, 0⟩ ∧
    toAInfF7 ySer2Z7.s0 = ⟨1, 0, 0, 0⟩ ∧
    toAInfF7 zSer2Z7.s0 = ⟨6, 6, 0, 0⟩ := by
  have hq : ∀ (a : AInfZ7) (b : AInfQ7), AInfZ7.coeQ7 a = b →
      ∀ (k0 k1 k2 k3 : ℤ),
      b = ⟨(k0 : ℚ_[7]), (k1 : ℚ_[7]), (k2 : ℚ_[7]), (k3 : ℚ_[7])⟩ →
      toAInfF7 a = ⟨(k0 : ZMod 7), (k1 : ZMod 7), (k2 : ZMod 7), (k3 : ZMod 7)⟩ := by
    intro a b hab k0 k1 k2 k3 hb
    have h0 : a.c0 = k0 := PadicInt.coe_inj.mp ((congrArg AInfQ7.c0 (hab.trans hb)).trans (PadicInt.coe_intCast k0).symm)
    have h1 : a.c1 = k1 := PadicInt.coe_inj.mp ((congrArg AInfQ7.c1 (hab.trans hb)).trans (PadicInt.coe_intCast k1).symm)
    have h2 : a.c2 = k2 := PadicInt.coe_inj.mp ((congrArg AInfQ7.c2 (hab.trans hb)).trans (PadicInt.coe_intCast k2).symm)
    have h3 : a.c3 = k3 := PadicInt.coe_inj.mp ((congrArg AInfQ7.c3 (hab.trans hb)).trans (PadicInt.coe_intCast k3).symm)
    simp [toAInfF7, h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · refine hq xSer2Z7.s0 (ofAInfQ7 xSer.s0) (coeQ7_ofAInfZ7 xSer.s0 isZ7Integral_xSer.1) 0 1 0 0 ?_
    apply AInfQ7.ext <;> simp [ofAInfQ7, xSer, uSer]
  · refine hq ySer2Z7.s0 (ofAInfQ7 ySer.s0) (coeQ7_ofAInfZ7 ySer.s0 isZ7Integral_ySer.1) 1 0 0 0 ?_
    apply AInfQ7.ext <;> simp [ofAInfQ7, ySer]
  · have hz := hq zSer2Z7.s0 (ofAInfQ7 zSer.s0) (coeQ7_ofAInfZ7 zSer.s0 isZ7Integral_zSer.1) (-1) (-1) 0 0 (by
      apply AInfQ7.ext <;> simp [ofAInfQ7, zSer, uSer, Ser5.varS])
    exact hz.trans (by decide)

/-- The secant line `secantLineHom` evaluated at `L_1 = 0` is a UNIT in `Ser2Z7` on ALL 11 disks! -/
theorem secantLine_inf_ne_zero (Q : Disk11) (m₁ m₀ : ℤ_[7]) :
    toAInfF7 (secantLineHom Ser2Z7.ofZ7Hom (diskSpec Q) m₁ m₀ xSer2Z7 ySer2Z7 zSer2Z7).s0 ≠ ⟨0, 0, 0, 0⟩ := by
  rcases toAInfF7_inf_coords with ⟨hx, hy, hz⟩
  have hof : ∀ c : ℤ_[7], toAInfF7 (Ser2Z7.ofZ7Hom c).s0 = ⟨PadicInt.toZMod c, 0, 0, 0⟩ := fun c => by
    simp [ser2Z7_ofZ7Hom_apply, Ser2Z7.ofZ7, Ser2Z7.ofAInf, AInfZ7.ofZ7, toAInfF7]
  have hsub : ∀ a b : AInfZ7, toAInfF7 (a - b) =
      ⟨(toAInfF7 a).c0 - (toAInfF7 b).c0, (toAInfF7 a).c1 - (toAInfF7 b).c1,
       (toAInfF7 a).c2 - (toAInfF7 b).c2, (toAInfF7 a).c3 - (toAInfF7 b).c3⟩ := fun _ _ => by
    simp [toAInfF7]
  have ha := toZMod_secantA Q m₁ m₀
  have hb := toZMod_secantB Q m₁ m₀
  unfold secantLineHom
  simp only [Ser2Z7.sub_s0, Ser2Z7.mul_s0, hsub, toAInfF7_mul, hof, ha, hb]
  cases Q <;>
    simp only [diskSpec, toUVW, hx, hy, hz, diskMod7Coords, diskMod7Slope] <;>
    decide

/-- Normalized conic `cNorm = (-S.sign * 7 * (m₁ - m₀)) • rawConic`. -/
noncomputable def normConic (S : DiskSpec) (m₁ m₀ : ℤ_[7]) : QuadForm2 ℤ_[7] :=
  let sc := -S.sign * (7 * (m₁ - m₀))
  let C := rawConic S m₁ m₀
  ⟨sc * C.c2, sc * C.c1, sc * C.c0⟩

theorem normConic_eval {R : Type*} [CommRing R] (φ : ℤ_[7] →+* R)
    (S : DiskSpec) (m₁ m₀ : ℤ_[7]) (u v : R) :
    (normConic S m₁ m₀).eval φ u v =
      φ (-S.sign * (7 * (m₁ - m₀))) * (rawConic S m₁ m₀).eval φ u v := by
  simp only [normConic, QuadForm2.eval, map_mul]; ring

/-- Infinity pairing `h_inf(j) = cupInf2Z7 ((C_norm / L_sec) * omega_unit_inf) j` in `ℤ_[7]`. -/
noncomputable def hInfCoeffs (Q : Disk11) (m₁ m₀ : ℤ_[7]) (j : Fin 3) : ℤ_[7] :=
  let S := diskSpec Q
  let uvw := toUVW S.chart xSer2Z7 ySer2Z7 zSer2Z7
  let cSer := (normConic S m₁ m₀).eval Ser2Z7.ofZ7Hom uvw.1 uvw.2.1
  let lSer := secantLineHom Ser2Z7.ofZ7Hom S m₁ m₀ xSer2Z7 ySer2Z7 zSer2Z7
  cupInf2Z7 (cSer * Ser2Z7.inv lSer (secantLine_inf_ne_zero Q m₁ m₀) * invDQSer2Z7) j

/-- Holomorphic `W`-normalization coefficients `h_j = h_inf(j) - (intEta Q j m₁ - intEta Q j m₀)`. -/
noncomputable def hCoeffs (Q : Disk11) (m₁ m₀ : ℤ_[7]) (j : Fin 3) : ℤ_[7] :=
  hInfCoeffs Q m₁ m₀ j - (intEta Q j m₁ - intEta Q j m₀)

/-- Exact data packaging a normalized third-kind differential `ω^{(W)}_{R-P}` on `Q_f(ℤ_[7])`. -/
structure ThirdKindData where
  chart : DiskChart
  cNorm : QuadForm2 ℤ_[7]
  lA : ℤ_[7]
  lB : ℤ_[7]
  hCoeffs : Fin 3 → ℤ_[7]

theorem ThirdKindData.ext {x y : ThirdKindData} (h1 : x.chart = y.chart) (h2 : x.cNorm = y.cNorm) (h3 : x.lA = y.lA) (h4 : x.lB = y.lB) (h5 : x.hCoeffs = y.hCoeffs) : x = y := by
  cases x; cases y; cases h1; cases h2; cases h3; cases h4; cases h5; rfl

/-- Linear-form coefficients `(lx, ly, lz)` of the secant line `lx*X + ly*Y + lz*Z = w - lA*v - lB*u`. -/
noncomputable def ThirdKindData.lSecant (d : ThirdKindData) : ℤ_[7] × ℤ_[7] × ℤ_[7] :=
  fromUVW d.chart (-d.lB) (-d.lA) 1

/-- Negating a third-kind differential negates `cNorm` and `hCoeffs`, keeping the secant line fixed. -/
noncomputable instance : Neg ThirdKindData where
  neg d := ⟨d.chart, ⟨-d.cNorm.c2, -d.cNorm.c1, -d.cNorm.c0⟩, d.lA, d.lB, fun j => -d.hCoeffs j⟩

/-- Uniform construction of `ω^{(W)}_{R-P}` on ANY of the 11 disks `Q : Disk11`. -/
noncomputable def thirdKindDataAll (Q : Disk11) (m₁ m₀ : ℤ_[7]) : ThirdKindData :=
  ⟨(diskSpec Q).chart, normConic (diskSpec Q) m₁ m₀,
   secantA (diskSpec Q) m₁ m₀, secantB (diskSpec Q) m₁ m₀, hCoeffs Q m₁ m₀⟩

/-- Exact third-kind differential `ω^{(W)}_{R-P}` on any good disk `Q ≠ V3`. -/
noncomputable def thirdKindData (Q : Disk11) (_hQ : IsGoodDisk Q) (m₁ m₀ : ℤ_[7]) : ThirdKindData :=
  thirdKindDataAll Q m₁ m₀

theorem thirdKindDataAll_self (Q : Disk11) (m : ℤ_[7]) :
    (thirdKindDataAll Q m m).cNorm = ⟨0, 0, 0⟩ ∧ ∀ j, (thirdKindDataAll Q m m).hCoeffs j = 0 := by
  constructor
  · simp [thirdKindDataAll, normConic]
  · intro j
    have hinf0 : hInfCoeffs Q m m j = 0 := by
      unfold hInfCoeffs
      dsimp only
      rw [normConic_eval]
      simp [cupInf2Z7_zero]
    simp [thirdKindDataAll, hCoeffs, hinf0]

theorem thirdKindData_self (Q : Disk11) (hQ : IsGoodDisk Q) (m : ℤ_[7]) :
    (thirdKindData Q hQ m m).cNorm = ⟨0, 0, 0⟩ ∧ ∀ j, (thirdKindData Q hQ m m).hCoeffs j = 0 :=
  thirdKindDataAll_self Q m

theorem thirdKindDataAll_swap (Q : Disk11) (m₁ m₀ : ℤ_[7]) :
    thirdKindDataAll Q m₀ m₁ = -thirdKindDataAll Q m₁ m₀ := by
  have hc : normConic (diskSpec Q) m₀ m₁ =
      ⟨-(normConic (diskSpec Q) m₁ m₀).c2, -(normConic (diskSpec Q) m₁ m₀).c1, -(normConic (diskSpec Q) m₁ m₀).c0⟩ := by
    unfold normConic
    rw [rawConic_symm (diskSpec Q) m₀ m₁]
    simp only [QuadForm2.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  have hinf : ∀ j, hInfCoeffs Q m₀ m₁ j = -hInfCoeffs Q m₁ m₀ j := fun j => by
    unfold hInfCoeffs
    dsimp only
    rw [normConic_eval, normConic_eval, rawConic_symm (diskSpec Q) m₀ m₁]
    have hL : secantLineHom Ser2Z7.ofZ7Hom (diskSpec Q) m₀ m₁ xSer2Z7 ySer2Z7 zSer2Z7 =
        secantLineHom Ser2Z7.ofZ7Hom (diskSpec Q) m₁ m₀ xSer2Z7 ySer2Z7 zSer2Z7 :=
      secantLineHom_symm _ _ _ _ _ _ _
    have hinv : Ser2Z7.inv (secantLineHom Ser2Z7.ofZ7Hom (diskSpec Q) m₀ m₁ xSer2Z7 ySer2Z7 zSer2Z7)
          (secantLine_inf_ne_zero Q m₀ m₁) =
        Ser2Z7.inv (secantLineHom Ser2Z7.ofZ7Hom (diskSpec Q) m₁ m₀ xSer2Z7 ySer2Z7 zSer2Z7)
          (secantLine_inf_ne_zero Q m₁ m₀) := by
      set L := secantLineHom Ser2Z7.ofZ7Hom (diskSpec Q) m₁ m₀ xSer2Z7 ySer2Z7 zSer2Z7
      have h1 : L * Ser2Z7.inv (secantLineHom Ser2Z7.ofZ7Hom (diskSpec Q) m₀ m₁ xSer2Z7 ySer2Z7 zSer2Z7)
          (secantLine_inf_ne_zero Q m₀ m₁) = 1 := by
        rw [← hL]; exact Ser2Z7.mul_inv _ _
      calc Ser2Z7.inv (secantLineHom Ser2Z7.ofZ7Hom (diskSpec Q) m₀ m₁ xSer2Z7 ySer2Z7 zSer2Z7)
              (secantLine_inf_ne_zero Q m₀ m₁)
          = (Ser2Z7.inv L (secantLine_inf_ne_zero Q m₁ m₀) * L) *
              Ser2Z7.inv (secantLineHom Ser2Z7.ofZ7Hom (diskSpec Q) m₀ m₁ xSer2Z7 ySer2Z7 zSer2Z7)
                (secantLine_inf_ne_zero Q m₀ m₁) := by rw [Ser2Z7.inv_mul, one_mul]
        _ = Ser2Z7.inv L (secantLine_inf_ne_zero Q m₁ m₀) * 1 := by rw [mul_assoc, h1]
        _ = Ser2Z7.inv L (secantLine_inf_ne_zero Q m₁ m₀) := mul_one _
    rw [hinv, show -(diskSpec Q).sign * (7 * (m₀ - m₁)) = -(-(diskSpec Q).sign * (7 * (m₁ - m₀))) by ring,
      map_neg, neg_mul, neg_mul, neg_mul, cupInf2Z7_neg]
  apply ThirdKindData.ext
  · rfl
  · exact hc
  · exact secantA_symm (diskSpec Q) m₀ m₁
  · exact secantB_symm (diskSpec Q) m₀ m₁
  · funext j
    change hCoeffs Q m₀ m₁ j = -hCoeffs Q m₁ m₀ j
    simp only [hCoeffs, hinf]; ring

theorem thirdKindData_swap (Q : Disk11) (hQ : IsGoodDisk Q) (m₁ m₀ : ℤ_[7]) :
    thirdKindData Q hQ m₀ m₁ = -thirdKindData Q hQ m₁ m₀ :=
  thirdKindDataAll_swap Q m₁ m₀

theorem seven_dvd_thirdKindDataAll (Q : Disk11) (m₁ m₀ : ℤ_[7]) :
    (7 : ℤ_[7]) ∣ (thirdKindDataAll Q m₁ m₀).cNorm.c2 ∧
    (7 : ℤ_[7]) ∣ (thirdKindDataAll Q m₁ m₀).cNorm.c1 ∧
    (7 : ℤ_[7]) ∣ (thirdKindDataAll Q m₁ m₀).cNorm.c0 ∧
    ∀ j, (7 : ℤ_[7]) ∣ (thirdKindDataAll Q m₁ m₀).hCoeffs j := by
  have hsc : (7 : ℤ_[7]) ∣ (-(diskSpec Q).sign * (7 * (m₁ - m₀))) :=
    ⟨-(diskSpec Q).sign * (m₁ - m₀), by ring⟩
  refine ⟨dvd_mul_of_dvd_left hsc _, dvd_mul_of_dvd_left hsc _, dvd_mul_of_dvd_left hsc _, fun j => ?_⟩
  change (7 : ℤ_[7]) ∣ hCoeffs Q m₁ m₀ j
  unfold hCoeffs hInfCoeffs
  dsimp only
  rw [normConic_eval, mul_assoc, mul_assoc]
  change (7 : ℤ_[7]) ∣ cupInf2Z7 (Ser2Z7.ofZ7 (-(diskSpec Q).sign * (7 * (m₁ - m₀))) * _) j - _
  rw [cupInf2Z7_ofZ7_mul]
  exact dvd_sub (dvd_mul_of_dvd_left hsc _) (dvd_sub (seven_dvd_intEta Q j m₁) (seven_dvd_intEta Q j m₀))

theorem seven_dvd_thirdKindData (Q : Disk11) (hQ : IsGoodDisk Q) (m₁ m₀ : ℤ_[7]) :
    (7 : ℤ_[7]) ∣ (thirdKindData Q hQ m₁ m₀).cNorm.c2 ∧
    (7 : ℤ_[7]) ∣ (thirdKindData Q hQ m₁ m₀).cNorm.c1 ∧
    (7 : ℤ_[7]) ∣ (thirdKindData Q hQ m₁ m₀).cNorm.c0 ∧
    ∀ j, (7 : ℤ_[7]) ∣ (thirdKindData Q hQ m₁ m₀).hCoeffs j :=
  seven_dvd_thirdKindDataAll Q m₁ m₀

/-! ## Section 2: Dual-Chart Pullback, `pairThirdKind`, and Full Cocycle Identities -/

/-- Decidable check whether `L_tan(Q₁)(Q₂) ≢ 0 (mod 7)` (true for 97/110 disjoint pairs). -/
noncomputable def tanLineNonzeroMod7 (Q₁ Q₂ : Disk11) : Bool :=
  let c1 := (diskSpec Q₁).chart
  let uvw1 := toUVW c1 (diskMod7Coords Q₁).1 (diskMod7Coords Q₁).2.1 (diskMod7Coords Q₁).2.2
  let a := diskMod7Slope Q₁
  let b := uvw1.2.2 - a * uvw1.2.1
  let uvw2 := toUVW c1 (diskMod7Coords Q₂).1 (diskMod7Coords Q₂).2.1 (diskMod7Coords Q₂).2.2
  decide (uvw2.2.2 - a * uvw2.2.1 - b * uvw2.1 ≠ 0)

theorem isUnit_secantLinePS_of_tanLineNonzero (Q₁ Q₂ : Disk11)
    (htan : tanLineNonzeroMod7 Q₁ Q₂ = true) (m₁ m₀ : ℤ_[7]) :
    IsUnit (secantLineHom PowerSeries.C (diskSpec Q₁) m₁ m₀
      (diskSpec Q₂).xPS (diskSpec Q₂).yPS (diskSpec Q₂).zPS) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_toZMod_ne_zero]
  rcases (diskSpec Q₂).coeff0_coords with ⟨hx2, hy2, hz2⟩
  rcases toZMod_diskSpec_coords Q₂ with ⟨hx2m, hy2m, hz2m⟩
  have hcc : PowerSeries.constantCoeff (secantLineHom PowerSeries.C (diskSpec Q₁) m₁ m₀
      (diskSpec Q₂).xPS (diskSpec Q₂).yPS (diskSpec Q₂).zPS) =
      secantLineHom (RingHom.id ℤ_[7]) (diskSpec Q₁) m₁ m₀
        (diskSpec Q₂).x0 (diskSpec Q₂).y0 (diskSpec Q₂).z0 := by
    cases hc : (diskSpec Q₁).chart <;>
      simp [secantLineHom, toUVW, hc, ← PowerSeries.coeff_zero_eq_constantCoeff, hx2, hy2, hz2]
  rw [hcc]
  have hmod : PadicInt.toZMod (secantLineHom (RingHom.id ℤ_[7]) (diskSpec Q₁) m₁ m₀
      (diskSpec Q₂).x0 (diskSpec Q₂).y0 (diskSpec Q₂).z0) =
      let c1 := (diskSpec Q₁).chart
      let uvw1 := toUVW c1 (diskMod7Coords Q₁).1 (diskMod7Coords Q₁).2.1 (diskMod7Coords Q₁).2.2
      let a := diskMod7Slope Q₁
      let b := uvw1.2.2 - a * uvw1.2.1
      let uvw2 := toUVW c1 (diskMod7Coords Q₂).1 (diskMod7Coords Q₂).2.1 (diskMod7Coords Q₂).2.2
      uvw2.2.2 - a * uvw2.2.1 - b * uvw2.1 := by
    have ha := toZMod_secantA Q₁ m₁ m₀
    have hb := toZMod_secantB Q₁ m₁ m₀
    cases hc : (diskSpec Q₁).chart <;>
      simp [secantLineHom, toUVW, hc, map_sub, map_mul, ha, hb, hx2m, hy2m, hz2m]
  rw [hmod]
  simpa [tanLineNonzeroMod7] using htan

theorem isUnit_BfactorPS_of_not_tanLineNonzero (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (htan : tanLineNonzeroMod7 Q₁ Q₂ = false) (m₁ m₀ : ℤ_[7]) :
    let uvw := toUVW (diskSpec Q₁).chart (diskSpec Q₂).xPS (diskSpec Q₂).yPS (diskSpec Q₂).zPS
    IsUnit ((uvw.2.1 - PowerSeries.C ((diskSpec Q₁).paramV m₁) * uvw.1) *
      (uvw.2.1 - PowerSeries.C ((diskSpec Q₁).paramV m₀) * uvw.1)) := by
  dsimp only
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_toZMod_ne_zero]
  rcases (diskSpec Q₂).coeff0_coords with ⟨hx2, hy2, hz2⟩
  rcases toZMod_diskSpec_coords Q₂ with ⟨hx2m, hy2m, hz2m⟩
  have hv1 := toZMod_paramV Q₁ m₁
  have hv0 := toZMod_paramV Q₁ m₀
  have hmod : PadicInt.toZMod (PowerSeries.constantCoeff
      ((toUVW (diskSpec Q₁).chart (diskSpec Q₂).xPS (diskSpec Q₂).yPS (diskSpec Q₂).zPS).2.1 -
        PowerSeries.C ((diskSpec Q₁).paramV m₁) *
          (toUVW (diskSpec Q₁).chart (diskSpec Q₂).xPS (diskSpec Q₂).yPS (diskSpec Q₂).zPS).1) *
      PowerSeries.constantCoeff
      ((toUVW (diskSpec Q₁).chart (diskSpec Q₂).xPS (diskSpec Q₂).yPS (diskSpec Q₂).zPS).2.1 -
        PowerSeries.C ((diskSpec Q₁).paramV m₀) *
          (toUVW (diskSpec Q₁).chart (diskSpec Q₂).xPS (diskSpec Q₂).yPS (diskSpec Q₂).zPS).1)) =
      let c1 := (diskSpec Q₁).chart
      let v1 := (toUVW c1 (diskMod7Coords Q₁).1 (diskMod7Coords Q₁).2.1 (diskMod7Coords Q₁).2.2).2.1
      let uvw2 := toUVW c1 (diskMod7Coords Q₂).1 (diskMod7Coords Q₂).2.1 (diskMod7Coords Q₂).2.2
      (uvw2.2.1 - v1 * uvw2.1) * (uvw2.2.1 - v1 * uvw2.1) := by
    cases hc : (diskSpec Q₁).chart <;>
      simp [toUVW, hc, ← PowerSeries.coeff_zero_eq_constantCoeff, hx2, hy2, hz2,
        map_mul, map_sub, hx2m, hy2m, hz2m, hv1, hv0]
  rw [map_mul, hmod]
  cases Q₁ <;> cases Q₂ <;>
    first
    | exact absurd rfl hne
    | (revert htan; decide)

/-- On EVERY disjoint pair `Q₂ ≠ Q₁`, `secantLineHom` pulled back to `Q₂` is a NONZERO power series
  (either constant term `≢ 0 mod 7` or linear term `≢ 0 mod 7`!). -/
theorem secantLinePS_ne_zero (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (m₁ m₀ : ℤ_[7]) :
    secantLineHom PowerSeries.C (diskSpec Q₁) m₁ m₀
      (diskSpec Q₂).xPS (diskSpec Q₂).yPS (diskSpec Q₂).zPS ≠ 0 := by
  by_cases htan : tanLineNonzeroMod7 Q₁ Q₂ = true
  · exact (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m₁ m₀).ne_zero
  · have htanF : tanLineNonzeroMod7 Q₁ Q₂ = false := Bool.eq_false_iff.mpr htan
    intro h0
    have hc1 := congrArg (fun f : PowerSeries ℤ_[7] => PadicInt.toZMod (PowerSeries.coeff 1 f)) h0
    rw [map_zero, map_zero] at hc1
    rcases toModSer5_coords Q₂ with ⟨hx5, hy5, hz5⟩
    have hx5_1 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 (diskSpec Q₂).xPS) = (diskX5 Q₂).c1 :=
      congrArg ModSer5.c1 hx5
    have hy5_1 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 (diskSpec Q₂).yPS) = (diskY5 Q₂).c1 :=
      congrArg ModSer5.c1 hy5
    have hz5_1 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 (diskSpec Q₂).zPS) = (diskZ5 Q₂).c1 :=
      congrArg ModSer5.c1 hz5
    have hx1 : PadicInt.toZMod (PowerSeries.coeff 1 (diskSpec Q₂).xPS) =
        ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (diskX5 Q₂).c1 := by
      rw [← toZMod_comp_toZModPow 5 (by norm_num), hx5_1]
    have hy1 : PadicInt.toZMod (PowerSeries.coeff 1 (diskSpec Q₂).yPS) =
        ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (diskY5 Q₂).c1 := by
      rw [← toZMod_comp_toZModPow 5 (by norm_num), hy5_1]
    have hz1 : PadicInt.toZMod (PowerSeries.coeff 1 (diskSpec Q₂).zPS) =
        ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (diskZ5 Q₂).c1 := by
      rw [← toZMod_comp_toZModPow 5 (by norm_num), hz5_1]
    have ha := toZMod_secantA Q₁ m₁ m₀
    have hb := toZMod_secantB Q₁ m₁ m₀
    have hcoeff1 : PadicInt.toZMod (PowerSeries.coeff 1 (secantLineHom PowerSeries.C (diskSpec Q₁) m₁ m₀
        (diskSpec Q₂).xPS (diskSpec Q₂).yPS (diskSpec Q₂).zPS)) =
        let c1 := (diskSpec Q₁).chart
        let uvw1 := toUVW c1 (diskMod7Coords Q₁).1 (diskMod7Coords Q₁).2.1 (diskMod7Coords Q₁).2.2
        let a := diskMod7Slope Q₁
        let b := uvw1.2.2 - a * uvw1.2.1
        let c7 := ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7)
        let uvw2' := toUVW c1 (c7 (diskX5 Q₂).c1) (c7 (diskY5 Q₂).c1) (c7 (diskZ5 Q₂).c1)
        uvw2'.2.2 - a * uvw2'.2.1 - b * uvw2'.1 := by
      cases hc : (diskSpec Q₁).chart <;>
        simp [secantLineHom, toUVW, hc, map_sub, map_mul, PowerSeries.coeff_C_mul, ha, hb, hx1, hy1, hz1]
    rw [hcoeff1] at hc1
    cases Q₁ <;> cases Q₂ <;>
      first
      | exact absurd rfl hne
      | (revert htanF hc1; decide)

/-- Dual-chart regular raw pullback of `(-S₁.sign * 7 * (m₁ - m₀) * C_raw / L_sec) * ω_unit` onto `Q₂ ≠ Q₁`. -/
noncomputable def rawThirdKindPullPS (Q₁ : Disk11) (m₁ m₀ : ℤ_[7]) (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) :
    PowerSeries ℤ_[7] :=
  let S₁ := diskSpec Q₁
  let S₂ := diskSpec Q₂
  let uvw := toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS
  let omU := PowerSeries.C S₂.sign * S₂.invDQPS
  if htan : tanLineNonzeroMod7 Q₁ Q₂ = true then
    let invL := (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m₁ m₀).unit⁻¹.1
    (normConic S₁ m₁ m₀).eval PowerSeries.C uvw.1 uvw.2.1 * invL * omU
  else
    let htanF : tanLineNonzeroMod7 Q₁ Q₂ = false := Bool.eq_false_iff.mpr htan
    let invB := (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m₁ m₀).unit⁻¹.1
    PowerSeries.C (S₁.sign * (7 * (m₁ - m₀))) *
      (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀)
        uvw.1 uvw.2.1 uvw.2.2 * invB * omU

/-- Fundamental defining relation of `rawThirdKindPullPS`: ALWAYS satisfies
  `L_sec * rawThirdKindPullPS = C_norm * ω_unit` on `Q₂ ≠ Q₁` in BOTH dual-chart branches! -/
theorem secantLine_mul_rawThirdKindPullPS (Q₁ : Disk11) (m₁ m₀ : ℤ_[7]) (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) :
    let S₁ := diskSpec Q₁
    let S₂ := diskSpec Q₂
    let uvw := toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS
    secantLineHom PowerSeries.C S₁ m₁ m₀ S₂.xPS S₂.yPS S₂.zPS * rawThirdKindPullPS Q₁ m₁ m₀ Q₂ hne =
      (normConic S₁ m₁ m₀).eval PowerSeries.C uvw.1 uvw.2.1 * (PowerSeries.C S₂.sign * S₂.invDQPS) := by
  dsimp only
  unfold rawThirdKindPullPS
  split_ifs with htan
  · set u := (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m₁ m₀).unit
    have hu : secantLineHom PowerSeries.C (diskSpec Q₁) m₁ m₀ (diskSpec Q₂).xPS (diskSpec Q₂).yPS (diskSpec Q₂).zPS * u⁻¹.1 = 1 :=
      (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m₁ m₀).mul_val_inv
    calc secantLineHom PowerSeries.C (diskSpec Q₁) m₁ m₀ (diskSpec Q₂).xPS (diskSpec Q₂).yPS (diskSpec Q₂).zPS *
          ((normConic (diskSpec Q₁) m₁ m₀).eval PowerSeries.C _ _ * u⁻¹.1 *
            (PowerSeries.C (diskSpec Q₂).sign * (diskSpec Q₂).invDQPS))
        = (normConic (diskSpec Q₁) m₁ m₀).eval PowerSeries.C _ _ *
          (secantLineHom PowerSeries.C (diskSpec Q₁) m₁ m₀ (diskSpec Q₂).xPS (diskSpec Q₂).yPS (diskSpec Q₂).zPS * u⁻¹.1) *
          (PowerSeries.C (diskSpec Q₂).sign * (diskSpec Q₂).invDQPS) := by ring
      _ = _ := by rw [hu, mul_one]
  · have htanF : tanLineNonzeroMod7 Q₁ Q₂ = false := Bool.eq_false_iff.mpr htan
    set S₁ := diskSpec Q₁; set S₂ := diskSpec Q₂
    set uvw := toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS
    set bSer := (uvw.2.1 - PowerSeries.C (S₁.paramV m₁) * uvw.1) *
      (uvw.2.1 - PowerSeries.C (S₁.paramV m₀) * uvw.1)
    set invB := (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m₁ m₀).unit⁻¹.1
    have hb : bSer * invB = 1 := (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m₁ m₀).mul_val_inv
    have hq := qfPoly_eq_secant_mul_H_add_B_mul_C PowerSeries.C S₁ m₁ m₀ S₂.xPS S₂.yPS S₂.zPS
    rw [S₂.qfPoly_PS] at hq
    have hLH : secantLineHom PowerSeries.C S₁ m₁ m₀ S₂.xPS S₂.yPS S₂.zPS *
        (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀) uvw.1 uvw.2.1 uvw.2.2 =
        -(bSer * (rawConic S₁ m₁ m₀).eval PowerSeries.C uvw.1 uvw.2.1) := by
      dsimp only [bSer, uvw]; linear_combination -hq
    rw [normConic_eval]
    calc secantLineHom PowerSeries.C S₁ m₁ m₀ S₂.xPS S₂.yPS S₂.zPS *
          (PowerSeries.C (S₁.sign * (7 * (m₁ - m₀))) *
            (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀) uvw.1 uvw.2.1 uvw.2.2 *
            invB * (PowerSeries.C S₂.sign * S₂.invDQPS))
        = PowerSeries.C (S₁.sign * (7 * (m₁ - m₀))) *
          (secantLineHom PowerSeries.C S₁ m₁ m₀ S₂.xPS S₂.yPS S₂.zPS *
            (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀) uvw.1 uvw.2.1 uvw.2.2) *
          invB * (PowerSeries.C S₂.sign * S₂.invDQPS) := by ring
      _ = PowerSeries.C (S₁.sign * (7 * (m₁ - m₀))) *
          (-(bSer * (rawConic S₁ m₁ m₀).eval PowerSeries.C uvw.1 uvw.2.1)) *
          invB * (PowerSeries.C S₂.sign * S₂.invDQPS) := by rw [hLH]
      _ = (-PowerSeries.C (S₁.sign * (7 * (m₁ - m₀)))) * (bSer * invB) *
          (rawConic S₁ m₁ m₀).eval PowerSeries.C uvw.1 uvw.2.1 * (PowerSeries.C S₂.sign * S₂.invDQPS) := by ring
      _ = PowerSeries.C (-S₁.sign * (7 * (m₁ - m₀))) *
          (rawConic S₁ m₁ m₀).eval PowerSeries.C uvw.1 uvw.2.1 * (PowerSeries.C S₂.sign * S₂.invDQPS) := by
          rw [hb, mul_one, show -S₁.sign * (7 * (m₁ - m₀)) = -(S₁.sign * (7 * (m₁ - m₀))) by ring, map_neg]

/-- Full `W`-normalized pullback `ω^{(W)}_{R-P}` on `Q₂ ≠ Q₁` as a convergent `PowerSeries ℤ_[7]`. -/
noncomputable def thirdKindPullPS (Q₁ : Disk11) (m₁ m₀ : ℤ_[7]) (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) :
    PowerSeries ℤ_[7] :=
  rawThirdKindPullPS Q₁ m₁ m₀ Q₂ hne -
    ∑ j : Fin 3, PowerSeries.C (hCoeffs Q₁ m₁ m₀ j) * (diskSpec Q₂).omegaPullPS j

/-- Uniform tiny 7-adic Coleman-Gross pairing `∫_{S-Q} ω^{(W)}_{R-P}` on ALL disjoint pairs `Q₂ ≠ Q₁`. -/
noncomputable def pairThirdKindAll (Q₁ : Disk11) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) : ℤ_[7] :=
  intPS (thirdKindPullPS Q₁ m₁ m₀ Q₂ hne) n₁ - intPS (thirdKindPullPS Q₁ m₁ m₀ Q₂ hne) n₀

/-- Exact tiny 7-adic Coleman-Gross pairing `∫_{S-Q} ω^{(W)}_{R-P}` for a good disk `Q₁ ≠ V3` and `Q₂ ≠ Q₁`. -/
noncomputable def pairThirdKind (Q₁ : Disk11) (_hQ₁ : IsGoodDisk Q₁) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) : ℤ_[7] :=
  pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀

theorem pairThirdKindAll_zero_right (Q₁ : Disk11) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n : ℤ_[7]) :
    pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n n = 0 := sub_self _

theorem pairThirdKind_zero_right (Q₁ : Disk11) (hQ₁ : IsGoodDisk Q₁) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n : ℤ_[7]) :
    pairThirdKind Q₁ hQ₁ m₁ m₀ Q₂ hne n n = 0 := sub_self _

theorem pairThirdKindAll_add_right (Q₁ : Disk11) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₂ n₁ n₀ : ℤ_[7]) :
    pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₂ n₀ =
      pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₂ n₁ + pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀ := by
  unfold pairThirdKindAll; ring

theorem pairThirdKind_add_right (Q₁ : Disk11) (hQ₁ : IsGoodDisk Q₁) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₂ n₁ n₀ : ℤ_[7]) :
    pairThirdKind Q₁ hQ₁ m₁ m₀ Q₂ hne n₂ n₀ =
      pairThirdKind Q₁ hQ₁ m₁ m₀ Q₂ hne n₂ n₁ + pairThirdKind Q₁ hQ₁ m₁ m₀ Q₂ hne n₁ n₀ := by
  unfold pairThirdKind pairThirdKindAll; ring

theorem pairThirdKindAll_swap_right (Q₁ : Disk11) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₀ n₁ = -pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀ := by
  unfold pairThirdKindAll; ring

theorem pairThirdKind_swap_right (Q₁ : Disk11) (hQ₁ : IsGoodDisk Q₁) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    pairThirdKind Q₁ hQ₁ m₁ m₀ Q₂ hne n₀ n₁ = -pairThirdKind Q₁ hQ₁ m₁ m₀ Q₂ hne n₁ n₀ := by
  unfold pairThirdKind pairThirdKindAll; ring

theorem thirdKindPullPS_zero_left (Q₁ : Disk11) (m : ℤ_[7]) (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) :
    thirdKindPullPS Q₁ m m Q₂ hne = 0 := by
  have hraw : rawThirdKindPullPS Q₁ m m Q₂ hne = 0 := by
    have hmul := secantLine_mul_rawThirdKindPullPS Q₁ m m Q₂ hne
    dsimp only at hmul
    rw [normConic_eval, sub_self, mul_zero, mul_zero, map_zero, zero_mul, zero_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (secantLinePS_ne_zero Q₁ Q₂ hne m m)
  have hh := (thirdKindDataAll_self Q₁ m).2
  unfold thirdKindPullPS
  rw [hraw]
  have hsum0 : ∑ j : Fin 3, PowerSeries.C (hCoeffs Q₁ m m j) * (diskSpec Q₂).omegaPullPS j = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hj : hCoeffs Q₁ m m j = 0 := hh j
      rw [hj, map_zero, zero_mul]
  rw [hsum0, sub_zero]

theorem pairThirdKindAll_zero_left (Q₁ : Disk11) (m : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    pairThirdKindAll Q₁ m m Q₂ hne n₁ n₀ = 0 := by
  unfold pairThirdKindAll
  rw [thirdKindPullPS_zero_left]
  have hz : ∀ n : ℤ_[7], intPS 0 n = 0 := fun n => by
    unfold intPS
    have h0 : ∀ k, intPSCoeff 0 k * n ^ k = 0 := fun k => by
      cases k <;> simp [intPSCoeff, scaleDiv7Pow_zero]
    simp_rw [h0]; exact tsum_zero
  rw [hz n₁, hz n₀, sub_self]

theorem pairThirdKind_zero_left (Q₁ : Disk11) (hQ₁ : IsGoodDisk Q₁) (m : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    pairThirdKind Q₁ hQ₁ m m Q₂ hne n₁ n₀ = 0 :=
  pairThirdKindAll_zero_left Q₁ m Q₂ hne n₁ n₀

/-- **Exact Cocycle Law for `thirdKindPullPS`** (proved via `cocycle_poly_identity_universal` + `cupInf2Z7_omega_eta`!). -/
theorem thirdKindPullPS_add_left (Q₁ : Disk11) (m₁ m₂ m₃ : ℤ_[7]) (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) :
    thirdKindPullPS Q₁ m₁ m₃ Q₂ hne =
      thirdKindPullPS Q₁ m₁ m₂ Q₂ hne + thirdKindPullPS Q₁ m₂ m₃ Q₂ hne := by
  set S₁ := diskSpec Q₁
  set S₂ := diskSpec Q₂
  set Q := chartDeg4 S₁.chart
  set v1 := S₁.paramV m₁; set v2 := S₁.paramV m₂; set v3 := S₁.paramV m₃
  set a1 := secantA S₁ m₁ m₂; set b1 := secantB S₁ m₁ m₂
  set a2 := secantA S₁ m₂ m₃; set b2 := secantB S₁ m₂ m₃
  set a3 := secantA S₁ m₁ m₃; set b3 := secantB S₁ m₁ m₃
  set C1 := rawConic S₁ m₁ m₂; set C2 := rawConic S₁ m₂ m₃; set C3 := rawConic S₁ m₁ m₃
  have h12_1 : a1 * v1 + b1 = a3 * v1 + b3 :=
    (secant_incidence_left S₁ m₁ m₂).trans (secant_incidence_left S₁ m₁ m₃).symm
  have h12_2 : a1 * v2 + b1 = a2 * v2 + b2 :=
    (secant_incidence_right S₁ m₁ m₂).trans (secant_incidence_left S₁ m₂ m₃).symm
  have h23_3 : a2 * v3 + b2 = a3 * v3 + b3 :=
    (secant_incidence_right S₁ m₂ m₃).trans (secant_incidence_right S₁ m₁ m₃).symm
  have hv12 : v1 - v2 = 7 * (m₁ - m₂) := by cases hc : S₁.chart <;> simp [v1, v2, DiskSpec.paramV, hc] <;> ring
  have hv23 : v2 - v3 = 7 * (m₂ - m₃) := by cases hc : S₁.chart <;> simp [v2, v3, DiskSpec.paramV, hc] <;> ring
  have hv13 : v1 - v3 = 7 * (m₁ - m₃) := by cases hc : S₁.chart <;> simp [v1, v3, DiskSpec.paramV, hc] <;> ring
  let lam := -(a1 - a2) * (a1 - a3) * (v1 - v2)
  let cw := -lam * Q.q4
  let cu := cw * (b1 + b2 + b3) - lam * Q.q3u
  let cv := cw * (a1 + a2 + a3) - lam * Q.q3v
  let linXYZ := fromUVW S₁.chart (S₁.sign * cu) (S₁.sign * cv) (S₁.sign * cw)
  let lin : Fin 3 → ℤ_[7] := fun i => match i with | 0 => linXYZ.1 | 1 => linXYZ.2.1 | 2 => linXYZ.2.2
  have hcoc : ∀ {R : Type} [CommRing R] (φ : ℤ_[7] →+* R) (x y z : R),
      qfPoly x y z = 0 →
      let uvw := toUVW S₁.chart x y z
      let L1 := secantLineHom φ S₁ m₁ m₂ x y z
      let L2 := secantLineHom φ S₁ m₂ m₃ x y z
      let L3 := secantLineHom φ S₁ m₁ m₃ x y z
      (normConic S₁ m₁ m₂).eval φ uvw.1 uvw.2.1 * L2 * L3
        + (normConic S₁ m₂ m₃).eval φ uvw.1 uvw.2.1 * L1 * L3
        - (normConic S₁ m₁ m₃).eval φ uvw.1 uvw.2.1 * L1 * L2 =
        (φ (lin 0) * x + φ (lin 1) * y + φ (lin 2) * z) * L1 * L2 * L3 := by
    intro R _ φ x y z hQ
    dsimp only
    have hid := cocycle_poly_identity_universal φ Q v1 v2 v3 a1 a2 a3 b1 b2 b3
      h12_1 h12_2 h23_3 C1 C2 C3 (rawConic_poly_factor S₁ m₁ m₂)
      (rawConic_poly_factor S₁ m₂ m₃) (rawConic_poly_factor S₁ m₁ m₃)
      (toUVW S₁.chart x y z).1 (toUVW S₁.chart x y z).2.1 (toUVW S₁.chart x y z).2.2
    dsimp only at hid
    rw [chartDeg4_eval_eq_qfPoly φ S₁.chart x y z, hQ, mul_zero, add_zero] at hid
    have hlin_eq : φ (lin 0) * x + φ (lin 1) * y + φ (lin 2) * z =
        φ S₁.sign * (φ cu * (toUVW S₁.chart x y z).1 + φ cv * (toUVW S₁.chart x y z).2.1 +
          φ cw * (toUVW S₁.chart x y z).2.2) := by
      have hfrom : φ (lin 0) * x + φ (lin 1) * y + φ (lin 2) * z =
          φ (S₁.sign * cu) * (toUVW S₁.chart x y z).1 + φ (S₁.sign * cv) * (toUVW S₁.chart x y z).2.1 +
          φ (S₁.sign * cw) * (toUVW S₁.chart x y z).2.2 := by
        cases hc : S₁.chart <;> simp only [lin, linXYZ, fromUVW, toUVW, hc] <;> ring
      rw [hfrom]; simp only [map_mul]; ring
    rw [normConic_eval, normConic_eval, normConic_eval, ← hv12, ← hv23, ← hv13, hlin_eq]
    unfold secantLineHom
    simp only [map_mul, map_neg]
    linear_combination φ S₁.sign * hid
  -- Step 1: evaluate `hInfCoeffs` cocycle at infinity via `cupInf2Z7_omega_eta`!
  have hinf_coc : ∀ j : Fin 3,
      hInfCoeffs Q₁ m₁ m₂ j + hInfCoeffs Q₁ m₂ m₃ j - hInfCoeffs Q₁ m₁ m₃ j = lin j := by
    intro j
    set L1 := secantLineHom Ser2Z7.ofZ7Hom S₁ m₁ m₂ xSer2Z7 ySer2Z7 zSer2Z7
    set L2 := secantLineHom Ser2Z7.ofZ7Hom S₁ m₂ m₃ xSer2Z7 ySer2Z7 zSer2Z7
    set L3 := secantLineHom Ser2Z7.ofZ7Hom S₁ m₁ m₃ xSer2Z7 ySer2Z7 zSer2Z7
    set iL1 := Ser2Z7.inv L1 (secantLine_inf_ne_zero Q₁ m₁ m₂)
    set iL2 := Ser2Z7.inv L2 (secantLine_inf_ne_zero Q₁ m₂ m₃)
    set iL3 := Ser2Z7.inv L3 (secantLine_inf_ne_zero Q₁ m₁ m₃)
    have h1 : L1 * iL1 = 1 := Ser2Z7.mul_inv _ _
    have h2 : L2 * iL2 = 1 := Ser2Z7.mul_inv _ _
    have h3 : L3 * iL3 = 1 := Ser2Z7.mul_inv _ _
    have hid_inf := hcoc Ser2Z7.ofZ7Hom xSer2Z7 ySer2Z7 zSer2Z7 qfPoly_at_inf_Ser2Z7
    have hser :
        (normConic S₁ m₁ m₂).eval Ser2Z7.ofZ7Hom (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).1 (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).2.1 * iL1 * invDQSer2Z7 +
        (normConic S₁ m₂ m₃).eval Ser2Z7.ofZ7Hom (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).1 (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).2.1 * iL2 * invDQSer2Z7 -
        (normConic S₁ m₁ m₃).eval Ser2Z7.ofZ7Hom (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).1 (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).2.1 * iL3 * invDQSer2Z7 =
        Ser2Z7.ofZ7 (lin 0) * omegaSer2Z7 0 + Ser2Z7.ofZ7 (lin 1) * omegaSer2Z7 1 + Ser2Z7.ofZ7 (lin 2) * omegaSer2Z7 2 := by
      have hom0 : omegaSer2Z7 0 = xSer2Z7 * invDQSer2Z7 := by
        apply Ser2Z7.coeQ7_injective
        change Ser2Z7.coeHom (omegaSer2Z7 0) = Ser2Z7.coeHom (xSer2Z7 * invDQSer2Z7)
        rw [map_mul]
        apply Ser2Q7.ext <;>
          simp [Ser2Z7.coeHom, Ser2Z7.coeQ7, omegaSer2Z7, omegaSerZ7, xSer2Z7, xSerZ7, invDQSer2Z7, invDQSerZ7,
            ofSer5Z7, Ser5Z7.toSer2, omegaSer, coeQ7_ofAInfZ7, Ser5.mul_s0, Ser5.mul_s1,
            Ser2Q7.mul_s0, Ser2Q7.mul_s1, map_add, map_mul]
      have hom1 : omegaSer2Z7 1 = ySer2Z7 * invDQSer2Z7 := by
        apply Ser2Z7.coeQ7_injective
        change Ser2Z7.coeHom (omegaSer2Z7 1) = Ser2Z7.coeHom (ySer2Z7 * invDQSer2Z7)
        rw [map_mul]
        apply Ser2Q7.ext <;>
          simp [Ser2Z7.coeHom, Ser2Z7.coeQ7, omegaSer2Z7, omegaSerZ7, ySer2Z7, ySerZ7, invDQSer2Z7, invDQSerZ7,
            ofSer5Z7, Ser5Z7.toSer2, omegaSer, coeQ7_ofAInfZ7, Ser5.mul_s0, Ser5.mul_s1,
            Ser2Q7.mul_s0, Ser2Q7.mul_s1, map_add, map_mul]
      have hom2 : omegaSer2Z7 2 = zSer2Z7 * invDQSer2Z7 := by
        apply Ser2Z7.coeQ7_injective
        change Ser2Z7.coeHom (omegaSer2Z7 2) = Ser2Z7.coeHom (zSer2Z7 * invDQSer2Z7)
        rw [map_mul]
        apply Ser2Q7.ext <;>
          simp [Ser2Z7.coeHom, Ser2Z7.coeQ7, omegaSer2Z7, omegaSerZ7, zSer2Z7, zSerZ7, invDQSer2Z7, invDQSerZ7,
            ofSer5Z7, Ser5Z7.toSer2, omegaSer, coeQ7_ofAInfZ7, Ser5.mul_s0, Ser5.mul_s1,
            Ser2Q7.mul_s0, Ser2Q7.mul_s1, map_add, map_mul]
      rw [hom0, hom1, hom2]
      set N1 := (normConic S₁ m₁ m₂).eval Ser2Z7.ofZ7Hom (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).1 (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).2.1
      set N2 := (normConic S₁ m₂ m₃).eval Ser2Z7.ofZ7Hom (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).1 (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).2.1
      set N3 := (normConic S₁ m₁ m₃).eval Ser2Z7.ofZ7Hom (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).1 (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).2.1
      set Lin := Ser2Z7.ofZ7 (lin 0) * xSer2Z7 + Ser2Z7.ofZ7 (lin 1) * ySer2Z7 + Ser2Z7.ofZ7 (lin 2) * zSer2Z7
      have hmul : (N1 * L2 * L3 + N2 * L1 * L3 - N3 * L1 * L2) * (iL1 * iL2 * iL3 * invDQSer2Z7) =
          (Lin * L1 * L2 * L3) * (iL1 * iL2 * iL3 * invDQSer2Z7) :=
        congrArg (fun z => z * (iL1 * iL2 * iL3 * invDQSer2Z7)) hid_inf
      have hLHS : (N1 * L2 * L3 + N2 * L1 * L3 - N3 * L1 * L2) * (iL1 * iL2 * iL3 * invDQSer2Z7) =
          N1 * iL1 * invDQSer2Z7 + N2 * iL2 * invDQSer2Z7 - N3 * iL3 * invDQSer2Z7 := by
        calc (N1 * L2 * L3 + N2 * L1 * L3 - N3 * L1 * L2) * (iL1 * iL2 * iL3 * invDQSer2Z7)
            = N1 * iL1 * invDQSer2Z7 * (L2 * iL2) * (L3 * iL3)
              + N2 * iL2 * invDQSer2Z7 * (L1 * iL1) * (L3 * iL3)
              - N3 * iL3 * invDQSer2Z7 * (L1 * iL1) * (L2 * iL2) := by ring
          _ = N1 * iL1 * invDQSer2Z7 + N2 * iL2 * invDQSer2Z7 - N3 * iL3 * invDQSer2Z7 := by
              rw [h1, h2, h3]; ring
      have hRHS : (Lin * L1 * L2 * L3) * (iL1 * iL2 * iL3 * invDQSer2Z7) =
          Ser2Z7.ofZ7 (lin 0) * (xSer2Z7 * invDQSer2Z7) + Ser2Z7.ofZ7 (lin 1) * (ySer2Z7 * invDQSer2Z7) +
          Ser2Z7.ofZ7 (lin 2) * (zSer2Z7 * invDQSer2Z7) := by
        calc (Lin * L1 * L2 * L3) * (iL1 * iL2 * iL3 * invDQSer2Z7)
            = Lin * invDQSer2Z7 * (L1 * iL1) * (L2 * iL2) * (L3 * iL3) := by ring
          _ = Lin * invDQSer2Z7 := by rw [h1, h2, h3]; ring
          _ = _ := by dsimp [Lin]; ring
      rw [hLHS, hRHS] at hmul
      exact hmul
    have hcup := congrArg (fun w => cupInf2Z7 w j) hser
    rw [cupInf2Z7_sub, cupInf2Z7_add, cupInf2Z7_add, cupInf2Z7_add,
      cupInf2Z7_ofZ7_mul, cupInf2Z7_ofZ7_mul, cupInf2Z7_ofZ7_mul,
      cupInf2Z7_omega_eta, cupInf2Z7_omega_eta, cupInf2Z7_omega_eta] at hcup
    fin_cases j <;> simpa [hInfCoeffs, L1, L2, L3, iL1, iL2, iL3] using hcup
  have hh_coc : ∀ j : Fin 3,
      hCoeffs Q₁ m₁ m₂ j + hCoeffs Q₁ m₂ m₃ j - hCoeffs Q₁ m₁ m₃ j = lin j := fun j => by
    unfold hCoeffs
    linear_combination hinf_coc j
  -- Step 2: evaluate `rawThirdKindPullPS` cocycle on `Q₂` (works in BOTH dual-chart branches via `secantLinePS_ne_zero`!).
  have hraw_coc :
      rawThirdKindPullPS Q₁ m₁ m₂ Q₂ hne + rawThirdKindPullPS Q₁ m₂ m₃ Q₂ hne -
        rawThirdKindPullPS Q₁ m₁ m₃ Q₂ hne =
      ∑ j : Fin 3, PowerSeries.C (lin j) * S₂.omegaPullPS j := by
    set L1 := secantLineHom PowerSeries.C S₁ m₁ m₂ S₂.xPS S₂.yPS S₂.zPS
    set L2 := secantLineHom PowerSeries.C S₁ m₂ m₃ S₂.xPS S₂.yPS S₂.zPS
    set L3 := secantLineHom PowerSeries.C S₁ m₁ m₃ S₂.xPS S₂.yPS S₂.zPS
    have hL123 : L1 * L2 * L3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (secantLinePS_ne_zero Q₁ Q₂ hne m₁ m₂)
        (secantLinePS_ne_zero Q₁ Q₂ hne m₂ m₃)) (secantLinePS_ne_zero Q₁ Q₂ hne m₁ m₃)
    have h1 := secantLine_mul_rawThirdKindPullPS Q₁ m₁ m₂ Q₂ hne
    have h2 := secantLine_mul_rawThirdKindPullPS Q₁ m₂ m₃ Q₂ hne
    have h3 := secantLine_mul_rawThirdKindPullPS Q₁ m₁ m₃ Q₂ hne
    have hid2 := hcoc PowerSeries.C S₂.xPS S₂.yPS S₂.zPS S₂.qfPoly_PS
    dsimp only at h1 h2 h3 hid2
    change L1 * rawThirdKindPullPS Q₁ m₁ m₂ Q₂ hne =
      (normConic S₁ m₁ m₂).eval PowerSeries.C (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).1 (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).2.1 *
        (PowerSeries.C S₂.sign * S₂.invDQPS) at h1
    change L2 * rawThirdKindPullPS Q₁ m₂ m₃ Q₂ hne =
      (normConic S₁ m₂ m₃).eval PowerSeries.C (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).1 (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).2.1 *
        (PowerSeries.C S₂.sign * S₂.invDQPS) at h2
    change L3 * rawThirdKindPullPS Q₁ m₁ m₃ Q₂ hne =
      (normConic S₁ m₁ m₃).eval PowerSeries.C (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).1 (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).2.1 *
        (PowerSeries.C S₂.sign * S₂.invDQPS) at h3
    change (normConic S₁ m₁ m₂).eval PowerSeries.C (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).1 (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).2.1 * L2 * L3
      + (normConic S₁ m₂ m₃).eval PowerSeries.C (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).1 (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).2.1 * L1 * L3
      - (normConic S₁ m₁ m₃).eval PowerSeries.C (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).1 (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).2.1 * L1 * L2 =
      (PowerSeries.C (lin 0) * S₂.xPS + PowerSeries.C (lin 1) * S₂.yPS + PowerSeries.C (lin 2) * S₂.zPS) * L1 * L2 * L3 at hid2
    have hsum_om : ∑ j : Fin 3, PowerSeries.C (lin j) * S₂.omegaPullPS j =
        (PowerSeries.C (lin 0) * S₂.xPS + PowerSeries.C (lin 1) * S₂.yPS + PowerSeries.C (lin 2) * S₂.zPS) *
          (PowerSeries.C S₂.sign * S₂.invDQPS) := by
      rw [Fin.sum_univ_three]
      simp only [DiskSpec.omegaPullPS]
      ring
    rw [hsum_om]
    apply mul_left_cancel₀ hL123
    linear_combination L2 * L3 * h1 + L1 * L3 * h2 - L1 * L2 * h3 + (PowerSeries.C S₂.sign * S₂.invDQPS) * hid2
  unfold thirdKindPullPS
  have hsum_h :
      (∑ j : Fin 3, PowerSeries.C (hCoeffs Q₁ m₁ m₂ j) * S₂.omegaPullPS j) +
      (∑ j : Fin 3, PowerSeries.C (hCoeffs Q₁ m₂ m₃ j) * S₂.omegaPullPS j) -
      (∑ j : Fin 3, PowerSeries.C (hCoeffs Q₁ m₁ m₃ j) * S₂.omegaPullPS j) =
      ∑ j : Fin 3, PowerSeries.C (lin j) * S₂.omegaPullPS j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hh_coc j, map_sub, map_add]; ring
  linear_combination -hraw_coc + hsum_h

theorem pairThirdKindAll_add_left (Q₁ : Disk11) (m₁ m₂ m₃ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    pairThirdKindAll Q₁ m₁ m₃ Q₂ hne n₁ n₀ =
      pairThirdKindAll Q₁ m₁ m₂ Q₂ hne n₁ n₀ + pairThirdKindAll Q₁ m₂ m₃ Q₂ hne n₁ n₀ := by
  unfold pairThirdKindAll
  rw [thirdKindPullPS_add_left Q₁ m₁ m₂ m₃ Q₂ hne, intPS_add, intPS_add]
  ring

theorem pairThirdKind_add_left (Q₁ : Disk11) (hQ₁ : IsGoodDisk Q₁) (m₁ m₂ m₃ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    pairThirdKind Q₁ hQ₁ m₁ m₃ Q₂ hne n₁ n₀ =
      pairThirdKind Q₁ hQ₁ m₁ m₂ Q₂ hne n₁ n₀ + pairThirdKind Q₁ hQ₁ m₂ m₃ Q₂ hne n₁ n₀ :=
  pairThirdKindAll_add_left Q₁ m₁ m₂ m₃ Q₂ hne n₁ n₀

theorem pairThirdKindAll_swap_left (Q₁ : Disk11) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    pairThirdKindAll Q₁ m₀ m₁ Q₂ hne n₁ n₀ = -pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀ := by
  have h := pairThirdKindAll_add_left Q₁ m₁ m₀ m₁ Q₂ hne n₁ n₀
  rw [pairThirdKindAll_zero_left] at h
  linear_combination -h

theorem pairThirdKind_swap_left (Q₁ : Disk11) (hQ₁ : IsGoodDisk Q₁) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    pairThirdKind Q₁ hQ₁ m₀ m₁ Q₂ hne n₁ n₀ = -pairThirdKind Q₁ hQ₁ m₁ m₀ Q₂ hne n₁ n₀ :=
  pairThirdKindAll_swap_left Q₁ m₁ m₀ Q₂ hne n₁ n₀

end BdmtvSplitCartan13.Stage4

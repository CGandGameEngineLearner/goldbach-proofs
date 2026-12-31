import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.FiniteFields
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindDiff
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalBaseChange
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalCore

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Local Height Decomposition: Shift, Point Laurent Embeddings, and Tiny-Divisor Factorization

Builds the exact 7-adic analytic factorization for any rational function `f ∈ (QfFuncField ℚ_[7])ˣ`
with tiny divisor supported in the 11 residue disks:
1. `shiftPS (m : ℤ_[7]) : PowerSeries ℤ_[7] →+* PowerSeries ℤ_[7]` implementing `F(T) ↦ F(T + 7 m)`
   with `shiftPS_comp`, `shiftPS_neg_cancel`, `constantCoeff_shiftPS`, `toZMod_shiftPS`, `derivPS_shiftPS`.
2. `ptLaurentEmb (Q : Disk11) (m : ℤ_[7]) : Stage2.QfFuncField ℚ_[7] →+* LaurentSeries ℚ_[7]` and
   `ordAt_ptPlace_eq_ptLaurentEmb_order`, yielding multi-root factorization in `PowerSeries ℤ_[7]`.
3. `Ser5Z7.inv`, `evalV_Ser5Z7`, and the degree-4 infinity place `L1_spec` over `ZMod 7`.
4. Main decomposition theorem `exists_tiny_func_decomp`: writes `c • f = A / B` (`A, B ∈ V d ℤ_[7]`,
   `A ≡ B mod 7`, `B` a unit at `L1 = 0`), with exact Weierstrass factorization on every `Q : Disk11`
   and `fInf = 1 + 7 * U_inf` in `Ser5Z7`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical

/-! ## Section 1: Power-Series Translation `shiftPS` -/

private theorem summable_shiftPS_term (m : ℤ_[7]) (f : PowerSeries ℤ_[7]) (n : ℕ) :
    Summable (fun k : ℕ => ((Nat.choose (n + k) n : ℕ) : ℤ_[7]) * PowerSeries.coeff (n + k) f * (7 * m) ^ k) := by
  refine Summable.of_norm_bounded (summable_geom_seven_inv) fun k => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_mul, mul_pow]
  have h1 : ‖((Nat.choose (n + k) n : ℕ) : ℤ_[7])‖ ≤ 1 := PadicInt.norm_le_one _
  have h2 : ‖PowerSeries.coeff (n + k) f‖ ≤ 1 := PadicInt.norm_le_one _
  have h3 : ‖(7 : ℤ_[7])‖ ^ k ≤ ((7 : ℝ)⁻¹) ^ k := by
    rw [← norm_pow, ← PadicInt.norm_coe, PadicInt.coe_pow, padicInt_coe_ofNat 7, padic_norm_seven_pow,
      zpow_neg, zpow_natCast, inv_pow]
  have h4 : ‖m‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg m) (PadicInt.norm_le_one m)
  calc ‖((Nat.choose (n + k) n : ℕ) : ℤ_[7])‖ * ‖PowerSeries.coeff (n + k) f‖ *
        (‖(7 : ℤ_[7])‖ ^ k * ‖m‖ ^ k)
      ≤ 1 * 1 * (((7 : ℝ)⁻¹) ^ k * 1) := by
        gcongr
    _ = ((7 : ℝ)⁻¹) ^ k := by ring

/-- Raw translation map `F(T) ↦ F(T + 7 m)` on `PowerSeries ℤ_[7]`. -/
noncomputable def shiftPSFun (m : ℤ_[7]) (f : PowerSeries ℤ_[7]) : PowerSeries ℤ_[7] :=
  PowerSeries.mk fun n =>
    ∑' k : ℕ, ((Nat.choose (n + k) n : ℕ) : ℤ_[7]) * PowerSeries.coeff (n + k) f * (7 * m) ^ k

theorem coeff_shiftPSFun (m : ℤ_[7]) (f : PowerSeries ℤ_[7]) (n : ℕ) :
    PowerSeries.coeff n (shiftPSFun m f) =
      ∑' k : ℕ, ((Nat.choose (n + k) n : ℕ) : ℤ_[7]) * PowerSeries.coeff (n + k) f * (7 * m) ^ k :=
  PowerSeries.coeff_mk n _

theorem shiftPSFun_zero_arg (f : PowerSeries ℤ_[7]) : shiftPSFun 0 f = f := by
  apply PowerSeries.ext; intro n
  rw [coeff_shiftPSFun, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

theorem shiftPSFun_C (m c : ℤ_[7]) : shiftPSFun m (PowerSeries.C c) = PowerSeries.C c := by
  apply PowerSeries.ext; intro n
  rw [coeff_shiftPSFun]
  cases n with
  | zero =>
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [PowerSeries.coeff_C, hk]
  | succ r =>
    have hz : ∀ k : ℕ, ((Nat.choose (r + 1 + k) (r + 1) : ℕ) : ℤ_[7]) *
        PowerSeries.coeff (r + 1 + k) (PowerSeries.C c) * (7 * m) ^ k = 0 := fun k => by
      simp [PowerSeries.coeff_C]
    simp [hz, PowerSeries.coeff_C]

theorem shiftPSFun_X (m : ℤ_[7]) :
    shiftPSFun m PowerSeries.X = PowerSeries.X + PowerSeries.C (7 * m) := by
  apply PowerSeries.ext; intro n
  rw [coeff_shiftPSFun, map_add, PowerSeries.coeff_X, PowerSeries.coeff_C]
  cases n with
  | zero =>
    rw [tsum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro k hk
      have hne : k ≠ 1 := hk
      simp [PowerSeries.coeff_X, hne]
  | succ r =>
    cases r with
    | zero =>
      rw [tsum_eq_single 0]
      · simp [PowerSeries.coeff_X]
      · intro k hk
        rw [PowerSeries.coeff_X, if_neg (by omega), mul_zero, zero_mul]
    | succ r' =>
      have hz : ∀ k : ℕ, ((Nat.choose (r' + 2 + k) (r' + 2) : ℕ) : ℤ_[7]) *
          PowerSeries.coeff (r' + 2 + k) (PowerSeries.X : PowerSeries ℤ_[7]) * (7 * m) ^ k = 0 := fun k => by
        rw [PowerSeries.coeff_X, if_neg (by omega), mul_zero, zero_mul]
      simp [hz]

theorem constantCoeff_shiftPSFun (m : ℤ_[7]) (f : PowerSeries ℤ_[7]) :
    PowerSeries.constantCoeff (shiftPSFun m f) = evalPS (7 * m) (dvd_mul_right 7 m) f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_shiftPSFun]
  change (∑' k : ℕ, ((Nat.choose (0 + k) 0 : ℕ) : ℤ_[7]) * PowerSeries.coeff (0 + k) f * (7 * m) ^ k) =
    ∑' k : ℕ, PowerSeries.coeff k f * (7 * m) ^ k
  congr 1; funext k; simp

theorem shiftPSFun_add (m : ℤ_[7]) (f g : PowerSeries ℤ_[7]) :
    shiftPSFun m (f + g) = shiftPSFun m f + shiftPSFun m g := by
  apply PowerSeries.ext; intro n
  rw [coeff_shiftPSFun, map_add, coeff_shiftPSFun, coeff_shiftPSFun,
    ← (summable_shiftPS_term m f n).tsum_add (summable_shiftPS_term m g n)]
  congr 1; funext k; rw [map_add]; ring

private lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl

private lemma poly_X_add_C_pow_coeff {R : Type*} [CommRing R] (c : R) (j r : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ j).coeff r =
      if r ≤ j then (Nat.choose j r : R) * c ^ (j - r) else 0 := by
  rw [add_pow, poly_finset_sum_coeff]
  have hterm : ∀ i : ℕ, (Polynomial.X ^ i * Polynomial.C c ^ (j - i) * (Nat.choose j i : Polynomial R)).coeff r =
      if r = i then c ^ (j - i) * (Nat.choose j i : R) else 0 := fun i => by
    rw [show Polynomial.X ^ i * Polynomial.C c ^ (j - i) * (Nat.choose j i : Polynomial R) =
        Polynomial.C (c ^ (j - i) * (Nat.choose j i : R)) * Polynomial.X ^ i by
      rw [map_mul, map_pow, map_natCast]; ring]
    exact Polynomial.coeff_C_mul_X_pow _ _ _
  simp_rw [hterm]
  split_ifs with hrj
  · rw [Finset.sum_eq_single r]
    · simp [mul_comm]
    · intro i _ hir; rw [if_neg hir.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrj)) hnot
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hir : i ≠ r := by have := Finset.mem_range.mp hi; omega
    rw [if_neg hir.symm]

theorem shiftPSFun_mul (m : ℤ_[7]) (f g : PowerSeries ℤ_[7]) :
    shiftPSFun m (f * g) = shiftPSFun m f * shiftPSFun m g := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_mul]
  rw [← PadicInt.ext_of_toZModPow]
  intro N
  have hred_shift : ∀ (h : PowerSeries ℤ_[7]) (r : ℕ),
      PadicInt.toZModPow N (PowerSeries.coeff r (shiftPSFun m h)) =
        ∑ k ∈ Finset.range N,
          PadicInt.toZModPow N (((Nat.choose (r + k) r : ℕ) : ℤ_[7]) * PowerSeries.coeff (r + k) h * (7 * m) ^ k) := by
    intro h r
    rw [coeff_shiftPSFun, ← (summable_shiftPS_term m h r).sum_add_tsum_nat_add N, map_add, map_sum]
    have htail : (7 : ℤ_[7]) ^ N ∣ ∑' k : ℕ,
        ((Nat.choose (r + (k + N)) r : ℕ) : ℤ_[7]) * PowerSeries.coeff (r + (k + N)) h * (7 * m) ^ (k + N) := by
      rw [← norm_le_seven_neg_pow_iff_dvd]
      refine norm_tsum_le_of_forall_norm_le (by positivity)
        ((summable_nat_add_iff N).mpr (summable_shiftPS_term m h r)) fun k => ?_
      rw [norm_le_seven_neg_pow_iff_dvd, mul_pow, pow_add]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    rw [(toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr htail, add_zero]
  let π : ℤ_[7] →+* ZMod (7 ^ N) := PadicInt.toZModPow N
  let trunc : PowerSeries ℤ_[7] → Polynomial (ZMod (7 ^ N)) := fun h =>
    ∑ j ∈ Finset.range (n + N), Polynomial.C (π (PowerSeries.coeff j h)) * Polynomial.X ^ j
  have htrunc_coeff : ∀ (h : PowerSeries ℤ_[7]) (j : ℕ), j < n + N →
      (trunc h).coeff j = π (PowerSeries.coeff j h) := fun h j hj => by
    simp only [trunc, poly_finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; rw [if_neg hij.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  have hcomp_coeff : ∀ (h : PowerSeries ℤ_[7]) (r : ℕ), r ≤ n →
      ((trunc h).comp (Polynomial.X + Polynomial.C (π (7 * m)))).coeff r =
        π (PowerSeries.coeff r (shiftPSFun m h)) := by
    intro h r hr
    rw [hred_shift h r]
    simp only [trunc, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, poly_finset_sum_coeff, Polynomial.coeff_C_mul]
    simp_rw [poly_X_add_C_pow_coeff]
    have hkill : ∀ k : ℕ, N ≤ k → π (7 * m) ^ k = 0 := fun k hk => by
      rw [← map_pow, toZModPow_eq_zero_iff_dvd_seven_pow, mul_pow]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 7 hk) _
    trans ∑ k ∈ Finset.range (n + N - r),
        π (PowerSeries.coeff (r + k) h) * ((Nat.choose (r + k) r : ZMod (7 ^ N)) * π (7 * m) ^ k)
    · simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter (p := fun j => r ≤ j)]
      refine Finset.sum_bij (fun j _ => j - r) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j1 hj1 j2 hj2 heq
        rw [Finset.mem_filter] at hj1 hj2; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨r + k, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_range]; omega
      · intro j hj
        rw [Finset.mem_filter] at hj
        simp only [show r + (j - r) = j by omega]
    · have hle : N ≤ n + N - r := by omega
      rw [← Finset.sum_subset (Finset.range_mono hle) (fun k _ hk => by
        rw [Finset.mem_range] at hk
        rw [hkill k (by omega), mul_zero, mul_zero])]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_natCast, map_pow]; ring
  have hmul_trunc : ∀ j < n + N, ((trunc f * trunc g).coeff j) = (trunc (f * g)).coeff j := by
    intro j hj
    rw [htrunc_coeff (f * g) j hj, Polynomial.coeff_mul, PowerSeries.coeff_mul, map_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (trunc f).coeff a * (trunc g).coeff b),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => π (PowerSeries.coeff a f * PowerSeries.coeff b g))]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [htrunc_coeff f a (by omega), htrunc_coeff g (j - a) (by omega), map_mul]
  have hdiff_div : Polynomial.X ^ (n + N) ∣ (trunc f * trunc g - trunc (f * g)) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj; rw [Polynomial.coeff_sub, hmul_trunc j hj, sub_self]
  rcases hdiff_div with ⟨q, hq⟩
  have hcomp_eq : ((trunc f * trunc g).comp (Polynomial.X + Polynomial.C (π (7 * m)))).coeff n =
      ((trunc (f * g)).comp (Polynomial.X + Polynomial.C (π (7 * m)))).coeff n := by
    have hsub := congrArg (fun p : Polynomial (ZMod (7 ^ N)) =>
      (p.comp (Polynomial.X + Polynomial.C (π (7 * m)))).coeff n) hq
    rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.coeff_sub] at hsub
    have hpow0 : (((Polynomial.X + Polynomial.C (π (7 * m))) ^ (n + N)) *
        q.comp (Polynomial.X + Polynomial.C (π (7 * m)))).coeff n = 0 := by
      rw [Polynomial.coeff_mul]
      refine (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          ((Polynomial.X + Polynomial.C (π (7 * m))) ^ (n + N)).coeff a *
          (q.comp (Polynomial.X + Polynomial.C (π (7 * m)))).coeff b) n).trans ?_
      refine Finset.sum_eq_zero fun a ha => ?_
      have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [poly_X_add_C_pow_coeff, if_pos (by omega : a ≤ n + N)]
      have hkill : π (7 * m) ^ (n + N - a) = 0 := by
        rw [← map_pow, toZModPow_eq_zero_iff_dvd_seven_pow, mul_pow]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 7 (by omega)) _
      rw [hkill, mul_zero, zero_mul]
    rw [hpow0] at hsub
    rw [Polynomial.mul_comp]
    exact sub_eq_zero.mp hsub
  rw [← hcomp_coeff (f * g) n le_rfl, ← hcomp_eq, Polynomial.mul_comp, Polynomial.coeff_mul, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      ((trunc f).comp (Polynomial.X + Polynomial.C (π (7 * m)))).coeff a *
      ((trunc g).comp (Polynomial.X + Polynomial.C (π (7 * m)))).coeff b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      π (PowerSeries.coeff a (shiftPSFun m f) * PowerSeries.coeff b (shiftPSFun m g)))]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [hcomp_coeff f a ha_le, hcomp_coeff g (n - a) (by omega), map_mul]

/-- Ring homomorphism `shiftPS m : PowerSeries ℤ_[7] →+* PowerSeries ℤ_[7]` (`F(T) ↦ F(T + 7 m)`). -/
noncomputable def shiftPS (m : ℤ_[7]) : PowerSeries ℤ_[7] →+* PowerSeries ℤ_[7] where
  toFun := shiftPSFun m
  map_one' := by simpa using shiftPSFun_C m 1
  map_mul' := shiftPSFun_mul m
  map_zero' := by simpa using shiftPSFun_C m 0
  map_add' := shiftPSFun_add m

theorem coeff_shiftPS (m : ℤ_[7]) (f : PowerSeries ℤ_[7]) (n : ℕ) :
    PowerSeries.coeff n (shiftPS m f) =
      ∑' k : ℕ, ((Nat.choose (n + k) n : ℕ) : ℤ_[7]) * PowerSeries.coeff (n + k) f * (7 * m) ^ k :=
  coeff_shiftPSFun m f n

theorem shiftPS_zero (f : PowerSeries ℤ_[7]) : shiftPS 0 f = f := shiftPSFun_zero_arg f
theorem shiftPS_C (m c : ℤ_[7]) : shiftPS m (PowerSeries.C c) = PowerSeries.C c := shiftPSFun_C m c
theorem shiftPS_X (m : ℤ_[7]) : shiftPS m PowerSeries.X = PowerSeries.X + PowerSeries.C (7 * m) := shiftPSFun_X m

theorem constantCoeff_shiftPS (m : ℤ_[7]) (f : PowerSeries ℤ_[7]) :
    PowerSeries.constantCoeff (shiftPS m f) = evalPS (7 * m) (dvd_mul_right 7 m) f :=
  constantCoeff_shiftPSFun m f

theorem toZMod_shiftPS (m : ℤ_[7]) (f : PowerSeries ℤ_[7]) :
    PowerSeries.map PadicInt.toZMod (shiftPS m f) = PowerSeries.map PadicInt.toZMod f := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_shiftPS,
    ← (summable_shiftPS_term m f n).sum_add_tsum_nat_add 1, map_add, Finset.sum_range_one]
  have htail : (7 : ℤ_[7]) ∣ ∑' k : ℕ,
      ((Nat.choose (n + (k + 1)) n : ℕ) : ℤ_[7]) * PowerSeries.coeff (n + (k + 1)) f * (7 * m) ^ (k + 1) := by
    rw [← pow_one (7 : ℤ_[7]), ← norm_le_seven_neg_pow_iff_dvd]
    refine norm_tsum_le_of_forall_norm_le (by positivity)
      ((summable_nat_add_iff 1).mpr (summable_shiftPS_term m f n)) fun k => ?_
    rw [norm_le_seven_neg_pow_iff_dvd, pow_one, mul_pow, pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  rw [(toZMod_eq_zero_iff_dvd_seven _).mpr htail, add_zero]
  simp

theorem shiftPS_comp (m1 m2 : ℤ_[7]) (f : PowerSeries ℤ_[7]) :
    shiftPS m1 (shiftPS m2 f) = shiftPS (m1 + m2) f := by
  apply PowerSeries.ext; intro n
  rw [← PadicInt.ext_of_toZModPow]
  intro N
  let π : ℤ_[7] →+* ZMod (7 ^ N) := PadicInt.toZModPow N
  have hkill : ∀ (x : ℤ_[7]) (k : ℕ), N ≤ k → π (7 * x) ^ k = 0 := fun x k hk => by
    rw [← map_pow, toZModPow_eq_zero_iff_dvd_seven_pow, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 7 hk) _
  have hred : ∀ (x : ℤ_[7]) (h : PowerSeries ℤ_[7]) (r : ℕ),
      π (PowerSeries.coeff r (shiftPS x h)) =
        ∑ k ∈ Finset.range N, (Nat.choose (r + k) r : ZMod (7 ^ N)) * π (PowerSeries.coeff (r + k) h) * π (7 * x) ^ k := by
    intro x h r
    rw [coeff_shiftPS, ← (summable_shiftPS_term x h r).sum_add_tsum_nat_add N, map_add, map_sum]
    have htail : (7 : ℤ_[7]) ^ N ∣ ∑' k : ℕ,
        ((Nat.choose (r + (k + N)) r : ℕ) : ℤ_[7]) * PowerSeries.coeff (r + (k + N)) h * (7 * x) ^ (k + N) := by
      rw [← norm_le_seven_neg_pow_iff_dvd]
      refine norm_tsum_le_of_forall_norm_le (by positivity)
        ((summable_nat_add_iff N).mpr (summable_shiftPS_term x h r)) fun k => ?_
      rw [norm_le_seven_neg_pow_iff_dvd, mul_pow, pow_add]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    rw [(toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr htail, add_zero]
    refine Finset.sum_congr rfl fun k _ => by simp [π]
  let P : Polynomial (ZMod (7 ^ N)) :=
    ∑ j ∈ Finset.range (n + 2 * N), Polynomial.C (π (PowerSeries.coeff j f)) * Polynomial.X ^ j
  have hP_comp : ∀ (x : ℤ_[7]) (r : ℕ), r < n + N →
      (P.comp (Polynomial.X + Polynomial.C (π (7 * x)))).coeff r =
        π (PowerSeries.coeff r (shiftPS x f)) := by
    intro x r hr
    rw [hred x f r]
    simp only [P, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, poly_finset_sum_coeff, Polynomial.coeff_C_mul]
    simp_rw [poly_X_add_C_pow_coeff]
    trans ∑ k ∈ Finset.range (n + 2 * N - r),
        π (PowerSeries.coeff (r + k) f) * ((Nat.choose (r + k) r : ZMod (7 ^ N)) * π (7 * x) ^ k)
    · simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter (p := fun j => r ≤ j)]
      refine Finset.sum_bij (fun j _ => j - r) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj; exact Finset.mem_range.mpr (by omega)
      · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_filter] at hj1 hj2; omega
      · intro k hk; rw [Finset.mem_range] at hk
        refine ⟨r + k, ?_, by omega⟩; rw [Finset.mem_filter, Finset.mem_range]; omega
      · intro j hj; rw [Finset.mem_filter] at hj
        simp only [show r + (j - r) = j by omega]
    · have hle : N ≤ n + 2 * N - r := by omega
      rw [← Finset.sum_subset (Finset.range_mono hle) (fun k _ hk => by
        rw [Finset.mem_range] at hk; rw [hkill x k (by omega), mul_zero, mul_zero])]
      refine Finset.sum_congr rfl fun k _ => by ring
  let Q1 : Polynomial (ZMod (7 ^ N)) := P.comp (Polynomial.X + Polynomial.C (π (7 * m2)))
  have hQ1_eq : (Q1.comp (Polynomial.X + Polynomial.C (π (7 * m1)))).coeff n =
      π (PowerSeries.coeff n (shiftPS (m1 + m2) f)) := by
    have hassoc : Q1.comp (Polynomial.X + Polynomial.C (π (7 * m1))) =
        P.comp (Polynomial.X + Polynomial.C (π (7 * (m1 + m2)))) := by
      dsimp only [Q1]
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_assoc,
        ← map_add, show π (7 * m1) + π (7 * m2) = π (7 * (m1 + m2)) by
          rw [← map_add]; congr 1; ring]
    rw [hassoc]
    by_cases hN : N = 0
    · subst hN; exact Subsingleton.elim (α := ZMod 1) _ _
    · exact hP_comp (m1 + m2) n (by omega)
  rw [← hQ1_eq, hred m1 (shiftPS m2 f) n]
  have hQ1_c : ∀ k ∈ Finset.range N, Q1.coeff (n + k) = π (PowerSeries.coeff (n + k) (shiftPS m2 f)) :=
    fun k hk => hP_comp m2 (n + k) (by have := Finset.mem_range.mp hk; omega)
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow Q1]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, poly_finset_sum_coeff, Polynomial.coeff_C_mul]
  simp_rw [poly_X_add_C_pow_coeff]
  have hR : ∑ j ∈ Finset.range (Q1.natDegree + 1),
      Q1.coeff j * (if n ≤ j then (Nat.choose j n : ZMod (7 ^ N)) * π (7 * m1) ^ (j - n) else 0) =
      ∑ k ∈ Finset.range N, (Nat.choose (n + k) n : ZMod (7 ^ N)) * Q1.coeff (n + k) * π (7 * m1) ^ k := by
    let M := max (Q1.natDegree + 1) (n + N)
    have h1 : ∑ j ∈ Finset.range (Q1.natDegree + 1),
        Q1.coeff j * (if n ≤ j then (Nat.choose j n : ZMod (7 ^ N)) * π (7 * m1) ^ (j - n) else 0) =
        ∑ j ∈ Finset.range M,
          Q1.coeff j * (if n ≤ j then (Nat.choose j n : ZMod (7 ^ N)) * π (7 * m1) ^ (j - n) else 0) :=
      Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hj => by
        rw [Finset.mem_range] at hj
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [h1]
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter (p := fun j => n ≤ j)]
    trans ∑ k ∈ Finset.range (M - n),
        Q1.coeff (n + k) * ((Nat.choose (n + k) n : ZMod (7 ^ N)) * π (7 * m1) ^ k)
    · refine Finset.sum_bij (fun j _ => j - n) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj; exact Finset.mem_range.mpr (by omega)
      · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_filter] at hj1 hj2; omega
      · intro k hk; rw [Finset.mem_range] at hk
        refine ⟨n + k, ?_, by omega⟩; rw [Finset.mem_filter, Finset.mem_range]; omega
      · intro j hj; rw [Finset.mem_filter] at hj
        simp only [show n + (j - n) = j by omega]
    · have hle : N ≤ M - n := by omega
      rw [← Finset.sum_subset (Finset.range_mono hle) (fun k _ hk => by
        rw [Finset.mem_range] at hk; rw [hkill m1 k (by omega), mul_zero, mul_zero])]
      refine Finset.sum_congr rfl fun k _ => by ring
  rw [hR]
  refine Finset.sum_congr rfl fun k hk => by rw [hQ1_c k hk]

theorem shiftPS_neg_cancel (m : ℤ_[7]) (f : PowerSeries ℤ_[7]) :
    shiftPS (-m) (shiftPS m f) = f := by
  rw [shiftPS_comp, neg_add_cancel, shiftPS_zero]

theorem derivPS_shiftPS (m : ℤ_[7]) (f : PowerSeries ℤ_[7]) :
    derivPS (shiftPS m f) = shiftPS m (derivPS f) := by
  apply PowerSeries.ext; intro n
  rw [coeff_derivPS, coeff_shiftPS, coeff_shiftPS,
    ← ((summable_shiftPS_term m f (n + 1)).hasSum.mul_left ((n + 1 : ℕ) : ℤ_[7])).tsum_eq]
  congr 1; funext k
  rw [coeff_derivPS]
  have hch : (n + 1) * Nat.choose (n + 1 + k) (n + 1) = (n + 1 + k) * Nat.choose (n + k) n := by
    have hgen : ∀ m r : ℕ, (r + 1) * Nat.choose (m + 1) (r + 1) = (m + 1) * Nat.choose m r := by
      intro m; induction m with
      | zero =>
        intro r; cases r with
        | zero => simp
        | succ r => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < r + 2)]
      | succ m ihm =>
        intro r; cases r with
        | zero => simp
        | succ r =>
          have h1 := ihm (r + 1)
          have h2 := ihm r
          rw [Nat.choose_succ_succ (m + 1) (r + 1), mul_add, h1]
          have h3 : (r + 1 + 1) * Nat.choose (m + 1) (r + 1) =
              (r + 1) * Nat.choose (m + 1) (r + 1) + Nat.choose (m + 1) (r + 1) := by ring
          rw [h3, h2, Nat.choose_succ_succ m r]
          ring
    simpa [show n + k + 1 = n + 1 + k by omega] using hgen (n + k) n
  have hchZ : ((n + 1 : ℕ) : ℤ_[7]) * ((Nat.choose (n + 1 + k) (n + 1) : ℕ) : ℤ_[7]) =
      ((n + 1 + k : ℕ) : ℤ_[7]) * ((Nat.choose (n + k) n : ℕ) : ℤ_[7]) := by
    exact_mod_cast hch
  rw [show n + k + 1 = n + 1 + k by omega]
  linear_combination (PowerSeries.coeff (n + 1 + k) f * (7 * m) ^ k) * hchZ

theorem evalPS_shiftPS (m n : ℤ_[7]) (f : PowerSeries ℤ_[7]) :
    evalPS (7 * n) (dvd_mul_right 7 n) (shiftPS m f) =
      evalPS (7 * (n + m)) (dvd_mul_right 7 (n + m)) f := by
  rw [← constantCoeff_shiftPS, shiftPS_comp, constantCoeff_shiftPS]

/-- **Multi-root Factor Peeling in `PowerSeries ℤ_[7]`**:
If `shiftPS m F` has `coeff j = 0` for all `j < k`, then `(X - C (7 * m))^k ∣ F` in `PowerSeries ℤ_[7]`. -/
theorem pow_X_sub_dvd_of_shiftPS_coeff_zero (F : PowerSeries ℤ_[7]) (m : ℤ_[7]) (k : ℕ)
    (h0 : ∀ j < k, PowerSeries.coeff j (shiftPS m F) = 0) :
    (PowerSeries.X - PowerSeries.C (7 * m)) ^ k ∣ F := by
  let G : PowerSeries ℤ_[7] := PowerSeries.mk fun j => PowerSeries.coeff (j + k) (shiftPS m F)
  have hshift : shiftPS m F = PowerSeries.X ^ k * G := by
    apply PowerSeries.ext; intro j
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hkj
    · simp only [G, PowerSeries.coeff_mk, Nat.sub_add_cancel hkj]
    · exact h0 j (by omega)
  refine ⟨shiftPS (-m) G, ?_⟩
  have h1 := congrArg (shiftPS (-m)) hshift
  rw [shiftPS_neg_cancel, map_mul, map_pow, shiftPS_X] at h1
  simpa [mul_neg, sub_eq_add_neg] using h1

/-! ## Section 2: Point Laurent Embeddings `ptLaurentEmb` and Order Theorem -/

/-- Homogeneous evaluation of `g ∈ V d ℤ_[7]` as a power series on disk `Q : Disk11`. -/
noncomputable def evalV_PS (d : ℕ) (g : Stage2.V d ℤ_[7]) (Q : Disk11) : PowerSeries ℤ_[7] :=
  Stage2.evalV d (Stage2.mapV d PowerSeries.C g) (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS

theorem evalPS_evalV_PS (d : ℕ) (g : Stage2.V d ℤ_[7]) (Q : Disk11) (m : ℤ_[7]) :
    evalPS (7 * m) (dvd_mul_right 7 m) (evalV_PS d g Q) =
      Stage2.evalV d g (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 := by
  simp only [evalV_PS, Stage2.mapV_evalV]
  have hmap : Stage2.mapV d (evalPS (7 * m) (dvd_mul_right 7 m)) (Stage2.mapV d PowerSeries.C g) = g := by
    ext t; simp [Stage2.mapV, evalPS_C]
  rw [hmap]; rfl

theorem shiftPS_evalV_PS (d : ℕ) (g : Stage2.V d ℤ_[7]) (Q : Disk11) (m : ℤ_[7]) :
    shiftPS m (evalV_PS d g Q) =
      Stage2.evalV d (Stage2.mapV d PowerSeries.C g)
        (shiftPS m (diskSpec Q).xPS) (shiftPS m (diskSpec Q).yPS) (shiftPS m (diskSpec Q).zPS) := by
  simp only [evalV_PS, Stage2.mapV_evalV]
  congr 1; ext t; simp [Stage2.mapV, shiftPS_C]

private theorem disk_zQ7_ne_zero (Q : Disk11) (m : ℤ_[7]) :
    PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS) ≠ 0 := by
  intro h0
  have hZ : shiftPS m (diskSpec Q).zPS = 0 := by
    apply PowerSeries.ext; intro k
    have hk := congrArg (PowerSeries.coeff k) h0
    rw [PowerSeries.coeff_map, map_zero] at hk
    rw [map_zero]; exact PadicInt.coe_eq_zero.mp hk
  have h7 := congrArg (PowerSeries.map PadicInt.toZMod) hZ
  rw [toZMod_shiftPS, map_zero] at h7
  have h5 : toDualZ7 (diskSpec Q).zPS = modSer5ToDualZ7 (diskZ5 Q) :=
    congrArg modSer5ToDualZ7 (toModSer5_coords Q).2.2
  have h5' : toDualZ7 (diskSpec Q).zPS = 0 := by
    apply DualZ7.ext
    · rw [toDualZ7_c0]; exact congrArg (PowerSeries.coeff 0) h7
    · rw [toDualZ7_c1]; exact congrArg (PowerSeries.coeff 1) h7
  rw [h5'] at h5
  cases Q with
  | P0 =>
    have hc2 : PowerSeries.coeff 2 (PowerSeries.map PadicInt.toZMod (diskSpec .P0).zPS) = 0 := by
      rw [h7, map_zero]
    have h2' : PadicInt.toZModPow 5 (PowerSeries.coeff 2 (diskSpec .P0).zPS) = 1 :=
      congrArg ModSer5.c2 (toModSer5_coords .P0).2.2
    have h2 : PadicInt.toZMod (PowerSeries.coeff 2 (diskSpec .P0).zPS) = 1 := by
      rw [← toZMod_comp_toZModPow 5 (by omega), h2']; decide
    rw [PowerSeries.coeff_map, h2] at hc2; exact one_ne_zero hc2
  | P1 => revert h5; decide
  | P2 => revert h5; decide
  | P3 => revert h5; decide
  | P4 => revert h5; decide
  | P5 => revert h5; decide
  | P6 => revert h5; decide
  | V0 => revert h5; decide
  | V1 => revert h5; decide
  | V2 => revert h5; decide
  | V3 => revert h5; decide

private theorem disk_yL_not_const_Q7 (Q : Disk11) (m : ℤ_[7]) :
    let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
    let yQ := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).yPS)
    let zQ := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS)
    ∀ c : ℚ_[7], ofPSQ yQ / ofPSQ zQ ≠ HahnSeries.C c := by
  intro ofPSQ yQ zQ c hc
  have hz_ne : ofPSQ zQ ≠ 0 := fun h0 => disk_zQ7_ne_zero Q m (ofPS_injective (by rwa [map_zero]))
  have hy_eq : yQ = PowerSeries.C c * zQ :=
    ofPS_injective (by rw [map_mul, ofPS_C, ← hc, div_mul_cancel₀ _ hz_ne])
  have hnorm_ab : ∃ a b : ℤ_[7], (PadicInt.toZMod a ≠ 0 ∨ PadicInt.toZMod b ≠ 0) ∧
      PowerSeries.C a * shiftPS m (diskSpec Q).yPS = PowerSeries.C b * shiftPS m (diskSpec Q).zPS := by
    by_cases hc1 : ‖c‖ ≤ 1
    · let cZ : ℤ_[7] := ⟨c, hc1⟩
      refine ⟨1, cZ, Or.inl (by simp), ?_⟩
      apply PowerSeries.ext; intro k
      have hk := congrArg (PowerSeries.coeff k) hy_eq
      simp only [yQ, zQ, PowerSeries.coeff_map, PowerSeries.coeff_C_mul] at hk
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, one_mul]
      exact PadicInt.coe_inj.mp (by rw [PadicInt.coe_mul]; exact hk)
    · have hc0 : c ≠ 0 := fun h0 => hc1 (by rw [h0, norm_zero]; norm_num)
      have hinv1 : ‖c⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge hc1)
      let ciZ : ℤ_[7] := ⟨c⁻¹, hinv1⟩
      refine ⟨ciZ, 1, Or.inr (by simp), ?_⟩
      apply PowerSeries.ext; intro k
      have hk := congrArg (PowerSeries.coeff k) hy_eq
      simp only [yQ, zQ, PowerSeries.coeff_map, PowerSeries.coeff_C_mul] at hk
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, one_mul]
      apply PadicInt.coe_inj.mp
      rw [PadicInt.coe_mul]
      change c⁻¹ * algebraMap ℤ_[7] ℚ_[7] (PowerSeries.coeff k (shiftPS m (diskSpec Q).yPS)) =
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.coeff k (shiftPS m (diskSpec Q).zPS))
      rw [hk, inv_mul_cancel_left₀ hc0]
  rcases hnorm_ab with ⟨a, b, hab, heq⟩
  have h7 := congrArg (PowerSeries.map PadicInt.toZMod) heq
  rw [map_mul, map_mul, PowerSeries.map_C, PowerSeries.map_C, toZMod_shiftPS, toZMod_shiftPS] at h7
  exact disk_yz_not_proportional_mod7 Q (PadicInt.toZMod a) (PadicInt.toZMod b) hab h7

/-- Local Laurent series embedding `QfFuncField ℚ_[7] →+* LaurentSeries ℚ_[7]` at the point
`diskParamPt Q m` (local uniformizer `T`, so `t = 7 * m + T`). -/
noncomputable def ptLaurentEmb (Q : Disk11) (m : ℤ_[7]) :
    Stage2.QfFuncField ℚ_[7] →+* LaurentSeries ℚ_[7] := by
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  let xQ := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).xPS)
  let yQ := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).yPS)
  let zQ := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS)
  let xL : LaurentSeries ℚ_[7] := ofPSQ xQ / ofPSQ zQ
  let yL : LaurentSeries ℚ_[7] := ofPSQ yQ / ofPSQ zQ
  let polyEmb : Polynomial ℚ_[7] →+* LaurentSeries ℚ_[7] :=
    Polynomial.eval₂RingHom (HahnSeries.C (Γ := ℤ)) yL
  have hpoly_inj : Function.Injective polyEmb := by
    rw [injective_iff_map_eq_zero]
    intro p hp; by_contra hne
    exact laurent_trans_of_not_const yL (disk_yL_not_const_Q7 Q m) p hne hp
  let rfEmb : RatFunc ℚ_[7] →+* LaurentSeries ℚ_[7] := IsFractionRing.lift hpoly_inj
  refine AdjoinRoot.lift rfEmb xL ?_
  have hrf : ∀ p : Polynomial ℚ_[7],
      rfEmb (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p) = polyEmb p :=
    IsFractionRing.lift_algebraMap hpoly_inj
  have hC : ∀ c : ℚ_[7], polyEmb (Polynomial.C c) = HahnSeries.C c :=
    fun c => Polynomial.eval₂_C _ _
  have hX : polyEmb Polynomial.X = yL := Polynomial.eval₂_X _ _
  unfold Stage2.qfPolyY_ratFunc Stage2.qfPolyY
  simp only [Polynomial.eval₂_map, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.eval₂_one, Polynomial.eval₂_ofNat, RingHom.comp_apply,
    hrf, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat, hC, hX]
  have hzq : qfPoly xL yL 1 = 0 := by
    have hz_ne : ofPSQ zQ ≠ 0 := fun h0 => disk_zQ7_ne_zero Q m (ofPS_injective (by rwa [map_zero]))
    have hQ0 : qfPoly xQ yQ zQ = 0 := by
      have h1 := congrArg (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
        (congrArg (shiftPS m) (diskSpec Q).qfPoly_PS)
      rw [Stage2.map_qfPoly, Stage2.map_qfPoly, map_zero, map_zero] at h1
      exact h1
    have h1 : (ofPSQ zQ) ^ 4 * qfPoly xL yL 1 = qfPoly (ofPSQ xQ) (ofPSQ yQ) (ofPSQ zQ) := by
      have hhom := Stage2.qfPoly_homog (ofPSQ zQ) xL yL 1
      rw [mul_one, show ofPSQ zQ * xL = ofPSQ xQ from mul_div_cancel₀ _ hz_ne,
        show ofPSQ zQ * yL = ofPSQ yQ from mul_div_cancel₀ _ hz_ne] at hhom
      exact hhom.symm
    rw [← Stage2.map_qfPoly, hQ0, map_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 4 hz_ne)
  unfold qfPoly at hzq; linear_combination hzq

theorem ptLaurentEmb_toFuncField (Q : Disk11) (m : ℤ_[7]) (k : ℕ) (v : Stage2.V k ℚ_[7]) :
    ptLaurentEmb Q m (Stage2.toFuncField k v) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (Stage2.evalV k (Stage2.mapV k PowerSeries.C v)
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).xPS))
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).yPS))
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS))) /
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS))) ^ k := by
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  let xQ := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).xPS)
  let yQ := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).yPS)
  let zQ := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS)
  have hz_ne : ofPSQ zQ ≠ 0 := fun h0 => disk_zQ7_ne_zero Q m (ofPS_injective (by rwa [map_zero]))
  change ptLaurentEmb Q m (Stage2.affToFuncField ℚ_[7] (Stage2.toAffFunc k v)) = _
  rw [Stage2.toAffFunc_apply, map_sum, map_sum, Stage2.evalV, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hdeg := t.2.1
  have haffX : ptLaurentEmb Q m (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) =
      ofPSQ xQ / ofPSQ zQ := by
    change ptLaurentEmb Q m (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.root (Stage2.qfPolyY ℚ_[7]))) = _
    rw [Stage2.affToFuncField_root]
    unfold ptLaurentEmb; dsimp only
    exact AdjoinRoot.lift_root _
  have haffY : ptLaurentEmb Q m (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) =
      ofPSQ yQ / ofPSQ zQ := by
    change ptLaurentEmb Q m (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) Polynomial.X)) = _
    rw [Stage2.affToFuncField_of]
    unfold ptLaurentEmb; dsimp only
    rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_X _ _
  have hc : ptLaurentEmb Q m (Stage2.affToFuncField ℚ_[7]
      (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (v t))) = HahnSeries.C (v t) := by
    change ptLaurentEmb Q m (Stage2.affToFuncField ℚ_[7]
      (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C (v t)))) = _
    rw [Stage2.affToFuncField_of]
    unfold ptLaurentEmb; dsimp only
    rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_C _ _
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    hc, haffX, haffY, Stage2.mapV, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, ofPS_C]
  simp only [div_pow]
  have hpow : (ofPSQ zQ) ^ k = (ofPSQ zQ) ^ t.1.1 * (ofPSQ zQ) ^ t.1.2.1 * (ofPSQ zQ) ^ t.1.2.2 := by
    rw [← pow_add, ← pow_add, hdeg]
  rw [hpow]; field_simp [hz_ne]; rfl

theorem ptLaurentEmb_toFuncField_Z7 (Q : Disk11) (m : ℤ_[7]) (k : ℕ) (g : Stage2.V k ℤ_[7]) :
    ptLaurentEmb Q m (Stage2.toFuncField k (Stage2.mapV k (algebraMap ℤ_[7] ℚ_[7]) g)) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS k g Q))) /
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS))) ^ k := by
  rw [ptLaurentEmb_toFuncField, shiftPS_evalV_PS]
  congr 2
  rw [Stage2.mapV_evalV]
  congr 1; ext t; simp [Stage2.mapV, PowerSeries.map_C]

private theorem exists_avoiding_hom_Q7 (D0 : Stage2.Div ℚ_[7]) (hD0 : 0 ≤ D0)
    (v : Stage2.Place ℚ_[7]) (d : ℕ)
    (hd : (Stage2.degDiv D0).toNat + Stage2.placeDeg v + 7 ≤ 4 * d) :
    ∃ (g : Stage2.V d ℚ_[7]) (hg : g ≠ 0),
      g ∈ Stage2.homSpace d D0 ∧ Stage2.divHom d g hg v = D0 v := by
  let D1 : Stage2.Div ℚ_[7] := D0 + Finsupp.single v 1
  have hD1_nn : 0 ≤ D1 := add_nonneg hD0 (Finsupp.single_nonneg.mpr (by norm_num))
  have hD0_deg_nn := Stage2.degDiv_nonneg_of_nonneg hD0
  have hD1_deg : Stage2.degDiv D1 = Stage2.degDiv D0 + Stage2.placeDeg v := by
    simp [D1, Stage2.degDiv_single]
  have hpos := Stage2.placeDeg_pos v
  have hfin_lt : Module.finrank ℚ_[7] (Stage2.homSpace d D1) <
      Module.finrank ℚ_[7] (Stage2.homSpace d D0) := by
    rw [Stage2.finrank_homSpace_eq d hD1_nn (by rw [hD1_deg]; omega),
      Stage2.finrank_homSpace_eq d hD0 (by omega), hD1_deg]
    omega
  have hne_sub : ¬ (Stage2.homSpace d D0 ≤ Stage2.homSpace d D1) := fun hle => by
    have := Submodule.finrank_mono hle; omega
  rw [SetLike.not_le_iff_exists] at hne_sub
  rcases hne_sub with ⟨g, hg_D0, hg_not⟩
  have hg_ne : g ≠ 0 := fun h0 => hg_not (h0 ▸ Submodule.zero_mem _)
  refine ⟨g, hg_ne, hg_D0, ?_⟩
  have hge := hg_D0 hg_ne v
  by_contra hne_ord
  apply hg_not
  intro _ u
  simp only [D1, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with huv
  · rw [← huv]; omega
  · rw [add_zero]; exact hg_D0 hg_ne u

noncomputable def diskLchZ (Q : Disk11) : Stage2.V 1 ℤ_[7] := match Q with
  | .P1 => Stage2.monToV 1 0 1 0
  | _ => Stage2.monToV 1 1 0 0

noncomputable def diskPowV1Z (Q : Disk11) (d : ℕ) : Stage2.V d ℤ_[7] := match Q with
  | .P1 => Stage2.monToV d 0 d 0
  | _ => Stage2.monToV d d 0 0

noncomputable def diskLparZ (Q : Disk11) (m : ℤ_[7]) : Stage2.V 1 ℤ_[7] := match Q with
  | .P1 => Stage2.monToV 1 0 0 1 - (7 * m) • Stage2.monToV 1 0 1 0
  | .P6 => Stage2.monToV 1 0 0 1 - ((diskSpec .P6).z0 + 7 * m) • Stage2.monToV 1 1 0 0
  | _ => Stage2.monToV 1 0 1 0 - ((diskSpec Q).y0 + 7 * m) • Stage2.monToV 1 1 0 0

theorem shiftPS_evalV_PS_diskLchZ (Q : Disk11) (m : ℤ_[7]) :
    shiftPS m (evalV_PS 1 (diskLchZ Q) Q) = 1 := by
  cases Q <;> (
    dsimp only [diskLchZ, evalV_PS]
    rw [Stage2.mapV_monToV, Stage2.evalV_monToV (by decide) _ _ _ (diskSpec _).qfPoly_PS]
    simp [diskSpec, DiskSpec.xPS, DiskSpec.yPS, DiskSpec.coordsFromW, map_one])

theorem shiftPS_evalV_PS_diskPowV1Z (Q : Disk11) (d : ℕ) (m : ℤ_[7]) :
    shiftPS m (evalV_PS d (diskPowV1Z Q d) Q) = 1 := by
  cases Q <;> (
    dsimp only [diskPowV1Z, evalV_PS]
    rw [Stage2.mapV_monToV, Stage2.evalV_monToV (by omega) _ _ _ (diskSpec _).qfPoly_PS]
    simp [diskSpec, DiskSpec.xPS, DiskSpec.yPS, DiskSpec.coordsFromW, map_one])

theorem shiftPS_evalV_PS_diskLparZ (Q : Disk11) (m : ℤ_[7]) :
    shiftPS m (evalV_PS 1 (diskLparZ Q m) Q) = PowerSeries.X := by
  cases Q <;> (
    dsimp only [diskLparZ, evalV_PS]
    rw [mapV_sub, Stage2.mapV_smul, evalV_sub, Stage2.evalV_smul,
      Stage2.mapV_monToV, Stage2.evalV_monToV (by decide) _ _ _ (diskSpec _).qfPoly_PS,
      Stage2.mapV_monToV, Stage2.evalV_monToV (by decide) _ _ _ (diskSpec _).qfPoly_PS]
    simp only [diskSpec, DiskSpec.xPS, DiskSpec.yPS, DiskSpec.zPS, DiskSpec.coordsFromW,
      pow_one, pow_zero, mul_one, one_mul, map_sub, map_add, map_mul, map_one, map_zero,
      shiftPS_C, shiftPS_X]
    ring)

/-- **Exact Order Identification**: `ordAt (ptPlace (diskParamPt Q m)) f = (ptLaurentEmb Q m f).order`! -/
theorem ordAt_ptPlace_eq_ptLaurentEmb_order (Q : Disk11) (m : ℤ_[7])
    (f : (Stage2.QfFuncField ℚ_[7])ˣ) :
    Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) f = (ptLaurentEmb Q m f.val).order := by
  let P := Stage2.ptPlace (diskParamPt Q m)
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  let xQ := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).xPS)
  let yQ := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).yPS)
  let zQ := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS)
  have hz_ne : ofPSQ zQ ≠ 0 := fun h0 => disk_zQ7_ne_zero Q m (ofPS_injective (by rwa [map_zero]))
  have hQ0 : qfPoly xQ yQ zQ = 0 := by
    have h1 := congrArg (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
      (congrArg (shiftPS m) (diskSpec Q).qfPoly_PS)
    rw [Stage2.map_qfPoly, Stage2.map_qfPoly, map_zero, map_zero] at h1; exact h1
  -- Step 1: `0 ≤ ordAt P u → 0 ≤ (ptLaurentEmb Q m u).order`!
  have hnn_imp : ∀ u : (Stage2.QfFuncField ℚ_[7])ˣ,
      0 ≤ Stage2.ordAt P u → 0 ≤ (ptLaurentEmb Q m u.val).order := by
    intro u hu
    let Bdiv := Stage2.divNegPart (Stage2.divFuncRaw u)
    have hB_nn : 0 ≤ Bdiv := Stage2.divNegPart_nonneg _
    have hB_P : Bdiv P = 0 := by
      simp only [Bdiv, Stage2.divNegPart, Finsupp.mapRange_apply, Stage2.divFuncRaw_apply]; omega
    let degB : ℕ := (Stage2.degDiv Bdiv).toNat + 5
    obtain ⟨Bv, hBv_ne, hBv_mem, hBv_ord⟩ := exists_avoiding_hom_Q7 Bdiv hB_nn P degB (by
      have := Stage2.degDiv_nonneg_of_nonneg hB_nn; simp [P, Stage2.placeDeg_ptPlace]; omega)
    have hBv_P0 : Stage2.divHom degB Bv hBv_ne P = 0 := by rw [hBv_ord, hB_P]
    have huB_mem : u.val * Stage2.toFuncField degB Bv ∈ Stage2.rrSpace (degB • Stage2.H_Z ℚ_[7]) := by
      intro h0 p
      have hu_eq : Units.mk0 (u.val * Stage2.toFuncField degB Bv) h0 = u * Stage2.toFuncFieldUnit degB Bv hBv_ne := by
        ext; rfl
      rw [hu_eq, Stage2.ordAt_mul]
      have h1 := hBv_mem hBv_ne p
      have h2 := congrFun (congrArg DFunLike.coe (Stage2.divPosPart_sub_divNegPart (Stage2.divFuncRaw u))) p
      have h3 : 0 ≤ Stage2.divPosPart (Stage2.divFuncRaw u) p := Stage2.divPosPart_nonneg _ p
      dsimp only [Bdiv] at h1
      simp only [Stage2.divHom, Finsupp.add_apply, Finsupp.sub_apply, Stage2.divFuncRaw_apply,
        Finsupp.smul_apply, nsmul_eq_mul] at h1 h2 ⊢
      omega
    obtain ⟨Av, hAv_eq⟩ := Stage2.toFuncField_surj_rrSpace degB huB_mem
    have hu_div : u.val = Stage2.toFuncField degB Av / Stage2.toFuncField degB Bv :=
      eq_div_of_mul_eq (Stage2.toFuncFieldUnit degB Bv hBv_ne).ne_zero hAv_eq.symm
    have hB_ev_ne : Stage2.evalV degB Bv ((diskParam Q m).1 : ℚ_[7]) ((diskParam Q m).2.1 : ℚ_[7])
        ((diskParam Q m).2.2 : ℚ_[7]) ≠ 0 :=
      (Stage2.divHom_ptPlace_pos_iff degB Bv hBv_ne _ _ _
        (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m)).not.mp (by change ¬ (0 < Stage2.divHom degB Bv hBv_ne P); omega)
    have hB_c0 : PowerSeries.constantCoeff (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Bv) xQ yQ zQ) ≠ 0 := by
      rw [Stage2.mapV_evalV]
      have hx0 : PowerSeries.constantCoeff xQ = ((diskParam Q m).1 : ℚ_[7]) := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; rfl
      have hy0 : PowerSeries.constantCoeff yQ = ((diskParam Q m).2.1 : ℚ_[7]) := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; rfl
      have hz0 : PowerSeries.constantCoeff zQ = ((diskParam Q m).2.2 : ℚ_[7]) := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; rfl
      have hmapC : Stage2.mapV degB PowerSeries.constantCoeff (Stage2.mapV degB PowerSeries.C Bv) = Bv := by
        ext t; simp [Stage2.mapV]
      rw [hx0, hy0, hz0, hmapC]; exact hB_ev_ne
    have hB_unit : IsUnit (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Bv) xQ yQ zQ) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hB_c0)
    let qPS : PowerSeries ℚ_[7] :=
      Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Av) xQ yQ zQ * hB_unit.unit⁻¹.1
    have hemb_q : ptLaurentEmb Q m u.val = ofPSQ qPS := by
      have hemb_u : ptLaurentEmb Q m u.val =
          ofPSQ (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Av) xQ yQ zQ) /
          ofPSQ (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Bv) xQ yQ zQ) := by
        rw [hu_div, map_div₀, ptLaurentEmb_toFuncField, ptLaurentEmb_toFuncField,
          div_div_div_cancel_right₀ (pow_ne_zero degB hz_ne)]
      rw [hemb_u, div_eq_iff (fun h0 => hB_unit.ne_zero (ofPS_injective (by rwa [map_zero]))),
        ← map_mul]
      congr 1; dsimp only [qPS]; rw [mul_assoc, hB_unit.val_inv_mul, mul_one]
    rw [hemb_q]
    exact ofPS_order_nonneg qPS
  -- Step 2: Construct explicit uniformizer `uPar = Lpar / Lch` with `ptLaurentEmb Q m uPar = T`!
  let LchZ := diskLchZ Q
  let LparZ := diskLparZ Q m
  have hLch_ps : shiftPS m (evalV_PS 1 LchZ Q) = 1 := shiftPS_evalV_PS_diskLchZ Q m
  have hLpar_ps : shiftPS m (evalV_PS 1 LparZ Q) = PowerSeries.X := shiftPS_evalV_PS_diskLparZ Q m
  let Lch := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) LchZ
  let Lpar := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) LparZ
  have hLch_ne : Lch ≠ 0 := by
    intro h0
    have h1 := ptLaurentEmb_toFuncField_Z7 Q m 1 LchZ
    change ptLaurentEmb Q m (Stage2.toFuncField 1 Lch) = _ at h1
    rw [h0, map_zero, map_zero, hLch_ps, map_one, map_one] at h1
    exact one_ne_zero (div_eq_zero_iff.mp h1.symm |>.resolve_right (by simpa using hz_ne))
  have hLpar_ne : Lpar ≠ 0 := by
    intro h0
    have h1 := ptLaurentEmb_toFuncField_Z7 Q m 1 LparZ
    change ptLaurentEmb Q m (Stage2.toFuncField 1 Lpar) = _ at h1
    rw [h0, map_zero, map_zero, hLpar_ps, PowerSeries.map_X] at h1
    have hX0 : ofPSQ (PowerSeries.X : PowerSeries ℚ_[7]) = 0 :=
      (div_eq_zero_iff.mp h1.symm).resolve_right (by simpa using hz_ne)
    have h1c := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff (1 : ℕ)) hX0
    rw [ofPS_coeff_nat, PowerSeries.coeff_X, if_pos rfl, HahnSeries.coeff_zero] at h1c
    exact one_ne_zero h1c
  let uPar : (Stage2.QfFuncField ℚ_[7])ˣ :=
    Stage2.toFuncFieldUnit 1 Lpar hLpar_ne / Stage2.toFuncFieldUnit 1 Lch hLch_ne
  have huPar_emb : ptLaurentEmb Q m uPar.val = ofPSQ PowerSeries.X := by
    have huv : uPar.val = Stage2.toFuncField 1 Lpar / Stage2.toFuncField 1 Lch := by
      simp [uPar, Stage2.toFuncFieldUnit]
    rw [huv, map_div₀, ptLaurentEmb_toFuncField_Z7 Q m 1 LparZ, ptLaurentEmb_toFuncField_Z7 Q m 1 LchZ,
      div_div_div_cancel_right₀ (pow_ne_zero 1 hz_ne), hLpar_ps, hLch_ps,
      PowerSeries.map_X, map_one, map_one, div_one]
  have hX_ord : (ofPSQ (PowerSeries.X : PowerSeries ℚ_[7])).order = 1 :=
    Stage2.laurent_order_eq (by
        show (ofPSQ (PowerSeries.X : PowerSeries ℚ_[7])).coeff (1 : ℕ) ≠ 0
        rw [ofPS_coeff_nat]; simp)
      (fun j hj => by
        cases j with
        | ofNat k =>
          rw [Int.ofNat_eq_natCast] at hj ⊢
          have hk0 : k = 0 := by omega
          subst hk0; rw [ofPS_coeff_nat]; simp
        | negSucc k => exact ofPS_coeff_neg _ (Int.negSucc_lt_zero k))
  have huPar_ord_ge : 1 ≤ Stage2.ordAt P uPar := by
    have hch_ev : Stage2.evalV 1 Lch ((diskParam Q m).1 : ℚ_[7]) ((diskParam Q m).2.1 : ℚ_[7])
        ((diskParam Q m).2.2 : ℚ_[7]) = 1 := by
      have h1 := congrArg (fun s => algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff s)) hLch_ps
      rw [constantCoeff_shiftPS, evalPS_evalV_PS, map_one, map_one] at h1
      rw [Stage2.mapV_evalV] at h1; exact h1
    have hpar_ev : Stage2.evalV 1 Lpar ((diskParam Q m).1 : ℚ_[7]) ((diskParam Q m).2.1 : ℚ_[7])
        ((diskParam Q m).2.2 : ℚ_[7]) = 0 := by
      have h1 := congrArg (fun s => algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff s)) hLpar_ps
      rw [constantCoeff_shiftPS, evalPS_evalV_PS, PowerSeries.constantCoeff_X, map_zero] at h1
      rw [Stage2.mapV_evalV] at h1; exact h1
    have hord_ch : Stage2.divHom 1 Lch hLch_ne P = 0 := by
      have hnn := Stage2.divHom_nonneg 1 Lch hLch_ne P
      simp only [Finsupp.zero_apply] at hnn
      have hnot := (Stage2.divHom_ptPlace_pos_iff 1 Lch hLch_ne _ _ _
        (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m)).not.mpr (by rw [hch_ev]; exact one_ne_zero)
      change ¬ (0 < Stage2.divHom 1 Lch hLch_ne P) at hnot; omega
    have hord_par : 1 ≤ Stage2.divHom 1 Lpar hLpar_ne P := by
      have hpos := (Stage2.divHom_ptPlace_pos_iff 1 Lpar hLpar_ne _ _ _
        (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m)).mpr hpar_ev
      change 0 < Stage2.divHom 1 Lpar hLpar_ne P at hpos; omega
    have hdiff : Stage2.ordAt P uPar = Stage2.divHom 1 Lpar hLpar_ne P - Stage2.divHom 1 Lch hLch_ne P := by
      simp [uPar, Stage2.ordAt_div, Stage2.divHom, Stage2.divFuncRaw_apply]
    omega
  -- Show `ordAt P uPar = 1` by comparing with an abstract uniformizer `π` of `P`!
  have huPar_ord_eq : Stage2.ordAt P uPar = 1 := by
    -- Existence of a uniformizer `π` with `ordAt P π = 1`: take `exists_avoiding_hom_Q7` on `0` and `single P 1`!
    obtain ⟨g1, hg1_ne, hg1_mem, hg1_ord⟩ := exists_avoiding_hom_Q7
      (Finsupp.single P 1) (Finsupp.single_nonneg.mpr (by norm_num)) P 5
      (by simp [P, Stage2.degDiv_single, Stage2.placeDeg_ptPlace])
    obtain ⟨g0, hg0_ne, _, hg0_ord⟩ := exists_avoiding_hom_Q7
      0 le_rfl P 5 (by simp [P, Stage2.placeDeg_ptPlace])
    let π : (Stage2.QfFuncField ℚ_[7])ˣ :=
      Stage2.toFuncFieldUnit 5 g1 hg1_ne / Stage2.toFuncFieldUnit 5 g0 hg0_ne
    have hπ_ord : Stage2.ordAt P π = 1 := by
      have hdiff : Stage2.ordAt P π = Stage2.divHom 5 g1 hg1_ne P - Stage2.divHom 5 g0 hg0_ne P := by
        simp [π, Stage2.ordAt_div, Stage2.divHom, Stage2.divFuncRaw_apply]
      rw [hdiff, hg1_ord, hg0_ord]; simp
    have hord_emb_zpow : ∀ (x : (Stage2.QfFuncField ℚ_[7])ˣ) (k : ℤ),
        (ptLaurentEmb Q m (x ^ k).val).order = k * (ptLaurentEmb Q m x.val).order := by
      intro x k
      have hx0 : ptLaurentEmb Q m x.val ≠ 0 :=
        fun h0 => x.ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))
      have hnat : ∀ n : ℕ, (ptLaurentEmb Q m (x ^ n).val).order = (n : ℤ) * (ptLaurentEmb Q m x.val).order := fun n => by
        induction n with
        | zero => simp
        | succ r ih =>
          rw [pow_succ, Units.val_mul, map_mul,
            HahnSeries.order_mul (fun h0 => (x ^ r).ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))) hx0, ih]
          push_cast; ring
      cases k with
      | ofNat n => simpa using hnat n
      | negSucc n =>
        have hmul : ptLaurentEmb Q m (x ^ Int.negSucc n).val * ptLaurentEmb Q m (x ^ (n + 1)).val = 1 := by
          rw [← map_mul, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
            show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero, Units.val_one, map_one]
        have h1 := congrArg HahnSeries.order hmul
        rw [HahnSeries.order_mul
          (fun h0 => (x ^ Int.negSucc n).ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm)))
          (fun h0 => (x ^ (n + 1)).ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))),
          HahnSeries.order_one, hnat (n + 1)] at h1
        have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
        rw [this] at h1 ⊢; linarith
    have hord0_imp : ∀ u : (Stage2.QfFuncField ℚ_[7])ˣ,
        Stage2.ordAt P u = 0 → (ptLaurentEmb Q m u.val).order = 0 := by
      intro u hu
      have h1 := hnn_imp u (by omega)
      have h2 := hnn_imp u⁻¹ (by rw [Stage2.ordAt_inv]; omega)
      have hmul : ptLaurentEmb Q m u.val * ptLaurentEmb Q m u⁻¹.val = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      have ho := congrArg HahnSeries.order hmul
      rw [HahnSeries.order_mul
        (fun h0 => u.ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm)))
        (fun h0 => u⁻¹.ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))),
        HahnSeries.order_one] at ho
      omega
    set k := Stage2.ordAt P uPar
    have hrat0 : Stage2.ordAt P (uPar / π ^ k) = 0 := by
      rw [Stage2.ordAt_div, Stage2.ordAt_zpow, hπ_ord]; ring
    have hemb0 := hord0_imp (uPar / π ^ k) hrat0
    have hmul : ptLaurentEmb Q m (uPar / π ^ k).val * ptLaurentEmb Q m (π ^ k).val = ptLaurentEmb Q m uPar.val := by
      rw [← map_mul, ← Units.val_mul, div_mul_cancel]
    have ho := congrArg HahnSeries.order hmul
    rw [HahnSeries.order_mul
      (fun h0 => (uPar / π ^ k).ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm)))
      (fun h0 => (π ^ k).ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))),
      hemb0, zero_add, hord_emb_zpow, huPar_emb, hX_ord] at ho
    have hπ_nn : 0 ≤ (ptLaurentEmb Q m π.val).order := hnn_imp π (by omega)
    have hπ_pos : 1 ≤ (ptLaurentEmb Q m π.val).order := by
      by_contra hlt; have h0 : (ptLaurentEmb Q m π.val).order = 0 := by omega
      rw [h0, mul_zero] at ho; omega
    nlinarith
  -- Step 3: Conclude for ANY `f : (QfFuncField ℚ_[7])ˣ` via `f = (f / uPar^e) * uPar^e`!
  have hord0_imp : ∀ u : (Stage2.QfFuncField ℚ_[7])ˣ,
      Stage2.ordAt P u = 0 → (ptLaurentEmb Q m u.val).order = 0 := by
    intro u hu
    have h1 := hnn_imp u (by omega)
    have h2 := hnn_imp u⁻¹ (by rw [Stage2.ordAt_inv]; omega)
    have hmul : ptLaurentEmb Q m u.val * ptLaurentEmb Q m u⁻¹.val = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have ho := congrArg HahnSeries.order hmul
    rw [HahnSeries.order_mul
      (fun h0 => u.ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm)))
      (fun h0 => u⁻¹.ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))),
      HahnSeries.order_one] at ho
    omega
  let e := Stage2.ordAt P f
  have hrat0 : Stage2.ordAt P (f / uPar ^ e) = 0 := by
    rw [Stage2.ordAt_div, Stage2.ordAt_zpow, huPar_ord_eq]; ring
  have hemb0 := hord0_imp (f / uPar ^ e) hrat0
  have hmul : ptLaurentEmb Q m (f / uPar ^ e).val * ptLaurentEmb Q m (uPar ^ e).val = ptLaurentEmb Q m f.val := by
    rw [← map_mul, ← Units.val_mul, div_mul_cancel]
  have ho := congrArg HahnSeries.order hmul
  rw [HahnSeries.order_mul
    (fun h0 => (f / uPar ^ e).ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm)))
    (fun h0 => (uPar ^ e).ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))),
    hemb0, zero_add] at ho
  rw [← ho]
  have huPar_zpow : (ptLaurentEmb Q m (uPar ^ e).val).order = e := by
    have hnat : ∀ n : ℕ, (ptLaurentEmb Q m (uPar ^ n).val).order = (n : ℤ) := fun n => by
      induction n with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, Units.val_mul, map_mul,
          HahnSeries.order_mul
            (fun h0 => (uPar ^ r).ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm)))
            (fun h0 => uPar.ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))),
          ih, huPar_emb, hX_ord]
        push_cast; ring
    cases e with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      have hm : ptLaurentEmb Q m (uPar ^ Int.negSucc n).val * ptLaurentEmb Q m (uPar ^ (n + 1)).val = 1 := by
        rw [← map_mul, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
          show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero, Units.val_one, map_one]
      have h1 := congrArg HahnSeries.order hm
      rw [HahnSeries.order_mul
        (fun h0 => (uPar ^ Int.negSucc n).ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm)))
        (fun h0 => (uPar ^ (n + 1)).ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))),
        HahnSeries.order_one, hnat (n + 1)] at h1
      have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
      rw [this] at h1 ⊢; linarith
  exact huPar_zpow.symm

/-- **Exact Order of `evalV_PS` at `7 * m` Equals `divHom` Order**:
For any primitive `g ∈ V d ℤ_[7]` (`gQ7 ≠ 0`), `shiftPS m (evalV_PS d g Q)` has vanishing order
`divHom d gQ7 _ (ptPlace (diskParamPt Q m))`! -/
theorem coeff_shiftPS_evalV_PS_zero_of_lt_divHom (d : ℕ) (g : Stage2.V d ℤ_[7])
    (hg : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g ≠ 0) (Q : Disk11) (m : ℤ_[7])
    {j : ℕ} (hj : (j : ℤ) < Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g) hg
      (Stage2.ptPlace (diskParamPt Q m))) :
    PowerSeries.coeff j (shiftPS m (evalV_PS d g Q)) = 0 := by
  let gQ7 := Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g
  let LchZ := diskPowV1Z Q d
  have hLch_ps : shiftPS m (evalV_PS d LchZ Q) = 1 := shiftPS_evalV_PS_diskPowV1Z Q d m
  let Lch := Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) LchZ
  have hLch_ne : Lch ≠ 0 := by
    intro h0
    have h1 := ptLaurentEmb_toFuncField_Z7 Q m d LchZ
    change ptLaurentEmb Q m (Stage2.toFuncField d Lch) = _ at h1
    rw [h0, map_zero, map_zero, hLch_ps, map_one, map_one] at h1
    exact one_ne_zero (div_eq_zero_iff.mp h1.symm |>.resolve_right
      (pow_ne_zero d (fun h => disk_zQ7_ne_zero Q m (ofPS_injective (by rwa [map_zero])))))
  have hLch_ord : Stage2.divHom d Lch hLch_ne (Stage2.ptPlace (diskParamPt Q m)) = 0 := by
    have hch_ev : Stage2.evalV d Lch ((diskParam Q m).1 : ℚ_[7]) ((diskParam Q m).2.1 : ℚ_[7])
        ((diskParam Q m).2.2 : ℚ_[7]) = 1 := by
      have h1 := congrArg (fun s => algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff s)) hLch_ps
      rw [constantCoeff_shiftPS, evalPS_evalV_PS, map_one, map_one] at h1
      rw [Stage2.mapV_evalV] at h1; exact h1
    have hnn := Stage2.divHom_nonneg d Lch hLch_ne (Stage2.ptPlace (diskParamPt Q m))
    simp only [Finsupp.zero_apply] at hnn
    have hnot := (Stage2.divHom_ptPlace_pos_iff d Lch hLch_ne _ _ _
      (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m)).not.mpr (by rw [hch_ev]; exact one_ne_zero)
    change ¬ (0 < Stage2.divHom d Lch hLch_ne (Stage2.ptPlace (diskParamPt Q m))) at hnot; omega
  let u : (Stage2.QfFuncField ℚ_[7])ˣ :=
    Stage2.toFuncFieldUnit d gQ7 hg / Stage2.toFuncFieldUnit d Lch hLch_ne
  have hu_ord : Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u =
      Stage2.divHom d gQ7 hg (Stage2.ptPlace (diskParamPt Q m)) := by
    have hdiff : Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u =
        Stage2.divHom d gQ7 hg (Stage2.ptPlace (diskParamPt Q m)) -
        Stage2.divHom d Lch hLch_ne (Stage2.ptPlace (diskParamPt Q m)) := by
      simp [u, Stage2.ordAt_div, Stage2.divHom, Stage2.divFuncRaw_apply]
    rw [hdiff, hLch_ord, sub_zero]
  have hu_emb : ptLaurentEmb Q m u.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d g Q))) := by
    have huv : u.val = Stage2.toFuncField d gQ7 / Stage2.toFuncField d Lch := by
      simp [u, Stage2.toFuncFieldUnit]
    have hz_ne : (HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS))) ^ d ≠ 0 :=
      pow_ne_zero d (fun h => disk_zQ7_ne_zero Q m (ofPS_injective (by rwa [map_zero])))
    rw [huv, map_div₀, ptLaurentEmb_toFuncField_Z7 Q m d g, ptLaurentEmb_toFuncField_Z7 Q m d LchZ,
      div_div_div_cancel_right₀ hz_ne, hLch_ps, map_one, map_one, div_one]
  have hord_lt : (j : ℤ) < (HahnSeries.ofPowerSeries ℤ ℚ_[7]
      (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d g Q)))).order := by
    rw [← hu_emb, ← ordAt_ptPlace_eq_ptLaurentEmb_order Q m u, hu_ord]; exact hj
  have hcj : (HahnSeries.ofPowerSeries ℤ ℚ_[7]
      (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d g Q)))).coeff (j : ℤ) = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_order hord_lt
  rw [ofPS_coeff_nat, PowerSeries.coeff_map] at hcj
  exact PadicInt.coe_eq_zero.mp hcj

/-- **Exact Multi-Root Weierstrass Factorization in `PowerSeries ℤ_[7]`**:
Given a finite multiset/family `(m k)_{k ∈ J}` in disk `Q` and `g ∈ V d ℤ_[7]` whose divisor
`divHom d gQ7` dominates `∑ k ∈ J, ptPlace (diskParamPt Q (m k))`, then
`(∏ k ∈ J, (X - C (7 * m k))) ∣ evalV_PS d g Q` in `PowerSeries ℤ_[7]`! -/
theorem prod_X_sub_dvd_evalV_PS {ι : Type*} (J : Finset ι) (m : ι → ℤ_[7])
    (d : ℕ) (g : Stage2.V d ℤ_[7]) (hg : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g ≠ 0) (Q : Disk11)
    (hle : ∑ k ∈ J, Finsupp.single (Stage2.ptPlace (diskParamPt Q (m k))) (1 : ℤ) ≤
      Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g) hg) :
    (∏ k ∈ J, (PowerSeries.X - PowerSeries.C (7 * m k))) ∣ evalV_PS d g Q := by
  -- Group `J` by distinct values of `m` (image `M := J.image m`)!
  let M : Finset ℤ_[7] := J.image m
  have hprod_eq : ∏ k ∈ J, (PowerSeries.X - PowerSeries.C (7 * m k)) =
      ∏ a ∈ M, (PowerSeries.X - PowerSeries.C (7 * a)) ^ (J.filter (fun k => m k = a)).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem m hk)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
  rw [hprod_eq]
  -- Prove by induction on `S ⊆ M` that `∏ a ∈ S, (X - C (7 * a))^{mult a} ∣ evalV_PS d g Q`!
  have hdiv_S : ∀ S : Finset ℤ_[7], S ⊆ M →
      (∏ a ∈ S, (PowerSeries.X - PowerSeries.C (7 * a)) ^ (J.filter (fun k => m k = a)).card) ∣ evalV_PS d g Q := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a S ha ih =>
      intro hsub
      rcases ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)) with ⟨H, hH⟩
      rw [Finset.prod_insert ha]
      -- Show `shiftPS a H` vanishes to order `k_a := (J.filter (m = a)).card`!
      let ka := (J.filter (fun k => m k = a)).card
      have hord_a : (ka : ℤ) ≤ Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g) hg
          (Stage2.ptPlace (diskParamPt Q a)) := by
        have h1 := hle (Stage2.ptPlace (diskParamPt Q a))
        have hsum_val : (∑ k ∈ J, Finsupp.single (Stage2.ptPlace (diskParamPt Q (m k))) (1 : ℤ))
            (Stage2.ptPlace (diskParamPt Q a)) = (ka : ℤ) := by
          have hsum_app : ∀ (s : Finset ι) (f : ι → Stage2.Div ℚ_[7]) (u : Stage2.Place ℚ_[7]),
              (∑ x ∈ s, f x) u = ∑ x ∈ s, f x u := fun s f u => by
            induction s using Finset.cons_induction with
            | empty => simp
            | cons x s hx ihs => simp [ihs]
          rw [hsum_app, ← Finset.sum_filter_add_sum_filter_not J (fun k => m k = a)]
          have h0 : ∑ k ∈ J.filter (fun k => ¬ m k = a),
              Finsupp.single (Stage2.ptPlace (diskParamPt Q (m k))) (1 : ℤ) (Stage2.ptPlace (diskParamPt Q a)) = 0 :=
            Finset.sum_eq_zero fun k hk => Finsupp.single_eq_of_ne (fun heq =>
              (Finset.mem_filter.mp hk).2 (ptPlace_diskParamPt_inj heq).2.symm)
          rw [h0, add_zero]
          have h1s : ∑ k ∈ J.filter (fun k => m k = a),
              Finsupp.single (Stage2.ptPlace (diskParamPt Q (m k))) (1 : ℤ) (Stage2.ptPlace (diskParamPt Q a)) =
              ∑ _ ∈ J.filter (fun k => m k = a), (1 : ℤ) :=
            Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2, Finsupp.single_eq_same]
          rw [h1s, Finset.sum_const, nsmul_eq_mul, mul_one]
        omega
      -- Every factor `shiftPS a (X - C (7*b))` (`b ∈ S`, `b ≠ a`) has NONZERO constant coeff `7*(a - b)`!
      let P_S : PowerSeries ℤ_[7] := ∏ b ∈ S, (PowerSeries.X - PowerSeries.C (7 * b)) ^ (J.filter (fun k => m k = b)).card
      have hPS_c0 : PowerSeries.constantCoeff (shiftPS a P_S) ≠ 0 := by
        dsimp only [P_S]; rw [map_prod, map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
        rw [map_pow, map_pow]
        refine pow_ne_zero _ ?_
        rw [map_sub, shiftPS_X, shiftPS_C, map_sub, map_add, PowerSeries.constantCoeff_X, zero_add,
          PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C]
        intro h0
        have hab : 7 * a = 7 * b := sub_eq_zero.mp h0
        have h7ne : (7 : ℤ_[7]) ≠ 0 := fun hz => by
          have := congrArg (fun z : ℤ_[7] => (z : ℚ_[7])) hz; norm_num at this
        exact ha (mul_left_cancel₀ h7ne hab ▸ hb)
      have hH_zero : ∀ j < ka, PowerSeries.coeff j (shiftPS a H) = 0 := by
        intro j
        induction j using Nat.strong_induction_on with
        | ind j ihj =>
          intro hj
          have hprod0 : PowerSeries.coeff j (shiftPS a P_S * shiftPS a H) = 0 := by
            rw [← map_mul, ← hH]
            exact coeff_shiftPS_evalV_PS_zero_of_lt_divHom d g hg Q a (by omega)
          rw [PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s =>
              PowerSeries.coeff r (shiftPS a P_S) * PowerSeries.coeff s (shiftPS a H)),
            Finset.sum_eq_single 0] at hprod0
          · rw [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff] at hprod0
            exact (mul_eq_zero.mp hprod0).resolve_left hPS_c0
          · intro r hr hr0
            have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            rw [ihj (j - r) (by omega) (by omega), mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) hnot
      rcases pow_X_sub_dvd_of_shiftPS_coeff_zero H a ka hH_zero with ⟨H', hH'⟩
      refine ⟨H', ?_⟩
      rw [hH, hH']; ring
  exact hdiv_S M Finset.Subset.rfl

/-- If `F = (∏ k ∈ J, (X - C (7 * m k))) * u` in `PowerSeries ℤ_[7]` and `ord_{diskPt7 Q}(gbar) = J.card`,
then `u` is a unit in `PowerSeries ℤ_[7]` (`PadicInt.toZMod (constantCoeff u) ≠ 0`)! -/
theorem isUnit_cofactor_of_mod7_ord {ι : Type*} (J : Finset ι) (m : ι → ℤ_[7])
    (d : ℕ) (g : Stage2.V d ℤ_[7]) (gbar : Stage2.V d (ZMod 7))
    (hg_red : Stage2.mapV d PadicInt.toZMod g = gbar) (hgbar_ne : gbar ≠ 0) (Q : Disk11)
    (hord7 : Stage2.divHom d gbar hgbar_ne (Stage2.ptPlace (diskPt7 Q)) = J.card)
    (u : PowerSeries ℤ_[7])
    (hfac : evalV_PS d g Q = (∏ k ∈ J, (PowerSeries.X - PowerSeries.C (7 * m k))) * u) :
    PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0 := by
  intro hu0
  let map7 : PowerSeries ℤ_[7] →+* PowerSeries (ZMod 7) := PowerSeries.map PadicInt.toZMod
  let ofPS7 := HahnSeries.ofPowerSeries ℤ (ZMod 7)
  have h7prod : map7 (∏ k ∈ J, (PowerSeries.X - PowerSeries.C (7 * m k))) = PowerSeries.X ^ J.card := by
    rw [map_prod, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sub, PowerSeries.map_X, PowerSeries.map_C, map_mul,
      show PadicInt.toZMod (7 : ℤ_[7]) = 0 by rw [toZMod_eq_zero_iff_dvd_seven],
      zero_mul, map_zero, sub_zero]
  have hmap7 : map7 (evalV_PS d g Q) = PowerSeries.X ^ J.card * map7 u := by
    rw [hfac, map_mul, h7prod]
  -- Since `constantCoeff (map7 u) = 0`, `map7 (evalV_PS d g Q)` has order `≥ J.card + 1` in `LaurentSeries (ZMod 7)`!
  have hord_ge : (J.card + 1 : ℤ) ≤ (ofPS7 (map7 (evalV_PS d g Q))).order ∨
      ofPS7 (map7 (evalV_PS d g Q)) = 0 := by
    by_cases hz : ofPS7 (map7 (evalV_PS d g Q)) = 0
    · exact Or.inr hz
    · left
      by_contra hlt; push Not at hlt
      have hnn : 0 ≤ (ofPS7 (map7 (evalV_PS d g Q))).order := ofPS_order_nonneg _
      let r : ℕ := (ofPS7 (map7 (evalV_PS d g Q))).order.toNat
      have hr_le : r ≤ J.card := by omega
      have hcr : PowerSeries.coeff r (map7 (evalV_PS d g Q)) = 0 := by
        rw [hmap7, PowerSeries.coeff_X_pow_mul']
        split_ifs with hge
        · have hreq : r = J.card := by omega
          rw [hreq, Nat.sub_self, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hu0]
        · rfl
      have htop := HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hz).symm
      rw [show (ofPS7 (map7 (evalV_PS d g Q))).order = (r : ℤ) by omega] at htop
      exact htop (by rw [ofPS_coeff_nat]; exact hcr)
  let x7 := map7 (diskSpec Q).xPS
  let y7 := map7 (diskSpec Q).yPS
  let z7 := map7 (diskSpec Q).zPS
  have hz_ne : ofPS7 z7 ≠ 0 := fun h0 => by
    have h7 : z7 = 0 := ofPS_injective (by rwa [map_zero])
    have h5 : toDualZ7 (diskSpec Q).zPS = modSer5ToDualZ7 (diskZ5 Q) :=
      congrArg modSer5ToDualZ7 (toModSer5_coords Q).2.2
    have h5' : toDualZ7 (diskSpec Q).zPS = 0 := by
      apply DualZ7.ext
      · rw [toDualZ7_c0]; exact congrArg (PowerSeries.coeff 0) h7
      · rw [toDualZ7_c1]; exact congrArg (PowerSeries.coeff 1) h7
    rw [h5'] at h5
    cases Q with
    | P0 =>
      have hc2 : PowerSeries.coeff 2 z7 = 0 := by rw [h7, map_zero]
      have h2' : PadicInt.toZModPow 5 (PowerSeries.coeff 2 (diskSpec .P0).zPS) = 1 :=
        congrArg ModSer5.c2 (toModSer5_coords .P0).2.2
      have h2 : PadicInt.toZMod (PowerSeries.coeff 2 (diskSpec .P0).zPS) = 1 := by
        rw [← toZMod_comp_toZModPow 5 (by omega), h2']; exact map_one _
      rw [PowerSeries.coeff_map, h2] at hc2; exact one_ne_zero hc2
    | P1 => revert h5; decide
    | P2 => revert h5; decide
    | P3 => revert h5; decide
    | P4 => revert h5; decide
    | P5 => revert h5; decide
    | P6 => revert h5; decide
    | V0 => revert h5; decide
    | V1 => revert h5; decide
    | V2 => revert h5; decide
    | V3 => revert h5; decide
  let Lch := diskLch7 Q
  let Lpar := diskLpar7 Q
  let powV1 := diskPowV17 Q d
  have hLch_ps : Stage2.evalV 1 (Stage2.mapV 1 PowerSeries.C Lch) x7 y7 z7 = 1 := diskLch7_ps Q
  have hLch_d_ps : Stage2.evalV d (Stage2.mapV d PowerSeries.C powV1) x7 y7 z7 = 1 := diskPowV17_ps Q d
  have hLpar_ps : Stage2.evalV 1 (Stage2.mapV 1 PowerSeries.C Lpar) x7 y7 z7 = PowerSeries.X := diskLpar7_ps Q
  have hLch_ne : Lch ≠ 0 := by
    intro h0; rw [h0, Stage2.mapV_zero, Stage2.evalV_zero] at hLch_ps; exact zero_ne_one hLch_ps
  have hLpar_ne : Lpar ≠ 0 := by
    intro h0; rw [h0, Stage2.mapV_zero, Stage2.evalV_zero] at hLpar_ps
    have h1 := congrArg (PowerSeries.coeff 1) hLpar_ps
    simp at h1
  have hLch_d_ne : powV1 ≠ 0 := by
    intro h0; rw [h0, Stage2.mapV_zero, Stage2.evalV_zero] at hLch_d_ps; exact zero_ne_one hLch_d_ps
  let w : (Stage2.QfFuncField (ZMod 7))ˣ :=
    (Stage2.toFuncFieldUnit 1 Lpar hLpar_ne / Stage2.toFuncFieldUnit 1 Lch hLch_ne) ^ J.card /
    (Stage2.toFuncFieldUnit d gbar hgbar_ne / Stage2.toFuncFieldUnit d powV1 hLch_d_ne)
  have hw_ord : 0 ≤ Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) w := by
    have hLch_ev : Stage2.evalV 1 Lch (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 ≠ 0 :=
      diskLch7_ev_ne_zero Q
    have hLch_d_ev : Stage2.evalV d powV1 (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 ≠ 0 :=
      diskPowV17_ev_ne_zero Q d
    have hLpar_ev : Stage2.evalV 1 Lpar (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 = 0 := by
      have h0 := congrArg PowerSeries.constantCoeff hLpar_ps
      rw [PowerSeries.constantCoeff_X, Stage2.mapV_evalV] at h0
      have hx0' : PowerSeries.constantCoeff x7 = PadicInt.toZMod (diskSpec Q).x0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [x7, map7, (diskSpec Q).coeff0_coords.1]
      have hy0' : PowerSeries.constantCoeff y7 = PadicInt.toZMod (diskSpec Q).y0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [y7, map7, (diskSpec Q).coeff0_coords.2.1]
      have hz0' : PowerSeries.constantCoeff z7 = PadicInt.toZMod (diskSpec Q).z0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [z7, map7, (diskSpec Q).coeff0_coords.2.2]
      have hmapC : Stage2.mapV 1 PowerSeries.constantCoeff (Stage2.mapV 1 PowerSeries.C Lpar) = Lpar := by
        ext t; simp [Stage2.mapV]
      rw [hx0', hy0', hz0', hmapC] at h0
      rcases diskSpec_toZMod_projEq_diskF7Pt Q with ⟨t, ht, tx, ty, tz⟩
      rw [tx, ty, tz] at h0
      have hsc : Stage2.evalV 1 Lpar (t * (diskF7Pt Q).1) (t * (diskF7Pt Q).2.1) (t * (diskF7Pt Q).2.2) =
          t * Stage2.evalV 1 Lpar (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 := by
        simp only [Stage2.evalV, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        have hdeg := e.2.1
        calc Lpar e * (t * (diskF7Pt Q).1) ^ e.1.1 * (t * (diskF7Pt Q).2.1) ^ e.1.2.1 * (t * (diskF7Pt Q).2.2) ^ e.1.2.2
            = t ^ (e.1.1 + e.1.2.1 + e.1.2.2) * (Lpar e * (diskF7Pt Q).1 ^ e.1.1 * (diskF7Pt Q).2.1 ^ e.1.2.1 * (diskF7Pt Q).2.2 ^ e.1.2.2) := by
              rw [pow_add, pow_add]; ring
          _ = _ := by rw [hdeg, pow_one]
      rw [hsc] at h0; exact (mul_eq_zero.mp h0).resolve_left ht
    have hord_lch : Stage2.divHom 1 Lch hLch_ne (Stage2.ptPlace (diskPt7 Q)) = 0 := by
      have hnn := Stage2.divHom_nonneg 1 Lch hLch_ne (Stage2.ptPlace (diskPt7 Q))
      simp only [Finsupp.zero_apply] at hnn
      have hnot := (Stage2.divHom_ptPlace_pos_iff 1 Lch hLch_ne _ _ _ (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).not.mpr hLch_ev
      change ¬ (0 < Stage2.divHom 1 Lch hLch_ne (Stage2.ptPlace (diskPt7 Q))) at hnot; omega
    have hord_lch_d : Stage2.divHom d powV1 hLch_d_ne (Stage2.ptPlace (diskPt7 Q)) = 0 := by
      have hnn := Stage2.divHom_nonneg d powV1 hLch_d_ne (Stage2.ptPlace (diskPt7 Q))
      simp only [Finsupp.zero_apply] at hnn
      have hnot := (Stage2.divHom_ptPlace_pos_iff d powV1 hLch_d_ne _ _ _ (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).not.mpr hLch_d_ev
      change ¬ (0 < Stage2.divHom d powV1 hLch_d_ne (Stage2.ptPlace (diskPt7 Q))) at hnot; omega
    have hord_lpar : 1 ≤ Stage2.divHom 1 Lpar hLpar_ne (Stage2.ptPlace (diskPt7 Q)) := by
      have hpos := (Stage2.divHom_ptPlace_pos_iff 1 Lpar hLpar_ne _ _ _ (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).mpr hLpar_ev
      change 0 < Stage2.divHom 1 Lpar hLpar_ne (Stage2.ptPlace (diskPt7 Q)) at hpos; omega
    simp only [w, Stage2.ordAt_div, Stage2.ordAt_pow]
    have h1 : Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) (Stage2.toFuncFieldUnit 1 Lpar hLpar_ne) -
        Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) (Stage2.toFuncFieldUnit 1 Lch hLch_ne) =
        Stage2.divHom 1 Lpar hLpar_ne (Stage2.ptPlace (diskPt7 Q)) -
        Stage2.divHom 1 Lch hLch_ne (Stage2.ptPlace (diskPt7 Q)) := by
      simp [Stage2.divHom, Stage2.divFuncRaw_apply]
    have h2 : Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) (Stage2.toFuncFieldUnit d gbar hgbar_ne) -
        Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) (Stage2.toFuncFieldUnit d powV1 hLch_d_ne) =
        Stage2.divHom d gbar hgbar_ne (Stage2.ptPlace (diskPt7 Q)) -
        Stage2.divHom d powV1 hLch_d_ne (Stage2.ptPlace (diskPt7 Q)) := by
      simp [Stage2.divHom, Stage2.divFuncRaw_apply]
    nlinarith
  have hw_emb_nn : 0 ≤ (diskEmbF7 Q w.val).order := by
    let Bdiv := Stage2.divNegPart (Stage2.divFuncRaw w)
    have hB_nn : 0 ≤ Bdiv := Stage2.divNegPart_nonneg _
    have hB_Q : Bdiv (Stage2.ptPlace (diskPt7 Q)) = 0 := by
      simp only [Bdiv, Stage2.divNegPart, Finsupp.mapRange_apply, Stage2.divFuncRaw_apply]; omega
    let degB : ℕ := (Stage2.degDiv Bdiv).toNat + 5
    obtain ⟨Bv, hBv_ne, hBv_mem, hBv_ord⟩ := exists_avoiding_hom_mod7 Bdiv hB_nn
      {Stage2.ptPlace (diskPt7 Q)} degB (by
        have := Stage2.degDiv_nonneg_of_nonneg hB_nn
        simp only [Finset.sum_singleton, Stage2.placeDeg_ptPlace]; omega)
    have hBv_Q0 : Stage2.divHom degB Bv hBv_ne (Stage2.ptPlace (diskPt7 Q)) = 0 := by
      rw [hBv_ord _ (Finset.mem_singleton_self _), hB_Q]
    have hwB_mem : w.val * Stage2.toFuncField degB Bv ∈ Stage2.rrSpace (degB • Stage2.H_Z (ZMod 7)) := by
      intro h0 p
      have hw_eq : Units.mk0 (w.val * Stage2.toFuncField degB Bv) h0 = w * Stage2.toFuncFieldUnit degB Bv hBv_ne := by
        ext; rfl
      rw [hw_eq, Stage2.ordAt_mul]
      have h1 := hBv_mem hBv_ne p
      have h2 := congrFun (congrArg DFunLike.coe (Stage2.divPosPart_sub_divNegPart (Stage2.divFuncRaw w))) p
      have h3 : 0 ≤ Stage2.divPosPart (Stage2.divFuncRaw w) p := Stage2.divPosPart_nonneg _ p
      dsimp only [Bdiv] at h1
      simp only [Stage2.divHom, Finsupp.add_apply, Finsupp.sub_apply, Stage2.divFuncRaw_apply,
        Finsupp.smul_apply, nsmul_eq_mul] at h1 h2 ⊢
      omega
    obtain ⟨Av, hAv_eq⟩ := Stage2.toFuncField_surj_rrSpace degB hwB_mem
    have hw_div : w.val = Stage2.toFuncField degB Av / Stage2.toFuncField degB Bv :=
      eq_div_of_mul_eq (Stage2.toFuncFieldUnit degB Bv hBv_ne).ne_zero hAv_eq.symm
    have hB_ev_ne : Stage2.evalV degB Bv (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 ≠ 0 :=
      (Stage2.divHom_ptPlace_pos_iff degB Bv hBv_ne _ _ _ (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).not.mp
        (by change ¬ (0 < Stage2.divHom degB Bv hBv_ne (Stage2.ptPlace (diskPt7 Q))); omega)
    have hB_ps_c0 : PowerSeries.constantCoeff (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Bv) x7 y7 z7) ≠ 0 := by
      rw [Stage2.mapV_evalV]
      have hx0' : PowerSeries.constantCoeff x7 = PadicInt.toZMod (diskSpec Q).x0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [x7, map7, (diskSpec Q).coeff0_coords.1]
      have hy0' : PowerSeries.constantCoeff y7 = PadicInt.toZMod (diskSpec Q).y0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [y7, map7, (diskSpec Q).coeff0_coords.2.1]
      have hz0' : PowerSeries.constantCoeff z7 = PadicInt.toZMod (diskSpec Q).z0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [z7, map7, (diskSpec Q).coeff0_coords.2.2]
      have hmapC : Stage2.mapV degB PowerSeries.constantCoeff (Stage2.mapV degB PowerSeries.C Bv) = Bv := by
        ext t; simp [Stage2.mapV]
      rw [hx0', hy0', hz0', hmapC]
      rcases diskSpec_toZMod_projEq_diskF7Pt Q with ⟨t, ht, tx, ty, tz⟩
      rw [tx, ty, tz]
      have hsc : Stage2.evalV degB Bv (t * (diskF7Pt Q).1) (t * (diskF7Pt Q).2.1) (t * (diskF7Pt Q).2.2) =
          t ^ degB * Stage2.evalV degB Bv (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 := by
        simp only [Stage2.evalV, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        have hdeg := e.2.1
        calc Bv e * (t * (diskF7Pt Q).1) ^ e.1.1 * (t * (diskF7Pt Q).2.1) ^ e.1.2.1 * (t * (diskF7Pt Q).2.2) ^ e.1.2.2
            = t ^ (e.1.1 + e.1.2.1 + e.1.2.2) * (Bv e * (diskF7Pt Q).1 ^ e.1.1 * (diskF7Pt Q).2.1 ^ e.1.2.1 * (diskF7Pt Q).2.2 ^ e.1.2.2) := by
              rw [pow_add, pow_add]; ring
          _ = _ := by rw [hdeg]
      rw [hsc]; exact mul_ne_zero (pow_ne_zero degB ht) hB_ev_ne
    have hB_unit : IsUnit (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Bv) x7 y7 z7) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hB_ps_c0)
    let qPS := Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Av) x7 y7 z7 * hB_unit.unit⁻¹.1
    have hemb_q : diskEmbF7 Q w.val = ofPS7 qPS := by
      have hemb_w : diskEmbF7 Q w.val =
          ofPS7 (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Av) x7 y7 z7) /
          ofPS7 (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Bv) x7 y7 z7) := by
        rw [hw_div, map_div₀, diskEmbF7_toFuncField, diskEmbF7_toFuncField,
          div_div_div_cancel_right₀ (pow_ne_zero degB hz_ne)]
      rw [hemb_w, div_eq_iff (fun h0 => hB_unit.ne_zero (ofPS_injective (by rwa [map_zero]))), ← map_mul]
      congr 1; dsimp only [qPS]; rw [mul_assoc, hB_unit.val_inv_mul, mul_one]
    rw [hemb_q]
    exact ofPS_order_nonneg qPS
  have hF7_eq : map7 (evalV_PS d g Q) = Stage2.evalV d (Stage2.mapV d PowerSeries.C gbar) x7 y7 z7 := by
    simp only [evalV_PS, Stage2.mapV_evalV]; congr 1; ext t; simp [Stage2.mapV, map7, ← hg_red]
  have hw_emb_eq : diskEmbF7 Q w.val = ofPS7 (PowerSeries.X ^ J.card) / ofPS7 (map7 (evalV_PS d g Q)) := by
    have hwv : w.val = (Stage2.toFuncField 1 Lpar / Stage2.toFuncField 1 Lch) ^ J.card /
        (Stage2.toFuncField d gbar / Stage2.toFuncField d powV1) := by
      simp [w, Stage2.toFuncFieldUnit]
    rw [hwv, map_div₀, map_pow, map_div₀, map_div₀, diskEmbF7_toFuncField, diskEmbF7_toFuncField,
      diskEmbF7_toFuncField, diskEmbF7_toFuncField,
      div_div_div_cancel_right₀ (pow_ne_zero 1 hz_ne),
      div_div_div_cancel_right₀ (pow_ne_zero d hz_ne), hLpar_ps, hLch_ps, hLch_d_ps,
      ← hF7_eq, map_one, div_one, div_one, ← map_pow]
  rcases hord_ge with hge | hz
  · have hF_ne : ofPS7 (map7 (evalV_PS d g Q)) ≠ 0 := by
      intro h0
      have hw0 : diskEmbF7 Q w.val = 0 := by rw [hw_emb_eq, h0, div_zero]
      exact w.ne_zero ((diskEmbF7 Q).injective (hw0.trans (map_zero _).symm))
    have hmul : diskEmbF7 Q w.val * ofPS7 (map7 (evalV_PS d g Q)) = ofPS7 (PowerSeries.X ^ J.card) := by
      rw [hw_emb_eq, div_mul_cancel₀ _ hF_ne]
    have hXk_ord : (ofPS7 ((PowerSeries.X : PowerSeries (ZMod 7)) ^ J.card)).order = (J.card : ℤ) :=
      Stage2.laurent_order_eq (by
          show (ofPS7 ((PowerSeries.X : PowerSeries (ZMod 7)) ^ J.card)).coeff (J.card : ℕ) ≠ 0
          rw [ofPS_coeff_nat]; simp)
        (fun j hj => by
          cases j with
          | ofNat k =>
            rw [Int.ofNat_eq_natCast] at hj ⊢
            rw [ofPS_coeff_nat, PowerSeries.coeff_X_pow, if_neg (by omega)]
          | negSucc k => exact ofPS_coeff_neg _ (Int.negSucc_lt_zero k))
    have ho := congrArg HahnSeries.order hmul
    rw [HahnSeries.order_mul
      (fun h0 => w.ne_zero ((diskEmbF7 Q).injective (h0.trans (map_zero _).symm))) hF_ne, hXk_ord] at ho
    omega
  · have hw0 : diskEmbF7 Q w.val = 0 := by rw [hw_emb_eq, hz, div_zero]
    exact w.ne_zero ((diskEmbF7 Q).injective (hw0.trans (map_zero _).symm))


end BdmtvSplitCartan13.Stage4

import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.LongDivisor.SharpDwork
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.LongDivisor.Screening
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.LongDivisor.GridDecomposition

/-!
# Region 2 (`mixed_grid`) Sharp Uniform Bounds (`q ≥ 10^12` up to `γ ≤ 4/5`, and Global up to `γ ≤ 101/120`)

Combines:
- `LongDivisor.SharpDwork.sharp_sliceRun_bound` (generalized `θ`-split, arbitrary decay base `c`,
  `ExtOcc` exterior restriction, no `Frame.fixed`, single rational `λ`),
- `LongDivisor.Screening.sharp_mask_bound_gap` (`1.00001^d` coprimality screening preserving `n' - j' ≤ G`),
- `GFGStep.Label.grid_as_mixed` and `GFGStep.Label.mix_growth` (`DPart6`/`DPart7`),
- Purely multiplicative exact rational certificates (`exp(t) ≤ (1 - t)⁻¹`, zero `Real.log` approximations).

Main exported unconditional theorems:
1. `region2_uniform_bound_10_12`: for ALL odd `q ≥ 10^12` (including `p = 3, 5, 7`),
   Region 2 (`rayCut n < k ≤ 4 * (n + 1) / 5`) is uniformly bounded by `C(F) * q^(23d/24)`.
2. `regions12_uniform_bound_10_12`: combines `region1_uniform_bound` and `region2_uniform_bound_10_12`
   to unconditionally close the entire range `0 ≤ k ≤ 4 * (n + 1) / 5` at `q ≥ 10^12`.
3. `region2_uniform_bound_global`: for ALL odd `q ≥ 35 * 10^15` (`3.5 × 10^{16}`), Region 2 up to
   `101 * (n + 1) / 120` (`γ ≤ 0.84167`) is uniformly bounded by `C(F) * q^(23d/24)`.
-/

noncomputable section
open scoped Classical BigOperators
open Polynomial Finset GFG GFGStep GFGStep.Label

namespace LongDivisor

section ElementaryHelpers

/-- For `t < 1`, `Real.exp t ≤ (1 - t)⁻¹` (immediate from `1 - t ≤ exp (-t)`). -/
theorem exp_le_inv_one_sub {t : ℝ} (ht : t < 1) : Real.exp t ≤ (1 - t)⁻¹ := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht
  have h2 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  rw [Real.exp_neg] at h2
  rw [le_inv_comm₀ (Real.exp_pos t) h1]
  exact h2

/-- Multiplicative rational upper bound on `Real.exp (posExp x y lam)`. -/
theorem exp_posExp_le {x y lam : ℝ} (hx : 1 < x) (hy : 1 < y) (hlam : 0 < lam)
    (htail : lam * x * (3 * y - 2) / (y * (y - 1) ^ 2) + lam / (x * (y - 1) ^ 2) < 1) :
    Real.exp (posExp x y lam) ≤
      (1 + lam * x) * (1 + lam * x / y) ^ 2 /
        (1 - (lam * x * (3 * y - 2) / (y * (y - 1) ^ 2) + lam / (x * (y - 1) ^ 2))) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := zero_lt_one.trans hy
  unfold posExp
  rw [add_assoc (Real.log (1 + lam * x) + 2 * Real.log (1 + lam * x / y)),
    Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
    show (2 : ℝ) * Real.log (1 + lam * x / y) = ((2 : ℕ) : ℝ) * Real.log (1 + lam * x / y) by norm_num,
    Real.exp_nat_mul, Real.exp_log (by positivity), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (exp_le_inv_one_sub htail) (by positivity)

/-- Multiplicative rational upper bound on `Real.exp (negExp y lam)`. -/
theorem exp_negExp_le {y lam : ℝ} (hy : 1 < y) (_hlam0 : 0 < lam) (hlam_lt : lam < y)
    (htail : (2 * lam * (3 * y - 2) / (y ^ 2 * (y - 1) ^ 2)) / (1 - lam / y ^ 3) < 1) :
    Real.exp (negExp y lam) ≤
      (1 - lam / y)⁻¹ ^ 2 * (1 - lam / y ^ 2)⁻¹ ^ 4 /
        (1 - (2 * lam * (3 * y - 2) / (y ^ 2 * (y - 1) ^ 2)) / (1 - lam / y ^ 3)) := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have h1 : 0 < 1 - lam / y := sub_pos.mpr ((div_lt_one hy0).mpr hlam_lt)
  have h2 : 0 < 1 - lam / y ^ 2 := by
    have : y ≤ y ^ 2 := by nlinarith
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (hlam_lt.trans_le this))
  unfold negExp
  rw [show -2 * Real.log (1 - lam / y) - 4 * Real.log (1 - lam / y ^ 2) +
        (2 * lam * (3 * y - 2) / (y ^ 2 * (y - 1) ^ 2)) / (1 - lam / y ^ 3) =
      (((2 : ℕ) : ℝ) * Real.log ((1 - lam / y)⁻¹) +
        ((4 : ℕ) : ℝ) * Real.log ((1 - lam / y ^ 2)⁻¹)) +
        (2 * lam * (3 * y - 2) / (y ^ 2 * (y - 1) ^ 2)) / (1 - lam / y ^ 3) by
      rw [Real.log_inv, Real.log_inv]; push_cast; ring]
  rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (inv_pos.mpr h1), Real.exp_log (inv_pos.mpr h2), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (exp_le_inv_one_sub htail) (by positivity)

theorem one_le_sharpWeightConst {x y lam : ℝ} (hx : 1 < x) (hy : 1 < y)
    (hlam0 : 0 < lam) (hlam_lt : lam < y) :
    1 ≤ sharpWeightConst x y lam := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hsub : 0 < y - 1 := sub_pos.mpr hy
  have h1 : 0 < 1 - lam / y := sub_pos.mpr ((div_lt_one hy0).mpr hlam_lt)
  have h2 : 0 < 1 - lam / y ^ 2 := by
    have : y ≤ y ^ 2 := by nlinarith
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (hlam_lt.trans_le this))
  have h3 : 0 < 1 - lam / y ^ 3 := by
    have : y ≤ y ^ 3 := by nlinarith
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (hlam_lt.trans_le this))
  have hposC : 0 ≤ posConst x y lam := by
    unfold posConst
    have ha : 0 ≤ Real.log (1 + lam / (x * y)) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hb : 0 ≤ lam / (x * y * (y - 1)) := by positivity
    linarith
  have hnegC : 0 ≤ negConst y lam := by
    unfold negConst
    have ha : 0 ≤ -Real.log (1 - lam / y) :=
      neg_nonneg.mpr (Real.log_nonpos h1.le (sub_le_self 1 (by positivity)))
    have hb : 0 ≤ -Real.log (1 - lam / y ^ 2) :=
      neg_nonneg.mpr (Real.log_nonpos h2.le (sub_le_self 1 (by positivity)))
    have hc : 0 ≤ (lam / (y ^ 2 * (y - 1))) / (1 - lam / y ^ 3) := by positivity
    linarith
  unfold sharpWeightConst
  exact Real.one_le_exp (add_nonneg hposC hnegC)

theorem one_le_maskBaseXY {x y : ℝ} (hx1 : 1 < x) (hx2 : x ≤ 2) (hy0 : 0 < y) :
    1 ≤ maskBaseXY x y := by
  unfold maskBaseXY
  rw [one_le_div (sub_pos.mpr hx1)]
  have : 0 ≤ 1 / y := by positivity
  linarith

theorem rpow_inv_nat_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {m : ℕ} (hm : 1 ≤ m)
    (h : a ≤ b ^ m) : a ^ ((1 : ℝ) / (m : ℝ)) ≤ b := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow : (a ^ ((1 : ℝ) / (m : ℝ))) ^ m ≤ b ^ m := by
    rw [← Real.rpow_mul_natCast ha, one_div_mul_cancel hm0.ne', Real.rpow_one]
    exact h
  exact le_of_pow_le_pow_left₀ (by omega) hb hpow

theorem sqrt_pow_even {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Real.sqrt (x ^ (2 * m)) = x ^ m := by
  rw [mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg hx m)]

/-- Elementary polynomial-vs-geometric absorption via Bernoulli's inequality:
for any `0 < ρ < 1` and `m : ℕ`, `((d : ℝ) + 1) ^ m * ρ ^ d` is uniformly bounded. -/
theorem poly_mul_geom_bounded {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, ((d : ℝ) + 1) ^ m * ρ ^ d ≤ C := by
  cases m with
  | zero =>
    refine ⟨1, zero_lt_one, fun d => ?_⟩
    simpa using pow_le_one₀ hρ0.le hρ1.le (n := d)
  | succ m' =>
    let m : ℕ := m' + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos m'
    have hinv_gt1 : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
    let u : ℝ := (ρ⁻¹) ^ ((1 : ℝ) / (m : ℝ))
    have hu_gt1 : 1 < u := Real.one_lt_rpow hinv_gt1 (by positivity)
    let δ : ℝ := u - 1
    have hδ_pos : 0 < δ := sub_pos.mpr hu_gt1
    have hum : u ^ m = ρ⁻¹ := by
      unfold u
      rw [← Real.rpow_mul_natCast (zero_lt_one.trans hinv_gt1).le]
      have h1 : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel hm_pos.ne'
      rw [h1, Real.rpow_one]
    refine ⟨(1 + δ⁻¹) ^ m, by positivity, fun d => ?_⟩
    have hbern : 1 + (d : ℝ) * δ ≤ u ^ d := by
      have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) d
      simpa only [show 1 + δ = u by unfold δ; ring] using this
    have hlin : (d : ℝ) + 1 ≤ (1 + δ⁻¹) * u ^ d := by
      have hu_ge1 : 1 ≤ u ^ d := one_le_pow₀ hu_gt1.le
      have hmul : δ * ((d : ℝ) + 1) ≤ (δ + 1) * u ^ d := by nlinarith
      have hdiv := (le_div_iff₀ hδ_pos).mpr (by linarith : ((d : ℝ) + 1) * δ ≤ (δ + 1) * u ^ d)
      refine hdiv.trans_eq ?_
      field_simp [hδ_pos.ne']
    have hpow : ((d : ℝ) + 1) ^ m ≤ (1 + δ⁻¹) ^ m * (ρ⁻¹) ^ d := by
      calc
        ((d : ℝ) + 1) ^ m ≤ ((1 + δ⁻¹) * u ^ d) ^ m := pow_le_pow_left₀ (by positivity) hlin m
        _ = (1 + δ⁻¹) ^ m * (u ^ d) ^ m := mul_pow _ _ m
        _ = (1 + δ⁻¹) ^ m * (u ^ m) ^ d := by rw [← pow_mul, mul_comm d m, pow_mul]
        _ = (1 + δ⁻¹) ^ m * (ρ⁻¹) ^ d := by rw [hum]
    calc
      ((d : ℝ) + 1) ^ m * ρ ^ d
        ≤ ((1 + δ⁻¹) ^ m * (ρ⁻¹) ^ d) * ρ ^ d := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (1 + δ⁻¹) ^ m * (ρ⁻¹ * ρ) ^ d := by rw [mul_assoc, mul_pow]
      _ = (1 + δ⁻¹) ^ m := by rw [inv_mul_cancel₀ hρ0.ne', one_pow, mul_one]

/-- Convexity of exponential functions on a closed interval `[a, b]`:
if `A * B ^ a ≤ 1` and `A * B ^ b ≤ 1`, then `A * B ^ g ≤ 1` for all `g ∈ [a, b]`. -/
theorem rpow_linear_endpoint {a b g A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hag : a ≤ g) (hgb : g ≤ b) (hab : a < b)
    (ha : A * B ^ a ≤ 1) (hb : A * B ^ b ≤ 1) :
    A * B ^ g ≤ 1 := by
  let t : ℝ := (g - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hag) hba.le
  have ht1 : 0 ≤ 1 - t := by
    unfold t; rw [sub_nonneg, div_le_one hba]; linarith
  have hg_eq : g = (1 - t) * a + t * b := by
    unfold t; field_simp [hba.ne']; ring
  have h1 : (A * B ^ a) ^ (1 - t) ≤ 1 := Real.rpow_le_one (by positivity) ha ht1
  have h2 : (A * B ^ b) ^ t ≤ 1 := Real.rpow_le_one (by positivity) hb ht0
  have hprod : (A * B ^ a) ^ (1 - t) * (A * B ^ b) ^ t ≤ 1 := by
    nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < A * B ^ a) (1 - t)]
  refine le_trans (le_of_eq ?_) hprod
  rw [Real.mul_rpow hA.le (Real.rpow_pos_of_pos hB a).le,
    Real.mul_rpow hA.le (Real.rpow_pos_of_pos hB b).le,
    ← Real.rpow_mul hB.le, ← Real.rpow_mul hB.le]
  calc
    A * B ^ g = A ^ ((1 - t) + t) * B ^ ((1 - t) * a + t * b) := by
      rw [sub_add_cancel, Real.rpow_one, hg_eq]
    _ = (A ^ (1 - t) * A ^ t) * (B ^ ((1 - t) * a) * B ^ (t * b)) := by
      rw [Real.rpow_add hA, Real.rpow_add hB]
    _ = A ^ (1 - t) * B ^ (a * (1 - t)) * (A ^ t * B ^ (b * t)) := by
      rw [mul_comm (1 - t) a, mul_comm t b]; ring

/-- Power-of-power identities for exact rational `c = x ^ q_den`: `c ^ (1 / q_den) = x`
and `c ^ (1 - 1 / q_den) = x ^ (q_den - 1)`. -/
theorem rpow_inv_nat {x : ℝ} (hx : 0 < x) {q_den : ℕ} (hq : 1 ≤ q_den) :
    (x ^ q_den) ^ ((1 : ℝ) / (q_den : ℝ)) = x := by
  have hq0 : (q_den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast x q_den, ← Real.rpow_mul hx.le, mul_one_div_cancel hq0, Real.rpow_one]

theorem rpow_one_sub_inv_nat {x : ℝ} (hx : 0 < x) {q_den : ℕ} (hq : 1 ≤ q_den) :
    (x ^ q_den) ^ (1 - (1 : ℝ) / (q_den : ℝ)) = x ^ (q_den - 1) := by
  have hq0 : (q_den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast x q_den, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x (q_den - 1)]
  congr 1
  rw [Nat.cast_sub hq, Nat.cast_one]
  field_simp [hq0]

end ElementaryHelpers

/-! ## General Parametrized Region 2 Bound -/

section ParametrizedRegion2

set_option maxHeartbeats 800000 in
/-- General Region 2 uniform bound from a single certified rational parameter tuple
`(q_den, x_base, lam, eps, cutNum, cutDen, Q₀, E_bd, ρ)`. -/
theorem region2_uniform_bound_of_params
    {F : Type} [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {q_den cutNum cutDen : ℕ} {x_base lam eps Q₀ E_bd ρ : ℝ}
    (hq_den : 2 ≤ q_den) (hx_gt1 : 1 < x_base) (hx_le2 : x_base ≤ 2)
    (hlam_ge1 : 1 ≤ lam) (hlam_lt : lam < x_base ^ (q_den - 1))
    (heps_pos : 0 < eps)
    (hQ₀_ge12 : (10 : ℝ) ^ 12 ≤ Q₀) (hqF_ge : Q₀ ≤ GFG.q F)
    (hcutDen : 0 < cutDen)
    (hcut_lo : (5 : ℝ) / 12 < (cutNum : ℝ) / (cutDen : ℝ))
    (hcut_hi : (cutNum : ℝ) / (cutDen : ℝ) < 11 / 12)
    (hθ_fit : (1 : ℝ) / (q_den : ℝ) ≤ (1 - (cutNum : ℝ) / (cutDen : ℝ)) / 2)
    (hE_ge1 : 1 ≤ E_bd)
    (hE_bd : Real.exp (sharpWeightExp x_base (x_base ^ (q_den - 1)) lam) / lam ≤ E_bd)
    (hB2 : (2 : ℝ) ≤ E_bd * lam ^ ((1 : ℝ) / 6))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    -- Endpoint certificate at `g = 5/12`:
    (hcert_lo :
      screenBase * (maskBaseXY x_base (x_base ^ (q_den - 1)) * Real.sqrt (x_base ^ q_den)) ^
          (1 - (5 : ℝ) / 12) *
        (x_base ^ q_den) ^ eps * E_bd * lam ^ ((1 : ℝ) / 6) ≤
        ρ * Q₀ ^ ((23 : ℝ) / 24 - (1 + (5 : ℝ) / 12) / 2))
    -- Endpoint certificate at `g = cutNum / cutDen`:
    (hcert_hi :
      screenBase * (maskBaseXY x_base (x_base ^ (q_den - 1)) * Real.sqrt (x_base ^ q_den)) ^
          (1 - (cutNum : ℝ) / (cutDen : ℝ)) *
        (x_base ^ q_den) ^ eps * E_bd * lam ^ ((1 : ℝ) / 6) ≤
        ρ * Q₀ ^ ((23 : ℝ) / 24 - (1 + (cutNum : ℝ) / (cutDen : ℝ)) / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 50 ≤ n → ∀ N ∈ GFG.M F (n + 1),
      |region2Sum n N (frozenK n) (cutNum * (n + 1) / cutDen)| ≤
        C * GFG.target (GFG.q F) n := by
  have hx0 : 0 < x_base := zero_lt_one.trans hx_gt1
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam_ge1
  set y_base : ℝ := x_base ^ (q_den - 1)
  set c_base : ℝ := x_base ^ q_den
  set θ : ℝ := (1 : ℝ) / (q_den : ℝ)
  have hθ0 : 0 < θ := by unfold θ; positivity
  have hθ1 : θ < 1 := by
    unfold θ; rw [div_lt_one (by positivity : (0 : ℝ) < q_den)]
    exact_mod_cast (show 1 < q_den by omega)
  have hc_gt1 : 1 < c_base := one_lt_pow₀ hx_gt1 (by omega)
  have hc0 : 0 < c_base := zero_lt_one.trans hc_gt1
  have hy_gt1 : 1 < y_base := one_lt_pow₀ hx_gt1 (by omega)
  have hy0 : 0 < y_base := zero_lt_one.trans hy_gt1
  have hcx : c_base ^ θ = x_base := rpow_inv_nat hx0 (by omega)
  have hcy : c_base ^ (1 - θ) = y_base := rpow_one_sub_inv_nat hx0 (by omega)
  have hqF_12 : (10 : ℝ) ^ 12 ≤ GFG.q F := hQ₀_ge12.trans hqF_ge
  have hqF_pos : (0 : ℝ) < GFG.q F := by linarith
  have hQ₀_pos : (0 : ℝ) < Q₀ := by linarith
  have hmask_ge1 : 1 ≤ maskBaseXY x_base y_base := one_le_maskBaseXY hx_gt1 hx_le2 hy0
  have hmask_pos : 0 < maskBaseXY x_base y_base := zero_lt_one.trans_le hmask_ge1
  have hsqrt_c_ge1 : 1 ≤ Real.sqrt c_base := Real.one_le_sqrt.mpr hc_gt1.le
  have hwc_ge1 : 1 ≤ maskBaseXY x_base y_base * Real.sqrt c_base :=
    one_le_mul_of_one_le_of_one_le hmask_ge1 hsqrt_c_ge1
  have hwc_pos : 0 < maskBaseXY x_base y_base * Real.sqrt c_base := zero_lt_one.trans_le hwc_ge1
  have hswc_ge1 : 1 ≤ sharpWeightConst x_base y_base lam :=
    one_le_sharpWeightConst hx_gt1 hy_gt1 hlam0 hlam_lt
  have hlam_sq_ge1 : 1 ≤ lam ^ (2 : ℕ) := one_le_pow₀ hlam_ge1
  have hpref_ratio_ge1 : 1 ≤ 4 * ((1 / 2 + eps) / eps) := by
    have : 1 ≤ (1 / 2 + eps) / eps := by rw [one_le_div heps_pos]; linarith
    linarith
  -- Uniform prefactor `C_pref` independent of `n, N, j, k`:
  let C_pref : ℝ :=
    4 * ((1 / 2 + eps) / eps) * sharpWeightConst x_base y_base lam * lam ^ (2 : ℕ) *
      (maskBaseXY x_base y_base)⁻¹
  have hCpref_pos : 0 < C_pref := by
    unfold C_pref sharpWeightConst; positivity
  -- Absorb polynomial factor `((d : ℝ) + 1)^5 * ρ^d` into a constant `C_poly`:
  obtain ⟨C_poly, hCpoly_pos, hpoly⟩ := poly_mul_geom_bounded hρ0 hρ1 5
  refine ⟨C_pref * C_poly, mul_pos hCpref_pos hCpoly_pos, fun n hn N hN => ?_⟩
  let d : ℕ := n + 1
  have hd_pos : 0 < d := by omega
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hN_deg : N.natDegree = d := (GFG.mem_M.mp hN).natDegree_eq
  have hN_monic : N.Monic := (GFG.mem_M.mp hN).monic
  have hcut_lt1 : cutNum < cutDen := by
    have : (cutNum : ℝ) / (cutDen : ℝ) < 1 := by linarith
    exact_mod_cast (div_lt_one (by exact_mod_cast hcutDen : (0 : ℝ) < cutDen)).mp this
  -- Bound `region2Sum` term-by-term over `j` and `k`:
  unfold region2Sum
  have hsum_bd :
      |∑ j ∈ Finset.Icc (frozenK n + 1) d,
        ∑ k ∈ Finset.Icc (GFGStep.rayCut n + 1) (cutNum * d / cutDen),
          (j : ℝ) * (k : ℝ) * GFG.grid n N j (n - k) true| ≤
      ∑ j ∈ Finset.Icc (frozenK n + 1) d,
        ∑ k ∈ Finset.Icc (GFGStep.rayCut n + 1) (cutNum * d / cutDen),
          (d : ℝ) ^ 2 * |GFG.grid n N j (n - k) true| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hj_le : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hk_le : (k : ℝ) ≤ (d : ℝ) := by
      have hk2 : k ≤ cutNum * d / cutDen := (Finset.mem_Icc.mp hk).2
      have : cutNum * d / cutDen ≤ d := Nat.div_le_of_le_mul (Nat.mul_le_mul_right d hcut_lt1.le)
      exact_mod_cast hk2.trans this
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_of_nonneg (Nat.cast_nonneg k)]
    have hjk : (j : ℝ) * (k : ℝ) ≤ (d : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul hj_le hk_le (Nat.cast_nonneg k) (Nat.cast_nonneg d)
    exact mul_le_mul_of_nonneg_right hjk (abs_nonneg _)
  -- Prove each `(j, k)` cell satisfies `|grid n N j (n - k) true| ≤ C_pref * (d + 1) * ρ^d * target (q F) n`:
  have hcell : ∀ j ∈ Finset.Icc (frozenK n + 1) d,
      ∀ k ∈ Finset.Icc (GFGStep.rayCut n + 1) (cutNum * d / cutDen),
        |GFG.grid n N j (n - k) true| ≤
          C_pref * ((d : ℝ) + 1) * ρ ^ d * GFG.target (GFG.q F) n := by
    intro j hj k hk
    have hj_lo : frozenK n + 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_hi : j ≤ d := (Finset.mem_Icc.mp hj).2
    have hk_lo : GFGStep.rayCut n + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_hi : k ≤ cutNum * d / cutDen := (Finset.mem_Icc.mp hk).2
    have hk_le_n : k ≤ n := by
      have h1 : 12 * (cutNum * d / cutDen) ≤ 11 * d := by
        have h11 : 12 * cutNum ≤ 11 * cutDen := by
          have : (cutNum : ℝ) / (cutDen : ℝ) < 11 / 12 := hcut_hi
          have hd_pos' : (0 : ℝ) < cutDen := by exact_mod_cast hcutDen
          have hlt : 12 * (cutNum : ℝ) < 11 * (cutDen : ℝ) := by
            rw [div_lt_div_iff₀ hd_pos' (by norm_num)] at this; linarith
          exact_mod_cast hlt.le
        have hmul := Nat.div_mul_le_self (cutNum * d) cutDen
        have : cutDen * (12 * (cutNum * d / cutDen)) ≤ cutDen * (11 * d) := by
          calc
            cutDen * (12 * (cutNum * d / cutDen)) = 12 * ((cutNum * d / cutDen) * cutDen) := by ring
            _ ≤ 12 * (cutNum * d) := Nat.mul_le_mul_left 12 hmul
            _ = (12 * cutNum) * d := by ring
            _ ≤ (11 * cutDen) * d := Nat.mul_le_mul_right d h11
            _ = cutDen * (11 * d) := by ring
        exact Nat.le_of_mul_le_mul_left this hcutDen
      omega
    have hk_512 : 5 * d ≤ 12 * k := by
      unfold GFGStep.rayCut at hk_lo; omega
    have hgap_dj : d - j ≤ d / 6 + 1 := by
      unfold frozenK at hj_lo; omega
    have hgap_k : d - j + 1 ≤ k := by omega
    have hp3 : 3 ≤ ringChar F := by
      have := (CharP.char_is_prime F (ringChar F)).two_le
      have := GFG.odd_char ho
      omega
    have hchar_ht : d < ringChar F * (k + 1) := by
      have := Nat.mul_le_mul_right (k + 1) hp3
      omega
    have hk_real_le : (k : ℝ) ≤ (cutNum : ℝ) / (cutDen : ℝ) * (d : ℝ) := by
      have hcd_pos : (0 : ℝ) < (cutDen : ℝ) := by exact_mod_cast hcutDen
      have h1 : k * cutDen ≤ cutNum * d :=
        (Nat.mul_le_mul_right cutDen hk_hi).trans (Nat.div_mul_le_self (cutNum * d) cutDen)
      have h2 : (k : ℝ) * (cutDen : ℝ) ≤ (cutNum : ℝ) * (d : ℝ) := by exact_mod_cast h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hcd_pos]
      exact h2
    -- Uniform unmasked bound `B` for `Screening.sharp_mask_bound_gap`:
    let B : ℝ :=
      C_pref * ((d : ℝ) + 1) *
        (maskBaseXY x_base y_base * Real.sqrt c_base) ^ (d - k) *
        c_base ^ (eps * (d : ℝ)) * E_bd ^ d * lam ^ ((d : ℝ) / 6)
    have hB_pos : 0 < B := by unfold B; positivity
    -- Show `2 ^ k ≤ B`:
    have hB_ge2 : (2 : ℝ) ^ k ≤ B := by
      have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ d ≤ (E_bd * lam ^ ((1 : ℝ) / 6)) ^ d :=
        pow_le_pow_left₀ (by norm_num) hB2 d
      have h3 : (E_bd * lam ^ ((1 : ℝ) / 6)) ^ d = E_bd ^ d * lam ^ ((d : ℝ) / 6) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hlam0.le]
        congr 1; ring
      have hdk1 : 1 ≤ d - k := by omega
      have hwc_pow : maskBaseXY x_base y_base * Real.sqrt c_base ≤
          (maskBaseXY x_base y_base * Real.sqrt c_base) ^ (d - k) := by
        simpa only [pow_one] using pow_le_pow_right₀ hwc_ge1 hdk1
      have hinv_wc : 1 ≤ (maskBaseXY x_base y_base)⁻¹ *
          (maskBaseXY x_base y_base * Real.sqrt c_base) ^ (d - k) := by
        calc
          (1 : ℝ) ≤ Real.sqrt c_base := hsqrt_c_ge1
          _ = (maskBaseXY x_base y_base)⁻¹ * (maskBaseXY x_base y_base * Real.sqrt c_base) := by
              field_simp [hmask_pos.ne']
          _ ≤ (maskBaseXY x_base y_base)⁻¹ *
                (maskBaseXY x_base y_base * Real.sqrt c_base) ^ (d - k) :=
              mul_le_mul_of_nonneg_left hwc_pow (by positivity)
      have hfac1 : (1 : ℝ) ≤
          C_pref * ((d : ℝ) + 1) *
            (maskBaseXY x_base y_base * Real.sqrt c_base) ^ (d - k) *
            c_base ^ (eps * (d : ℝ)) := by
        have hceps : 1 ≤ c_base ^ (eps * (d : ℝ)) := Real.one_le_rpow hc_gt1.le (by positivity)
        have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
        have hrew : C_pref * ((d : ℝ) + 1) *
            (maskBaseXY x_base y_base * Real.sqrt c_base) ^ (d - k) *
            c_base ^ (eps * (d : ℝ)) =
            (4 * ((1 / 2 + eps) / eps)) * sharpWeightConst x_base y_base lam * lam ^ (2 : ℕ) *
            ((d : ℝ) + 1) * c_base ^ (eps * (d : ℝ)) *
            ((maskBaseXY x_base y_base)⁻¹ *
              (maskBaseXY x_base y_base * Real.sqrt c_base) ^ (d - k)) := by
          unfold C_pref; ring
        rw [hrew]
        have ha : (1 : ℝ) ≤ (4 * ((1 / 2 + eps) / eps)) * sharpWeightConst x_base y_base lam :=
          one_le_mul_of_one_le_of_one_le hpref_ratio_ge1 hswc_ge1
        have hb : (1 : ℝ) ≤ (4 * ((1 / 2 + eps) / eps)) * sharpWeightConst x_base y_base lam * lam ^ (2 : ℕ) :=
          one_le_mul_of_one_le_of_one_le ha hlam_sq_ge1
        have hc' : (1 : ℝ) ≤ (4 * ((1 / 2 + eps) / eps)) * sharpWeightConst x_base y_base lam * lam ^ (2 : ℕ) *
            ((d : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hb hd1
        have hd' : (1 : ℝ) ≤ (4 * ((1 / 2 + eps) / eps)) * sharpWeightConst x_base y_base lam * lam ^ (2 : ℕ) *
            ((d : ℝ) + 1) * c_base ^ (eps * (d : ℝ)) := one_le_mul_of_one_le_of_one_le hc' hceps
        exact one_le_mul_of_one_le_of_one_le hd' hinv_wc
      calc
        (2 : ℝ) ^ k ≤ E_bd ^ d * lam ^ ((d : ℝ) / 6) := h1.trans (h2.trans_eq h3)
        _ = 1 * (E_bd ^ d * lam ^ ((d : ℝ) / 6)) := (one_mul _).symm
        _ ≤ (C_pref * ((d : ℝ) + 1) *
              (maskBaseXY x_base y_base * Real.sqrt c_base) ^ (d - k) *
              c_base ^ (eps * (d : ℝ))) * (E_bd ^ d * lam ^ ((d : ℝ) / 6)) :=
            mul_le_mul_of_nonneg_right hfac1 (by positivity)
        _ = B := by unfold B; ring
    -- Apply `qfiber_grid` + `grid_as_mixed` + `Screening.sharp_mask_bound_gap`:
    have hgrid_bd :
        |GFG.grid n N j (n - k) true| ≤
          GFG.q F ^ k * sharpSlicePrice B d d k (GFG.q F) := by
      rw [GFGStep.Label.qfiber_grid N j hk_le_n, Finset.sum_comm]
      refine GFG.abs_monic_sum fun z hz => ?_
      by_cases hne : ∃ B₀ f₀, GFGStep.Label.qfiber n k N B₀ f₀ z ≠ 0
      · obtain ⟨B₀, f₀, hf₀⟩ := hne
        obtain ⟨_, hn_cop, _, hs_sq⟩ := GFGStep.Label.qfiber_coprime hk_le_n hz hf₀
        rw [GFGStep.Label.grid_as_mixed hN hj_hi hk_le_n hz, abs_mul]
        have hz_mon : z.Monic := (GFG.mem_M.mp hz).monic
        have hz_deg : z.natDegree = k := (GFG.mem_M.mp hz).natDegree_eq
        refine (mul_le_of_le_one_right (abs_nonneg _) (GFG.mu_abs z)).trans ?_
        have hmask := sharp_mask_bound_gap (D := d) (G := d / 6 + 1)
          (b := N.nextCoeff - 1) (B := B)
          hqF_12 (by rw [hz_deg]; exact hB_ge2) ?_
          (by rw [hz_deg]; exact hgap_k) hgap_dj hn_cop hN_monic le_rfl
        · rw [hN_deg, hz_deg] at hmask
          exact hmask
        · -- Prove the unmasked bound for all `n' ≤ d`, `n' - j' + 1 ≤ k`, `n' - j' ≤ d/6 + 1`, `IsCoprime a' z`:
          intro n' j' a' b' hn'_le hgap' hG' ha'
          rw [hz_deg] at hgap' ⊢
          by_cases hj'_gt : n' < j'
          · rw [GFGStep.Label.mixed_high hj'_gt, abs_zero]; positivity
          by_cases hn'_le_k : n' ≤ k
          · rw [Nat.sub_eq_zero_of_le hn'_le_k, pow_zero, mul_one]
            have htriv : |GFGStep.Label.mixed n' j' z a' b'| ≤ (2 : ℝ) ^ n' := by
              by_cases hn'0 : n' = 0
              · simpa [hn'0] using GFGStep.Label.mixed_trivial n' j' z a' b'
              · exact GFGStep.Label.mixed_last (by omega) (by omega) _ _ _
            exact htriv.trans ((pow_le_pow_right₀ (by norm_num) hn'_le_k).trans hB_ge2)
          -- Main case: `k < n' ≤ d`, write `n' = k + (l + 1)`:
          obtain ⟨l, hl_eq⟩ : ∃ l, n' = z.natDegree + (l + 1) := ⟨n' - k - 1, by omega⟩
          by_cases hcls : (GFGStep.Label.classes n' z a' b').Nonempty
          · obtain ⟨c₀, hc₀⟩ := hcls
            rw [GFGStep.Label.mix_replace (j := j') hc₀]
            obtain ⟨hc₀_deg, hc₀_dvd, _⟩ := GFGStep.Label.mem_classes.mp hc₀
            have hc₀_cop : IsCoprime c₀ z := GFGStep.Label.unit_of_dvd_sub ha' hc₀_dvd
            have hc₀_deg' : IsMonicOfDegree c₀ (z.natDegree + (l + 1)) := by rwa [← hl_eq]
            have hfd : GFGStep.FormDegree l n' c₀ z := by
              refine ⟨by omega, hc₀_deg, Or.inr (by omega)⟩
            have hgrowth := GFGStep.Label.mix_growth ho (by omega : j' ≤ z.natDegree + (l + 1))
              (by omega : z.natDegree + (l + 1) - j' + 1 ≤ z.natDegree)
              hz_mon hs_sq hc₀_deg' hc₀_cop (by rw [hz_deg]; omega)
            rw [hl_eq, GFGStep.Label.mix_sign j' hz_mon hc₀_deg']
            -- Choose `r_p := max (((l : ℝ) + 1) / 2 + eps * d) (d * θ)`:
            let ρ_arch : ℝ := ((l : ℝ) + 1) / 2
            let r_p : ℝ := max (ρ_arch + eps * (d : ℝ)) ((d : ℝ) * θ)
            have hρ0_nn : 0 ≤ ρ_arch := by unfold ρ_arch; positivity
            have hρ_lt_rp : ρ_arch < r_p := by
              have : ρ_arch < ρ_arch + eps * (d : ℝ) := by linarith [mul_pos heps_pos hd_real_pos]
              exact this.trans_le (le_max_left _ _)
            have hjr : (j' : ℝ) * θ ≤ r_p := by
              have hj'_le_d : (j' : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : j' ≤ d)
              exact (mul_le_mul_of_nonneg_right hj'_le_d hθ0.le).trans (le_max_right _ _)
            have hsr := sharp_sliceRun_bound ho hqF_12 hfd (by omega : j' ≤ n') hρ0_nn hgrowth
              hθ0 hθ1 hc_gt1 hlam0 (by rw [hcy]; exact hlam_lt) hρ_lt_rp hjr
            rw [hcx, hcy] at hsr
            refine hsr.trans ?_
            -- Rewrite `(q F) ^ ρ_arch = Real.sqrt (q F) ^ (z.natDegree + (l + 1) - k)`:
            have hqpow : (GFG.q F) ^ ρ_arch =
                Real.sqrt (GFG.q F) ^ (z.natDegree + (l + 1) - k) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hqF_pos.le]
              congr 1
              rw [show z.natDegree + (l + 1) - k = l + 1 by omega]
              unfold ρ_arch; push_cast; ring
            rw [hqpow]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            -- Bound each factor of the coefficient by `B`:
            -- (1) `r_p ≤ ((d - k : ℕ) : ℝ) / 2 + eps * d`:
            have hrp_ub : r_p ≤ ((d - k : ℕ) : ℝ) / 2 + eps * (d : ℝ) := by
              apply max_le
              · have hl_le : ((l : ℝ) + 1) ≤ ((d - k : ℕ) : ℝ) := by
                  have : l + 1 ≤ d - k := by omega
                  exact_mod_cast this
                unfold ρ_arch; linarith
              · have hdk_real : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := by
                  rw [Nat.cast_sub (by omega)]
                have h1 : (d : ℝ) * θ ≤ ((d - k : ℕ) : ℝ) / 2 := by
                  rw [hdk_real]
                  have h2 : (1 - (cutNum : ℝ) / (cutDen : ℝ)) / 2 * (d : ℝ) ≤ ((d : ℝ) - (k : ℝ)) / 2 := by
                    linarith
                  have h3 : (d : ℝ) * θ ≤ (1 - (cutNum : ℝ) / (cutDen : ℝ)) / 2 * (d : ℝ) := by
                    rw [mul_comm]
                    exact mul_le_mul_of_nonneg_right hθ_fit hd_real_pos.le
                  exact h3.trans h2
                linarith [mul_pos heps_pos hd_real_pos]
            -- (2) `r_p / (r_p - ρ_arch) ≤ (1 / 2 + eps) / eps`:
            have hratio_ub : r_p / (r_p - ρ_arch) ≤ (1 / 2 + eps) / eps := by
              have hnum : r_p ≤ (1 / 2 + eps) * (d : ℝ) := by
                have : ((d - k : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d k
                linarith
              have hden : eps * (d : ℝ) ≤ r_p - ρ_arch := by
                have : ρ_arch + eps * (d : ℝ) ≤ r_p := le_max_left _ _
                linarith
              calc
                r_p / (r_p - ρ_arch) ≤ ((1 / 2 + eps) * (d : ℝ)) / (eps * (d : ℝ)) :=
                  div_le_div₀ (by positivity) hnum (mul_pos heps_pos hd_real_pos) hden
                _ = (1 / 2 + eps) / eps := by field_simp [heps_pos.ne', hd_real_pos.ne']
            -- (3) `(j' : ℝ) + 1 ≤ (d : ℝ) + 1`:
            have hj1_ub : (j' : ℝ) + 1 ≤ (d : ℝ) + 1 := by
              have : (j' : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : j' ≤ d)
              linarith
            -- (4) `maskBaseXY ^ l * c_base ^ r_p ≤ maskBaseXY⁻¹ * (maskBaseXY * sqrt c) ^ (d - k) * c^(eps*d)`:
            have hmc_ub : maskBaseXY x_base y_base ^ l * c_base ^ r_p ≤
                (maskBaseXY x_base y_base)⁻¹ *
                  (maskBaseXY x_base y_base * Real.sqrt c_base) ^ (d - k) *
                  c_base ^ (eps * (d : ℝ)) := by
              have hml : maskBaseXY x_base y_base ^ l ≤ maskBaseXY x_base y_base ^ (d - k - 1) :=
                pow_le_pow_right₀ hmask_ge1 (by omega)
              have hml_eq : maskBaseXY x_base y_base ^ (d - k - 1) =
                  (maskBaseXY x_base y_base)⁻¹ * maskBaseXY x_base y_base ^ (d - k) := by
                have hdk1 : d - k = (d - k - 1) + 1 := by omega
                conv_rhs => rw [hdk1, pow_succ']
                field_simp [hmask_pos.ne']
              have hcrp : c_base ^ r_p ≤ Real.sqrt c_base ^ (d - k) * c_base ^ (eps * (d : ℝ)) := by
                refine (Real.rpow_le_rpow_of_exponent_le hc_gt1.le hrp_ub).trans_eq ?_
                rw [Real.rpow_add hc0, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hc0.le]
                congr 2; ring
              calc
                maskBaseXY x_base y_base ^ l * c_base ^ r_p
                  ≤ ((maskBaseXY x_base y_base)⁻¹ * maskBaseXY x_base y_base ^ (d - k)) *
                      (Real.sqrt c_base ^ (d - k) * c_base ^ (eps * (d : ℝ))) :=
                    mul_le_mul (hml.trans_eq hml_eq) hcrp (by positivity) (by positivity)
                _ = (maskBaseXY x_base y_base)⁻¹ *
                      (maskBaseXY x_base y_base * Real.sqrt c_base) ^ (d - k) *
                      c_base ^ (eps * (d : ℝ)) := by rw [mul_pow]; ring
            -- (5) `lam ^ (-j') * exp(n' * sharpWeightExp) ≤ lam^2 * E_bd^d * lam^(d/6)`:
            have hlamE_ub : lam ^ (-(j' : ℤ)) *
                Real.exp ((n' : ℝ) * sharpWeightExp x_base y_base lam) ≤
                lam ^ (2 : ℕ) * E_bd ^ d * lam ^ ((d : ℝ) / 6) := by
              have hexp_n' : Real.exp ((n' : ℝ) * sharpWeightExp x_base y_base lam) =
                  (Real.exp (sharpWeightExp x_base y_base lam)) ^ n' := by
                rw [Real.exp_nat_mul]
              have hsplit_lam : lam ^ (-(j' : ℤ)) * (Real.exp (sharpWeightExp x_base y_base lam)) ^ n' =
                  lam ^ (n' - j') * (Real.exp (sharpWeightExp x_base y_base lam) / lam) ^ n' := by
                have hlam_inv : lam ^ (-(j' : ℤ)) = lam ^ (n' - j') * (lam ^ n')⁻¹ := by
                  rw [zpow_neg, zpow_natCast]
                  have hpow : lam ^ n' = lam ^ (n' - j') * lam ^ j' := by
                    rw [← pow_add, Nat.sub_add_cancel (by omega : j' ≤ n')]
                  rw [hpow, mul_inv]
                  field_simp [hlam0.ne']
                rw [hlam_inv, div_pow, div_eq_mul_inv]
                ring
              rw [hexp_n', hsplit_lam]
              have hE_pow : (Real.exp (sharpWeightExp x_base y_base lam) / lam) ^ n' ≤ E_bd ^ d :=
                (pow_le_pow_left₀ (by positivity) hE_bd n').trans
                  (pow_le_pow_right₀ hE_ge1 hn'_le)
              have hlam_pow : lam ^ (n' - j') ≤ lam ^ (2 : ℕ) * lam ^ ((d : ℝ) / 6) := by
                have h1 : lam ^ (n' - j') ≤ lam ^ (d / 6 + 1) :=
                  pow_le_pow_right₀ hlam_ge1 hG'
                have h2 : lam ^ (d / 6 + 1) = lam * lam ^ (d / 6) := by rw [pow_succ']
                have h3 : lam ^ (d / 6) ≤ lam ^ ((d : ℝ) / 6) := by
                  rw [← Real.rpow_natCast]
                  refine Real.rpow_le_rpow_of_exponent_le hlam_ge1 ?_
                  have : 6 * (d / 6) ≤ d := Nat.mul_div_le d 6
                  have : 6 * ((d / 6 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
                  linarith
                have h4 : lam ≤ lam ^ (2 : ℕ) := by
                  simpa only [pow_one] using pow_le_pow_right₀ hlam_ge1 (by omega : 1 ≤ 2)
                calc
                  lam ^ (n' - j') ≤ lam * lam ^ (d / 6) := h1.trans_eq h2
                  _ ≤ lam ^ (2 : ℕ) * lam ^ ((d : ℝ) / 6) :=
                    mul_le_mul h4 h3 (by positivity) (by positivity)
              calc
                lam ^ (n' - j') * (Real.exp (sharpWeightExp x_base y_base lam) / lam) ^ n'
                  ≤ (lam ^ (2 : ℕ) * lam ^ ((d : ℝ) / 6)) * E_bd ^ d :=
                    mul_le_mul hlam_pow hE_pow (by positivity) (by positivity)
                _ = lam ^ (2 : ℕ) * E_bd ^ d * lam ^ ((d : ℝ) / 6) := by ring
            -- Combine (2), (3), (4), (5):
            have hcomb1 : 2 * (r_p / (r_p - ρ_arch)) * ((j' : ℝ) + 1) ≤
                2 * ((1 / 2 + eps) / eps) * ((d : ℝ) + 1) := by
              have h1 := mul_le_mul hratio_ub hj1_ub (by positivity) (by positivity)
              linarith
            have hcomb2 : 2 * maskBaseXY x_base y_base ^ l * c_base ^ r_p * lam ^ (-(j' : ℤ)) *
                sharpWeightConst x_base y_base lam *
                Real.exp ((n' : ℝ) * sharpWeightExp x_base y_base lam) ≤
                2 * sharpWeightConst x_base y_base lam * lam ^ (2 : ℕ) *
                  (maskBaseXY x_base y_base)⁻¹ *
                  (maskBaseXY x_base y_base * Real.sqrt c_base) ^ (d - k) *
                  c_base ^ (eps * (d : ℝ)) * E_bd ^ d * lam ^ ((d : ℝ) / 6) := by
              have hrewL : 2 * maskBaseXY x_base y_base ^ l * c_base ^ r_p * lam ^ (-(j' : ℤ)) *
                  sharpWeightConst x_base y_base lam *
                  Real.exp ((n' : ℝ) * sharpWeightExp x_base y_base lam) =
                  (2 * sharpWeightConst x_base y_base lam) *
                    (maskBaseXY x_base y_base ^ l * c_base ^ r_p) *
                    (lam ^ (-(j' : ℤ)) * Real.exp ((n' : ℝ) * sharpWeightExp x_base y_base lam)) := by
                ring
              rw [hrewL]
              have hprod := mul_le_mul hmc_ub hlamE_ub (by positivity) (by positivity)
              have hprod2 := mul_le_mul_of_nonneg_left hprod
                (by unfold sharpWeightConst; positivity : 0 ≤ 2 * sharpWeightConst x_base y_base lam)
              refine (by linarith only [hprod2] : _ ≤ (2 * sharpWeightConst x_base y_base lam) *
                  (((maskBaseXY x_base y_base)⁻¹ *
                      (maskBaseXY x_base y_base * Real.sqrt c_base) ^ (d - k) *
                      c_base ^ (eps * (d : ℝ))) *
                    (lam ^ (2 : ℕ) * E_bd ^ d * lam ^ ((d : ℝ) / 6)))).trans_eq (by ring)
            have htot := mul_le_mul hcomb1 hcomb2 (by unfold sharpWeightConst; positivity) (by positivity)
            refine htot.trans_eq ?_
            unfold B C_pref; ring
          · rw [GFGStep.Label.mixed, Finset.not_nonempty_iff_eq_empty.mp hcls,
              Finset.sum_empty, abs_zero]
            positivity
      · push Not at hne
        simp only [hne, Finset.sum_const_zero, abs_zero]
        exact sharpSlicePrice_nonneg (r := GFG.q F) hB_pos.le d d k
    -- Apply endpoint convexity `rpow_linear_endpoint` to `g = k / d ∈ [5/12, cutNum / cutDen]`:
    refine hgrid_bd.trans ?_
    set g : ℝ := (k : ℝ) / (d : ℝ)
    have hg_lo : (5 : ℝ) / 12 ≤ g := by
      unfold g; rw [div_le_div_iff₀ (by norm_num) hd_real_pos]
      have : 5 * (d : ℝ) ≤ 12 * (k : ℝ) := by exact_mod_cast hk_512
      linarith
    have hg_hi : g ≤ (cutNum : ℝ) / (cutDen : ℝ) := by
      unfold g; rw [div_le_iff₀ hd_real_pos]; exact hk_real_le
    let W : ℝ := maskBaseXY x_base y_base * Real.sqrt c_base
    have hW_pos : 0 < W := hwc_pos
    let A_lin : ℝ :=
      screenBase * W * c_base ^ eps * E_bd * lam ^ ((1 : ℝ) / 6) /
        (ρ * Q₀ ^ ((11 : ℝ) / 24))
    let B_lin : ℝ := Q₀ ^ ((1 : ℝ) / 2) / W
    have hAlin_pos : 0 < A_lin := by unfold A_lin; have := screenBase_pos; positivity
    have hBlin_pos : 0 < B_lin := by unfold B_lin; positivity
    have hlin_eval (t : ℝ) :
        A_lin * B_lin ^ t =
          (screenBase * W ^ (1 - t) * c_base ^ eps * E_bd * lam ^ ((1 : ℝ) / 6)) /
            (ρ * Q₀ ^ ((23 : ℝ) / 24 - (1 + t) / 2)) := by
      unfold A_lin B_lin
      rw [Real.div_rpow (Real.rpow_pos_of_pos hQ₀_pos _).le hW_pos.le,
        ← Real.rpow_mul hQ₀_pos.le,
        Real.rpow_sub hW_pos, Real.rpow_one,
        show (23 : ℝ) / 24 - (1 + t) / 2 = (11 : ℝ) / 24 - (1 / 2 * t) by ring,
        Real.rpow_sub hQ₀_pos]
      have h1 : Q₀ ^ ((1 : ℝ) / 2 * t) ≠ 0 := (Real.rpow_pos_of_pos hQ₀_pos _).ne'
      have h2 : Q₀ ^ ((11 : ℝ) / 24) ≠ 0 := (Real.rpow_pos_of_pos hQ₀_pos _).ne'
      have h3 : W ^ t ≠ 0 := (Real.rpow_pos_of_pos hW_pos _).ne'
      field_simp [hρ0.ne', h1, h2, h3]
    have hlin_lo : A_lin * B_lin ^ ((5 : ℝ) / 12) ≤ 1 := by
      rw [hlin_eval, div_le_one (by positivity)]
      exact hcert_lo
    have hlin_hi : A_lin * B_lin ^ ((cutNum : ℝ) / (cutDen : ℝ)) ≤ 1 := by
      rw [hlin_eval, div_le_one (by positivity)]
      exact hcert_hi
    have hlin_g := rpow_linear_endpoint hAlin_pos hBlin_pos hg_lo hg_hi hcut_lo hlin_lo hlin_hi
    rw [hlin_eval, div_le_one (by positivity)] at hlin_g
    -- Since `g < 11/12`, `0 < 23/24 - (1 + g)/2`, so `Q₀ ^ (...) ≤ (q F) ^ (...)`:
    have hslack_pos : 0 < (23 : ℝ) / 24 - (1 + g) / 2 := by linarith
    have hq_mono : Q₀ ^ ((23 : ℝ) / 24 - (1 + g) / 2) ≤ (GFG.q F) ^ ((23 : ℝ) / 24 - (1 + g) / 2) :=
      Real.rpow_le_rpow hQ₀_pos.le hqF_ge hslack_pos.le
    have hbase_g :
        screenBase * W ^ (1 - g) * c_base ^ eps * E_bd * lam ^ ((1 : ℝ) / 6) ≤
          ρ * (GFG.q F) ^ ((23 : ℝ) / 24 - (1 + g) / 2) :=
      hlin_g.trans (mul_le_mul_of_nonneg_left hq_mono hρ0.le)
    have hbase_pow :
        (screenBase * W ^ (1 - g) * c_base ^ eps * E_bd * lam ^ ((1 : ℝ) / 6)) ^ d ≤
          (ρ * (GFG.q F) ^ ((23 : ℝ) / 24 - (1 + g) / 2)) ^ d :=
      pow_le_pow_left₀ (by have := screenBase_pos; positivity) hbase_g d
    -- Match algebraic identity with `GFG.q F ^ k * sharpSlicePrice B d d k (GFG.q F)`:
    have h1mg_d : (1 - g) * (d : ℝ) = ((d - k : ℕ) : ℝ) := by
      unfold g; rw [Nat.cast_sub (by omega : k ≤ d)]; field_simp [hd_real_pos.ne']
    have hLHS_eq :
        GFG.q F ^ k * sharpSlicePrice B d d k (GFG.q F) =
          C_pref * ((d : ℝ) + 1) *
            (screenBase * W ^ (1 - g) * c_base ^ eps * E_bd * lam ^ ((1 : ℝ) / 6)) ^ d *
            (GFG.q F) ^ (((1 + g) / 2) * (d : ℝ)) := by
      unfold sharpSlicePrice B
      have hW_pow : (W ^ (1 - g)) ^ d = W ^ (d - k) := by
        rw [← Real.rpow_mul_natCast hW_pos.le, h1mg_d, Real.rpow_natCast]
      have hce_pow : (c_base ^ eps) ^ d = c_base ^ (eps * (d : ℝ)) := by
        rw [← Real.rpow_mul_natCast hc0.le]
      have hlam_pow : (lam ^ ((1 : ℝ) / 6)) ^ d = lam ^ ((d : ℝ) / 6) := by
        rw [← Real.rpow_mul_natCast hlam0.le]; congr 1; ring
      have hq_exp : (GFG.q F) ^ k * Real.sqrt (GFG.q F) ^ (d - k) =
          (GFG.q F) ^ (((1 + g) / 2) * (d : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hqF_pos.le,
          ← Real.rpow_natCast (GFG.q F) k, ← Real.rpow_add hqF_pos]
        congr 1
        rw [Nat.cast_sub (by omega : k ≤ d)]
        unfold g; field_simp [hd_real_pos.ne']; ring
      simp only [mul_pow, hW_pow, hce_pow, hlam_pow]
      calc
        GFG.q F ^ k *
            (screenBase ^ d *
              (C_pref * ((d : ℝ) + 1) * (maskBaseXY x_base y_base ^ (d - k) * Real.sqrt c_base ^ (d - k)) *
                c_base ^ (eps * (d : ℝ)) * E_bd ^ d *
                lam ^ ((d : ℝ) / 6) * Real.sqrt (GFG.q F) ^ (d - k)))
          = C_pref * ((d : ℝ) + 1) *
              (screenBase ^ d * (maskBaseXY x_base y_base ^ (d - k) * Real.sqrt c_base ^ (d - k)) *
                c_base ^ (eps * (d : ℝ)) * E_bd ^ d *
                lam ^ ((d : ℝ) / 6)) * (GFG.q F ^ k * Real.sqrt (GFG.q F) ^ (d - k)) := by ring
        _ = C_pref * ((d : ℝ) + 1) *
              (screenBase ^ d * (maskBaseXY x_base y_base ^ (d - k) * Real.sqrt c_base ^ (d - k)) *
                c_base ^ (eps * (d : ℝ)) * E_bd ^ d *
                lam ^ ((d : ℝ) / 6)) * (GFG.q F) ^ (((1 + g) / 2) * (d : ℝ)) := by rw [hq_exp]
        _ = C_pref * ((d : ℝ) + 1) *
              (screenBase ^ d * W ^ (d - k) * c_base ^ (eps * (d : ℝ)) * E_bd ^ d *
                lam ^ ((d : ℝ) / 6)) * (GFG.q F) ^ (((1 + g) / 2) * (d : ℝ)) := by
            unfold W; rw [mul_pow]
    have hRHS_eq :
        C_pref * ((d : ℝ) + 1) * (ρ * (GFG.q F) ^ ((23 : ℝ) / 24 - (1 + g) / 2)) ^ d *
          (GFG.q F) ^ (((1 + g) / 2) * (d : ℝ)) =
        C_pref * ((d : ℝ) + 1) * ρ ^ d * GFG.target (GFG.q F) n := by
      rw [mul_pow, ← Real.rpow_mul_natCast hqF_pos.le]
      have hmul_q : (GFG.q F) ^ (((23 : ℝ) / 24 - (1 + g) / 2) * (d : ℝ)) *
          (GFG.q F) ^ (((1 + g) / 2) * (d : ℝ)) = GFG.target (GFG.q F) n := by
        rw [← Real.rpow_add hqF_pos]
        unfold GFG.target
        congr 1
        have hd_cast : (d : ℝ) = (n : ℝ) + 1 := by exact_mod_cast rfl
        rw [hd_cast]; ring
      calc
        C_pref * ((d : ℝ) + 1) *
            (ρ ^ d * (GFG.q F) ^ (((23 : ℝ) / 24 - (1 + g) / 2) * (d : ℝ))) *
            (GFG.q F) ^ (((1 + g) / 2) * (d : ℝ))
          = C_pref * ((d : ℝ) + 1) * ρ ^ d *
              ((GFG.q F) ^ (((23 : ℝ) / 24 - (1 + g) / 2) * (d : ℝ)) *
                (GFG.q F) ^ (((1 + g) / 2) * (d : ℝ))) := by ring
        _ = C_pref * ((d : ℝ) + 1) * ρ ^ d * GFG.target (GFG.q F) n := by rw [hmul_q]
    rw [hLHS_eq, ← hRHS_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbase_pow (by positivity)) (by positivity)
  -- Sum `hcell` over `j` (`≤ d + 1` terms) and `k` (`≤ d + 1` terms) and apply `hpoly`:
  refine hsum_bd.trans ?_
  have hsum_le :
      ∑ j ∈ Finset.Icc (frozenK n + 1) d,
        ∑ k ∈ Finset.Icc (GFGStep.rayCut n + 1) (cutNum * d / cutDen),
          (d : ℝ) ^ 2 * |GFG.grid n N j (n - k) true| ≤
      ((d : ℝ) + 1) * (((d : ℝ) + 1) *
        ((d : ℝ) ^ 2 * (C_pref * ((d : ℝ) + 1) * ρ ^ d * GFG.target (GFG.q F) n))) := by
    have hcard_j : ((Finset.Icc (frozenK n + 1) d).card : ℝ) ≤ (d : ℝ) + 1 := by
      rw [Nat.card_Icc]; exact_mod_cast (show d + 1 - (frozenK n + 1) ≤ d + 1 by omega)
    have hcard_k : ((Finset.Icc (GFGStep.rayCut n + 1) (cutNum * d / cutDen)).card : ℝ) ≤
        (d : ℝ) + 1 := by
      rw [Nat.card_Icc]
      have : cutNum * d / cutDen ≤ d := Nat.div_le_of_le_mul (Nat.mul_le_mul_right d hcut_lt1.le)
      exact_mod_cast (show cutNum * d / cutDen + 1 - (GFGStep.rayCut n + 1) ≤ d + 1 by omega)
    have hterm_nn : 0 ≤ (d : ℝ) ^ 2 * (C_pref * ((d : ℝ) + 1) * ρ ^ d * GFG.target (GFG.q F) n) := by
      have := GFG.target_pos hqF_pos n; positivity
    refine (Finset.sum_le_sum (g := fun _ => ((d : ℝ) + 1) *
        ((d : ℝ) ^ 2 * (C_pref * ((d : ℝ) + 1) * ρ ^ d * GFG.target (GFG.q F) n))) fun j hj => ?_).trans ?_
    · refine (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hcell j hj k hk) (by positivity)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_k hterm_nn
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_j (by positivity)
  refine hsum_le.trans ?_
  have hd2_le : (d : ℝ) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith : (d : ℝ) ≤ (d : ℝ) + 1) 2
  have hht := hpoly d
  have htarget_pos := GFG.target_pos hqF_pos n
  calc
    ((d : ℝ) + 1) * (((d : ℝ) + 1) *
        ((d : ℝ) ^ 2 * (C_pref * ((d : ℝ) + 1) * ρ ^ d * GFG.target (GFG.q F) n)))
      ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) *
          (((d : ℝ) + 1) ^ 2 * (C_pref * ((d : ℝ) + 1) * ρ ^ d * GFG.target (GFG.q F) n))) := by
        gcongr
    _ = C_pref * (((d : ℝ) + 1) ^ 5 * ρ ^ d) * GFG.target (GFG.q F) n := by ring
    _ ≤ C_pref * C_poly * GFG.target (GFG.q F) n := by gcongr

end ParametrizedRegion2

/-! ## Concrete Certified Unconditional Region 2 Theorems -/

section ConcreteCertificates

/-- **Region 2 Unconditional Bound at `q ≥ 10^12` (`rayCut n < k ≤ 4 * (n + 1) / 5`)**.
Valid for EVERY finite field `F` of odd order `q ≥ 10^12` (all odd characteristics `p ≥ 3`). -/
theorem region2_uniform_bound_10_12 {F : Type} [Field F] [Fintype F]
    (ho : Odd (Fintype.card F)) (hq : (10 : ℝ) ^ 12 ≤ GFG.q F) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 50 ≤ n → ∀ N ∈ GFG.M F (n + 1),
      |region2Sum n N (frozenK n) (4 * (n + 1) / 5)| ≤
        C * GFG.target (GFG.q F) n := by
  let x : ℝ := 4 / 3
  let y : ℝ := x ^ 17
  let c : ℝ := x ^ 18
  let lam : ℝ := 5 / 2
  have hx1 : (1 : ℝ) < x := by unfold x; norm_num
  have hx2 : x ≤ 2 := by unfold x; norm_num
  have hy1 : (1 : ℝ) < y := one_lt_pow₀ hx1 (by omega)
  have hlam0 : (0 : ℝ) < lam := by unfold lam; norm_num
  have hlam1 : (1 : ℝ) ≤ lam := by unfold lam; norm_num
  have hlam_lt : lam < y := by unfold lam y x; norm_num
  have hE_bd : Real.exp (sharpWeightExp x y lam) / lam ≤ (19 : ℝ) / 10 := by
    unfold sharpWeightExp
    rw [Real.exp_add]
    have hp := exp_posExp_le hx1 hy1 hlam0 (by unfold x y lam; norm_num)
    have hn := exp_negExp_le hy1 hlam0 hlam_lt (by unfold y lam; norm_num)
    have hprod := mul_le_mul hp hn (Real.exp_pos _).le (by unfold x y lam; norm_num)
    have hdiv := div_le_div_of_nonneg_right hprod hlam0.le
    refine hdiv.trans ?_
    unfold x y lam; norm_num
  have hB2 : (2 : ℝ) ≤ ((19 : ℝ) / 10) * lam ^ ((1 : ℝ) / 6) := by
    have h6 : ((2 : ℝ) / ((19 : ℝ) / 10)) ^ 6 ≤ (lam ^ ((1 : ℝ) / 6)) ^ 6 := by
      unfold lam; rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
    have hle := le_of_pow_le_pow_left₀ (by omega : 6 ≠ 0) (by positivity) h6
    linarith
  have hceps : c ^ ((1 : ℝ) / 200) ≤ (103 : ℝ) / 100 :=
    rpow_inv_nat_le (by unfold c x; positivity) (by norm_num) (m := 200) (by omega)
      (by unfold c x; norm_num)
  have hlam6 : lam ^ ((1 : ℝ) / 6) ≤ (117 : ℝ) / 100 :=
    rpow_inv_nat_le (by unfold lam; positivity) (by norm_num) (m := 6) (by omega)
      (by unfold lam; norm_num)
  have hwc_ub : maskBaseXY x y * Real.sqrt c ≤ (403 : ℝ) / 10 := by
    have hsq : Real.sqrt c = x ^ 9 := sqrt_pow_even (by unfold x; positivity) 9
    rw [hsq]; unfold maskBaseXY x y; norm_num
  have hbase_ub : screenBase * c ^ ((1 : ℝ) / 200) * ((19 : ℝ) / 10) * lam ^ ((1 : ℝ) / 6) ≤
      (229 : ℝ) / 100 := by
    have h1 : screenBase * c ^ ((1 : ℝ) / 200) * ((19 : ℝ) / 10) * lam ^ ((1 : ℝ) / 6) ≤
        screenBase * ((103 : ℝ) / 100) * ((19 : ℝ) / 10) * ((117 : ℝ) / 100) := by
      have := screenBase_pos; gcongr
    exact h1.trans (by unfold screenBase; norm_num)
  have hcert_lo :
      screenBase * (maskBaseXY x y * Real.sqrt c) ^ (1 - (5 : ℝ) / 12) *
        c ^ ((1 : ℝ) / 200) * ((19 : ℝ) / 10) * lam ^ ((1 : ℝ) / 6) ≤
        ((99 : ℝ) / 100) * ((10 : ℝ) ^ 12) ^ ((23 : ℝ) / 24 - (1 + (5 : ℝ) / 12) / 2) := by
    have hrew : screenBase * (maskBaseXY x y * Real.sqrt c) ^ (1 - (5 : ℝ) / 12) *
        c ^ ((1 : ℝ) / 200) * ((19 : ℝ) / 10) * lam ^ ((1 : ℝ) / 6) =
        (screenBase * c ^ ((1 : ℝ) / 200) * ((19 : ℝ) / 10) * lam ^ ((1 : ℝ) / 6)) *
          (maskBaseXY x y * Real.sqrt c) ^ ((7 : ℝ) / 12) := by ring_nf
    rw [hrew]
    have hstep : (screenBase * c ^ ((1 : ℝ) / 200) * ((19 : ℝ) / 10) * lam ^ ((1 : ℝ) / 6)) *
          (maskBaseXY x y * Real.sqrt c) ^ ((7 : ℝ) / 12) ≤
        ((229 : ℝ) / 100) * ((403 : ℝ) / 10) ^ ((7 : ℝ) / 12) := by
      have hwc_nn : 0 ≤ maskBaseXY x y * Real.sqrt c :=
        mul_nonneg (maskBaseXY_pos hx1 (zero_lt_one.trans hy1)).le (Real.sqrt_nonneg _)
      exact mul_le_mul hbase_ub (Real.rpow_le_rpow hwc_nn hwc_ub (by norm_num))
        (by positivity) (by norm_num)
    refine hstep.trans ?_
    refine le_of_pow_le_pow_left₀ (by omega : 12 ≠ 0) (by positivity) ?_
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hcert_hi :
      screenBase * (maskBaseXY x y * Real.sqrt c) ^ (1 - (4 : ℝ) / 5) *
        c ^ ((1 : ℝ) / 200) * ((19 : ℝ) / 10) * lam ^ ((1 : ℝ) / 6) ≤
        ((99 : ℝ) / 100) * ((10 : ℝ) ^ 12) ^ ((23 : ℝ) / 24 - (1 + (4 : ℝ) / 5) / 2) := by
    have hrew : screenBase * (maskBaseXY x y * Real.sqrt c) ^ (1 - (4 : ℝ) / 5) *
        c ^ ((1 : ℝ) / 200) * ((19 : ℝ) / 10) * lam ^ ((1 : ℝ) / 6) =
        (screenBase * c ^ ((1 : ℝ) / 200) * ((19 : ℝ) / 10) * lam ^ ((1 : ℝ) / 6)) *
          (maskBaseXY x y * Real.sqrt c) ^ ((1 : ℝ) / 5) := by ring_nf
    rw [hrew]
    have hstep : (screenBase * c ^ ((1 : ℝ) / 200) * ((19 : ℝ) / 10) * lam ^ ((1 : ℝ) / 6)) *
          (maskBaseXY x y * Real.sqrt c) ^ ((1 : ℝ) / 5) ≤
        ((229 : ℝ) / 100) * ((403 : ℝ) / 10) ^ ((1 : ℝ) / 5) := by
      have hwc_nn : 0 ≤ maskBaseXY x y * Real.sqrt c :=
        mul_nonneg (maskBaseXY_pos hx1 (zero_lt_one.trans hy1)).le (Real.sqrt_nonneg _)
      exact mul_le_mul hbase_ub (Real.rpow_le_rpow hwc_nn hwc_ub (by norm_num))
        (by positivity) (by norm_num)
    refine hstep.trans ?_
    refine le_of_pow_le_pow_left₀ (by omega : 120 ≠ 0) (by positivity) ?_
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  exact region2_uniform_bound_of_params ho
    (q_den := 18) (cutNum := 4) (cutDen := 5)
    (x_base := x) (lam := lam) (eps := 1 / 200) (Q₀ := (10 : ℝ) ^ 12)
    (E_bd := 19 / 10) (ρ := 99 / 100)
    (by omega) hx1 hx2 hlam1 hlam_lt (by norm_num) le_rfl hq (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_bd hB2
    (by norm_num) (by norm_num) hcert_lo hcert_hi

/-- **Regions 1 + 2 Combined Unconditional Bound at `q ≥ 10^12`**:
for EVERY odd finite field `F` with `q ≥ 10^12`, the entire sum over `0 ≤ k ≤ 4 * (n + 1) / 5`
is uniformly bounded by `C(F) * q^(23d/24)`. -/
theorem regions12_uniform_bound_10_12 {F : Type} [Field F] [Fintype F]
    (ho : Odd (Fintype.card F)) (hq : (10 : ℝ) ^ 12 ≤ GFG.q F) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 50 ≤ n → ∀ N ∈ GFG.M F (n + 1),
      |region1Sum n N (frozenK n) + region2Sum n N (frozenK n) (4 * (n + 1) / 5)| ≤
        C * GFG.target (GFG.q F) n := by
  have hq4 : 4 ≤ GFG.q F := by linarith
  obtain ⟨C₁, hC₁, hR₁⟩ := region1_uniform_bound (F := F) hq4
  obtain ⟨C₂, hC₂, hR₂⟩ := region2_uniform_bound_10_12 ho hq
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun n hn N hN => ?_⟩
  calc
    |region1Sum n N (frozenK n) + region2Sum n N (frozenK n) (4 * (n + 1) / 5)|
      ≤ |region1Sum n N (frozenK n)| + |region2Sum n N (frozenK n) (4 * (n + 1) / 5)| :=
        abs_add_le _ _
    _ ≤ C₁ * GFG.target (GFG.q F) n + C₂ * GFG.target (GFG.q F) n := add_le_add (hR₁ n (by omega) N hN) (hR₂ n hn N hN)
    _ = (C₁ + C₂) * GFG.target (GFG.q F) n := by ring

/-- **Region 2 Global Unconditional Bound at `q ≥ 35 * 10^15` (`rayCut n < k ≤ 101 * (n + 1) / 120`)**.
Paired with `GridTwo.region3_uniform_bound_global` to unconditionally prove the full signed
long-divisor theorem for all odd `q ≥ 35 * 10^15` (`3.5 × 10^{16}`, all odd characteristics `p ≥ 3`). -/
theorem region2_uniform_bound_global {F : Type} [Field F] [Fintype F]
    (ho : Odd (Fintype.card F)) (hq : (35 : ℝ) * (10 : ℝ) ^ 15 ≤ GFG.q F) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 50 ≤ n → ∀ N ∈ GFG.M F (n + 1),
      |region2Sum n N (frozenK n) (101 * (n + 1) / 120)| ≤
        C * GFG.target (GFG.q F) n := by
  let x : ℝ := 6 / 5
  let y : ℝ := x ^ 27
  let c : ℝ := x ^ 28
  let lam : ℝ := 5 / 2
  have hx1 : (1 : ℝ) < x := by unfold x; norm_num
  have hx2 : x ≤ 2 := by unfold x; norm_num
  have hy1 : (1 : ℝ) < y := one_lt_pow₀ hx1 (by omega)
  have hlam0 : (0 : ℝ) < lam := by unfold lam; norm_num
  have hlam1 : (1 : ℝ) ≤ lam := by unfold lam; norm_num
  have hlam_lt : lam < y := by unfold lam y x; norm_num
  have hE_bd : Real.exp (sharpWeightExp x y lam) / lam ≤ (7 : ℝ) / 4 := by
    unfold sharpWeightExp
    rw [Real.exp_add]
    have hp := exp_posExp_le hx1 hy1 hlam0 (by unfold x y lam; norm_num)
    have hn := exp_negExp_le hy1 hlam0 hlam_lt (by unfold y lam; norm_num)
    have hprod := mul_le_mul hp hn (Real.exp_pos _).le (by unfold x y lam; norm_num)
    have hdiv := div_le_div_of_nonneg_right hprod hlam0.le
    refine hdiv.trans ?_
    unfold x y lam; norm_num
  have hB2 : (2 : ℝ) ≤ ((7 : ℝ) / 4) * lam ^ ((1 : ℝ) / 6) := by
    have h6 : ((2 : ℝ) / ((7 : ℝ) / 4)) ^ 6 ≤ (lam ^ ((1 : ℝ) / 6)) ^ 6 := by
      unfold lam; rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
    have hle := le_of_pow_le_pow_left₀ (by omega : 6 ≠ 0) (by positivity) h6
    linarith
  have hceps : c ^ ((1 : ℝ) / 200) ≤ (103 : ℝ) / 100 :=
    rpow_inv_nat_le (by unfold c x; positivity) (by norm_num) (m := 200) (by omega)
      (by unfold c x; norm_num)
  have hlam6 : lam ^ ((1 : ℝ) / 6) ≤ (117 : ℝ) / 100 :=
    rpow_inv_nat_le (by unfold lam; positivity) (by norm_num) (m := 6) (by omega)
      (by unfold lam; norm_num)
  have hwc_ub : maskBaseXY x y * Real.sqrt c ≤ 65 := by
    have hsq : Real.sqrt c = x ^ 14 := sqrt_pow_even (by unfold x; positivity) 14
    rw [hsq]; unfold maskBaseXY x y; norm_num
  have hbase_ub : screenBase * c ^ ((1 : ℝ) / 200) * ((7 : ℝ) / 4) * lam ^ ((1 : ℝ) / 6) ≤
      (211 : ℝ) / 100 := by
    have h1 : screenBase * c ^ ((1 : ℝ) / 200) * ((7 : ℝ) / 4) * lam ^ ((1 : ℝ) / 6) ≤
        screenBase * ((103 : ℝ) / 100) * ((7 : ℝ) / 4) * ((117 : ℝ) / 100) := by
      have := screenBase_pos; gcongr
    exact h1.trans (by unfold screenBase; norm_num)
  have hcert_lo :
      screenBase * (maskBaseXY x y * Real.sqrt c) ^ (1 - (5 : ℝ) / 12) *
        c ^ ((1 : ℝ) / 200) * ((7 : ℝ) / 4) * lam ^ ((1 : ℝ) / 6) ≤
        ((99 : ℝ) / 100) * ((35 : ℝ) * (10 : ℝ) ^ 15) ^ ((23 : ℝ) / 24 - (1 + (5 : ℝ) / 12) / 2) := by
    have hrew : screenBase * (maskBaseXY x y * Real.sqrt c) ^ (1 - (5 : ℝ) / 12) *
        c ^ ((1 : ℝ) / 200) * ((7 : ℝ) / 4) * lam ^ ((1 : ℝ) / 6) =
        (screenBase * c ^ ((1 : ℝ) / 200) * ((7 : ℝ) / 4) * lam ^ ((1 : ℝ) / 6)) *
          (maskBaseXY x y * Real.sqrt c) ^ ((7 : ℝ) / 12) := by ring_nf
    rw [hrew]
    have hstep : (screenBase * c ^ ((1 : ℝ) / 200) * ((7 : ℝ) / 4) * lam ^ ((1 : ℝ) / 6)) *
          (maskBaseXY x y * Real.sqrt c) ^ ((7 : ℝ) / 12) ≤
        ((211 : ℝ) / 100) * (65 : ℝ) ^ ((7 : ℝ) / 12) := by
      have hwc_nn : 0 ≤ maskBaseXY x y * Real.sqrt c :=
        mul_nonneg (maskBaseXY_pos hx1 (zero_lt_one.trans hy1)).le (Real.sqrt_nonneg _)
      exact mul_le_mul hbase_ub (Real.rpow_le_rpow hwc_nn hwc_ub (by norm_num))
        (by positivity) (by norm_num)
    refine hstep.trans ?_
    refine le_of_pow_le_pow_left₀ (by omega : 12 ≠ 0) (by positivity) ?_
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hcert_hi :
      screenBase * (maskBaseXY x y * Real.sqrt c) ^ (1 - (101 : ℝ) / 120) *
        c ^ ((1 : ℝ) / 200) * ((7 : ℝ) / 4) * lam ^ ((1 : ℝ) / 6) ≤
        ((99 : ℝ) / 100) * ((35 : ℝ) * (10 : ℝ) ^ 15) ^ ((23 : ℝ) / 24 - (1 + (101 : ℝ) / 120) / 2) := by
    have hrew : screenBase * (maskBaseXY x y * Real.sqrt c) ^ (1 - (101 : ℝ) / 120) *
        c ^ ((1 : ℝ) / 200) * ((7 : ℝ) / 4) * lam ^ ((1 : ℝ) / 6) =
        (screenBase * c ^ ((1 : ℝ) / 200) * ((7 : ℝ) / 4) * lam ^ ((1 : ℝ) / 6)) *
          (maskBaseXY x y * Real.sqrt c) ^ ((19 : ℝ) / 120) := by ring_nf
    rw [hrew]
    have hstep : (screenBase * c ^ ((1 : ℝ) / 200) * ((7 : ℝ) / 4) * lam ^ ((1 : ℝ) / 6)) *
          (maskBaseXY x y * Real.sqrt c) ^ ((19 : ℝ) / 120) ≤
        ((211 : ℝ) / 100) * (65 : ℝ) ^ ((19 : ℝ) / 120) := by
      have hwc_nn : 0 ≤ maskBaseXY x y * Real.sqrt c :=
        mul_nonneg (maskBaseXY_pos hx1 (zero_lt_one.trans hy1)).le (Real.sqrt_nonneg _)
      exact mul_le_mul hbase_ub (Real.rpow_le_rpow hwc_nn hwc_ub (by norm_num))
        (by positivity) (by norm_num)
    refine hstep.trans ?_
    refine le_of_pow_le_pow_left₀ (by omega : 240 ≠ 0) (by positivity) ?_
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  exact region2_uniform_bound_of_params ho
    (q_den := 28) (cutNum := 101) (cutDen := 120)
    (x_base := x) (lam := lam) (eps := 1 / 200) (Q₀ := (35 : ℝ) * (10 : ℝ) ^ 15)
    (E_bd := 7 / 4) (ρ := 99 / 100)
    (by omega) hx1 hx2 hlam1 hlam_lt (by norm_num) (by norm_num) hq (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_bd hB2
    (by norm_num) (by norm_num) hcert_lo hcert_hi

end ConcreteCertificates

end LongDivisor

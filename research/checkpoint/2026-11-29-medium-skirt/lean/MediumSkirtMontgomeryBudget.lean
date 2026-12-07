import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GoldbachResearch.MediumSkirt

open Filter
open scoped Topology

/-- Transfer a dyadic count bound with base `4 * R * P * M` to Pintz's weighted
quantity. Here `P ≤ X^(7/20)` is tailored to the medium-skirt arc width. -/
private theorem weighted_count_le
    {X P R M N K a h η : ℝ} (hX : 1 ≤ X) (hR : 0 ≤ R) (hRP : R ≤ P)
    (hP : P ≤ X ^ (7 / 20 : ℝ)) (hM : 1 ≤ M) (hK : 0 ≤ K)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hbudget : (7 / 10 : ℝ) * a - 2 * h ≤ -η)
    (hcount : N ≤ K * (4 * (R * P * M)) ^ a) :
    N / M * X ^ (-2 * h) ≤ 4 * K * X ^ (-η) := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hP0 : 0 ≤ P := hR.trans hRP
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hRP0 : 0 ≤ R * P := mul_nonneg hR hP0
  have hbase : R * P ≤ X ^ (7 / 10 : ℝ) := calc
    R * P ≤ P * P := mul_le_mul_of_nonneg_right hRP hP0
    _ ≤ X ^ (7 / 20 : ℝ) * X ^ (7 / 20 : ℝ) :=
      mul_le_mul hP hP hP0 (by positivity)
    _ = _ := by rw [← Real.rpow_add hX0]; norm_num
  have hfour : (4 : ℝ) ^ a ≤ 4 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) ha1
  have hmPower : M ^ a ≤ M := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM ha1
  have hrpPower : (R * P) ^ a ≤ X ^ ((7 / 10 : ℝ) * a) := by
    rw [Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow hRP0 hbase ha0
  have hcount' : N ≤ 4 * K * X ^ ((7 / 10 : ℝ) * a) * M := calc
    N ≤ K * (4 * (R * P * M)) ^ a := hcount
    _ = K * ((4 : ℝ) ^ a * ((R * P) ^ a * M ^ a)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hRP0 hM0.le),
        Real.mul_rpow hRP0 hM0.le]
    _ ≤ K * (4 * (X ^ ((7 / 10 : ℝ) * a) * M)) := by
      gcongr
    _ = _ := by ring
  calc
    N / M * X ^ (-2 * h) ≤ (4 * K * X ^ ((7 / 10 : ℝ) * a)) * X ^ (-2 * h) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hM0).2 hcount') (by positivity)
    _ = 4 * K * X ^ ((7 / 10 : ℝ) * a - 2 * h) := by
      rw [mul_assoc, ← Real.rpow_add hX0]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hbudget) (by positivity)

/-- Montgomery's exponent saves `X^(-1/350)` throughout `1/14 ≤ h ≤ 1/2`.
The factor `K` may contain the logarithmic loss in the density estimate. -/
theorem montgomery_weighted_count_le
    {X P R M N K h : ℝ} (hX : 1 ≤ X) (hR : 0 ≤ R) (hRP : R ≤ P)
    (hP : P ≤ X ^ (7 / 20 : ℝ)) (hM : 1 ≤ M) (hK : 0 ≤ K)
    (hhLow : 1 / 14 ≤ h) (hhHigh : h ≤ 1 / 2)
    (hcount : N ≤ K * (4 * (R * P * M)) ^ (3 * h / (1 + h))) :
    N / M * X ^ (-2 * h) ≤ 4 * K * X ^ (-(1 / 350 : ℝ)) := by
  have hh : 0 ≤ h := by linarith
  have hd : 0 < 1 + h := by positivity
  have ha0 : 0 ≤ 3 * h / (1 + h) := by positivity
  have ha1 : 3 * h / (1 + h) ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have hratio : (7 / 10 : ℝ) * (3 * h / (1 + h)) ≤ (49 / 25 : ℝ) * h := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hhLow)]
  apply weighted_count_le hX hR hRP hP hM hK ha0 ha1 _ hcount
  linarith

/-- Use the density bound at its original conductor and height parameters.
The dyadic block has `D ≤ 2R` and `T ≤ P M / R`. -/
theorem montgomery_dyadic_count_le
    {X P R M D T N K h : ℝ} (hX : 1 ≤ X) (hR : 0 < R) (hRP : R ≤ P)
    (hP : P ≤ X ^ (7 / 20 : ℝ)) (hM : 1 ≤ M) (hK : 0 ≤ K)
    (hhLow : 1 / 14 ≤ h) (hhHigh : h ≤ 1 / 2)
    (hD₀ : 0 ≤ D) (hD : D ≤ 2 * R) (hT₀ : 0 ≤ T) (hT : T ≤ P * M / R)
    (hcount : N ≤ K * (D ^ 2 * T) ^ (3 * h / (1 + h))) :
    N / M * X ^ (-2 * h) ≤ 4 * K * X ^ (-(1 / 350 : ℝ)) := by
  have hh : 0 ≤ h := by linarith
  have hbase : D ^ 2 * T ≤ 4 * (R * P * M) := calc
    _ ≤ (2 * R) ^ 2 * (P * M / R) := by gcongr
    _ = _ := by field_simp [hR.ne']; ring
  apply montgomery_weighted_count_le hX hR.le hRP hP hM hK hhLow hhHigh
  exact hcount.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hbase (by positivity)) hK)

/-- In the band next to the critical line, the elementary zero count with
exponent one already suffices. This also covers `h = 1/2`. -/
theorem elementary_weighted_count_le
    {X P R M N K h : ℝ} (hX : 1 ≤ X) (hR : 0 ≤ R) (hRP : R ≤ P)
    (hP : P ≤ X ^ (7 / 20 : ℝ)) (hM : 1 ≤ M) (hK : 0 ≤ K) (hh : 3 / 8 ≤ h)
    (hcount : N ≤ K * (4 * (R * P * M))) :
    N / M * X ^ (-2 * h) ≤ 4 * K * X ^ (-(1 / 20 : ℝ)) := by
  apply weighted_count_le hX hR hRP hP hM hK (a := 1) zero_le_one le_rfl
  · linarith
  · simpa only [Real.rpow_one] using hcount

/-- The actual radius numerator is eventually below the cutoff used above. -/
theorem eventually_width_le :
    ∀ᶠ n : ℕ in atTop,
      ((256 * ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ * (Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ)
        ≤ (n : ℝ) ^ (7 / 20 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hlogSmall := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 240 : ℝ))).comp_tendsto ht
  have hsmall := hlogSmall.bound (show 0 < Real.log 2 / 16 by positivity)
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℕ)] with n hlog hn
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) ≤ n := by positivity
  have hn_pos : 0 < (n : ℝ) := by linarith
  change ‖Real.log ((n : ℝ) + 2)‖ ≤ Real.log 2 / 16 * ‖((n : ℝ) + 2) ^ (1 / 240 : ℝ)‖ at hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_nonneg (by positivity)] at hlog
  have hnat : (Nat.log 2 (n + 2) : ℝ) ≤ ((n : ℝ) + 2) ^ (1 / 240 : ℝ) / 16 := by
    refine (Real.natLog_le_logb (n + 2) 2).trans ?_
    rw [Real.logb, Nat.cast_add, Nat.cast_ofNat]
    apply (div_le_iff₀ hlog2).2
    linarith only [hlog]
  have hlogPow : 256 * (Nat.log 2 (n + 2) : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ (1 / 120 : ℝ) := calc
    _ ≤ 256 * ((((n : ℝ) + 2) ^ (1 / 240 : ℝ)) / 16) ^ 2 := by gcongr
    _ = _ := by
      rw [div_pow, show (16 : ℝ) ^ 2 = 256 by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) + 2)]
      norm_num
      ring
  have hshift : ((n : ℝ) + 2) ^ (1 / 120 : ℝ) ≤ (n : ℝ) ^ (1 / 60 : ℝ) := calc
    _ ≤ ((n : ℝ) ^ (2 : ℕ)) ^ (1 / 120 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      nlinarith [mul_nonneg (sub_nonneg.mpr hn₂) (show 0 ≤ (n : ℝ) + 1 by positivity)]
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn₀]; norm_num
  have hfloor : (↑⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Nat.floor_le (by positivity)
  push_cast
  calc
    _ = (↑⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (256 * (Nat.log 2 (n + 2) : ℝ) ^ 2) := by ring
    _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 60 : ℝ) := by
      exact mul_le_mul hfloor (hlogPow.trans hshift) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn_pos]; norm_num

/-- A power-saving bound, with any fixed logarithmic loss, supplies the exact
small-energy budget used in the transfer from the zero model to the skirt. -/
theorem eventually_small_energy_of_power_bound
    {F : ℕ → ℝ} {C η : ℝ} (hC : 0 < C) (hη : 0 < η) (k : ℕ)
    (hF : ∀ᶠ n : ℕ in atTop, Even n →
      F n ≤ C * Real.log (n : ℝ) ^ k * (n : ℝ) ^ (1 - η)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Even n →
      F n ≤ δ * (n : ℝ) / (1 + Real.log (n : ℝ)) := by
  intro δ hδ
  have hLogT : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hGrowth := (isLittleO_log_rpow_rpow_atTop ((k + 1 : ℕ) : ℝ) hη).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hBudget := hGrowth.bound (show 0 < δ / (2 * C) by positivity)
  filter_upwards [hF, hBudget, hLogT.eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 : ℕ)]
    with n hBound hSmall hLog hn hnEven
  have hlog0 : 0 ≤ Real.log (n : ℝ) := zero_le_one.trans hLog
  have hden : 0 < 1 + Real.log (n : ℝ) := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  change ‖Real.log (n : ℝ) ^ ((k + 1 : ℕ) : ℝ)‖ ≤
    δ / (2 * C) * ‖(n : ℝ) ^ η‖ at hSmall
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hSmall
  apply (le_div_iff₀ hden).2
  calc
    F n * (1 + Real.log (n : ℝ)) ≤
        (C * Real.log (n : ℝ) ^ k * (n : ℝ) ^ (1 - η)) * (2 * Real.log (n : ℝ)) := by
      exact mul_le_mul (hBound hnEven) (by linarith) hden.le (by positivity)
    _ = 2 * C * (n : ℝ) ^ (1 - η) * Real.log (n : ℝ) ^ (k + 1) := by
      rw [pow_succ]
      ring
    _ ≤ 2 * C * (n : ℝ) ^ (1 - η) * (δ / (2 * C) * (n : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left hSmall (by positivity)
    _ = δ * ((n : ℝ) ^ (1 - η) * (n : ℝ) ^ η) := by field_simp [hC.ne']
    _ = δ * (n : ℝ) := by
      rw [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one]

end GoldbachResearch.MediumSkirt

#print axioms GoldbachResearch.MediumSkirt.montgomery_weighted_count_le
#print axioms GoldbachResearch.MediumSkirt.montgomery_dyadic_count_le
#print axioms GoldbachResearch.MediumSkirt.elementary_weighted_count_le
#print axioms GoldbachResearch.MediumSkirt.eventually_width_le
#print axioms GoldbachResearch.MediumSkirt.eventually_small_energy_of_power_bound

import Lib.GroupScheme.Tate.LeadingCoefficient
import Mathlib

/-!
# The endomorphism `[π]` in scaled coordinates

Source: `h1-full-proof-audit.md`, §3, lines 103–116 (node H1.C3b-2b): "Assign weight
`rho_s + i/e` … the minimum nonlinear weight is `rho_s + d_s/e`, attained only by
`X_(prev(s),0)^(p^g_s)`", and the passage to the scaled variables `X_(s,i) = t_s π^i Y_(s,i)`.

Setting: `p ≥ 2`, `h ≥ 1` rows of lengths `d s`, ramification index `ram`, radii
`ρ = radius p h (d / ram)`, an ultrametric normed field `K`, `π0 : K` of norm `p ^ (-1 / ram)` and
`t s : K` of norm `p ^ (-ρ s)`. The family `P x` is the family of coordinate series of `[π]` in
the parameters `X_(s,i)`. With `lam (s, i) = t s * π0 ^ i` and `X_x = lam x · Y_x`, the series of
`[π]` in the variables `Y` are `scaled x = (lam x)⁻¹ · P x (lam · Y)`.

* `scaled_eq` (S1): `scaled x = π0 · (∑ k, linMat x k · Y_k + nonlin x)`, where `nonlin x` has no
  terms of degree at most one.
* `norm_prod_lam` (S2): the norm of the monomial `lam ^ a` is `p ^ (-weight a)`.
* `norm_coeff_nonlin_le`, `norm_coeff_nonlin_le_one`, `norm_coeff_nonlin_lt_one_of_lt`,
  `norm_coeff_nonlin_lt_one_of_ne`, `norm_coeff_nonlin_pow_prev` (S3): the coefficients of
  `nonlin x` have norm at most one; below one unless `x` is last in its row and the monomial is
  `Y_(prev,0) ^ (p ^ g)`, where the norm is that of the coefficient of `P x`.
* `linMat_of_lt`, `linMat_eq_zero_of_ne`, `norm_linMat_le_one`, `norm_linMat_last_zero` (S4): the
  linear part is, row by row, a companion matrix with entries of norm at most one and a unit in
  the corner.
* `linMat_mulVec_surjective` (S5): the linear part is surjective on vectors of norm at most one.
* `mulVec_eq_consequences` (S6): what `linMat *ᵥ v = w` says about `v`.
-/

open Finset MvPowerSeries

open Tate.CarryWeightMinimum Tate.LeadingCoefficient

open scoped Matrix

namespace Tate.ScaledMulPi

/-! ### Coordinates in a row -/

section Coordinates

variable {h : ℕ} {d : ℕ → ℕ}

/-- Two coordinates with the same row and the same second index are equal. -/
theorem coord_ext {x y : Coord h d} (h1 : (x.1 : ℕ) = y.1) (h2 : (x.2 : ℕ) = y.2) : x = y := by
  obtain ⟨⟨s, hs⟩, ⟨i, hi⟩⟩ := x
  obtain ⟨⟨s', hs'⟩, ⟨i', hi'⟩⟩ := y
  change s = s' at h1
  change i = i' at h2
  subst h1
  subst h2
  rfl

/-- The coordinate in the row of `x` with second index `i` (it is `x` itself when `i` is not
below the length of the row). -/
def inRow (x : Coord h d) (i : ℕ) : Coord h d :=
  if hi : i < d x.1 then ⟨x.1, ⟨i, hi⟩⟩ else x

/-- The coordinate `inRow x i` lies in the row of `x`. -/
theorem inRow_fst (x : Coord h d) (i : ℕ) : ((inRow x i).1 : ℕ) = x.1 := by
  unfold inRow
  split_ifs <;> rfl

/-- The second index of `inRow x i` is `i`, when `i` is below the length of the row. -/
theorem inRow_snd (x : Coord h d) {i : ℕ} (hi : i < d x.1) : ((inRow x i).2 : ℕ) = i := by
  have h1 : inRow x i = ⟨x.1, ⟨i, hi⟩⟩ := dite_eq_left hi
  rw [h1]

end Coordinates

/-! ### The scaled series, its linear part and its non-linear part -/

section Definitions

variable {h : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]

/-- The scaling factor `t_s π0 ^ i` of the coordinate `(s, i)`. -/
noncomputable def lam (t : ℕ → K) (π0 : K) (x : Coord h d) : K := t (x.1 : ℕ) * π0 ^ (x.2 : ℕ)

/-- The coordinate series of `[π]` in the scaled variables `Y_x`, where `X_x = lam x · Y_x`:
the series `(lam x)⁻¹ · P x (lam · Y)`. -/
noncomputable def scaled (t : ℕ → K) (π0 : K) (P : Coord h d → MvPowerSeries (Coord h d) K)
    (x : Coord h d) : MvPowerSeries (Coord h d) K :=
  C (lam t π0 x)⁻¹ * rescale (lam t π0) (P x)

/-- The matrix of the linear part of the scaled series, divided by `π0`. -/
noncomputable def linMat (t : ℕ → K) (π0 : K) (P : Coord h d → MvPowerSeries (Coord h d) K) :
    Matrix (Coord h d) (Coord h d) K :=
  fun x y ↦ π0⁻¹ * coeff (Finsupp.single y 1) (scaled t π0 P x)

/-- The part of degree at least two of the scaled series, divided by `π0`. -/
noncomputable def nonlin (t : ℕ → K) (π0 : K) (P : Coord h d → MvPowerSeries (Coord h d) K)
    (x : Coord h d) : MvPowerSeries (Coord h d) K :=
  fun a ↦ if a.degree ≤ 1 then 0 else π0⁻¹ * coeff a (scaled t π0 P x)

/-- The coefficients of the scaled series. -/
theorem coeff_scaled (t : ℕ → K) (π0 : K) (P : Coord h d → MvPowerSeries (Coord h d) K)
    (x : Coord h d) (a : Coord h d →₀ ℕ) :
    coeff a (scaled t π0 P x) =
      (lam t π0 x)⁻¹ * ((a.prod fun y n ↦ lam t π0 y ^ n) * coeff a (P x)) := by
  unfold scaled
  rw [coeff_C_mul, coeff_rescale]

/-- The entries of the linear part, by definition. -/
theorem linMat_apply (t : ℕ → K) (π0 : K) (P : Coord h d → MvPowerSeries (Coord h d) K)
    (x y : Coord h d) :
    linMat t π0 P x y = π0⁻¹ * coeff (Finsupp.single y 1) (scaled t π0 P x) := rfl

/-- The entries of the linear part in terms of the linear coefficients of `P`. -/
theorem linMat_eq (t : ℕ → K) (π0 : K) (P : Coord h d → MvPowerSeries (Coord h d) K)
    (x y : Coord h d) :
    linMat t π0 P x y =
      π0⁻¹ * ((lam t π0 x)⁻¹ * (lam t π0 y * coeff (Finsupp.single y 1) (P x))) := by
  rw [linMat_apply, coeff_scaled, Finsupp.prod_single_index
    (h := fun (y : Coord h d) (n : ℕ) ↦ lam t π0 y ^ n) (pow_zero _), pow_one]

/-- The coefficients of the non-linear part, by definition. -/
theorem coeff_nonlin (t : ℕ → K) (π0 : K) (P : Coord h d → MvPowerSeries (Coord h d) K)
    (x : Coord h d) (a : Coord h d →₀ ℕ) :
    coeff a (nonlin t π0 P x) =
      if a.degree ≤ 1 then 0 else π0⁻¹ * coeff a (scaled t π0 P x) := rfl

/-- **(S1)** The non-linear part has no terms of degree at most one. -/
theorem coeff_nonlin_of_degree_le_one (t : ℕ → K) (π0 : K)
    (P : Coord h d → MvPowerSeries (Coord h d) K) (x : Coord h d) {a : Coord h d →₀ ℕ}
    (ha : a.degree ≤ 1) : coeff a (nonlin t π0 P x) = 0 := by
  rw [coeff_nonlin, ite_eq_left ha]

/-- The coefficients of degree at least two of the non-linear part. -/
theorem coeff_nonlin_of_two_le (t : ℕ → K) (π0 : K)
    (P : Coord h d → MvPowerSeries (Coord h d) K) (x : Coord h d) {a : Coord h d →₀ ℕ}
    (ha : 2 ≤ a.degree) :
    coeff a (nonlin t π0 P x) =
      π0⁻¹ * ((lam t π0 x)⁻¹ * ((a.prod fun y n ↦ lam t π0 y ^ n) * coeff a (P x))) := by
  rw [coeff_nonlin, ite_eq_right (by omega), coeff_scaled]

/-- **(S1)** If the series `P x` have no constant term, the scaled series is `π0` times the sum
of its linear part `∑ k, linMat x k · Y_k` and its non-linear part. -/
theorem scaled_eq (t : ℕ → K) {π0 : K} (hπ0 : π0 ≠ 0)
    (P : Coord h d → MvPowerSeries (Coord h d) K) (hconst : ∀ x, constantCoeff (P x) = 0)
    (x : Coord h d) :
    scaled t π0 P x = C π0 * ((∑ k, C (linMat t π0 P x k) * X k) + nonlin t π0 P x) := by
  classical
  ext a
  rw [coeff_C_mul, map_add, map_sum]
  simp_rw [coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero]
  by_cases ha : a.degree ≤ 1
  · rw [coeff_nonlin_of_degree_le_one _ _ _ _ ha, add_zero]
    by_cases ha0 : a = 0
    · subst ha0
      rw [Finset.sum_eq_zero, mul_zero, coeff_scaled, coeff_zero_eq_constantCoeff_apply, hconst,
        mul_zero, mul_zero]
      intro k _
      rw [ite_eq_right]
      intro hk
      have h1 := DFunLike.congr_fun hk k
      rw [Finsupp.single_eq_same] at h1
      simp at h1
    · obtain ⟨y, rfl⟩ := eq_single_of_sum_le_one a (by rw [← Finsupp.degree_eq_sum]; exact ha) ha0
      rw [Finset.sum_eq_single y, ite_eq_left rfl, linMat_apply, mul_inv_cancel_left₀ hπ0]
      · intro k _ hk
        rw [ite_eq_right]
        intro heq
        exact hk (Finsupp.single_left_injective one_ne_zero heq).symm
      · intro hy
        exact absurd (mem_univ y) hy
  · have h0 : ∑ k, (if a = Finsupp.single k 1 then linMat t π0 P x k else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ ha ?_
      rw [hk, Finsupp.degree_single]
    rw [h0, zero_add, coeff_nonlin, ite_eq_right ha, mul_inv_cancel_left₀ hπ0]

end Definitions

/-! ### Norms -/

section Norms

variable {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]

/-- A uniformiser of norm `p ^ (-1 / ram)` has positive norm. -/
theorem norm_pi_pos (hp : 2 ≤ p) {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ)))) :
    0 < ‖π0‖ := by
  rw [hπ]
  exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < p)) _

/-- A uniformiser of norm `p ^ (-1 / ram)` has norm at most one. -/
theorem norm_pi_le_one (hp : 2 ≤ p) {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ)))) :
    ‖π0‖ ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  rw [hπ]
  exact Real.rpow_le_one_of_one_le_of_nonpos hp1
    (neg_nonpos.mpr (div_nonneg zero_le_one (Nat.cast_nonneg _)))

/-- A uniformiser of norm `p ^ (-1 / ram)`, `ram ≥ 1`, has norm below one. -/
theorem norm_pi_lt_one (hp : 2 ≤ p) (hram : 0 < ram) {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ)))) : ‖π0‖ < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hr : (0 : ℝ) < (ram : ℝ) := by exact_mod_cast hram
  rw [hπ]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr (one_div_pos.mpr hr))

/-- The scaling factors `t s` of the occupied rows are non-zero. -/
theorem t_ne_zero (hp : 2 ≤ p) {t : ℕ → K}
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {s : ℕ} (hs : s < h) (hd : 0 < d s) : t s ≠ 0 := by
  refine norm_pos_iff.mp ?_
  rw [ht s hs hd]
  exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < p)) _

/-- The scaling factor of a coordinate is non-zero. -/
theorem lam_ne_zero (hp : 2 ≤ p) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (x : Coord h d) : lam t π0 x ≠ 0 :=
  mul_ne_zero (t_ne_zero hp ht x.1.isLt (Fin.pos x.2))
    (pow_ne_zero _ (norm_pos_iff.mp (norm_pi_pos hp hπ)))

/-- The scaling factor of the coordinate `(s, i)` has norm `p ^ (-(ρ s + i / ram))`. -/
theorem norm_lam (hp : 2 ≤ p) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (x : Coord h d) :
    ‖lam t π0 x‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) +
      ((x.2 : ℕ) : ℚ) * (1 / (ram : ℚ)) : ℚ) : ℝ)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  unfold lam
  rw [norm_mul, norm_pow, hπ, ht _ x.1.isLt (Fin.pos x.2), ← Real.rpow_natCast,
    ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
  congr 1
  push_cast
  ring

/-- **(S2)** The monomial `lam ^ a` in the scaling factors has norm `p ^ (-weight a)`, for the
weight `ρ s + i / ram` of the coordinate `(s, i)` (audit §3, line 104). -/
theorem norm_prod_lam (hp : 2 ≤ p) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (a : Coord h d →₀ ℕ) :
    ‖a.prod fun y n ↦ lam t π0 y ^ n‖ =
      (p : ℝ) ^ (-((coordWeight h d (New.CarryWeight.radius p h (rowCost d ram))
        (1 / (ram : ℚ)) (toFamily d a) : ℚ) : ℝ)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [coordWeight_toFamily, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), norm_prod]
  push_cast
  rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp0]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [norm_pow, norm_lam hp hπ ht x, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  congr 1
  push_cast
  ring

/-- Collecting powers of a positive real number: the computation behind the norm of a
non-linear coefficient. -/
theorem rpow_collect {b : ℝ} (hb : 0 < b) (u A W E c : ℝ) (n : ℕ)
    (hE : u + A - W = -E + -u * (n : ℝ)) :
    (b ^ (-u))⁻¹ * ((b ^ (-A))⁻¹ * (b ^ (-W) * c)) = c * b ^ (-E) * (b ^ (-u)) ^ n := by
  rw [← Real.rpow_neg hb.le, ← Real.rpow_neg hb.le, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  have h1 : b ^ (- -u) * (b ^ (- -A) * b ^ (-W)) = b ^ (-E) * b ^ (-u * (n : ℝ)) := by
    rw [← Real.rpow_add hb, ← Real.rpow_add hb, ← Real.rpow_add hb]
    congr 1
    linarith
  linear_combination c * h1

/-- The norm of a coefficient of degree at least two of the non-linear part at the coordinate
`x = (s, i)`: the norm of the coefficient of `P x`, times `p ^ (-(weight a - ρ s - d s / ram))`,
times `‖π0‖ ^ (d s - i - 1)`. -/
theorem norm_coeff_nonlin_eq (hp : 2 ≤ p) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (P : Coord h d → MvPowerSeries (Coord h d) K) (x : Coord h d) {a : Coord h d →₀ ℕ}
    (h2 : 2 ≤ a.degree) :
    ‖coeff a (nonlin t π0 P x)‖ = ‖coeff a (P x)‖ *
      (p : ℝ) ^ (-((coordWeight h d (New.CarryWeight.radius p h (rowCost d ram))
        (1 / (ram : ℚ)) (toFamily d a) -
          (New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) + rowCost d ram (x.1 : ℕ)) : ℚ) :
            ℝ)) *
      ‖π0‖ ^ (d x.1 - (x.2 : ℕ) - 1) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (x.2.isLt : (x.2 : ℕ) + 1 ≤ d x.1)
  have hn' : d x.1 - (x.2 : ℕ) - 1 = n := by omega
  have hd : ((d x.1 : ℕ) : ℚ) = ((x.2 : ℕ) : ℚ) + 1 + (n : ℚ) := by exact_mod_cast hn
  have hcost : rowCost d ram (x.1 : ℕ) =
      ((x.2 : ℕ) : ℚ) * (1 / (ram : ℚ)) + 1 / (ram : ℚ) + (n : ℚ) * (1 / (ram : ℚ)) := by
    unfold rowCost
    rw [hd]
    ring
  rw [coeff_nonlin_of_two_le _ _ _ _ h2, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv,
    norm_lam hp hπ ht, norm_prod_lam hp hπ ht, hn', hπ]
  refine rpow_collect hp0 _ _ _ _ _ n ?_
  rw [hcost]
  push_cast
  ring

/-- **(S3)** The coefficients of the non-linear part at the coordinate `(s, i)` have norm at most
`‖π0‖ ^ (d s - i - 1)`: a non-linear monomial of the character of the row `s` has weight at
least `ρ s + d s / ram` (audit §3, lines 105–107). -/
theorem norm_coeff_nonlin_le (hp : 2 ≤ p) (hh : 0 < h) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {P : Coord h d → MvPowerSeries (Coord h d) K} (hint : ∀ x a, ‖coeff a (P x)‖ ≤ 1)
    (hchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (x : Coord h d) (a : Coord h d →₀ ℕ) :
    ‖coeff a (nonlin t π0 P x)‖ ≤ ‖π0‖ ^ (d x.1 - (x.2 : ℕ) - 1) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  by_cases ha : a.degree ≤ 1
  · rw [coeff_nonlin_of_degree_le_one _ _ _ _ ha, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  have h2 : 2 ≤ a.degree := by omega
  rw [norm_coeff_nonlin_eq hp hπ ht P x h2]
  by_cases hc : coeff a (P x) = 0
  · rw [hc, norm_zero, zero_mul, zero_mul]
    exact pow_nonneg (norm_nonneg _) _
  have hW := radius_add_le_coordWeight hp hh d ram x.1.isLt (toFamily d a)
    (by rw [sum_rowSum_toFamily, ← Finsupp.degree_eq_sum]; exact h2) (hchar x a hc)
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
    ((mul_le_mul (hint x a) (Real.rpow_le_one_of_one_le_of_nonpos hp1
      (neg_nonpos.mpr (Rat.cast_nonneg.mpr (sub_nonneg.mpr hW))))
      (Real.rpow_nonneg hp0.le _) zero_le_one).trans_eq (mul_one 1))

/-- **(S3)** The coefficients of the non-linear part have norm at most one. -/
theorem norm_coeff_nonlin_le_one (hp : 2 ≤ p) (hh : 0 < h) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {P : Coord h d → MvPowerSeries (Coord h d) K} (hint : ∀ x a, ‖coeff a (P x)‖ ≤ 1)
    (hchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (x : Coord h d) (a : Coord h d →₀ ℕ) : ‖coeff a (nonlin t π0 P x)‖ ≤ 1 :=
  (norm_coeff_nonlin_le hp hh hπ ht hint hchar x a).trans
    (pow_le_one₀ (norm_nonneg _) (norm_pi_le_one hp hπ))

/-- **(S3)** At a coordinate `(s, i)` that is not the last of its row, the coefficients of the
non-linear part have norm below one. -/
theorem norm_coeff_nonlin_lt_one_of_lt (hp : 2 ≤ p) (hh : 0 < h) (hram : 0 < ram) {t : ℕ → K}
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {P : Coord h d → MvPowerSeries (Coord h d) K} (hint : ∀ x a, ‖coeff a (P x)‖ ≤ 1)
    (hchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (x : Coord h d) (hx : (x.2 : ℕ) + 1 < d x.1) (a : Coord h d →₀ ℕ) :
    ‖coeff a (nonlin t π0 P x)‖ < 1 :=
  lt_of_le_of_lt (norm_coeff_nonlin_le hp hh hπ ht hint hchar x a)
    (pow_lt_one₀ (norm_nonneg _) (norm_pi_lt_one hp hram hπ) (by omega))

/-- **(S3)** Let `x` be the last coordinate of the occupied row `j`, and let the previous
occupied row `i₀ = (j + h - g % h) % h` lie `g` steps before `j`. A coefficient of the non-linear
part at `x` at a monomial other than `Y_(i₀,0) ^ (p ^ g)` has norm below one
(audit §3, lines 107–109). -/
theorem norm_coeff_nonlin_lt_one_of_ne (hp : 2 ≤ p) (hh : 0 < h) (hram : 0 < ram) {t : ℕ → K}
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {P : Coord h d → MvPowerSeries (Coord h d) K} (hint : ∀ x a, ‖coeff a (P x)‖ ≤ 1)
    (hchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    {j : ℕ} (hdj : 0 < d j) {g : ℕ} (hg1 : 1 ≤ g) (hgh : g ≤ h)
    (hd0 : 0 < d ((j + h - g % h) % h))
    (hun : ∀ k, 0 < k → k < g → d (((j + h - g % h) % h + k) % h) = 0)
    (x : Coord h d) (hxj : (x.1 : ℕ) = j) (hx2 : (x.2 : ℕ) + 1 = d j) (a : Coord h d →₀ ℕ)
    (hne : a ≠ Finsupp.single (coord d (Nat.mod_lt _ hh) hd0) (p ^ g)) :
    ‖coeff a (nonlin t π0 P x)‖ < 1 := by
  subst hxj
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  by_cases ha : a.degree ≤ 1
  · rw [coeff_nonlin_of_degree_le_one _ _ _ _ ha, norm_zero]
    exact one_pos
  have h2 : 2 ≤ a.degree := by omega
  have hn : d x.1 - (x.2 : ℕ) - 1 = 0 := by omega
  rw [norm_coeff_nonlin_eq hp hπ ht P x h2, hn, pow_zero, mul_one]
  by_cases hc : coeff a (P x) = 0
  · rw [hc, norm_zero, zero_mul]
    exact one_pos
  have hW := lt_coordWeight_of_ne hp hh hram x.1.isLt hdj hg1 hgh hd0 hun a
    (by rw [sum_rowSum_toFamily, ← Finsupp.degree_eq_sum]; exact h2) (hchar x a hc) hne
  exact lt_of_le_of_lt (mul_le_of_le_one_left (Real.rpow_nonneg hp0.le _) (hint x a))
    (Real.rpow_lt_one_of_one_lt_of_neg hp1
      (neg_lt_zero.mpr (Rat.cast_pos.mpr (sub_pos.mpr hW))))

/-- **(S3)** Let `x` be the last coordinate of the row `j`, and let the previous occupied row
`i₀ = (j + h - g % h) % h` lie `g` steps before `j`. The coefficient of the non-linear part at
`x` at the monomial `Y_(i₀,0) ^ (p ^ g)` has the norm of the coefficient of `X_(i₀,0) ^ (p ^ g)`
in `P x`: this monomial has weight exactly `ρ j + d j / ram`. -/
theorem norm_coeff_nonlin_pow_prev (hp : 2 ≤ p) (hh : 0 < h) (hram : 0 < ram) {t : ℕ → K}
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (P : Coord h d → MvPowerSeries (Coord h d) K)
    {j : ℕ} {g : ℕ} (hg1 : 1 ≤ g) (hgh : g ≤ h)
    (hd0 : 0 < d ((j + h - g % h) % h))
    (hun : ∀ k, 0 < k → k < g → d (((j + h - g % h) % h + k) % h) = 0)
    (x : Coord h d) (hxj : (x.1 : ℕ) = j) (hx2 : (x.2 : ℕ) + 1 = d j) :
    ‖coeff (Finsupp.single (coord d (Nat.mod_lt _ hh) hd0) (p ^ g)) (nonlin t π0 P x)‖ =
      ‖coeff (Finsupp.single (coord d (Nat.mod_lt _ hh) hd0) (p ^ g)) (P x)‖ := by
  classical
  subst hxj
  have hpg : 2 ≤ p ^ g := by
    have h1 : p ^ 1 ≤ p ^ g := Nat.pow_le_pow_right (by omega) hg1
    rw [pow_one] at h1
    omega
  have hi₀ : ((x.1 : ℕ) + h - g % h) % h < h := Nat.mod_lt _ hh
  have h2 : 2 ≤ (Finsupp.single (coord d hi₀ hd0) (p ^ g)).degree := by
    rw [Finsupp.degree_single]
    exact hpg
  have hn : d x.1 - (x.2 : ℕ) - 1 = 0 := by omega
  have hq := pow_mul_prev hh (New.CarryWeight.radius p h (rowCost d ram)) (rowCost d ram)
    (fun i _ ↦ New.CarryWeight.mul_radius hp hh _ i) x.1.isLt hg1 hgh
    (fun k hk0 hkg ↦ (rowCost_eq_zero_iff d hram _).mpr (hun k hk0 hkg))
  have hc1 : (((coord d hi₀ hd0 : Coord h d).1 : ℕ)) = ((x.1 : ℕ) + h - g % h) % h := rfl
  have hc2 : (((coord d hi₀ hd0 : Coord h d).2 : ℕ)) = 0 := rfl
  have hW : coordWeight h d (New.CarryWeight.radius p h (rowCost d ram)) (1 / (ram : ℚ))
      (toFamily d (Finsupp.single (coord d hi₀ hd0) (p ^ g))) =
      New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) + rowCost d ram (x.1 : ℕ) := by
    rw [coordWeight_toFamily, Finset.sum_eq_single (coord d hi₀ hd0), Finsupp.single_eq_same,
      ← hq, hc2, hc1]
    · push_cast
      ring
    · intro y _ hy
      rw [Finsupp.single_apply, ite_eq_right (Ne.symm hy), Nat.cast_zero, zero_mul]
    · intro hnot
      exact absurd (mem_univ _) hnot
  rw [norm_coeff_nonlin_eq hp hπ ht P x h2, hW, sub_self, hn, pow_zero, mul_one, Rat.cast_zero,
    neg_zero, Real.rpow_zero, mul_one]

/-! ### The linear part -/

/-- **(S4)** At a coordinate `(s, i)` that is not the last of its row, the row of the linear part
is the unit vector at `(s, i + 1)`. -/
theorem linMat_of_lt (hp : 2 ≤ p) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {P : Coord h d → MvPowerSeries (Coord h d) K}
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (x y : Coord h d) (hx : (x.2 : ℕ) + 1 < d x.1) :
    linMat t π0 P x y = if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0 := by
  rw [linMat_eq, hshift x y hx]
  split_ifs with hy
  · have hπ0 : π0 ≠ 0 := norm_pos_iff.mp (norm_pi_pos hp hπ)
    have hl : lam t π0 y = lam t π0 x * π0 := by
      unfold lam
      rw [mul_assoc, ← pow_succ, ← hy.2]
      exact congrArg (fun s ↦ t s * π0 ^ (y.2 : ℕ)) hy.1
    rw [hl, mul_one, inv_mul_cancel_left₀ (lam_ne_zero hp hπ ht x), inv_mul_cancel₀ hπ0]
  · rw [mul_zero, mul_zero, mul_zero]

/-- **(S4)** The linear part does not mix rows: a linear monomial `X_y` has the character of the
row of `y`. -/
theorem linMat_eq_zero_of_ne (hp : 2 ≤ p) (t : ℕ → K) (π0 : K)
    {P : Coord h d → MvPowerSeries (Coord h d) K}
    (hchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (x y : Coord h d) (hy : (y.1 : ℕ) ≠ x.1) : linMat t π0 P x y = 0 := by
  classical
  have hc : coeff (Finsupp.single y 1) (P x) = 0 := by
    by_contra hc
    have hdvd := hchar x _ hc
    have hchr : ∑ z : Coord h d,
        ((Finsupp.single y 1 : Coord h d →₀ ℕ) z : ℤ) * (p : ℤ) ^ (z.1 : ℕ) =
        (p : ℤ) ^ (y.1 : ℕ) := by
      rw [Finset.sum_eq_single y (fun z _ hz ↦ by
        rw [Finsupp.single_apply, ite_eq_right (Ne.symm hz), Nat.cast_zero, zero_mul])
        (fun hnot ↦ absurd (Finset.mem_univ y) hnot), Finsupp.single_eq_same, Nat.cast_one,
        one_mul]
    rw [character_toFamily, hchr] at hdvd
    exact hy (eq_of_dvd_pow_sub_pow hp y.1.isLt x.1.isLt hdvd)
  rw [linMat_eq, hc, mul_zero, mul_zero, mul_zero]

/-- A cancellation in a field: `q⁻¹ (τ A)⁻¹ (τ B c) C = c` when `A q = B C`. -/
theorem cancel_aux {q τ A : ℝ} (hq : q ≠ 0) (hτ : τ ≠ 0) (hA : A ≠ 0) (B C c : ℝ)
    (hABC : A * q = B * C) : q⁻¹ * ((τ * A)⁻¹ * (τ * B * c)) * C = c := by
  have h1 : q⁻¹ * ((τ * A)⁻¹ * (τ * B * c)) * C = (q⁻¹ * q) * (A⁻¹ * A) * (τ⁻¹ * τ) * c := by
    rw [mul_inv]
    linear_combination (-(q⁻¹ * A⁻¹ * τ⁻¹ * τ * c)) * hABC
  rw [h1, inv_mul_cancel₀ hq, inv_mul_cancel₀ hA, inv_mul_cancel₀ hτ, one_mul, one_mul, one_mul]

/-- At the last coordinate `x = (s, d s - 1)` of a row and a coordinate `y = (s, k)` of the same
row, the entry of the linear part times `‖π0‖ ^ (d s - k)` has the norm of the linear coefficient
of `P x` at `y`. -/
theorem norm_linMat_mul_pow (hp : 2 ≤ p) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (P : Coord h d → MvPowerSeries (Coord h d) K) (x y : Coord h d)
    (hx : (x.2 : ℕ) + 1 = d x.1) (hy : (y.1 : ℕ) = x.1) :
    ‖linMat t π0 P x y‖ * ‖π0‖ ^ (d x.1 - (y.2 : ℕ)) = ‖coeff (Finsupp.single y 1) (P x)‖ := by
  have hq := norm_pi_pos hp hπ
  have hτ : ‖t (y.1 : ℕ)‖ = ‖t (x.1 : ℕ)‖ := congrArg (fun s ↦ ‖t s‖) hy
  have hτ0 : ‖t (x.1 : ℕ)‖ ≠ 0 := norm_ne_zero_iff.mpr (t_ne_zero hp ht x.1.isLt (Fin.pos x.2))
  have hdy : d y.1 = d x.1 := congrArg d hy
  have hylt := y.2.isLt
  rw [linMat_eq]
  unfold lam
  simp only [norm_mul, norm_inv, norm_pow]
  rw [hτ]
  refine cancel_aux hq.ne' hτ0 (pow_ne_zero _ hq.ne') _ _ _ ?_
  rw [← pow_succ, ← pow_add]
  congr 1
  omega

/-- **(S4)** The entries of the linear part have norm at most one. -/
theorem norm_linMat_le_one (hp : 2 ≤ p) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {P : Coord h d → MvPowerSeries (Coord h d) K}
    (hchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (x y : Coord h d) : ‖linMat t π0 P x y‖ ≤ 1 := by
  by_cases hy : (y.1 : ℕ) = x.1
  swap
  · rw [linMat_eq_zero_of_ne hp t π0 hchar x y hy, norm_zero]
    exact zero_le_one
  by_cases hx : (x.2 : ℕ) + 1 < d x.1
  · rw [linMat_of_lt hp hπ ht hshift x y hx]
    split_ifs
    · rw [norm_one]
    · rw [norm_zero]
      exact zero_le_one
  · have hx' : (x.2 : ℕ) + 1 = d x.1 := by
      have hxlt := x.2.isLt
      omega
    have h2 := hlast x y hx' hy
    rw [← norm_linMat_mul_pow hp hπ ht P x y hx' hy] at h2
    exact le_of_mul_le_mul_right (by rwa [one_mul]) (pow_pos (norm_pi_pos hp hπ) _)

/-- **(S4)** At the last coordinate of a row, the entry of the linear part at the first
coordinate of the same row has norm one (the constant term of the minimal polynomial of the
conjugates of `π` has valuation `d s / ram`). -/
theorem norm_linMat_last_zero (hp : 2 ≤ p) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {P : Coord h d → MvPowerSeries (Coord h d) K}
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (x y : Coord h d) (hx : (x.2 : ℕ) + 1 = d x.1) (hy : (y.1 : ℕ) = x.1)
    (hy0 : (y.2 : ℕ) = 0) : ‖linMat t π0 P x y‖ = 1 := by
  have h2 := hlast0 x y hx hy hy0
  rw [← norm_linMat_mul_pow hp hπ ht P x y hx hy] at h2
  exact mul_right_cancel₀ (pow_ne_zero _ (norm_pi_pos hp hπ).ne') (by rwa [one_mul])

end Norms

/-! ### Companion matrices over an ultrametric field -/

section Companion

variable {h : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]

/-- If the row of a matrix at a coordinate `x = (s, i)`, not the last of its row, is the unit
vector at `y = (s, i + 1)`, then the product with a vector `v` has the entry `v y` at `x`. -/
theorem mulVec_of_lt (M : Matrix (Coord h d) (Coord h d) K)
    (hlt : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 →
      M x y = if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (v : Coord h d → K) {x y : Coord h d} (hx : (x.2 : ℕ) + 1 < d x.1)
    (hy1 : (y.1 : ℕ) = x.1) (hy2 : (y.2 : ℕ) = (x.2 : ℕ) + 1) : (M *ᵥ v) x = v y := by
  change ∑ z, M x z * v z = v y
  rw [Finset.sum_eq_single y, hlt x y hx, ite_eq_left ⟨hy1, hy2⟩, one_mul]
  · intro z _ hz
    rw [hlt x z hx, ite_eq_right, zero_mul]
    intro hc
    exact hz (coord_ext (hc.1.trans hy1.symm) (hc.2.trans hy2.symm))
  · intro hnot
    exact absurd (mem_univ y) hnot

/-- If `M *ᵥ v = w` for a matrix whose rows at the coordinates that are not last in their row
are unit vectors, then `v (s, i + 1) = w (s, i)`. -/
theorem eq_of_mulVec_eq (M : Matrix (Coord h d) (Coord h d) K)
    (hlt : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 →
      M x y = if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    {v w : Coord h d → K} (hMv : M *ᵥ v = w) (x y : Coord h d) (hy1 : (y.1 : ℕ) = x.1)
    (hy2 : (y.2 : ℕ) = (x.2 : ℕ) + 1) : v y = w x := by
  have hylt := y.2.isLt
  have hdy : d y.1 = d x.1 := congrArg d hy1
  rw [← hMv, mulVec_of_lt M hlt v (by omega) hy1 hy2]

variable [IsUltrametricDist K]

/-- **Surjectivity of a companion matrix on the unit ball.** Let `M` be a matrix on the
coordinates whose rows at the coordinates that are not last in their row are the unit vectors at
the next coordinate, which does not mix rows, whose entries have norm at most one, and whose
entry at (last of a row, first of the same row) has norm one. Then every vector of norm at most
one is `M *ᵥ v` for a vector `v` of norm at most one. -/
theorem exists_mulVec_eq (M : Matrix (Coord h d) (Coord h d) K)
    (hlt : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 →
      M x y = if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hne : ∀ x y : Coord h d, (y.1 : ℕ) ≠ x.1 → M x y = 0)
    (hle : ∀ x y : Coord h d, ‖M x y‖ ≤ 1)
    (h0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖M x y‖ = 1)
    (w : Coord h d → K) (hw : ∀ y, ‖w y‖ ≤ 1) :
    ∃ v : Coord h d → K, (∀ y, ‖v y‖ ≤ 1) ∧ M *ᵥ v = w := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Coord h d → K, ∀ x, S x =
      ∑ z : Coord h d, if (z.2 : ℕ) = 0 then 0 else M x z * w (inRow z ((z.2 : ℕ) - 1)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hSle : ∀ x, ‖S x‖ ≤ 1 := by
    intro x
    rw [hS]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun z _ ↦ ?_
    split_ifs
    · rw [norm_zero]
      exact zero_le_one
    · rw [norm_mul]
      exact (mul_le_mul (hle _ _) (hw _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  obtain ⟨v, hv⟩ : ∃ v : Coord h d → K, ∀ y, v y =
      if (y.2 : ℕ) = 0 then (M (inRow y (d y.1 - 1)) y)⁻¹ *
        (w (inRow y (d y.1 - 1)) + -S (inRow y (d y.1 - 1)))
      else w (inRow y ((y.2 : ℕ) - 1)) :=
    ⟨_, fun _ ↦ rfl⟩
  have htop : ∀ y : Coord h d, ((inRow y (d y.1 - 1)).1 : ℕ) = y.1 ∧
      ((inRow y (d y.1 - 1)).2 : ℕ) = d y.1 - 1 := fun y ↦
    ⟨inRow_fst _ _, inRow_snd y (by have hylt := y.2.isLt; omega)⟩
  refine ⟨v, fun y ↦ ?_, funext fun x ↦ ?_⟩
  · rw [hv]
    split_ifs with hy
    · obtain ⟨h1, h2⟩ := htop y
      have hdA : d (inRow y (d y.1 - 1)).1 = d y.1 := congrArg d h1
      have hylt := y.2.isLt
      have hm : ‖M (inRow y (d y.1 - 1)) y‖ = 1 := h0 _ y (by omega) h1.symm hy
      rw [norm_mul, norm_inv, hm, inv_one, one_mul]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hw _) ?_)
      rw [norm_neg]
      exact hSle _
    · exact hw _
  · by_cases hx : (x.2 : ℕ) + 1 < d x.1
    · obtain ⟨y, hy1, hy2⟩ : ∃ y : Coord h d, (y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1 :=
        ⟨inRow x ((x.2 : ℕ) + 1), inRow_fst _ _, inRow_snd x hx⟩
      have hdy : d y.1 = d x.1 := congrArg d hy1
      have hylt := y.2.isLt
      have hz1 : ((inRow y ((y.2 : ℕ) - 1)).1 : ℕ) = y.1 := inRow_fst _ _
      have hz2 : ((inRow y ((y.2 : ℕ) - 1)).2 : ℕ) = (y.2 : ℕ) - 1 := inRow_snd y (by omega)
      rw [mulVec_of_lt M hlt v hx hy1 hy2, hv, ite_eq_right (by omega)]
      exact congrArg w (coord_ext (hz1.trans hy1) (by omega))
    · have hxlt := x.2.isLt
      have hx' : (x.2 : ℕ) + 1 = d x.1 := by omega
      obtain ⟨y0, hy01, hy02⟩ : ∃ y : Coord h d, (y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = 0 :=
        ⟨inRow x 0, inRow_fst _ _, inRow_snd x (by omega)⟩
      have hd0 : d y0.1 = d x.1 := congrArg d hy01
      obtain ⟨h1, h2⟩ := htop y0
      have hx0 : inRow y0 (d y0.1 - 1) = x := coord_ext (h1.trans hy01) (by omega)
      have hm0 : M x y0 ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [h0 x y0 hx' hy01 hy02]; exact one_ne_zero)
      change ∑ y, M x y * v y = w x
      calc ∑ y, M x y * v y
          = ∑ y, ((if y = y0 then w x + -S x else 0) +
              (if (y.2 : ℕ) = 0 then 0 else M x y * w (inRow y ((y.2 : ℕ) - 1)))) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hy : (y.2 : ℕ) = 0
            · rw [ite_eq_left hy, add_zero]
              by_cases hyy : y = y0
              · rw [ite_eq_left hyy, hyy, hv, ite_eq_left hy02, hx0, mul_inv_cancel_left₀ hm0]
              · rw [ite_eq_right hyy, hne x y fun hc ↦
                  hyy (coord_ext (hc.trans hy01.symm) (hy.trans hy02.symm)), zero_mul]
            · rw [ite_eq_right hy, ite_eq_right (fun hc ↦ hy (by rw [hc]; exact hy02)), zero_add, hv,
                ite_eq_right hy]
        _ = w x := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ y0, ite_eq_left (mem_univ _), ← hS,
              neg_add_cancel_right]

/-- **The first coordinate of a row is determined modulo small terms.** Let `M` be a matrix on
the coordinates which does not mix rows, whose entries have norm at most one, and whose entry
`M x y0` at (`x` last of a row, `y0` first of the same row) has norm one. If `M *ᵥ v = w` and the
entries of `v` at the other coordinates of the row have norm below one, then
`v y0 - (M x y0)⁻¹ * w x` has norm below one. -/
theorem norm_sub_lt_one_of_mulVec_eq (M : Matrix (Coord h d) (Coord h d) K)
    (hne : ∀ x y : Coord h d, (y.1 : ℕ) ≠ x.1 → M x y = 0)
    (hle : ∀ x y : Coord h d, ‖M x y‖ ≤ 1)
    (h0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖M x y‖ = 1)
    {v w : Coord h d → K} (hMv : M *ᵥ v = w) (x y0 : Coord h d)
    (hx : (x.2 : ℕ) + 1 = d x.1) (hy01 : (y0.1 : ℕ) = x.1) (hy02 : (y0.2 : ℕ) = 0)
    (hsmall : ∀ y : Coord h d, (y.1 : ℕ) = x.1 → (y.2 : ℕ) ≠ 0 → ‖v y‖ < 1) :
    ‖v y0 - (M x y0)⁻¹ * w x‖ < 1 := by
  classical
  have hm : ‖M x y0‖ = 1 := h0 x y0 hx hy01 hy02
  have hm0 : M x y0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hm]; exact one_ne_zero)
  have hsplit : M x y0 * v y0 + ∑ y ∈ univ.erase y0, M x y * v y = w x := by
    rw [← hMv]
    exact Finset.add_sum_erase univ (fun y ↦ M x y * v y) (mem_univ y0)
  have hR : ‖∑ y ∈ univ.erase y0, M x y * v y‖ < 1 := norm_sum_lt _ _ one_pos fun y hy ↦ by
    have hyy := (Finset.mem_erase.mp hy).1
    by_cases hy1 : (y.1 : ℕ) = x.1
    · have hy2 : (y.2 : ℕ) ≠ 0 := fun hc ↦
        hyy (coord_ext (hy1.trans hy01.symm) (hc.trans hy02.symm))
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hle x y))
        (hsmall y hy1 hy2)
    · rw [hne x y hy1, zero_mul, norm_zero]
      exact one_pos
  have heq : v y0 - (M x y0)⁻¹ * w x = -((M x y0)⁻¹ * ∑ y ∈ univ.erase y0, M x y * v y) := by
    rw [← hsplit, mul_add, inv_mul_cancel_left₀ hm0]
    ring
  rw [heq, norm_neg, norm_mul, norm_inv, hm, inv_one, one_mul]
  exact hR

end Companion

/-! ### The linear part of `[π]` on the unit ball -/

section Linear

variable {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **(S5)** The linear part of the scaled `[π]` is surjective on the vectors of norm at most
one. -/
theorem linMat_mulVec_surjective (hp : 2 ≤ p) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {P : Coord h d → MvPowerSeries (Coord h d) K}
    (hchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ))) :
    ∀ w : Coord h d → K, (∀ y, ‖w y‖ ≤ 1) →
      ∃ v : Coord h d → K, (∀ y, ‖v y‖ ≤ 1) ∧ linMat t π0 P *ᵥ v = w :=
  exists_mulVec_eq (linMat t π0 P) (linMat_of_lt hp hπ ht hshift)
    (linMat_eq_zero_of_ne hp t π0 hchar) (norm_linMat_le_one hp hπ ht hchar hshift hlast)
    (norm_linMat_last_zero hp hπ ht hlast0)

/-- **(S6)** If `linMat *ᵥ v = w`, then (i) `v (s, i + 1) = w (s, i)`, and (ii) for `x` the last
and `y0` the first coordinate of a row, if the entries of `v` at the other coordinates of the row
have norm below one, then `v y0 - (linMat x y0)⁻¹ * w x` has norm below one. -/
theorem mulVec_eq_consequences (hp : 2 ≤ p) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {P : Coord h d → MvPowerSeries (Coord h d) K}
    (hchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    {v w : Coord h d → K} (hMv : linMat t π0 P *ᵥ v = w) :
    (∀ x y : Coord h d, (y.1 : ℕ) = x.1 → (y.2 : ℕ) = (x.2 : ℕ) + 1 → v y = w x) ∧
      ∀ x y0 : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y0.1 : ℕ) = x.1 → (y0.2 : ℕ) = 0 →
        (∀ y : Coord h d, (y.1 : ℕ) = x.1 → (y.2 : ℕ) ≠ 0 → ‖v y‖ < 1) →
        ‖v y0 - (linMat t π0 P x y0)⁻¹ * w x‖ < 1 :=
  ⟨eq_of_mulVec_eq (linMat t π0 P) (linMat_of_lt hp hπ ht hshift) hMv,
    norm_sub_lt_one_of_mulVec_eq (linMat t π0 P) (linMat_eq_zero_of_ne hp t π0 hchar)
      (norm_linMat_le_one hp hπ ht hchar hshift hlast) (norm_linMat_last_zero hp hπ ht hlast0)
      hMv⟩

end Linear

end Tate.ScaledMulPi

import New.Reduction.Data.LevelAndTwists

/-!
# Sizes of the data

This file proves size estimates for admissible data `D : Data P`: for the scales, the ranks, the
field and the primes. The table recalls the main sizes, including those proved in the imported
files. Each quantity has bounds `exp l ≤ F` and `|F| ≤ exp l'` that instance search finds and
carries through sums, products and powers; `le_of_hasLogBound` proves `F ≤ G` by comparing the upper
exponent of `F` with the lower exponent of `G`, using the inequalities between the scales.

| quantity | size proved | degree in `x` |
|---|---|---|
| `s`, `l₀` | `s ≤ 32 log x`, `27 s < l₀ ≤ 81 s` | `0` |
| `log x₁`, `log b` | `(log x₁)⁶ ≤ log b`, `(log b)¹⁰⁰ ≤ x` | `≤ 1 / 100` |
| `m` | `[√x, 2 √x]` | `1 / 2` |
| `k`, `r`, `t` | `r` in `[x⁵, 3 x⁵]`, `k ≤ r ≤ 2 k`, `t = 5 r` | `5` |
| `n_m` | `k + m (t + 1)` | `11 / 2` |
| `2 ^ s`, `f`, `q₁` | `x¹¹ ≤ m ^ 22 = 2 ^ s ≤ f ≤ q₁ ≤ x¹²` | `11`; the upper bound is rounded up |
| `rootDisc`, `1 / Ω` | `[x¹⁰, x¹²]`, `[1, x¹³]` | `11`; the bounds are rounded |
| the gap `Δ = D.gap` | `2 r⁸` | `40` |
| `x₁` | `x ^ 10⁶ ≤ x₁` | at least `10⁶` |
| `b`, `a = x b`, the weights `κ` | `x₁ ^ 10⁶ ≤ b`, `a / x₁ ≤ κ ≤ b` | |
| `M = p₀ p₁` | `[b²⁰, b²²]` | |
| `N` | `log N` in `[m log b, 30 m log b]` | |

Notions from other files:
* `Data P`: admissible data over the parameters `P`; among its fields are the logarithms `logX`,
  `logX₁`, `logB` of the scales `x`, `x₁`, `b`, the numbers `m`, `r`, `towerExp` (the `s` of the
  table), the primes `levelPrime 0`, `levelPrime 1` and the level `N`.
* `D.E`: the CM field `P.F(ζ_{q₁})` over `P.F = k(√−δ)`, with `D.f` infinite places and root
  discriminant `rd_E = D.rootDisc`.
* `P.bigOmega s`: the real number `Ω = exp P.colmezConst · 2π / rd_E`.
-/

namespace New.Data

open Real Set Parameters

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-! ### Scales and the exponent of the tower -/

/-- The scales `x = exp logX` (the length of the prime sum) and `x₁ = exp logX₁` of admissible data
satisfy `x ^ 10⁶ ≤ x₁`. -/
lemma x_pow_le_x₁ : D.x ^ 1000000 ≤ D.x₁ := by
  rw [← exp_nat_mul, exp_le_exp]
  push_cast
  linarith [D.logX_le_logX₁]

/-- The scales `x₁ = exp logX₁` and `b = exp logB` of admissible data satisfy `x₁ ^ 10⁶ ≤ b`. -/
lemma x₁_pow_le_b : D.x₁ ^ 1000000 ≤ D.b := by
  rw [← exp_nat_mul, exp_le_exp]
  push_cast
  linarith [D.logX₁_le_logB]

/-- The scales `x₁` and `b` of admissible data satisfy `(log x₁) ^ 6 ≤ log b`. -/
lemma logX₁_pow_le_logB : D.logX₁ ^ 6 ≤ D.logB := by
  rw [← log_le_log_iff (HasLogBound.pos D) (HasLogBound.pos D), log_pow]
  exact_mod_cast D.log_logX₁_le_log_logB

/-- The scales `x` and `b` of admissible data satisfy `(log b) ^ 100 ≤ x`. -/
lemma logB_pow_le_x : D.logB ^ 100 ≤ D.x := by
  rw [← log_le_iff_le_exp (HasLogBound.pos D), log_pow]
  exact_mod_cast D.mul_log_logB_le_logX

/-- The number `m` of admissible data has the size of `√x`, for the scale `x = exp logX`:
`x ≤ m² ≤ 4 x`. -/
lemma m_sq_mem_Icc : (D.m : ℝ) ^ 2 ∈ Icc D.x (4 * D.x) := by
  have h_sq : exp (D.logX / 2) ^ 2 = D.x := by rw [sq, ← exp_add, add_halves, x]
  obtain ⟨h_lower, h_upper⟩ : exp (D.logX / 2) ≤ D.m ∧ D.m ≤ 2 * exp (D.logX / 2) := D.m_mem
  constructor
  · calc D.x = exp (D.logX / 2) ^ 2 := h_sq.symm
      _ ≤ (D.m : ℝ) ^ 2 := by gcongr
  · calc (D.m : ℝ) ^ 2 ≤ (2 * exp (D.logX / 2)) ^ 2 := by gcongr
      _ = 4 * D.x := by linear_combination 4 * h_sq

/-- The exponent `s = D.towerExp` of the tower of admissible data `D`, for which `2 ^ s = m ^ 22`
with `m = D.m ≥ 2`, is not zero. -/
lemma towerExp_ne_zero : D.towerExp ≠ 0 := by
  obtain ⟨e, -, hs⟩ : ∃ e : ℕ, D.m = 2 ^ (e + 1) ∧ D.towerExp = (e + 1) * 22 :=
    D.exists_m_eq_two_pow
  omega

/-- The scales `x₁` and `b` of admissible data satisfy `x₁ ^ (3 l₀²) ≤ √b`, where `l₀` is the least
power of `3` above `27 s` and `s` is the exponent of the tower. -/
lemma x₁_pow_le_sqrt_b : D.x₁ ^ (3 * l₀ D.towerExp ^ 2) ≤ √D.b := by
  have hl₀_le : (l₀ D.towerExp : ℝ) ≤ 81 * D.towerExp := mod_cast l₀_le_mul D.towerExp_ne_zero
  have h_logX₁_pos : 0 < D.logX₁ := HasLogBound.pos D
  rw [x₁, b, ← exp_nat_mul, ← exp_half, exp_le_exp]
  push_cast
  -- By sizes: `s ≤ 32 log x`, `log x ≤ log x₁`, `(log x₁) ^ 6 ≤ log b`, and `log x₁` is large.
  calc 3 * (l₀ D.towerExp : ℝ) ^ 2 * D.logX₁ ≤ 3 * (81 * D.towerExp) ^ 2 * D.logX₁ := by gcongr
    _ ≤ D.logB / 2 := D.le_of_hasLogBound

/-! ### Ranks and invariants of the field

The numbers `m`, `k` are even and `r`, `t` are odd by the imported lemmas `m_even`, `k_even`,
`r_odd`, `t_odd`; hence every `n_j = k + j (t + 1)` is even (`New.Data.n_even`). -/

/-- The numbers `r ≥ x⁵` and `m ≤ 2 √x` of admissible data satisfy `r ≤ 2 k` for
`k = r + 1 - m`. -/
lemma r_le_two_mul_k : D.r ≤ 2 * D.k := by
  linarith [D.r_add_one, D.hundred_mul_m_le_k]

/-- The rank `m = D.m` and the exponent `s = D.towerExp` of the field `E = P.E s` of the data `D`
satisfy `m ^ 22 = 2 ^ s`. -/
lemma m_pow_eq_two_pow_towerExp : D.m ^ 22 = 2 ^ D.towerExp := by
  obtain ⟨e, hm, hs⟩ : ∃ e : ℕ, D.m = 2 ^ (e + 1) ∧ D.towerExp = (e + 1) * 22 :=
    D.exists_m_eq_two_pow
  rw [hm, hs, pow_mul]

/-- The number `m` of successive theta lifts of admissible data, a power of `2`, satisfies
`m ^ 594 ≤ 2 ^ l₀`. Here `s = D.towerExp` is the exponent with `m ^ 22 = 2 ^ s`, and `l₀ = l₀ s` is
the least power of `3` above `27 s`. -/
lemma m_pow_le_two_pow_l₀ : D.m ^ 594 ≤ 2 ^ l₀ D.towerExp :=
  calc D.m ^ 594 = (D.m ^ 22) ^ 27 := by rw [← pow_mul]
    _ = 2 ^ (27 * D.towerExp) := by rw [m_pow_eq_two_pow_towerExp, ← pow_mul, mul_comm]
    _ ≤ 2 ^ l₀ D.towerExp := Nat.pow_le_pow_right two_pos (mul_lt_l₀ D.towerExp).le

/-- The number `f` of infinite places of the field `E_k = K_k(ζ_{q₁})` satisfies
`m ^ 22 ≤ f ≤ [k : ℚ] * q₁`. Here `m` is the number of successive theta lifts, a power of `2` with
`m ^ 22 = 2 ^ s` for `s = D.towerExp`, and `q₁ = 3 l₀ 2 ^ s q₀` is the order of the root of unity,
with `l₀` the least power of `3` above `27 s` and `q₀` the fixed modulus of the parameters. -/
lemma f_mem_Icc : D.f ∈ Icc (D.m ^ 22) (Module.finrank ℚ kBase * D.q₁) := by
  rw [show D.f = Module.finrank (abelianSubfield kBase) kBase * (towerDeg D.towerExp * P.q₀.totient)
    from P.numInfPlaces_E D.towerExp]
  have h_ab_pos : 0 < Module.finrank (abelianSubfield kBase) kBase := Module.finrank_pos
  have h_ab_le : Module.finrank (abelianSubfield kBase) kBase ≤ Module.finrank ℚ kBase := by
    rw [← Module.finrank_mul_finrank ℚ (abelianSubfield kBase) kBase]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  constructor
  · calc D.m ^ 22 = 2 ^ D.towerExp := D.m_pow_eq_two_pow_towerExp
      _ ≤ towerDeg D.towerExp := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ towerDeg D.towerExp * P.q₀.totient := Nat.le_mul_of_pos_right _ (NeZero.pos _)
      _ ≤ Module.finrank (abelianSubfield kBase) kBase * (towerDeg D.towerExp * P.q₀.totient) :=
          Nat.le_mul_of_pos_left _ h_ab_pos
  · rw [q₁, Parameters.q₁, mul_comm P.q₀]
    exact Nat.mul_le_mul h_ab_le (Nat.mul_le_mul_left _ (Nat.totient_le _))

/-- The number `f` of infinite places of the field `E` of the data is even. -/
lemma f_even : Even D.f := by
  rw [f, P.numInfPlaces_E, towerDeg]
  simp [Nat.even_mul, Nat.even_pow, D.towerExp_ne_zero]

/-- The order `q₁` of the root of unity that generates `E` over `K` is at most `x¹²`, where `x` is
the scale `D.x` of the data. -/
lemma q₁_le : (D.q₁ : ℝ) ≤ D.x ^ 12 := D.le_of_hasLogBound

/-- The modulus `q₂ s = (q₀ d) ^ (s + 6)` is at most `x ^ (33 q₀ d)`. Here `q₀`, a multiple of
`18480`, and the prime `d` with `K = ℚ(√-d)` are the fixed parameters, `s` is the exponent of the
tower and `x = exp logX` is the length of the prime sum. -/
lemma q₂_le : (P.q₂ D.towerExp : ℝ) ≤ D.x ^ (33 * (P.q₀ * P.d)) := by
  have h_exponent : (D.towerExp + 6 : ℝ) ≤ 33 * D.logX := by
    linarith [D.towerExp_le, D.constantBound_le, D.mul_log_logB_le_logX,
      (le_constantBound (P := P)).1]
  calc (P.q₂ D.towerExp : ℝ) = ((P.q₀ * P.d : ℕ) : ℝ) ^ (D.towerExp + 6) := by rw [q₂, Nat.cast_pow]
    _ ≤ exp (P.q₀ * P.d : ℕ) ^ (D.towerExp + 6) := by
      gcongr
      linarith [add_one_le_exp ((P.q₀ * P.d : ℕ) : ℝ)]
    _ = exp ((D.towerExp + 6) * (P.q₀ * P.d : ℕ)) := by
      rw [← exp_nat_mul, Nat.cast_add, Nat.cast_ofNat]
    _ ≤ exp (33 * D.logX * (P.q₀ * P.d : ℕ)) := by gcongr
    _ = D.x ^ (33 * (P.q₀ * P.d)) := by simp [← exp_nat_mul, mul_right_comm]

/-- The class number `h_E` of the CM field `E` of admissible data satisfies `log h_E ≤ x ^ 30`,
where `x = exp logX` is the length of the prime sum. -/
lemma log_classNumber_le : log (NumberField.classNumber D.E) ≤ D.x ^ 30 := by
  -- `h_E ≤ (2 ^ n |d_E|) ^ (n + 1)` with degree `n = 2 f` and `|d_E| = rd_E ^ (2 f)`.
  have h_discr : ((NumberField.discr D.E).natAbs : ℝ) = (D.rootDisc ^ D.f) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_discr_eq_rootDiscr_pow]
  have h_bound : (NumberField.classNumber D.E : ℝ) ≤
      (2 ^ (2 * D.f) * (D.rootDisc ^ D.f) ^ 2) ^ (2 * D.f + 1) := by
    rw [f, ← finrank_eq_two_mul_card_infinitePlace, ← h_discr]
    exact_mod_cast classNumber_le D.E
  -- The last step compares sizes: `f ≤ x¹²` and `log rd_E ≤ 12 log x`.
  calc _ ≤ log ((2 ^ (2 * D.f) * (D.rootDisc ^ D.f) ^ 2) ^ (2 * D.f + 1)) :=
        log_le_log (mod_cast NumberField.classNumber_pos D.E) h_bound
    _ ≤ D.x ^ 30 := D.le_of_hasLogBound

/-! ### Weights

The bounds `a / x₁ ≤ κ ≤ b` and `κ + x⁴² ≤ 2 b` for the weight `κ = D.weight σ` are the imported
lemmas `weight_mem_Icc`, `weight_le_b` and `weight_add_x_pow_le_two_mul_b`; those for the sequence
`D.shiftedWeight` are `shiftedWeight_mem_Icc` and `log_shiftedWeight_le`. -/

/-- With the scales `x = exp logX`, `x₁ = exp logX₁` and `b = exp logB` of admissible data and the
product `a = x b`, the quotient `a / x₁` satisfies `x ^ 999 ≤ a / x₁ ≤ b / x ^ 999`. -/
lemma a_div_x₁_mem_Icc : (D.a : ℝ) / D.x₁ ∈ Icc (D.x ^ 999) (D.b / D.x ^ 999) := by
  have h_logX_pos : 0 < D.logX := by
    linarith [D.constantBound_le, D.mul_log_logB_le_logX, (le_constantBound (P := P)).1]
  have h_quotient : (D.a : ℝ) / D.x₁ = exp (D.logX + D.logB - D.logX₁) := by
    rw [exp_sub, exp_add, a, Nat.cast_mul, D.exp_logX, D.exp_logB]
  -- The logarithms of the three terms are linear in `log x`, `log x₁` and `log b`.
  rw [h_quotient]
  constructor
  · calc D.x ^ 999 = exp (999 * D.logX) := by simp [← exp_nat_mul]
      _ ≤ exp (D.logX + D.logB - D.logX₁) :=
        exp_le_exp.2 (by linarith [D.logX_le_logX₁, D.logX₁_le_logB])
  · calc exp (D.logX + D.logB - D.logX₁)
        ≤ exp (D.logB - 999 * D.logX) := exp_le_exp.2 (by linarith [D.logX_le_logX₁])
      _ = D.b / D.x ^ 999 := by simp [exp_sub, ← exp_nat_mul]

/-! ### Primes, levels and the number `Ω`

The bound `b²⁰ ≤ M ≤ b²²` is `M_mem_Icc`; the range for the level is `logLevelTarget_mem_Icc`,
`log_N_mem_Icc_logLevelTarget` and `log_N_mem_Icc`. How the three primes split in `E` is in
`New.Parameters.star_mem_iff_notMem`, `New.Parameters.intValuation_eq_of_mul_star` and
`New.Data.q_eq_levelPrime`. -/

/-- Each of the two prime factors `p₀ = D.levelPrime 0`, `p₁ = D.levelPrime 1` of the number
`M = p₀ p₁` of admissible data exceeds `b²` and is smaller than the prime `N` (the level). -/
lemma levelPrime_mem_Ioo (i : Fin 2) : (D.levelPrime i : ℝ) ∈ Ioo (D.b ^ 2) D.N :=
  ⟨D.lt_of_hasLogBound, D.lt_of_hasLogBound⟩

/-- For the exponent `s = D.towerExp` of admissible data, the real number
`Ω = P.bigOmega s = exp P.colmezConst · 2π / rd_E` is at most `1`. Here `P.colmezConst` is the
averaged Colmez constant of `P.F = k(√−δ)` and `rd_E` the root discriminant of `E = P.E s`. -/
lemma bigOmega_le_one : P.bigOmega D.towerExp ≤ 1 := by
  -- Instance search knows the upper bound `|Ω| ≤ exp 0`.
  simpa using le_of_abs_le (D.hasLogUpper_iff.1
    (inferInstance : D.HasLogUpper (P.bigOmega D.towerExp) 0))

/-- For admissible data `D` over the parameters `P`, `20 log b ≤ log (M / Ω) ≤ 23 log b`. -/
lemma log_M_div_bigOmega_mem_Icc :
    log (D.M / P.bigOmega D.towerExp) ∈ Icc (20 * D.logB) (23 * D.logB) := by
  have h_bigOmega_pos : 0 < P.bigOmega D.towerExp := by
    obtain ⟨c, -, hΩ⟩ := P.exists_bigOmega_eq_exp_mul D.towerExp
    rw [hΩ]
    have h_rd : 0 < NumberField.rootDiscr (P.E D.towerExp) :=
      lt_of_lt_of_le (by positivity) D.rootDisc_mem_Icc.1
    positivity
  have h_lower : D.b ^ 20 ≤ D.M / P.bigOmega D.towerExp :=
    D.M_mem_Icc.1.trans (le_div_self (by positivity) h_bigOmega_pos D.bigOmega_le_one)
  -- By sizes: `M ≤ b²²` and `1 / Ω ≤ x¹³`.
  have h_upper : D.M / P.bigOmega D.towerExp ≤ D.b ^ 23 := D.le_of_hasLogBound
  constructor
  · simpa using log_le_log (by positivity) h_lower
  · simpa using log_le_log (HasLogBound.pos D) h_upper

/-- For admissible data `D`, `|log (M rd_E / 2π)| ≤ 23 log b`. Here `b = exp D.logB` is the largest
scale, `M = p₀ p₁` is the product of the two distinct primes `pᵢ = D.levelPrime i`, which lie in
`[b¹⁰, b¹¹]`, and `rd_E = D.rootDisc` is the root discriminant of the CM field `E` of the data. -/
lemma abs_log_M_mul_rootDisc_le : |log (D.M * D.rootDisc / (2 * π))| ≤ 23 * D.logB := by
  -- By sizes: `b²⁰ ≤ M ≤ b²²` and `x¹⁰ ≤ rd_E ≤ x¹²`.
  have h_lower : 1 ≤ D.M * D.rootDisc / (2 * π) := D.le_of_hasLogBound
  have h_upper : D.M * D.rootDisc / (2 * π) ≤ D.b ^ 23 := D.le_of_hasLogBound
  rw [abs_of_nonneg (log_nonneg h_lower)]
  simpa using log_le_log (one_pos.trans_le h_lower) h_upper

/-- **Auxiliary-prime explicit coarse error budget (R13 `auxiliary-upper-assembly.md` §3 eq. (12)
& §4 eq. (15)).**
For any admissible datum `D : Data P`, any prime `P_aux` with `(P_aux : ℝ) ≤ D.x`, displacement
bound `T ≤ 10 * D.logB`, discrepancy `H ≤ D.x ^ 100`, and low-row rank bound `n_m ≤ D.x ^ 10`,
the R13 eq. (9) error
`E_* = D.m * D.f * T * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * H + n_m ^ 3)`
satisfies `(⌈E_* + 1⌉₊ : ℝ) * log P_aux ≤ D.f * D.a` (strictly `o_F(D.f * D.a)` and `D.logB ^ 3`
smaller than Theorem A's error budget `D.f * D.a * D.logB ^ 3`), using `D.logB ^ 100 ≤ D.x`
(`logB_pow_le_x`, i.e., `log b = o(m)`). -/
lemma auxPrimeError_mul_log_le {P_aux : ℕ} (hP : P_aux.Prime) (hP_le : (P_aux : ℝ) ≤ D.x)
    {T H n_m : ℝ} (hT_nonneg : 0 ≤ T) (hT : T ≤ 10 * D.logB)
    (hH_nonneg : 0 ≤ H) (hH : H ≤ D.x ^ 100) (hn_nonneg : 0 ≤ n_m) (hn : n_m ≤ D.x ^ 10) :
    let E_star : ℝ := D.m * D.f * T * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * H + n_m ^ 3)
    ((⌈E_star + 1⌉₊ : ℕ) : ℝ) * log P_aux ≤ D.f * D.a := by
  intro E_star
  have hx_pos : 0 < D.x := HasLogBound.pos D
  have hx₁_pos : 0 < D.x₁ := HasLogBound.pos D
  have hb_pos : 0 < D.b := HasLogBound.pos D
  have hf_pos : (0 : ℝ) < D.f := HasLogBound.pos D
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hP_pos : (0 : ℝ) < P_aux := Nat.cast_pos.2 hP.pos
  have hlogP_nonneg : 0 ≤ log P_aux := log_nonneg (mod_cast hP.one_le)
  have hlogP_le : log P_aux ≤ D.logX := by
    rw [← log_exp D.logX]
    exact log_le_log hP_pos hP_le
  -- Bound each summand inside `4 b + 2 k (a / x₁) + 6 H + n_m ^ 3` against `b`.
  have h_light : 2 * (D.k : ℝ) * (D.a / D.x₁) ≤ D.b / 2 := by
    have h_ratio : 2 * (D.k : ℝ) * D.x / D.x₁ ≤ 1 / 2 := D.le_of_hasLogBound
    have h_eq : 2 * (D.k : ℝ) * (D.a / D.x₁) = (2 * (D.k : ℝ) * D.x / D.x₁) * D.b := by
      rw [D.cast_a]; ring
    rw [h_eq]
    linarith [mul_le_mul_of_nonneg_right h_ratio hb_pos.le]
  have h_poly : 6 * H + n_m ^ 3 ≤ D.b / 2 := by
    have h_le : 6 * D.x ^ 100 + (D.x ^ 10) ^ 3 ≤ D.b / 2 := D.le_of_hasLogBound
    have h1 : 6 * H ≤ 6 * D.x ^ 100 := by linarith
    have h2 : n_m ^ 3 ≤ (D.x ^ 10) ^ 3 := pow_le_pow_left₀ hn_nonneg hn 3
    linarith
  have h_inner : 4 * D.b + 2 * (D.k : ℝ) * (D.a / D.x₁) + 6 * H + n_m ^ 3 ≤ 5 * D.b := by
    linarith
  have hE_nonneg : 0 ≤ E_star := by positivity
  have hE_le : E_star ≤ (50 * (D.m : ℝ) * D.logB) * (D.f * D.b) := by
    have h1 : E_star ≤ (D.m : ℝ) * D.f * (10 * D.logB) * (5 * D.b) := by
      dsimp only [E_star]
      have h_nonneg_in : 0 ≤ 4 * D.b + 2 * (D.k : ℝ) * (D.a / D.x₁) + 6 * H + n_m ^ 3 := by
        positivity
      have h_mf : 0 ≤ (D.m : ℝ) * D.f := mul_nonneg hm_pos.le hf_pos.le
      have h_mfT : 0 ≤ (D.m : ℝ) * D.f * (10 * D.logB) := by
        have : 0 ≤ D.logB := (HasLogBound.pos D).le
        positivity
      calc (D.m : ℝ) * D.f * T * (4 * D.b + 2 * (D.k : ℝ) * (D.a / D.x₁) + 6 * H + n_m ^ 3)
          ≤ (D.m : ℝ) * D.f * (10 * D.logB) *
              (4 * D.b + 2 * (D.k : ℝ) * (D.a / D.x₁) + 6 * H + n_m ^ 3) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT h_mf) h_nonneg_in
        _ ≤ (D.m : ℝ) * D.f * (10 * D.logB) * (5 * D.b) :=
            mul_le_mul_of_nonneg_left h_inner h_mfT
    linarith
  -- `⌈E_* + 1⌉₊ ≤ E_* + 2`, and `52 * m * logB ^ 2 ≤ x` since `m ≤ 2 √x`, `logB ≤ x^(1/100)`.
  have h_ceil : ((⌈E_star + 1⌉₊ : ℕ) : ℝ) ≤ E_star + 2 := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ E_star + 1 by linarith)
    linarith
  have h_fb_ge_one : (1 : ℝ) ≤ (D.f : ℝ) * D.b := D.le_of_hasLogBound
  have h_mlogB_ge_one : (1 : ℝ) ≤ (D.m : ℝ) * D.logB := D.le_of_hasLogBound
  have h_logX_pos : 0 < D.logX := by
    have h2 : (2 : ℝ) ≤ D.x := D.le_of_hasLogBound
    exact Real.one_lt_exp_iff.1 (lt_of_lt_of_le one_lt_two h2)
  have h_logX_le_logB : D.logX ≤ D.logB := by
    linarith [D.logX_le_logX₁, D.logX₁_le_logB]
  have h_scale : 52 * (D.m : ℝ) * D.logB ^ 2 ≤ D.x := D.le_of_hasLogBound
  calc ((⌈E_star + 1⌉₊ : ℕ) : ℝ) * log P_aux
      ≤ (E_star + 2) * D.logX :=
        mul_le_mul h_ceil hlogP_le hlogP_nonneg (by linarith)
    _ ≤ (52 * (D.m : ℝ) * D.logB * ((D.f : ℝ) * D.b)) * D.logX := by
        have h_sum : E_star + 2 ≤ 52 * (D.m : ℝ) * D.logB * ((D.f : ℝ) * D.b) := by
          nlinarith
        exact mul_le_mul_of_nonneg_right h_sum h_logX_pos.le
    _ ≤ (52 * (D.m : ℝ) * D.logB * ((D.f : ℝ) * D.b)) * D.logB := by
        have h_nonneg : 0 ≤ 52 * (D.m : ℝ) * D.logB * ((D.f : ℝ) * D.b) := by
          have : 0 ≤ D.logB := (HasLogBound.pos D).le
          positivity
        exact mul_le_mul_of_nonneg_left h_logX_le_logB h_nonneg
    _ = (52 * (D.m : ℝ) * D.logB ^ 2) * ((D.f : ℝ) * D.b) := by ring
    _ ≤ D.x * ((D.f : ℝ) * D.b) :=
        mul_le_mul_of_nonneg_right h_scale (mul_nonneg hf_pos.le hb_pos.le)
    _ = (D.f : ℝ) * D.a := by rw [D.cast_a]; ring

end New.Data

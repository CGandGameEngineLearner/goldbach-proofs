import New.Derivatives.FormalGroup.ThetaProducts

/-!
# Derivatives of integral expansions

* `New.exists_monomial_max_norm_coeff`: among the integral series in the `f i`, times a fixed
  series, a monomial of degree at most `|α|` has the largest coefficient at `α`.
* `New.CMLattice.katz_divisibility_limit`: for every `n` some `g ∈ 𝒪[[y]]` has `v(g⁽ⁿ⁾(0)) ≤ γ_p n`,
  where `γ_p = 1 / (p - 1) - ρ_p`.

The least valuation of `g⁽ⁿ⁾(0)` is superadditive in `n`, by the integrality of the group law, and
the formal parameter bounds it when `n` is a power of `q_p`. We work with absolute values, so that
least valuations become greatest norms and sums become products.

## Notation

* `d` is a prime congruent to `7` mod `8` (`PrimeSevenModEight d`), and a ring homomorphism
  `ιₚ : ℂ →+* ℂ_[p]` is fixed (`PadicPlace p`).
* `C : CMLattice d` is a lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of
  order two modulo `Λ` and a square root `a₁` of `12 ℘(t)`.
* `y = taylorVia ιₚ C.translatedY` is the Taylor series at `0` of
  `(℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`, carried to `ℂ_p` by the chosen map `ιₚ : ℂ →+* ℂ_[p]`.
* `C.integralSeriesRing` is `𝒪[[y]]`, the power series in `y` over the valuation ring `𝒪` of `ℂ_p`.
* `primeNorm d p` is `q_p`, the norm of a prime of `ℚ(√-d)` above `p`, and `varpiValuation d p` is
  `ρ_p = 1 / (e (q_p - 1))`, with `e` the ramification index; `gammaPrime d p` is the rate
  `γ_p = 1 / (p - 1) - ρ_p`.

## Relation to the literature

At inert primes the rate `γ_p` is that of Katz, Divisibilities, congruences, and Cartier duality.
-/

section LargestCoefficient

open Finset MvPowerSeries IsUltrametricDist Finsupp

namespace New

variable {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype X]

/-- Let the `f i` be finitely many series over `ℂ_p` without constant term (`HasSubst f`), and let
`s` be a series. There is a monomial `∏ f i ^ m i` with `|m| ≤ |α|` such that the coefficient at `α`
of `(∏ f i ^ m i) * s` is at least as large in norm as that of `G(f) * s`, for every series `G` over
the valuation ring of `ℂ_p`; `seriesToCp G` is `G` read over `ℂ_p`. -/
lemma exists_monomial_max_norm_coeff [Fintype I] {f : I → MvPowerSeries X ℂ_[p]} (hf : HasSubst f)
    (s : MvPowerSeries X ℂ_[p]) (α : X →₀ ℕ) :
    ∃ m : I →₀ ℕ, m.degree ≤ α.degree ∧ ∀ G : MvPowerSeries I (valRingCp p),
      ‖coeff α ((seriesToCp G).subst f * s)‖ ≤ ‖coeff α ((∏ i : I, f i ^ m i) * s)‖ := by
  -- Only the monomials of degree at most `|α|` contribute to the coefficient at `α`. Take the one
  -- with the largest contribution; integral combinations are no larger (ultrametric inequality).
  let a (d : I →₀ ℕ) : ℂ_[p] := coeff α ((∏ i : I, f i ^ d i) * s)
  obtain ⟨m, hm_deg, hm_max⟩ : ∃ m ∈ {d : I →₀ ℕ | d.degree ≤ α.degree},
      ∀ d ∈ {d : I →₀ ℕ | d.degree ≤ α.degree}, ‖a d‖ ≤ ‖a m‖ :=
    Set.exists_max_image _ _ (finite_of_degree_le _) ⟨0, by simp⟩
  refine ⟨m, hm_deg, fun G ↦ ?_⟩
  have h_trunc (x : MvPowerSeries X ℂ_[p]) :
      (truncTotal (α.degree + 1) x * truncTotal (α.degree + 1) s).coeff α = coeff α (x * s) :=
    coeff_truncTotal_mul_truncTotal_eq_coeff_mul x s α.degree.lt_add_one
  -- As the `f i` have no constant term, `G` may be cut down to its terms of degree `≤ |α|`.
  have h_sum : coeff α ((seriesToCp G).subst f * s) =
      ∑ d ∈ (finite_of_degree_lt (α.degree + 1)).toFinset, coeff d (seriesToCp G) * a d := by
    rw [← h_trunc, truncTotal_subst_eq_truncTotal_truncTotal_subst
      fun i ↦ (hf.const_coeff i).eq_zero, h_trunc]
    simp [a, subst_coe, truncTotal, truncFinset, Finset.sum_mul, MvPolynomial.aeval_monomial,
      Finsupp.prod_pow, ← Algebra.smul_def]
  rw [h_sum]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun d hd ↦ ?_
  have hd_deg : d.degree ≤ α.degree := by simpa [Nat.lt_succ_iff] using hd
  have h_coeff : ‖coeff d (seriesToCp G)‖ ≤ 1 := (coeff d G).property
  simpa only [one_mul] using norm_mul_le_of_le h_coeff (hm_max d hd_deg)

end New

end LargestCoefficient

open Nat PowerSeries

namespace New

/-- Let `0 < b ≤ 1`, and let `c` be a submultiplicative sequence in `[0, 1]` with `c 0 = 1`. If
`b ^ q ≤ c q` for arbitrarily large `q`, then `b ^ n ≤ c n` for all `n` (a form of Fekete's
lemma). -/
lemma pow_le_of_submultiplicative {c : ℕ → ℝ} {b : ℝ} (hb_pos : 0 < b) (hb_le : b ≤ 1)
    (hc_zero : c 0 = 1) (hc_nonneg : ∀ n : ℕ, 0 ≤ c n) (hc_le : ∀ n : ℕ, c n ≤ 1)
    (hc_add : ∀ m n : ℕ, c (m + n) ≤ c m * c n) (h_large : ∀ M : ℕ, ∃ q ≥ M, b ^ q ≤ c q)
    (n : ℕ) : b ^ n ≤ c n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp [hc_zero]
  have hc_mul (k : ℕ) : c (n * k) ≤ c n ^ k := by
    induction k with
    | zero => simp [hc_zero]
    | succ k ih => grw [mul_add_one, hc_add, pow_succ, mul_le_mul_of_nonneg_right ih (hc_nonneg n)]
  -- Write `q = n * (q / n) + q % n`.
  have h_div (q : ℕ) (hq : b ^ q ≤ c q) : b ^ n * (b ^ n) ^ (q / n) ≤ c n ^ (q / n) :=
    calc b ^ n * (b ^ n) ^ (q / n) = b ^ (n * (q / n + 1)) := by ring
      _ ≤ b ^ q := pow_le_pow_of_le_one hb_pos.le hb_le (Nat.lt_mul_div_succ q hn).le
      _ ≤ c (n * (q / n) + q % n) := by rwa [Nat.div_add_mod]
      _ ≤ c (n * (q / n)) * c (q % n) := hc_add _ _
      _ ≤ c (n * (q / n)) := mul_le_of_le_one_right (hc_nonneg _) (hc_le _)
      _ ≤ c n ^ (q / n) := hc_mul _
  -- If `c n / b ^ n` were less than `1`, its powers would fall below `b ^ n` as `q → ∞`.
  by_contra! h_lt
  have hbn : 0 < b ^ n := pow_pos hb_pos n
  have h_ratio : c n / b ^ n < 1 := (div_lt_one hbn).2 h_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hbn h_ratio
  obtain ⟨q, hq_ge, hq⟩ := h_large (k * n)
  refine hk.not_ge ?_
  calc b ^ n ≤ (c n / b ^ n) ^ (q / n) := by
        rw [div_pow, le_div_iff₀ (pow_pos hbn _)]
        exact h_div q hq
    _ ≤ (c n / b ^ n) ^ k := pow_le_pow_of_le_one (div_nonneg (hc_nonneg n) hbn.le) h_ratio.le
        ((Nat.le_div_iff_mul_le hn).2 hq_ge)

variable {p : ℕ} [Fact p.Prime]

/-- Legendre's bound `v((n + 1)!) ≤ n / (p - 1)`, for the norm of `ℂ_p`. -/
lemma rpow_pow_le_norm_factorial_succ (n : ℕ) :
    ((p : ℝ) ^ (-(1 / (p - 1)) : ℝ)) ^ n ≤ ‖((n + 1)! : ℂ_[p])‖ := by
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have h_legendre : ((p : ℝ) - 1) * padicValNat p (n + 1)! ≤ n := by
    rw [← Nat.cast_pred (Fact.out : p.Prime).pos, Nat.padicValNat_def]
    exact mod_cast Nat.le_of_lt_succ
      (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p n.succ_ne_zero)
  calc ((p : ℝ) ^ (-(1 / (p - 1)) : ℝ)) ^ n = (p : ℝ) ^ (-(n / (p - 1)) : ℝ) := by
        rw [← Real.rpow_mul_natCast (by positivity), neg_mul, one_div_mul_eq_div]
    _ ≤ (p : ℝ) ^ (-(padicValNat p (n + 1)! : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp.le
      (neg_le_neg ((le_div_iff₀' (sub_pos.2 hp)).2 h_legendre))
    _ = ‖((n + 1)! : ℂ_[p])‖ := by
        simp [norm_natCast_eq_inv_pow_padicValNat, factorial_ne_zero, Real.rpow_neg]

/-- Differentiating `g(z₀ + z₁)` `m` times in `z₀` and `n` times in `z₁` at `0` gives
`g⁽ᵐ⁺ⁿ⁾(0)`. Here `linearSeries ![1, 1]` is the linear form `z₀ + z₁`. -/
lemma factorial_mul_coeff_subst_add (g : ℂ_[p]⟦X⟧) (m n : ℕ) :
    m ! * n ! * MvPowerSeries.coeff (.single 0 m + .single 1 n) (g.subst (linearSeries ![1, 1])) =
      (m + n)! * coeff (m + n) g := by
  simp [coeff_subst_linearSeries, factorial_ne_zero, mul_div_cancel₀]

/-- The coefficient of `z₀ ^ m z₁ ^ n` in `g(z₀) h(z₁)` is the product of the `m`-th coefficient
of `g` and the `n`-th coefficient of `h`. Here `linearSeries ![1, 0]` and `linearSeries ![0, 1]` are
the linear forms `z₀` and `z₁`. -/
lemma coeff_subst_mul_subst (g h : ℂ_[p]⟦X⟧) (m n : ℕ) :
    MvPowerSeries.coeff (.single 0 m + .single 1 n)
      (g.subst (linearSeries ![1, 0]) * h.subst (linearSeries ![0, 1])) =
      coeff m g * coeff n h := by
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (.single 0 m, .single 1 n) (by simp)]
  · simp [coeff_subst_linearSeries, factorial_ne_zero]
  · -- In any other term `z₁` occurs in the first factor or `z₀` in the second.
    rintro ⟨a, b⟩ h_mem h_ne
    have h_add : a 0 + b 0 = m ∧ a 1 + b 1 = n := by simpa [Finsupp.ext_iff] using h_mem
    have h_not : ¬(a 0 = m ∧ a 1 = 0 ∧ b 0 = 0 ∧ b 1 = n) := by simpa [Finsupp.ext_iff] using h_ne
    obtain ha | hb : a 1 ≠ 0 ∨ b 0 ≠ 0 := by omega
    · simp [coeff_subst_linearSeries, ha]
    · simp [coeff_subst_linearSeries, hb]

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-- The greatest norm of `g⁽ⁿ⁾(0) = n! · coeff n g` for `g` in `𝒪[[y]] = C.integralSeriesRing`; it
is `p ^ (-v)` for the least valuation `v` of these derivatives. -/
noncomputable def maxDerivNorm (n : ℕ) : ℝ :=
  sSup ((fun g : ℂ_[p]⟦X⟧ ↦ ‖n ! * coeff n g‖) '' C.integralSeriesRing)

/-- Among the `g` in `C.integralSeriesRing`, the power series in `y` over the valuation ring of
`ℂ_p`, the greatest norm of `g⁽ⁿ⁾(0) = n! · coeff n g` is attained by a power of `y`. -/
lemma exists_isGreatest_norm_deriv (n : ℕ) : ∃ i : ℕ, IsGreatest
    ((fun g : ℂ_[p]⟦X⟧ ↦ ‖n ! * coeff n g‖) '' C.integralSeriesRing)
    ‖n ! * coeff n (taylorVia ιₚ C.translatedY ^ i)‖ := by
  obtain ⟨i, h_max⟩ : ∃ i : ℕ, ∀ g ∈ C.integralSeriesRing,
      ‖coeff n g‖ ≤ ‖coeff n (taylorVia ιₚ C.translatedY ^ i)‖ := by
    have hy : HasSubst (taylorVia ιₚ C.translatedY) := .of_constantCoeff_zero' (by simp)
    obtain ⟨e, -, he⟩ := exists_monomial_max_norm_coeff hy.const 1 (.single () n)
    refine ⟨e (), fun g hg ↦ ?_⟩
    obtain ⟨G, rfl⟩ := C.mem_integralSeriesRing.1 hg
    simpa [PowerSeries.subst, PowerSeries.coeff] using he G
  refine ⟨i, Set.mem_image_of_mem _ (pow_mem C.isSeriesGenerator_translatedY.generator_mem i),
    Set.forall_mem_image.2 fun g hg ↦ ?_⟩
  simpa [norm_mul] using mul_le_mul_of_nonneg_left (h_max g hg) (norm_nonneg _)

/-- The greatest norm `C.maxDerivNorm n` of `g⁽ⁿ⁾(0) = n! · coeff n g` is attained by some `g` in
`𝒪[[y]] = C.integralSeriesRing`. -/
lemma exists_norm_deriv_eq_maxDerivNorm (n : ℕ) :
    ∃ g ∈ C.integralSeriesRing, ‖n ! * coeff n g‖ = C.maxDerivNorm (p := p) n :=
  (C.exists_isGreatest_norm_deriv n).elim fun _i hi ↦ hi.csSup_mem

variable {C} in
/-- For `g` in `𝒪[[y]] = C.integralSeriesRing`, the norm of `g⁽ⁿ⁾(0) = n! · coeff n g` is at most
`C.maxDerivNorm n`. -/
lemma norm_deriv_le_maxDerivNorm {g : ℂ_[p]⟦X⟧} (hg : g ∈ C.integralSeriesRing) (n : ℕ) :
    ‖n ! * coeff n g‖ ≤ C.maxDerivNorm n :=
  (C.exists_isGreatest_norm_deriv n).elim fun _i hi ↦
    le_csSup hi.bddAbove (Set.mem_image_of_mem _ hg)

lemma maxDerivNorm_nonneg (n : ℕ) : 0 ≤ C.maxDerivNorm (p := p) n :=
  (norm_nonneg _).trans (norm_deriv_le_maxDerivNorm (zero_mem C.integralSeriesRing) n)

variable [PrimeSevenModEight d]

variable {C} in
/-- If `g` lies in `C.integralSeriesRing`, the power series in `y` over the valuation ring of `ℂ_p`,
then `g⁽ⁿ⁾(0) = n! · coeff n g` has norm at most `1`, as this ring is stable under
differentiation. -/
lemma norm_deriv_le_one {g : ℂ_[p]⟦X⟧} (hg : g ∈ C.integralSeriesRing) (n : ℕ) :
    ‖n ! * coeff n g‖ ≤ 1 := by
  induction n generalizing g with
  | zero =>
    simpa using (C.isSeriesGenerator_translatedY.norm_constantCoeff_le_one_and_norm_coeff_one_le_one
      hg).1
  | succ n ih =>
    have h_deriv : ((n + 1)! : ℂ_[p]) * coeff (n + 1) g = n ! * coeff n (d⁄dX g) := by
      simp [coeff_derivative, factorial_succ, mul_assoc, mul_comm]
    simpa [h_deriv] using ih (C.derivative_mem_integralSeriesRing hg)

lemma maxDerivNorm_le_one (n : ℕ) : C.maxDerivNorm (p := p) n ≤ 1 :=
  (C.exists_norm_deriv_eq_maxDerivNorm n).elim fun _g ⟨hg, h_eq⟩ ↦
    h_eq.ge.trans (norm_deriv_le_one hg n)

/-- The greatest norm `C.maxDerivNorm 0` of `g(0)`, for `g` in `𝒪[[y]] = C.integralSeriesRing`, is
`1`, attained by the series `1`. -/
lemma maxDerivNorm_zero : C.maxDerivNorm (p := p) 0 = 1 :=
  (C.maxDerivNorm_le_one 0).antisymm (by simpa using norm_deriv_le_maxDerivNorm (one_mem _) 0)

omit [PrimeSevenModEight d] in
/-- Let `μ_i z = linearSeries (μ i)` be the linear form with coefficients `μ i`. For some monomial
`∏ y(μ_i z) ^ e i`, the norm of its coefficient at `α` bounds that of every element of
`C.multiSeriesRing μ`, the ring of power series in the `y(μ_i z)` over the valuation ring of
`ℂ_p`. -/
lemma exists_norm_coeff_le_norm_coeff_prod_pow {I σ : Type} [Fintype I] [Fintype σ]
    (μ : I → σ → ℂ_[p]) (α : σ →₀ ℕ) : ∃ e : I → ℕ, ∀ g ∈ C.multiSeriesRing μ,
    ‖MvPowerSeries.coeff α g‖ ≤ ‖MvPowerSeries.coeff α
      (∏ i : I, (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i)) ^ e i)‖ := by
  obtain ⟨e, -, he⟩ := exists_monomial_max_norm_coeff (C.hasSubst_translatedY_subst μ) 1 α
  refine ⟨e, fun g hg ↦ ?_⟩
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hg
  simpa only [mul_one] using he G

/-- Substituting `linearSeries ![1, 1]` replaces `z` by `z₀ + z₁`. The coefficient of
`z₀ ^ m z₁ ^ n` in `y(z₀ + z₁) ^ j` has norm at most that of `coeff m (y ^ a) * coeff n (y ^ b)` for
some `a` and `b`. -/
lemma exists_norm_coeff_subst_add_le (j m n : ℕ) : ∃ a b : ℕ,
    ‖MvPowerSeries.coeff (.single 0 m + .single 1 n)
      ((taylorVia ιₚ C.translatedY ^ j).subst (linearSeries ![(1 : ℂ_[p]), 1]))‖ ≤
      ‖coeff m (taylorVia ιₚ C.translatedY ^ a) * coeff n (taylorVia ιₚ C.translatedY ^ b)‖ := by
  set y : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedY
  have h_mem : (y ^ j).subst (linearSeries ![(1 : ℂ_[p]), 1]) ∈ C.multiSeriesRing
      ![![1, 0], ![0, 1]] := by
    rw [subst_pow (by simp), show (![1, 1] : Fin 2 → ℂ_[p]) = 1 by simp [funext_iff]]
    exact pow_mem C.translatedY_add_mem_multiSeriesRing j
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → ℕ, ∀ g ∈ C.multiSeriesRing ![![1, 0], ![0, 1]],
      ‖MvPowerSeries.coeff (.single 0 m + .single 1 n) g‖ ≤
        ‖MvPowerSeries.coeff (.single 0 m + .single 1 n) (∏ i : Fin 2,
          y.subst (linearSeries (![![(1 : ℂ_[p]), 0], ![0, 1]] i)) ^ e i)‖ :=
    C.exists_norm_coeff_le_norm_coeff_prod_pow _ _
  refine ⟨e 0, e 1, (he _ h_mem).trans_eq ?_⟩
  simp [Fin.prod_univ_two, ← subst_pow, coeff_subst_mul_subst]

/-- The greatest norm `C.maxDerivNorm n` of `g⁽ⁿ⁾(0)`, for `g` a power series in `y` over the
valuation ring of `ℂ_p`, is submultiplicative in `n`: the least valuation is superadditive. -/
lemma maxDerivNorm_add_le (m n : ℕ) :
    C.maxDerivNorm (p := p) (m + n) ≤ C.maxDerivNorm (p := p) m * C.maxDerivNorm (p := p) n := by
  -- Differentiate `y(z₀ + z₁) ^ j`, an integral series in `y(z₀)` and `y(z₁)`, `m` times in `z₀`
  -- and `n` times in `z₁`.
  let y : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedY
  have hy : y ∈ C.integralSeriesRing := C.isSeriesGenerator_translatedY.generator_mem
  obtain ⟨j, hj⟩ := C.exists_isGreatest_norm_deriv (p := p) (m + n)
  obtain ⟨a, b, h_coeff⟩ := C.exists_norm_coeff_subst_add_le (p := p) j m n
  calc C.maxDerivNorm (m + n) = ‖(m + n)! * coeff (m + n) (y ^ j)‖ := hj.csSup_eq
    _ = ‖(m ! * n ! : ℂ_[p])‖ * ‖MvPowerSeries.coeff (.single 0 m + .single 1 n)
          ((y ^ j).subst (linearSeries ![(1 : ℂ_[p]), 1]))‖ := by
      rw [← factorial_mul_coeff_subst_add, norm_mul]
    _ ≤ ‖(m ! * n ! : ℂ_[p])‖ * ‖coeff m (y ^ a) * coeff n (y ^ b)‖ := by gcongr
    _ = ‖m ! * coeff m (y ^ a)‖ * ‖n ! * coeff n (y ^ b)‖ := by simp [mul_mul_mul_comm]
    _ ≤ C.maxDerivNorm m * C.maxDerivNorm n :=
      mul_le_mul (norm_deriv_le_maxDerivNorm (pow_mem hy a) m)
        (norm_deriv_le_maxDerivNorm (pow_mem hy b) n) (norm_nonneg _) (C.maxDerivNorm_nonneg m)

/-- Let `π_p` be `√-d` if `p = d` and `p` otherwise, and let `piPrimeInt d` be its image under the
map `ιₚ : ℂ →+* ℂ_[p]` of `PadicPlace p`, an integer of norm less than `1`. An integer of `ℂ_p`
that is `1` modulo `piPrimeInt d` has norm `1`. -/
lemma norm_eq_one_of_piPrimeInt_dvd_sub_one {x : valRingCp p} (hx : piPrimeInt d ∣ x - 1) :
    ‖(x : ℂ_[p])‖ = 1 := by
  obtain ⟨c, hc⟩ := hx
  set a : ℂ_[p] := ((piPrimeInt d * c : valRingCp p) : ℂ_[p]) with ha
  have h_small : ‖a‖ < ‖(1 : ℂ_[p])‖ := by
    rw [ha, Subring.coe_mul, norm_mul, norm_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) c.property).trans_lt (norm_piPrime_lt_one d)
  calc ‖(x : ℂ_[p])‖ = ‖a + 1‖ := by rw [eq_add_of_sub_eq hc, Subring.coe_add, Subring.coe_one]
    _ = max ‖a‖ ‖(1 : ℂ_[p])‖ := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_small.ne
    _ = 1 := by rw [max_eq_right h_small.le, norm_one]

/-- Let `q = primeNorm d p` be the norm of a prime of `ℚ(√-d)` above `p`. If `n + 1` is a power of
`q`, then the coefficient of `z ^ (n + 1)` in `C.formalParam`, the part of `y` in degrees `≡ 1` mod
`q - 1`, has valuation `-n ρ_p`. -/
lemma norm_coeff_formalParam_of_eq_primeNorm_pow {n j : ℕ} (hn : n + 1 = primeNorm d p ^ j) :
    ‖coeff (n + 1) C.formalParam‖ = ((p : ℝ) ^ varpiValuation d p) ^ n := by
  -- Take `ϖ` of valuation `ρ_p`. The series `Y(z) = C.formalParam(ϖ z) / ϖ` is integral, and its
  -- coefficient of `z ^ (n + 1)` is `1` modulo `piPrimeInt d`, which has norm less than `1`.
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ϖ, Y, hϖ, h_scale, -, h_coeff⟩ := C.exists_scaled_formalParam
  have h_dvd : piPrimeInt d ∣ coeff (n + 1) Y - 1 := by
    simpa only [ite_eq_left (⟨j, hn⟩ : ∃ i : ℕ, n + 1 = primeNorm d p ^ i)] using h_coeff (n + 1)
  have h_eq : ϖ ^ (n + 1) * coeff (n + 1) C.formalParam = ϖ * (coeff (n + 1) Y : valRingCp p) := by
    rw [← coeff_rescale, h_scale, coeff_smul, coeff_seriesToCp, smul_eq_mul]
  have h_norm : ‖ϖ‖ * (‖ϖ‖ ^ n * ‖coeff (n + 1) C.formalParam‖) = ‖ϖ‖ * 1 := by
    rw [← norm_eq_one_of_piPrimeInt_dvd_sub_one h_dvd, ← norm_mul ϖ, ← h_eq, norm_mul, norm_pow]
    ring
  calc ‖coeff (n + 1) C.formalParam‖ = (‖ϖ‖ ^ n)⁻¹ := eq_inv_of_mul_eq_one_right
        (mul_left_cancel₀ (hϖ.trans_ne (Real.rpow_pos_of_pos hp _).ne') h_norm)
    _ = ((p : ℝ) ^ varpiValuation d p) ^ n := by rw [hϖ, Real.rpow_neg hp.le, inv_pow, inv_inv]

/-- Let `q = primeNorm d p` be the norm of a prime of `ℚ(√-d)` above `p`. If `n + 1` is a power of
`q`, then the greatest norm `C.maxDerivNorm (n + 1)` of `g⁽ⁿ⁺¹⁾(0)`, for `g` a power series in `y`
over the valuation ring of `ℂ_p`, is at least `p ^ (-n γ_p)`. -/
lemma pow_le_maxDerivNorm_of_eq_primeNorm_pow {n j : ℕ} (hn : n + 1 = primeNorm d p ^ j) :
    ((p : ℝ) ^ (-gammaPrime d p)) ^ n ≤ C.maxDerivNorm (p := p) (n + 1) := by
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  calc ((p : ℝ) ^ (-gammaPrime d p)) ^ n
      = ((p : ℝ) ^ (-(1 / (p - 1)) : ℝ)) ^ n * ((p : ℝ) ^ varpiValuation d p) ^ n := by
        rw [← mul_pow, ← Real.rpow_add hp, neg_add_eq_sub, gammaPrime, neg_sub]
    _ ≤ ‖(n + 1)! * coeff (n + 1) C.formalParam‖ := by
        grw [norm_mul, C.norm_coeff_formalParam_of_eq_primeNorm_pow hn,
          rpow_pow_le_norm_factorial_succ]
    _ ≤ C.maxDerivNorm (n + 1) :=
        norm_deriv_le_maxDerivNorm C.isSeriesGenerator_formalParam.generator_mem _

/-- The limit on Katz's divisibility of derivatives: no divisibility better than the rate `γ_p`
holds for all series.

For every `n` there is `f` in `C.integralSeriesRing`, the power series in `y` over the valuation
ring of `ℂ_p`, whose derivative `f⁽ⁿ⁾(0) = n! · coeff n f` has norm at least `p ^ (-n γ_p)`. -/
lemma katz_divisibility_limit (n : ℕ) : ∃ f ∈ C.integralSeriesRing (p := p),
    ((p : ℝ) ^ (-gammaPrime d p)) ^ n ≤ ‖n ! * coeff n f‖ := by
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  -- With `b = p ^ (-γ_p)`, the bound `b ^ q ≤ C.maxDerivNorm q` holds at the powers of
  -- `primeNorm d p`, and submultiplicativity carries it to every `n`.
  set b : ℝ := p ^ (-gammaPrime d p)
  have hb_pos : 0 < b := by positivity
  have hb_le : b ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hp.le (neg_nonpos.2 (gammaPrime_nonneg d p))
  have h_large (M : ℕ) : ∃ q ≥ M, b ^ q ≤ C.maxDerivNorm q := by
    have hM : M < primeNorm d p ^ M := Nat.lt_pow_self (one_lt_primeNorm d p)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 1 = primeNorm d p ^ M := Nat.exists_add_one_eq.2 hM.pos
    refine ⟨m + 1, hM.le.trans hm.ge, ?_⟩
    calc b ^ (m + 1) ≤ b ^ m := pow_le_pow_of_le_one hb_pos.le hb_le m.le_succ
      _ ≤ C.maxDerivNorm (m + 1) := C.pow_le_maxDerivNorm_of_eq_primeNorm_pow hm
  have h_le : b ^ n ≤ C.maxDerivNorm n :=
    pow_le_of_submultiplicative hb_pos hb_le C.maxDerivNorm_zero C.maxDerivNorm_nonneg
      C.maxDerivNorm_le_one C.maxDerivNorm_add_le h_large n
  obtain ⟨f, hf, h_eq⟩ : ∃ f ∈ C.integralSeriesRing (p := p),
      ‖n ! * coeff n f‖ = C.maxDerivNorm n := C.exists_norm_deriv_eq_maxDerivNorm n
  exact ⟨f, hf, h_le.trans h_eq.ge⟩

end CMLattice

/-!
## Exact cyclic carries, universal divided-power divisibility, and ordinary runs

This section formalises the purely algebraic and combinatorial cyclic-carry engine of
`sharpness-cyclic-carries.md` (eqs. (15)–(29) and the `erh-31` telescoping refinement) and
`sharpness-all-primes-analysis.md` (§3, eqs. (3)–(3a)):

* `CyclicCarries.carryVec` and `CyclicCarries.carryRem`: least nonnegative fixed point `(k, r)` of
  `k (i + 1) = (N i + k i) / q (i + 1)` on a cyclic index `ZMod c` (`q i ≥ 2`), with
  `r i < q (i + 1)` and `r ≠ 0` whenever `N ≠ 0`.
* `CyclicCarries.padicValNat_carryA_eq` and `CyclicCarries.norm_carryA_sub_mul_carryB`: exact
  base-`p` digit valuation `(p - 1) v_p(A) = ∑ s_p(N_i) - ∑ s_p(r_i)` and strict non-cancellation
  `v_p(Q B) > v_p(A)`.
* `CyclicCarries.sum_carryRem_mul_le`, `CyclicCarries.exact_carry_valuation_eq`, and
  `CyclicCarries.ordinary_run_carry_spec`: the `erh-31` telescoping radius bound
  `∑ r_i ρ_i ≤ ∑ d_i`, the exact carry valuation formula eq. (3a), and the simultaneous
  ordinary-run unit criterion eq. (3).
-/

namespace CyclicCarries

open Finset Nat

section Combinatorics

variable {c : ℕ} [NeZero c]

/-- One simultaneous iteration step of the cyclic carry operator `k (i + 1) = ⌊(N i + k i) / q (i + 1)⌋`,
indexed on `ZMod c` so `(i - 1) + 1 = i`. -/
def carryStep (q N k : ZMod c → ℕ) (i : ZMod c) : ℕ :=
  (N (i - 1) + k (i - 1)) / q i

omit [NeZero c] in
lemma carryStep_mono {q N k₁ k₂ : ZMod c → ℕ} (h : ∀ i, k₁ i ≤ k₂ i) (i : ZMod c) :
    carryStep q N k₁ i ≤ carryStep q N k₂ i :=
  Nat.div_le_div_right (Nat.add_le_add_left (h (i - 1)) _)

omit [NeZero c] in
lemma carryStep_iterate_mono (q N : ZMod c → ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (i : ZMod c) :
    (carryStep q N)^[n₁] 0 i ≤ (carryStep q N)^[n₂] 0 i := by
  have h_step (m : ℕ) (j : ZMod c) :
      (carryStep q N)^[m] 0 j ≤ (carryStep q N)^[m + 1] 0 j := by
    induction m generalizing j with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact carryStep_mono ih j
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (h_step m i)

lemma carryStep_iterate_le_sup {q N : ZMod c → ℕ} (hq : ∀ i, 2 ≤ q i) (n : ℕ) (i : ZMod c) :
    (carryStep q N)^[n] 0 i ≤ Finset.univ.sup N := by
  induction n generalizing i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hq_pos : 0 < q i := by linarith [hq i]
    refine (Nat.div_le_iff_le_mul_add_pred hq_pos).2 ?_
    have hN : N (i - 1) ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ (i - 1))
    have hk : (carryStep q N)^[n] 0 (i - 1) ≤ Finset.univ.sup N := ih (i - 1)
    have h2 : 2 * Finset.univ.sup N ≤ q i * Finset.univ.sup N :=
      Nat.mul_le_mul_right _ (hq i)
    omega

/-- The least nonnegative fixed point of `k (i + 1) = ⌊(N i + k i) / q (i + 1)⌋`
(`sharpness-cyclic-carries.md` eq. (17)), reached within `c * sup N` monotone iterations from `0`. -/
def carryVec (q N : ZMod c → ℕ) : ZMod c → ℕ :=
  (carryStep q N)^[c * Finset.univ.sup N] 0

/-- The cyclic carry remainder `r i = N i + k i - q (i + 1) * k (i + 1)`
(`sharpness-cyclic-carries.md` eq. (17)). -/
def carryRem (q N : ZMod c → ℕ) (i : ZMod c) : ℕ :=
  N i + carryVec q N i - q (i + 1) * carryVec q N (i + 1)

lemma carryStep_carryVec_eq {q N : ZMod c → ℕ} (hq : ∀ i, 2 ≤ q i) :
    carryStep q N (carryVec q N) = carryVec q N := by
  let S (n : ℕ) : ℕ := ∑ i : ZMod c, (carryStep q N)^[n] 0 i
  have hS_le (n : ℕ) : S n ≤ c * Finset.univ.sup N := by
    calc S n ≤ ∑ _i : ZMod c, Finset.univ.sup N :=
          Finset.sum_le_sum fun i _ ↦ carryStep_iterate_le_sup hq n i
      _ = c * Finset.univ.sup N := by simp [ZMod.card]
  have hS_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : S n₁ ≤ S n₂ :=
    Finset.sum_le_sum fun i _ ↦ carryStep_iterate_mono q N h i
  -- If `S (m + 1) = S m`, monotonicity forces `(carryStep q N)^[m + 1] 0 = (carryStep q N)^[m] 0`.
  have h_eq_of_S_eq {m : ℕ} (hm : S (m + 1) = S m) :
      carryStep q N ((carryStep q N)^[m] 0) = (carryStep q N)^[m] 0 := by
    ext i
    have hle : ∀ j ∈ (Finset.univ : Finset (ZMod c)),
        (carryStep q N)^[m] 0 j ≤ (carryStep q N)^[m + 1] 0 j :=
      fun j _ ↦ carryStep_iterate_mono q N (Nat.le_succ m) j
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hm.symm i (Finset.mem_univ i)
    simpa only [Function.iterate_succ_apply'] using heq.symm
  -- Find a stabilisation index `m ≤ c * sup N` by boundedness of `S`.
  have h_exists : ∃ m ≤ c * Finset.univ.sup N, S (m + 1) = S m := by
    by_contra h_none
    push Not at h_none
    have h_strict (m : ℕ) (hm : m ≤ c * Finset.univ.sup N + 1) : m ≤ S m := by
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hlt : S m < S (m + 1) :=
          lt_of_le_of_ne (hS_mono (Nat.le_succ m)) (h_none m (by omega)).symm
        have := ih (by omega)
        omega
    have := h_strict (c * Finset.univ.sup N + 1) le_rfl
    have := hS_le (c * Finset.univ.sup N + 1)
    omega
  obtain ⟨m, hm_le, hm_eq⟩ := h_exists
  have h_fix : carryStep q N ((carryStep q N)^[m] 0) = (carryStep q N)^[m] 0 :=
    h_eq_of_S_eq hm_eq
  have h_const (d : ℕ) : (carryStep q N)^[m + d] 0 = (carryStep q N)^[m] 0 := by
    induction d with
    | zero => rfl
    | succ d ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, h_fix]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm_le
  rw [carryVec, hd, h_const d, h_fix]

/-- Fixed-point equation `k (i + 1) = (N i + k i) / q (i + 1)` (`sharpness-cyclic-carries.md` eq. (17)). -/
lemma carryVec_succ_eq {q : ZMod c → ℕ} (N : ZMod c → ℕ) (hq : ∀ i, 2 ≤ q i) (i : ZMod c) :
    carryVec q N (i + 1) = (N i + carryVec q N i) / q (i + 1) := by
  have h := congrFun (carryStep_carryVec_eq (N := N) hq) (i + 1)
  simpa only [carryStep, add_sub_cancel_right] using h.symm

/-- Minimality: `carryVec q N` is below every pre-fixed point of `carryStep q N`. -/
lemma carryVec_le_of_fixed {q N k' : ZMod c → ℕ} (hk' : ∀ i, carryStep q N k' i ≤ k' i)
    (i : ZMod c) : carryVec q N i ≤ k' i := by
  suffices ∀ n i, (carryStep q N)^[n] 0 i ≤ k' i from this _ i
  intro n
  induction n with
  | zero => intro i; exact Nat.zero_le _
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact (carryStep_mono ih i).trans (hk' i)

lemma add_carryVec_eq {q : ZMod c → ℕ} (N : ZMod c → ℕ) (hq : ∀ i, 2 ≤ q i) (i : ZMod c) :
    N i + carryVec q N i = carryRem q N i + q (i + 1) * carryVec q N (i + 1) := by
  rw [carryRem, carryVec_succ_eq N hq i]
  have h_le : q (i + 1) * ((N i + carryVec q N i) / q (i + 1)) ≤ N i + carryVec q N i :=
    Nat.mul_div_le _ _
  omega

lemma carryRem_eq_mod {q : ZMod c → ℕ} (N : ZMod c → ℕ) (hq : ∀ i, 2 ≤ q i) (i : ZMod c) :
    carryRem q N i = (N i + carryVec q N i) % q (i + 1) := by
  have h := add_carryVec_eq N hq i
  have hdiv := Nat.div_add_mod (N i + carryVec q N i) (q (i + 1))
  rw [carryVec_succ_eq N hq i] at h
  omega

lemma carryRem_lt {q : ZMod c → ℕ} (N : ZMod c → ℕ) (hq : ∀ i, 2 ≤ q i) (i : ZMod c) :
    carryRem q N i < q (i + 1) := by
  rw [carryRem_eq_mod N hq i]
  exact Nat.mod_lt _ (by linarith [hq (i + 1)])

/-- If `N ≠ 0`, then at least one carry remainder `r i` is strictly positive
(`sharpness-cyclic-carries.md` eq. (18)). -/
lemma exists_carryRem_pos {q N : ZMod c → ℕ} (hq : ∀ i, 2 ≤ q i) (hN : ∃ i, 0 < N i) :
    ∃ i : ZMod c, 0 < carryRem q N i := by
  by_contra h_all
  push Not at h_all
  have hr0 (i : ZMod c) : carryRem q N i = 0 := Nat.eq_zero_of_le_zero (h_all i)
  -- If some `k i = 0`, stepping backwards around the cycle forces all `k` and `N` to vanish.
  by_cases h_pos : ∀ i : ZMod c, 0 < carryVec q N i
  · -- Otherwise `k - 1` is a strictly smaller nonnegative pre-fixed point, contradicting minimality.
    let k' (i : ZMod c) : ℕ := carryVec q N i - 1
    have h_step (i : ZMod c) : carryStep q N k' i ≤ k' i := by
      have h_eq := add_carryVec_eq N hq (i - 1)
      rw [sub_add_cancel, hr0 (i - 1), zero_add] at h_eq
      have hk1 : 1 ≤ carryVec q N (i - 1) := h_pos (i - 1)
      have hk2 : 1 ≤ carryVec q N i := h_pos i
      have hq2 : 2 ≤ q i := hq i
      show (N (i - 1) + (carryVec q N (i - 1) - 1)) / q i ≤ carryVec q N i - 1
      have h_lt : N (i - 1) + (carryVec q N (i - 1) - 1) < q i * carryVec q N i := by omega
      have h_le : (N (i - 1) + (carryVec q N (i - 1) - 1)) / q i < carryVec q N i :=
        (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [mul_comm])
      omega
    obtain ⟨i₀, _⟩ := hN
    have hle : carryVec q N i₀ ≤ carryVec q N i₀ - 1 := carryVec_le_of_fixed h_step i₀
    have hk0 := h_pos i₀
    omega
  · push Not at h_pos
    obtain ⟨j₀, hj₀⟩ := h_pos
    have h_back (n : ℕ) : carryVec q N (j₀ - n) = 0 ∧ N (j₀ - ((n + 1 : ℕ) : ZMod c)) = 0 := by
      induction n with
      | zero =>
        have h0 : carryVec q N j₀ = 0 := Nat.eq_zero_of_le_zero hj₀
        have h_eq := add_carryVec_eq N hq (j₀ - 1)
        rw [sub_add_cancel, h0, hr0, mul_zero, add_zero] at h_eq
        refine ⟨by simpa using h0, ?_⟩
        simpa using (Nat.add_eq_zero_iff.1 h_eq).1
      | succ n ih =>
        have h_eq1 := add_carryVec_eq N hq (j₀ - ((n + 1 : ℕ) : ZMod c))
        have h_sub : j₀ - ((n + 1 : ℕ) : ZMod c) + 1 = j₀ - (n : ZMod c) := by push_cast; ring
        rw [h_sub, ih.1, hr0, mul_zero, add_zero] at h_eq1
        have h_k : carryVec q N (j₀ - ((n + 1 : ℕ) : ZMod c)) = 0 := (Nat.add_eq_zero_iff.1 h_eq1).2
        have h_eq2 := add_carryVec_eq N hq (j₀ - ((n + 2 : ℕ) : ZMod c))
        have h_sub2 : j₀ - ((n + 2 : ℕ) : ZMod c) + 1 = j₀ - ((n + 1 : ℕ) : ZMod c) := by
          push_cast; ring
        rw [h_sub2, h_k, hr0, mul_zero, add_zero] at h_eq2
        exact ⟨h_k, (Nat.add_eq_zero_iff.1 h_eq2).1⟩
    obtain ⟨i₀, hi₀⟩ := hN
    let n : ℕ := ((j₀ - i₀ - 1 : ZMod c)).val
    have h_idx : j₀ - ((n + 1 : ℕ) : ZMod c) = i₀ := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      ring
    have hN0 := (h_back n).2
    rw [h_idx] at hN0
    omega

/-- The `erh-31` telescoping radius bound (`sharpness-cyclic-carries.md` eqs. (26)–(27) & refinement):
if `q (i + 1) * ρ i = ρ (i + 1) + d (i + 1)` and `0 ≤ ρ i`, then `∑ r_i ρ_i ≤ ∑ d_i`. -/
lemma sum_carryRem_mul_le {q N : ZMod c → ℕ} (hq : ∀ i, 2 ≤ q i)
    {ρ d : ZMod c → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (h_rec : ∀ i, (q (i + 1) : ℝ) * ρ i = ρ (i + 1) + d (i + 1)) :
    ∑ i : ZMod c, (carryRem q N i : ℝ) * ρ i ≤ ∑ i : ZMod c, d i := by
  have h_step (i : ZMod c) :
      (carryRem q N i : ℝ) * ρ i ≤ ((q (i + 1) : ℝ) - 1) * ρ i := by
    have hlt : carryRem q N i + 1 ≤ q (i + 1) := carryRem_lt N hq i
    have hr : (carryRem q N i : ℝ) ≤ (q (i + 1) : ℝ) - 1 := by
      have : (carryRem q N i : ℝ) + 1 ≤ (q (i + 1) : ℝ) := by exact_mod_cast hlt
      linarith
    exact mul_le_mul_of_nonneg_right hr (hρ i)
  have h_shift_ρ : ∑ i : ZMod c, ρ (i + 1) = ∑ i : ZMod c, ρ i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod c)) ρ
  have h_shift_d : ∑ i : ZMod c, d (i + 1) = ∑ i : ZMod c, d i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod c)) d
  calc ∑ i : ZMod c, (carryRem q N i : ℝ) * ρ i
      ≤ ∑ i : ZMod c, ((q (i + 1) : ℝ) - 1) * ρ i := Finset.sum_le_sum fun i _ ↦ h_step i
    _ = ∑ i : ZMod c, (ρ (i + 1) + d (i + 1) - ρ i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          linarith [h_rec i]
    _ = ∑ i : ZMod c, d i := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h_shift_ρ, h_shift_d]
          ring

/-- Binomial product `A = ∏ choose (N_i + k_i) k_i` (`sharpness-cyclic-carries.md` eq. (19)). -/
def carryA (q N : ZMod c → ℕ) : ℕ :=
  ∏ i : ZMod c, (N i + carryVec q N i).choose (carryVec q N i)

/-- Subleading cycle product `B = ∏ choose (N_i + k_i - 1) (k_i - 1)` when all `k_i > 0`, and `0`
otherwise (`sharpness-cyclic-carries.md` eq. (19)). -/
def carryB (q N : ZMod c → ℕ) : ℕ :=
  if ∀ i : ZMod c, 0 < carryVec q N i then
    ∏ i : ZMod c, (N i + carryVec q N i - 1).choose (carryVec q N i - 1)
  else 0

lemma carryA_pos (q N : ZMod c → ℕ) : 0 < carryA q N :=
  Finset.prod_pos fun _i _ ↦ Nat.choose_pos (Nat.le_add_left _ _)

/-- Base-`p` digit sum splits cleanly across non-overlapping blocks `r + p ^ g * k` (`r < p ^ g`). -/
lemma digits_sum_add_mul_pow {p : ℕ} (hp : 1 < p) {g r k : ℕ} (hr : r < p ^ g) :
    (p.digits (r + p ^ g * k)).sum = (p.digits r).sum + (p.digits k).sum := by
  induction g generalizing r with
  | zero =>
    have hr0 : r = 0 := Nat.lt_one_iff.1 (by simpa using hr)
    simp [hr0]
  | succ g ih =>
    have hp0 : 0 < p := Nat.zero_lt_of_lt hp
    have h_div_lt : r / p < p ^ g := (Nat.div_lt_iff_lt_mul hp0).2 (by simpa [pow_succ] using hr)
    have h_eq : r + p ^ (g + 1) * k = r % p + p * (r / p + p ^ g * k) := by
      have := Nat.mod_add_div r p
      rw [_root_.pow_succ']
      linarith
    have h_mod : (r + p ^ (g + 1) * k) % p = r % p := by
      rw [h_eq, Nat.add_mul_mod_self_left, Nat.mod_mod]
    have h_div : (r + p ^ (g + 1) * k) / p = r / p + p ^ g * k := by
      rw [h_eq, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (Nat.mod_lt r hp0), zero_add]
    have h_step (n : ℕ) : (p.digits n).sum = n % p + (p.digits (n / p)).sum := by
      by_cases hn : n = 0
      · simp [hn]
      · rw [Nat.digits_def' hp (Nat.pos_of_ne_zero hn), List.sum_cons]
    rw [h_step (r + p ^ (g + 1) * k), h_mod, h_div, ih h_div_lt, h_step r, add_assoc]

private lemma padicValNat_mul_eq {p a b : ℕ} [hp : Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  simp only [Nat.padicValNat_def]
  exact Nat.multiplicity_mul ha hb

private lemma padicValNat_prod_eq {ι : Type*} {p : ℕ} [hp : Fact p.Prime] (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Nat.padicValNat_def]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat_mul_eq (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Exact valuation of `carryA` (`sharpness-cyclic-carries.md` eq. (20)):
`(p - 1) v_p(A) + ∑ s_p(r_i) = ∑ s_p(N_i)`. -/
lemma padicValNat_carryA_eq {p : ℕ} [hp : Fact p.Prime] {g N : ZMod c → ℕ}
    (hg : ∀ i, 1 ≤ g i) :
    (p - 1) * padicValNat p (carryA (fun i ↦ p ^ g i) N) +
        ∑ i : ZMod c, (p.digits (carryRem (fun i ↦ p ^ g i) N i)).sum =
      ∑ i : ZMod c, (p.digits (N i)).sum := by
  let q (i : ZMod c) : ℕ := p ^ g i
  have hq (i : ZMod c) : 2 ≤ q i :=
    hp.out.two_le.trans (Nat.le_self_pow (by linarith [hg i]) p)
  have h_leg (n : ℕ) : (p - 1) * padicValNat p n ! + (p.digits n).sum = n := by
    rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial,
      Nat.sub_add_cancel (digit_sum_le p n)]
  have h_choose_val (i : ZMod c) :
      (p - 1) * padicValNat p ((N i + carryVec q N i).choose (carryVec q N i)) +
          (p.digits (N i + carryVec q N i)).sum =
        (p.digits (N i)).sum + (p.digits (carryVec q N i)).sum := by
    have h_fact : (N i + carryVec q N i).choose (carryVec q N i) *
        ((carryVec q N i)! * (N i)!) = (N i + carryVec q N i)! := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (carryVec q N i) (N i))
      rw [Nat.add_sub_cancel, mul_assoc] at this
      exact this
    have h_val : padicValNat p ((N i + carryVec q N i).choose (carryVec q N i)) +
        padicValNat p (carryVec q N i)! + padicValNat p (N i)! =
        padicValNat p (N i + carryVec q N i)! := by
      have h1 := congrArg (padicValNat p) h_fact
      rw [padicValNat_mul_eq (Nat.choose_pos (Nat.le_add_left _ _)).ne'
            (mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _)),
          padicValNat_mul_eq (factorial_ne_zero _) (factorial_ne_zero _)] at h1
      linarith
    have hL1 := h_leg (N i + carryVec q N i)
    have hL2 := h_leg (N i)
    have hL3 := h_leg (carryVec q N i)
    have h_mul := congrArg ((p - 1) * ·) h_val
    simp only [mul_add] at h_mul
    omega
  have h_prod_val : padicValNat p (carryA q N) =
      ∑ i : ZMod c, padicValNat p ((N i + carryVec q N i).choose (carryVec q N i)) := by
    rw [carryA, padicValNat_prod_eq _ _ fun i _ ↦ (Nat.choose_pos (Nat.le_add_left _ _)).ne']
  have h_split (i : ZMod c) :
      (p.digits (N i + carryVec q N i)).sum =
        (p.digits (carryRem q N i)).sum + (p.digits (carryVec q N (i + 1))).sum := by
    rw [add_carryVec_eq N hq i]
    exact digits_sum_add_mul_pow hp.out.one_lt (carryRem_lt N hq i)
  have h_sum := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (ZMod c))) ↦ h_choose_val i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← h_prod_val, h_split] at h_sum
  have h_shift : ∑ i : ZMod c, (p.digits (carryVec q N (i + 1))).sum =
      ∑ i : ZMod c, (p.digits (carryVec q N i)).sum :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod c)) fun i ↦ (p.digits (carryVec q N i)).sum
  change (p - 1) * padicValNat p (carryA q N) +
      ∑ i : ZMod c, (p.digits (carryRem q N i)).sum = ∑ i : ZMod c, (p.digits (N i)).sum
  omega

/-- Non-cancellation (`sharpness-cyclic-carries.md` eq. (21)): when `N ≠ 0` and all `k_i > 0`,
`v_p(A) < v_p(Q * B)`. -/
lemma padicValNat_carryA_lt_mul_carryB {p : ℕ} [hp : Fact p.Prime] {g N : ZMod c → ℕ}
    (hg : ∀ i, 1 ≤ g i) (hN : ∃ i, 0 < N i)
    (hk : ∀ i : ZMod c, 0 < carryVec (fun j ↦ p ^ g j) N i) :
    padicValNat p (carryA (fun i ↦ p ^ g i) N) <
      padicValNat p ((∏ i : ZMod c, p ^ g i) * carryB (fun i ↦ p ^ g i) N) := by
  let q (i : ZMod c) : ℕ := p ^ g i
  have hq (i : ZMod c) : 2 ≤ q i :=
    hp.out.two_le.trans (Nat.le_self_pow (by linarith [hg i]) p)
  have hk' (i : ZMod c) : 0 < carryVec q N i := hk i
  have h_rel (i : ZMod c) :
      (N i + carryVec q N i) * (N i + carryVec q N i - 1).choose (carryVec q N i - 1) =
        carryVec q N i * (N i + carryVec q N i).choose (carryVec q N i) := by
    have hki := hk' i
    have h1 := Nat.add_one_mul_choose_eq (N i + carryVec q N i - 1) (carryVec q N i - 1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hki] at h1
    linarith [h1]
  have h_prod_eq : (∏ i : ZMod c, (N i + carryVec q N i)) * carryB q N =
      (∏ i : ZMod c, carryVec q N i) * carryA q N := by
    rw [carryA, carryB, ite_eq_left hk', ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ h_rel i
  have h_shift_prod : (∏ i : ZMod c, q (i + 1) * carryVec q N (i + 1)) =
      (∏ i : ZMod c, q i) * (∏ i : ZMod c, carryVec q N i) := by
    rw [← Finset.prod_mul_distrib]
    exact Equiv.prod_comp (Equiv.addRight (1 : ZMod c)) fun i ↦ q i * carryVec q N i
  have h_full : (∏ i : ZMod c, (N i + carryVec q N i)) * ((∏ i : ZMod c, q i) * carryB q N) =
      (∏ i : ZMod c, q (i + 1) * carryVec q N (i + 1)) * carryA q N := by
    calc (∏ i : ZMod c, (N i + carryVec q N i)) * ((∏ i : ZMod c, q i) * carryB q N)
        = (∏ i : ZMod c, q i) * ((∏ i : ZMod c, (N i + carryVec q N i)) * carryB q N) := by ring
      _ = (∏ i : ZMod c, q i) * ((∏ i : ZMod c, carryVec q N i) * carryA q N) := by rw [h_prod_eq]
      _ = ((∏ i : ZMod c, q i) * (∏ i : ZMod c, carryVec q N i)) * carryA q N := by ring
      _ = (∏ i : ZMod c, q (i + 1) * carryVec q N (i + 1)) * carryA q N := by rw [← h_shift_prod]
  have hQ_ne : (∏ i : ZMod c, q i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ hp.out.ne_zero
  have hB_ne : carryB q N ≠ 0 := by
    rw [carryB, ite_eq_left hk']
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦
      (Nat.choose_pos (by have := hk' i; omega)).ne'
  have hNk_ne (i : ZMod c) : N i + carryVec q N i ≠ 0 := by have := hk' i; omega
  have hqk_ne (i : ZMod c) : q (i + 1) * carryVec q N (i + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (hk' _).ne'
  have h_val_eq := congrArg (padicValNat p) h_full
  rw [padicValNat_mul_eq (Finset.prod_ne_zero_iff.2 fun i _ ↦ hNk_ne i) (mul_ne_zero hQ_ne hB_ne),
      padicValNat_mul_eq (Finset.prod_ne_zero_iff.2 fun i _ ↦ hqk_ne i) (carryA_pos q N).ne',
      padicValNat_prod_eq _ _ fun i _ ↦ hNk_ne i,
      padicValNat_prod_eq _ _ fun i _ ↦ hqk_ne i] at h_val_eq
  have h_strict_of_pos (i : ZMod c) (hr_pos : 0 < carryRem q N i) :
      padicValNat p (N i + carryVec q N i) < padicValNat p (q (i + 1) * carryVec q N (i + 1)) := by
    rw [add_carryVec_eq N hq i]
    have h_lt_g : padicValNat p (carryRem q N i) < g (i + 1) := by
      by_contra hge
      push Not at hge
      have hdvd : p ^ g (i + 1) ∣ carryRem q N i := by
        rw [Nat.padicValNat_def] at hge
        exact (Nat.pow_dvd_pow p hge).trans (pow_multiplicity_dvd p _)
      have hle := Nat.le_of_dvd hr_pos hdvd
      exact absurd (carryRem_lt N hq i) (not_lt_of_ge hle)
    have h_strict : padicValNat p (carryRem q N i) <
        padicValNat p (q (i + 1) * carryVec q N (i + 1)) := by
      rw [padicValNat_mul_eq (pow_ne_zero _ hp.out.ne_zero) (hk' _).ne']
      have h_pow : padicValNat p (p ^ g (i + 1)) = g (i + 1) := by
        rw [Nat.padicValNat_def]
        exact multiplicity_pow_self hp.out.ne_zero hp.out.prime.not_isUnit (g (i + 1))
      omega
    have h_le' : padicValNat p (carryRem q N i + q (i + 1) * carryVec q N (i + 1)) ≤
        padicValNat p (carryRem q N i) := by
      by_contra hgt
      push Not at hgt
      have hd1 : p ^ (padicValNat p (carryRem q N i) + 1) ∣
          carryRem q N i + q (i + 1) * carryVec q N (i + 1) := by
        have := pow_multiplicity_dvd p (carryRem q N i + q (i + 1) * carryVec q N (i + 1))
        rw [← Nat.padicValNat_def] at this
        exact (Nat.pow_dvd_pow p hgt).trans this
      have hd2 : p ^ (padicValNat p (carryRem q N i) + 1) ∣
          q (i + 1) * carryVec q N (i + 1) := by
        have := pow_multiplicity_dvd p (q (i + 1) * carryVec q N (i + 1))
        rw [← Nat.padicValNat_def] at this
        exact (Nat.pow_dvd_pow p h_strict).trans this
      have hd3 : p ^ (padicValNat p (carryRem q N i) + 1) ∣ carryRem q N i :=
        (Nat.dvd_add_left hd2).1 hd1
      have hfin : FiniteMultiplicity p (carryRem q N i) :=
        Nat.finiteMultiplicity_iff.2 ⟨hp.out.ne_one, hr_pos⟩
      have h_v : padicValNat p (carryRem q N i) + 1 ≤ padicValNat p (carryRem q N i) := by
        simpa only [Nat.padicValNat_def] using hfin.le_multiplicity_of_pow_dvd hd3
      omega
    exact h_le'.trans_lt h_strict
  have h_le (i : ZMod c) :
      padicValNat p (N i + carryVec q N i) ≤ padicValNat p (q (i + 1) * carryVec q N (i + 1)) := by
    by_cases hr : carryRem q N i = 0
    · rw [add_carryVec_eq N hq i, hr, zero_add]
    · exact (h_strict_of_pos i (Nat.pos_of_ne_zero hr)).le
  obtain ⟨i₀, hi₀⟩ := exists_carryRem_pos hq hN
  have h_sum_lt : ∑ i : ZMod c, padicValNat p (N i + carryVec q N i) <
      ∑ i : ZMod c, padicValNat p (q (i + 1) * carryVec q N (i + 1)) :=
    Finset.sum_lt_sum (fun i _ ↦ h_le i) ⟨i₀, Finset.mem_univ i₀, h_strict_of_pos i₀ hi₀⟩
  change padicValNat p (carryA q N) < padicValNat p ((∏ i : ZMod c, q i) * carryB q N)
  omega

/-- Exact `p`-adic norm of `A - Q B` in `ℂ_[p]` (`sharpness-cyclic-carries.md` eqs. (19)–(21)):
`‖(A : ℂ_[p]) - Q * B‖ = p ^ (-v_p(A))`. -/
lemma norm_carryA_sub_mul_carryB {p : ℕ} [hp : Fact p.Prime] {g N : ZMod c → ℕ}
    (hg : ∀ i, 1 ≤ g i) (hN : ∃ i, 0 < N i) :
    ‖((carryA (fun i ↦ p ^ g i) N : ℤ) -
        (((∏ i : ZMod c, p ^ g i) * carryB (fun i ↦ p ^ g i) N : ℕ) : ℤ) : ℂ_[p])‖ =
      (p : ℝ) ^ (-(padicValNat p (carryA (fun i ↦ p ^ g i) N) : ℝ)) := by
  let q (i : ZMod c) : ℕ := p ^ g i
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hA_norm : ‖(carryA q N : ℂ_[p])‖ = (p : ℝ) ^ (-(padicValNat p (carryA q N) : ℝ)) := by
    rw [norm_natCast_eq_inv_pow_padicValNat (carryA_pos q N).ne', Real.rpow_neg (by positivity),
      Real.rpow_natCast, inv_pow]
  by_cases hk : ∀ i : ZMod c, 0 < carryVec q N i
  · have hQ_ne : (∏ i : ZMod c, q i) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ hp.out.ne_zero
    have hB_ne : carryB q N ≠ 0 := by
      rw [carryB, ite_eq_left hk]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦
        (Nat.choose_pos (by have := hk i; omega)).ne'
    have hQB_norm : ‖(((∏ i : ZMod c, q i) * carryB q N : ℕ) : ℂ_[p])‖ =
        (p : ℝ) ^ (-(padicValNat p ((∏ i : ZMod c, q i) * carryB q N) : ℝ)) := by
      rw [norm_natCast_eq_inv_pow_padicValNat (mul_ne_zero hQ_ne hB_ne),
        Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
    have h_lt : ‖(((∏ i : ZMod c, q i) * carryB q N : ℕ) : ℂ_[p])‖ < ‖(carryA q N : ℂ_[p])‖ := by
      rw [hQB_norm, hA_norm]
      exact Real.rpow_lt_rpow_of_exponent_lt hp_gt
        (neg_lt_neg (Nat.cast_lt.2 (padicValNat_carryA_lt_mul_carryB hg hN hk)))
    have h_sub : ((carryA q N : ℤ) - (((∏ i : ZMod c, q i) * carryB q N : ℕ) : ℤ) : ℂ_[p]) =
        (carryA q N : ℂ_[p]) + -(((∏ i : ZMod c, q i) * carryB q N : ℕ) : ℂ_[p]) := by
      push_cast; ring
    rw [h_sub, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h_lt.ne'),
      norm_neg, max_eq_left h_lt.le, hA_norm]
  · have hB0 : carryB q N = 0 := ite_eq_right hk
    simpa [q, hB0] using hA_norm

/-- Generalized exact cyclic-carry derivative valuation (`sharpness-all-primes-analysis.md` eq. (3a)
for arbitrary local ramification `d i = d_i / e`):
`∑ N_i (1/(p-1) - ρ_i) + ∑ r_i ρ_i - (∑ s_p(r_i))/(p-1) = ∑ v_p(r_i!) + ∑ k_{i+1}((q_{i+1}-1)/(p-1) - d_{i+1})`. -/
lemma exact_carry_valuation_eq {p : ℕ} [hp : Fact p.Prime] {g N : ZMod c → ℕ}
    (hg : ∀ i, 1 ≤ g i) {ρ d : ZMod c → ℝ}
    (h_rec : ∀ i, ((p ^ g (i + 1) : ℕ) : ℝ) * ρ i = ρ (i + 1) + d (i + 1)) :
    let q (i : ZMod c) : ℕ := p ^ g i
    ∑ i : ZMod c, (N i : ℝ) * (1 / ((p : ℝ) - 1) - ρ i) +
        ∑ i : ZMod c, (carryRem q N i : ℝ) * ρ i -
        (∑ i : ZMod c, ((p.digits (carryRem q N i)).sum : ℝ)) / ((p : ℝ) - 1) =
      ∑ i : ZMod c, (padicValNat p (carryRem q N i)! : ℝ) +
        ∑ i : ZMod c, (carryVec q N (i + 1) : ℝ) *
          (((q (i + 1) : ℝ) - 1) / ((p : ℝ) - 1) - d (i + 1)) := by
  intro q
  have hq (i : ZMod c) : 2 ≤ q i :=
    hp.out.two_le.trans (Nat.le_self_pow (by linarith [hg i]) p)
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := mod_cast hp.out.one_lt
    linarith
  have h_leg (n : ℕ) :
      ((n : ℝ) - ((p.digits n).sum : ℝ)) / ((p : ℝ) - 1) = (padicValNat p n ! : ℝ) := by
    have hL : (p - 1) * padicValNat p n ! + (p.digits n).sum = n := by
      rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial,
        Nat.sub_add_cancel (digit_sum_le p n)]
    have hLr : ((p : ℝ) - 1) * (padicValNat p n ! : ℝ) + ((p.digits n).sum : ℝ) = (n : ℝ) := by
      have : ((p - 1 : ℕ) : ℝ) * (padicValNat p n ! : ℝ) + ((p.digits n).sum : ℝ) = (n : ℝ) := by
        exact_mod_cast hL
      rwa [Nat.cast_pred hp.out.pos] at this
    field_simp [hp1]
    linarith
  have h_N_eq (i : ZMod c) :
      (N i : ℝ) = (carryRem q N i : ℝ) + (q (i + 1) : ℝ) * (carryVec q N (i + 1) : ℝ) -
        (carryVec q N i : ℝ) := by
    have h := add_carryVec_eq N hq i
    have hr : (N i : ℝ) + (carryVec q N i : ℝ) =
        (carryRem q N i : ℝ) + (q (i + 1) : ℝ) * (carryVec q N (i + 1) : ℝ) := by
      exact_mod_cast h
    linarith
  have h_shift_k : ∑ i : ZMod c, (carryVec q N (i + 1) : ℝ) = ∑ i : ZMod c, (carryVec q N i : ℝ) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod c)) fun i ↦ (carryVec q N i : ℝ)
  have h_shift_kρ : ∑ i : ZMod c, (carryVec q N (i + 1) : ℝ) * ρ (i + 1) =
      ∑ i : ZMod c, (carryVec q N i : ℝ) * ρ i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod c)) fun i ↦ (carryVec q N i : ℝ) * ρ i
  -- Term-by-term identity using `N_i = r_i + q_{i+1} k_{i+1} - k_i` and `q_{i+1} ρ_i = ρ_{i+1} + d_{i+1}`.
  have h_sum1 : ∑ i : ZMod c, (N i : ℝ) * (1 / ((p : ℝ) - 1)) =
      ∑ i : ZMod c, (carryRem q N i : ℝ) / ((p : ℝ) - 1) +
        ∑ i : ZMod c, (carryVec q N (i + 1) : ℝ) * (((q (i + 1) : ℝ) - 1) / ((p : ℝ) - 1)) := by
    have h_term (i : ZMod c) : (N i : ℝ) * (1 / ((p : ℝ) - 1)) =
        (carryRem q N i : ℝ) / ((p : ℝ) - 1) +
        (carryVec q N (i + 1) : ℝ) * ((q (i + 1) : ℝ) / ((p : ℝ) - 1)) -
        (carryVec q N i : ℝ) / ((p : ℝ) - 1) := by
      rw [h_N_eq i]; ring
    simp_rw [h_term, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← h_shift_k]
    have h_comb : ∑ i : ZMod c, (carryVec q N (i + 1) : ℝ) * ((q (i + 1) : ℝ) / ((p : ℝ) - 1)) -
        (∑ i : ZMod c, (carryVec q N (i + 1) : ℝ)) / ((p : ℝ) - 1) =
        ∑ i : ZMod c, (carryVec q N (i + 1) : ℝ) * (((q (i + 1) : ℝ) - 1) / ((p : ℝ) - 1)) := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have h_sum2 : ∑ i : ZMod c, (N i : ℝ) * ρ i =
      ∑ i : ZMod c, (carryRem q N i : ℝ) * ρ i +
        ∑ i : ZMod c, (carryVec q N (i + 1) : ℝ) * d (i + 1) := by
    have h_term (i : ZMod c) : (N i : ℝ) * ρ i =
        (carryRem q N i : ℝ) * ρ i + (carryVec q N (i + 1) : ℝ) * d (i + 1) +
        ((carryVec q N (i + 1) : ℝ) * ρ (i + 1) - (carryVec q N i : ℝ) * ρ i) := by
      rw [h_N_eq i]
      have := h_rec i
      nlinarith
    simp_rw [h_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, h_shift_kρ, sub_self, add_zero]
  have h_rem_fact :
      ∑ i : ZMod c, (carryRem q N i : ℝ) / ((p : ℝ) - 1) -
        (∑ i : ZMod c, ((p.digits (carryRem q N i)).sum : ℝ)) / ((p : ℝ) - 1) =
        ∑ i : ZMod c, (padicValNat p (carryRem q N i)! : ℝ) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_div, h_leg]
  have h_lhs_split : ∑ i : ZMod c, (N i : ℝ) * (1 / ((p : ℝ) - 1) - ρ i) =
      ∑ i : ZMod c, (N i : ℝ) * (1 / ((p : ℝ) - 1)) - ∑ i : ZMod c, (N i : ℝ) * ρ i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h_rhs_split :
      ∑ i : ZMod c, (carryVec q N (i + 1) : ℝ) *
          (((q (i + 1) : ℝ) - 1) / ((p : ℝ) - 1) - d (i + 1)) =
      ∑ i : ZMod c, (carryVec q N (i + 1) : ℝ) * (((q (i + 1) : ℝ) - 1) / ((p : ℝ) - 1)) -
        ∑ i : ZMod c, (carryVec q N (i + 1) : ℝ) * d (i + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Ordinary-run unit criterion (`sharpness-all-primes-analysis.md` eq. (3) & (3a)):
in the unramified case `d i = 1`, if every remainder `r_i < p` and every nonzero carry crosses a
gap of `1` (`q_i = p`), then the carry derivative valuation is identically `0`. -/
lemma exact_carry_valuation_eq_zero_of_ordinary {p : ℕ} [hp : Fact p.Prime] {g N : ZMod c → ℕ}
    (hg : ∀ i, 1 ≤ g i) {ρ : ZMod c → ℝ}
    (h_rec : ∀ i, ((p ^ g (i + 1) : ℕ) : ℝ) * ρ i = ρ (i + 1) + 1)
    (hr : ∀ i, carryRem (fun j ↦ p ^ g j) N i < p)
    (hk : ∀ i, carryVec (fun j ↦ p ^ g j) N i ≠ 0 → g i = 1) :
    let q (i : ZMod c) : ℕ := p ^ g i
    ∑ i : ZMod c, (N i : ℝ) * (1 / ((p : ℝ) - 1) - ρ i) +
        ∑ i : ZMod c, (carryRem q N i : ℝ) * ρ i -
        (∑ i : ZMod c, ((p.digits (carryRem q N i)).sum : ℝ)) / ((p : ℝ) - 1) = 0 := by
  intro q
  rw [exact_carry_valuation_eq (d := fun _ ↦ 1) hg h_rec]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := mod_cast hp.out.one_lt
    linarith
  have h1 : ∑ i : ZMod c, (padicValNat p (carryRem q N i)! : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : padicValNat p (carryRem q N i)! = 0 := by
      rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
      right; right
      exact mt (hp.out.dvd_factorial.1) (not_le_of_gt (hr i))
    simp [h0]
  have h2 : ∑ i : ZMod c, (carryVec q N (i + 1) : ℝ) *
      (((q (i + 1) : ℝ) - 1) / ((p : ℝ) - 1) - 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h0 : carryVec q N (i + 1) = 0
    · simp [h0]
    · have hg1 : g (i + 1) = 1 := hk (i + 1) h0
      simp only [q, hg1, pow_one, div_self hp1, sub_self, mul_zero]
  linarith

/-- Simultaneous ordinary-run carry calculation (`sharpness-all-primes-analysis.md` §3 eq. (3)):
given a set `S₀` of source rows such that each `i₀ ∈ S₀` starts a run `i₀, i₀ + 1, …, i₀ + (a - 1)`
with gaps `g (i₀ + j + 1) = 1` for `0 ≤ j < a - 1`, exit gap `g (i₀ + a) ≥ 2`, pairwise disjoint
runs, and `N` supported on `S₀` with `N i₀ < p ^ a`, every carry remainder satisfies `r_i < p` and
every nonzero carry crosses a gap of `1`. -/
lemma ordinary_run_carry_spec {p : ℕ} [hp : Fact p.Prime] {g N : ZMod c → ℕ}
    (hg : ∀ i, 1 ≤ g i) (S₀ : Finset (ZMod c)) (a : ℕ) (ha : 1 ≤ a)
    (h_supp : ∀ i, i ∉ S₀ → N i = 0)
    (h_lt : ∀ i₀ ∈ S₀, N i₀ < p ^ a)
    (h_gap_in : ∀ i₀ ∈ S₀, ∀ j : ℕ, 1 ≤ j → j < a → g (i₀ + j) = 1)
    (h_gap_exit : ∀ i₀ ∈ S₀, 2 ≤ g (i₀ + a))
    (h_disj : ∀ i₁ ∈ S₀, ∀ i₂ ∈ S₀, ∀ j₁ < a, ∀ j₂ < a,
      i₁ + (j₁ : ZMod c) = i₂ + (j₂ : ZMod c) → i₁ = i₂ ∧ j₁ = j₂) :
    (∀ i, carryRem (fun j ↦ p ^ g j) N i < p) ∧
      (∀ i, carryVec (fun j ↦ p ^ g j) N i ≠ 0 → g i = 1) := by
  classical
  let q (i : ZMod c) : ℕ := p ^ g i
  have hq (i : ZMod c) : 2 ≤ q i :=
    hp.out.two_le.trans (Nat.le_self_pow (by linarith [hg i]) p)
  -- Explicit candidate carry vector: `k' (i₀ + j) = N i₀ / p ^ j` for `1 ≤ j < a`, else `0`.
  let k' (i : ZMod c) : ℕ :=
    if h : ∃ i₀ ∈ S₀, ∃ j, 1 ≤ j ∧ j < a ∧ i = i₀ + (j : ZMod c) then
      N h.choose / p ^ h.choose_spec.2.choose
    else 0
  have hk'_at {i₀ : ZMod c} (hi₀ : i₀ ∈ S₀) {j : ℕ} (hj1 : 1 ≤ j) (hja : j < a) :
      k' (i₀ + (j : ZMod c)) = N i₀ / p ^ j := by
    have hex : ∃ i₁ ∈ S₀, ∃ j₁, 1 ≤ j₁ ∧ j₁ < a ∧ i₀ + (j : ZMod c) = i₁ + (j₁ : ZMod c) :=
      ⟨i₀, hi₀, j, hj1, hja, rfl⟩
    dsimp only [k']
    rw [dite_eq_left hex]
    have hspec := hex.choose_spec
    have huniq := h_disj i₀ hi₀ hex.choose hspec.1 j hja hspec.2.choose hspec.2.choose_spec.2.1
      hspec.2.choose_spec.2.2
    rw [← huniq.2, ← huniq.1]
  have hk'_zero_of_mem {i₀ : ZMod c} (hi₀ : i₀ ∈ S₀) : k' i₀ = 0 := by
    dsimp only [k']
    rw [dite_eq_right]
    rintro ⟨i₁, hi₁, j₁, hj₁_pos, hj₁_lt, heq⟩
    have := h_disj i₀ hi₀ i₁ hi₁ 0 ha j₁ hj₁_lt (by simpa using heq)
    omega
  have hk'_zero_outside {i : ZMod c}
      (h : ¬∃ i₀ ∈ S₀, ∃ j, 1 ≤ j ∧ j < a ∧ i = i₀ + (j : ZMod c)) : k' i = 0 :=
    dite_eq_right h
  -- Verify `k'` is an exact fixed point of `carryStep q N` (hence `carryVec q N ≤ k'`).
  have hk'_fixed (i : ZMod c) : carryStep q N k' i = k' i := by
    by_cases hex : ∃ i₀ ∈ S₀, ∃ j, 1 ≤ j ∧ j < a ∧ i = i₀ + (j : ZMod c)
    · obtain ⟨i₀, hi₀, j, hj1, hja, rfl⟩ := hex
      rw [hk'_at hi₀ hj1 hja, carryStep, show q (i₀ + (j : ZMod c)) = p from by
        simp [q, h_gap_in i₀ hi₀ j hj1 hja]]
      obtain rfl | hj2 : j = 1 ∨ 2 ≤ j := by omega
      · have hsub : i₀ + (1 : ℕ) - 1 = i₀ := by simp
        rw [hsub, hk'_zero_of_mem hi₀, add_zero, pow_one]
      · have hsub : i₀ + (j : ZMod c) - 1 = i₀ + ((j - 1 : ℕ) : ZMod c) := by
          rw [Nat.cast_sub hj1, Nat.cast_one]; ring
        have hnotS : i₀ + ((j - 1 : ℕ) : ZMod c) ∉ S₀ := fun hmem ↦ by
          have := h_disj i₀ hi₀ _ hmem (j - 1) (by omega) 0 ha (by simp)
          omega
        rw [hsub, h_supp _ hnotS, zero_add, hk'_at hi₀ (by omega) (by omega), Nat.div_div_eq_div_mul,
          ← pow_succ, Nat.sub_add_cancel hj1]
    · rw [hk'_zero_outside hex, carryStep]
      by_cases hprev : ∃ i₀ ∈ S₀, i - 1 = i₀ + ((a - 1 : ℕ) : ZMod c)
      · obtain ⟨i₀, hi₀, hprev_eq⟩ := hprev
        have hi_eq : i = i₀ + (a : ZMod c) := by
          have h1 : i = (i - 1) + 1 := by ring
          rw [h1, hprev_eq, add_assoc, Nat.cast_sub ha, Nat.cast_one, sub_add_cancel]
        have hge2 : 2 ≤ g i := hi_eq ▸ h_gap_exit i₀ hi₀
        have h_sum_lt : N (i - 1) + k' (i - 1) < p ^ g i := by
          obtain rfl | ha2 : a = 1 ∨ 2 ≤ a := by omega
          · have hp_eq : i - 1 = i₀ := by simpa using hprev_eq
            rw [hp_eq, hk'_zero_of_mem hi₀, add_zero]
            exact (h_lt i₀ hi₀).trans_le (Nat.pow_le_pow_right hp.out.pos (by omega))
          · have hnotS : i - 1 ∉ S₀ := fun hmem ↦ by
              have := h_disj i₀ hi₀ (i - 1) hmem (a - 1) (by omega) 0 ha (by simpa using hprev_eq.symm)
              omega
            rw [h_supp _ hnotS, zero_add, hprev_eq, hk'_at hi₀ (by omega) (by omega)]
            have hlt_p : N i₀ / p ^ (a - 1) < p := by
              rw [Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos _), ← _root_.pow_succ',
                Nat.sub_add_cancel ha]
              exact h_lt i₀ hi₀
            have h1g : 1 ≤ g i := by omega
            exact hlt_p.trans_le (by simpa [pow_one] using Nat.pow_le_pow_right hp.out.pos h1g)
        exact Nat.div_eq_of_lt h_sum_lt
      · -- Otherwise `i - 1` is neither in `S₀` nor in any run `1 ≤ j < a` (else `i` would be in the run).
        have hnotS : i - 1 ∉ S₀ := fun hmem ↦ by
          obtain rfl | ha2 : a = 1 ∨ 2 ≤ a := by omega
          · exact hprev ⟨i - 1, hmem, by simp⟩
          · exact hex ⟨i - 1, hmem, 1, le_rfl, by omega, by simp⟩
        have hnotRun : ¬∃ i₀ ∈ S₀, ∃ j, 1 ≤ j ∧ j < a ∧ i - 1 = i₀ + (j : ZMod c) := by
          rintro ⟨i₀, hi₀, j, hj1, hja, heq⟩
          obtain rfl | hj_lt : j = a - 1 ∨ j + 1 < a := by omega
          · exact hprev ⟨i₀, hi₀, heq⟩
          · exact hex ⟨i₀, hi₀, j + 1, by omega, hj_lt, by
              rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← heq, sub_add_cancel]⟩
        rw [h_supp _ hnotS, hk'_zero_outside hnotRun, add_zero, Nat.zero_div]
  -- Also `k' ≤ carryVec q N` (so `carryVec q N = k'`) by induction on `j` along each run!
  have h_le_k' (i : ZMod c) : carryVec q N i ≤ k' i :=
    carryVec_le_of_fixed (fun j ↦ (hk'_fixed j).le) i
  have h_k'_le (i : ZMod c) : k' i ≤ carryVec q N i := by
    by_cases hex : ∃ i₀ ∈ S₀, ∃ j, 1 ≤ j ∧ j < a ∧ i = i₀ + (j : ZMod c)
    · obtain ⟨i₀, hi₀, j, hj1, hja, rfl⟩ := hex
      suffices ∀ m, 1 ≤ m → m < a → N i₀ / p ^ m ≤ carryVec q N (i₀ + (m : ZMod c)) by
        rw [hk'_at hi₀ hj1 hja]; exact this j hj1 hja
      intro m hm1 hma
      induction m with
      | zero => omega
      | succ m ih =>
        have hstep := carryVec_succ_eq N hq (i₀ + (m : ZMod c))
        rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add] at hstep
        rw [hstep, show q (i₀ + ((m + 1 : ℕ) : ZMod c)) = p from by
          dsimp [q]
          rw [h_gap_in i₀ hi₀ (m + 1) (by omega) hma, pow_one]]
        obtain rfl | hm_pos : m = 0 ∨ 1 ≤ m := by omega
        · simp only [Nat.cast_zero, add_zero, zero_add, pow_one]
          exact Nat.div_le_div_right (Nat.le_add_right _ _)
        · rw [pow_succ, ← Nat.div_div_eq_div_mul]
          exact Nat.div_le_div_right ((ih hm_pos (by omega)).trans (Nat.le_add_left _ _))
    · rw [hk'_zero_outside hex]; exact Nat.zero_le _
  have hk_eq (i : ZMod c) : carryVec q N i = k' i := le_antisymm (h_le_k' i) (h_k'_le i)
  refine ⟨fun i ↦ ?_, fun i hne ↦ ?_⟩
  · -- Check `carryRem q N i < p`.
    rw [carryRem_eq_mod N hq i, hk_eq i]
    by_cases h_in : ∃ i₀ ∈ S₀, ∃ j, j < a ∧ i = i₀ + (j : ZMod c)
    · obtain ⟨i₀, hi₀, j, hja, rfl⟩ := h_in
      by_cases hj_last : j + 1 < a
      · have hq_p : q (i₀ + (j : ZMod c) + 1) = p := by
          rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add]
          dsimp [q]
          rw [h_gap_in i₀ hi₀ (j + 1) (by omega) hj_last, pow_one]
        rw [hq_p]
        exact Nat.mod_lt _ hp.out.pos
      · have hj_eq : j = a - 1 := by omega
        subst hj_eq
        have hlt_p : N (i₀ + ((a - 1 : ℕ) : ZMod c)) + k' (i₀ + ((a - 1 : ℕ) : ZMod c)) < p := by
          obtain rfl | ha2 : a = 1 ∨ 2 ≤ a := by omega
          · simpa [hk'_zero_of_mem hi₀] using h_lt i₀ hi₀
          · have hnotS : i₀ + ((a - 1 : ℕ) : ZMod c) ∉ S₀ := fun hmem ↦ by
              have := h_disj i₀ hi₀ _ hmem (a - 1) (by omega) 0 ha (by simp)
              omega
            rw [h_supp _ hnotS, zero_add, hk'_at hi₀ (by omega) (by omega),
              Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos _), ← _root_.pow_succ',
              Nat.sub_add_cancel ha]
            exact h_lt i₀ hi₀
        exact (Nat.mod_le _ _).trans_lt hlt_p
    · have hnotS : i ∉ S₀ := fun hmem ↦ h_in ⟨i, hmem, 0, ha, by simp⟩
      have hnotRun : ¬∃ i₀ ∈ S₀, ∃ j, 1 ≤ j ∧ j < a ∧ i = i₀ + (j : ZMod c) := by
        rintro ⟨i₀, hi₀, j, _, hja, heq⟩; exact h_in ⟨i₀, hi₀, j, hja, heq⟩
      rw [h_supp _ hnotS, hk'_zero_outside hnotRun, add_zero, Nat.zero_mod]
      exact hp.out.pos
  · -- Check `carryVec q N i ≠ 0 → g i = 1`.
    rw [hk_eq i] at hne
    by_cases hex : ∃ i₀ ∈ S₀, ∃ j, 1 ≤ j ∧ j < a ∧ i = i₀ + (j : ZMod c)
    · obtain ⟨i₀, hi₀, j, hj1, hja, rfl⟩ := hex
      exact h_gap_in i₀ hi₀ j hj1 hja
    · exact absurd (hk'_zero_outside hex) hne

end Combinatorics

section FormalInverse

open Finset Finsupp MvPowerSeries

/-- Recursive formal-inverse approximants `F_{n+1} i = X i - (H i).subst F_n` for a formal map
`G i = X i + H i` where `H i` has no terms of degree `≤ 1`. -/
noncomputable def formalInverseApprox {X R : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    (H : X → MvPowerSeries X R) : ℕ → X → MvPowerSeries X R
  | 0, i => MvPowerSeries.X i
  | n + 1, i => MvPowerSeries.X i - (H i).subst (formalInverseApprox H n)

lemma constantCoeff_formalInverseApprox {X R : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    {H : X → MvPowerSeries X R} (hH : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0)
    (n : ℕ) (i : X) : constantCoeff (formalInverseApprox H n i) = 0 := by
  induction n generalizing i with
  | zero => simp [formalInverseApprox]
  | succ n ih =>
    have h_sub : HasSubst (formalInverseApprox H n) := hasSubst_of_constantCoeff_zero ih
    simp only [formalInverseApprox, map_sub, MvPowerSeries.constantCoeff_X, zero_sub, neg_eq_zero]
    rw [constantCoeff_subst h_sub]
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    by_cases hd : d = 0
    · subst hd
      simpa using hH i 0 (by simp)
    · obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hd
      rw [smul_eq_mul, map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ih j, zero_pow (by simpa using hj)]),
        mul_zero]

/-- If `F` has no terms of degree `≤ 1`, and `a, b` agree on all degrees `< d` (`constantCoeff = 0`),
then `F.subst a` and `F.subst b` agree on all degrees `≤ d`. -/
lemma coeff_subst_eq_of_coeff_lt_eq {X R : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    {F : MvPowerSeries X R} (hF : ∀ α : X →₀ ℕ, α.degree ≤ 1 → coeff α F = 0)
    {a b : X → MvPowerSeries X R} (ha0 : ∀ i, constantCoeff (a i) = 0)
    (hb0 : ∀ i, constantCoeff (b i) = 0) {d : ℕ}
    (hab : ∀ i (β : X →₀ ℕ), β.degree < d → coeff β (a i) = coeff β (b i))
    {α : X →₀ ℕ} (hα : α.degree ≤ d) :
    coeff α (F.subst a) = coeff α (F.subst b) := by
  -- A single monomial `a ^ e` with `e.degree ≥ 2` at degree `≤ d` only depends on `a` at degree `< d`.
  have h_pow_eq (e : X →₀ ℕ) (he : 2 ≤ e.degree) :
      ∀ (β : X →₀ ℕ), β.degree ≤ d →
        coeff β (e.prod fun i k ↦ (a i) ^ k) = coeff β (e.prod fun i k ↦ (b i) ^ k) := by
    suffices h_gen : ∀ (m : ℕ) (e : X →₀ ℕ), 1 ≤ e.degree → e.degree ≤ m →
        ∀ (β : X →₀ ℕ), β.degree + 2 ≤ d + e.degree →
          coeff β (e.prod fun i k ↦ (a i) ^ k) = coeff β (e.prod fun i k ↦ (b i) ^ k) from
      fun β hβ ↦ h_gen e.degree e (by omega) le_rfl β (by omega)
    intro m
    induction m with
    | zero => intro e he1 hm; omega
    | succ m ih =>
      intro e he1 hm β hβ
      obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
        by_contra h
        push Not at h
        have hez : e = 0 := Finsupp.ext fun x ↦ by simpa using h x
        have : e.degree = 0 := by simp [hez]
        omega
      let e' : X →₀ ℕ := e - Finsupp.single j 1
      have he_eq : e = e' + Finsupp.single j 1 := by
        ext x
        by_cases hx : x = j
        · subst hx; simp [e', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
        · simp [e', hx]
      have hdeg_e : e.degree = e'.degree + 1 := by rw [he_eq, map_add]; simp
      have hprod (c : X → MvPowerSeries X R) :
          (e.prod fun i k ↦ (c i) ^ k) = (e'.prod fun i k ↦ (c i) ^ k) * c j := by
        rw [he_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [Finsupp.prod_single_index]
      by_cases he'0 : e'.degree = 0
      · have he'z : e' = 0 := by
          ext x
          have hle : e' x ≤ e'.degree := by
            rw [Finsupp.degree_eq_sum]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
          simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        rw [hprod a, hprod b, he'z]
        simp only [Finsupp.prod_zero_index, one_mul]
        exact hab j β (by omega)
      · have h_vanish (c : X → MvPowerSeries X R) (hc0 : ∀ i, constantCoeff (c i) = 0)
            (f : X →₀ ℕ) (γ : X →₀ ℕ) (hγ : γ.degree < f.degree) :
            coeff γ (f.prod fun i k ↦ (c i) ^ k) = 0 := by
          induction f using Finsupp.induction generalizing γ with
          | zero => simp at hγ
          | single_add i k f hi hk ihf =>
            have hps : ((Finsupp.single i k + f).prod fun x n ↦ (c x) ^ n) =
                (c i) ^ k * (f.prod fun x n ↦ (c x) ^ n) := by
              rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
              simp [Finsupp.prod_single_index]
            rw [hps, MvPowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hsum : x.1.degree + x.2.degree = γ.degree := by
              have := congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.1 hx)
              simpa [map_add] using this
            have hfdeg : (Finsupp.single i k + f).degree = k + f.degree := by simp [map_add]
            by_cases h1 : x.1.degree < k
            · have hpow0 : ∀ (r : ℕ) (δ : X →₀ ℕ), δ.degree < r → coeff δ ((c i) ^ r) = 0 := by
                intro r
                induction r with
                | zero => intro δ hδ; omega
                | succ r ihr =>
                  intro δ hδ
                  rw [pow_succ, MvPowerSeries.coeff_mul]
                  refine Finset.sum_eq_zero fun y hy ↦ ?_
                  have hys : y.1.degree + y.2.degree = δ.degree := by
                    have := congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.1 hy)
                    simpa [map_add] using this
                  by_cases hy2 : y.2 = 0
                  · rw [hy2, MvPowerSeries.coeff_zero_eq_constantCoeff, hc0 i, mul_zero]
                  · have hy2pos : 1 ≤ y.2.degree := by
                      obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hy2
                      have hle : y.2 t ≤ y.2.degree := by
                        rw [Finsupp.degree_eq_sum]
                        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
                      have ht' : y.2 t ≠ 0 := by simpa using ht
                      omega
                    rw [ihr y.1 (by omega), zero_mul]
              rw [hpow0 k x.1 h1, zero_mul]
            · rw [ihf x.2 (by omega), mul_zero]
        rw [hprod a, hprod b, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hsum : x.1.degree + x.2.degree = β.degree := by
          have := congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.1 hx)
          simpa [map_add] using this
        by_cases hx2 : x.2 = 0
        · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff, ha0 j, hb0 j, mul_zero, mul_zero]
        · have hx2pos : 1 ≤ x.2.degree := by
            obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hx2
            have hle : x.2 t ≤ x.2.degree := by
              rw [Finsupp.degree_eq_sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
            have ht' : x.2 t ≠ 0 := by simpa using ht
            omega
          by_cases hx1 : x.1.degree < e'.degree
          · rw [h_vanish a ha0 e' x.1 hx1, h_vanish b hb0 e' x.1 hx1, zero_mul, zero_mul]
          · rw [hab j x.2 (by omega), ih e' (by omega) (by omega) x.1 (by omega)]
  have h_trunc (c : X → MvPowerSeries X R) (hc0 : ∀ i, constantCoeff (c i) = 0) :
      coeff α (F.subst c) =
        ∑ e ∈ (finite_of_degree_lt (α.degree + 1)).toFinset,
          coeff e F * coeff α (e.prod fun i k ↦ (c i) ^ k) := by
    have h1 (G : MvPowerSeries X R) :
        (truncTotal (α.degree + 1) G).coeff α = coeff α G := by
      simp [truncTotal, truncFinset]
    rw [← h1 (F.subst c), truncTotal_subst_eq_truncTotal_truncTotal_subst hc0, h1]
    simp [truncTotal, truncFinset, MvPowerSeries.subst_coe, MvPolynomial.aeval_monomial,
      ← Algebra.smul_def, Finsupp.prod]
  rw [h_trunc a ha0, h_trunc b hb0]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e.degree ≤ 1
  · simp [hF e he]
  · rw [h_pow_eq e (by omega) α hα]

lemma coeff_formalInverseApprox_eq {X R : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    {H : X → MvPowerSeries X R} (hH : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0)
    (n : ℕ) (i : X) {α : X →₀ ℕ} (hα : α.degree ≤ n + 1) :
    coeff α (formalInverseApprox H (n + 1) i) = coeff α (formalInverseApprox H n i) := by
  induction n generalizing i α with
  | zero =>
    rw [formalInverseApprox, formalInverseApprox, map_sub]
    have h0 : coeff α ((H i).subst (formalInverseApprox H 0)) = 0 := by
      have heq : (H i).subst (formalInverseApprox H 0) = H i := congrFun MvPowerSeries.subst_self (H i)
      rw [heq]
      exact hH i α hα
    rw [h0, sub_zero]
  | succ n ih =>
    rw [formalInverseApprox, formalInverseApprox, map_sub, map_sub]
    congr 1
    exact coeff_subst_eq_of_coeff_lt_eq (hH i)
      (constantCoeff_formalInverseApprox hH (n + 1))
      (constantCoeff_formalInverseApprox hH n)
      (fun j β hβ ↦ ih j (by omega)) hα

/-- The unique formal inverse `F` of `G i = X i + H i` (when `H i` has no terms of degree `≤ 1`),
defined coefficientwise from the stabilised approximants `formalInverseApprox`. -/
noncomputable def formalInverse {X R : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    (H : X → MvPowerSeries X R) (i : X) : MvPowerSeries X R :=
  fun α ↦ coeff α (formalInverseApprox H α.degree i)

lemma coeff_formalInverse_eq_approx {X R : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    {H : X → MvPowerSeries X R} (hH : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0)
    {n : ℕ} {α : X →₀ ℕ} (hα : α.degree ≤ n + 1) (i : X) :
    coeff α (formalInverse H i) = coeff α (formalInverseApprox H n i) := by
  have h_eq : ∀ m, α.degree ≤ m →
      coeff α (formalInverseApprox H m i) = coeff α (formalInverseApprox H α.degree i) := by
    intro m hm
    induction hm with
    | refl => rfl
    | @step k hk ih =>
      have hk' : α.degree ≤ k := hk
      rw [coeff_formalInverseApprox_eq hH k i (by omega), ih]
  change coeff α (formalInverseApprox H α.degree i) = coeff α (formalInverseApprox H n i)
  by_cases hle : α.degree ≤ n
  · exact (h_eq n hle).symm
  · have heq : α.degree = n + 1 := by omega
    rw [heq]
    exact coeff_formalInverseApprox_eq hH n i (by omega)

lemma constantCoeff_formalInverse {X R : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    {H : X → MvPowerSeries X R} (hH : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0)
    (i : X) : constantCoeff (formalInverse H i) = 0 := by
  change coeff 0 (formalInverse H i) = 0
  rw [coeff_formalInverse_eq_approx hH (n := 0) (by simp)]
  exact constantCoeff_formalInverseApprox hH 0 i

/-- Right-inverse identity `(X i + H i).subst (formalInverse H) = X i`. -/
lemma subst_formalInverse {X R : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    {H : X → MvPowerSeries X R} (hH : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0)
    (i : X) : (MvPowerSeries.X i + H i).subst (formalInverse H) = MvPowerSeries.X i := by
  have hF0 := constantCoeff_formalInverse hH
  have hF : HasSubst (formalInverse H) := hasSubst_of_constantCoeff_zero hF0
  rw [subst_add hF, subst_X hF]
  ext α
  rw [map_add]
  have h1 := coeff_subst_eq_of_coeff_lt_eq (hH i) hF0
    (constantCoeff_formalInverseApprox hH α.degree)
    (fun j β hβ ↦ coeff_formalInverse_eq_approx hH (n := α.degree) (by omega) j) (d := α.degree) le_rfl
  rw [h1]
  have h2 := coeff_formalInverse_eq_approx hH (n := α.degree + 1) (α := α) (by omega) i
  rw [h2, formalInverseApprox, map_sub]
  ring

/-- Univariate finite-difference identity: for `P : Polynomial ℤ` with `P.natDegree ≤ t`,
`∑_{k=0}^t (-1)^k choose t k * P(k) = (-1)^t * t! * P.coeff t`. -/
lemma sum_neg_one_pow_mul_choose_mul_eval (t : ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree ≤ t) :
    ∑ k ∈ Finset.range (t + 1), (-1 : ℤ) ^ k * (t.choose k : ℤ) * P.eval (k : ℤ) =
      (-1 : ℤ) ^ t * (t ! : ℤ) * P.coeff t := by
  induction t generalizing P with
  | zero =>
    have hP : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [hP]
    simp
  | succ t ih =>
    let Q : Polynomial ℤ := P - P.comp (Polynomial.X + 1)
    have hQ_eval (k : ℕ) : Q.eval (k : ℤ) = P.eval (k : ℤ) - P.eval ((k + 1 : ℕ) : ℤ) := by
      simp [Q, Polynomial.eval_comp]
    have h_comp_X_pow (m n : ℕ) :
        ((Polynomial.X + 1 : Polynomial ℤ) ^ m).coeff n = (m.choose n : ℤ) := by
      rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, one_pow, mul_one]
      have hterm (k : ℕ) : (Polynomial.X ^ k * (m.choose k : Polynomial ℤ)).coeff n =
          if k = n then (m.choose n : ℤ) else 0 := by
        rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
        by_cases h : k = n
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hterm]
      by_cases hnm : n ≤ m
      · rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkm : k < m + 1 := Finset.mem_range.1 hk
        simp [show k ≠ n by omega]
    have hQ_coeff (n : ℕ) :
        Q.coeff n = P.coeff n - ∑ m ∈ Finset.range (t + 2), P.coeff m * (m.choose n : ℤ) := by
      have hP_sum : P = ∑ m ∈ Finset.range (t + 2), Polynomial.C (P.coeff m) * Polynomial.X ^ m :=
        Polynomial.as_sum_range_C_mul_X_pow' P (by omega)
      have hcomp : P.comp (Polynomial.X + 1) =
          ∑ m ∈ Finset.range (t + 2), Polynomial.C (P.coeff m) * (Polynomial.X + 1) ^ m := by
        conv_lhs => rw [hP_sum]
        simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp]
      rw [show Q = P - P.comp (Polynomial.X + 1) from rfl, Polynomial.coeff_sub, hcomp]
      congr 1
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, h_comp_X_pow]
    have hQ_deg : Q.natDegree ≤ t := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [hQ_coeff n]
      by_cases hn_eq : n = t + 1
      · subst hn_eq
        rw [Finset.sum_eq_single (t + 1)]
        · simp
        · intro m hm hne
          have hm_lt : m < t + 1 := by
            have := Finset.mem_range.1 hm
            omega
          simp [Nat.choose_eq_zero_of_lt hm_lt]
        · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
      · have hn_gt : t + 1 < n := by omega
        have hP0 : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hP0, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have := Finset.mem_range.1 hm
        simp [Nat.choose_eq_zero_of_lt (by omega : m < n)]
    have hQ_lead : Q.coeff t = -((t + 1 : ℤ) * P.coeff (t + 1)) := by
      rw [hQ_coeff t, Finset.sum_range_succ, Finset.sum_range_succ]
      have h_low : ∑ m ∈ Finset.range t, P.coeff m * (m.choose t : ℤ) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hm)]
      rw [h_low, zero_add, Nat.choose_self, Nat.cast_one, mul_one,
        Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
      ring
    -- Pascal's rule reduces the `t + 1` alternating sum to the `t` alternating sum of `Q`.
    have h_pascal :
        ∑ k ∈ Finset.range (t + 2), (-1 : ℤ) ^ k * ((t + 1).choose k : ℤ) * P.eval (k : ℤ) =
          ∑ k ∈ Finset.range (t + 1), (-1 : ℤ) ^ k * (t.choose k : ℤ) * Q.eval (k : ℤ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one]
      have h_split :
          ∑ k ∈ Finset.range (t + 1),
              (-1 : ℤ) ^ (k + 1) * ((t + 1).choose (k + 1) : ℤ) * P.eval ((k + 1 : ℕ) : ℤ) =
            ∑ k ∈ Finset.range (t + 1),
                (-1 : ℤ) ^ (k + 1) * (t.choose k : ℤ) * P.eval ((k + 1 : ℕ) : ℤ) +
            ∑ k ∈ Finset.range (t + 1),
                (-1 : ℤ) ^ (k + 1) * (t.choose (k + 1) : ℤ) * P.eval ((k + 1 : ℕ) : ℤ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      have h_shift :
          ∑ k ∈ Finset.range (t + 1),
              (-1 : ℤ) ^ (k + 1) * (t.choose (k + 1) : ℤ) * P.eval ((k + 1 : ℕ) : ℤ) +
            P.eval (0 : ℤ) =
          ∑ k ∈ Finset.range (t + 1), (-1 : ℤ) ^ k * (t.choose k : ℤ) * P.eval (k : ℤ) := by
        have h_top : ∑ k ∈ Finset.range (t + 1),
              (-1 : ℤ) ^ (k + 1) * (t.choose (k + 1) : ℤ) * P.eval ((k + 1 : ℕ) : ℤ) =
            ∑ k ∈ Finset.range t,
              (-1 : ℤ) ^ (k + 1) * (t.choose (k + 1) : ℤ) * P.eval ((k + 1 : ℕ) : ℤ) := by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self t)]
          simp
        rw [h_top, Finset.sum_range_succ']
        simp
      rw [h_split]
      have h_eq :
          (∑ k ∈ Finset.range (t + 1),
              (-1 : ℤ) ^ (k + 1) * (t.choose k : ℤ) * P.eval ((k + 1 : ℕ) : ℤ) +
            ∑ k ∈ Finset.range (t + 1),
              (-1 : ℤ) ^ (k + 1) * (t.choose (k + 1) : ℤ) * P.eval ((k + 1 : ℕ) : ℤ)) +
            P.eval (0 : ℤ) =
          ∑ k ∈ Finset.range (t + 1),
              (-1 : ℤ) ^ k * (t.choose k : ℤ) * (P.eval (k : ℤ) - P.eval ((k + 1 : ℕ) : ℤ)) := by
        calc _ = (∑ k ∈ Finset.range (t + 1),
                    (-1 : ℤ) ^ (k + 1) * (t.choose k : ℤ) * P.eval ((k + 1 : ℕ) : ℤ)) +
                  (∑ k ∈ Finset.range (t + 1),
                    (-1 : ℤ) ^ (k + 1) * (t.choose (k + 1) : ℤ) * P.eval ((k + 1 : ℕ) : ℤ) +
                    P.eval (0 : ℤ)) := by ring
          _ = (∑ k ∈ Finset.range (t + 1),
                    (-1 : ℤ) ^ (k + 1) * (t.choose k : ℤ) * P.eval ((k + 1 : ℕ) : ℤ)) +
                  (∑ k ∈ Finset.range (t + 1),
                    (-1 : ℤ) ^ k * (t.choose k : ℤ) * P.eval (k : ℤ)) := by rw [h_shift]
          _ = _ := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [pow_succ]; ring
      simpa only [Nat.cast_zero, hQ_eval] using h_eq
    rw [h_pascal, ih Q hQ_deg, hQ_lead, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Alternating binomial-of-linear sum: for `s ≤ t`,
`∑_{k=0}^t (-1)^k choose t k * choose (a + q * k) s = if s < t then 0 else (-1)^t * q^t`. -/
lemma sum_neg_one_pow_mul_choose_mul_choose_add_mul (a q s t : ℕ) (hst : s ≤ t) :
    ∑ k ∈ Finset.range (t + 1), (-1 : ℤ) ^ k * (t.choose k : ℤ) * ((a + q * k).choose s : ℤ) =
      if s < t then 0 else (-1 : ℤ) ^ t * (q : ℤ) ^ t := by
  let P : Polynomial ℤ := ∏ j ∈ Finset.range s, (Polynomial.C ((a : ℤ) - j) + Polynomial.C (q : ℤ) * Polynomial.X)
  have hP_eval (k : ℕ) : P.eval (k : ℤ) = (s ! : ℤ) * ((a + q * k).choose s : ℤ) := by
    have h_desc : (s ! : ℤ) * ((a + q * k).choose s : ℤ) = ((a + q * k).descFactorial s : ℤ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (a + q * k) s).symm
    rw [h_desc]
    simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X]
    clear h_desc P hst
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul, ih]
      by_cases hle : s ≤ a + q * k
      · rw [Nat.cast_sub hle]; push_cast; ring
      · have h0 : (a + q * k).descFactorial s = 0 := by
          -- wait: `a + q * k < s`, so `descFactorial (a + q * k) s = 0`!
          exact Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
        rw [h0]; simp
  have hP_deg : P.natDegree ≤ s := by
    have h_lin (j : ℕ) :
        (Polynomial.C ((a : ℤ) - j) + Polynomial.C (q : ℤ) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [Polynomial.natDegree_C]
      exact max_le (Nat.zero_le 1) ((Polynomial.natDegree_mul_le).trans (by simp))
    have h1 : P.natDegree ≤ ∑ j ∈ Finset.range s,
        (Polynomial.C ((a : ℤ) - j) + Polynomial.C (q : ℤ) * Polynomial.X).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h2 : ∑ j ∈ Finset.range s,
        (Polynomial.C ((a : ℤ) - j) + Polynomial.C (q : ℤ) * Polynomial.X).natDegree ≤
        ∑ _j ∈ Finset.range s, 1 := Finset.sum_le_sum fun j _ ↦ h_lin j
    simpa using h1.trans h2
  have hP_coeff_s : P.coeff s = (q : ℤ) ^ s := by
    clear hP_eval hP_deg hst
    induction s with
    | zero => simp [P]
    | succ s ih =>
      let f (j : ℕ) : Polynomial ℤ :=
        Polynomial.C ((a : ℤ) - j) + Polynomial.C (q : ℤ) * Polynomial.X
      have hdeg_prod : (∏ j ∈ Finset.range s, f j).natDegree ≤ s := by
        have h1 : (∏ j ∈ Finset.range s, f j).natDegree ≤ ∑ j ∈ Finset.range s, (f j).natDegree :=
          Polynomial.natDegree_prod_le _ _
        have h2 : ∑ j ∈ Finset.range s, (f j).natDegree ≤ ∑ _j ∈ Finset.range s, 1 :=
          Finset.sum_le_sum fun j _ ↦
            (Polynomial.natDegree_add_le _ _).trans (by
              rw [Polynomial.natDegree_C]
              exact max_le (Nat.zero_le 1) ((Polynomial.natDegree_mul_le).trans (by simp)))
        simpa using h1.trans h2
      have h0 : (∏ j ∈ Finset.range s, f j).coeff (s + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      change (∏ j ∈ Finset.range (s + 1), f j).coeff (s + 1) = (q : ℤ) ^ (s + 1)
      rw [Finset.prod_range_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, h0,
        zero_mul, zero_add, ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih,
        pow_succ]
  have h_mul := sum_neg_one_pow_mul_choose_mul_eval t P (hP_deg.trans hst)
  have h_lhs :
      (s ! : ℤ) * ∑ k ∈ Finset.range (t + 1),
        (-1 : ℤ) ^ k * (t.choose k : ℤ) * ((a + q * k).choose s : ℤ) =
      ∑ k ∈ Finset.range (t + 1), (-1 : ℤ) ^ k * (t.choose k : ℤ) * P.eval (k : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hP_eval k]; ring
  have hs_ne : (s ! : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)
  apply mul_left_cancel₀ hs_ne
  rw [h_lhs, h_mul]
  split_ifs with hlt
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.trans_lt hlt), mul_zero, mul_zero]
  · have h_eq : s = t := by omega
    subst h_eq
    rw [hP_coeff_s]
    ring

section CyclicInversion

variable {c : ℕ} [NeZero c]

/-- Uniqueness of integer solutions to `k i - q (i + 1) * k (i + 1) = b i` on `ZMod c` when `q ≥ 2`. -/
lemma cyclic_linear_unique {q : ZMod c → ℕ} (hq : ∀ i, 2 ≤ q i) {k₁ k₂ : ZMod c → ℤ}
    (h : ∀ i, k₁ i - (q (i + 1) : ℤ) * k₁ (i + 1) = k₂ i - (q (i + 1) : ℤ) * k₂ (i + 1)) :
    k₁ = k₂ := by
  let d (i : ZMod c) : ℤ := k₁ i - k₂ i
  have hd (i : ZMod c) : d i = (q (i + 1) : ℤ) * d (i + 1) := by
    have := h i; dsimp [d]; linarith
  have h_iter (n : ℕ) (i : ZMod c) :
      d i = (∏ j ∈ Finset.range n, (q (i + (j : ZMod c) + 1) : ℤ)) * d (i + (n : ZMod c)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_assoc, Nat.cast_add, Nat.cast_one, ← add_assoc,
        ← hd (i + (n : ZMod c))]
      exact ih
  ext i
  have h_full := h_iter c i
  have hc0 : (c : ZMod c) = 0 := ZMod.natCast_self c
  rw [hc0, add_zero] at h_full
  have h_ge_nat : 2 ≤ ∏ j ∈ Finset.range c, q (i + (j : ZMod c) + 1) := by
    have hpos : 0 < c := NeZero.pos c
    have h1 : ∀ j ∈ Finset.range c, 1 ≤ q (i + (j : ZMod c) + 1) :=
      fun j _ ↦ by have := hq (i + (j : ZMod c) + 1); omega
    have h0 : 2 ≤ q (i + ((0 : ℕ) : ZMod c) + 1) := by simpa using hq (i + 1)
    exact h0.trans (Finset.single_le_prod h1 (Finset.mem_range.2 hpos))
  have h_ge : (2 : ℤ) ≤ ∏ j ∈ Finset.range c, (q (i + (j : ZMod c) + 1) : ℤ) := by
    exact_mod_cast h_ge_nat
  have hd0 : d i = 0 := by nlinarith
  dsimp [d] at hd0
  linarith

/-- Explicit critical formal-inverse power series `P_r(Z) = ∏ F_i(Z)^{r_i}`
(`sharpness-cyclic-carries.md` eq. (19)). -/
noncomputable def critInvProdSeries {R : Type*} [CommRing R] (q : ZMod c → ℕ) (u : ZMod c → R)
    (r : ZMod c →₀ ℕ) : MvPowerSeries (ZMod c) R :=
  letI := Classical.dec
  fun N ↦
    if h : ∃ k : ZMod c → ℕ, ∀ i, N i + k i = r i + q (i + 1) * k (i + 1) then
      let k := h.choose
      (-1 : R) ^ (∑ i : ZMod c, k i) * (∏ i : ZMod c, u i ^ k i) *
        (((∏ i : ZMod c, (N i + k i).choose (k i) : ℕ) : R) -
          ((∏ i : ZMod c, q i : ℕ) : R) *
            if ∀ i : ZMod c, 0 < k i then
              ((∏ i : ZMod c, (N i + k i - 1).choose (k i - 1) : ℕ) : R)
            else 0)
    else 0

lemma coeff_critInvProdSeries_of_rel {R : Type*} [CommRing R] {q : ZMod c → ℕ}
    (hq : ∀ i, 2 ≤ q i) (u : ZMod c → R) (r N : ZMod c →₀ ℕ) {k : ZMod c → ℕ}
    (hk : ∀ i, N i + k i = r i + q (i + 1) * k (i + 1)) :
    coeff N (critInvProdSeries q u r) =
      (-1 : R) ^ (∑ i : ZMod c, k i) * (∏ i : ZMod c, u i ^ k i) *
        (((∏ i : ZMod c, (N i + k i).choose (k i) : ℕ) : R) -
          ((∏ i : ZMod c, q i : ℕ) : R) *
            if ∀ i : ZMod c, 0 < k i then
              ((∏ i : ZMod c, (N i + k i - 1).choose (k i - 1) : ℕ) : R)
            else 0) := by
  classical
  have hex : ∃ k' : ZMod c → ℕ, ∀ i, N i + k' i = r i + q (i + 1) * k' (i + 1) := ⟨k, hk⟩
  change (if h : ∃ k' : ZMod c → ℕ, ∀ i, N i + k' i = r i + q (i + 1) * k' (i + 1) then _ else 0) = _
  rw [dite_eq_left hex]
  have huniq : hex.choose = k := by
    have h_int : (fun i ↦ (hex.choose i : ℤ)) = (fun i ↦ (k i : ℤ)) :=
      cyclic_linear_unique hq fun i ↦ by
        have h1 : (N i : ℤ) + (hex.choose i : ℤ) = (r i : ℤ) + (q (i + 1) : ℤ) * (hex.choose (i + 1) : ℤ) := by
          exact_mod_cast hex.choose_spec i
        have h2 : (N i : ℤ) + (k i : ℤ) = (r i : ℤ) + (q (i + 1) : ℤ) * (k (i + 1) : ℤ) := by
          exact_mod_cast hk i
        linarith
    ext i
    exact Nat.cast_injective (congrFun h_int i)
  simp only [huniq]

/-- Critical cyclic map `G_i(Y) = Y_i + u_i Y_{i-1}^{q_i}` (`sharpness-cyclic-carries.md` eq. (16)). -/
noncomputable def critCyclicMap {R : Type*} [CommRing R] (q : ZMod c → ℕ) (u : ZMod c → R)
    (i : ZMod c) : MvPowerSeries (ZMod c) R :=
  MvPowerSeries.X i + u i • (MvPowerSeries.X (i - 1)) ^ (q i)

private lemma X_pow_eq_monomial_single {X R : Type*} [CommRing R] (i : X) (n : ℕ) :
    (MvPowerSeries.X i : MvPowerSeries X R) ^ n = MvPowerSeries.monomial (Finsupp.single i n) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul,
      ← Finsupp.single_add]

/-- Left-inverse identity `(critInvProdSeries q u r).subst (critCyclicMap q u) = monomial r 1`
(proved via binomial expansion and the univariate finite-difference theorem). -/
lemma subst_critInvProdSeries {R : Type*} [CommRing R] {q : ZMod c → ℕ}
    (hq : ∀ i, 2 ≤ q i) (u : ZMod c → R) (r : ZMod c →₀ ℕ) :
    (critInvProdSeries q u r).subst (critCyclicMap q u) = MvPowerSeries.monomial r 1 := by
  classical
  have hG0 (i : ZMod c) : constantCoeff (critCyclicMap q u i) = 0 := by
    have hq0 : q i ≠ 0 := by have := hq i; omega
    simp [critCyclicMap, hq0]
  -- Expand `coeff M (∏ i, (X i + u i • X (i - 1) ^ q i) ^ N i)`.
  have h_prod_coeff (N M : ZMod c →₀ ℕ) :
      coeff M (N.prod fun i n ↦ (critCyclicMap q u i) ^ n) =
        ∑ m ∈ Fintype.piFinset (fun i : ZMod c ↦ Finset.range (N i + 1)),
          if (∀ i : ZMod c, M i = (N i - m i) + q (i + 1) * m (i + 1)) then
            (∏ i : ZMod c, ((N i).choose (m i) : R) * u i ^ m i)
          else 0 := by
    have h_expand (i : ZMod c) :
        (critCyclicMap q u i) ^ (N i) =
          ∑ k ∈ Finset.range (N i + 1),
            (((N i).choose k : R) * u i ^ k) •
              MvPowerSeries.monomial (Finsupp.single i (N i - k) + Finsupp.single (i - 1) (q i * k)) (1 : R) := by
      rw [critCyclicMap, add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_pow, ← pow_mul, X_pow_eq_monomial_single, X_pow_eq_monomial_single, smul_mul_assoc,
        MvPowerSeries.monomial_mul_monomial, one_mul, add_comm (Finsupp.single (i - 1) _),
        smul_mul_assoc, mul_comm (MvPowerSeries.monomial _ _),
        Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast]
      ring
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp_rw [h_expand]
    rw [Finset.prod_univ_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h_prod_smul :
        ∏ i : ZMod c,
          (((N i).choose (m i) : R) * u i ^ m i) •
            MvPowerSeries.monomial (Finsupp.single i (N i - m i) + Finsupp.single (i - 1) (q i * m i)) (1 : R) =
        (∏ i : ZMod c, (((N i).choose (m i) : R) * u i ^ m i)) •
          MvPowerSeries.monomial
            (∑ i : ZMod c, (Finsupp.single i (N i - m i) + Finsupp.single (i - 1) (q i * m i))) (1 : R) := by
      clear h_expand
      induction (Finset.univ : Finset (ZMod c)) using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih,
          smul_mul_smul_comm, MvPowerSeries.monomial_mul_monomial, one_mul]
    rw [h_prod_smul, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial]
    have h_exp_iff :
        M = (∑ i : ZMod c, (Finsupp.single i (N i - m i) + Finsupp.single (i - 1) (q i * m i))) ↔
          ∀ i : ZMod c, M i = (N i - m i) + q (i + 1) * m (i + 1) := by
      rw [Finsupp.ext_iff]
      refine forall_congr' fun i ↦ ?_
      have hsum_app (f : ZMod c → ZMod c →₀ ℕ) : (∑ j : ZMod c, f j) i = ∑ j : ZMod c, f j i :=
        map_sum (Finsupp.applyAddHom i) f Finset.univ
      rw [hsum_app]
      have h1 : ∑ j : ZMod c, (Finsupp.single j (N j - m j) i) = N i - m i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; exact Finsupp.single_eq_of_ne hne.symm
        · intro h; exact absurd (Finset.mem_univ i) h
      have h2 : ∑ j : ZMod c, (Finsupp.single (j - 1) (q j * m j) i) = q (i + 1) * m (i + 1) := by
        rw [Finset.sum_eq_single (i + 1)]
        · simp
        · intro j _ hne
          have hne' : i ≠ j - 1 := fun heq ↦ hne (by linear_combination -heq)
          exact Finsupp.single_eq_of_ne hne'
        · intro h; exact absurd (Finset.mem_univ (i + 1)) h
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, h1, h2]
    by_cases hcond : ∀ i : ZMod c, M i = (N i - m i) + q (i + 1) * m (i + 1)
    · rw [ite_eq_left (h_exp_iff.2 hcond), ite_eq_left hcond, mul_one]
    · rw [ite_eq_right (mt h_exp_iff.1 hcond), ite_eq_right hcond, mul_zero]
  ext M
  rw [MvPowerSeries.coeff_monomial]
  have h_trunc : coeff M ((critInvProdSeries q u r).subst (critCyclicMap q u)) =
      ∑ N ∈ (finite_of_degree_lt (M.degree + 1)).toFinset,
        coeff N (critInvProdSeries q u r) * coeff M (N.prod fun i n ↦ (critCyclicMap q u i) ^ n) := by
    have h1 (G : MvPowerSeries (ZMod c) R) :
        (truncTotal (M.degree + 1) G).coeff M = coeff M G := by
      simp [truncTotal, truncFinset]
    rw [← h1 ((critInvProdSeries q u r).subst (critCyclicMap q u)),
      truncTotal_subst_eq_truncTotal_truncTotal_subst hG0, h1]
    simp [truncTotal, truncFinset, MvPowerSeries.subst_coe, MvPolynomial.aeval_monomial,
      ← Algebra.smul_def, Finsupp.prod]
  rw [h_trunc]
  -- If no `s : ZMod c → ℕ` satisfies `M i + s i = r i + q (i + 1) * s (i + 1)`, both sides vanish.
  by_cases hs : ∃ s : ZMod c → ℕ, ∀ i, M i + s i = r i + q (i + 1) * s (i + 1)
  · obtain ⟨s, hs_eq⟩ := hs
    -- Case `s = 0` (`M = r`): only `N = r`, `k = 0`, `m = 0` contributes `1`.
    by_cases hs0 : ∀ i : ZMod c, s i = 0
    · have hMr : M = r := by
        ext i; have := hs_eq i; simp [hs0] at this; omega
      rw [ite_eq_left hMr, hMr]
      rw [Finset.sum_eq_single r]
      · have hr_coeff : coeff r (critInvProdSeries q u r) = 1 := by
          rw [coeff_critInvProdSeries_of_rel hq u r r (k := 0) (fun i ↦ by simp)]
          simp
        rw [hr_coeff, one_mul, h_prod_coeff r r, Finset.sum_eq_single (fun _ ↦ 0)]
        · simp
        · intro m hm hne
          rw [ite_eq_right]
          intro hcond
          have hm_le (i : ZMod c) : m i ≤ r i :=
            Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hm i))
          have hm0 : (fun i ↦ (m i : ℤ)) = 0 :=
            cyclic_linear_unique hq fun i ↦ by
              have h1 := hcond i
              have h2 := hm_le i
              have : (r i : ℤ) = (r i : ℤ) - (m i : ℤ) + (q (i + 1) : ℤ) * (m (i + 1) : ℤ) := by
                have h3 : r i + m i = r i + q (i + 1) * m (i + 1) := by omega
                have h4 : (r i : ℤ) + (m i : ℤ) = (r i : ℤ) + (q (i + 1) : ℤ) * (m (i + 1) : ℤ) := by
                  exact_mod_cast h3
                linarith
              simp only [Pi.zero_apply, mul_zero, sub_zero]
              linarith
          exact hne (funext fun i ↦ Nat.cast_injective (congrFun hm0 i))
        · intro h
          exact absurd (Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 (Nat.succ_pos _)) h
      · intro N _ hNr
        rw [h_prod_coeff N r]
        by_cases hk : ∃ k : ZMod c → ℕ, ∀ i, N i + k i = r i + q (i + 1) * k (i + 1)
        · obtain ⟨k, hk_eq⟩ := hk
          have hsum0 : ∑ m ∈ Fintype.piFinset (fun i : ZMod c ↦ Finset.range (N i + 1)),
              (if ∀ i, r i = N i - m i + q (i + 1) * m (i + 1) then
                ∏ i, ((N i).choose (m i) : R) * u i ^ m i else 0) = 0 := by
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            rw [ite_eq_right]
            intro hcond
            have hm_le (i : ZMod c) : m i ≤ N i :=
              Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hm i))
            have hkm0 : (fun i ↦ ((k i + m i : ℕ) : ℤ)) = 0 :=
              cyclic_linear_unique hq fun i ↦ by
                have h1 := hk_eq i
                have h2 := hcond i
                have h3 := hm_le i
                have h2' : r i + m i = N i + q (i + 1) * m (i + 1) := by omega
                have h4 : r i + (k i + m i) = r i + q (i + 1) * (k (i + 1) + m (i + 1)) := by
                  rw [mul_add]; omega
                have h5 : (r i : ℤ) + ((k i + m i : ℕ) : ℤ) =
                    (r i : ℤ) + (q (i + 1) : ℤ) * ((k (i + 1) + m (i + 1) : ℕ) : ℤ) := by
                  exact_mod_cast h4
                simp only [Pi.zero_apply, mul_zero, sub_zero]
                linarith
            have hk0 (i : ZMod c) : k i = 0 := by
              have := congrFun hkm0 i
              simp only [Pi.zero_apply, Nat.cast_eq_zero, Nat.add_eq_zero_iff] at this
              exact this.1
            apply hNr
            ext i
            have := hk_eq i
            simp [hk0] at this
            exact this
          rw [hsum0, mul_zero]
        · change (if h : ∃ k : ZMod c → ℕ, ∀ i, N i + k i = r i + q (i + 1) * k (i + 1) then _ else 0) * _ = 0
          rw [dite_eq_right hk, zero_mul]
      · intro h; exact absurd (Set.Finite.mem_toFinset _ |>.2 (Nat.lt_succ_self _)) h
    · -- Case `s ≠ 0`: `M ≠ r`, and our finite-difference cancellation gives `0`.
      have hMr : M ≠ r := by
        intro heq
        subst heq
        have hs_z : (fun i ↦ (s i : ℤ)) = 0 :=
          cyclic_linear_unique hq fun i ↦ by
            have h1 : (M i : ℤ) + (s i : ℤ) = (M i : ℤ) + (q (i + 1) : ℤ) * (s (i + 1) : ℤ) := by
              exact_mod_cast hs_eq i
            simp only [Pi.zero_apply, mul_zero, sub_zero]
            linarith
        exact hs0 fun i ↦ Nat.cast_injective (congrFun hs_z i)
      rw [ite_eq_right hMr]
      -- Reindex the `(N, m)` sum by `k ∈ ∏ [0, s i]`, setting `m i = s i - k i` and `N i = r i + q (i+1) k (i+1) - k i`.
      let Kbox : Finset (ZMod c → ℕ) := Fintype.piFinset fun i : ZMod c ↦ Finset.range (s i + 1)
      have h_reindex :
          ∑ N ∈ (finite_of_degree_lt (M.degree + 1)).toFinset,
              coeff N (critInvProdSeries q u r) * coeff M (N.prod fun i n ↦ (critCyclicMap q u i) ^ n) =
            (∏ i : ZMod c, u i ^ s i) *
              ∑ k ∈ Kbox,
                (-1 : R) ^ (∑ i : ZMod c, k i) *
                  (((∏ i : ZMod c, ((s i).choose (k i) : R) * ((r i + q (i + 1) * k (i + 1)).choose (s i) : R))) -
                    ((∏ i : ZMod c, q i : ℕ) : R) *
                      if ∀ i : ZMod c, 0 < k i then
                        (∏ i : ZMod c, ((s i - 1).choose (k i - 1) : R) *
                          ((r i + q (i + 1) * k (i + 1) - 1).choose (s i - 1) : R))
                      else 0) := by
        -- For each valid `(N, m)` with `N` having a `k`, we have `k + m = s` uniquely.
        let termK (k : ZMod c → ℕ) : R :=
          (-1 : R) ^ (∑ i : ZMod c, k i) *
            (((∏ i : ZMod c, ((s i).choose (k i) : R) * ((r i + q (i + 1) * k (i + 1)).choose (s i) : R))) -
              ((∏ i : ZMod c, q i : ℕ) : R) *
                if ∀ i : ZMod c, 0 < k i then
                  (∏ i : ZMod c, ((s i - 1).choose (k i - 1) : R) *
                    ((r i + q (i + 1) * k (i + 1) - 1).choose (s i - 1) : R))
                else 0)
        rw [Finset.mul_sum]
        -- Express the LHS as a sum over `k ∈ Kbox` by checking each `k` determines at most one `(N, m)`.
        have h_bij (k : ZMod c → ℕ) (hk_box : k ∈ Kbox) :
            (if ∀ i, s i ≤ r i + q (i + 1) * k (i + 1) then
              let N : ZMod c →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ r i + q (i + 1) * k (i + 1) - k i
              coeff N (critInvProdSeries q u r) *
                (∏ i : ZMod c, ((N i).choose (s i - k i) : R) * u i ^ (s i - k i))
            else 0) = (∏ i : ZMod c, u i ^ s i) * termK k := by
          have hk_le (i : ZMod c) : k i ≤ s i :=
            Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk_box i))
          by_cases h_ge : ∀ i, s i ≤ r i + q (i + 1) * k (i + 1)
          · rw [ite_eq_left h_ge]
            set N : ZMod c →₀ ℕ :=
              Finsupp.equivFunOnFinite.symm fun i ↦ r i + q (i + 1) * k (i + 1) - k i
            have hN_apply (i : ZMod c) : N i = r i + q (i + 1) * k (i + 1) - k i := rfl
            have hN_rel (i : ZMod c) : N i + k i = r i + q (i + 1) * k (i + 1) := by
              rw [hN_apply i]
              exact Nat.sub_add_cancel ((hk_le i).trans (h_ge i))
            dsimp only
            rw [coeff_critInvProdSeries_of_rel hq u r N hN_rel]
            have h_u_prod : (∏ i : ZMod c, u i ^ k i) * (∏ i : ZMod c, u i ^ (s i - k i)) =
                ∏ i : ZMod c, u i ^ s i := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← pow_add, Nat.add_sub_cancel' (hk_le i)]
            have h_chA (i : ZMod c) :
                (N i + k i).choose (k i) * (N i).choose (s i - k i) =
                  (s i).choose (k i) * (r i + q (i + 1) * k (i + 1)).choose (s i) := by
              rw [hN_rel i]
              have h1 := Nat.choose_mul (n := r i + q (i + 1) * k (i + 1)) (hk_le i)
              have h2 : r i + q (i + 1) * k (i + 1) - k i = N i := (hN_apply i).symm
              rw [h2] at h1
              linarith
            have h_prodA :
                ((∏ i : ZMod c, (N i + k i).choose (k i) : ℕ) : R) *
                  (∏ i : ZMod c, ((N i).choose (s i - k i) : R)) =
                ∏ i : ZMod c, ((s i).choose (k i) : R) *
                  ((r i + q (i + 1) * k (i + 1)).choose (s i) : R) := by
              rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← Nat.cast_mul, ← Nat.cast_mul, h_chA i]
            have h_prodB :
                (if ∀ i, 0 < k i then
                  ((∏ i : ZMod c, (N i + k i - 1).choose (k i - 1) : ℕ) : R)
                else 0) * (∏ i : ZMod c, ((N i).choose (s i - k i) : R)) =
                if ∀ i, 0 < k i then
                  ∏ i : ZMod c, ((s i - 1).choose (k i - 1) : R) *
                    ((r i + q (i + 1) * k (i + 1) - 1).choose (s i - 1) : R)
                else 0 := by
              split_ifs with hkpos
              · rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                have hki := hkpos i
                have hsi : 1 ≤ s i := hki.trans_le (hk_le i)
                have h_chB :
                    (N i + k i - 1).choose (k i - 1) * (N i).choose (s i - k i) =
                      (s i - 1).choose (k i - 1) * (r i + q (i + 1) * k (i + 1) - 1).choose (s i - 1) := by
                  rw [hN_rel i]
                  have h1 := Nat.choose_mul (n := r i + q (i + 1) * k (i + 1) - 1)
                    (Nat.sub_le_sub_right (hk_le i) 1)
                  have h2 : r i + q (i + 1) * k (i + 1) - 1 - (k i - 1) = N i := by
                    rw [hN_apply i]; omega
                  have h3 : s i - 1 - (k i - 1) = s i - k i := by omega
                  rw [h2, h3] at h1
                  linarith
                rw [← Nat.cast_mul, ← Nat.cast_mul, h_chB]
              · simp
            rw [Finset.prod_mul_distrib]
            dsimp only [termK]
            calc (-1 : R) ^ (∑ i, k i) * (∏ i, u i ^ k i) *
                    (((∏ i, (N i + k i).choose (k i) : ℕ) : R) -
                      ((∏ i, q i : ℕ) : R) *
                        if ∀ i, 0 < k i then
                          ((∏ i, (N i + k i - 1).choose (k i - 1) : ℕ) : R) else 0) *
                    ((∏ i, ((N i).choose (s i - k i) : R)) * (∏ i, u i ^ (s i - k i)))
                = ((∏ i, u i ^ k i) * (∏ i, u i ^ (s i - k i))) *
                    ((-1 : R) ^ (∑ i, k i) *
                      (((∏ i, (N i + k i).choose (k i) : ℕ) : R) * (∏ i, ((N i).choose (s i - k i) : R)) -
                        ((∏ i, q i : ℕ) : R) *
                          ((if ∀ i, 0 < k i then
                            ((∏ i, (N i + k i - 1).choose (k i - 1) : ℕ) : R) else 0) *
                            (∏ i, ((N i).choose (s i - k i) : R))))) := by ring
              _ = _ := by rw [h_u_prod, h_prodA, h_prodB]
          · rw [ite_eq_right h_ge]
            push Not at h_ge
            obtain ⟨i₀, hi₀⟩ := h_ge
            have hA0 : ∏ i : ZMod c, ((s i).choose (k i) : R) *
                ((r i + q (i + 1) * k (i + 1)).choose (s i) : R) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
            have hB0 : (if ∀ i, 0 < k i then
                ∏ i : ZMod c, ((s i - 1).choose (k i - 1) : R) *
                  ((r i + q (i + 1) * k (i + 1) - 1).choose (s i - 1) : R)
              else 0) = 0 := by
              split_ifs with hkpos
              · have h1 : 1 ≤ r i₀ + q (i₀ + 1) * k (i₀ + 1) := by
                  have hki := hkpos (i₀ + 1)
                  have hqi := hq (i₀ + 1)
                  nlinarith
                have hlt : r i₀ + q (i₀ + 1) * k (i₀ + 1) - 1 < s i₀ - 1 := by omega
                exact Finset.prod_eq_zero (Finset.mem_univ i₀)
                  (by simp [Nat.choose_eq_zero_of_lt hlt])
              · rfl
            dsimp only [termK]
            rw [hA0, hB0, mul_zero, sub_zero, mul_zero, mul_zero]
        -- Now match the LHS sum over `N` and `m` to the RHS sum over `k ∈ Kbox`!
        have h_lhs_eq :
            ∑ N ∈ (finite_of_degree_lt (M.degree + 1)).toFinset,
                coeff N (critInvProdSeries q u r) * coeff M (N.prod fun i n ↦ (critCyclicMap q u i) ^ n) =
              ∑ k ∈ Kbox,
                if ∀ i, s i ≤ r i + q (i + 1) * k (i + 1) then
                  let N : ZMod c →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ r i + q (i + 1) * k (i + 1) - k i
                  coeff N (critInvProdSeries q u r) *
                    (∏ i : ZMod c, ((N i).choose (s i - k i) : R) * u i ^ (s i - k i))
                else 0 := by
          let fN (N : ZMod c →₀ ℕ) : R :=
            coeff N (critInvProdSeries q u r) * coeff M (N.prod fun i n ↦ (critCyclicMap q u i) ^ n)
          let gK (k : ZMod c → ℕ) : R :=
            if ∀ i, s i ≤ r i + q (i + 1) * k (i + 1) then
              let N : ZMod c →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ r i + q (i + 1) * k (i + 1) - k i
              coeff N (critInvProdSeries q u r) *
                (∏ i : ZMod c, ((N i).choose (s i - k i) : R) * u i ^ (s i - k i))
            else 0
          let validK : Finset (ZMod c → ℕ) :=
            Kbox.filter fun k ↦ ∀ i, s i ≤ r i + q (i + 1) * k (i + 1)
          let toN (k : ZMod c → ℕ) : ZMod c →₀ ℕ :=
            Finsupp.equivFunOnFinite.symm fun i ↦ r i + q (i + 1) * k (i + 1) - k i
          have h_rhs_filt : ∑ k ∈ Kbox, gK k = ∑ k ∈ validK,
              coeff (toN k) (critInvProdSeries q u r) *
                (∏ i : ZMod c, ((toN k i).choose (s i - k i) : R) * u i ^ (s i - k i)) := by
            rw [Finset.sum_filter]
          have h_toN_mem {k : ZMod c → ℕ} (hk : k ∈ validK) :
              toN k ∈ (finite_of_degree_lt (M.degree + 1)).toFinset := by
            obtain ⟨hk_box, h_ge⟩ := Finset.mem_filter.1 hk
            have hk_le (i : ZMod c) : k i ≤ s i :=
              Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk_box i))
            rw [Set.Finite.mem_toFinset]
            show (toN k).degree < M.degree + 1
            have h_deg_le : (toN k).degree ≤ M.degree := by
              rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
              have h_sum1 : ∑ i : ZMod c, (toN k i + k i) =
                  ∑ i : ZMod c, (r i + q (i + 1) * k (i + 1)) :=
                Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel ((hk_le i).trans (h_ge i))
              have h_sum2 : ∑ i : ZMod c, (M i + s i) =
                  ∑ i : ZMod c, (r i + q (i + 1) * s (i + 1)) :=
                Finset.sum_congr rfl fun i _ ↦ hs_eq i
              have h_sh1 : ∑ i : ZMod c, q (i + 1) * k (i + 1) = ∑ i : ZMod c, q i * k i :=
                Equiv.sum_comp (Equiv.addRight (1 : ZMod c)) fun i ↦ q i * k i
              have h_sh2 : ∑ i : ZMod c, q (i + 1) * s (i + 1) = ∑ i : ZMod c, q i * s i :=
                Equiv.sum_comp (Equiv.addRight (1 : ZMod c)) fun i ↦ q i * s i
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h_sh1] at h_sum1
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h_sh2] at h_sum2
              have h_diff : ∑ i : ZMod c, (q i - 1) * k i ≤ ∑ i : ZMod c, (q i - 1) * s i :=
                Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hk_le i)
              have h_q1 (f : ZMod c → ℕ) :
                  ∑ i : ZMod c, q i * f i = ∑ i : ZMod c, (q i - 1) * f i + ∑ i : ZMod c, f i := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hqi : 1 ≤ q i := by linarith [hq i]
                calc q i * f i = (q i - 1 + 1) * f i := by rw [Nat.sub_add_cancel hqi]
                  _ = (q i - 1) * f i + f i := by ring
              rw [h_q1 k] at h_sum1
              rw [h_q1 s] at h_sum2
              have h_s1 : (∑ i ∈ (toN k).support, toN k i) = ∑ i : ZMod c, toN k i :=
                Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.1 hi
              have h_s2 : (∑ i ∈ M.support, M i) = ∑ i : ZMod c, M i :=
                Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.1 hi
              omega
            omega
          have h_toN_inj : Set.InjOn toN validK := by
            intro k₁ hk₁ k₂ hk₂ heq
            obtain ⟨hk₁_box, h_ge₁⟩ := Finset.mem_filter.1 hk₁
            obtain ⟨hk₂_box, h_ge₂⟩ := Finset.mem_filter.1 hk₂
            have hk₁_le (i : ZMod c) : k₁ i ≤ s i :=
              Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk₁_box i))
            have hk₂_le (i : ZMod c) : k₂ i ≤ s i :=
              Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk₂_box i))
            have h_int : (fun i ↦ (k₁ i : ℤ)) = (fun i ↦ (k₂ i : ℤ)) :=
              cyclic_linear_unique hq fun i ↦ by
                have h1 : toN k₁ i + k₁ i = r i + q (i + 1) * k₁ (i + 1) :=
                  Nat.sub_add_cancel ((hk₁_le i).trans (h_ge₁ i))
                have h2 : toN k₂ i + k₂ i = r i + q (i + 1) * k₂ (i + 1) :=
                  Nat.sub_add_cancel ((hk₂_le i).trans (h_ge₂ i))
                rw [heq] at h1
                have h1z : (toN k₂ i : ℤ) + (k₁ i : ℤ) = (r i : ℤ) + (q (i + 1) : ℤ) * (k₁ (i + 1) : ℤ) := by
                  exact_mod_cast h1
                have h2z : (toN k₂ i : ℤ) + (k₂ i : ℤ) = (r i : ℤ) + (q (i + 1) : ℤ) * (k₂ (i + 1) : ℤ) := by
                  exact_mod_cast h2
                linarith
            ext i
            exact Nat.cast_injective (congrFun h_int i)
          have h_img_sub : validK.image toN ⊆ (finite_of_degree_lt (M.degree + 1)).toFinset :=
            Finset.image_subset_iff.2 fun k hk ↦ h_toN_mem hk
          have h_lhs_sub :
              ∑ N ∈ (finite_of_degree_lt (M.degree + 1)).toFinset, fN N =
                ∑ N ∈ validK.image toN, fN N := by
            refine (Finset.sum_subset h_img_sub fun N _ hNnot ↦ ?_).symm
            dsimp only [fN]
            by_cases hk : ∃ k : ZMod c → ℕ, ∀ i, N i + k i = r i + q (i + 1) * k (i + 1)
            · obtain ⟨k, hk_eq⟩ := hk
              rw [h_prod_coeff N M]
              suffices h0 : ∑ m ∈ Fintype.piFinset (fun i : ZMod c ↦ Finset.range (N i + 1)),
                  (if ∀ i, M i = N i - m i + q (i + 1) * m (i + 1) then
                    ∏ i, ((N i).choose (m i) : R) * u i ^ m i else 0) = 0 by
                rw [h0, mul_zero]
              refine Finset.sum_eq_zero fun m hm ↦ ?_
              rw [ite_eq_right]
              intro hcond
              have hm_le (i : ZMod c) : m i ≤ N i :=
                Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hm i))
              have hkm_eq : (fun i ↦ ((k i + m i : ℕ) : ℤ)) = (fun i ↦ (s i : ℤ)) :=
                cyclic_linear_unique hq fun i ↦ by
                  have h1 := hk_eq i
                  have h2 := hcond i
                  have h3 := hm_le i
                  have h4 := hs_eq i
                  have h2' : M i + m i = N i + q (i + 1) * m (i + 1) := by omega
                  have h5 : M i + (k i + m i) = r i + q (i + 1) * (k (i + 1) + m (i + 1)) := by
                    rw [mul_add]; omega
                  have h5z : (M i : ℤ) + ((k i + m i : ℕ) : ℤ) =
                      (r i : ℤ) + (q (i + 1) : ℤ) * ((k (i + 1) + m (i + 1) : ℕ) : ℤ) := by
                    exact_mod_cast h5
                  have h4z : (M i : ℤ) + (s i : ℤ) = (r i : ℤ) + (q (i + 1) : ℤ) * (s (i + 1) : ℤ) := by
                    exact_mod_cast h4
                  linarith
              have hkm (i : ZMod c) : k i + m i = s i := Nat.cast_injective (congrFun hkm_eq i)
              have hk_valid : k ∈ validK := by
                refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦
                  Finset.mem_range.2 (by have := hkm i; omega), fun i ↦ ?_⟩
                have := hkm i; have := hm_le i; have := hk_eq i; omega
              have hN_eq : toN k = N := by
                ext i
                change r i + q (i + 1) * k (i + 1) - k i = N i
                have := hk_eq i; omega
              exact hNnot (Finset.mem_image.2 ⟨k, hk_valid, hN_eq⟩)
            · change (if h : ∃ k : ZMod c → ℕ, ∀ i, N i + k i = r i + q (i + 1) * k (i + 1) then _ else 0) * _ = 0
              rw [dite_eq_right hk, zero_mul]
          rw [h_rhs_filt, h_lhs_sub, Finset.sum_image h_toN_inj]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          obtain ⟨hk_box, h_ge⟩ := Finset.mem_filter.1 hk
          have hk_le (i : ZMod c) : k i ≤ s i :=
            Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk_box i))
          have hN_rel (i : ZMod c) : toN k i + k i = r i + q (i + 1) * k (i + 1) :=
            Nat.sub_add_cancel ((hk_le i).trans (h_ge i))
          dsimp only [fN]
          congr 1
          rw [h_prod_coeff (toN k) M, Finset.sum_eq_single (fun i ↦ s i - k i)]
          · rw [ite_eq_left]
            intro i
            have h1 := hN_rel i
            have h2 := hs_eq i
            have h3 := hk_le i
            have h4 := hk_le (i + 1)
            have h5 := h_ge i
            have h6 : s i - k i ≤ toN k i := by omega
            have h7 : (toN k i - (s i - k i)) + q (i + 1) * (s (i + 1) - k (i + 1)) = M i := by
              have hq1 : q (i + 1) * (s (i + 1) - k (i + 1)) + q (i + 1) * k (i + 1) =
                  q (i + 1) * s (i + 1) := by
                rw [← mul_add, Nat.sub_add_cancel h4]
              omega
            exact h7.symm
          · intro m hm hne
            rw [ite_eq_right]
            intro hcond
            have hm_le (i : ZMod c) : m i ≤ toN k i :=
              Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hm i))
            have hkm_eq : (fun i ↦ ((k i + m i : ℕ) : ℤ)) = (fun i ↦ (s i : ℤ)) :=
              cyclic_linear_unique hq fun i ↦ by
                have h1 := hN_rel i
                have h2 := hcond i
                have h3 := hm_le i
                have h4 := hs_eq i
                have h2' : M i + m i = toN k i + q (i + 1) * m (i + 1) := by omega
                have h5 : M i + (k i + m i) = r i + q (i + 1) * (k (i + 1) + m (i + 1)) := by
                  rw [mul_add]; omega
                have h5z : (M i : ℤ) + ((k i + m i : ℕ) : ℤ) =
                    (r i : ℤ) + (q (i + 1) : ℤ) * ((k (i + 1) + m (i + 1) : ℕ) : ℤ) := by
                  exact_mod_cast h5
                have h4z : (M i : ℤ) + (s i : ℤ) = (r i : ℤ) + (q (i + 1) : ℤ) * (s (i + 1) : ℤ) := by
                  exact_mod_cast h4
                linarith
            exact hne (funext fun i ↦ by
              have : k i + m i = s i := Nat.cast_injective (congrFun hkm_eq i)
              omega)
          · intro h
            refine absurd (Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_) h
            have := hN_rel i; have := hk_le i; have := h_ge i; omega
        rw [h_lhs_eq]
        exact Finset.sum_congr rfl fun k hk ↦ h_bij k hk
      -- Finish by factoring the two sums over `i : ZMod c` and applying `sum_neg_one_pow_mul_choose_mul_choose_add_mul`!
      rw [h_reindex]
      have h_factorA :
          ∑ k ∈ Kbox, (-1 : R) ^ (∑ i : ZMod c, k i) *
              (∏ i : ZMod c, ((s i).choose (k i) : R) * ((r i + q (i + 1) * k (i + 1)).choose (s i) : R)) =
            ∏ i : ZMod c, ∑ x ∈ Finset.range (s (i + 1) + 1),
              (-1 : R) ^ x * ((s (i + 1)).choose x : R) * ((r i + q (i + 1) * x).choose (s i) : R) := by
        have h_rew (k : ZMod c → ℕ) :
            (-1 : R) ^ (∑ i : ZMod c, k i) *
                (∏ i : ZMod c, ((s i).choose (k i) : R) * ((r i + q (i + 1) * k (i + 1)).choose (s i) : R)) =
              ∏ i : ZMod c, ((-1 : R) ^ k (i + 1) * ((s (i + 1)).choose (k (i + 1)) : R) *
                ((r i + q (i + 1) * k (i + 1)).choose (s i) : R)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          have h1 : ∏ i : ZMod c, (-1 : R) ^ k (i + 1) = (-1 : R) ^ (∑ i : ZMod c, k i) := by
            rw [← Finset.prod_pow_eq_pow_sum]
            exact Equiv.prod_comp (Equiv.addRight (1 : ZMod c)) fun i ↦ (-1 : R) ^ k i
          have h2 : ∏ i : ZMod c, ((s (i + 1)).choose (k (i + 1)) : R) =
              ∏ i : ZMod c, ((s i).choose (k i) : R) :=
            Equiv.prod_comp (Equiv.addRight (1 : ZMod c)) fun i ↦ ((s i).choose (k i) : R)
          rw [h1, h2, mul_assoc]
        simp_rw [h_rew]
        rw [Finset.prod_univ_sum]
        refine Finset.sum_nbij' (fun k i ↦ k (i + 1)) (fun k i ↦ k (i - 1)) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          exact Fintype.mem_piFinset.2 fun i ↦ Fintype.mem_piFinset.1 hk (i + 1)
        · intro k hk
          exact Fintype.mem_piFinset.2 fun i ↦ by simpa using Fintype.mem_piFinset.1 hk (i - 1)
        · intro k _; ext i; simp
        · intro k _; ext i; simp
        · intro k _; rfl
      have h_factorB :
          ∑ k ∈ Kbox, (-1 : R) ^ (∑ i : ZMod c, k i) *
              (if ∀ i : ZMod c, 0 < k i then
                ∏ i : ZMod c, ((s i - 1).choose (k i - 1) : R) *
                  ((r i + q (i + 1) * k (i + 1) - 1).choose (s i - 1) : R)
              else 0) =
            if ∀ i : ZMod c, 0 < s i then
              ∏ i : ZMod c, ∑ x ∈ Finset.range (s (i + 1)),
                (-1 : R) ^ (x + 1) * ((s (i + 1) - 1).choose x : R) *
                  ((r i + q (i + 1) * (x + 1) - 1).choose (s i - 1) : R)
            else 0 := by
        split_ifs with hspos
        · let Kpos : Finset (ZMod c → ℕ) := Fintype.piFinset fun i : ZMod c ↦ Finset.range (s i)
          have h_to_pos :
              ∑ k ∈ Kbox, (-1 : R) ^ (∑ i : ZMod c, k i) *
                  (if ∀ i : ZMod c, 0 < k i then
                    ∏ i : ZMod c, ((s i - 1).choose (k i - 1) : R) *
                      ((r i + q (i + 1) * k (i + 1) - 1).choose (s i - 1) : R)
                  else 0) =
                ∑ k ∈ Kpos, (-1 : R) ^ (∑ i : ZMod c, (k i + 1)) *
                  ∏ i : ZMod c, ((s i - 1).choose (k i) : R) *
                    ((r i + q (i + 1) * (k (i + 1) + 1) - 1).choose (s i - 1) : R) := by
            rw [← Finset.sum_filter_of_ne (p := fun k ↦ ∀ i : ZMod c, 0 < k i)
              (fun k _ hne ↦ by by_contra h; exact hne (by simp [ite_eq_right h]))]
            refine (Finset.sum_nbij' (fun k i ↦ k i + 1) (fun k i ↦ k i - 1) ?_ ?_ ?_ ?_ ?_).symm
            · intro k hk
              refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, fun i ↦ Nat.succ_pos _⟩
              have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk i)
              exact Finset.mem_range.2 (by omega)
            · intro k hk
              obtain ⟨hk_box, hk_pos⟩ := Finset.mem_filter.1 hk
              refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_
              have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk_box i)
              have := hk_pos i
              omega
            · intro k _; ext i; simp
            · intro k hk
              obtain ⟨_, hk_pos⟩ := Finset.mem_filter.1 hk
              ext i; exact Nat.sub_add_cancel (hk_pos i)
            · intro k _; simp
          rw [h_to_pos]
          have h_rew (k : ZMod c → ℕ) :
              (-1 : R) ^ (∑ i : ZMod c, (k i + 1)) *
                  (∏ i : ZMod c, ((s i - 1).choose (k i) : R) *
                    ((r i + q (i + 1) * (k (i + 1) + 1) - 1).choose (s i - 1) : R)) =
                ∏ i : ZMod c, ((-1 : R) ^ (k (i + 1) + 1) * ((s (i + 1) - 1).choose (k (i + 1)) : R) *
                  ((r i + q (i + 1) * (k (i + 1) + 1) - 1).choose (s i - 1) : R)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
            have h1 : ∏ i : ZMod c, (-1 : R) ^ (k (i + 1) + 1) =
                (-1 : R) ^ (∑ i : ZMod c, (k i + 1)) := by
              rw [← Finset.prod_pow_eq_pow_sum]
              exact Equiv.prod_comp (Equiv.addRight (1 : ZMod c)) fun i ↦ (-1 : R) ^ (k i + 1)
            have h2 : ∏ i : ZMod c, ((s (i + 1) - 1).choose (k (i + 1)) : R) =
                ∏ i : ZMod c, ((s i - 1).choose (k i) : R) :=
              Equiv.prod_comp (Equiv.addRight (1 : ZMod c)) fun i ↦ ((s i - 1).choose (k i) : R)
            rw [h1, h2, mul_assoc]
          simp_rw [h_rew]
          rw [Finset.prod_univ_sum]
          refine Finset.sum_nbij' (fun k i ↦ k (i + 1)) (fun k i ↦ k (i - 1)) ?_ ?_ ?_ ?_ ?_
          · intro k hk
            exact Fintype.mem_piFinset.2 fun i ↦ Fintype.mem_piFinset.1 hk (i + 1)
          · intro k hk
            exact Fintype.mem_piFinset.2 fun i ↦ by simpa using Fintype.mem_piFinset.1 hk (i - 1)
          · intro k _; ext i; simp
          · intro k _; ext i; simp
          · intro k _; rfl
        · refine Finset.sum_eq_zero fun k hk ↦ ?_
          push Not at hspos
          obtain ⟨i₀, hi₀⟩ := hspos
          have hk0 : ¬∀ i : ZMod c, 0 < k i := fun h ↦ by
            have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk i₀)
            have := h i₀
            omega
          simp [ite_eq_right hk0]
      -- Split on whether `s` is constant (`∀ i, s i = s (i + 1)`).
      suffices h_zero :
          ∑ k ∈ Kbox, (-1 : R) ^ (∑ i : ZMod c, k i) *
            (((∏ i : ZMod c, ((s i).choose (k i) : R) * ((r i + q (i + 1) * k (i + 1)).choose (s i) : R))) -
              ((∏ i : ZMod c, q i : ℕ) : R) *
                if ∀ i : ZMod c, 0 < k i then
                  (∏ i : ZMod c, ((s i - 1).choose (k i - 1) : R) *
                    ((r i + q (i + 1) * k (i + 1) - 1).choose (s i - 1) : R))
                else 0) = 0 by
        rw [h_zero, mul_zero]
      have h_split_sum :
          ∑ k ∈ Kbox, (-1 : R) ^ (∑ i : ZMod c, k i) *
            (((∏ i : ZMod c, ((s i).choose (k i) : R) * ((r i + q (i + 1) * k (i + 1)).choose (s i) : R))) -
              ((∏ i : ZMod c, q i : ℕ) : R) *
                if ∀ i : ZMod c, 0 < k i then
                  (∏ i : ZMod c, ((s i - 1).choose (k i - 1) : R) *
                    ((r i + q (i + 1) * k (i + 1) - 1).choose (s i - 1) : R))
                else 0) =
          (∑ k ∈ Kbox, (-1 : R) ^ (∑ i : ZMod c, k i) *
              (∏ i : ZMod c, ((s i).choose (k i) : R) * ((r i + q (i + 1) * k (i + 1)).choose (s i) : R))) -
          ((∏ i : ZMod c, q i : ℕ) : R) *
            (∑ k ∈ Kbox, (-1 : R) ^ (∑ i : ZMod c, k i) *
              (if ∀ i : ZMod c, 0 < k i then
                ∏ i : ZMod c, ((s i - 1).choose (k i - 1) : R) *
                  ((r i + q (i + 1) * k (i + 1) - 1).choose (s i - 1) : R)
              else 0)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h_split_sum, h_factorA, h_factorB]
      by_cases hconst : ∀ i : ZMod c, s i = s (i + 1)
      · -- `s` is a constant `d > 0`: both products equal `(-1)^(c*d) * Q^d` and cancel!
        have hspos : ∀ i : ZMod c, 0 < s i := by
          push Not at hs0
          obtain ⟨i₀, hi₀⟩ := hs0
          intro i
          have heq : ∀ n : ℕ, s i₀ = s (i₀ + (n : ZMod c)) := by
            intro n
            induction n with
            | zero => simp
            | succ n ih => rw [ih, hconst, add_assoc, Nat.cast_add, Nat.cast_one]
          have := heq ((i - i₀ : ZMod c)).val
          rw [ZMod.natCast_zmod_val, add_sub_cancel] at this
          omega
        rw [ite_eq_left hspos]
        have hA_val :
            ∏ i : ZMod c, ∑ x ∈ Finset.range (s (i + 1) + 1),
                (-1 : R) ^ x * ((s (i + 1)).choose x : R) * ((r i + q (i + 1) * x).choose (s i) : R) =
              ∏ i : ZMod c, ((-1 : R) ^ s (i + 1) * (q (i + 1) : R) ^ s (i + 1)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hZ := sum_neg_one_pow_mul_choose_mul_choose_add_mul (r i) (q (i + 1)) (s i) (s (i + 1)) (hconst i).le
          rw [ite_eq_right (not_lt_of_ge (hconst i).ge)] at hZ
          have hR := congrArg (Int.castRingHom R) hZ
          simpa using hR
        have hB_val :
            ∏ i : ZMod c, ∑ x ∈ Finset.range (s (i + 1)),
                (-1 : R) ^ (x + 1) * ((s (i + 1) - 1).choose x : R) *
                  ((r i + q (i + 1) * (x + 1) - 1).choose (s i - 1) : R) =
              ∏ i : ZMod c, ((-1 : R) ^ s (i + 1) * (q (i + 1) : R) ^ (s (i + 1) - 1)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hsi : 1 ≤ s (i + 1) := hspos (i + 1)
          have hZ := sum_neg_one_pow_mul_choose_mul_choose_add_mul
            (r i + q (i + 1) - 1) (q (i + 1)) (s i - 1) (s (i + 1) - 1)
            (Nat.sub_le_sub_right (hconst i).le 1)
          rw [ite_eq_right (by have := hconst i; omega)] at hZ
          have hR := congrArg (Int.castRingHom R) hZ
          simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast] at hR
          have h_eq_sum :
              ∑ x ∈ Finset.range (s (i + 1)),
                (-1 : R) ^ (x + 1) * ((s (i + 1) - 1).choose x : R) *
                  ((r i + q (i + 1) * (x + 1) - 1).choose (s i - 1) : R) =
              (-1 : R) * ∑ x ∈ Finset.range (s (i + 1) - 1 + 1),
                (-1 : R) ^ x * ((s (i + 1) - 1).choose x : R) *
                  ((r i + q (i + 1) - 1 + q (i + 1) * x).choose (s i - 1) : R) := by
            rw [Nat.sub_add_cancel hsi, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have harg : r i + q (i + 1) * (x + 1) - 1 = r i + q (i + 1) - 1 + q (i + 1) * x := by
              have hqi := hq (i + 1); rw [mul_add, mul_one]; omega
            rw [harg, pow_succ]; ring
          rw [h_eq_sum, hR, ← mul_assoc, ← _root_.pow_succ', Nat.sub_add_cancel hsi]
        rw [hA_val, hB_val]
        have h_Q : ((∏ i : ZMod c, q i : ℕ) : R) = ∏ i : ZMod c, (q (i + 1) : R) := by
          rw [Nat.cast_prod]
          exact (Equiv.prod_comp (Equiv.addRight (1 : ZMod c)) fun i ↦ (q i : R)).symm
        rw [h_Q, ← Finset.prod_mul_distrib]
        have h_eq_prod :
            ∏ i : ZMod c, ((q (i + 1) : R) * ((-1 : R) ^ s (i + 1) * (q (i + 1) : R) ^ (s (i + 1) - 1))) =
            ∏ i : ZMod c, ((-1 : R) ^ s (i + 1) * (q (i + 1) : R) ^ s (i + 1)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [mul_left_comm, ← _root_.pow_succ', Nat.sub_add_cancel (hspos (i + 1))]
        rw [h_eq_prod, sub_self]
      · -- `s` is not constant, so some `i₀` has `s i₀ < s (i₀ + 1)`, killing both products!
        have h_exists_lt : ∃ i₀ : ZMod c, s i₀ < s (i₀ + 1) := by
          by_contra hge
          push Not at hge
          have h_sum : ∑ i : ZMod c, s (i + 1) = ∑ i : ZMod c, s i :=
            Equiv.sum_comp (Equiv.addRight (1 : ZMod c)) s
          have hall := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hge i)).1 h_sum
          exact hconst fun i ↦ (hall i (Finset.mem_univ i)).symm
        obtain ⟨i₀, hi₀⟩ := h_exists_lt
        have hA0 :
            ∏ i : ZMod c, ∑ x ∈ Finset.range (s (i + 1) + 1),
                (-1 : R) ^ x * ((s (i + 1)).choose x : R) * ((r i + q (i + 1) * x).choose (s i) : R) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hZ := sum_neg_one_pow_mul_choose_mul_choose_add_mul (r i₀) (q (i₀ + 1)) (s i₀) (s (i₀ + 1)) hi₀.le
          rw [ite_eq_left hi₀] at hZ
          have hR := congrArg (Int.castRingHom R) hZ
          simpa using hR
        have hB0 :
            (if ∀ i : ZMod c, 0 < s i then
              ∏ i : ZMod c, ∑ x ∈ Finset.range (s (i + 1)),
                (-1 : R) ^ (x + 1) * ((s (i + 1) - 1).choose x : R) *
                  ((r i + q (i + 1) * (x + 1) - 1).choose (s i - 1) : R)
            else 0) = 0 := by
          split_ifs with hspos
          · refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            have hsi : 1 ≤ s (i₀ + 1) := hspos (i₀ + 1)
            have hlt' : s i₀ - 1 < s (i₀ + 1) - 1 := by have := hspos i₀; omega
            have hZ := sum_neg_one_pow_mul_choose_mul_choose_add_mul
              (r i₀ + q (i₀ + 1) - 1) (q (i₀ + 1)) (s i₀ - 1) (s (i₀ + 1) - 1) hlt'.le
            rw [ite_eq_left hlt'] at hZ
            have hR := congrArg (Int.castRingHom R) hZ
            simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, map_zero] at hR
            have h_eq_sum :
                ∑ x ∈ Finset.range (s (i₀ + 1)),
                  (-1 : R) ^ (x + 1) * ((s (i₀ + 1) - 1).choose x : R) *
                    ((r i₀ + q (i₀ + 1) * (x + 1) - 1).choose (s i₀ - 1) : R) =
                (-1 : R) * ∑ x ∈ Finset.range (s (i₀ + 1) - 1 + 1),
                  (-1 : R) ^ x * ((s (i₀ + 1) - 1).choose x : R) *
                    ((r i₀ + q (i₀ + 1) - 1 + q (i₀ + 1) * x).choose (s i₀ - 1) : R) := by
              rw [Nat.sub_add_cancel hsi, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              have harg : r i₀ + q (i₀ + 1) * (x + 1) - 1 = r i₀ + q (i₀ + 1) - 1 + q (i₀ + 1) * x := by
                have hqi := hq (i₀ + 1); rw [mul_add, mul_one]; omega
              rw [harg, pow_succ]; ring
            rw [h_eq_sum, hR, mul_zero]
          · rfl
        rw [hA0, hB0, mul_zero, sub_zero]
  · -- No `s : ZMod c → ℕ` satisfies `M + s = r + q * s`: so `M ≠ r` and every LHS term is `0`.
    have hMr : M ≠ r := fun heq ↦ hs ⟨0, fun i ↦ by simp [heq]⟩
    rw [ite_eq_right hMr]
    refine Finset.sum_eq_zero fun N _ ↦ ?_
    by_cases hk : ∃ k : ZMod c → ℕ, ∀ i, N i + k i = r i + q (i + 1) * k (i + 1)
    · obtain ⟨k, hk_eq⟩ := hk
      rw [h_prod_coeff N M]
      suffices h0 : ∑ m ∈ Fintype.piFinset (fun i : ZMod c ↦ Finset.range (N i + 1)),
          (if ∀ i, M i = N i - m i + q (i + 1) * m (i + 1) then
            ∏ i, ((N i).choose (m i) : R) * u i ^ m i else 0) = 0 by
        rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [ite_eq_right]
      intro hcond
      have hm_le (i : ZMod c) : m i ≤ N i :=
        Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hm i))
      refine hs ⟨fun i ↦ k i + m i, fun i ↦ ?_⟩
      dsimp only
      have h1 := hk_eq i
      have h2 := hcond i
      have h3 := hm_le i
      have h2' : M i + m i = N i + q (i + 1) * m (i + 1) := by omega
      rw [mul_add]; omega
    · change (if h : ∃ k : ZMod c → ℕ, ∀ i, N i + k i = r i + q (i + 1) * k (i + 1) then _ else 0) * _ = 0
      rw [dite_eq_right hk, zero_mul]

/-- **Exact critical formal-inverse coefficient** (`sharpness-cyclic-carries.md` eq. (19)):
for `G_i(Y) = Y_i + u_i Y_{i-1}^{q_i}` (`q_i ≥ 2`) with formal inverse `F = formalInverse H`,
`[Z^N] ∏ F_i(Z)^{r_i} = (-1)^{∑ k_i} (∏ u_i^{k_i}) (A - Q B)` whenever `N_i + k_i = r_i + q_{i+1} k_{i+1}`. -/
theorem coeff_prod_pow_formalInverse_critCyclicMap {R : Type*} [CommRing R] {q : ZMod c → ℕ}
    (hq : ∀ i, 2 ≤ q i) (u : ZMod c → R) (r N : ZMod c →₀ ℕ) {k : ZMod c → ℕ}
    (hk : ∀ i, N i + k i = r i + q (i + 1) * k (i + 1)) :
    let H (i : ZMod c) : MvPowerSeries (ZMod c) R := u i • (MvPowerSeries.X (i - 1)) ^ (q i)
    coeff N (∏ i : ZMod c, (formalInverse H i) ^ (r i)) =
      (-1 : R) ^ (∑ i : ZMod c, k i) * (∏ i : ZMod c, u i ^ k i) *
        (((∏ i : ZMod c, (N i + k i).choose (k i) : ℕ) : R) -
          ((∏ i : ZMod c, q i : ℕ) : R) *
            if ∀ i : ZMod c, 0 < k i then
              ((∏ i : ZMod c, (N i + k i - 1).choose (k i - 1) : ℕ) : R)
            else 0) := by
  intro H
  have hH : ∀ i (α : ZMod c →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0 := by
    intro i α hα
    simp only [H, X_pow_eq_monomial_single, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial]
    split_ifs with heq
    · subst heq
      have hdeg : (Finsupp.single (i - 1) (q i)).degree = q i := by simp
      have := hq i
      omega
    · rw [mul_zero]
  have hG0 (i : ZMod c) : constantCoeff (critCyclicMap q u i) = 0 := by
    have hq0 : q i ≠ 0 := by have := hq i; omega
    simp [critCyclicMap, hq0]
  have hG : HasSubst (critCyclicMap q u) := hasSubst_of_constantCoeff_zero hG0
  have hF0 := constantCoeff_formalInverse hH
  have hF : HasSubst (formalInverse H) := hasSubst_of_constantCoeff_zero hF0
  have h_eq : critInvProdSeries q u r = ∏ i : ZMod c, (formalInverse H i) ^ (r i) := by
    have h1 : (critInvProdSeries q u r).subst (fun i ↦ (critCyclicMap q u i).subst (formalInverse H)) =
        critInvProdSeries q u r := by
      have hGF : (fun i ↦ (critCyclicMap q u i).subst (formalInverse H)) = MvPowerSeries.X :=
        funext fun i ↦ subst_formalInverse hH i
      rw [hGF]
      exact congrFun MvPowerSeries.subst_self (critInvProdSeries q u r)
    rw [← h1, ← subst_comp_subst_apply hG hF, subst_critInvProdSeries hq u r]
    rw [← coe_substAlgHom hF, substAlgHom_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [← h_eq]
  exact coeff_critInvProdSeries_of_rel hq u r N hk

end CyclicInversion

section DividedPower

open Finset Finsupp MvPowerSeries IsUltrametricDist Nat

/-- Weighted divided-power derivative bound over `ℂ_[p]`:
`‖(∏ x, (α x)!) * [X^α] f‖ * lam ^ α.degree ≤ ε` for every multi-index `α`.
At `lam = p ^ (1 / (p - 1))`, this expresses integrality of derivatives of `t * f(Z / t)`
with `v(t) = 1 / (p - 1)` without needing to adjoin `t`. -/
def HasWeightedDerivs {X : Type*} [Fintype X] {p : ℕ} [Fact p.Prime] (lam ε : ℝ)
    (f : MvPowerSeries X ℂ_[p]) : Prop :=
  ∀ α : X →₀ ℕ, ‖((∏ x : X, (α x)! : ℕ) : ℂ_[p]) * coeff α f‖ * lam ^ α.degree ≤ ε

lemma HasWeightedDerivs.mono {X : Type*} [Fintype X] {p : ℕ} [Fact p.Prime] {lam ε₁ ε₂ : ℝ}
    {f : MvPowerSeries X ℂ_[p]} (hf : HasWeightedDerivs lam ε₁ f) (hε : ε₁ ≤ ε₂) :
    HasWeightedDerivs lam ε₂ f :=
  fun α ↦ (hf α).trans hε

lemma HasWeightedDerivs.zero {X : Type*} [Fintype X] {p : ℕ} [Fact p.Prime] {lam ε : ℝ}
    (hε : 0 ≤ ε) : HasWeightedDerivs lam ε (0 : MvPowerSeries X ℂ_[p]) := by
  intro α; simp [hε]

lemma HasWeightedDerivs.add {X : Type*} [Fintype X] {p : ℕ} [Fact p.Prime] {lam ε : ℝ}
    {f g : MvPowerSeries X ℂ_[p]} (hlam : 0 ≤ lam)
    (hf : HasWeightedDerivs lam ε f) (hg : HasWeightedDerivs lam ε g) :
    HasWeightedDerivs lam ε (f + g) := by
  intro α
  rw [map_add, mul_add]
  have h1 : ‖((∏ x : X, (α x)! : ℕ) : ℂ_[p]) * coeff α f +
      ((∏ x : X, (α x)! : ℕ) : ℂ_[p]) * coeff α g‖ ≤
      max ‖((∏ x : X, (α x)! : ℕ) : ℂ_[p]) * coeff α f‖
          ‖((∏ x : X, (α x)! : ℕ) : ℂ_[p]) * coeff α g‖ :=
    norm_add_le_max _ _
  calc ‖((∏ x : X, (α x)! : ℕ) : ℂ_[p]) * coeff α f +
          ((∏ x : X, (α x)! : ℕ) : ℂ_[p]) * coeff α g‖ * lam ^ α.degree
      ≤ max ‖((∏ x : X, (α x)! : ℕ) : ℂ_[p]) * coeff α f‖
            ‖((∏ x : X, (α x)! : ℕ) : ℂ_[p]) * coeff α g‖ * lam ^ α.degree :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hlam _)
    _ = max (‖((∏ x : X, (α x)! : ℕ) : ℂ_[p]) * coeff α f‖ * lam ^ α.degree)
            (‖((∏ x : X, (α x)! : ℕ) : ℂ_[p]) * coeff α g‖ * lam ^ α.degree) :=
        max_mul_of_nonneg _ _ (pow_nonneg hlam _)
    _ ≤ ε := max_le (hf α) (hg α)

lemma HasWeightedDerivs.neg {X : Type*} [Fintype X] {p : ℕ} [Fact p.Prime] {lam ε : ℝ}
    {f : MvPowerSeries X ℂ_[p]} (hf : HasWeightedDerivs lam ε f) :
    HasWeightedDerivs lam ε (-f) := by
  intro α
  simpa [map_neg, mul_neg, norm_neg] using hf α

lemma HasWeightedDerivs.sub {X : Type*} [Fintype X] {p : ℕ} [Fact p.Prime] {lam ε : ℝ}
    {f g : MvPowerSeries X ℂ_[p]} (hlam : 0 ≤ lam)
    (hf : HasWeightedDerivs lam ε f) (hg : HasWeightedDerivs lam ε g) :
    HasWeightedDerivs lam ε (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hlam hg.neg

lemma HasWeightedDerivs.X {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ} [Fact p.Prime]
    {lam : ℝ} (hlam : 0 ≤ lam) (i : X) :
    HasWeightedDerivs lam lam (MvPowerSeries.X i : MvPowerSeries X ℂ_[p]) := by
  intro α
  rw [MvPowerSeries.coeff_X]
  split_ifs with hα
  · subst hα
    have hprod : (∏ x : X, ((Finsupp.single i 1) x)!) = 1 :=
      Finset.prod_eq_one fun x _ ↦ by
        by_cases hx : x = i
        · subst hx; simp
        · rw [Finsupp.single_eq_of_ne hx]; simp
    simp [hprod]
  · simp [hlam]

lemma HasWeightedDerivs.mul {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ} [Fact p.Prime]
    {lam ε₁ ε₂ : ℝ} {f g : MvPowerSeries X ℂ_[p]} (hlam : 0 ≤ lam)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hf : HasWeightedDerivs lam ε₁ f) (hg : HasWeightedDerivs lam ε₂ g) :
    HasWeightedDerivs lam (ε₁ * ε₂) (f * g) := by
  intro α
  rw [MvPowerSeries.coeff_mul, Finset.mul_sum]
  have hterm (x : (X →₀ ℕ) × (X →₀ ℕ)) (hx : x ∈ antidiagonal α) :
      ‖((∏ i : X, (α i)! : ℕ) : ℂ_[p]) * (coeff x.1 f * coeff x.2 g)‖ * lam ^ α.degree ≤
        ε₁ * ε₂ := by
    have hsum : x.1 + x.2 = α := HasAntidiagonal.mem_antidiagonal.1 hx
    have hdeg : α.degree = x.1.degree + x.2.degree := by rw [← hsum, map_add]
    have h_fact : (∏ i : X, (α i)!) =
        (∏ i : X, (α i).choose (x.1 i)) * (∏ i : X, (x.1 i)!) * (∏ i : X, (x.2 i)!) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : x.1 i + x.2 i = α i := by simp [← hsum]
      have hch := Nat.choose_mul_factorial_mul_factorial (show x.1 i ≤ α i by omega)
      rw [show α i - x.1 i = x.2 i by omega] at hch
      exact hch.symm
    have h_eq : ((∏ i : X, (α i)! : ℕ) : ℂ_[p]) * (coeff x.1 f * coeff x.2 g) =
        ((∏ i : X, (α i).choose (x.1 i) : ℕ) : ℂ_[p]) *
          (((∏ i : X, (x.1 i)! : ℕ) : ℂ_[p]) * coeff x.1 f) *
          (((∏ i : X, (x.2 i)! : ℕ) : ℂ_[p]) * coeff x.2 g) := by
      rw [h_fact]; push_cast; ring
    have hch_le : ‖((∏ i : X, (α i).choose (x.1 i) : ℕ) : ℂ_[p])‖ ≤ 1 :=
      IsUltrametricDist.norm_natCast_le_one ℂ_[p] _
    rw [h_eq, norm_mul, norm_mul, hdeg, pow_add]
    calc ‖((∏ i : X, (α i).choose (x.1 i) : ℕ) : ℂ_[p])‖ *
            ‖((∏ i : X, (x.1 i)! : ℕ) : ℂ_[p]) * coeff x.1 f‖ *
            ‖((∏ i : X, (x.2 i)! : ℕ) : ℂ_[p]) * coeff x.2 g‖ *
            (lam ^ x.1.degree * lam ^ x.2.degree)
        = ‖((∏ i : X, (α i).choose (x.1 i) : ℕ) : ℂ_[p])‖ *
            ((‖((∏ i : X, (x.1 i)! : ℕ) : ℂ_[p]) * coeff x.1 f‖ * lam ^ x.1.degree) *
             (‖((∏ i : X, (x.2 i)! : ℕ) : ℂ_[p]) * coeff x.2 g‖ * lam ^ x.2.degree)) := by ring
      _ ≤ 1 * (ε₁ * ε₂) := by
            refine mul_le_mul hch_le
              (mul_le_mul (hf x.1) (hg x.2) (mul_nonneg (norm_nonneg _) (pow_nonneg hlam _)) hε₁)
              (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hlam _))
                (mul_nonneg (norm_nonneg _) (pow_nonneg hlam _))) zero_le_one
      _ = ε₁ * ε₂ := one_mul _
  have hnorm : ‖∑ x ∈ antidiagonal α,
      ((∏ i : X, (α i)! : ℕ) : ℂ_[p]) * (coeff x.1 f * coeff x.2 g)‖ * lam ^ α.degree ≤
      ε₁ * ε₂ := by
    by_cases hlam0 : lam ^ α.degree = 0
    · rw [hlam0, mul_zero]; exact mul_nonneg hε₁ hε₂
    · have hpos : 0 < lam ^ α.degree := lt_of_le_of_ne (pow_nonneg hlam _) (Ne.symm hlam0)
      rw [← le_div_iff₀ hpos]
      exact norm_sum_le_of_forall_le_of_nonneg (div_nonneg (mul_nonneg hε₁ hε₂) hpos.le)
        fun x hx ↦ (le_div_iff₀ hpos).2 (hterm x hx)
  exact hnorm

lemma HasWeightedDerivs.pderiv {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ} [Fact p.Prime]
    {lam ε : ℝ} {f : MvPowerSeries X ℂ_[p]} (hlam : 0 < lam)
    (hf : HasWeightedDerivs lam ε f) (x : X) :
    HasWeightedDerivs lam (ε / lam) (MvPowerSeries.pderiv x f) := by
  intro β
  rw [MvPowerSeries.coeff_pderiv]
  have hfact : (∏ i : X, ((β + Finsupp.single x (1 : ℕ)) i)!) = (β x + 1) * ∏ i : X, (β i)! := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ (β i)!) (Finset.mem_univ x), ← mul_assoc]
    congr 1
    · rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ x := (Finset.mem_erase.1 hi).1
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
  have hdeg : (β + Finsupp.single x 1).degree = β.degree + 1 := by simp [map_add]
  have h_eq : ((∏ i : X, (β i)! : ℕ) : ℂ_[p]) *
        (coeff (β + Finsupp.single x 1) f * ((β x : ℂ_[p]) + 1)) =
      ((∏ i : X, ((β + Finsupp.single x (1 : ℕ)) i)! : ℕ) : ℂ_[p]) *
        coeff (β + Finsupp.single x 1) f := by
    rw [hfact]; push_cast; ring
  rw [h_eq, le_div_iff₀ hlam, mul_assoc, ← pow_succ, ← hdeg]
  exact hf (β + Finsupp.single x 1)

lemma HasWeightedDerivs.pow {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ} [Fact p.Prime]
    {lam : ℝ} {f : MvPowerSeries X ℂ_[p]} (hlam : 0 < lam)
    (hf0 : constantCoeff f = 0) (hf : HasWeightedDerivs lam lam f) (r : ℕ) :
    HasWeightedDerivs lam (‖(r ! : ℂ_[p])‖ * lam ^ r) (f ^ r) := by
  induction r with
  | zero =>
    intro α
    rw [pow_zero, MvPowerSeries.coeff_one]
    split_ifs with hα
    · subst hα; simp
    · simp
  | succ r ih =>
    intro α
    by_cases hα : α = 0
    · subst hα
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_pow, hf0, zero_pow (Nat.succ_ne_zero r),
        mul_zero, norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg hlam.le _)
    · obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 hα
      have hx_pos : 1 ≤ α x := Nat.pos_of_ne_zero (by simpa using hx)
      let β : X →₀ ℕ := α - Finsupp.single x 1
      have hα_eq : α = β + Finsupp.single x 1 := by
        ext y
        by_cases hy : y = x
        · subst hy; simp [β, Nat.sub_add_cancel hx_pos]
        · simp [β, hy]
      have hdeg : α.degree = β.degree + 1 := by rw [hα_eq, map_add]; simp
      have hfact : (∏ i : X, (α i)!) = (β x + 1) * ∏ i : X, (β i)! := by
        rw [hα_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
            ← Finset.mul_prod_erase Finset.univ (fun i ↦ (β i)!) (Finset.mem_univ x), ← mul_assoc]
        congr 1
        · rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : i ≠ x := (Finset.mem_erase.1 hi).1
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
      have hpderiv_eq : MvPowerSeries.pderiv x (f ^ (r + 1)) =
          ((r + 1 : ℕ) : ℂ_[p]) • (MvPowerSeries.pderiv x f * f ^ r) := by
        rw [Derivation.leibniz_pow, Nat.cast_smul_eq_nsmul, Nat.add_sub_cancel]
        simp [smul_eq_mul, mul_comm]
      have hcoeff_eq :
          ((∏ i : X, (α i)! : ℕ) : ℂ_[p]) * coeff α (f ^ (r + 1)) =
            ((r + 1 : ℕ) : ℂ_[p]) *
              (((∏ i : X, (β i)! : ℕ) : ℂ_[p]) * coeff β (MvPowerSeries.pderiv x f * f ^ r)) := by
        have h1 := congrArg (coeff β) hpderiv_eq
        rw [MvPowerSeries.coeff_pderiv, ← hα_eq, MvPowerSeries.coeff_smul] at h1
        have h2 := congrArg (((∏ i : X, (β i)! : ℕ) : ℂ_[p]) * ·) h1
        have h3 : ((∏ i : X, (β i)! : ℕ) : ℂ_[p]) *
            (coeff α (f ^ (r + 1)) * ((β x : ℂ_[p]) + 1)) =
            ((∏ i : X, (α i)! : ℕ) : ℂ_[p]) * coeff α (f ^ (r + 1)) := by
          rw [hfact]; push_cast; ring
        rw [h3] at h2
        rw [h2]; ring
      have h_mul_bound := (hf.pderiv hlam x).mul hlam.le (by positivity)
        (mul_nonneg (norm_nonneg _) (pow_nonneg hlam.le _)) ih β
      rw [div_self hlam.ne', one_mul] at h_mul_bound
      rw [hcoeff_eq, hdeg, pow_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      calc ‖((r + 1 : ℕ) : ℂ_[p]) *
              (((∏ i : X, (β i)! : ℕ) : ℂ_[p]) * coeff β (MvPowerSeries.pderiv x f * f ^ r))‖ *
              (lam ^ β.degree * lam)
          = ‖((r + 1 : ℕ) : ℂ_[p])‖ *
              (‖((∏ i : X, (β i)! : ℕ) : ℂ_[p]) * coeff β (MvPowerSeries.pderiv x f * f ^ r)‖ *
                lam ^ β.degree) * lam := by rw [norm_mul]; ring
        _ ≤ ‖((r + 1 : ℕ) : ℂ_[p])‖ * (‖(r ! : ℂ_[p])‖ * lam ^ r) * lam :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h_mul_bound (norm_nonneg _)) hlam.le
        _ = ‖((r + 1 : ℕ) : ℂ_[p]) * (r ! : ℂ_[p])‖ * (lam ^ r * lam) := by rw [norm_mul]; ring

lemma HasWeightedDerivs.pow_sub {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ} [Fact p.Prime]
    {lam ε : ℝ} {f g : MvPowerSeries X ℂ_[p]} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0)
    (hf : HasWeightedDerivs lam lam f) (hg : HasWeightedDerivs lam lam g)
    (hfg : HasWeightedDerivs lam (ε * lam) (f - g)) (r : ℕ) :
    HasWeightedDerivs lam (ε * (‖(r ! : ℂ_[p])‖ * lam ^ r)) (f ^ r - g ^ r) := by
  induction r with
  | zero =>
    simpa only [pow_zero, sub_self] using
      HasWeightedDerivs.zero (X := X) (p := p) (lam := lam)
        (mul_nonneg hε (mul_nonneg (norm_nonneg ((0 ! : ℕ) : ℂ_[p])) zero_le_one))
  | succ r ih =>
    intro α
    by_cases hα : α = 0
    · subst hα
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_pow, map_pow, hf0, hg0,
        zero_pow (Nat.succ_ne_zero r), sub_self, mul_zero, norm_zero, zero_mul]
      exact mul_nonneg hε (mul_nonneg (norm_nonneg _) (pow_nonneg hlam.le _))
    · obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 hα
      have hx_pos : 1 ≤ α x := Nat.pos_of_ne_zero (by simpa using hx)
      let β : X →₀ ℕ := α - Finsupp.single x 1
      have hα_eq : α = β + Finsupp.single x 1 := by
        ext y
        by_cases hy : y = x
        · subst hy; simp [β, Nat.sub_add_cancel hx_pos]
        · simp [β, hy]
      have hdeg : α.degree = β.degree + 1 := by rw [hα_eq, map_add]; simp
      have hfact : (∏ i : X, (α i)!) = (β x + 1) * ∏ i : X, (β i)! := by
        rw [hα_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
            ← Finset.mul_prod_erase Finset.univ (fun i ↦ (β i)!) (Finset.mem_univ x), ← mul_assoc]
        congr 1
        · rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : i ≠ x := (Finset.mem_erase.1 hi).1
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
      have hpderiv_eq : MvPowerSeries.pderiv x (f ^ (r + 1) - g ^ (r + 1)) =
          ((r + 1 : ℕ) : ℂ_[p]) •
            (MvPowerSeries.pderiv x f * (f ^ r - g ^ r) +
              MvPowerSeries.pderiv x (f - g) * g ^ r) := by
        rw [map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow, map_sub,
          Nat.cast_smul_eq_nsmul, Nat.add_sub_cancel]
        simp only [smul_eq_mul, ← smul_sub]
        congr 1
        ring
      have hcoeff_eq :
          ((∏ i : X, (α i)! : ℕ) : ℂ_[p]) * coeff α (f ^ (r + 1) - g ^ (r + 1)) =
            ((r + 1 : ℕ) : ℂ_[p]) *
              (((∏ i : X, (β i)! : ℕ) : ℂ_[p]) *
                coeff β (MvPowerSeries.pderiv x f * (f ^ r - g ^ r) +
                  MvPowerSeries.pderiv x (f - g) * g ^ r)) := by
        have h1 := congrArg (coeff β) hpderiv_eq
        rw [MvPowerSeries.coeff_pderiv, ← hα_eq, MvPowerSeries.coeff_smul] at h1
        have h2 := congrArg (((∏ i : X, (β i)! : ℕ) : ℂ_[p]) * ·) h1
        have h3 : ((∏ i : X, (β i)! : ℕ) : ℂ_[p]) *
            (coeff α (f ^ (r + 1) - g ^ (r + 1)) * ((β x : ℂ_[p]) + 1)) =
            ((∏ i : X, (α i)! : ℕ) : ℂ_[p]) * coeff α (f ^ (r + 1) - g ^ (r + 1)) := by
          rw [hfact]; push_cast; ring
        rw [h3] at h2
        rw [h2]; ring
      have h1 : HasWeightedDerivs lam (ε * (‖(r ! : ℂ_[p])‖ * lam ^ r))
          (MvPowerSeries.pderiv x f * (f ^ r - g ^ r)) := by
        have hm := (hf.pderiv hlam x).mul hlam.le (by positivity)
          (mul_nonneg hε (mul_nonneg (norm_nonneg _) (pow_nonneg hlam.le _))) ih
        rwa [div_self hlam.ne', one_mul] at hm
      have h2 : HasWeightedDerivs lam (ε * (‖(r ! : ℂ_[p])‖ * lam ^ r))
          (MvPowerSeries.pderiv x (f - g) * g ^ r) := by
        have hm := (hfg.pderiv hlam x).mul hlam.le (by positivity)
          (mul_nonneg (norm_nonneg _) (pow_nonneg hlam.le _)) (hg.pow hlam hg0 r)
        rwa [mul_div_cancel_right₀ _ hlam.ne'] at hm
      have hsum_bound := (h1.add hlam.le h2) β
      rw [hcoeff_eq, hdeg, pow_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      calc ‖((r + 1 : ℕ) : ℂ_[p]) *
              (((∏ i : X, (β i)! : ℕ) : ℂ_[p]) *
                coeff β (MvPowerSeries.pderiv x f * (f ^ r - g ^ r) +
                  MvPowerSeries.pderiv x (f - g) * g ^ r))‖ * (lam ^ β.degree * lam)
          = ‖((r + 1 : ℕ) : ℂ_[p])‖ *
              (‖((∏ i : X, (β i)! : ℕ) : ℂ_[p]) *
                coeff β (MvPowerSeries.pderiv x f * (f ^ r - g ^ r) +
                  MvPowerSeries.pderiv x (f - g) * g ^ r)‖ * lam ^ β.degree) * lam := by
            rw [norm_mul]; ring
        _ ≤ ‖((r + 1 : ℕ) : ℂ_[p])‖ * (ε * (‖(r ! : ℂ_[p])‖ * lam ^ r)) * lam :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsum_bound (norm_nonneg _)) hlam.le
        _ = ε * (‖((r + 1 : ℕ) : ℂ_[p]) * (r ! : ℂ_[p])‖ * (lam ^ r * lam)) := by
            rw [norm_mul]; ring

lemma HasWeightedDerivs.finset_prod_pow {ι X : Type*} [Fintype X] [DecidableEq X]
    {p : ℕ} [Fact p.Prime] {lam : ℝ} (hlam : 0 < lam) (s : Finset ι)
    (f : ι → MvPowerSeries X ℂ_[p]) (r : ι → ℕ)
    (hf0 : ∀ i ∈ s, constantCoeff (f i) = 0)
    (hf : ∀ i ∈ s, HasWeightedDerivs lam lam (f i)) :
    HasWeightedDerivs lam (∏ i ∈ s, (‖((r i)! : ℂ_[p])‖ * lam ^ (r i)))
      (∏ i ∈ s, (f i) ^ (r i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro α
    rw [Finset.prod_empty, Finset.prod_empty, MvPowerSeries.coeff_one]
    split_ifs with hα
    · subst hα; simp
    · simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine ((hf a (Finset.mem_insert_self a s)).pow hlam (hf0 a (Finset.mem_insert_self a s))
      (r a)).mul hlam.le (mul_nonneg (norm_nonneg _) (pow_nonneg hlam.le _))
      (Finset.prod_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hlam.le _))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

lemma HasWeightedDerivs.finset_prod_pow_sub {ι X : Type*} [Fintype X] [DecidableEq X]
    {p : ℕ} [Fact p.Prime] {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε) (s : Finset ι)
    (f g : ι → MvPowerSeries X ℂ_[p]) (r : ι → ℕ)
    (hf0 : ∀ i ∈ s, constantCoeff (f i) = 0) (hg0 : ∀ i ∈ s, constantCoeff (g i) = 0)
    (hf : ∀ i ∈ s, HasWeightedDerivs lam lam (f i))
    (hg : ∀ i ∈ s, HasWeightedDerivs lam lam (g i))
    (hfg : ∀ i ∈ s, HasWeightedDerivs lam (ε * lam) (f i - g i)) :
    HasWeightedDerivs lam (ε * ∏ i ∈ s, (‖((r i)! : ℂ_[p])‖ * lam ^ (r i)))
      (∏ i ∈ s, (f i) ^ (r i) - ∏ i ∈ s, (g i) ^ (r i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.prod_empty, sub_self] using
      HasWeightedDerivs.zero (mul_nonneg hε zero_le_one)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hsplit : (f a) ^ (r a) * ∏ i ∈ s, (f i) ^ (r i) -
        (g a) ^ (r a) * ∏ i ∈ s, (g i) ^ (r i) =
        ((f a) ^ (r a) - (g a) ^ (r a)) * ∏ i ∈ s, (f i) ^ (r i) +
        (g a) ^ (r a) * (∏ i ∈ s, (f i) ^ (r i) - ∏ i ∈ s, (g i) ^ (r i)) := by ring
    rw [hsplit]
    have ha_mem := Finset.mem_insert_self a s
    have h1 := ((hf a ha_mem).pow_sub hlam hε (hf0 a ha_mem) (hg0 a ha_mem) (hg a ha_mem)
      (hfg a ha_mem) (r a)).mul hlam.le
      (mul_nonneg hε (mul_nonneg (norm_nonneg _) (pow_nonneg hlam.le _)))
      (Finset.prod_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hlam.le _))
      (HasWeightedDerivs.finset_prod_pow hlam s f r
        (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
    have h2 := ((hg a ha_mem).pow hlam (hg0 a ha_mem) (r a)).mul hlam.le
      (mul_nonneg (norm_nonneg _) (pow_nonneg hlam.le _))
      (mul_nonneg hε (Finset.prod_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hlam.le _)))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
    have h1' : HasWeightedDerivs lam
        (ε * (‖((r a)! : ℂ_[p])‖ * lam ^ r a * ∏ i ∈ s, ‖((r i)! : ℂ_[p])‖ * lam ^ r i))
        (((f a) ^ (r a) - (g a) ^ (r a)) * ∏ i ∈ s, (f i) ^ (r i)) := by
      simpa only [mul_assoc] using h1
    have h2' : HasWeightedDerivs lam
        (ε * (‖((r a)! : ℂ_[p])‖ * lam ^ r a * ∏ i ∈ s, ‖((r i)! : ℂ_[p])‖ * lam ^ r i))
        ((g a) ^ (r a) * (∏ i ∈ s, (f i) ^ (r i) - ∏ i ∈ s, (g i) ^ (r i))) := by
      simpa only [mul_left_comm, mul_assoc] using h2
    exact h1'.add hlam.le h2'

lemma HasWeightedDerivs.subst {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ} [Fact p.Prime]
    {lam ε : ℝ} {f : MvPowerSeries X ℂ_[p]} {g : X → MvPowerSeries X ℂ_[p]}
    (hlam : 0 < lam) (hε : 0 ≤ ε) (hf : HasWeightedDerivs lam ε f)
    (hg0 : ∀ i, constantCoeff (g i) = 0) (hg : ∀ i, HasWeightedDerivs lam lam (g i)) :
    HasWeightedDerivs lam ε (f.subst g) := by
  intro α
  have h_trunc : coeff α (f.subst g) =
      ∑ e ∈ (finite_of_degree_lt (α.degree + 1)).toFinset,
        coeff e f * coeff α (∏ i : X, (g i) ^ (e i)) := by
    have h1 (G : MvPowerSeries X ℂ_[p]) :
        (truncTotal (α.degree + 1) G).coeff α = coeff α G := by
      simp [truncTotal, truncFinset]
    rw [← h1 (f.subst g), truncTotal_subst_eq_truncTotal_truncTotal_subst hg0, h1]
    simp [truncTotal, truncFinset, MvPowerSeries.subst_coe, MvPolynomial.aeval_monomial,
      ← Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [h_trunc, Finset.mul_sum]
  have hpos : 0 < lam ^ α.degree := pow_pos hlam _
  rw [← le_div_iff₀ hpos]
  refine norm_sum_le_of_forall_le_of_nonneg (div_nonneg hε hpos.le) fun e _ ↦ ?_
  rw [le_div_iff₀ hpos]
  have hterm : ((∏ x : X, (α x)! : ℕ) : ℂ_[p]) *
      (coeff e f * coeff α (∏ i : X, (g i) ^ e i)) =
      coeff e f * (((∏ x : X, (α x)! : ℕ) : ℂ_[p]) * coeff α (∏ i : X, (g i) ^ e i)) := by ring
  rw [hterm, norm_mul, mul_assoc]
  have hprod := HasWeightedDerivs.finset_prod_pow hlam Finset.univ g e (fun i _ ↦ hg0 i)
    (fun i _ ↦ hg i) α
  have hpeq : (∏ i : X, ‖((e i)! : ℂ_[p])‖ * lam ^ e i) =
      ‖((∏ i : X, (e i)! : ℕ) : ℂ_[p])‖ * lam ^ e.degree := by
    rw [Finset.prod_mul_distrib, Nat.cast_prod, norm_prod, Finset.prod_pow_eq_pow_sum,
      Finsupp.degree_eq_sum]
  rw [hpeq] at hprod
  calc ‖coeff e f‖ * (‖((∏ x : X, (α x)! : ℕ) : ℂ_[p]) * coeff α (∏ i : X, (g i) ^ e i)‖ *
          lam ^ α.degree)
      ≤ ‖coeff e f‖ * (‖((∏ i : X, (e i)! : ℕ) : ℂ_[p])‖ * lam ^ e.degree) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖((∏ i : X, (e i)! : ℕ) : ℂ_[p]) * coeff e f‖ * lam ^ e.degree := by
        rw [norm_mul]; ring
    _ ≤ ε := hf e

lemma HasWeightedDerivs.subst_sub {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ} [Fact p.Prime]
    {lam ε : ℝ} {f : MvPowerSeries X ℂ_[p]} {g₁ g₂ : X → MvPowerSeries X ℂ_[p]}
    (hlam : 0 < lam) (hε : 0 ≤ ε) (hf : HasWeightedDerivs lam lam f)
    (hg₁0 : ∀ i, constantCoeff (g₁ i) = 0) (hg₂0 : ∀ i, constantCoeff (g₂ i) = 0)
    (hg₁ : ∀ i, HasWeightedDerivs lam lam (g₁ i)) (hg₂ : ∀ i, HasWeightedDerivs lam lam (g₂ i))
    (hdiff : ∀ i, HasWeightedDerivs lam (ε * lam) (g₁ i - g₂ i)) :
    HasWeightedDerivs lam (ε * lam) (f.subst g₁ - f.subst g₂) := by
  intro α
  have h_trunc (g : X → MvPowerSeries X ℂ_[p]) (hg0 : ∀ i, constantCoeff (g i) = 0) :
      coeff α (f.subst g) =
        ∑ e ∈ (finite_of_degree_lt (α.degree + 1)).toFinset,
          coeff e f * coeff α (∏ i : X, (g i) ^ (e i)) := by
    have h1 (G : MvPowerSeries X ℂ_[p]) :
        (truncTotal (α.degree + 1) G).coeff α = coeff α G := by
      simp [truncTotal, truncFinset]
    rw [← h1 (f.subst g), truncTotal_subst_eq_truncTotal_truncTotal_subst hg0, h1]
    simp [truncTotal, truncFinset, MvPowerSeries.subst_coe, MvPolynomial.aeval_monomial,
      ← Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [map_sub, h_trunc g₁ hg₁0, h_trunc g₂ hg₂0, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hpos : 0 < lam ^ α.degree := pow_pos hlam _
  rw [← le_div_iff₀ hpos]
  refine norm_sum_le_of_forall_le_of_nonneg (div_nonneg (mul_nonneg hε hlam.le) hpos.le) fun e _ ↦ ?_
  rw [le_div_iff₀ hpos]
  have hterm : ((∏ x : X, (α x)! : ℕ) : ℂ_[p]) *
      (coeff e f * coeff α (∏ i : X, (g₁ i) ^ e i) - coeff e f * coeff α (∏ i : X, (g₂ i) ^ e i)) =
      coeff e f * (((∏ x : X, (α x)! : ℕ) : ℂ_[p]) *
        coeff α (∏ i : X, (g₁ i) ^ e i - ∏ i : X, (g₂ i) ^ e i)) := by
    rw [map_sub]; ring
  rw [hterm, norm_mul, mul_assoc]
  have hprod := HasWeightedDerivs.finset_prod_pow_sub hlam hε Finset.univ g₁ g₂ e
    (fun i _ ↦ hg₁0 i) (fun i _ ↦ hg₂0 i) (fun i _ ↦ hg₁ i) (fun i _ ↦ hg₂ i)
    (fun i _ ↦ hdiff i) α
  have hpeq : (∏ i : X, ‖((e i)! : ℂ_[p])‖ * lam ^ e i) =
      ‖((∏ i : X, (e i)! : ℕ) : ℂ_[p])‖ * lam ^ e.degree := by
    rw [Finset.prod_mul_distrib, Nat.cast_prod, norm_prod, Finset.prod_pow_eq_pow_sum,
      Finsupp.degree_eq_sum]
  rw [hpeq] at hprod
  calc ‖coeff e f‖ * (‖((∏ x : X, (α x)! : ℕ) : ℂ_[p]) *
          coeff α (∏ i : X, (g₁ i) ^ e i - ∏ i : X, (g₂ i) ^ e i)‖ * lam ^ α.degree)
      ≤ ‖coeff e f‖ * (ε * (‖((∏ i : X, (e i)! : ℕ) : ℂ_[p])‖ * lam ^ e.degree)) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ε * (‖((∏ i : X, (e i)! : ℕ) : ℂ_[p]) * coeff e f‖ * lam ^ e.degree) := by
        rw [norm_mul]; ring
    _ ≤ ε * lam := mul_le_mul_of_nonneg_left (hf e) hε

lemma HasWeightedDerivs.formalInverse {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ}
    [Fact p.Prime] {lam : ℝ} (hlam : 0 < lam) {H : X → MvPowerSeries X ℂ_[p]}
    (hH_deg : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0)
    (hH : ∀ i, HasWeightedDerivs lam lam (H i)) (i : X) :
    HasWeightedDerivs lam lam (formalInverse H i) := by
  have h_approx (n : ℕ) (j : X) : HasWeightedDerivs lam lam (formalInverseApprox H n j) := by
    induction n generalizing j with
    | zero => exact HasWeightedDerivs.X hlam.le j
    | succ n ih =>
      exact (HasWeightedDerivs.X hlam.le j).sub hlam.le
        ((hH j).subst hlam hlam.le (constantCoeff_formalInverseApprox hH_deg n) ih)
  intro α
  rw [coeff_formalInverse_eq_approx hH_deg (n := α.degree) (by omega) i]
  exact h_approx α.degree i α

lemma HasWeightedDerivs.formalInverse_sub {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ}
    [Fact p.Prime] {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε)
    {H₁ H₂ : X → MvPowerSeries X ℂ_[p]}
    (hH₁_deg : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H₁ i) = 0)
    (hH₂_deg : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H₂ i) = 0)
    (hH₁ : ∀ i, HasWeightedDerivs lam lam (H₁ i))
    (hH₂ : ∀ i, HasWeightedDerivs lam lam (H₂ i))
    (hdiff : ∀ i, HasWeightedDerivs lam (ε * lam) (H₁ i - H₂ i)) (i : X) :
    HasWeightedDerivs lam (ε * lam)
      (CyclicCarries.formalInverse H₁ i - CyclicCarries.formalInverse H₂ i) := by
  have h_approx (n : ℕ) (j : X) :
      HasWeightedDerivs lam lam (formalInverseApprox H₁ n j) ∧
      HasWeightedDerivs lam lam (formalInverseApprox H₂ n j) ∧
      HasWeightedDerivs lam (ε * lam)
        (formalInverseApprox H₁ n j - formalInverseApprox H₂ n j) := by
    induction n generalizing j with
    | zero =>
      refine ⟨HasWeightedDerivs.X hlam.le j, HasWeightedDerivs.X hlam.le j, ?_⟩
      simpa only [formalInverseApprox, sub_self] using
        HasWeightedDerivs.zero (mul_nonneg hε hlam.le)
    | succ n ih =>
      have ha₁ : HasWeightedDerivs lam lam (formalInverseApprox H₁ (n + 1) j) :=
        (HasWeightedDerivs.X hlam.le j).sub hlam.le
          ((hH₁ j).subst hlam hlam.le (constantCoeff_formalInverseApprox hH₁_deg n) fun k ↦ (ih k).1)
      have ha₂ : HasWeightedDerivs lam lam (formalInverseApprox H₂ (n + 1) j) :=
        (HasWeightedDerivs.X hlam.le j).sub hlam.le
          ((hH₂ j).subst hlam hlam.le (constantCoeff_formalInverseApprox hH₂_deg n) fun k ↦ (ih k).2.1)
      refine ⟨ha₁, ha₂, ?_⟩
      have hsub : formalInverseApprox H₁ (n + 1) j - formalInverseApprox H₂ (n + 1) j =
          -((H₁ j).subst (formalInverseApprox H₁ n) - (H₁ j).subst (formalInverseApprox H₂ n)) -
          (H₁ j - H₂ j).subst (formalInverseApprox H₂ n) := by
        have h_lin : (H₁ j - H₂ j).subst (formalInverseApprox H₂ n) =
            (H₁ j).subst (formalInverseApprox H₂ n) - (H₂ j).subst (formalInverseApprox H₂ n) :=
          MvPowerSeries.subst_sub
            (hasSubst_of_constantCoeff_zero (constantCoeff_formalInverseApprox hH₂_deg n))
            (H₁ j) (H₂ j)
        rw [formalInverseApprox, formalInverseApprox, h_lin]
        ring
      rw [hsub]
      refine ((hH₁ j).subst_sub hlam hε
        (constantCoeff_formalInverseApprox hH₁_deg n)
        (constantCoeff_formalInverseApprox hH₂_deg n)
        (fun k ↦ (ih k).1) (fun k ↦ (ih k).2.1) (fun k ↦ (ih k).2.2)).neg.sub hlam.le ?_
      exact (hdiff j).subst hlam (mul_nonneg hε hlam.le)
        (constantCoeff_formalInverseApprox hH₂_deg n) (fun k ↦ (ih k).2.1)
  intro α
  rw [map_sub, coeff_formalInverse_eq_approx hH₁_deg (n := α.degree) (by omega) i,
    coeff_formalInverse_eq_approx hH₂_deg (n := α.degree) (by omega) i, ← map_sub]
  exact (h_approx α.degree i).2.2 α

/-- Any `p`-power monomial `a • X j ^ (p ^ k)` (`k ≥ 1`) satisfies `HasWeightedDerivs` at
`lam = p ^ (1 / (p - 1))` with constant `‖a‖ * lam`. -/
lemma HasWeightedDerivs.pPower_monomial {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℕ} [hp : Fact p.Prime] (a : ℂ_[p]) (j : X) {k : ℕ} :
    let lam : ℝ := (p : ℝ) ^ (1 / ((p : ℝ) - 1))
    HasWeightedDerivs lam (‖a‖ * lam) (a • (MvPowerSeries.X j : MvPowerSeries X ℂ_[p]) ^ (p ^ k)) := by
  intro lam α
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := mod_cast hp.out.one_lt; linarith
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hp_pos _
  rw [X_pow_eq_monomial_single, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial]
  split_ifs with hα
  · subst hα
    have hprod : (∏ x : X, ((Finsupp.single j (p ^ k)) x)!) = (p ^ k)! := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro x _ hne; simp [Finsupp.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h_dig : (p.digits (p ^ k)).sum = 1 := by
      clear hprod
      induction k with
      | zero => rw [pow_zero, Nat.digits_of_lt p 1 (by omega) hp.out.one_lt]; simp
      | succ k ih =>
        rw [pow_succ, mul_comm, Nat.digits_base_mul hp.out.one_lt (pow_pos hp.out.pos k),
          List.sum_cons, zero_add, ih]
    have h_leg : (p - 1) * padicValNat p (p ^ k)! = p ^ k - 1 := by
      have := hp.out.sub_one_mul_multiplicity_factorial (n := p ^ k)
      rw [← Nat.padicValNat_def, h_dig] at this
      exact this
    have h_val_real : (padicValNat p (p ^ k)! : ℝ) = ((p ^ k : ℝ) - 1) / ((p : ℝ) - 1) := by
      have h1 : ((p : ℝ) - 1) * (padicValNat p (p ^ k)! : ℝ) = (p ^ k : ℝ) - 1 := by
        have h2 : ((p - 1 : ℕ) : ℝ) * (padicValNat p (p ^ k)! : ℝ) = ((p ^ k - 1 : ℕ) : ℝ) := by
          exact_mod_cast h_leg
        rw [Nat.cast_pred hp.out.pos, Nat.cast_sub (Nat.one_le_pow k p hp.out.pos)] at h2
        simpa using h2
      field_simp [hp1_pos.ne']
      linarith
    have h_fact_norm : ‖((p ^ k)! : ℂ_[p])‖ = (p : ℝ) ^ (-(((p ^ k : ℝ) - 1) / ((p : ℝ) - 1))) := by
      rw [norm_natCast_eq_inv_pow_padicValNat (factorial_ne_zero _), ← h_val_real,
        Real.rpow_neg hp_pos.le, Real.rpow_natCast, inv_pow]
    have hdeg : (Finsupp.single j (p ^ k)).degree = p ^ k := by simp
    have h_pow_lam : lam ^ (p ^ k) = (p : ℝ) ^ ((p ^ k : ℝ) / ((p : ℝ) - 1)) := by
      dsimp only [lam]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      congr 1; push_cast; ring
    rw [hprod, hdeg, mul_one, mul_comm _ a, norm_mul, mul_assoc, h_fact_norm, h_pow_lam,
      ← Real.rpow_add hp_pos]
    have hexp : -(((p ^ k : ℝ) - 1) / ((p : ℝ) - 1)) + (p ^ k : ℝ) / ((p : ℝ) - 1) =
        1 / ((p : ℝ) - 1) := by
      field_simp [hp1_pos.ne']; ring
    rw [hexp]
  · simp [mul_nonneg (norm_nonneg a) hlam_pos.le]

/-- **Perturbed cyclic-chart exact norm** (`sharpness-cyclic-carries.md` eqs. (19)–(21) +
perturbation stability): for `H_i = u_i Y_{i-1}^{p^{g_i}} + Δ_i` with `‖u_i‖ = 1` and
`HasWeightedDerivs lam (ε * lam) (Δ_i)` (`ε < 1`), the formal inverse `F = formalInverse H`
attains the exact universal divided-power bound at `r = carryRem (p ^ g) N` for every `N ≠ 0`. -/
theorem norm_coeff_prod_pow_formalInverse_perturbed {c : ℕ} [NeZero c] {p : ℕ} [hp : Fact p.Prime]
    {g : ZMod c → ℕ} (hg : ∀ i, 1 ≤ g i) {u : ZMod c → ℂ_[p]} (hu : ∀ i, ‖u i‖ = 1)
    {Δ : ZMod c → MvPowerSeries (ZMod c) ℂ_[p]}
    (hΔ_deg : ∀ i (α : ZMod c →₀ ℕ), α.degree ≤ 1 → coeff α (Δ i) = 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hΔ : ∀ i, HasWeightedDerivs ((p : ℝ) ^ (1 / ((p : ℝ) - 1)))
      (ε * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) (Δ i))
    (N : ZMod c →₀ ℕ) (hN : ∃ i, 0 < N i) :
    let q (i : ZMod c) : ℕ := p ^ g i
    let H (i : ZMod c) : MvPowerSeries (ZMod c) ℂ_[p] :=
      u i • (MvPowerSeries.X (i - 1)) ^ (q i) + Δ i
    let r (i : ZMod c) : ℕ := carryRem q N i
    ‖coeff N (∏ i : ZMod c, (formalInverse H i) ^ (r i))‖ =
      (p : ℝ) ^ (-((∑ i : ZMod c, ((p.digits (N i)).sum : ℝ) -
        ∑ i : ZMod c, ((p.digits (r i)).sum : ℝ)) / ((p : ℝ) - 1))) := by
  intro q H r
  let lam : ℝ := (p : ℝ) ^ (1 / ((p : ℝ) - 1))
  let H₁ (i : ZMod c) : MvPowerSeries (ZMod c) ℂ_[p] :=
    u i • (MvPowerSeries.X (i - 1)) ^ (q i)
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := mod_cast hp.out.one_lt; linarith
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hp_pos _
  have hq (i : ZMod c) : 2 ≤ q i :=
    hp.out.two_le.trans (Nat.le_self_pow (by linarith [hg i]) p)
  have hH₁_deg : ∀ i (α : ZMod c →₀ ℕ), α.degree ≤ 1 → coeff α (H₁ i) = 0 := by
    intro i α hα
    simp only [H₁, X_pow_eq_monomial_single, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial]
    split_ifs with heq
    · subst heq
      have hdeg : (Finsupp.single (i - 1) (q i)).degree = q i := by simp
      have := hq i; omega
    · rw [mul_zero]
  have hH_deg : ∀ i (α : ZMod c →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0 := fun i α hα ↦ by
    rw [show H i = H₁ i + Δ i from rfl, map_add, hH₁_deg i α hα, hΔ_deg i α hα, add_zero]
  have hH₁_wd (i : ZMod c) : HasWeightedDerivs lam lam (H₁ i) := by
    simpa only [hu i, one_mul] using HasWeightedDerivs.pPower_monomial (p := p) (u i) (i - 1) (k := g i)
  have hH_wd (i : ZMod c) : HasWeightedDerivs lam lam (H i) :=
    (hH₁_wd i).add hlam_pos.le ((hΔ i).mono (by nlinarith [hlam_pos]))
  have hdiff_wd (i : ZMod c) : HasWeightedDerivs lam (ε * lam) (H i - H₁ i) := by
    simpa [H, H₁, lam] using hΔ i
  -- Exact norm of the unperturbed critical inverse `formalInverse H₁`.
  have h_crit_norm :
      ‖coeff N (∏ i : ZMod c, (formalInverse H₁ i) ^ (r i))‖ =
        (p : ℝ) ^ (-((∑ i : ZMod c, ((p.digits (N i)).sum : ℝ) -
          ∑ i : ZMod c, ((p.digits (r i)).sum : ℝ)) / ((p : ℝ) - 1))) := by
    let rF : ZMod c →₀ ℕ := Finsupp.equivFunOnFinite.symm r
    have hrF (i : ZMod c) : rF i = r i := rfl
    have hcoeff := coeff_prod_pow_formalInverse_critCyclicMap hq u rF N (k := carryVec q N)
      (fun i ↦ by simpa [rF, r] using add_carryVec_eq N hq i)
    simp only [hrF] at hcoeff
    rw [hcoeff, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod,
      Finset.prod_eq_one (fun i _ ↦ by rw [norm_pow, hu i, one_pow]), one_mul]
    have h_ab := norm_carryA_sub_mul_carryB (p := p) hg hN
    have h_eq_ab :
        (((∏ i : ZMod c, (N i + carryVec q N i).choose (carryVec q N i) : ℕ) : ℂ_[p]) -
          ((∏ i : ZMod c, q i : ℕ) : ℂ_[p]) *
            if ∀ i : ZMod c, 0 < carryVec q N i then
              ((∏ i : ZMod c, (N i + carryVec q N i - 1).choose (carryVec q N i - 1) : ℕ) : ℂ_[p])
            else 0) =
        ((carryA q N : ℤ) - (((∏ i : ZMod c, q i) * carryB q N : ℕ) : ℤ) : ℂ_[p]) := by
      unfold carryA carryB
      split_ifs <;> push_cast <;> ring
    rw [h_eq_ab]
    change ‖((carryA (fun i ↦ p ^ g i) N : ℤ) -
        (((∏ i : ZMod c, p ^ g i) * carryB (fun i ↦ p ^ g i) N : ℕ) : ℤ) : ℂ_[p])‖ = _
    rw [h_ab]
    congr 1
    have hval := padicValNat_carryA_eq (p := p) (N := N) hg
    have hval_r : ((p : ℝ) - 1) * (padicValNat p (carryA (fun i ↦ p ^ g i) N) : ℝ) +
        ∑ i : ZMod c, ((p.digits (r i)).sum : ℝ) = ∑ i : ZMod c, ((p.digits (N i)).sum : ℝ) := by
      have h1 : ((p - 1 : ℕ) : ℝ) * (padicValNat p (carryA (fun i ↦ p ^ g i) N) : ℝ) +
          ∑ i : ZMod c, ((p.digits (r i)).sum : ℝ) =
          ∑ i : ZMod c, ((p.digits (N i)).sum : ℝ) := by
        exact_mod_cast hval
      rwa [Nat.cast_pred hp.out.pos] at h1
    field_simp [hp1_pos.ne']
    linarith
  -- Strictly smaller norm of the perturbation difference.
  have h_diff_lt :
      ‖coeff N (∏ i : ZMod c, (formalInverse H i) ^ (r i)) -
        coeff N (∏ i : ZMod c, (formalInverse H₁ i) ^ (r i))‖ <
      ‖coeff N (∏ i : ZMod c, (formalInverse H₁ i) ^ (r i))‖ := by
    have h_bound := HasWeightedDerivs.finset_prod_pow_sub hlam_pos hε0 Finset.univ
      (formalInverse H) (formalInverse H₁) r
      (fun i _ ↦ constantCoeff_formalInverse hH_deg i)
      (fun i _ ↦ constantCoeff_formalInverse hH₁_deg i)
      (fun i _ ↦ HasWeightedDerivs.formalInverse hlam_pos hH_deg hH_wd i)
      (fun i _ ↦ HasWeightedDerivs.formalInverse hlam_pos hH₁_deg hH₁_wd i)
      (fun i _ ↦ HasWeightedDerivs.formalInverse_sub hlam_pos hε0 hH_deg hH₁_deg
        hH_wd hH₁_wd hdiff_wd i) N
    have h_leg_norm (n : ℕ) :
        ‖(n ! : ℂ_[p])‖ * lam ^ n = (p : ℝ) ^ (((p.digits n).sum : ℝ) / ((p : ℝ) - 1)) := by
      have hL : (p - 1) * padicValNat p n ! + (p.digits n).sum = n := by
        rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial,
          Nat.sub_add_cancel (digit_sum_le p n)]
      have hLr : ((p : ℝ) - 1) * (padicValNat p n ! : ℝ) + ((p.digits n).sum : ℝ) = (n : ℝ) := by
        have : ((p - 1 : ℕ) : ℝ) * (padicValNat p n ! : ℝ) + ((p.digits n).sum : ℝ) = (n : ℝ) := by
          exact_mod_cast hL
        rwa [Nat.cast_pred hp.out.pos] at this
      rw [norm_natCast_eq_inv_pow_padicValNat (factorial_ne_zero n),
        show (p : ℝ)⁻¹ ^ padicValNat p n ! = (p : ℝ) ^ (-(padicValNat p n ! : ℝ)) from by
          rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast, inv_pow],
        show lam ^ n = (p : ℝ) ^ ((n : ℝ) / ((p : ℝ) - 1)) from by
          dsimp only [lam]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
          congr 1; ring,
        ← Real.rpow_add hp_pos]
      congr 1; field_simp [hp1_pos.ne']; linarith
    have h_prod_r : (∏ i : ZMod c, ‖((r i)! : ℂ_[p])‖ * lam ^ r i) =
        (p : ℝ) ^ ((∑ i : ZMod c, ((p.digits (r i)).sum : ℝ)) / ((p : ℝ) - 1)) := by
      simp_rw [h_leg_norm, ← Real.rpow_sum_of_pos hp_pos, ← Finset.sum_div]
    have h_prod_N : ‖((∏ i : ZMod c, (N i)! : ℕ) : ℂ_[p])‖ * lam ^ N.degree =
        (p : ℝ) ^ ((∑ i : ZMod c, ((p.digits (N i)).sum : ℝ)) / ((p : ℝ) - 1)) := by
      rw [Nat.cast_prod, norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      simp_rw [h_leg_norm, ← Real.rpow_sum_of_pos hp_pos, ← Finset.sum_div]
    rw [map_sub, norm_mul, mul_right_comm, h_prod_N, h_prod_r] at h_bound
    have h_pos_N : 0 < (p : ℝ) ^ ((∑ i : ZMod c, ((p.digits (N i)).sum : ℝ)) / ((p : ℝ) - 1)) :=
      Real.rpow_pos_of_pos hp_pos _
    have h_le : ‖coeff N (∏ i : ZMod c, (formalInverse H i) ^ (r i)) -
        coeff N (∏ i : ZMod c, (formalInverse H₁ i) ^ (r i))‖ ≤
        ε * ‖coeff N (∏ i : ZMod c, (formalInverse H₁ i) ^ (r i))‖ := by
      rw [h_crit_norm]
      rw [← le_div_iff₀' h_pos_N, mul_div_assoc, ← Real.rpow_sub hp_pos] at h_bound
      convert h_bound using 3
      ring
    have h_pos_crit : 0 < ‖coeff N (∏ i : ZMod c, (formalInverse H₁ i) ^ (r i))‖ := by
      rw [h_crit_norm]; exact Real.rpow_pos_of_pos hp_pos _
    exact h_le.trans_lt (by nlinarith)
  have h_add : coeff N (∏ i : ZMod c, (formalInverse H i) ^ (r i)) =
      (coeff N (∏ i : ZMod c, (formalInverse H i) ^ (r i)) -
        coeff N (∏ i : ZMod c, (formalInverse H₁ i) ^ (r i))) +
      coeff N (∏ i : ZMod c, (formalInverse H₁ i) ^ (r i)) := by ring
  rw [h_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_diff_lt.ne,
    max_eq_right h_diff_lt.le, h_crit_norm]

/-- Same-row linear substitution `Z_i = ∑_{rowOf τ = i} c_i • W_τ` multiplies the coefficient at `m`
by the multinomial factor `(∏_i N_i! / ∏_τ m_τ!) * ∏_i c_i ^ N_i`, where
`N i = ∑_{rowOf τ = i} m τ`. -/
lemma prod_factorial_mul_coeff_subst_rowSum {Φ X R : Type*} [Fintype Φ] [DecidableEq Φ]
    [Fintype X] [DecidableEq X] [CommRing R] (rowOf : Φ → X) (c : X → R)
    (G : MvPowerSeries X R) (m : Φ →₀ ℕ) :
    let N : X →₀ ℕ := m.mapDomain rowOf
    let rowSubst (i : X) : MvPowerSeries Φ R :=
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ rowOf τ = i), c i • MvPowerSeries.X τ
    ((∏ τ : Φ, (m τ)! : ℕ) : R) * coeff m (G.subst rowSubst) =
      ((∏ i : X, (N i)! : ℕ) : R) * (∏ i : X, c i ^ (N i)) * coeff N G := by
  intro N rowSubst
  have hrow0 (i : X) : constantCoeff (rowSubst i) = 0 := by
    simp [rowSubst]
  have h_coeff_mul_X (f : Φ →₀ ℕ) (g : MvPowerSeries Φ R) (τ : Φ) :
      coeff f (g * MvPowerSeries.X τ) =
        if 0 < f τ then coeff (f - Finsupp.single τ 1) g else 0 := by
    rw [MvPowerSeries.X, MvPowerSeries.coeff_mul]
    split_ifs with hfτ
    · have hmem : (f - Finsupp.single τ 1, Finsupp.single τ 1) ∈ antidiagonal f := by
        rw [HasAntidiagonal.mem_antidiagonal]
        ext x
        by_cases hx : x = τ
        · subst hx; simp [Nat.sub_add_cancel hfτ]
        · simp [hx]
      rw [Finset.sum_eq_single_of_mem _ hmem]
      · simp
      · intro x _ hne
        by_cases hx2 : x.2 = Finsupp.single τ 1
        · exfalso
          apply hne
          have hsum := HasAntidiagonal.mem_antidiagonal.1 ‹x ∈ antidiagonal f›
          ext y
          · have hy := congrArg (fun u : Φ →₀ ℕ ↦ u y) hsum
            simp only [Finsupp.add_apply, hx2] at hy
            simp only [Finsupp.tsub_apply]; omega
          · exact congrArg (fun u : Φ →₀ ℕ ↦ u y) hx2
        · simp [MvPowerSeries.coeff_monomial, hx2]
    · refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : x.2 ≠ Finsupp.single τ 1 := by
        intro hx2
        have hsum := congrArg (fun u : Φ →₀ ℕ ↦ u τ) (HasAntidiagonal.mem_antidiagonal.1 hx)
        simp only [Finsupp.add_apply, hx2, Finsupp.single_eq_same] at hsum
        omega
      simp [MvPowerSeries.coeff_monomial, hne]
  -- Multinomial expansion of `(∑_{rowOf τ = i} c i • X τ) ^ k`.
  have h_pow_row (i : X) (k : ℕ) (m' : Φ →₀ ℕ) :
      ((∏ τ ∈ Finset.univ.filter (fun τ ↦ rowOf τ = i), (m' τ)! : ℕ) : R) *
        coeff m' ((rowSubst i) ^ k) =
        if (∀ τ, rowOf τ ≠ i → m' τ = 0) ∧
            ∑ τ ∈ Finset.univ.filter (fun τ ↦ rowOf τ = i), m' τ = k then
          ((k ! : ℕ) : R) * c i ^ k
        else 0 := by
    let S : Finset Φ := Finset.univ.filter (fun τ ↦ rowOf τ = i)
    have h_rs : rowSubst i = MvPowerSeries.C (c i) * ∑ τ ∈ S, MvPowerSeries.X τ := by
      simp [rowSubst, S, Finset.mul_sum, MvPowerSeries.smul_eq_C_mul]
    rw [h_rs, mul_pow, ← map_pow, MvPowerSeries.coeff_C_mul]
    have h_mult (t : Finset Φ) (n : ℕ) (f : Φ →₀ ℕ) :
        ((∏ τ ∈ t, (f τ)! : ℕ) : R) * coeff f ((∑ τ ∈ t, MvPowerSeries.X τ) ^ n) =
          if (∀ τ, τ ∉ t → f τ = 0) ∧ ∑ τ ∈ t, f τ = n then ((n ! : ℕ) : R) else 0 := by
      induction n generalizing f with
      | zero =>
        rw [pow_zero, MvPowerSeries.coeff_one]
        split_ifs with hf0 hcond hcond
        · subst hf0; simp
        · exfalso; subst hf0; exact hcond ⟨fun _ _ ↦ rfl, by simp⟩
        · exfalso
          apply hf0
          ext τ
          by_cases hτ : τ ∈ t
          · exact Nat.eq_zero_of_le_zero
              ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hτ).trans hcond.2.le)
          · exact hcond.1 τ hτ
        · simp
      | succ n ih =>
        rw [pow_succ, Finset.mul_sum, map_sum, Finset.mul_sum]
        have h_term (τ : Φ) (hτ : τ ∈ t) :
            ((∏ x ∈ t, (f x)! : ℕ) : R) *
              coeff f ((∑ x ∈ t, MvPowerSeries.X x) ^ n * MvPowerSeries.X τ) =
              if (∀ x, x ∉ t → f x = 0) ∧ ∑ x ∈ t, f x = n + 1 then
                ((f τ : ℕ) : R) * ((n ! : ℕ) : R)
              else 0 := by
          by_cases hfτ : f τ = 0
          · have hc0 : coeff f ((∑ x ∈ t, (MvPowerSeries.X x : MvPowerSeries Φ R)) ^ n *
                MvPowerSeries.X τ) = 0 := by
              rw [h_coeff_mul_X]
              simp [hfτ]
            rw [hc0, mul_zero]
            split_ifs <;> simp [hfτ]
          · have hfτ_pos : 0 < f τ := Nat.pos_of_ne_zero hfτ
            let f' : Φ →₀ ℕ := f - Finsupp.single τ 1
            have hf_eq : f = f' + Finsupp.single τ 1 := by
              ext x
              by_cases hx : x = τ
              · subst hx; simp [f', Nat.sub_add_cancel hfτ_pos]
              · simp [f', hx]
            have hcoeffX : coeff f ((∑ x ∈ t, (MvPowerSeries.X x : MvPowerSeries Φ R)) ^ n *
                MvPowerSeries.X τ) =
                coeff f' ((∑ x ∈ t, (MvPowerSeries.X x : MvPowerSeries Φ R)) ^ n) := by
              rw [h_coeff_mul_X, ite_eq_left hfτ_pos]
            have hfact : (∏ x ∈ t, (f x)!) = f τ * ∏ x ∈ t, (f' x)! := by
              rw [← Finset.mul_prod_erase t _ hτ, ← Finset.mul_prod_erase t (fun x ↦ (f' x)!) hτ,
                ← mul_assoc]
              congr 1
              · rw [hf_eq, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
              · refine Finset.prod_congr rfl fun x hx ↦ ?_
                have hne : x ≠ τ := (Finset.mem_erase.1 hx).1
                simp [f', Finsupp.single_eq_of_ne hne]
            have hcond_iff :
                ((∀ x, x ∉ t → f' x = 0) ∧ ∑ x ∈ t, f' x = n) ↔
                  ((∀ x, x ∉ t → f x = 0) ∧ ∑ x ∈ t, f x = n + 1) := by
              have hsum : ∑ x ∈ t, f x = (∑ x ∈ t, f' x) + 1 := by
                rw [hf_eq]
                simp only [Finsupp.add_apply, Finset.sum_add_distrib]
                congr 1
                rw [Finset.sum_eq_single τ (fun x _ hne ↦ Finsupp.single_eq_of_ne hne)
                  (fun h ↦ absurd hτ h), Finsupp.single_eq_same]
              have hout : (∀ x, x ∉ t → f' x = 0) ↔ (∀ x, x ∉ t → f x = 0) := by
                refine forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_
                have hne : x ≠ τ := fun h ↦ hx (h ▸ hτ)
                simp [f', Finsupp.single_eq_of_ne hne]
              rw [hout, hsum]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
            rw [hcoeffX, hfact, Nat.cast_mul, mul_assoc, ih f']
            by_cases hc : (∀ x, x ∉ t → f x = 0) ∧ ∑ x ∈ t, f x = n + 1
            · rw [ite_eq_left (hcond_iff.2 hc), ite_eq_left hc]
            · rw [ite_eq_right (mt hcond_iff.1 hc), ite_eq_right hc, mul_zero]
        rw [Finset.sum_congr rfl h_term]
        split_ifs with hcond
        · rw [← Finset.sum_mul, ← Nat.cast_sum, hcond.2, Nat.factorial_succ, Nat.cast_mul]
        · simp
    have hcond_eq :
        ((∀ τ, τ ∉ S → m' τ = 0) ∧ ∑ τ ∈ S, m' τ = k) ↔
          ((∀ τ, rowOf τ ≠ i → m' τ = 0) ∧ ∑ τ ∈ S, m' τ = k) := by
      simp [S]
    rw [mul_left_comm _ (c i ^ k), h_mult S k m']
    by_cases hc : (∀ τ, rowOf τ ≠ i → m' τ = 0) ∧ ∑ τ ∈ S, m' τ = k
    · rw [ite_eq_left (hcond_eq.2 hc), ite_eq_left hc, mul_comm]
    · rw [ite_eq_right (mt hcond_eq.1 hc), ite_eq_right hc, mul_zero]
  -- Truncate `G` to degree `≤ m.degree` and evaluate each monomial `∏_i (rowSubst i)^{e i}`.
  have h_trunc : coeff m (G.subst rowSubst) =
      ∑ e ∈ (finite_of_degree_lt (m.degree + 1)).toFinset,
        coeff e G * coeff m (∏ i : X, (rowSubst i) ^ (e i)) := by
    have h1 (F : MvPowerSeries Φ R) :
        (truncTotal (m.degree + 1) F).coeff m = coeff m F := by
      simp [truncTotal, truncFinset]
    rw [← h1 (G.subst rowSubst), truncTotal_subst_eq_truncTotal_truncTotal_subst hrow0, h1]
    simp [truncTotal, truncFinset, MvPowerSeries.subst_coe, MvPolynomial.aeval_monomial,
      ← Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have h_fsum_Φ (s : Finset X) (g : X → Φ →₀ ℕ) (τ : Φ) :
      (∑ i ∈ s, g i) τ = ∑ i ∈ s, g i τ :=
    map_sum (Finsupp.applyAddHom (M := ℕ) τ) g s
  have h_fsum_X (s : Finset Φ) (g : Φ → X →₀ ℕ) (i : X) :
      (∑ τ ∈ s, g τ) i = ∑ τ ∈ s, g τ i :=
    map_sum (Finsupp.applyAddHom (M := ℕ) i) g s
  have h_monom (e : X →₀ ℕ) :
      ((∏ τ : Φ, (m τ)! : ℕ) : R) * coeff m (∏ i : X, (rowSubst i) ^ (e i)) =
        if e = N then ((∏ i : X, (N i)! : ℕ) : R) * ∏ i : X, c i ^ (N i) else 0 := by
    let mPart (i : X) : Φ →₀ ℕ := m.filter (fun τ ↦ rowOf τ = i)
    have h_m_eq : ∑ i : X, mPart i = m := by
      ext τ
      rw [h_fsum_Φ, Finset.sum_eq_single (rowOf τ)]
      · simp [mPart]
      · intro i _ hne; simp [mPart, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h_fact_split : (∏ τ : Φ, (m τ)!) =
        ∏ i : X, ∏ τ ∈ Finset.univ.filter (fun τ ↦ rowOf τ = i), (mPart i τ)! := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := rowOf) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun τ hτ ↦ ?_
      simp [mPart, (Finset.mem_filter.1 hτ).2]
    let d₀ : X →₀ (Φ →₀ ℕ) := Finsupp.equivFunOnFinite.symm mPart
    have hd₀ : d₀ ∈ finsuppAntidiag Finset.univ m := by
      rw [mem_finsuppAntidiag]
      exact ⟨by simpa [d₀] using h_m_eq, fun _ _ ↦ Finset.mem_univ _⟩
    rw [MvPowerSeries.coeff_prod, Finset.mul_sum, Finset.sum_eq_single_of_mem d₀ hd₀]
    · simp only [d₀, Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [h_fact_split, Nat.cast_prod, ← Finset.prod_mul_distrib]
      have h_fac (i : X) :
          ((∏ τ ∈ Finset.univ.filter (fun τ ↦ rowOf τ = i), (mPart i τ)! : ℕ) : R) *
            coeff (mPart i) ((rowSubst i) ^ (e i)) =
            if e i = N i then (((N i)! : ℕ) : R) * c i ^ (N i) else 0 := by
        rw [h_pow_row i (e i) (mPart i)]
        have hout : ∀ τ, rowOf τ ≠ i → mPart i τ = 0 := fun τ hne ↦ by simp [mPart, hne]
        have hsum_eq : ∑ τ ∈ Finset.univ.filter (fun τ ↦ rowOf τ = i), mPart i τ = N i := by
          rw [show N i = (m.mapDomain rowOf) i from rfl, Finsupp.mapDomain,
            Finsupp.sum_fintype _ _ (fun _ ↦ by simp), h_fsum_X, Finset.sum_filter]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          by_cases h : rowOf τ = i <;> simp [mPart, h]
        by_cases h : e i = N i
        · rw [ite_eq_left ⟨hout, hsum_eq.trans h.symm⟩, ite_eq_left h, h]
        · rw [ite_eq_right (fun hc ↦ h (hsum_eq.symm.trans hc.2).symm), ite_eq_right h]
      simp_rw [h_fac]
      by_cases he : e = N
      · subst he
        simp [Finset.prod_mul_distrib, Nat.cast_prod]
      · obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.1 he
        rw [ite_eq_right he]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    · intro d hd hne
      -- If `d ≠ d₀`, some `i` has `d i` supported outside `rowOf⁻¹(i)`, killing `coeff (d i)`.
      have h_exists : ∃ i : X, ∃ τ, rowOf τ ≠ i ∧ d i τ ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply hne
        ext i τ
        simp only [d₀, Finsupp.equivFunOnFinite_symm_apply_apply, mPart, Finsupp.filter_apply]
        by_cases hτ : rowOf τ = i
        · rw [ite_eq_left hτ]
          have hsum := congrArg (fun f : Φ →₀ ℕ ↦ f τ) (mem_finsuppAntidiag.1 hd).1
          rw [h_fsum_Φ] at hsum
          rw [← hsum, Finset.sum_eq_single i]
          · intro j _ hji; exact h_all j τ (hτ.symm ▸ hji.symm)
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [ite_eq_right hτ]
          exact h_all i τ hτ
      obtain ⟨i₀, τ₀, hτ₀, hdτ₀⟩ := h_exists
      have h0 : coeff (d i₀) ((rowSubst i₀) ^ (e i₀)) = 0 := by
        -- Every monomial in `rowSubst i₀` only involves variables with `rowOf τ = i₀`.
        have h_pow_zero (n : ℕ) (f : Φ →₀ ℕ) (hf : ∃ τ, rowOf τ ≠ i₀ ∧ f τ ≠ 0) :
            coeff f ((rowSubst i₀) ^ n) = 0 := by
          induction n generalizing f with
          | zero =>
            rw [pow_zero, MvPowerSeries.coeff_one]
            obtain ⟨τ, _, hτ⟩ := hf
            rw [ite_eq_right (fun h0 ↦ hτ (by simp [h0]))]
          | succ n ih =>
            rw [pow_succ, show rowSubst i₀ = ∑ τ ∈ Finset.univ.filter (fun τ ↦ rowOf τ = i₀),
              c i₀ • MvPowerSeries.X τ from rfl, Finset.mul_sum, map_sum]
            refine Finset.sum_eq_zero fun τ hτ ↦ ?_
            rw [mul_smul_comm, MvPowerSeries.coeff_smul, h_coeff_mul_X]
            by_cases hfτ : f τ = 0
            · rw [ite_eq_right (by omega), mul_zero]
            · obtain ⟨τ₁, hτ₁, hfτ₁⟩ := hf
              have hτ_eq : rowOf τ = i₀ := (Finset.mem_filter.1 hτ).2
              have hne1 : τ₁ ≠ τ := fun heq ↦ hτ₁ (heq ▸ hτ_eq)
              rw [ite_eq_left (Nat.pos_of_ne_zero hfτ),
                ih (f - Finsupp.single τ 1)
                  ⟨τ₁, hτ₁, by simpa [Finsupp.single_eq_of_ne hne1] using hfτ₁⟩, mul_zero]
        exact h_pow_zero (e i₀) (d i₀) ⟨τ₀, hτ₀, hdτ₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, mul_zero]
  have hN_deg : N.degree = m.degree := by
    simp only [N, Finsupp.degree_eq_sum]
    have hmap (i : X) : (m.mapDomain rowOf) i =
        ∑ τ : Φ, if rowOf τ = i then m τ else 0 := by
      rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), h_fsum_X]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      by_cases h : rowOf τ = i <;> simp [h]
    simp_rw [hmap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp
  rw [h_trunc, Finset.mul_sum]
  have h_rew : ∑ e ∈ (finite_of_degree_lt (m.degree + 1)).toFinset,
      ((∏ τ : Φ, (m τ)! : ℕ) : R) * (coeff e G * coeff m (∏ i : X, (rowSubst i) ^ e i)) =
      ∑ e ∈ (finite_of_degree_lt (m.degree + 1)).toFinset,
        coeff e G * (((∏ τ : Φ, (m τ)! : ℕ) : R) * coeff m (∏ i : X, (rowSubst i) ^ e i)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h_rew]
  simp_rw [h_monom]
  rw [Finset.sum_eq_single N]
  · simp [mul_comm, mul_assoc]
  · intro e _ hne; simp [hne]
  · intro hnot
    exfalso
    exact hnot (Set.Finite.mem_toFinset _ |>.2 (by simp [hN_deg]))

/-- **Exact rescaled derivative norm on a perturbed cyclic Cartier chart**
(`sharpness-cyclic-carries.md` eqs. (22)–(24)): substituting `Z_i = ∑_{rowOf τ = i} a_i⁻¹ W_τ`
(`‖a_i‖ = p ^ (-ρ_i)`) into `∏_i (a_i * F_i(Z))^{r_i}` (`r = carryRem (p ^ g) N`) gives exact
derivative norm `p ^ (-(∑ N_i (1/(p-1) - ρ_i) + ∑ r_i ρ_i - (∑ s_p(r_i))/(p-1)))`. -/
theorem norm_deriv_prod_pow_formalInverse_perturbed_eq {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {c : ℕ} [NeZero c] {p : ℕ} [hp : Fact p.Prime] (rowOf : Φ → ZMod c)
    {g : ZMod c → ℕ} (hg : ∀ i, 1 ≤ g i) {u : ZMod c → ℂ_[p]} (hu : ∀ i, ‖u i‖ = 1)
    {Δ : ZMod c → MvPowerSeries (ZMod c) ℂ_[p]}
    (hΔ_deg : ∀ i (α : ZMod c →₀ ℕ), α.degree ≤ 1 → coeff α (Δ i) = 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hΔ : ∀ i, HasWeightedDerivs ((p : ℝ) ^ (1 / ((p : ℝ) - 1)))
      (ε * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) (Δ i))
    {a : ZMod c → ℂ_[p]} {ρ : ZMod c → ℝ}
    (ha : ∀ i, ‖a i‖ = (p : ℝ) ^ (-ρ i))
    (m : Φ →₀ ℕ) (hm : ∃ i : ZMod c, 0 < m.mapDomain rowOf i) :
    let q (i : ZMod c) : ℕ := p ^ g i
    let H (i : ZMod c) : MvPowerSeries (ZMod c) ℂ_[p] :=
      u i • (MvPowerSeries.X (i - 1)) ^ (q i) + Δ i
    let N : ZMod c →₀ ℕ := m.mapDomain rowOf
    let r (i : ZMod c) : ℕ := carryRem q N i
    let rowSubst (i : ZMod c) : MvPowerSeries Φ ℂ_[p] :=
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ rowOf τ = i), (a i)⁻¹ • MvPowerSeries.X τ
    ‖((∏ τ : Φ, (m τ)! : ℕ) : ℂ_[p]) *
        coeff m (∏ i : ZMod c, (a i • (formalInverse H i).subst rowSubst) ^ (r i))‖ =
      (p : ℝ) ^ (-(∑ i : ZMod c, (N i : ℝ) * (1 / ((p : ℝ) - 1) - ρ i) +
        ∑ i : ZMod c, (r i : ℝ) * ρ i -
        (∑ i : ZMod c, ((p.digits (r i)).sum : ℝ)) / ((p : ℝ) - 1))) := by
  intro q H N r rowSubst
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := mod_cast hp.out.one_lt; linarith
  have hrow0 (i : ZMod c) : constantCoeff (rowSubst i) = 0 := by simp [rowSubst]
  have hrow : HasSubst rowSubst := hasSubst_of_constantCoeff_zero hrow0
  have h_pull : (∏ i : ZMod c, (a i • (formalInverse H i).subst rowSubst) ^ (r i)) =
      (∏ i : ZMod c, a i ^ (r i)) •
        (∏ i : ZMod c, (formalInverse H i) ^ (r i)).subst rowSubst := by
    have h_sub : (∏ i : ZMod c, (formalInverse H i) ^ (r i)).subst rowSubst =
        ∏ i : ZMod c, ((formalInverse H i).subst rowSubst) ^ (r i) := by
      rw [← MvPowerSeries.coe_substAlgHom hrow, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, MvPowerSeries.coe_substAlgHom]
    rw [h_sub]
    simp_rw [smul_pow, MvPowerSeries.smul_eq_C_mul, Finset.prod_mul_distrib]
    rw [← map_prod]
  rw [h_pull, MvPowerSeries.coeff_smul, mul_left_comm,
    prod_factorial_mul_coeff_subst_rowSum rowOf (fun i ↦ (a i)⁻¹) _ m]
  simp only [norm_mul, norm_prod, norm_pow, norm_inv, ha, Nat.cast_prod]
  have h_pert := norm_coeff_prod_pow_formalInverse_perturbed hg hu hΔ_deg hε0 hε1 hΔ N hm
  change ‖coeff N (∏ i : ZMod c, (formalInverse H i) ^ r i)‖ = _ at h_pert
  rw [h_pert]
  have h_a_r : ∏ i : ZMod c, ((p : ℝ) ^ (-ρ i)) ^ r i =
      (p : ℝ) ^ (-∑ i : ZMod c, (r i : ℝ) * ρ i) := by
    simp_rw [← Real.rpow_mul_natCast hp_pos.le]
    rw [← Real.rpow_sum_of_pos hp_pos, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h_a_N : ∏ i : ZMod c, (((p : ℝ) ^ (-ρ i))⁻¹) ^ N i =
      (p : ℝ) ^ (∑ i : ZMod c, (N i : ℝ) * ρ i) := by
    simp_rw [← Real.rpow_neg hp_pos.le, neg_neg, ← Real.rpow_mul_natCast hp_pos.le]
    rw [← Real.rpow_sum_of_pos hp_pos]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h_fact_N : ∏ i : ZMod c, ‖((N i)! : ℂ_[p])‖ =
      (p : ℝ) ^ (-∑ i : ZMod c, (padicValNat p (N i)! : ℝ)) := by
    have h1 (i : ZMod c) : ‖((N i)! : ℂ_[p])‖ = (p : ℝ) ^ (-(padicValNat p (N i)! : ℝ)) := by
      rw [norm_natCast_eq_inv_pow_padicValNat (factorial_ne_zero _),
        Real.rpow_neg hp_pos.le, Real.rpow_natCast, inv_pow]
    simp_rw [h1, ← Real.rpow_sum_of_pos hp_pos, Finset.sum_neg_distrib]
  rw [h_a_r, h_a_N, h_fact_N, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
  congr 1
  have h_leg_sum : ∑ i : ZMod c, (padicValNat p (N i)! : ℝ) +
      (∑ i : ZMod c, ((p.digits (N i)).sum : ℝ)) / ((p : ℝ) - 1) =
      (∑ i : ZMod c, (N i : ℝ)) / ((p : ℝ) - 1) := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL : (p - 1) * padicValNat p (N i)! + (p.digits (N i)).sum = N i := by
      rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial,
        Nat.sub_add_cancel (digit_sum_le p (N i))]
    have hLr : ((p : ℝ) - 1) * (padicValNat p (N i)! : ℝ) + ((p.digits (N i)).sum : ℝ) = (N i : ℝ) := by
      have : ((p - 1 : ℕ) : ℝ) * (padicValNat p (N i)! : ℝ) + ((p.digits (N i)).sum : ℝ) = (N i : ℝ) := by
        exact_mod_cast hL
      rwa [Nat.cast_pred hp.out.pos] at this
    field_simp [hp1_pos.ne']
    linarith
  have h_split : ∑ i : ZMod c, (N i : ℝ) * (1 / ((p : ℝ) - 1) - ρ i) =
      (∑ i : ZMod c, (N i : ℝ)) / ((p : ℝ) - 1) - ∑ i : ZMod c, (N i : ℝ) * ρ i := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [sub_div (∑ i : ZMod c, ((p.digits (N i)).sum : ℝ))
    (∑ i : ZMod c, ((p.digits (r i)).sum : ℝ)) ((p : ℝ) - 1)]

/-- **`erh-31` uniform cyclic-carry lower bound** (`sharpness-cyclic-carries.md` eqs. (24), (26)–(28)):
under the radius recurrence `p ^ g (i + 1) * ρ i = ρ (i + 1) + d (i + 1)` (`0 ≤ ρ i`), the
rescaled derivative norm on any perturbed cyclic chart is at least
`p ^ (-(∑_τ m_τ (1/(p-1) - ρ_{rowOf τ}) + ∑_i d_i))` (independent of `m` and `p ^ c`). -/
theorem norm_deriv_prod_pow_formalInverse_perturbed_ge {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {c : ℕ} [NeZero c] {p : ℕ} [hp : Fact p.Prime] (rowOf : Φ → ZMod c)
    {g : ZMod c → ℕ} (hg : ∀ i, 1 ≤ g i) {u : ZMod c → ℂ_[p]} (hu : ∀ i, ‖u i‖ = 1)
    {Δ : ZMod c → MvPowerSeries (ZMod c) ℂ_[p]}
    (hΔ_deg : ∀ i (α : ZMod c →₀ ℕ), α.degree ≤ 1 → coeff α (Δ i) = 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hΔ : ∀ i, HasWeightedDerivs ((p : ℝ) ^ (1 / ((p : ℝ) - 1)))
      (ε * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) (Δ i))
    {a : ZMod c → ℂ_[p]} {ρ d : ZMod c → ℝ}
    (ha : ∀ i, ‖a i‖ = (p : ℝ) ^ (-ρ i)) (hρ : ∀ i, 0 ≤ ρ i)
    (h_rec : ∀ i, ((p ^ g (i + 1) : ℕ) : ℝ) * ρ i = ρ (i + 1) + d (i + 1))
    (m : Φ →₀ ℕ) (hm : ∃ i : ZMod c, 0 < m.mapDomain rowOf i) :
    let q (i : ZMod c) : ℕ := p ^ g i
    let H (i : ZMod c) : MvPowerSeries (ZMod c) ℂ_[p] :=
      u i • (MvPowerSeries.X (i - 1)) ^ (q i) + Δ i
    let r (i : ZMod c) : ℕ := carryRem q (m.mapDomain rowOf) i
    let rowSubst (i : ZMod c) : MvPowerSeries Φ ℂ_[p] :=
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ rowOf τ = i), (a i)⁻¹ • MvPowerSeries.X τ
    (p : ℝ) ^ (-(∑ τ : Φ, (m τ : ℝ) * (1 / ((p : ℝ) - 1) - ρ (rowOf τ)) +
        ∑ i : ZMod c, d i)) ≤
      ‖((∏ τ : Φ, (m τ)! : ℕ) : ℂ_[p]) *
        coeff m (∏ i : ZMod c, (a i • (formalInverse H i).subst rowSubst) ^ (r i))‖ := by
  intro q H r rowSubst
  rw [norm_deriv_prod_pow_formalInverse_perturbed_eq rowOf hg hu hΔ_deg hε0 hε1 hΔ ha m hm]
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hq (i : ZMod c) : 2 ≤ q i :=
    hp.out.two_le.trans (Nat.le_self_pow (by linarith [hg i]) p)
  have h_rem_le := sum_carryRem_mul_le (N := m.mapDomain rowOf) hq hρ h_rec
  have h_dig_nonneg : 0 ≤ (∑ i : ZMod c, ((p.digits (r i)).sum : ℝ)) / ((p : ℝ) - 1) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by linarith)
  have h_fiber : ∑ τ : Φ, (m τ : ℝ) * (1 / ((p : ℝ) - 1) - ρ (rowOf τ)) =
      ∑ i : ZMod c, ((m.mapDomain rowOf i : ℕ) : ℝ) * (1 / ((p : ℝ) - 1) - ρ i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := rowOf) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_const : ∑ τ ∈ Finset.univ.filter (fun τ ↦ rowOf τ = i),
        (m τ : ℝ) * (1 / ((p : ℝ) - 1) - ρ (rowOf τ)) =
        ∑ τ ∈ Finset.univ.filter (fun τ ↦ rowOf τ = i), (m τ : ℝ) * (1 / ((p : ℝ) - 1) - ρ i) :=
      Finset.sum_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.1 hτ).2]
    rw [h_const, ← Finset.sum_mul]
    congr 1
    have h_fsum (g : Φ → ZMod c →₀ ℕ) : (∑ τ : Φ, g τ) i = ∑ τ : Φ, g τ i :=
      map_sum (Finsupp.applyAddHom (M := ℕ) i) g Finset.univ
    rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
      h_fsum, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases h : rowOf τ = i <;> simp [h]
  rw [h_fiber]
  exact Real.rpow_le_rpow_of_exponent_le hp_gt.le (by linarith)

/-- **Ordinary-run exact unit derivative** (`sharpness-all-primes-analysis.md` §3 eq. (3)):
in the unramified case `d i = 1`, when `N = m.mapDomain rowOf` is nonzero and supported on disjoint
ordinary runs of length `a` with `N i₀ < p ^ a`, the carry witness has derivative norm `= 1`. -/
theorem norm_deriv_prod_pow_formalInverse_ordinary_eq_one {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {c : ℕ} [NeZero c] {p : ℕ} [hp : Fact p.Prime] (rowOf : Φ → ZMod c)
    {g : ZMod c → ℕ} (hg : ∀ i, 1 ≤ g i) {u : ZMod c → ℂ_[p]} (hu : ∀ i, ‖u i‖ = 1)
    {Δ : ZMod c → MvPowerSeries (ZMod c) ℂ_[p]}
    (hΔ_deg : ∀ i (α : ZMod c →₀ ℕ), α.degree ≤ 1 → coeff α (Δ i) = 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hΔ : ∀ i, HasWeightedDerivs ((p : ℝ) ^ (1 / ((p : ℝ) - 1)))
      (ε * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) (Δ i))
    {a : ZMod c → ℂ_[p]} {ρ : ZMod c → ℝ}
    (ha : ∀ i, ‖a i‖ = (p : ℝ) ^ (-ρ i))
    (h_rec : ∀ i, ((p ^ g (i + 1) : ℕ) : ℝ) * ρ i = ρ (i + 1) + 1)
    (S₀ : Finset (ZMod c)) (len : ℕ) (hlen : 1 ≤ len)
    (m : Φ →₀ ℕ) (hm : ∃ i : ZMod c, 0 < m.mapDomain rowOf i)
    (h_supp : ∀ i, i ∉ S₀ → m.mapDomain rowOf i = 0)
    (h_lt : ∀ i₀ ∈ S₀, m.mapDomain rowOf i₀ < p ^ len)
    (h_gap_in : ∀ i₀ ∈ S₀, ∀ j : ℕ, 1 ≤ j → j < len → g (i₀ + j) = 1)
    (h_gap_exit : ∀ i₀ ∈ S₀, 2 ≤ g (i₀ + len))
    (h_disj : ∀ i₁ ∈ S₀, ∀ i₂ ∈ S₀, ∀ j₁ < len, ∀ j₂ < len,
      i₁ + (j₁ : ZMod c) = i₂ + (j₂ : ZMod c) → i₁ = i₂ ∧ j₁ = j₂) :
    let q (i : ZMod c) : ℕ := p ^ g i
    let H (i : ZMod c) : MvPowerSeries (ZMod c) ℂ_[p] :=
      u i • (MvPowerSeries.X (i - 1)) ^ (q i) + Δ i
    let r (i : ZMod c) : ℕ := carryRem q (m.mapDomain rowOf) i
    let rowSubst (i : ZMod c) : MvPowerSeries Φ ℂ_[p] :=
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ rowOf τ = i), (a i)⁻¹ • MvPowerSeries.X τ
    ‖((∏ τ : Φ, (m τ)! : ℕ) : ℂ_[p]) *
        coeff m (∏ i : ZMod c, (a i • (formalInverse H i).subst rowSubst) ^ (r i))‖ = 1 := by
  intro q H r rowSubst
  rw [norm_deriv_prod_pow_formalInverse_perturbed_eq rowOf hg hu hΔ_deg hε0 hε1 hΔ ha m hm]
  obtain ⟨hr, hk⟩ := ordinary_run_carry_spec (p := p) hg S₀ len hlen h_supp h_lt h_gap_in h_gap_exit
    h_disj
  rw [exact_carry_valuation_eq_zero_of_ordinary (p := p) hg h_rec hr hk, neg_zero, Real.rpow_zero]

end DividedPower

end FormalInverse

end CyclicCarries

end New

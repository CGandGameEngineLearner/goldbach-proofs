import New.Derivatives.Field.FrobeniusPatternAverage
import New.Derivatives.Vacuum.IntegralVacuum
import New.Reduction.Zeros.PrimeError

/-!
# Admissible data

Fix a totally real number field `k` and parameters `P : New.Parameters k`. The data `D : New.Data P`
are the objects that grow with the length `x` of the prime sum: scales, ranks, the field
`E_k = P.E s`, the `a`-places and `b`-places (in the row of `P.basePlace`), weights, three
completely split primes, and numbers read off from them.

Letters used in comments, and the names in the code:

| letter | code |
|---|---|
| `p₀`, `p₁` | `D.levelPrime 0`, `D.levelPrime 1` |
| `π_M`, `π_N` | `star D.piMBar`, `D.piN` |
| `κ(τ)`, `κ_j(τ)` | `D.weight τ`, `D.liftWeight j τ` |
| `s`, `Δ` | `D.towerExp`, `D.gap` |
| `s_∞`, `⟨s_fin⟩` | `D.jetSize`, `D.primeSum` |

## Main definitions and results

* `New.Parameters.diffBound_mem_differentIdeal`: `|d_k| * q₁ * d ∈ differentIdeal ℤ (𝓞 (P.E s))`.
* `New.Data`: the data; `New.Parameters.IsSparse` is the condition on the `b`-places. The scales and
  ranks are asked to lie in ranges only. The data with the exact values are
  `New.Parameters.IsAdmissibleData`; they are admissible for large `x`
  (`New.eventually_exists_data_of_isAdmissibleData`). Sizes are compared in the files `Magnitudes`
  and `Sizes` of this folder.
* `New.Parameters.logLevelMin_mem_Icc`: the lower end `N₋` of the range for the level has logarithm
  between `m log b` and `24 m log b`.

Notions from other files:
* `New.Parameters k`: a multiple `q₀` of `18480 · rad(d_k) · f(k^ab)`, a prime `d` with
  `d ≡ q₀/2 - 1 mod q₀`, and a chosen real place `ς₀ = P.basePlace` of `k`.
* `New.towerDeg s`: the number `3 l₀ 2 ^ s`, where `l₀ = New.l₀ s` is, for `s ≥ 1`, the least power
  of `3` above `27 s`. The modulus `P.q₁ s` is `q₀ * towerDeg s`.
* `P.E s`, `P.Φ s`: the field `E_k = K_k(ζ)`, with `ζ` a primitive `q₁`-th root of unity, and its
  infinite places indexed by `(P.placeRow s v, P.placeCoord s v)`.
* `P.q₂ s`: the number `(q₀ d) ^ (s + 6)`.
-/

noncomputable section

open NumberField Set
open Real (exp log)
open scoped Classical

/-- A bound for the constants that depend on `k`, `q₀` and `δ` only. It sums `P.vacuumBoundConst`,
`∑ ς, |log (ς δ).re|`, `((∑ ς, √(ς δ).re) / (2 π) + 3 / 2) * [k : ℚ]²`, `q₀`, `d`,
`|P.colmezConst|`, `∑_w |log ‖Φ'(w)‖|`, and the base-field invariants `[k : ℚ]`, `|d_k|`,
`minkowskiNormBound k`, and `gainScalarConst k`. -/
def New.Parameters.constantBound {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) : ℝ :=
  P.vacuumBoundConst +
    (∑ ς : InfinitePlace k, |log (ς.embedding (P.δ : k)).re|) +
    ((∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re) / (2 * Real.pi) + 3 / 2) *
      (Module.finrank ℚ k : ℝ) ^ 2 +
    (P.q₀ + P.d + |P.colmezConst| +
      ∑ w ∈ primitiveRoots P.q₀ ℂ, |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖|) +
    (Module.finrank ℚ k + (NumberField.discr k).natAbs + minkowskiNormBound k + gainScalarConst k)

lemma New.Parameters.vacuumBoundConst_le_constantBound {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) : (P.vacuumBoundConst : ℝ) ≤ P.constantBound := by
  have h_δ : 0 ≤ ∑ ς : InfinitePlace k, |log (ς.embedding (P.δ : k)).re| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h_sq : 0 ≤ ∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have h_sum : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
      |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h_d_mul : 0 ≤ ((∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re) /
      (2 * Real.pi) + 3 / 2) * (Module.finrank ℚ k : ℝ) ^ 2 := by positivity
  rw [constantBound]
  linarith [P.q₀.cast_nonneg (α := ℝ), P.d.cast_nonneg (α := ℝ),
    abs_nonneg P.colmezConst,
    (Module.finrank ℚ k).cast_nonneg (α := ℝ), (NumberField.discr k).natAbs.cast_nonneg (α := ℝ),
    (minkowskiNormBound k).cast_nonneg (α := ℝ), gainScalarConst_nonneg k]

/-- Bound used by `JetConjugatesAndBounds.norm_map_intVacuum_le` on the intrinsic CM host
`F = k(√−δ)`: `P.vacuumBoundConst + ((∑ ς, √(ς δ).re) / (2 π) + 3 / 2) * [k : ℚ]² ≤ P.constantBound`. -/
lemma New.Parameters.vacuumBoundConst_add_sqrt_delta_le_constantBound {k : Type} [Field k]
    [NumberField k] [IsTotallyReal k] (P : Parameters k) :
    (P.vacuumBoundConst : ℝ) +
      ((∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re) / (2 * Real.pi) + 3 / 2) *
        (Module.finrank ℚ k : ℝ) ^ 2 ≤ P.constantBound := by
  have h_δ : 0 ≤ ∑ ς : InfinitePlace k, |log (ς.embedding (P.δ : k)).re| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h_sum : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
      |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [constantBound]
  linarith [P.q₀.cast_nonneg (α := ℝ), P.d.cast_nonneg (α := ℝ),
    abs_nonneg P.colmezConst,
    (Module.finrank ℚ k).cast_nonneg (α := ℝ), (NumberField.discr k).natAbs.cast_nonneg (α := ℝ),
    (minkowskiNormBound k).cast_nonneg (α := ℝ), gainScalarConst_nonneg k]

/-- All host-independent base-field and cyclotomic terms in `P.constantBound` are bounded by
`P.constantBound`. -/
lemma New.Parameters.baseAndCyclotomic_le_constantBound {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) :
    P.q₀ + P.d +
      (∑ w ∈ primitiveRoots P.q₀ ℂ, |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖|) +
      (Module.finrank ℚ k + (NumberField.discr k).natAbs + minkowskiNormBound k +
        gainScalarConst k) ≤ P.constantBound := by
  have h_δ : 0 ≤ ∑ ς : InfinitePlace k, |log (ς.embedding (P.δ : k)).re| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h_sq : 0 ≤ ∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have h_d_mul : 0 ≤ ((∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re) /
      (2 * Real.pi) + 3 / 2) * (Module.finrank ℚ k : ℝ) ^ 2 := by positivity
  rw [constantBound]
  linarith [P.vacuumBoundConst.cast_nonneg (α := ℝ), abs_nonneg P.colmezConst]

/-- `P.bigOmega s = exp c * (2 π / rd_(E_s))` for a host period constant `c` with
`|c| ≤ P.constantBound`. -/
lemma New.Parameters.exists_bigOmega_eq_exp_mul {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (s : ℕ) :
    ∃ c : ℝ, |c| ≤ P.constantBound ∧ P.bigOmega s = exp c * (2 * Real.pi / rootDiscr (P.E s)) := by
  refine ⟨P.colmezConst, ?_, rfl⟩
  have h_δ : 0 ≤ ∑ ς : InfinitePlace k, |log (ς.embedding (P.δ : k)).re| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h_sq : 0 ≤ ∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have h_sum : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
      |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h_d_mul : 0 ≤ ((∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re) /
      (2 * Real.pi) + 3 / 2) * (Module.finrank ℚ k : ℝ) ^ 2 := by positivity
  rw [constantBound]
  linarith [P.vacuumBoundConst.cast_nonneg (α := ℝ), P.q₀.cast_nonneg (α := ℝ),
    P.d.cast_nonneg (α := ℝ),
    (Module.finrank ℚ k).cast_nonneg (α := ℝ), (NumberField.discr k).natAbs.cast_nonneg (α := ℝ),
    (minkowskiNormBound k).cast_nonneg (α := ℝ), gainScalarConst_nonneg k]

/-- Host-independent lower bound on the imaginary part of `Φ w (WeilData.j : P.E s)`:
`exp (-P.constantBound) ≤ (Φ w WeilData.j).im` (intrinsic `F = k(√−δ)` proof). -/
lemma New.Parameters.exp_neg_constantBound_le_im_phi_weilData_j {k : Type} [Field k]
    [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ) (w : P.Φ s) :
    exp (-P.constantBound) ≤ (New.PlaceEmbedding.Φ w (New.WeilData.j : P.E s)).im := by
  rw [P.phi_weilData_j, Complex.div_ofReal_im, Complex.I_im, one_div, Real.exp_neg]
  have hδ_pos : 0 < ((P.placeRow s w).embedding (P.δ : k)).re := P.δ_totPos _
  have hsq_pos : 0 < √((P.placeRow s w).embedding (P.δ : k)).re := Real.sqrt_pos.2 hδ_pos
  refine inv_anti₀ hsq_pos ?_
  rw [← Real.log_le_iff_le_exp hsq_pos, Real.log_sqrt hδ_pos.le]
  have h_half : log ((P.placeRow s w).embedding (P.δ : k)).re / 2 ≤
      |log ((P.placeRow s w).embedding (P.δ : k)).re| := by
    have h_abs := le_abs_self (log ((P.placeRow s w).embedding (P.δ : k)).re)
    linarith [abs_nonneg (log ((P.placeRow s w).embedding (P.δ : k)).re)]
  have h_single : |log ((P.placeRow s w).embedding (P.δ : k)).re| ≤
      ∑ ς : InfinitePlace k, |log (ς.embedding (P.δ : k)).re| :=
    Finset.single_le_sum (f := fun ς : InfinitePlace k ↦ |log (ς.embedding (P.δ : k)).re|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (P.placeRow s w))
  have h_sq : 0 ≤ ∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have h_sum : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
      |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h_d_mul : 0 ≤ ((∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re) /
      (2 * Real.pi) + 3 / 2) * (Module.finrank ℚ k : ℝ) ^ 2 := by positivity
  rw [constantBound]
  linarith [P.vacuumBoundConst.cast_nonneg (α := ℝ), P.q₀.cast_nonneg (α := ℝ),
    P.d.cast_nonneg (α := ℝ), abs_nonneg P.colmezConst,
    (Module.finrank ℚ k).cast_nonneg (α := ℝ), (NumberField.discr k).natAbs.cast_nonneg (α := ℝ),
    (minkowskiNormBound k).cast_nonneg (α := ℝ), gainScalarConst_nonneg k]

/-- **Unconditional Gaussian-shell absorption into `P.constantBound` (`source-profile-plan.md` §3.6,
CMA (3)):** for every totally real `k` and `P : Parameters k`,
`log (1 / (1 - exp (-uniformGaussianRate P / 4))) ≤ P.constantBound`, so `D.le_of_hasLogBound` in
`ArchimedeanSize` absorbs `(2 g r + 1) Γ_*` with zero edits to `P.constantBound` or
`Parameters.IsLargeScale`. -/
lemma New.Parameters.gaussianConst_le_constantBound {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) :
    Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))) ≤
      P.constantBound := by
  refine (ERH.VacuumDescent.gaussianShell_log_le (ERH.VacuumDescent.uniformGaussianRate_pos P)).trans ?_
  set d : ℝ := (Module.finrank ℚ k : ℝ)
  set dk : ℝ := ((NumberField.discr k).natAbs : ℝ)
  set Mδ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun v : InfinitePlace k ↦ (v.embedding (P.δ : k)).re
  have hd_ge : (1 : ℝ) ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hdk_ge : (1 : ℝ) ≤ dk := Nat.one_le_cast.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  have hPd_ge : (1 : ℝ) ≤ P.d := Nat.one_le_cast.2 P.d_prime.one_lt.le
  have hMδ_pos : 0 < Mδ := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace k))
    exact (P.δ_totPos v₀.embedding).trans_le
      (Finset.le_sup' (fun v : InfinitePlace k ↦ (v.embedding (P.δ : k)).re) (Finset.mem_univ v₀))
  have h_sqrt_le : Real.sqrt Mδ ≤ ∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re := by
    obtain ⟨v₀, -, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun v : InfinitePlace k ↦ (v.embedding (P.δ : k)).re)
    rw [show Mδ = (v₀.embedding (P.δ : k)).re from hv₀]
    exact Finset.single_le_sum (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ v₀)
  have h_rat : 4 / ERH.VacuumDescent.uniformGaussianRate P =
      (64 / Real.pi) * d ^ 2 * (dk ^ 2 * P.d) * Real.sqrt Mδ := by
    rw [ERH.VacuumDescent.uniformGaussianRate, P.natAbs_discr_F_eq]
    push_cast
    field_simp [Real.pi_pos.ne']
    ring
  have h_sum_le : 1 + 4 / ERH.VacuumDescent.uniformGaussianRate P ≤
      24 * d ^ 2 * dk ^ 2 * P.d * (1 + Real.sqrt Mδ) := by
    rw [h_rat]
    have h64 : 64 / Real.pi ≤ 22 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have h_fac_ge : (1 : ℝ) ≤ d ^ 2 * dk ^ 2 * P.d :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd_ge) (one_le_pow₀ hdk_ge)) hPd_ge
    have h_term : (64 / Real.pi) * d ^ 2 * (dk ^ 2 * P.d) * Real.sqrt Mδ ≤
        22 * d ^ 2 * dk ^ 2 * P.d * Real.sqrt Mδ := by
      have : 0 ≤ d ^ 2 * (dk ^ 2 * P.d) * Real.sqrt Mδ := by positivity
      nlinarith
    nlinarith [Real.sqrt_nonneg Mδ]
  have h_log_le : Real.log (1 + 4 / ERH.VacuumDescent.uniformGaussianRate P) ≤
      Real.log 24 + 2 * Real.log d + 2 * Real.log dk + Real.log P.d +
        Real.log (1 + Real.sqrt Mδ) := by
    have h_lhs_pos : 0 < 1 + 4 / ERH.VacuumDescent.uniformGaussianRate P := by
      have := ERH.VacuumDescent.uniformGaussianRate_pos P; positivity
    refine (Real.log_le_log h_lhs_pos h_sum_le).trans_eq ?_
    have h1 : (24 : ℝ) ≠ 0 := by norm_num
    have h2 : d ^ 2 ≠ 0 := by positivity
    have h3 : dk ^ 2 ≠ 0 := by positivity
    have h4 : (P.d : ℝ) ≠ 0 := by positivity
    have h5 : (1 + Real.sqrt Mδ) ≠ 0 := by positivity
    rw [Real.log_mul (by positivity) h5, Real.log_mul (by positivity) h4,
      Real.log_mul (by positivity) h3, Real.log_mul h1 h2, Real.log_pow, Real.log_pow]
    push_cast; ring
  have h_two_log (x : ℝ) (hx : 0 < x) : 2 * Real.log x ≤ x := by
    have h := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
    rw [Real.log_div hx.ne' two_ne_zero] at h
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp two_pos]; linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have h_log24 : Real.log 24 ≤ 23 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num)]
  have h_log_Pd : Real.log (P.d : ℝ) ≤ P.d := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < P.d by positivity)]
  have h_log_Mδ : Real.log (1 + Real.sqrt Mδ) ≤
      2 * Real.pi + (∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re) / (2 * Real.pi) *
        d ^ 2 := by
    have h_step1 : 1 + Real.sqrt Mδ ≤ 2 * Real.pi * (1 + Real.sqrt Mδ / (2 * Real.pi)) := by
      have : 2 * Real.pi * (1 + Real.sqrt Mδ / (2 * Real.pi)) = 2 * Real.pi + Real.sqrt Mδ := by
        field_simp [Real.pi_pos.ne']
      linarith [Real.pi_gt_three]
    have h_step2 : Real.log (1 + Real.sqrt Mδ) ≤
        Real.log (2 * Real.pi) + Real.log (1 + Real.sqrt Mδ / (2 * Real.pi)) := by
      refine (Real.log_le_log (by positivity) h_step1).trans_eq ?_
      rw [Real.log_mul (by positivity) (by positivity)]
    have h_log_2pi : Real.log (2 * Real.pi) ≤ 2 * Real.pi := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * Real.pi by positivity)]
    have h_log_frac : Real.log (1 + Real.sqrt Mδ / (2 * Real.pi)) ≤ Real.sqrt Mδ / (2 * Real.pi) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt Mδ / (2 * Real.pi) by positivity)]
    have h_div_le : Real.sqrt Mδ / (2 * Real.pi) ≤
        (∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re) / (2 * Real.pi) * d ^ 2 := by
      have hd2 : (1 : ℝ) ≤ d ^ 2 := by nlinarith
      have h_nn : 0 ≤ (∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re) / (2 * Real.pi) :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by positivity)
      calc Real.sqrt Mδ / (2 * Real.pi)
          ≤ (∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right h_sqrt_le (by positivity)
        _ = (∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re) / (2 * Real.pi) * 1 :=
            (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hd2 h_nn
    linarith
  have hq0_ge : (18480 : ℝ) ≤ P.q₀ := by
    have h1 : 18480 ∣ P.q₀ :=
      ((dvd_mul_right 18480 _).trans (dvd_mul_right _ _)).trans P.dvd_q₀
    exact_mod_cast Nat.le_of_dvd (NeZero.pos P.q₀) h1
  have h2pi_le : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have h_δ : 0 ≤ ∑ ς : InfinitePlace k, |log (ς.embedding (P.δ : k)).re| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h_sum : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
      |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h_three_half : (0 : ℝ) ≤ 3 / 2 * d ^ 2 := by positivity
  have h_cb : P.constantBound = P.vacuumBoundConst +
      (∑ ς : InfinitePlace k, |log (ς.embedding (P.δ : k)).re|) +
      ((∑ ς : InfinitePlace k, Real.sqrt (ς.embedding (P.δ : k)).re) / (2 * Real.pi) * d ^ 2 +
        3 / 2 * d ^ 2) +
      (P.q₀ + P.d + |P.colmezConst| +
        ∑ w ∈ primitiveRoots P.q₀ ℂ, |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖|) +
      (d + dk + minkowskiNormBound k + gainScalarConst k) := by
    rw [constantBound]; ring
  rw [h_cb]
  linarith [h_log_le, h_two_log d (by positivity), h_two_log dk (by positivity),
    h_log24, h_log_Pd, h_log_Mδ, hq0_ge, h2pi_le, h_δ, h_sum, h_three_half,
    P.vacuumBoundConst.cast_nonneg (α := ℝ), abs_nonneg P.colmezConst,
    (minkowskiNormBound k).cast_nonneg (α := ℝ), gainScalarConst_nonneg k]
/-- A set `T` of infinite places of `P.E s`, viewed via `P.placeCoord s` in `(ℤ/q₁)ˣ` with
`q₁ = P.q₁ s`, is sparse for the primes up to `L` if for all primes `ℓ ≤ L` and integers
`0 < i < j < l₀ s` there are no places `σ, τ, ρ` in `T`, distinct or not, with
`c(τ) / c(σ) ≡ ± ℓ ^ i` and `c(ρ) / c(σ) ≡ ± ℓ ^ j` modulo the part of `q₁` prime to `ℓ`. The two
signs are independent. -/
def New.Parameters.IsSparse {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s L : ℕ) (T : Finset (P.Φ s)) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ L → ∀ i j : ℕ, 0 < i → i < j → j < l₀ s →
    let hm : ordCompl[ℓ] (P.q₁ s) ∣ P.q₁ s := Nat.ordCompl_dvd (P.q₁ s) ℓ
    ¬∃ σ ∈ T, ∃ τ ∈ T, ∃ ρ ∈ T, ∃ ε ε' : ℤˣ,
      (ZMod.unitsMap hm (P.placeCoord s τ / P.placeCoord s σ)).val = (ε : ℤ) * ℓ ^ i ∧
      (ZMod.unitsMap hm (P.placeCoord s ρ / P.placeCoord s σ)).val = (ε' : ℤ) * ℓ ^ j

/-- The logarithm of `N₋ = κ̄ ^ m (M rd_{E_k} / 2π) ^ (m - 1) b ^ (-15 / 2)`, the lower end of the
range for the level. Here `κ̄` is the geometric mean of the weights `κ τ` over the infinite
places `τ` of `E_k = P.E s`, `rd_{E_k}` is the root discriminant of `E_k`, and `logB = log b`. -/
def New.Parameters.logLevelMin {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s m : ℕ) (κ : P.Φ s → ℕ) (M : ℕ) (logB : ℝ) : ℝ :=
  m * ((∑ τ : P.Φ s, log (κ τ)) / Core.numInfPlaces (P.E s)) +
    (m - 1) * log (M * rootDiscr (P.E s) / (2 * Real.pi)) - 15 / 2 * logB

/-- The data for the parameters `P : New.Parameters k`: scales `x`, `x₁`, `b`, the number `m` of
lifts, the rank `r`, the exponent `s` of the field `E_k = P.E s`, a sparse set of `b`-places in the
row of `P.basePlace` with the weights that it determines, and completely split primes `p₀`, `p₁`,
`N` with integers of `K` and of `E_k` whose products with their conjugates are `p₀ p₁` and `N`. -/
structure New.Data {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) where
  /-- The length `x` of the prime sum, an integer. -/
  natX : ℕ
  /-- The second cut-off `x₁`, an integer. -/
  natX₁ : ℕ
  /-- The weight `b` at the `b`-places, an integer. -/
  natB : ℕ
  /-- The logarithm of `x`. -/
  logX : ℝ
  /-- The logarithm of `x₁`. -/
  logX₁ : ℝ
  /-- The logarithm of `b`. -/
  logB : ℝ
  /-- `logX = log x`. -/
  exp_logX : exp logX = natX
  /-- `logX₁ = log x₁`. -/
  exp_logX₁ : exp logX₁ = natX₁
  /-- `logB = log b`. -/
  exp_logB : exp logB = natB
  /-- `log log b ≥ 10¹² c`, where `c = P.constantBound` bounds the constants that depend on `k`, `P`
  only. -/
  constantBound_le : 1e12 * P.constantBound ≤ log logB
  /-- `(log b) ^ 100 ≤ x`. -/
  mul_log_logB_le_logX : 100 * log logB ≤ logX
  /-- `x ^ 10⁶ ≤ x₁`. -/
  logX_le_logX₁ : 1e6 * logX ≤ logX₁
  /-- `x₁ ^ 10⁶ ≤ b`. -/
  logX₁_le_logB : 1e6 * logX₁ ≤ logB
  /-- `(log x₁) ^ 6 ≤ log b`. -/
  log_logX₁_le_log_logB : 6 * log logX₁ ≤ log logB
  /-- The number `m` of lifts in the chain. -/
  m : ℕ
  /-- The rank `r` of the target, that is, of the hermitian spaces `New.Data.spaceW` over `E_k`. -/
  r : ℕ
  /-- The exponent `s` with `2 ^ s = m ^ 22`; the field is `P.E s`. -/
  towerExp : ℕ
  /-- `m` lies in `[√x, 2 √x]`. -/
  m_mem : (m : ℝ) ∈ Icc (exp (logX / 2)) (2 * exp (logX / 2))
  /-- `r` lies in `[x⁵, 3 x⁵]`. -/
  r_mem : (r : ℝ) ∈ Icc (exp (5 * logX)) (3 * exp (5 * logX))
  /-- `m` is a power of `2` with positive exponent, and `2 ^ s = m ^ 22`. -/
  exists_m_eq_two_pow : ∃ e : ℕ, m = 2 ^ (e + 1) ∧ towerExp = (e + 1) * 22
  /-- `r` is a power of `3` with positive exponent. -/
  exists_r_eq_three_pow : ∃ e : ℕ, r = 3 ^ (e + 1)
  /-- `s ≤ 32 log x`. -/
  towerExp_le : towerExp ≤ 32 * logX
  /-- `b` is a multiple of `q₁ x₁`. -/
  dvd_natB : P.q₁ towerExp * natX₁ ∣ natB
  /-- The set `Φ_b` of `b`-places. -/
  bPlaces : Finset (P.Φ towerExp)
  /-- The `b`-places lie in the base row `P.basePlace`. -/
  placeRow_of_mem_bPlaces : ∀ σ ∈ bPlaces, P.placeRow towerExp σ = P.basePlace
  /-- The `b`-places are `≡ -1` modulo `q₀`. -/
  placeClass_of_mem_bPlaces : ∀ σ ∈ bPlaces,
    P.placeClass (P.q₀.dvd_mul_right (towerDeg towerExp)) σ = -1
  /-- There are at least `towerDeg s / log b` of them; `towerDeg s` is the number of `a`-places. -/
  towerDeg_le_card_bPlaces_mul : towerDeg towerExp ≤ bPlaces.card * logB
  /-- The `b`-places are sparse for the primes up to `k t`, where `k = r + 1 - m` and `t = 5 r`. -/
  sparse : P.IsSparse towerExp ((r + 1 - m) * (5 * r)) bPlaces
  /-- The weight `κ(τ)` of a place. -/
  weight : P.Φ towerExp → ℕ
  /-- The weight is `b = a / x` at the `b`-places and `a / x₁` elsewhere, where `a = x b`. -/
  weight_eq (τ : P.Φ towerExp) : weight τ = if τ ∈ bPlaces then natB else natX * natB / natX₁
  /-- The two primes `p₀`, `p₁` of the principal level. -/
  levelPrime : Fin 2 → ℕ
  /-- `p₀` and `p₁` are prime. -/
  levelPrime_prime (i : Fin 2) : (levelPrime i).Prime
  /-- `p₀, p₁ ≡ 1` modulo `q₂²`, with `q₂ = P.q₂ s`. -/
  levelPrime_modEq_one_q₂_sq (i : Fin 2) : levelPrime i ≡ 1 [MOD P.q₂ towerExp ^ 2]
  /-- `p₀` and `p₁` split completely in `E_k = P.E towerExp`. -/
  levelPrime_splitsCompletely (i : Fin 2) : SplitsCompletely (P.E towerExp) (levelPrime i)
  /-- `p₀ ≠ p₁`. -/
  levelPrime_injective : levelPrime.Injective
  /-- `p₀` and `p₁` lie in `[b¹⁰, b¹¹]`. -/
  levelPrime_mem (i : Fin 2) : (levelPrime i : ℝ) ∈ Icc (exp logB ^ 10) (exp logB ^ 11)
  /-- An integer of the intrinsic CM host `P.F = k(√−δ)` of norm `M = p₀ p₁`; its conjugate is
  written `π_M`. -/
  piMBar : 𝓞 P.F
  /-- `piMBar` times its conjugate is `p₀ p₁`. -/
  piMBar_mul_star : piMBar * star piMBar = levelPrime 0 * levelPrime 1
  /-- The actual per-place marked Fock source profile `s_τ` (`D_τ = s_τ ∂_{y_τ}`). -/
  src : P.SourceProfile
  /-- The level `N`. -/
  N : ℕ
  /-- `N` is prime. -/
  N_prime : N.Prime
  /-- `N ≡ 1` modulo `q₂²`. -/
  N_modEq_one_q₂_sq : N ≡ 1 [MOD P.q₂ towerExp ^ 2]
  /-- `N` splits completely in `E_k = P.E towerExp`. -/
  N_splitsCompletely : SplitsCompletely (P.E towerExp) N
  /-- `log N₋ ≤ log N ≤ log N₋ + √(log b)`, with `N₋` as in `New.Parameters.logLevelMin`. -/
  log_N_mem : log N ∈ Icc (P.logLevelMin towerExp m weight (levelPrime 0 * levelPrime 1) logB)
    (P.logLevelMin towerExp m weight (levelPrime 0 * levelPrime 1) logB + √logB)
  /-- An integer `π_N` of `E_k` whose product with its complex conjugate is `N`. -/
  piN : 𝓞 (P.E towerExp)
  /-- `π_N` times its conjugate is `N`. -/
  piN_mul_star : piN * star piN = N

/-- Special to `ℚ`: the constant per-place source profile `fun s _ ↦ P.jetScale s`. -/
noncomputable def New.Parameters.ratSourceProfile (P : New.Parameters ℚ) : P.SourceProfile where
  val s _ := P.jetScale s
  ne_zero _ _ := P.jetScale_ne_zero

namespace New.Data

variable {kBase : Type} [Field kBase] [NumberField kBase] [IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-- The length `x` of the prime sum, as a real number. -/
abbrev x : ℝ := exp D.logX

/-- The second cut-off `x₁`, as a real number. -/
abbrev x₁ : ℝ := exp D.logX₁

/-- The weight `b` at the `b`-places, as a real number. -/
abbrev b : ℝ := exp D.logB

/-- The field `E_k = K_k(ζ)`, with `ζ` a primitive root of unity of order `q₁`. -/
@[reducible] def E : Type := P.E D.towerExp deriving NumberField, CharZero, IsCMField

/-- The infinite places of `E_k`. -/
protected abbrev Φ : Type := InfinitePlace D.E

/-- The per-place marked Fock source profile `s_τ` at the datum's tower stage `D.towerExp`. -/
abbrev sourceProfile : D.Φ → ℂ := D.src.val D.towerExp

lemma sourceProfile_ne_zero (τ : D.Φ) : D.sourceProfile τ ≠ 0 :=
  D.src.ne_zero D.towerExp τ

/-- The per-place level-scaled period profile `τ(π_M) · s_τ = Φ τ (star (algebraMap piMBar)) · s_τ`,
matching both `ERH.ThetaModel.upper` at `δ = D.piMBar` and `ERH.ThetaModel.level` at `β = star D.piMBar`
(`upper-lower-profile-bridge.md` §5, `source-profile-plan.md` §1). -/
noncomputable def periodProfile : D.Φ → ℂ :=
  fun τ ↦ Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * D.sourceProfile τ

/-- For every `σ : ℂ ≃+* ℂ` and every infinite place `τ : D.Φ`,
`‖σ (Φ τ (star (algebraMap P.F D.E D.piMBar)))‖ ^ 2 = D.levelPrime 0 * D.levelPrime 1`. -/
lemma norm_map_phi_star_piMBar_sq (σ : ℂ ≃+* ℂ) (τ : D.Φ) :
    ‖σ (Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))))‖ ^ 2 =
      ((D.levelPrime 0 * D.levelPrime 1 : ℕ) : ℝ) := by
  let ι : D.E →+* ℂ := σ.toRingHom.comp (Φ τ)
  have h_norm : algebraMap P.F D.E (D.piMBar : P.F) *
      star (algebraMap P.F D.E (D.piMBar : P.F)) =
      ((D.levelPrime 0 * D.levelPrime 1 : ℕ) : D.E) := by
    have hF : (D.piMBar : P.F) * star (D.piMBar : P.F) =
        ((D.levelPrime 0 * D.levelPrime 1 : ℕ) : P.F) := by
      simpa [← coe_star_ringOfIntegers] using congrArg ((↑) : 𝓞 P.F → P.F) D.piMBar_mul_star
    have hmap := congrArg (algebraMap P.F D.E) hF
    rw [map_mul, map_star_CM, map_natCast] at hmap
    exact hmap
  have h_star : ι (star (algebraMap P.F D.E (D.piMBar : P.F))) =
      star (ι (algebraMap P.F D.E (D.piMBar : P.F))) := map_star_complex ι _
  calc ‖σ (Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))))‖ ^ 2
      = ‖ι (algebraMap P.F D.E (D.piMBar : P.F))‖ *
          ‖ι (star (algebraMap P.F D.E (D.piMBar : P.F)))‖ := by
        change ‖ι (star (algebraMap P.F D.E (D.piMBar : P.F)))‖ ^ 2 = _
        rw [h_star, norm_star, sq]
    _ = ((D.levelPrime 0 * D.levelPrime 1 : ℕ) : ℝ) := by
        rw [← norm_mul, ← map_mul, h_norm, map_natCast, Complex.norm_natCast]

/-- At every prime `p`, every `p`-adic place `ιₚ`, and every infinite place `τ : D.Φ`,
`Φ τ (star (algebraMap P.F D.E D.piMBar))` is `p`-adically integral (`‖ιₚ ·‖ ≤ 1`). -/
lemma norm_iota_phi_star_piMBar_le_one {p : ℕ} [Fact p.Prime] [PadicPlace p] (τ : D.Φ) :
    ‖ιₚ (Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))))‖ ≤ 1 := by
  have hint : IsIntegral ℤ (star (algebraMap P.F D.E (D.piMBar : P.F))) := by
    rw [← map_star_CM]
    exact ((star D.piMBar : 𝓞 P.F).prop).map (algebraMap P.F D.E).toIntAlgHom
  exact norm_le_one_of_isIntegral (ιₚ.comp (Φ τ)) hint

lemma periodProfile_ne_zero (τ : D.Φ) : D.periodProfile τ ≠ 0 := by
  refine mul_ne_zero ?_ (D.sourceProfile_ne_zero τ)
  intro h0
  have hsq := D.norm_map_phi_star_piMBar_sq (RingEquiv.refl ℂ) τ
  simp only [RingEquiv.refl_apply, h0, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : (0 : ℝ) < ((D.levelPrime 0 * D.levelPrime 1 : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (D.levelPrime_prime 0).pos (D.levelPrime_prime 1).pos)
  linarith

/-- Special to `ℚ`: when `D.src = P.ratSourceProfile`, `D.periodProfile τ` equals the constant
scalar `star (D.piMBar : ℂ) * P.jetScale D.towerExp` at every infinite place `τ : D.Φ`. -/
lemma periodProfile_eq_rat {P : Parameters ℚ} (D : Data P) (hsrc : D.src = P.ratSourceProfile)
    (τ : D.Φ) : D.periodProfile τ = star (D.piMBar : ℂ) * P.jetScale D.towerExp := by
  rw [periodProfile, sourceProfile, hsrc]
  change Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * P.jetScale D.towerExp = _
  rw [map_star_complex, P.phi_algebraMap_F_rat τ (D.piMBar : P.F)]

/-- The order `q₁ = 3 l₀ m ^ 22 q₀` of the root of unity that generates `E_k` over `K_k`; here
`l₀ = New.l₀ D.towerExp` and `m ^ 22 = 2 ^ D.towerExp`. -/
abbrev q₁ : ℕ := P.q₁ D.towerExp

/-- The number `f = 𝔣_k` of infinite places of `E_k`. -/
abbrev f : ℕ := Core.numInfPlaces D.E

/-- The number `q₁ d` (the cyclotomic conductor of `E = K(ζ)` inside `E_k`). -/
protected abbrev cyclotomicConductor : ℕ := D.q₁ * P.d

/-- The integer witness `|d_k| * q₁ * d ∈ differentIdeal ℤ (𝓞 D.E)`. -/
abbrev diffBound : ℕ := P.diffBound D.towerExp

/-- The root discriminant `rd_{E_k}` of `E_k`. -/
abbrev rootDisc : ℝ := rootDiscr D.E

/-- The rank `k = r + 1 - m` of the source; the subtraction is exact by `New.Data.r_add_one`. -/
def k : ℕ := D.r + 1 - D.m

/-- The number `t = 5 r`; consecutive ranks `n j` differ by `t + 1`. -/
def t : ℕ := 5 * D.r

/-- Half the gap, `Δ / 2 = r ^ 8`. -/
def halfGap : ℕ := D.r ^ 8

/-- The gap `Δ = 2 r ^ 8` between the weights `D.liftWeight j σ` of consecutive lifts. -/
def gap : ℕ := 2 * D.halfGap

/-- The number `Δ / 2 - (t + 1) / 2`, where `Δ / 2 = D.halfGap`; note that `t` is odd. -/
def reducedHalfGap : ℕ := D.halfGap - (D.t + 1) / 2

/-- The number `a = x b`, called the long order; the sum `D.primeSum` runs over `1 ≤ ν ≤ a`. -/
def a : ℕ := D.natX * D.natB

/-- The weight `a / x₁` at the places outside the set `D.bPlaces` of `b`-places. -/
def offWeight : ℕ := D.a / D.natX₁

/-- The ranks `n_j = k + j (t + 1)`. -/
def n (j : ℕ) : ℕ := D.k + j * (D.t + 1)

/-- The number `k + j - 1`. In the `j`-th step, `1 ≤ j ≤ m`, of the chain of theta lifts it is the
number of plus signs of the diagonal hermitian space `W_j = New.Data.spaceW` of rank `r` over `E_k`,
whose signs are `New.Data.signsW`. -/
abbrev posRank (j : ℕ) : ℕ := D.k + j - 1

instance (j : Fin 2) : Fact (D.levelPrime j).Prime := ⟨D.levelPrime_prime j⟩

/-- The principal level `M = p₀ p₁`. -/
def M : ℕ := D.levelPrime 0 * D.levelPrime 1 deriving NeZero

/-- The set `Φ_a` of `a`-places: the places in the base row `P.basePlace` with class `1` modulo
`q₀`. -/
def aPlaces : Finset D.Φ :=
  {τ : D.Φ | P.placeRow D.towerExp τ = P.basePlace ∧
    P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) τ = 1}

/-- The number `κ(σ) + (i + 1) Δ / 2`, where `κ = D.weight` and `Δ / 2 = D.halfGap` is half the
gap. -/
def shiftedWeight (i : ℕ) (σ : D.Φ) : ℕ := D.weight σ + (i + 1) * D.halfGap

/-- The weight `κ_j(σ) = κ(σ) + (j + 1/2) Δ` of the character of the `j`-th lift. -/
def liftWeight (j : ℕ) (σ : D.Φ) : ℕ := D.shiftedWeight (2 * j) σ

/-- For a residue degree `f`, prime power `ν = p ^ e`, and place `σ`, the weight `κ(ptn_{ι,e}(σ))`
when `σ` lies in the base row `P.basePlace` and the prime `𝔮_ι` of `kBase` above `p` has residue
degree `f`. -/
def partnerWeightAtDeg (f ν : ℕ) (σ : D.Φ) : ℕ :=
  if P.placeRow D.towerExp σ = P.basePlace ∧ f ∣ padicValNat ν.minFac ν ∧
      ∃ τ ∈ D.bPlaces, (P.placeCoord D.towerExp τ : ZMod D.q₁) =
        -(ν : ZMod D.q₁) * (P.placeCoord D.towerExp σ : ZMod D.q₁)
    then D.natB else D.offWeight

/-- The averaged intrinsic prime sum `⟨s_fin(y, σ)⟩` over `1 ≤ ν ≤ a`, defined as the all-reading
average over `w ∈ finPlacesAbove (maximalRealSubfield (galoisClosureC P.F)) p` of the pointwise
Frobenius partner weight `2 * P.frobPartnerWeight p w e P.basePlace * log p` (from
`FrobeniusPatternAverage.lean`). By `primeSum_eq_avg_localWeight` (consuming
`P.avgOverPrimesAbove_frobPartnerWeight_mul`), this equals the `kBase`-average with `P.localWeight`.
At `kBase = ℚ`, every prime has `e(q) = f(q) = 1` and `2 * P.localWeight q e = 1 - chiK P.d (p^e)`,
so this coincides identically with `∑_{1 ≤ ν ≤ a} Λ(ν) (1 - chiK P.d ν) (y / ν - κ(-ν σ))₊`. -/
def primeSum (y : ℝ) (σ : D.Φ) : ℝ :=
  ∑ ν ∈ Finset.Icc 1 D.a,
    avgOverPrimesAbove (NumberField.maximalRealSubfield (galoisClosureC P.F)) ν.minFac fun w ↦
      (if IsPrimePow ν then
        2 * P.frobPartnerWeight ν.minFac w (padicValNat ν.minFac ν) P.basePlace * log ν.minFac
      else 0) *
        (y / ν - D.partnerWeightAtDeg
          ((FinPlace.comap (P.toMaxReal P.basePlace) w).asIdeal.inertiaDeg ℤ) ν σ)⁺

/-- **All-reading Frobenius-pattern average of `D.primeSum`:** consuming
`P.avgOverPrimesAbove_frobPartnerWeight_mul` (`FrobeniusPatternAverage.lean`), averaging the
pointwise Frobenius partner weight `P.frobPartnerWeight` over `maximalRealSubfield (galoisClosureC P.F)`
equals the `kBase`-average with `P.localWeight`. -/
lemma primeSum_eq_avg_localWeight (y : ℝ) (σ : D.Φ) :
    D.primeSum y σ =
      ∑ ν ∈ Finset.Icc 1 D.a,
        avgOverPrimesAbove kBase ν.minFac fun q ↦
          (if IsPrimePow ν then
            2 * P.localWeight q (padicValNat ν.minFac ν) * log ν.minFac
          else 0) *
            (y / ν - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) ν σ)⁺ := by
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  by_cases hpp : IsPrimePow ν
  · have h := P.avgOverPrimesAbove_frobPartnerWeight_mul ν.minFac (padicValNat ν.minFac ν)
      P.basePlace (fun q ↦ (2 * log ν.minFac) *
        (y / ν - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) ν σ)⁺)
    simp only [hpp, ↓reduceIte]
    have hL : (fun w ↦ 2 * P.frobPartnerWeight ν.minFac w (padicValNat ν.minFac ν) P.basePlace *
          log ν.minFac * (y / ν - D.partnerWeightAtDeg
            ((FinPlace.comap (P.toMaxReal P.basePlace) w).asIdeal.inertiaDeg ℤ) ν σ)⁺) =
        fun w ↦ P.frobPartnerWeight ν.minFac w (padicValNat ν.minFac ν) P.basePlace *
          ((2 * log ν.minFac) * (y / ν - D.partnerWeightAtDeg
            ((FinPlace.comap (P.toMaxReal P.basePlace) w).asIdeal.inertiaDeg ℤ) ν σ)⁺) :=
      funext fun _ ↦ by ring
    have hR : (fun q ↦ 2 * P.localWeight q (padicValNat ν.minFac ν) * log ν.minFac *
          (y / ν - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) ν σ)⁺) =
        fun q ↦ P.localWeight q (padicValNat ν.minFac ν) *
          ((2 * log ν.minFac) * (y / ν - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) ν σ)⁺) :=
      funext fun _ ↦ by ring
    rw [hL, hR]
    exact h
  · simp [hpp, avgOverPrimesAbove]

/-- The unit of loss `f a log³ b`, with `f` the number of infinite places and `a = x b`. -/
abbrev errorUnit : ℝ := D.f * D.a * D.logB ^ 3

/-- The size `s_∞(j) = log j! + j log (M / Ω)` of a derivative of order `j`. Here `M = D.M` and
`Ω = P.bigOmega D.towerExp = exp P.colmezConst * (2π / rd_{E_k})`. -/
def jetSize (j : ℕ) : ℝ := log j.factorial + j * log (D.M / P.bigOmega D.towerExp)

/-- The direction amount `∑_σ (s_∞(κ(σ)) - ⟨s_fin(κ(σ), σ)⟩)`, summed over all infinite places `σ`:
the size `s_∞ = D.jetSize` of a derivative of order `κ(σ)`, less the averaged prime sum
`D.primeSum` that measures its guaranteed divisibility. -/
def directionAmount : ℝ := ∑ σ : D.Φ, (D.jetSize (D.weight σ) - D.primeSum (D.weight σ) σ)

end New.Data

/-! ## The size of `N₋`

The bounds for `N₋` do not involve the level `N`, so they can be used to construct it. -/

namespace New

open Real Module

/-- The root discriminant of a number field is at least `1`. -/
lemma one_le_rootDiscr (K : Type*) [Field K] [NumberField K] : 1 ≤ rootDiscr K := by
  have h_one : (1 : ℝ) ≤ |(discr K : ℝ)| := mod_cast Int.one_le_abs (discr_ne_zero K)
  rw [rootDiscr_def, Int.cast_abs]
  exact one_le_rpow h_one (by positivity)

/-- If a positive integer `c` lies in the different of the number field `K`, then the root
discriminant of `K` lies between `1` and `c`. -/
lemma rootDiscr_mem_Icc {K : Type*} [Field K] [NumberField K] {c : ℕ} (hc : c ≠ 0)
    (h_mem : (c : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K)) : rootDiscr K ∈ Icc (1 : ℝ) c := by
  refine ⟨one_le_rootDiscr K, ?_⟩
  -- the norm of the different is `|discr K|`, and it divides the norm `c ^ [K : ℚ]` of `c`
  have h_dvd : (discr K).natAbs ∣ c ^ finrank ℚ K := by
    rw [← absNorm_differentIdeal K (𝓞 K), ← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h_mem)
  have h_le : |(discr K : ℝ)| ≤ (c : ℝ) ^ (finrank ℚ K : ℝ) := by
    rw [rpow_natCast, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Nat.le_of_dvd (by positivity) h_dvd
  rw [rootDiscr_def, Int.cast_abs, rpow_inv_le_iff_of_pos (by positivity) c.cast_nonneg
    (mod_cast finrank_pos)]
  exact h_le

/-- If real numbers `κ i`, indexed by a nonempty finite type, lie in `[1, exp L]`, then the mean of
their logarithms lies in `[0, L]`. -/
lemma sum_log_div_card_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → ℝ} {L : ℝ}
    (hκ : ∀ i : ι, κ i ∈ Icc 1 (exp L)) :
    (∑ i : ι, log (κ i)) / Fintype.card ι ∈ Icc 0 L := by
  have h_card : (0 : ℝ) < Fintype.card ι := mod_cast Fintype.card_pos
  have h_log (i : ι) : log (κ i) ∈ Icc 0 L := by
    obtain ⟨h_lower, h_upper⟩ := hκ i
    exact ⟨log_nonneg h_lower, (log_le_iff_le_exp (by positivity)).2 h_upper⟩
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (h_log i).1) h_card.le, ?_⟩
  rw [div_le_iff₀' h_card, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul Finset.univ _ L fun i _ ↦ (h_log i).2

/-- If `b = exp L` with `L ≥ 7`, `M` lies in `[b ^ 20, b ^ 22]` and `R` lies in `[1, b]`, then
`M R / 2π` lies in `[b ^ 19, b ^ 23]`; the bounds are stated for the logarithm. -/
lemma log_mul_div_two_pi_mem_Icc {M R L : ℝ} (hL : 7 ≤ L) (hM : M ∈ Icc (exp L ^ 20) (exp L ^ 22))
    (hR : R ∈ Icc 1 (exp L)) : log (M * R / (2 * π)) ∈ Icc (19 * L) (23 * L) := by
  obtain ⟨hM_lower, hM_upper⟩ := hM
  obtain ⟨hR_lower, hR_upper⟩ := hR
  have hM_pos : 0 < M := hM_lower.trans_lt' (by positivity)
  have h_pi_upper : 2 * π ≤ exp L := by linarith [pi_le_four, add_one_le_exp L]
  constructor
  · rw [le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    calc exp (19 * L) * (2 * π) ≤ exp (19 * L) * exp L := by gcongr
      _ = exp L ^ 20 * 1 := by
        rw [← exp_add, ← exp_nat_mul]
        ring_nf
      _ ≤ M * R := by gcongr
  · rw [log_le_iff_le_exp (by positivity)]
    calc M * R / (2 * π) ≤ M * R := div_le_self (by positivity) (by linarith [two_le_pi])
      _ ≤ exp L ^ 22 * exp L := by gcongr
      _ = exp (23 * L) := mod_cast (exp_nat_mul L 23).symm

/-- The bounds `m log b ≤ log N₋ ≤ 24 m log b` for `log N₋ = P.logLevelMin s m κ M L`, the logarithm
of `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`, where `b = exp L`. The parameters `P`
consist of a modulus `q₀` and a prime `d = P.d`. The index `s` selects the multiple `q₁ = P.q₁ s` of
`q₀` and the field `E = K(ζ_{q₁})` over `K = ℚ(√-d)`, whose infinite places form the type `P.Φ s`.
Further `κ̄` is the geometric mean of the weights `κ` over these places, and `rd_E` is the root
discriminant of `E`, which is at most `q₁ d`. The hypotheses are `L ≥ 7`, `m ≥ 2`, weights in
`[1, b]`, `M` in `[b ^ 20, b ^ 22]` and `q₁ d ≤ b`. -/
lemma Parameters.logLevelMin_mem_Icc {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) {s m M : ℕ} {κ : P.Φ s → ℕ} {L : ℝ}
    (hm : 2 ≤ m) (hL : 7 ≤ L) (hκ : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Icc 1 (exp L))
    (hM : (M : ℝ) ∈ Icc (exp L ^ 20) (exp L ^ 22))
    (h_diff_le : (P.diffBound s : ℕ) ≤ exp L) :
    P.logLevelMin s m κ M L ∈ Icc (m * L) (24 * m * L) := by
  have hm_real : (2 : ℝ) ≤ m := mod_cast hm
  have hm_sub : (0 : ℝ) ≤ m - 1 := by linarith
  have h_rootDiscr : rootDiscr (P.E s) ∈ Icc (1 : ℝ) (P.diffBound s : ℕ) :=
    rootDiscr_mem_Icc (NeZero.ne _) P.diffBound_mem_differentIdeal
  set logMean : ℝ := (∑ τ : P.Φ s, log (κ τ)) / Fintype.card (P.Φ s)
  set logScaled : ℝ := log (M * rootDiscr (P.E s) / (2 * π))
  obtain ⟨h_mean_lower, h_mean_upper⟩ : logMean ∈ Icc 0 L := sum_log_div_card_mem_Icc hκ
  obtain ⟨h_scaled_lower, h_scaled_upper⟩ : logScaled ∈ Icc (19 * L) (23 * L) :=
    log_mul_div_two_pi_mem_Icc hL hM (Icc_subset_Icc_right h_diff_le h_rootDiscr)
  change m * logMean + (m - 1) * logScaled - 15 / 2 * L ∈ Icc (m * L) (24 * m * L)
  constructor
  · calc m * L ≤ m * 0 + (m - 1) * (19 * L) - 15 / 2 * L := by nlinarith
      _ ≤ m * logMean + (m - 1) * logScaled - 15 / 2 * L := by gcongr
  · calc m * logMean + (m - 1) * logScaled - 15 / 2 * L
      _ ≤ m * L + (m - 1) * (23 * L) - 15 / 2 * L := by gcongr
      _ ≤ 24 * m * L := by linarith

end New

end

import New.Derivatives.Vacuum.YuanZhangHeights
import New.Derivatives.Field.PrimeDecomposition
import New.Reduction.Zeros.PrimeError
import New.Reduction.Zeros.HeckeThetaFold

/-!
# Analytic Dedekind Zeta Factorization and Completed L-Function Forms of `ERH.YuanZhangAveraged`

Establishes the exact analytic L-function prerequisites for Yuan–Zhang Theorem 1.1
(`ERH.YuanZhangAveraged`, `HeckeThetaFold.lean:5255`) unconditionally for **EVERY** totally real
number field `k` and **EVERY** `P : New.Parameters k`:

1. **§1 — Exact Global Dedekind Zeta Factorization (`P.F = k(√−δ)`):**
   * `New.Parameters.entireRayHeckeL_F_eq_mul_quadChar`: for EVERY `s : ℂ`,
     `New.entireRayHeckeL P.F (New.normRayClassChar P.F 1) s = New.entireRayHeckeL k (New.normRayClassChar k 1) s * New.entireRayHeckeL k P.quadChar s`
     (exact on ALL of `ℂ`, with ZERO missing finite-place Euler factors — covering split, inert,
     dyadic `q ∣ 2`, base-ramified `q ∣ discr k`, and the unique ramified prime `q = (P.δ)`).
   * `New.Parameters.entireRayHeckeL_quadChar_at_one_ne_zero`,
     `New.Parameters.entireRayHeckeL_quadChar_ofReal_im_eq_zero`,
     `New.Parameters.entireRayHeckeL_quadChar_at_one_pos` (`0 < (L(1, P.quadChar)).re`).
   * `New.Parameters.logDeriv_entireRayHeckeL_quadChar_at_one_eq_sub` and
     `New.Parameters.colmezConst_eq_sub_logDeriv_zeta`: expresses `(L'/L)(1, P.quadChar)` and
     `P.colmezConst` directly as the logarithmic derivative difference of `(s - 1) ζ_{P.F}(s)`
     and `(s - 1) ζ_k(s)` at `s = 1`.

2. **§2 — Completed Quadratic Hecke L-Function `P.completedQuadL` and Equivalent Analytic Forms of
   `ERH.YuanZhangAveraged`:**
   * `New.Parameters.completedQuadL`: `Λ(s, P.quadChar) = (|discr k| * P.d)^(s/2) * Γ_ℝ(s + 1)^[k:ℚ] * L(s, P.quadChar)`.
   * `New.Parameters.completedQuadL_functionalEq`, `New.Parameters.entireRayHeckeL_quadChar_at_zero_ne_zero`,
     `New.Parameters.logDeriv_completedQuadL_zero_eq_neg_one`.
   * `New.Parameters.logDeriv_Gammaℝ_one`, `New.Parameters.logDeriv_Gammaℝ_two`,
     `New.Parameters.logDeriv_completedQuadL_zero`, `New.Parameters.logDeriv_completedQuadL_one`.
   * `ERH.yuanZhangAveraged_rhs_eq_completedLogDeriv_zero`,
     `ERH.yuanZhangAveraged_rhs_eq_completedLogDeriv_one`,
     `ERH.yuanZhangAveraged_rhs_eq_zeta_logDeriv_sub`, and direct constructors
     `ERH.yuanZhangAveraged_of_completedLogDeriv_zero`,
     `ERH.yuanZhangAveraged_of_completedLogDeriv_one`,
     `ERH.yuanZhangAveraged_of_zeta_logDeriv_sub`.

**Next consumer:** `ERH.YuanZhangAveraged` (`HeckeThetaFold.lean:5255`),
`EndpointInputs.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean:555`),
Team E T4 (`#1859`, averaged Colmez §§5–9 incoherent Eisenstein constant-term derivative),
and Team CONJUGATE DATUM's aggregator (`ConjugateAll.lean`).
-/

noncomputable section

open Complex Filter Real Set Topology NumberField IsDedekindDomain
open scoped Classical

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ## §1. Exact Global Dedekind Zeta Factorization for `P.F = k(√−δ)` -/

/-- For any number field `K`, `New.normRayClassChar K 1` is principal. -/
lemma isPrincipal_normRayClassChar_one (K : Type) [Field K] [NumberField K] :
    (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)).IsPrincipal := by
  intro I hI _
  rw [New.normRayClassChar_apply, ite_eq_right hI]
  exact MulChar.one_apply (isUnit_of_subsingleton _)

/-- The finite place of `k` lying below a finite place `w : FinPlace P.F`. -/
def placeBelowK (P : Parameters k) (w : FinPlace P.F) : FinPlace k :=
  let ι := algebraMap (𝓞 k) (𝓞 P.F)
  ⟨w.asIdeal.comap ι, w.isPrime.comap ι, by
    intro hbot
    have hmem : (w.asIdeal.absNorm : 𝓞 k) ∈ w.asIdeal.comap ι := by
      rw [Ideal.mem_comap, map_natCast]
      exact Ideal.absNorm_mem w.asIdeal
    rw [hbot, Ideal.mem_bot] at hmem
    exact (zero_lt_one.trans w.one_lt_q).ne' (Nat.cast_eq_zero.1 hmem)⟩

@[simp]
lemma placeBelowK_asIdeal (P : Parameters k) (w : FinPlace P.F) :
    (P.placeBelowK w).asIdeal = w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) := rfl

/-- Characterization of the fiber of `P.placeBelowK` over `q : FinPlace k`:
`P.placeBelowK w = q ↔ q.asIdeal.map (algebraMap (𝓞 k) (𝓞 P.F)) ≤ w.asIdeal`. -/
lemma placeBelowK_eq_iff (P : Parameters k) (w : FinPlace P.F) (q : FinPlace k) :
    P.placeBelowK w = q ↔ q.asIdeal.map (algebraMap (𝓞 k) (𝓞 P.F)) ≤ w.asIdeal := by
  let ι := algebraMap (𝓞 k) (𝓞 P.F)
  constructor
  · intro h
    rw [Ideal.map_le_iff_le_comap, ← placeBelowK_asIdeal, h]
  · intro hle
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [placeBelowK_asIdeal]
    have hle' : q.asIdeal ≤ w.asIdeal.comap ι := Ideal.map_le_iff_le_comap.1 hle
    have hne_top : w.asIdeal.comap ι ≠ ⊤ := fun htop ↦
      w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
        (by simpa using (Ideal.eq_top_iff_one _).1 htop))
    exact (q.isMaximal.eq_of_le hne_top hle').symm

/-- Exact fiber description of `P.placeBelowK` over every prime `q : FinPlace k` (including
dyadic primes `q ∣ 2`, base-ramified primes `q ∣ discr k`, and `q = (P.δ)`):
* if `P.quadChar q = 0`: unique `w` with `w.q = q.q`;
* if `P.quadChar q = 1`: exact two distinct `w₁ ≠ w₂` with `w₁.q = w₂.q = q.q`;
* if `P.quadChar q = -1`: unique `w` with `w.q = q.q ^ 2`. -/
lemma fiber_placeBelowK_cases (P : Parameters k) (q : FinPlace k) :
    (P.quadChar q.asIdeal = 0 ∧
      ∃ w : FinPlace P.F, w.q = q.q ∧
        ∀ u : FinPlace P.F, P.placeBelowK u = q ↔ u = w) ∨
    (P.quadChar q.asIdeal = 1 ∧
      ∃ w₁ w₂ : FinPlace P.F, w₁ ≠ w₂ ∧ w₁.q = q.q ∧ w₂.q = q.q ∧
        ∀ u : FinPlace P.F, P.placeBelowK u = q ↔ u = w₁ ∨ u = w₂) ∨
    (P.quadChar q.asIdeal = -1 ∧
      ∃ w : FinPlace P.F, w.q = q.q ^ 2 ∧
        ∀ u : FinPlace P.F, P.placeBelowK u = q ↔ u = w) := by
  let ι := algebraMap (𝓞 k) (𝓞 P.F)
  rcases P.quadChar_prime_values q with h0 | h1 | hm1
  · left
    obtain ⟨w, hw⟩ := (P.quadChar_eq_zero_iff_ramified q).1 h0
    have hw_q : w.q = q.q := by
      have hsq : w.q ^ 2 = q.q ^ 2 := by
        change w.asIdeal.absNorm ^ 2 = q.asIdeal.absNorm ^ 2
        rw [← map_pow, ← hw, P.absNorm_map_F]
      nlinarith
    refine ⟨h0, w, hw_q, fun u ↦ ?_⟩
    rw [placeBelowK_eq_iff, hw]
    constructor
    · intro hle
      have hle' : w.asIdeal ≤ u.asIdeal := u.isPrime.le_of_pow_le hle
      exact IsDedekindDomain.HeightOneSpectrum.ext
        (w.isMaximal.eq_of_le u.isPrime.ne_top hle').symm
    · rintro rfl
      exact Ideal.pow_le_self two_ne_zero
  · right; left
    obtain ⟨w₁, w₂, hne, hmul⟩ := (P.quadChar_eq_one_iff_splits q).1 h1
    have hnorm_prod : w₁.q * w₂.q = q.q ^ 2 := by
      change w₁.asIdeal.absNorm * w₂.asIdeal.absNorm = q.asIdeal.absNorm ^ 2
      rw [← map_mul, ← hmul, P.absNorm_map_F]
    have hw1_comap : w₁.asIdeal.comap ι = q.asIdeal := by
      have := (placeBelowK_eq_iff P w₁ q).2 (hmul ▸ Ideal.mul_le_left)
      exact congrArg HeightOneSpectrum.asIdeal this
    have hw1_q : w₁.q = q.q := by
      rcases P.map_eq_or_exists_map_eq_mul hw1_comap with ⟨heq, _⟩ | ⟨_, _, hq1, _, _⟩
      · exfalso
        have hm1' := (P.quadChar_eq_neg_one_iff_inert q).2 (heq ▸ w₁.isPrime)
        rw [h1] at hm1'; norm_num at hm1'
      · exact hq1
    have hw2_q : w₂.q = q.q := by
      have hpos : 0 < q.q := zero_lt_one.trans q.one_lt_q
      rw [hw1_q, sq] at hnorm_prod
      exact Nat.eq_of_mul_eq_mul_left hpos hnorm_prod
    refine ⟨h1, w₁, w₂, hne, hw1_q, hw2_q, fun u ↦ ?_⟩
    rw [placeBelowK_eq_iff, hmul]
    constructor
    · intro hle
      rcases u.isPrime.mul_le.1 hle with hle1 | hle2
      · left
        exact IsDedekindDomain.HeightOneSpectrum.ext
          (w₁.isMaximal.eq_of_le u.isPrime.ne_top hle1).symm
      · right
        exact IsDedekindDomain.HeightOneSpectrum.ext
          (w₂.isMaximal.eq_of_le u.isPrime.ne_top hle2).symm
    · rintro (rfl | rfl)
      · exact Ideal.mul_le_left
      · exact Ideal.mul_le_right
  · right; right
    have hprime : (q.asIdeal.map ι).IsPrime := (P.quadChar_eq_neg_one_iff_inert q).1 hm1
    have hne_bot : q.asIdeal.map ι ≠ ⊥ := by
      intro hbot
      have h0 := congrArg Ideal.absNorm hbot
      rw [P.absNorm_map_F, Ideal.absNorm_bot] at h0
      exact (pow_ne_zero 2 (zero_lt_one.trans q.one_lt_q).ne') h0
    let w : FinPlace P.F := ⟨q.asIdeal.map ι, hprime, hne_bot⟩
    have hw_q : w.q = q.q ^ 2 := P.absNorm_map_F q.asIdeal
    refine ⟨hm1, w, hw_q, fun u ↦ ?_⟩
    rw [placeBelowK_eq_iff]
    constructor
    · intro hle
      exact IsDedekindDomain.HeightOneSpectrum.ext
        (w.isMaximal.eq_of_le u.isPrime.ne_top hle).symm
    · rintro rfl
      exact le_rfl

/-- **Exact Global Dedekind Zeta Factorization for `P.F = k(√−δ)` (`∀ k` totally real, `∀ s : ℂ`):**
`New.entireRayHeckeL P.F (New.normRayClassChar P.F 1) s = New.entireRayHeckeL k (New.normRayClassChar k 1) s * New.entireRayHeckeL k P.quadChar s`.
Holds on ALL of `ℂ` with ZERO missing finite-place Euler factors (covering split, inert, dyadic
`q ∣ 2`, base-ramified `q ∣ discr k`, and `q = (P.δ)`). -/
theorem entireRayHeckeL_F_eq_mul_quadChar (P : Parameters k) (s : ℂ) :
    New.entireRayHeckeL P.F (New.normRayClassChar P.F (1 : DirichletCharacter ℂ 1)) s =
      New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1)) s *
        New.entireRayHeckeL k P.quadChar s := by
  have hmF : Ideal.span {((1 : ℕ) : 𝓞 P.F)} ≠ ⊥ := by simp
  have hmk : Ideal.span {((1 : ℕ) : 𝓞 k)} ≠ ⊥ := by simp
  have hmδ : Ideal.span {P.δ} ≠ ⊥ := P.isPrime_span_δ.2.1
  obtain ⟨LF, hLF_ent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt P.F hmF
    (New.normRayClassChar P.F (1 : DirichletCharacter ℂ 1))
  obtain ⟨Lk, hLk_ent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt k hmk
    (New.normRayClassChar k (1 : DirichletCharacter ℂ 1))
  obtain ⟨Lη, hLη_ent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt k hmδ P.quadChar
  have hLF_eq : New.entireRayHeckeL P.F (New.normRayClassChar P.F (1 : DirichletCharacter ℂ 1)) = LF :=
    New.entireRayHeckeL_eq_of_isEntireRayHeckeL hLF_ent
  have hLk_eq : New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1)) = Lk :=
    New.entireRayHeckeL_eq_of_isEntireRayHeckeL hLk_ent
  have hLη_eq : New.entireRayHeckeL k P.quadChar = Lη :=
    New.entireRayHeckeL_eq_of_isEntireRayHeckeL hLη_ent
  rw [hLF_eq, hLk_eq, hLη_eq]
  -- Check equality on all real `x > 1`, then extend to all `s : ℂ` by identity theorem.
  have h_real (x : ℝ) (hx : 1 < x) : LF (x : ℂ) = Lk (x : ℂ) * Lη (x : ℂ) := by
    have hx_re : 1 < (x : ℂ).re := by simpa using hx
    have hη_le : ∀ I : Ideal (𝓞 k), ‖P.quadChar I‖ ≤ 1 :=
      New.norm_rayClassChar_le_one k hmδ P.quadChar
    have h1F := hLF_ent.eq_exp_neg_tsum_log_norm hx_re
    have h1k := hLk_ent.eq_exp_neg_tsum_log_norm hx_re
    have h1η := hLη_ent.eq_exp_neg_tsum_log hη_le hx_re
    rw [h1F, h1k, h1η,
      ite_eq_left (isPrincipal_normRayClassChar_one P.F),
      ite_eq_left (isPrincipal_normRayClassChar_one k),
      ite_eq_right P.quadChar_not_isPrincipal, one_mul, mul_assoc, ← Complex.exp_add, ← neg_add]
    refine congrArg (fun z : ℂ ↦ ((x : ℂ) - 1) * Complex.exp (-z)) ?_
    have hsum_F : Summable fun w : FinPlace P.F ↦
        Complex.log (1 + -((1 : DirichletCharacter ℂ 1) w.q * (w.q : ℂ) ^ (-(x : ℂ)))) :=
      New.summable_log_one_add_neg_mul_cpow_of_norm_le_one
        (fun w ↦ (1 : DirichletCharacter ℂ 1).norm_le_one w.q) hx
    have hsum_k : Summable fun q : FinPlace k ↦
        Complex.log (1 + -((1 : DirichletCharacter ℂ 1) q.q * (q.q : ℂ) ^ (-(x : ℂ)))) :=
      New.summable_log_one_add_neg_mul_cpow_of_norm_le_one
        (fun q ↦ (1 : DirichletCharacter ℂ 1).norm_le_one q.q) hx
    have hsum_η : Summable fun q : FinPlace k ↦
        Complex.log (1 + -(P.quadChar q.asIdeal * (q.q : ℂ) ^ (-(x : ℂ)))) :=
      New.summable_log_one_add_neg_mul_cpow_of_norm_le_one (fun q ↦ hη_le q.asIdeal) hx
    rw [← (hsum_F.hasSum.tsum_fiberwise P.placeBelowK).tsum_eq, ← hsum_k.tsum_add hsum_η]
    refine tsum_congr fun q ↦ ?_
    have h1_val : ∀ n : ℕ, (1 : DirichletCharacter ℂ 1) n = 1 := fun n ↦
      MulChar.one_apply (isUnit_of_subsingleton _)
    have hq_pos : (0 : ℝ) < q.q := Nat.cast_pos.2 (zero_lt_one.trans q.one_lt_q)
    have hq_gt1 : (1 : ℝ) < q.q := mod_cast q.one_lt_q
    have hq_rpow_lt1 : (q.q : ℝ) ^ (-x) < 1 := by
      rw [Real.rpow_neg hq_pos.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq_gt1 (zero_lt_one.trans hx))
    have hq_rpow_pos : 0 < (q.q : ℝ) ^ (-x) := Real.rpow_pos_of_pos hq_pos (-x)
    have hq_cpow : ((q.q : ℂ) ^ (-(x : ℂ))) = (((q.q : ℝ) ^ (-x) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hq_pos.le]
    rcases P.fiber_placeBelowK_cases q with
      ⟨h0, w, hw_q, hfib⟩ | ⟨h1, w₁, w₂, hne, hw1_q, hw2_q, hfib⟩ | ⟨hm1, w, hw_q, hfib⟩
    · -- Case 1: ramified (`P.quadChar q = 0`), unique `w` with `w.q = q.q`.
      rw [tsum_eq_single (⟨w, (hfib w).2 rfl⟩ : P.placeBelowK ⁻¹' {q}) fun u hu ↦
        (hu (Subtype.ext ((hfib u.1).1 u.2))).elim]
      simp only [h1_val, one_mul, hw_q, h0, zero_mul, neg_zero, add_zero, Complex.log_one]
    · -- Case 2: split (`P.quadChar q = 1`), exact two distinct `w₁ ≠ w₂` with `w₁.q = w₂.q = q.q`.
      let S : Finset (P.placeBelowK ⁻¹' {q}) := {⟨w₁, (hfib w₁).2 (Or.inl rfl)⟩, ⟨w₂, (hfib w₂).2 (Or.inr rfl)⟩}
      have hS_univ : ∀ u : P.placeBelowK ⁻¹' {q}, u ∈ S := fun ⟨u, hu⟩ ↦ by
        rcases (hfib u).1 hu with rfl | rfl <;> simp [S]
      have hne_sub : (⟨w₁, (hfib w₁).2 (Or.inl rfl)⟩ : P.placeBelowK ⁻¹' {q}) ≠
          ⟨w₂, (hfib w₂).2 (Or.inr rfl)⟩ := fun h ↦ hne (congrArg Subtype.val h)
      rw [tsum_eq_sum (s := S) fun u hu ↦ (hu (hS_univ u)).elim,
        Finset.sum_pair hne_sub]
      simp only [h1_val, one_mul, hw1_q, hw2_q, h1]
    · -- Case 3: inert (`P.quadChar q = -1`), unique `w` with `w.q = q.q ^ 2`.
      rw [tsum_eq_single (⟨w, (hfib w).2 rfl⟩ : P.placeBelowK ⁻¹' {q}) fun u hu ↦
        (hu (Subtype.ext ((hfib u.1).1 u.2))).elim]
      simp only [h1_val, one_mul, hw_q, hm1, neg_one_mul, neg_neg]
      have hsq_cpow : (((q.q ^ 2 : ℕ) : ℂ) ^ (-(x : ℂ))) = ((((q.q : ℝ) ^ (-x)) ^ 2 : ℝ) : ℂ) := by
        rw [Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow (pow_nonneg hq_pos.le 2)]
        congr 1
        rw [← Real.rpow_natCast (q.q : ℝ) 2, ← Real.rpow_mul hq_pos.le,
          ← Real.rpow_natCast ((q.q : ℝ) ^ (-x)) 2, ← Real.rpow_mul hq_pos.le, mul_comm]
      rw [hq_cpow, hsq_cpow]
      have h1sub_pos : 0 < 1 - (q.q : ℝ) ^ (-x) := by linarith
      have h1add_pos : 0 < 1 + (q.q : ℝ) ^ (-x) := by linarith
      have hprod_eq : (1 : ℝ) + -((q.q : ℝ) ^ (-x)) ^ 2 =
          (1 + -(q.q : ℝ) ^ (-x)) * (1 + (q.q : ℝ) ^ (-x)) := by ring
      have h1' : (1 : ℂ) + -((((q.q : ℝ) ^ (-x)) ^ 2 : ℝ) : ℂ) =
          (((1 + -((q.q : ℝ) ^ (-x)) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      have h2' : (1 : ℂ) + -(((q.q : ℝ) ^ (-x) : ℝ) : ℂ) =
          (((1 + -(q.q : ℝ) ^ (-x) : ℝ) : ℂ)) := by push_cast; ring
      have h3' : (1 : ℂ) + (((q.q : ℝ) ^ (-x) : ℝ) : ℂ) =
          (((1 + (q.q : ℝ) ^ (-x) : ℝ) : ℂ)) := by push_cast; ring
      rw [h1', h2', h3',
        ← Complex.ofReal_log (by nlinarith : 0 ≤ 1 + -((q.q : ℝ) ^ (-x)) ^ 2),
        ← Complex.ofReal_log (by linarith : 0 ≤ 1 + -(q.q : ℝ) ^ (-x)),
        ← Complex.ofReal_log (by linarith : 0 ≤ 1 + (q.q : ℝ) ^ (-x)),
        ← Complex.ofReal_add, hprod_eq, Real.log_mul (by linarith) (by linarith)]
  -- Extend from real `x > 1` to all `s : ℂ` by the identity theorem for entire functions.
  have h_freq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), LF z = Lk z * Lη z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hU
    let x : ℝ := 2 + min (1 / 2) (δ / 2)
    have hpos : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
    have hx_gt : 1 < x := by linarith
    have h_ne : (x : ℂ) ≠ 2 := by exact_mod_cast (show x ≠ 2 by linarith)
    have h_dist : dist (x : ℂ) 2 < δ := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.dist_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, show x - 2 = min (1 / 2) (δ / 2) by simp [x],
        abs_of_pos hpos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    exact ⟨(x : ℂ), hδ_sub ⟨h_dist, h_ne⟩, h_real x hx_gt⟩
  have h_eqOn : Set.EqOn LF (fun z ↦ Lk z * Lη z) Set.univ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (hLF_ent.1.differentiableOn.analyticOnNhd isOpen_univ)
      ((hLk_ent.1.mul hLη_ent.1).differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) h_freq
  exact h_eqOn (Set.mem_univ s)

/-- Residue-ratio form of the Dedekind zeta factorization at `s = 1`. -/
lemma entireRayHeckeL_F_at_one_eq_mul (P : Parameters k) :
    New.entireRayHeckeL P.F (New.normRayClassChar P.F (1 : DirichletCharacter ℂ 1)) 1 =
      New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1)) 1 *
        New.entireRayHeckeL k P.quadChar 1 :=
  P.entireRayHeckeL_F_eq_mul_quadChar 1

/-- Nonvanishing of `L(1, P.quadChar)` (and all `Re s > 31 / 32`). -/
lemma entireRayHeckeL_quadChar_at_one_ne_zero (P : Parameters k) :
    New.entireRayHeckeL k P.quadChar 1 ≠ 0 :=
  New.entireRayHeckeL_ne_zero_of_re_gt k P.isPrime_span_δ.2.1 P.quadChar (by norm_num)

/-- Real-valuedness of `P.quadChar` on every ideal of `𝓞 k`. -/
lemma quadChar_im_eq_zero (P : Parameters k) (I : Ideal (𝓞 k)) :
    (P.quadChar I).im = 0 := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    have h0 : P.quadChar ⊥ = 0 := (P.quadChar.eq_zero_iff' ⊥).2 (Or.inl rfl)
    simp [h0]
  | h₂ u hu =>
    have hu1 : u = ⊤ := Ideal.isUnit_iff.1 hu
    rw [hu1, P.quadChar.map_top', Complex.one_im]
  | h₃ J Q hJ_ne hQ ih =>
    have hQ_prime : Q.IsPrime := Ideal.isPrime_of_prime hQ
    let q : New.FinPlace k := ⟨Q, hQ_prime, hQ.ne_zero⟩
    rw [P.quadChar.map_mul', Complex.mul_im, P.quadChar_prime_im q, ih]
    ring

/-- For every real `x : ℝ`, `New.entireRayHeckeL k P.quadChar x` is real. -/
theorem entireRayHeckeL_quadChar_ofReal_im_eq_zero (P : Parameters k) (x : ℝ) :
    (New.entireRayHeckeL k P.quadChar (x : ℂ)).im = 0 := by
  have hmδ : Ideal.span {P.δ} ≠ ⊥ := P.isPrime_span_δ.2.1
  obtain ⟨Lη, hLη_ent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt k hmδ P.quadChar
  have hLη_eq : New.entireRayHeckeL k P.quadChar = Lη :=
    New.entireRayHeckeL_eq_of_isEntireRayHeckeL hLη_ent
  rw [hLη_eq]
  -- Consider `g z = starRingEnd ℂ (Lη (starRingEnd ℂ z))`, which is entire and agrees with `Lη` on real `t > 1`.
  let g : ℂ → ℂ := fun z ↦ (starRingEnd ℂ) (Lη ((starRingEnd ℂ) z))
  have hg_diff : Differentiable ℂ g := fun z ↦ by
    have h1 := (hLη_ent.1 ((starRingEnd ℂ) z)).hasDerivAt
    have h_conj_zero : Tendsto (fun t : ℂ ↦ (starRingEnd ℂ) t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds |> fun h ↦ by simpa using h)
        (eventually_nhdsWithin_of_forall fun t ht ↦ by simpa using ht)
    have h2 : HasDerivAt g ((starRingEnd ℂ) (deriv Lη ((starRingEnd ℂ) z))) z := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at h1 ⊢
      have h_lim := (Complex.continuous_conj.tendsto _).comp (h1.comp h_conj_zero)
      refine h_lim.congr fun t ↦ ?_
      simp only [Function.comp_apply, g, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    exact h2.differentiableAt
  have h_real_gt (t : ℝ) (ht : 1 < t) : Lη (t : ℂ) = g (t : ℂ) := by
    have h_conj : (starRingEnd ℂ) (Lη (t : ℂ)) = Lη (t : ℂ) := by
      rw [hLη_ent.2 (t : ℂ) (by simpa using ht), ite_eq_right P.quadChar_not_isPrincipal, one_mul,
        Complex.conj_tsum]
      refine tsum_congr fun I ↦ ?_
      by_cases hI : I = ⊥
      · have h0 : P.quadChar ⊥ = 0 := (P.quadChar.eq_zero_iff' ⊥).2 (Or.inl rfl)
        simp [hI, h0]
      · have hN_pos : (0 : ℝ) < I.absNorm := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
        have hcpow : ((I.absNorm : ℂ) ^ (-(t : ℂ))) = (((I.absNorm : ℝ) ^ (-t) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hN_pos.le]
        rw [map_mul, Complex.conj_eq_iff_im.2 (P.quadChar_im_eq_zero I), hcpow, Complex.conj_ofReal]
    simpa [g] using h_conj.symm
  have h_freq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), Lη z = g z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hU
    let t : ℝ := 2 + min (1 / 2) (δ / 2)
    have hpos : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
    have ht_gt : 1 < t := by linarith
    have h_ne : (t : ℂ) ≠ 2 := by exact_mod_cast (show t ≠ 2 by linarith)
    have h_dist : dist (t : ℂ) 2 < δ := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.dist_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, show t - 2 = min (1 / 2) (δ / 2) by simp [t],
        abs_of_pos hpos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    exact ⟨(t : ℂ), hδ_sub ⟨h_dist, h_ne⟩, h_real_gt t ht_gt⟩
  have h_all : Lη (x : ℂ) = g (x : ℂ) :=
    (AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (hLη_ent.1.differentiableOn.analyticOnNhd isOpen_univ)
      (hg_diff.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) h_freq) (Set.mem_univ (x : ℂ))
  have hstar : (starRingEnd ℂ) (Lη (x : ℂ)) = Lη (x : ℂ) := by simpa [g] using h_all.symm
  exact Complex.conj_eq_iff_im.1 hstar

/-- Strict positivity of `L(1, P.quadChar)` (every totally real `k`, every `P : Parameters k`):
proved via the real Euler product on `(1, ∞)`, continuity, nonvanishing on `[1, ∞)`, and IVT. -/
theorem entireRayHeckeL_quadChar_at_one_pos (P : Parameters k) :
    0 < (New.entireRayHeckeL k P.quadChar 1).re := by
  have hmδ : Ideal.span {P.δ} ≠ ⊥ := P.isPrime_span_δ.2.1
  obtain ⟨Lη, hLη_ent, hLη_nz⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt k hmδ P.quadChar
  have hLη_eq : New.entireRayHeckeL k P.quadChar = Lη :=
    New.entireRayHeckeL_eq_of_isEntireRayHeckeL hLη_ent
  rw [hLη_eq]
  let f : ℝ → ℝ := fun t ↦ (Lη (t : ℂ)).re
  have hf_cont : Continuous f := Complex.continuous_re.comp (hLη_ent.1.continuous.comp Complex.continuous_ofReal)
  have hf_two_pos : 0 < f 2 := by
    have hη_le : ∀ I : Ideal (𝓞 k), ‖P.quadChar I‖ ≤ 1 :=
      New.norm_rayClassChar_le_one k hmδ P.quadChar
    have h2 := hLη_ent.eq_exp_neg_tsum_log hη_le (s := ((2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; norm_num)
    rw [ite_eq_right P.quadChar_not_isPrincipal, one_mul] at h2
    have hsum_im : (∑' v : FinPlace k, Complex.log (1 + -(P.quadChar v.asIdeal * (v.q : ℂ) ^ (-((2 : ℝ) : ℂ))))).im = 0 := by
      have hterm_im (v : FinPlace k) :
          (Complex.log (1 + -(P.quadChar v.asIdeal * (v.q : ℂ) ^ (-((2 : ℝ) : ℂ))))).im = 0 := by
        have hq_pos : (0 : ℝ) < v.q := Nat.cast_pos.2 (zero_lt_one.trans v.one_lt_q)
        have hq_gt1 : (1 : ℝ) < v.q := mod_cast v.one_lt_q
        have hq_inv : (v.q : ℝ) ^ (-(2 : ℝ)) < 1 := by
          rw [Real.rpow_neg hq_pos.le]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq_gt1 (by norm_num))
        have hq_nonneg : 0 ≤ (v.q : ℝ) ^ (-(2 : ℝ)) := Real.rpow_nonneg hq_pos.le _
        have hcpow : ((v.q : ℂ) ^ (-((2 : ℝ) : ℂ))) = (((v.q : ℝ) ^ (-(2 : ℝ)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hq_pos.le]
        have hre_pos : 0 < (1 + -(P.quadChar v.asIdeal * (v.q : ℂ) ^ (-((2 : ℝ) : ℂ)))).re := by
          rw [hcpow]
          rcases P.quadChar_prime_values v with hv | hv | hv
          · rw [hv]; simp
          · rw [hv, one_mul, Complex.add_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re]
            linarith
          · rw [hv, neg_one_mul, neg_neg, Complex.add_re, Complex.one_re, Complex.ofReal_re]
            linarith
        have him_0 : (1 + -(P.quadChar v.asIdeal * (v.q : ℂ) ^ (-((2 : ℝ) : ℂ)))).im = 0 := by
          rw [hcpow]
          rcases P.quadChar_prime_values v with hv | hv | hv
          · rw [hv]; simp
          · rw [hv, one_mul, Complex.add_im, Complex.one_im, Complex.neg_im, Complex.ofReal_im]; ring
          · rw [hv, neg_one_mul, neg_neg, Complex.add_im, Complex.one_im, Complex.ofReal_im]; ring
        have hcast : 1 + -(P.quadChar v.asIdeal * (v.q : ℂ) ^ (-((2 : ℝ) : ℂ))) =
            (((1 + -(P.quadChar v.asIdeal * (v.q : ℂ) ^ (-((2 : ℝ) : ℂ)))).re : ℝ) : ℂ) :=
          Complex.ext rfl (by rw [Complex.ofReal_im]; exact him_0)
        rw [hcast, ← Complex.ofReal_log hre_pos.le, Complex.ofReal_im]
      have hsum := New.summable_log_one_add_neg_mul_cpow_of_norm_le_one (fun v ↦ hη_le v.asIdeal) (by norm_num : (1 : ℝ) < 2)
      rw [Complex.im_tsum hsum, tsum_congr hterm_im, tsum_zero]
    dsimp only [f]
    rw [h2, Complex.exp_re, Complex.neg_im, hsum_im, neg_zero, Real.cos_zero, mul_one]
    exact Real.exp_pos _
  have hf_ne_zero : ∀ t ∈ Set.Icc (1 : ℝ) 2, f t ≠ 0 := by
    intro t ht h0
    have hre_gt : (31 / 32 : ℝ) < (t : ℂ).re := by simp; linarith [ht.1]
    have him0 : (Lη (t : ℂ)).im = 0 := by
      rw [← hLη_eq]; exact P.entireRayHeckeL_quadChar_ofReal_im_eq_zero t
    exact hLη_nz (t : ℂ) hre_gt (Complex.ext (by simpa [f] using h0) him0)
  by_contra hle
  push Not at hle
  have hlt : f 1 < 0 := lt_of_le_of_ne hle (hf_ne_zero 1 ⟨le_rfl, by norm_num⟩)
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := ⟨hlt.le, hf_two_pos.le⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hf_cont.continuousOn hmem
  exact hf_ne_zero t ht hft

/-- Exact logarithmic-derivative factorization at `s = 1` (every totally real `k`):
`(L'/L)(1, P.quadChar) = (ζ_F*'/ζ_F*)(1) - (ζ_k*'/ζ_k*)(1)` where `ζ_K*(s) = (s - 1) ζ_K(s)`. -/
theorem logDeriv_entireRayHeckeL_quadChar_at_one_eq_sub (P : Parameters k) :
    logDeriv (New.entireRayHeckeL k P.quadChar) 1 =
      logDeriv (New.entireRayHeckeL P.F (New.normRayClassChar P.F (1 : DirichletCharacter ℂ 1))) 1 -
        logDeriv (New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1))) 1 := by
  have hmk : Ideal.span {((1 : ℕ) : 𝓞 k)} ≠ ⊥ := by simp
  have hmδ : Ideal.span {P.δ} ≠ ⊥ := P.isPrime_span_δ.2.1
  obtain ⟨Lk, hLk_ent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt k hmk
    (New.normRayClassChar k (1 : DirichletCharacter ℂ 1))
  obtain ⟨Lη, hLη_ent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt k hmδ P.quadChar
  have hLk_diff : Differentiable ℂ (New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1))) := by
    rw [New.entireRayHeckeL_eq_of_isEntireRayHeckeL hLk_ent]; exact hLk_ent.1
  have hLη_diff : Differentiable ℂ (New.entireRayHeckeL k P.quadChar) := by
    rw [New.entireRayHeckeL_eq_of_isEntireRayHeckeL hLη_ent]; exact hLη_ent.1
  have hLk_ne : New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1)) 1 ≠ 0 :=
    New.entireNormHeckeL_ne_zero_of_re_gt k (1 : DirichletCharacter ℂ 1) (by norm_num)
  have hLη_ne : New.entireRayHeckeL k P.quadChar 1 ≠ 0 := P.entireRayHeckeL_quadChar_at_one_ne_zero
  have hfun : New.entireRayHeckeL P.F (New.normRayClassChar P.F (1 : DirichletCharacter ℂ 1)) =
      fun s ↦ New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1)) s *
        New.entireRayHeckeL k P.quadChar s :=
    funext P.entireRayHeckeL_F_eq_mul_quadChar
  rw [hfun, logDeriv_fun_mul (x := (1 : ℂ)) hLk_ne hLη_ne (hLk_diff 1) (hLη_diff 1)]
  ring

/-- `P.colmezConst` expressed directly via the Dedekind zeta logarithmic derivatives of `P.F` and
`k` at `s = 1`. -/
theorem colmezConst_eq_sub_logDeriv_zeta (P : Parameters k) :
    P.colmezConst =
      Real.eulerMascheroniConstant -
        ((logDeriv (New.entireRayHeckeL P.F (New.normRayClassChar P.F (1 : DirichletCharacter ℂ 1))) 1).re -
         (logDeriv (New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1))) 1).re) /
          Module.finrank ℚ k := by
  rw [New.Parameters.colmezConst, P.logDeriv_entireRayHeckeL_quadChar_at_one_eq_sub, Complex.sub_re]

/-! ## §2. Completed Quadratic Hecke L-Function and Analytic Forms of `ERH.YuanZhangAveraged` -/

/-- Exact logarithmic derivative of `Complex.Gammaℝ` at `s = 1`:
`(Γ_ℝ' / Γ_ℝ)(1) = -(γ + log (4π)) / 2`. -/
lemma logDeriv_Gammaℝ_one :
    logDeriv Complex.Gammaℝ 1 =
      -(((Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) / 2 : ℝ) : ℂ) := by
  have hGamma_deriv_real {x : ℝ} (hx : 0 < x) {d : ℝ} (hd : HasDerivAt Real.Gamma d x) :
      HasDerivAt Complex.Gamma (d : ℂ) (x : ℂ) := by
    have hdiff : DifferentiableAt ℂ Complex.Gamma (x : ℂ) :=
      Complex.differentiableAt_Gamma (x : ℂ) fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcomp_C : HasDerivAt (fun t : ℝ ↦ Complex.Gamma (t : ℂ)) (deriv Complex.Gamma (x : ℂ)) x :=
      hdiff.hasDerivAt.comp_ofReal
    have hcomp_R : HasDerivAt (fun t : ℝ ↦ Complex.Gamma (t : ℂ)) (d : ℂ) x := by
      have h_eq : (fun t : ℝ ↦ Complex.Gamma (t : ℂ)) = fun t : ℝ ↦ ((Real.Gamma t : ℝ) : ℂ) :=
        funext fun t ↦ Complex.Gamma_ofReal t
      rw [h_eq]
      exact hd.ofReal_comp
    rw [← hcomp_C.unique hcomp_R]
    exact hdiff.hasDerivAt
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hG_ne : Complex.Gamma ((1 : ℂ) / 2) ≠ 0 := by
    rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by norm_num, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG_deriv : HasDerivAt (fun s : ℂ ↦ Complex.Gamma (s / 2))
      (((-Real.sqrt Real.pi * (Real.eulerMascheroniConstant + 2 * Real.log 2) : ℝ) : ℂ) * (1 / 2)) 1 := by
    have h1 : HasDerivAt (fun s : ℂ ↦ s / 2) (1 / 2 : ℂ) (1 : ℂ) := (hasDerivAt_id (1 : ℂ)).div_const 2
    have h2 := hGamma_deriv_real (x := 1 / 2) (by norm_num) Real.hasDerivAt_Gamma_one_half
    rw [show ((1 / 2 : ℝ) : ℂ) = (1 : ℂ) / 2 by norm_num] at h2
    exact HasDerivAt.comp (1 : ℂ) h2 h1
  have hpow_deriv : HasDerivAt (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2))
      ((Real.pi : ℂ) ^ (-(1 : ℂ) / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) 1 := by
    have h1 : HasDerivAt (fun s : ℂ ↦ -s / 2) (-1 / 2 : ℂ) (1 : ℂ) :=
      (hasDerivAt_id (1 : ℂ)).neg.div_const 2
    exact h1.const_cpow (Or.inl hpi_ne)
  have hGammaℝ_eq : Complex.Gammaℝ = fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) :=
    funext fun s ↦ Complex.Gammaℝ_def s
  have hpow_ne : (Real.pi : ℂ) ^ (-(1 : ℂ) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hpi_ne)
  rw [hGammaℝ_eq, logDeriv_fun_mul (x := (1 : ℂ)) hpow_ne hG_ne hpow_deriv.differentiableAt
    hG_deriv.differentiableAt, logDeriv_apply, logDeriv_apply, hpow_deriv.deriv, hG_deriv.deriv]
  rw [show (1 : ℂ) / 2 = (((1 / 2 : ℝ) : ℂ)) by norm_num, Complex.Gamma_ofReal,
    Real.Gamma_one_half_eq, ← Complex.ofReal_log Real.pi_pos.le]
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hlog4pi : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog4pi]
  push_cast
  field_simp [hpow_ne, hsqrt_ne]
  ring

/-- Exact logarithmic derivative of `Complex.Gammaℝ` at `s = 2`:
`(Γ_ℝ' / Γ_ℝ)(2) = -(γ + log π) / 2`. -/
lemma logDeriv_Gammaℝ_two :
    logDeriv Complex.Gammaℝ 2 =
      -(((Real.eulerMascheroniConstant + Real.log Real.pi) / 2 : ℝ) : ℂ) := by
  have hsum := New.logDeriv_Gammaℝ_one_add_two
  have h1 := logDeriv_Gammaℝ_one
  have hlog4pi : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_pos.ne'
  rw [hlog4pi] at h1
  rw [hlog2pi] at hsum
  push_cast at h1 hsum ⊢
  linear_combination hsum - h1

/-- The completed quadratic Hecke L-function of `P.F / k`:
`Λ(s, P.quadChar) = (|discr k| * P.d) ^ (s / 2) * Γ_ℝ(s + 1) ^ [k : ℚ] * L(s, P.quadChar)`. -/
def completedQuadL (P : Parameters k) (s : ℂ) : ℂ :=
  (((((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ) : ℝ) : ℂ) ^ (s / 2)) *
    Complex.Gammaℝ (s + 1) ^ Module.finrank ℚ k *
    New.entireRayHeckeL k P.quadChar s

private lemma differentiableAt_Gammaℝ_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ Complex.Gammaℝ w := by
  have hEq : Complex.Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) :=
    funext fun z ↦ Complex.Gammaℝ_def z
  rw [hEq]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) w :=
    (((hasDerivAt_id w).neg.div_const 2).const_cpow (Or.inl hpi_ne)).differentiableAt
  have hG : DifferentiableAt ℂ Complex.Gamma (w / 2) :=
    Complex.differentiableAt_Gamma (w / 2) fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z / 2)) w :=
    (hG.hasDerivAt.comp w ((hasDerivAt_id w).div_const 2)).differentiableAt
  exact h1.mul h2

/-- Exact completed functional equation for `P.completedQuadL` on `-1 < Re s < 2`:
`Λ(1 - s, P.quadChar) = c * Λ(s, P.quadChar)` with `‖c‖ = 1`. -/
theorem completedQuadL_functionalEq (P : Parameters k) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ s : ℂ, -1 < s.re → s.re < 2 → P.completedQuadL (1 - s) = c * P.completedQuadL s := by
  have h := New.completedFunctionalEq_of_totallyOdd k (Ideal.span {P.δ}) P.isPrime_span_δ.2.1
    P.quadChar
    (New.quadRayClassChar_isPrimitive k P.δ_totPos P.four_dvd_one_add_δ P.isPrime_span_δ.1)
    P.quadChar_not_isPrincipal
    P.quadChar_im_eq_zero
    (New.realSignFinset_quadRayClassChar_eq_univ k P.δ_totPos P.four_dvd_one_add_δ P.isPrime_span_δ.2.1)
  obtain ⟨c, hc, hfe⟩ := h
  have hD_eq : ((|NumberField.discr k| : ℤ) : ℝ) * ((Ideal.span {P.δ}).absNorm : ℝ) =
      ((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ) := by
    have hdk : ((|NumberField.discr k| : ℤ) : ℝ) = ((NumberField.discr k).natAbs : ℝ) := by
      rw [Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hdk]; rfl
  refine ⟨c, hc, fun s hs1 hs2 ↦ ?_⟩
  have h2s : (1 - s) + 1 = 2 - s := by ring
  have hs_eq := hfe s hs1 hs2
  rw [hD_eq] at hs_eq
  simpa [completedQuadL, h2s] using hs_eq

/-- `P.completedQuadL 1 ≠ 0`. -/
lemma completedQuadL_at_one_ne_zero (P : Parameters k) : P.completedQuadL 1 ≠ 0 := by
  have hD_pos : (0 : ℝ) < ((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ) :=
    mul_pos (Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k)))
      (Nat.cast_pos.2 P.d_prime.pos)
  have hD_ne : ((((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hD_pos.ne'
  refine mul_ne_zero (mul_ne_zero ?_ ?_) P.entireRayHeckeL_quadChar_at_one_ne_zero
  · exact Complex.cpow_ne_zero_iff.2 (Or.inl hD_ne)
  · exact pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))

/-- `P.completedQuadL 0 ≠ 0`. -/
lemma completedQuadL_at_zero_ne_zero (P : Parameters k) : P.completedQuadL 0 ≠ 0 := by
  obtain ⟨c, hc, hfe⟩ := P.completedQuadL_functionalEq
  have h01 := hfe 0 (by norm_num) (by norm_num)
  rw [sub_zero] at h01
  intro h0
  rw [h0, mul_zero] at h01
  exact P.completedQuadL_at_one_ne_zero h01

/-- Nonvanishing of `L(0, P.quadChar)` (every totally real `k`, every `P : Parameters k`). -/
theorem entireRayHeckeL_quadChar_at_zero_ne_zero (P : Parameters k) :
    New.entireRayHeckeL k P.quadChar 0 ≠ 0 := by
  intro h0
  have : P.completedQuadL 0 = 0 := by simp [completedQuadL, h0]
  exact P.completedQuadL_at_zero_ne_zero this

/-- Exact logarithmic derivative of `P.completedQuadL` at any `z : ℂ` with `-1 < z.re` and
`L(z, P.quadChar) ≠ 0`. -/
lemma logDeriv_completedQuadL_of_re_gt_neg_one (P : Parameters k) {z : ℂ} (hz : -1 < z.re)
    (hL_ne : New.entireRayHeckeL k P.quadChar z ≠ 0) :
    logDeriv P.completedQuadL z =
      ((Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) / 2 : ℝ) : ℂ) +
        (Module.finrank ℚ k : ℂ) * logDeriv Complex.Gammaℝ (z + 1) +
        logDeriv (New.entireRayHeckeL k P.quadChar) z := by
  set D : ℝ := ((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ) with hD_def
  have hD_pos : 0 < D :=
    mul_pos (Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k)))
      (Nat.cast_pos.2 P.d_prime.pos)
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD_pos.ne'
  have hpow_deriv : HasDerivAt (fun w : ℂ ↦ (D : ℂ) ^ (w / 2))
      ((D : ℂ) ^ (z / 2) * Complex.log (D : ℂ) * (1 / 2)) z :=
    ((hasDerivAt_id z).div_const 2).const_cpow (Or.inl hD_ne)
  have hpow_ne : (D : ℂ) ^ (z / 2) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hD_ne)
  have hG_diff : DifferentiableAt ℂ Complex.Gammaℝ (z + 1) :=
    differentiableAt_Gammaℝ_of_re_pos (by simp; linarith)
  have hG_shift : HasDerivAt (fun w : ℂ ↦ Complex.Gammaℝ (w + 1)) (deriv Complex.Gammaℝ (z + 1)) z := by
    have hadd : HasDerivAt (fun w : ℂ ↦ w + 1) 1 z := (hasDerivAt_id z).add_const (1 : ℂ)
    have h1 := hG_diff.hasDerivAt.comp z hadd
    simpa [Function.comp_def] using h1
  have hG_comp : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gammaℝ (w + 1)) z :=
    hG_shift.differentiableAt
  have hG_ne : Complex.Gammaℝ (z + 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hGpow_ne : Complex.Gammaℝ (z + 1) ^ Module.finrank ℚ k ≠ 0 := pow_ne_zero _ hG_ne
  obtain ⟨Lη, hLη_ent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt k P.isPrime_span_δ.2.1 P.quadChar
  have hL_diff : DifferentiableAt ℂ (New.entireRayHeckeL k P.quadChar) z := by
    rw [New.entireRayHeckeL_eq_of_isEntireRayHeckeL hLη_ent]; exact hLη_ent.1 z
  have h_eq_fun : P.completedQuadL =
      fun w ↦ ((D : ℂ) ^ (w / 2) * Complex.Gammaℝ (w + 1) ^ Module.finrank ℚ k) *
        New.entireRayHeckeL k P.quadChar w := rfl
  have h_mul1 := logDeriv_fun_mul (x := z)
    (f := fun w : ℂ ↦ (D : ℂ) ^ (w / 2) * Complex.Gammaℝ (w + 1) ^ Module.finrank ℚ k)
    (g := New.entireRayHeckeL k P.quadChar)
    (mul_ne_zero hpow_ne hGpow_ne) hL_ne
    (hpow_deriv.differentiableAt.mul (hG_comp.pow _)) hL_diff
  have h_mul2 := logDeriv_fun_mul (x := z)
    (f := fun w : ℂ ↦ (D : ℂ) ^ (w / 2))
    (g := fun w : ℂ ↦ Complex.Gammaℝ (w + 1) ^ Module.finrank ℚ k)
    hpow_ne hGpow_ne hpow_deriv.differentiableAt (hG_comp.pow _)
  rw [h_eq_fun, h_mul1, h_mul2]
  have h_pow_ld : logDeriv (fun w : ℂ ↦ (D : ℂ) ^ (w / 2)) z =
      ((Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) / 2 : ℝ) : ℂ) := by
    rw [logDeriv_apply, hpow_deriv.deriv, ← Complex.ofReal_log hD_pos.le]
    field_simp [hpow_ne]
    rw [hD_def]
    push_cast
    ring
  have h_Gpow_ld : logDeriv (fun w : ℂ ↦ Complex.Gammaℝ (w + 1) ^ Module.finrank ℚ k) z =
      (Module.finrank ℚ k : ℂ) * logDeriv Complex.Gammaℝ (z + 1) := by
    have hpow := hG_shift.fun_pow (Module.finrank ℚ k)
    rw [logDeriv_apply, logDeriv_apply, hpow.deriv]
    have h_m : (Module.finrank ℚ k : ℕ) = (Module.finrank ℚ k - 1) + 1 :=
      (Nat.sub_add_cancel Module.finrank_pos).symm
    have hpow_succ : Complex.Gammaℝ (z + 1) ^ Module.finrank ℚ k =
        Complex.Gammaℝ (z + 1) ^ (Module.finrank ℚ k - 1) * Complex.Gammaℝ (z + 1) := by
      conv_lhs => rw [h_m, pow_succ]
    rw [hpow_succ]
    field_simp [hG_ne, pow_ne_zero (Module.finrank ℚ k - 1) hG_ne]
  rw [h_pow_ld, h_Gpow_ld]

/-- Exact symmetry `(Λ'/Λ)(0, P.quadChar) = -(Λ'/Λ)(1, P.quadChar)`. -/
theorem logDeriv_completedQuadL_zero_eq_neg_one (P : Parameters k) :
    logDeriv P.completedQuadL 0 = -logDeriv P.completedQuadL 1 := by
  obtain ⟨c, hc, hfe⟩ := P.completedQuadL_functionalEq
  have hc_ne : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc; norm_num at hc
  have h_ev : (fun w : ℂ ↦ P.completedQuadL (1 - w)) =ᶠ[nhds (0 : ℂ)]
      fun w ↦ c * P.completedQuadL w := by
    have hopen : IsOpen ({w : ℂ | -1 < w.re} ∩ {w : ℂ | w.re < 2}) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hopen.mem_nhds ⟨by norm_num, by norm_num⟩] with w hw
    exact hfe w hw.1 hw.2
  have h_ld_eq : logDeriv (fun w : ℂ ↦ P.completedQuadL (1 - w)) 0 =
      logDeriv (fun w : ℂ ↦ c * P.completedQuadL w) 0 := by
    rw [logDeriv_apply, logDeriv_apply, h_ev.deriv_eq, h_ev.eq_of_nhds]
  have h_diff_1 : DifferentiableAt ℂ P.completedQuadL 1 := by
    set D : ℝ := ((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)
    have hD_pos : 0 < D :=
      mul_pos (Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k)))
        (Nat.cast_pos.2 P.d_prime.pos)
    have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD_pos.ne'
    have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ (D : ℂ) ^ (w / 2)) 1 :=
      (((hasDerivAt_id (1 : ℂ)).div_const 2).const_cpow (Or.inl hD_ne)).differentiableAt
    have hG : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gammaℝ (w + 1)) 1 :=
      ((differentiableAt_Gammaℝ_of_re_pos (w := (1 : ℂ) + 1) (by norm_num)).hasDerivAt.comp_add_const
        (1 : ℂ) (1 : ℂ)).differentiableAt
    obtain ⟨Lη, hLη_ent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt k P.isPrime_span_δ.2.1 P.quadChar
    have hL : DifferentiableAt ℂ (New.entireRayHeckeL k P.quadChar) 1 := by
      rw [New.entireRayHeckeL_eq_of_isEntireRayHeckeL hLη_ent]; exact hLη_ent.1 1
    exact (hpow.mul (hG.pow _)).mul hL
  have h_lhs : logDeriv (fun w : ℂ ↦ P.completedQuadL (1 - w)) 0 = -logDeriv P.completedQuadL 1 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1 : ℂ) (0 : ℂ) := (hasDerivAt_id (0 : ℂ)).const_sub 1
    have hcomp : HasDerivAt (fun w : ℂ ↦ P.completedQuadL (1 - w)) (deriv P.completedQuadL 1 * -1) (0 : ℂ) := by
      have h2 := (show HasDerivAt P.completedQuadL (deriv P.completedQuadL 1) (1 - 0) by
        simpa using h_diff_1.hasDerivAt).comp (0 : ℂ) h1
      simpa [Function.comp_def] using h2
    rw [logDeriv_apply, logDeriv_apply, hcomp.deriv, sub_zero]
    ring
  have h_rhs : logDeriv (fun w : ℂ ↦ c * P.completedQuadL w) 0 = logDeriv P.completedQuadL 0 :=
    logDeriv_const_mul 0 c hc_ne
  rw [h_lhs, h_rhs] at h_ld_eq
  exact h_ld_eq.symm

/-- Exact evaluation of `(logDeriv P.completedQuadL 0).re`. -/
theorem logDeriv_completedQuadL_zero_re (P : Parameters k) :
    (logDeriv P.completedQuadL 0).re =
      (1 / 2 : ℝ) * Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) -
        (Module.finrank ℚ k : ℝ) / 2 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) +
        (logDeriv (New.entireRayHeckeL k P.quadChar) 0).re := by
  have h := congrArg Complex.re
    (P.logDeriv_completedQuadL_of_re_gt_neg_one (z := 0) (by norm_num)
      P.entireRayHeckeL_quadChar_at_zero_ne_zero)
  rw [zero_add, logDeriv_Gammaℝ_one] at h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.neg_re, Complex.neg_im, zero_mul, sub_zero] at h
  linarith

/-- Exact evaluation of `(logDeriv P.completedQuadL 1).re`. -/
theorem logDeriv_completedQuadL_one_re (P : Parameters k) :
    (logDeriv P.completedQuadL 1).re =
      (1 / 2 : ℝ) * Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) -
        (Module.finrank ℚ k : ℝ) / 2 * (Real.eulerMascheroniConstant + Real.log Real.pi) +
        (logDeriv (New.entireRayHeckeL k P.quadChar) 1).re := by
  have h := congrArg Complex.re
    (P.logDeriv_completedQuadL_of_re_gt_neg_one (z := 1) (by norm_num)
      P.entireRayHeckeL_quadChar_at_one_ne_zero)
  rw [show (1 : ℂ) + 1 = 2 by norm_num, logDeriv_Gammaℝ_two] at h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.neg_re, Complex.neg_im, zero_mul, sub_zero] at h
  linarith

end New.Parameters

namespace ERH

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Analytic equivalence 1 (completed L-function at `s = 0`):**
rewrites the exact right-hand side of `ERH.YuanZhangAveraged` (`HeckeThetaFold.lean:5259`)
directly in terms of `logDeriv P.completedQuadL 0` (the constant-term derivative of Yuan–Zhang's
incoherent Eisenstein series in Theorem 1.1). -/
theorem yuanZhangAveraged_rhs_eq_completedLogDeriv_zero (P : New.Parameters k) :
    -(1 / 2 : ℝ) * (logDeriv (New.entireRayHeckeL k P.quadChar) 0).re -
        (1 / 4 : ℝ) * Real.log (((NumberField.discr P.F).natAbs : ℝ) / ((NumberField.discr k).natAbs : ℝ)) =
      -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re -
        (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) := by
  have hdk_pos : (0 : ℝ) < ((NumberField.discr k).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  have hratio :
      ((NumberField.discr P.F).natAbs : ℝ) / ((NumberField.discr k).natAbs : ℝ) =
        ((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ) := by
    rw [P.natAbs_discr_F_eq]
    push_cast
    field_simp [hdk_pos.ne']
  rw [hratio]
  linarith [P.logDeriv_completedQuadL_zero_re]

/-- **Analytic equivalence 2 (completed L-function at `s = 1`):**
rewrites the exact right-hand side of `ERH.YuanZhangAveraged` directly in terms of
`logDeriv P.completedQuadL 1` via `logDeriv P.completedQuadL 0 = -logDeriv P.completedQuadL 1`. -/
theorem yuanZhangAveraged_rhs_eq_completedLogDeriv_one (P : New.Parameters k) :
    -(1 / 2 : ℝ) * (logDeriv (New.entireRayHeckeL k P.quadChar) 0).re -
        (1 / 4 : ℝ) * Real.log (((NumberField.discr P.F).natAbs : ℝ) / ((NumberField.discr k).natAbs : ℝ)) =
      (1 / 2 : ℝ) * (logDeriv P.completedQuadL 1).re -
        (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) := by
  rw [yuanZhangAveraged_rhs_eq_completedLogDeriv_zero P,
    P.logDeriv_completedQuadL_zero_eq_neg_one, Complex.neg_re]
  ring

/-- **Analytic equivalence 3 (Dedekind zeta logarithmic derivative difference at `s = 1`):**
rewrites the exact right-hand side of `ERH.YuanZhangAveraged` directly in terms of
`(ζ_{P.F}*'/ζ_{P.F}*)(1) - (ζ_k*'/ζ_k*)(1)` (`ζ_K*(s) = (s - 1) ζ_K(s)`). -/
theorem yuanZhangAveraged_rhs_eq_zeta_logDeriv_sub (P : New.Parameters k) :
    -(1 / 2 : ℝ) * (logDeriv (New.entireRayHeckeL k P.quadChar) 0).re -
        (1 / 4 : ℝ) * Real.log (((NumberField.discr P.F).natAbs : ℝ) / ((NumberField.discr k).natAbs : ℝ)) =
      (1 / 4 : ℝ) * Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) +
        (1 / 2 : ℝ) *
          ((logDeriv (New.entireRayHeckeL P.F (New.normRayClassChar P.F (1 : DirichletCharacter ℂ 1))) 1).re -
           (logDeriv (New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1))) 1).re) -
        (Module.finrank ℚ k : ℝ) / 2 * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) := by
  have hdk_pos : (0 : ℝ) < ((NumberField.discr k).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  have hdk_abs : ((|NumberField.discr k| : ℤ) : ℝ) = ((NumberField.discr k).natAbs : ℝ) := by
    rw [Int.abs_eq_natAbs, Int.cast_natCast]
  have hratio :
      ((NumberField.discr P.F).natAbs : ℝ) / ((NumberField.discr k).natAbs : ℝ) =
        ((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ) := by
    rw [P.natAbs_discr_F_eq]
    push_cast
    field_simp [hdk_pos.ne']
  have hrefl := P.averagedColmez_reflection_quadChar
  rw [hdk_abs] at hrefl
  rw [hratio, hrefl, P.colmezConst_eq_sub_logDeriv_zeta]
  have hk_ne : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  field_simp [hk_ne]
  ring

/-- Direct constructor of `ERH.YuanZhangAveraged P h_tot` from the completed L-function logarithmic
derivative at `s = 0` (exact output of Yuan–Zhang's incoherent Eisenstein series constant-term
formula). -/
theorem yuanZhangAveraged_of_completedLogDeriv_zero (P : New.Parameters k)
    {h_tot : P.BottomCMType → ℝ}
    (h_gal : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      h_tot (P.galActCMType γ Φ) = h_tot Φ)
    (h_avg : (∑ Φ : P.BottomCMType, h_tot Φ) / (Fintype.card P.BottomCMType : ℝ) =
      -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re -
        (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P h_tot where
  gal_invariant := h_gal
  avg_eq := h_avg.trans (yuanZhangAveraged_rhs_eq_completedLogDeriv_zero P).symm

/-- Direct constructor of `ERH.YuanZhangAveraged P h_tot` from the completed L-function logarithmic
derivative at `s = 1`. -/
theorem yuanZhangAveraged_of_completedLogDeriv_one (P : New.Parameters k)
    {h_tot : P.BottomCMType → ℝ}
    (h_gal : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      h_tot (P.galActCMType γ Φ) = h_tot Φ)
    (h_avg : (∑ Φ : P.BottomCMType, h_tot Φ) / (Fintype.card P.BottomCMType : ℝ) =
      (1 / 2 : ℝ) * (logDeriv P.completedQuadL 1).re -
        (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P h_tot where
  gal_invariant := h_gal
  avg_eq := h_avg.trans (yuanZhangAveraged_rhs_eq_completedLogDeriv_one P).symm

/-- Direct constructor of `ERH.YuanZhangAveraged P h_tot` from the Dedekind zeta logarithmic
derivative difference `(ζ_{P.F}*'/ζ_{P.F}*)(1) - (ζ_k*'/ζ_k*)(1)`. -/
theorem yuanZhangAveraged_of_zeta_logDeriv_sub (P : New.Parameters k)
    {h_tot : P.BottomCMType → ℝ}
    (h_gal : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      h_tot (P.galActCMType γ Φ) = h_tot Φ)
    (h_avg : (∑ Φ : P.BottomCMType, h_tot Φ) / (Fintype.card P.BottomCMType : ℝ) =
      (1 / 4 : ℝ) * Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) +
        (1 / 2 : ℝ) *
          ((logDeriv (New.entireRayHeckeL P.F (New.normRayClassChar P.F (1 : DirichletCharacter ℂ 1))) 1).re -
           (logDeriv (New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1))) 1).re) -
        (Module.finrank ℚ k : ℝ) / 2 * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi))) :
    ERH.YuanZhangAveraged P h_tot where
  gal_invariant := h_gal
  avg_eq := h_avg.trans (yuanZhangAveraged_rhs_eq_zeta_logDeriv_sub P).symm

end ERH

end

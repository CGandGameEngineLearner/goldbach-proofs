import Lib.General.NumberTheory.ImaginaryQuadraticField

/-!
# Products of Dirichlet characters, polar functions and logarithmic derivatives

This part gives basic facts for Mathlib's `DirichletCharacter.mul` (`χ.mul ψ` of level `N.lcm M`)
and for the Legendre symbol `quadraticChar (ZMod d)` mapped to `ℂ`. It defines `New.IsPolar`, the
condition that a Laplace-type transform of an error term continues meromorphically with at most
simple poles in the right half-plane. It also expresses `∑ χ(n) Λ(n) n^{-s}` directly through the
logarithmic derivative of Mathlib's `DirichletCharacter.LFunction` (and
`DirichletCharacter.LFunctionTrivChar₁` for principal characters) and identifies the residues of
logarithmic derivatives of analytic functions with orders of vanishing.

## Main definitions and results

* `New.mul_apply_int`, `New.mul_ne_one_of_coprime`, `New.quadraticChar_ringHomComp_ne_one`:
  evaluation and non-principality of `DirichletCharacter.mul`.
* `New.IsPolar`: `E` is measurable, `|E v| ≤ C e^v` for `v ≥ 0`, and `∫₀^∞ E(v) e^{(1-s)v} dv`
  continues to a meromorphic function of `s` with at most simple poles of residue `r ρ` in
  `re ρ > 0`.
* `New.LSeriesHasSum_mul_vonMangoldt`: `∑ χ(n) Λ(n) n^{-s} = -logDeriv χ.LFunction s` for all `χ`
  and `re s > 1`.
* `New.tendsto_sub_mul_logDeriv_of_analyticAt`: for any analytic `f` of finite order at `s`, the
  residue of `logDeriv f` at `s` is `analyticOrderNatAt f s`.

## Relation to the literature

Known; see `Lib.Analytic.Landau` for sources.
-/

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real

namespace New

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-! ### Products of Dirichlet characters via Mathlib's `DirichletCharacter.mul` -/

instance instNeZeroLcm {n m : ℕ} [NeZero n] [NeZero m] : NeZero (n.lcm m) :=
  ⟨Nat.lcm_ne_zero (NeZero.ne n) (NeZero.ne m)⟩

private lemma coprime_lcm_right_iff {k n m : ℕ} :
    k.Coprime (n.lcm m) ↔ k.Coprime n ∧ k.Coprime m :=
  ⟨fun h ↦ ⟨h.coprime_dvd_right (Nat.dvd_lcm_left n m), h.coprime_dvd_right (Nat.dvd_lcm_right n m)⟩,
   fun ⟨h1, h2⟩ ↦ (h1.mul_right h2).coprime_dvd_right (Nat.lcm_dvd_mul n m)⟩

/-- For any two complex Dirichlet characters `χ` mod `N` and `ψ` mod `M`, Mathlib's product
`DirichletCharacter.mul χ ψ` (of level `N.lcm M`) evaluates at an integer `n` to `χ n * ψ n`. -/
lemma mul_apply_int {M : ℕ} (ψ : DirichletCharacter ℂ M) (n : ℤ) :
    (χ.mul ψ) n = χ n * ψ n := by
  have h_iff : IsCoprime n (N.lcm M : ℕ) ↔ IsCoprime n (N : ℤ) ∧ IsCoprime n (M : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.isCoprime_iff_nat_coprime, Int.isCoprime_iff_nat_coprime,
      Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast, coprime_lcm_right_iff]
  by_cases h_cop : IsCoprime n (N.lcm M : ℕ)
  · change (χ.changeLevel (Nat.dvd_lcm_left N M) * ψ.changeLevel (Nat.dvd_lcm_right N M)) n =
      χ n * ψ n
    rw [MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ h_cop,
      changeLevel_eq_cast_of_dvd' _ _ h_cop]
  · rw [(apply_eq_zero_iff (χ.mul ψ) n).2 h_cop, zero_eq_mul, apply_eq_zero_iff,
      apply_eq_zero_iff]
    rwa [h_iff, not_and_or] at h_cop

/-- The Legendre symbol `(·/d)` as a complex Dirichlet character modulo an odd prime `d` is not
principal. -/
lemma quadraticChar_ringHomComp_ne_one (hd : d ≠ 2) :
    ((quadraticChar (ZMod d)).ringHomComp (algebraMap ℤ ℂ) : DirichletCharacter ℂ d) ≠ 1 := by
  intro h1
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) (by rwa [ZMod.ringChar_zmod_n])
  have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at ha
  have h_eq := congrArg (fun ξ : DirichletCharacter ℂ d ↦ ξ a) h1
  simp [MulChar.one_apply (IsUnit.mk0 a ha_ne), ha] at h_eq
  norm_num at h_eq

/-- For coprime moduli `N` and `M`, multiplying any character `χ` mod `N` by a nonprincipal
character `ψ` mod `M` via `DirichletCharacter.mul` yields a nonprincipal character mod `N.lcm M`. -/
lemma mul_ne_one_of_coprime {M : ℕ} [NeZero M] {ψ : DirichletCharacter ℂ M} (hψ : ψ ≠ 1)
    (hNM : N.Coprime M) : χ.mul ψ ≠ 1 := by
  intro h_one
  have h_ex : ∃ a : (ZMod M)ˣ, ψ a ≠ 1 := by
    by_contra! h_all
    exact hψ (MulChar.ext fun a ↦ by simpa [MulChar.one_apply a.isUnit] using h_all a)
  obtain ⟨a, ha⟩ := h_ex
  obtain ⟨n, (hn_N : n ≡ 1 [MOD N]), (hn_M : n ≡ a.val.val [MOD M])⟩ :=
    chineseRemainder hNM 1 a.val.val
  have hn_one : (n : ZMod N) = 1 := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_N
  have hn_a : (n : ZMod M) = a := by
    simpa [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] using hn_M
  have h_cop_N : n.Coprime N := by rw [← ZMod.isUnit_iff_coprime, hn_one]; exact isUnit_one
  have h_cop_M : n.Coprime M := by rw [← ZMod.isUnit_iff_coprime, hn_a]; exact a.isUnit
  have h_unit : IsUnit (n : ZMod (N.lcm M)) :=
    (ZMod.isUnit_iff_coprime n (N.lcm M)).2 (coprime_lcm_right_iff.2 ⟨h_cop_N, h_cop_M⟩)
  have h_val : (χ.mul ψ) (n : ZMod (N.lcm M)) = ψ a := by
    simpa [hn_one, hn_a] using mul_apply_int χ ψ n
  have h_one_val : (χ.mul ψ) (n : ZMod (N.lcm M)) = 1 := by
    rw [h_one, MulChar.one_apply h_unit]
  exact ha (h_val.symm.trans h_one_val)

/-! ### Polar functions and Laplace integrals -/

/-- `E` is measurable, `|E v| ≤ C e^v` for all `v ≥ 0`, and its transform
`∫₀^∞ E(v) e^{(1-s)v} dv` continues from `re s > 2` to a meromorphic function on `ℂ` whose poles in
`re s > 0` are at most simple; for `re ρ > 0`, `r ρ` is the residue at `ρ`, and `0` where there is
no pole. For `E(v) = R(e^v)` the transform is `∫₁^∞ R(y) y^{-s} dy`. -/
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  Measurable E ∧
  ∃ (C : ℝ) (Φ : ℂ → ℂ),
    Meromorphic Φ ∧
    -- (a) exponential growth
    (∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) ∧
    -- (b) `Φ` is the transform of `E` far to the right
    (∀ s : ℂ, 2 < re s → Φ s = ∫ v : ℝ in Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
    -- (c) at most simple poles in `re ρ > 0`, with residues `r ρ`
    ∀ ρ : ℂ, 0 < re ρ → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

/-- If `E` is measurable and `|E v| ≤ C e^{α v}` for `v ≥ 0`, the transform
`∫₀^∞ E(v) e^{(1-s)v} dv` converges for `re s > 1 + α`. -/
lemma integrableOn_laplace_of_abs_le {C α : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp (α * v)) (hs : 1 + α < s.re) :
    IntegrableOn (fun v : ℝ ↦ E v * Complex.exp ((1 - s) * v)) (Ioi 0) := by
  -- The integrand is bounded by `C * exp ((1 + α - re s) * v)`, whose exponent is negative.
  refine ((integrableOn_exp_mul_Ioi (sub_neg.2 hs) 0).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
  calc
    ‖E v * cexp ((1 - s) * v)‖ = |E v| * ((1 - s.re) * v).exp := by simp [norm_exp]
    _ ≤ C * (α * v).exp * ((1 - s.re) * v).exp := by grw [hE_growth v hv.le]
    _ = C * ((1 + α - s.re) * v).exp := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

/-- For `re s > 0`, the Laplace transform of `t ^ k` at `s` is `k! / s ^ (k + 1)`. -/
lemma laplace_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1) := by
  -- Differentiate `∫₀^∞ exp (z t) dt = -1 / z` (for `re z < 0`) `k` times under the integral sign,
  -- reading the integral as a moment generating function, and put `z = -s`.
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hs_neg : (-s).re < 0 := neg_neg_of_pos hs
  have h_int : (-s).re ∈ interior (integrableExpSet id μ) :=
    interior_maximal (fun a ha ↦ integrableOn_exp_mul_Ioi ha 0) isOpen_Iio hs_neg
  have h_eq : EqOn (complexMGF id μ) (fun z ↦ -z⁻¹) {z | z.re < 0} :=
    fun z hz ↦ (integral_exp_mul_complex_Ioi hz 0).trans (by simp [neg_div])
  rw [show ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = iteratedDeriv k (complexMGF id μ) (-s)
      from (iteratedDeriv_complexMGF h_int k).symm,
    h_eq.iteratedDeriv_of_isOpen (isOpen_re_lt 0) k hs_neg]
  simp [iteratedDeriv_eq_iterate, zpow_sub₀ (neg_ne_zero.2 (ne_zero_of_re_pos hs)), neg_pow s,
    field, pow_succ]

/-! ### The logarithmic derivative of a Dirichlet L-function -/

/-- `DirichletCharacter.LFunctionTrivChar₁ N` has no zero in `re s ≥ 1`. -/
lemma LFunctionTrivChar₁_ne_zero (N : ℕ) [NeZero N] {s : ℂ} (hs : 1 ≤ s.re) :
    LFunctionTrivChar₁ N s ≠ 0 := by
  obtain rfl | hs_ne := eq_or_ne s 1
  · exact LFunctionTrivChar₁_apply_one_ne_zero N
  · rw [LFunctionTrivChar₁, Function.update_of_ne hs_ne]
    exact mul_ne_zero (sub_ne_zero.2 hs_ne) (LFunction_ne_zero_of_one_le_re 1 (.inr hs_ne) hs)

/-- For `re s > 1` and every Dirichlet character `χ` (principal or not), the series
`∑ χ(n) Λ(n) n^{-s}` has the sum `-logDeriv χ.LFunction s`. -/
lemma LSeriesHasSum_mul_vonMangoldt (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * Λ n) s (-logDeriv χ.LFunction s) := by
  refine LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs, ← neg_div]
  exact χ.LSeries_twist_vonMangoldt_eq hs

/-- For `1 < s.re`, `logDeriv (LFunctionTrivChar₁ N) s = 1 / (s - 1) + logDeriv LFunction(1) s`. -/
lemma logDeriv_LFunctionTrivChar₁_eq (N : ℕ) [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    logDeriv (LFunctionTrivChar₁ N) s =
      1 / (s - 1) + logDeriv (1 : DirichletCharacter ℂ N).LFunction s := by
  have hs_ne : s ≠ 1 := ne_of_apply_ne re hs.ne'
  have hL_ne : (1 : DirichletCharacter ℂ N).LFunction s ≠ 0 :=
    LFunction_ne_zero_of_one_le_re 1 (.inr hs_ne) hs.le
  rw [logDeriv_apply, logDeriv_apply, deriv_LFunctionTrivChar₁_apply_of_ne_one N hs_ne,
    LFunctionTrivChar₁, Function.update_of_ne hs_ne, LFunctionTrivChar]
  field_simp [sub_ne_zero.2 hs_ne]
  ring

/-- A function continuous at `s` has residue zero there. -/
lemma tendsto_sub_mul_of_continuousAt {f : ℂ → ℂ} (hf : ContinuousAt f s) :
    Tendsto (fun z : ℂ ↦ (z - s) * f z) (𝓝[≠] s) (𝓝 0) := by
  simpa using ((tendsto_id.sub_const s).mul hf).mono_left nhdsWithin_le_nhds

lemma analyticOrderAt_LFunction_ne_top (hχ : χ ≠ 1) (s : ℂ) :
    analyticOrderAt χ.LFunction s ≠ ⊤ := by
  exact fun h_top ↦ LFunction_ne_zero_of_one_le_re χ (.inl hχ) le_rfl
    (congrFun ((analyticOrderAt_eq_top_iff_eq_zero s
      (fun z ↦ (differentiable_LFunction hχ).analyticAt z)).1 h_top) 1)

lemma analyticOrderNatAt_LFunction_eq_zero_iff (hχ : χ ≠ 1) (s : ℂ) :
    analyticOrderNatAt χ.LFunction s = 0 ↔ χ.LFunction s ≠ 0 := by
  rw [← ((differentiable_LFunction hχ).analyticAt s).analyticOrderAt_eq_zero,
    ← Nat.cast_analyticOrderNatAt (analyticOrderAt_LFunction_ne_top χ hχ s), Nat.cast_eq_zero]

/-- For an analytic function `f` of finite vanishing order at `s`, `logDeriv f` has at most a simple
pole at `s` with residue `analyticOrderNatAt f s`. -/
lemma tendsto_sub_mul_logDeriv_of_analyticAt {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f s)
    (h_ord : analyticOrderAt f s ≠ ⊤) :
    Tendsto (fun z : ℂ ↦ (z - s) * logDeriv f z) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt f s : ℂ)) := by
  set n : ℕ := analyticOrderNatAt f s
  obtain ⟨g, hg, hg_ne, h_eq⟩ :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧ f =ᶠ[𝓝 s] fun z ↦ (z - s) ^ n • g z :=
    hf.analyticOrderAt_ne_top.1 h_ord
  have h_lim : Tendsto (fun z : ℂ ↦ n + (z - s) * logDeriv g z) (𝓝[≠] s) (𝓝 (n : ℂ)) := by
    have h_cont : ContinuousAt (logDeriv g) s := (hg.deriv.div hg hg_ne).continuousAt
    simpa using (tendsto_sub_mul_of_continuousAt h_cont).const_add (n : ℂ)
  refine h_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds h_eq.deriv, nhdsWithin_le_nhds h_eq,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg_ne),
    nhdsWithin_le_nhds hg.eventually_analyticAt, self_mem_nhdsWithin]
    with z hz_deriv hz hgz hg_an (hzs : z ≠ s)
  symm
  calc
    (z - s) * logDeriv f z = (z - s) * logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z := by
      simp only [logDeriv_apply, hz, hz_deriv, smul_eq_mul]
    _ = (z - s) * (n / (z - s) + logDeriv g z) := by
      have h_mul : logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z =
          logDeriv (fun w : ℂ ↦ (w - s) ^ n) z + logDeriv g z :=
        logDeriv_mul z (pow_ne_zero n (sub_ne_zero.2 hzs)) hgz (by fun_prop) hg_an.differentiableAt
      rw [h_mul, logDeriv_fun_pow (by fun_prop)]
      simp [logDeriv_apply, div_eq_mul_inv]
    _ = n + (z - s) * logDeriv g z := by field_simp [sub_ne_zero.2 hzs]

end New

import Mathlib


/- Inlined from exact sources listed in sources.json. Full upstream copyright and licence headers follow.
Changes: removed module/import/visibility boundaries, isolated scopes, qualified MeasureTheory openings.
The ancillary smooth-quadratic declaration uses ContDiff.clm_apply to avoid a coercion timeout. -/

/- Source TauCeti.Analysis.Normed.Module.Basic, input SHA256 8c99eba8363420270af32df251f00e20a943939fef194420bcfb227b61516ab4 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-!
# Basic lemmas on normed scalar actions and modules

This file collects elementary facts about scalar actions on seminormed additive groups and real
normed spaces:

* `TauCeti.isOpen_exists_mem_norm_sum_lt`: existence of a small finite linear combination
  with coefficients in a fixed set is an open condition on a family of vectors.
* `RingHomIsometric.intCastRingHom`: in a seminormed ring in which `ℤ` acts isometrically and
  `‖1‖ = 1`, such as `ℝ` or `ℂ`, `Int.castRingHom R` preserves norms, making lemmas stated for a
  `RingHomIsometric` ring homomorphism (such as `Polynomial.supNorm_map`) apply to integer
  polynomials.
* `TauCeti.norm_sum_smul_le_sum_div_mul`: when scalar coefficients satisfy `‖a i‖ * r i ≤ b`
  against positive weights `r i`, the combination `∑ i ∈ s, a i • u i` has norm at most
  `(∑ i ∈ s, ‖u i‖ / r i) * b`; in particular, strict-generator representations yield uniformly
  norm-bounded preimages along linear maps.
* `TauCeti.norm_sum_smul_le_sum_norm_mul` and `TauCeti.norm_sum_smul_sub_smul_le`: when vectors
  satisfy `‖u i‖ ≤ C` (or perturbations satisfy `‖u i - v i‖ ≤ δ`) on `s`, the scalar-weighted sum
  `∑ i ∈ s, a i • u i` (or difference `∑ i ∈ s, a i • u i - ∑ i ∈ s, a i • v i`) has norm at most
  `(∑ i ∈ s, ‖a i‖) * C` (respectively `(∑ i ∈ s, ‖a i‖) * δ`).
* `TauCeti.norm_neg_one_pow_smul`: the sign `(-1) ^ n` does not change norms.
* `TauCeti.norm_smul_sq_div_add_norm_smul_sq`: the ratio `‖u‖² / (‖u‖² + ‖v‖²)` is unchanged when
  `u` and `v` are scaled by the same nonzero scalar.
* `TauCeti.mul_norm_le_two_mul_norm_of_norm_sub_smul_le`: a vector within `K * a ^ 2` of the real
  multiple `a • v`, with `|a| * (2 * K) ≤ ‖v‖`, still has norm at least half of `|a| * ‖v‖`.
* `TauCeti.norm_smul_le_mul_norm_of_support_subset`: a multiplier bounded by `K` on a set
  containing the support of `f` gives `‖g • f‖ ≤ K ‖f‖` everywhere.
* `IsOpen.diam_pos`: a nonempty bounded open set in a nontrivial real normed space has positive
  diameter.
-/

section

/-- The cast from `ℤ` is norm-preserving in a normed ring in which `ℤ` acts isometrically and
`‖1‖ = 1`, such as `ℝ` or `ℂ`. -/
instance RingHomIsometric.intCastRingHom {R : Type*} [SeminormedRing R]
    [NormSMulClass ℤ R] [NormOneClass R] : RingHomIsometric (Int.castRingHom R) where
  norm_map {n} := by simp [norm_intCast_eq_abs_mul_norm_one, Int.norm_eq_abs]

namespace TauCeti

/-- Having a small linear combination with coefficients in any fixed set is an open condition
on a family of vectors, with a fixed finite set of indices. -/
theorem isOpen_exists_mem_norm_sum_lt {𝕜 E ι : Type*} [SeminormedAddCommGroup E]
    [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E] (s : Finset ι) (S : Set (ι → 𝕜)) (t : ℝ) :
    IsOpen {v : ι → E | ∃ c ∈ S, ‖∑ i ∈ s, c i • v i‖ < t} := by
  simp only [← exists_prop, Set.ofPred_exists]
  exact isOpen_biUnion fun c _ ↦ isOpen_lt (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).const_smul (c i)).norm continuous_const

/-- If scalar coefficients `a i` satisfy `‖a i‖ * r i ≤ b` against positive weights `r i`, then
`‖∑ i ∈ s, a i • u i‖ ≤ (∑ i ∈ s, ‖u i‖ / r i) * b`. -/
theorem norm_sum_smul_le_sum_div_mul {ι A E : Type*} [SeminormedAddGroup A]
    [SeminormedAddCommGroup E] [SMulZeroClass A E] [IsBoundedSMul A E] {s : Finset ι}
    {r : ι → ℝ} (hr : ∀ i ∈ s, 0 < r i) {u : ι → E} {a : ι → A} {b : ℝ}
    (ha : ∀ i ∈ s, ‖a i‖ * r i ≤ b) :
    ‖∑ i ∈ s, a i • u i‖ ≤ (∑ i ∈ s, ‖u i‖ / r i) * b := by
  calc ‖∑ i ∈ s, a i • u i‖
      ≤ ∑ i ∈ s, ‖a i • u i‖ := norm_sum_le s _
    _ ≤ ∑ i ∈ s, ‖a i‖ * ‖u i‖ := Finset.sum_le_sum fun _ _ ↦ norm_smul_le _ _
    _ ≤ ∑ i ∈ s, ‖u i‖ / r i * b := Finset.sum_le_sum fun i hi ↦ by
        calc ‖a i‖ * ‖u i‖
            ≤ b / r i * ‖u i‖ :=
              mul_le_mul_of_nonneg_right ((le_div_iff₀ (hr i hi)).mpr (ha i hi)) (norm_nonneg _)
          _ = ‖u i‖ / r i * b := by ring
    _ = (∑ i ∈ s, ‖u i‖ / r i) * b := (Finset.sum_mul s _ b).symm

/-- If each vector `u i` on `s` has norm at most `C`, then
`‖∑ i ∈ s, a i • u i‖ ≤ (∑ i ∈ s, ‖a i‖) * C`. -/
theorem norm_sum_smul_le_sum_norm_mul {ι A E : Type*} [SeminormedAddGroup A]
    [SeminormedAddCommGroup E] [SMulZeroClass A E] [IsBoundedSMul A E] {s : Finset ι}
    {a : ι → A} {u : ι → E} {C : ℝ} (hu : ∀ i ∈ s, ‖u i‖ ≤ C) :
    ‖∑ i ∈ s, a i • u i‖ ≤ (∑ i ∈ s, ‖a i‖) * C := by
  rw [Finset.sum_mul]
  exact norm_sum_le_of_le s fun i hi ↦
    (norm_smul_le (a i) (u i)).trans (mul_le_mul_of_nonneg_left (hu i hi) (norm_nonneg (a i)))

/-- Perturbing each vector in `∑ i ∈ s, a i • u i` by at most `δ` in norm changes the sum by at
most `(∑ i ∈ s, ‖a i‖) * δ`. -/
theorem norm_sum_smul_sub_smul_le {ι A E : Type*} [SeminormedAddGroup A]
    [SeminormedAddCommGroup E] [DistribSMul A E] [IsBoundedSMul A E] {s : Finset ι}
    {a : ι → A} {u v : ι → E} {δ : ℝ} (huv : ∀ i ∈ s, ‖u i - v i‖ ≤ δ) :
    ‖∑ i ∈ s, a i • u i - ∑ i ∈ s, a i • v i‖ ≤ (∑ i ∈ s, ‖a i‖) * δ := by
  simpa only [smul_sub, Finset.sum_sub_distrib] using
    norm_sum_smul_le_sum_norm_mul (a := a) huv

/-- The sign `(-1) ^ n` does not change norms. -/
@[simp]
theorem norm_neg_one_pow_smul {R G : Type*} [SeminormedRing R] [NormOneClass R] [Norm G]
    [SMul R G] [NormSMulClass R G] (n : ℕ) (y : G) : ‖(-1 : R) ^ n • y‖ = ‖y‖ := by
  rcases neg_one_pow_eq_or R n with h | h <;> simp [h, norm_smul]

/-- The ratio `‖u‖² / (‖u‖² + ‖v‖²)` is unchanged when `u` and `v` are scaled by the same nonzero
scalar. -/
theorem norm_smul_sq_div_add_norm_smul_sq {𝕜 E F : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] [SeminormedAddCommGroup F]
    [Module 𝕜 F] [NormSMulClass 𝕜 F] (u : E) (v : F) {t : 𝕜} (ht : t ≠ 0) :
    ‖t • u‖ ^ 2 / (‖t • u‖ ^ 2 + ‖t • v‖ ^ 2) = ‖u‖ ^ 2 / (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simp only [norm_smul, mul_pow, ← mul_add]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 ht))

/-- **A quadratic error cannot swallow the linear term.** If `z` lies within `K * a ^ 2` of the
real multiple `a • v`, and `a` is small enough that `|a| * (2 * K) ≤ ‖v‖`, then `z` still inherits
half of the length `|a| * ‖v‖` of that multiple. -/
theorem mul_norm_le_two_mul_norm_of_norm_sub_smul_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {z v : E} {a K : ℝ} (hR : ‖z - a • v‖ ≤ K * a ^ 2)
    (ha : |a| * (2 * K) ≤ ‖v‖) :
    |a| * ‖v‖ ≤ 2 * ‖z‖ := by
  have h1 : ‖a • v‖ - ‖z - a • v‖ ≤ ‖z‖ := by
    simpa [norm_sub_rev z (a • v)] using norm_sub_norm_le (a • v) (a • v - z)
  rw [norm_smul, Real.norm_eq_abs] at h1
  rw [← sq_abs a] at hR
  nlinarith [mul_le_mul_of_nonneg_left ha (abs_nonneg a),
    mul_nonneg (abs_nonneg a) (norm_nonneg v)]

/-- A multiplier bounded by `K` on a set containing the support of `f` gives `‖g • f‖ ≤ K ‖f‖`
everywhere. -/
theorem norm_smul_le_mul_norm_of_support_subset {α A E : Type*} [SeminormedAddGroup A]
    [SeminormedAddCommGroup E] [SMulZeroClass A E] [IsBoundedSMul A E] {f : α → E} {g : α → A}
    {s : Set α} {K : ℝ} (hsupp : Function.support f ⊆ s) (hK : ∀ x ∈ s, ‖g x‖ ≤ K) (x : α) :
    ‖g x • f x‖ ≤ K * ‖f x‖ := by
  by_cases hx : f x = 0
  · simp [hx]
  · exact (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hK x (hsupp hx)) (norm_nonneg _))

end TauCeti

/-- A nonempty bounded open set in a nontrivial real normed space has positive diameter. -/
theorem IsOpen.diam_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {s : Set E} (hs : IsOpen s) (hb : Bornology.IsBounded s) {x : E} (hx : x ∈ s) :
    0 < Metric.diam s := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hs x hx
  calc 0 < 2 * r := by positivity
    _ = Metric.diam (Metric.ball x r) := (Metric.diam_ball_eq x hr.le).symm
    _ ≤ Metric.diam s := Metric.diam_mono hball hb

end

end


/- Source TauCeti.MeasureTheory.Function.L1Space.Integrable, input SHA256 b466b4436d3cacb51eba113d017521ca4e5b85283b19d8e1c87c098ad0d0ffe4 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/







/-!
# Integrability criteria

Taking the absolute value of an almost everywhere measurable real coefficient does not change
integrability of its scalar product with a real normed-space-valued function, even when that
function is not measurable by itself. The equivalence permits signed Jacobians in oriented
change of variables for arbitrary rough-form coefficients.

An integrable function weights singletons summably by the norms of its values
(`MeasureTheory.summable_measureReal_mul_norm_of_integrable`), and a measure carrying an
integrable function whose norm is almost everywhere at least one is finite
(`MeasureTheory.Integrable.isFiniteMeasure_of_one_le_norm`).

For absolute moments, a real function in `Lᵖ` of positive real order has an integrable `p`-th
power (`MeasureTheory.MemLp.integrable_rpow`), and when the function is almost everywhere
nonnegative both its extended `p`-th moment and the `p`-th power of its `eLpNorm` agree with
`ENNReal.ofReal` of its Bochner `p`-th moment
(`MeasureTheory.MemLp.lintegral_ofReal_rpow_eq_ofReal_integral`,
`MeasureTheory.MemLp.eLpNorm_rpow_eq_ofReal_integral`), converting `eLpNorm` bounds between almost
everywhere nonnegative functions into Bochner `p`-th moment inequalities
(`MeasureTheory.integral_rpow_le_mul_integral_rpow_of_eLpNorm_le`). Membership of the identity in
`Lᵖ` gives integrability of its norm power even on a seminormed group, and on the real line
positive-order `Lᵖ` membership is equivalent to integrability of the corresponding absolute power.

The pointwise supremum of finitely many integrable lattice-valued functions is integrable
(`MeasureTheory.integrable_finset_sup'`). A function nonzero at an atom of infinite mass is not
integrable (`MeasureTheory.not_integrable_of_measure_singleton_eq_top`). A multiplier bounded on
a set containing the support of an integrable function keeps it integrable
(`MeasureTheory.Integrable.smul_of_support_subset`).
-/

section

namespace MeasureTheory

/-- Multiplication by an almost everywhere measurable real coefficient preserves integrability
exactly when its absolute value does, without assuming measurability of the vector-valued `f`. -/
theorem integrable_smul_iff_abs_smul {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {d : X → ℝ} {f : X → F} (hd : AEStronglyMeasurable d μ) :
    Integrable (fun x ↦ d x • f x) μ ↔ Integrable (fun x ↦ |d x| • f x) μ := by
  -- Multiplying by the measurable sign `u` of `d` exchanges `d • f` and `|d| • f`.
  let u : X → ℝ := fun x ↦ if 0 ≤ d x then 1 else -1
  have hu : AEStronglyMeasurable u μ :=
    ((Measurable.ite measurableSet_Ici measurable_const measurable_const).comp_aemeasurable
      hd.aemeasurable).aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1 := .of_forall fun x ↦ by unfold u; split_ifs <;> norm_num
  constructor <;> refine fun h ↦ (h.bdd_smul 1 hu hb).congr (.of_forall fun x ↦ ?_) <;>
    by_cases hx : 0 ≤ d x <;> simp [u, hx, smul_smul, abs_of_nonneg, abs_of_neg, lt_of_not_ge]

/-- Integrability with respect to a measure on a type with measurable singletons implies
summability of the singleton masses weighted by the norms of the function values. -/
theorem summable_measureReal_mul_norm_of_integrable {X E : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E]
    {ν : Measure X} {f : X → E} (hf : Integrable f ν) :
    Summable (fun x : X ↦ ν.real {x} * ‖f x‖) := by
  refine summable_of_sum_le (c := ∫ x, ‖f x‖ ∂ν) (fun x ↦ by positivity) fun S ↦ ?_
  calc ∑ x ∈ S, ν.real {x} * ‖f x‖
      = ∑ x ∈ S, ∫ y in {x}, ‖f y‖ ∂ν := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [integral_singleton, smul_eq_mul]
    _ = ∫ y in ⋃ x ∈ S, {x}, ‖f y‖ ∂ν := by
        rw [integral_biUnion_finset S (fun x _ ↦ measurableSet_singleton x)
          (fun x _ y _ hxy ↦ by simpa using hxy)
          (fun x _ ↦ hf.norm.integrableOn)]
    _ ≤ ∫ y, ‖f y‖ ∂ν :=
        setIntegral_le_integral hf.norm (Filter.Eventually.of_forall fun y ↦ norm_nonneg _)

/-- An integrable function whose norm is almost everywhere at least one can only be carried by a
finite measure. -/
theorem Integrable.isFiniteMeasure_of_one_le_norm {X F : Type*} [MeasurableSpace X]
    [SeminormedAddGroup F] {f : X → F} {μ : Measure X} (hf : Integrable f μ)
    (h_one : ∀ᵐ x ∂μ, 1 ≤ ‖f x‖) : IsFiniteMeasure μ :=
  (hasFiniteIntegral_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ))).1 <|
    hf.hasFiniteIntegral.mono_eNorm <| h_one.mono fun _ hx ↦ by
      rwa [eNorm_le_iff_norm_le, norm_one]

/-- The pointwise supremum over a nonempty finset of integrable functions with values in a normed
lattice is integrable. -/
theorem integrable_finset_sup' {X β κ : Type*} [MeasurableSpace X] [NormedAddCommGroup β]
    [Lattice β] [HasSolidNorm β] [IsOrderedAddMonoid β] {μ : Measure X} {s : Finset κ}
    (hs : s.Nonempty) {f : κ → X → β} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ s.sup' hs fun i ↦ f i x) μ := by
  simpa only [← Finset.sup'_apply] using
    Finset.sup'_induction (p := fun h ↦ Integrable h μ) hs f (fun _ h₁ _ h₂ ↦ h₁.sup h₂) hf

/-- A function that is nonzero at an atom of infinite mass is not integrable. -/
theorem not_integrable_of_measure_singleton_eq_top {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] {ν : Measure α} {f : α → E} {x : α}
    (hx : ν {x} = ⊤) (hf : f x ≠ 0) : ¬ Integrable f ν := fun hint ↦ by
  have h := (integrableOn_singleton_iff (μ := ν)).1 hint.integrableOn
  simp [hx, hf] at h

/-- For a positive real order `p`, if `g` lies in `Lᵖ` then `g ^ p` is integrable. -/
theorem MemLp.integrable_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    {p : ℝ} (hp : 0 < p) (hg : MemLp g (ENNReal.ofReal p) μ) :
    Integrable (fun y => g y ^ p) μ := by
  have hn := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hn
  exact hn.mono' (hg.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs, abs_abs] using Real.abs_rpow_le_abs_rpow (g y) p)

/-- For a positive real order `p` and an almost everywhere nonnegative `g` in `Lᵖ`, the lower
integral of `ENNReal.ofReal (g y) ^ p` equals `ENNReal.ofReal` of the Bochner `p`-th moment. -/
theorem MemLp.lintegral_ofReal_rpow_eq_ofReal_integral {X : Type*} {_ : MeasurableSpace X}
    {μ : Measure X} {g : X → ℝ} {p : ℝ} (hg : MemLp g (ENNReal.ofReal p) μ) (hp : 0 < p)
    (hnn : 0 ≤ᵐ[μ] g) :
    ∫⁻ y, ENNReal.ofReal (g y) ^ p ∂μ = ENNReal.ofReal (∫ y, g y ^ p ∂μ) := by
  let _ : MeasurableSpace X := ‹_›
  rw [ofReal_integral_eq_lintegral_ofReal (hg.integrable_rpow hp)
    (hnn.mono fun _ h => Real.rpow_nonneg h _)]
  refine lintegral_congr_ae ?_
  filter_upwards [hnn] with y hy
  rw [Pi.zero_apply] at hy
  exact ENNReal.ofReal_rpow_of_nonneg hy hp.le

/-- For a positive real order `p` and an almost everywhere nonnegative `g` in `Lᵖ`, the `p`-th
power of its `eLpNorm` equals `ENNReal.ofReal` of its Bochner `p`-th moment. -/
theorem MemLp.eLpNorm_rpow_eq_ofReal_integral {X : Type*} {_ : MeasurableSpace X}
    {μ : Measure X} {g : X → ℝ} {p : ℝ} (hg : MemLp g (ENNReal.ofReal p) μ) (hp : 0 < p)
    (hnn : 0 ≤ᵐ[μ] g) :
    eLpNorm g (ENNReal.ofReal p) μ ^ p = ENNReal.ofReal (∫ y, g y ^ p ∂μ) := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp,
    ← hg.lintegral_ofReal_rpow_eq_ofReal_integral hp hnn]
  refine lintegral_congr_ae ?_
  filter_upwards [hnn] with y hy
  rw [Pi.zero_apply] at hy
  rw [Real.eNorm_eq_ofReal hy]

/-- For a positive real order `p`, an `eLpNorm` bound between almost everywhere nonnegative
real-valued functions with `v ∈ Lᵖ` yields the corresponding Bochner `p`-th moment inequality; no
separate `MemLp` or measurability hypothesis on `u` is needed. -/
theorem integral_rpow_le_mul_integral_rpow_of_eLpNorm_le {X Y : Type*}
    {_ : MeasurableSpace X} {_ : MeasurableSpace Y} {μ : Measure X} {ν : Measure Y}
    {u : X → ℝ} {v : Y → ℝ} {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (hu_nn : 0 ≤ᵐ[μ] u) (hv_nn : 0 ≤ᵐ[ν] v) (hv : MemLp v (ENNReal.ofReal p) ν)
    (hle : eLpNorm u (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal c * eLpNorm v (ENNReal.ofReal p) ν) :
    ∫ x, u x ^ p ∂μ ≤ c ^ p * ∫ y, v y ^ p ∂ν := by
  have hu : MemLp u (ENNReal.ofReal p) μ :=
    hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.eLpNorm_lt_top)
  have hpow := ENNReal.rpow_le_rpow hle hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg hc hp.le,
    hu.eLpNorm_rpow_eq_ofReal_integral hp hu_nn, hv.eLpNorm_rpow_eq_ofReal_integral hp hv_nn,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc p)] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hc p)
      (integral_nonneg_of_ae (hv_nn.mono fun _ h ↦ Real.rpow_nonneg h _)))).1 hpow

/-- An integrable function times a multiplier bounded on a set containing its support is
integrable. -/
theorem Integrable.smul_of_support_subset {α 𝕜 E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [MeasurableSpace α]
    {μ : Measure α} {f : α → E} {g : α → 𝕜} {s : Set α} {K : ℝ} (hf : Integrable f μ)
    (hsupp : Function.support f ⊆ s) (hg : AEStronglyMeasurable g μ) (hK : ∀ x ∈ s, ‖g x‖ ≤ K) :
    Integrable (fun x ↦ g x • f x) μ :=
  (hf.norm.const_mul K).mono' (hg.smul hf.1)
    (ae_of_all _ (TauCeti.norm_smul_le_mul_norm_of_support_subset hsupp hK))

end MeasureTheory

namespace TauCeti

open _root_.MeasureTheory

/-- On a finite measure, `Lᵖ` membership of the identity gives integrability of its norm
power, including for seminormed groups and order zero. -/
theorem integrable_norm_rpow_of_memLp_id_ofReal {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] {p : ℝ} (hp : 0 ≤ p) {ν : Measure E} [IsFiniteMeasure ν]
    (hν : MemLp id (ENNReal.ofReal p) ν) : Integrable (fun x : E ↦ ‖x‖ ^ p) ν := by
  -- Apply the normed-target moment lemma to the real-valued norm.
  simpa only [ENNReal.toReal_ofReal hp, id_eq, norm_norm] using
    (hν.of_le_eNorm hν.aestronglyMeasurable.norm (by simp)).integrable_norm_rpow'

/-- For a positive real order, `Lᵖ` membership of the identity on the real line is
equivalent to integrability of the absolute power. -/
theorem memLp_id_ofReal_iff_integrable_abs_rpow {q : ℝ} (hq : 0 < q) (μ : Measure ℝ) :
    MemLp id (ENNReal.ofReal q) μ ↔ Integrable (fun x : ℝ ↦ |x| ^ q) μ := by
  simpa only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
    (integrable_norm_rpow_iff (f := id) (μ := μ) aestronglyMeasurable_id
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).symm

end TauCeti

end
end


/- Source TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral, input SHA256 635737a6d39f65251ede351a7bc6122ac0452429f68b5e4b3d710671e981deb0 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/




/-!
# The `Lᵖ` integral is bounded by the `p`-th power of the `Lᵖ` seminorm

For a finite exponent `p ≠ 0`, Mathlib's `MeasureTheory.eLpNorm_nnreal_pow_eq_lintegral` identifies
`eLpNorm f p μ ^ p` with `∫⁻ ‖f‖ₑ ^ p ∂μ` for an almost everywhere strongly measurable `f`. Without
measurability the seminorm is `∞` by convention, so the inequality
`∫⁻ ‖f‖ₑ ^ p ∂μ ≤ eLpNorm f p μ ^ p` holds for every `f`
(`TauCeti.lintegral_rpow_enorm_le_rpow_eLpNorm`). This is the form in which a bound on the `Lᵖ`
seminorm is used to bound an integral, with no measurability side condition. For a natural
exponent `n ≠ 0` and measurable `f` the identity reads `∫⁻ ‖f‖ₑ ^ n ∂μ = eLpNorm f n μ ^ n`
(`TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow`). For an almost everywhere strongly measurable `f`
and `p ≠ 0, ∞` in `ℝ≥0∞`, the two sides agree
(`MeasureTheory.lintegral_rpow_enorm_eq_eLpNorm_rpow`), so `∫⁻ ‖f‖ₑ ^ p ∂μ ≤ t ^ p` gives
`eLpNorm f p μ ≤ t` (`MeasureTheory.eLpNorm_le_of_lintegral_rpow_le`). In particular a pointwise
bound `‖k x‖ ^ q ≤ t ^ (q - p) ‖f x‖ ^ p` with `t = ‖f‖_p` integrates to `‖k‖_q ≤ t`
(`MeasureTheory.eLpNorm_le_of_rpow_le_rpow_mul`).

Consequently a function in `Lᵖ` for `p ≠ 0` is finite almost everywhere
(`MeasureTheory.MemLp.ae_enorm_lt_top`), including for `p = ∞`.

For an almost everywhere strongly measurable function, square integrability is equivalent to
finiteness of the lower integral of its squared extended norm
(`MeasureTheory.AEStronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top`).

The same identification gives monotone convergence for the seminorm: the `Lᵖ` seminorm of the
supremum of an increasing sequence of functions with values in `[0, ∞]` is the supremum of their
seminorms (`MeasureTheory.eLpNorm_iSup_eq_iSup_eLpNorm`), also for `p = ∞`.
-/

section

open _root_.MeasureTheory
open scoped ENNReal NNReal

variable {α ε : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace ε] [ContinuousENorm ε]

namespace TauCeti

/-- For `p ≠ 0`, the integral `∫⁻ ‖f‖ₑ ^ p ∂μ` is at most `eLpNorm f p μ ^ p`, whether or not `f` is
almost everywhere strongly measurable. -/
theorem lintegral_rpow_enorm_le_rpow_eLpNorm {p : ℝ≥0} (hp : p ≠ 0) (f : α → ε) :
    ∫⁻ x, ‖f x‖ₑ ^ (p : ℝ) ∂μ ≤ eLpNorm f p μ ^ (p : ℝ) := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact (eLpNorm_nnreal_pow_eq_lintegral hp hf).ge
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.top_rpow_of_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp))]
    exact le_top

/-- For `n ≠ 0`, the `n`-th power of the `Lⁿ` seminorm of an almost everywhere strongly measurable
function is the integral of `‖f‖ₑ ^ n`. -/
theorem lintegral_enorm_pow_eq_eLpNorm_pow {n : ℕ} (hn : n ≠ 0) {f : α → ε}
    (hf : AEStronglyMeasurable f μ) : ∫⁻ x, ‖f x‖ₑ ^ n ∂μ = eLpNorm f n μ ^ n := by
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := (n : ℝ≥0)) (Nat.cast_ne_zero.2 hn) hf).symm

end TauCeti

namespace MeasureTheory

/-- An almost everywhere strongly measurable function is in `L²` exactly when the lower
integral of its squared extended norm is finite. -/
theorem AEStronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top
    {ε : Type*} [TopologicalSpace ε] [ENorm ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num) (by norm_num) hf]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

/-- For `p ≠ 0, ∞`, the integral of `‖f‖ₑ ^ p` is the `p`-th power of the `Lᵖ` seminorm of `f`. -/
theorem lintegral_rpow_enorm_eq_eLpNorm_rpow {f : α → ε} {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ = eLpNorm f p μ ^ p.toReal := by
  rw [eLpNorm_eq_eLpNorm' hp0 hp hf,
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp0 hp)]

/-- If `∫ ‖k‖ ^ q ≤ t ^ q` then `‖k‖_q ≤ t`. -/
theorem eLpNorm_le_of_lintegral_rpow_le {k : α → ε} {q : ℝ≥0∞} {t : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) (hk : AEStronglyMeasurable k μ) (h : ∫⁻ x, ‖k x‖ₑ ^ q.toReal ∂μ ≤ t ^ q.toReal) :
    eLpNorm k q μ ≤ t := by
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  rw [← ENNReal.rpow_le_rpow_iff hq', ← lintegral_rpow_enorm_eq_eLpNorm_rpow hq0 hq hk]
  exact h

/-- If `‖f‖_q ≤ M` for `M ≠ 0, ∞`, then `∫ M ^ (r - q) ‖f‖ ^ q ≤ M ^ r` for every real `r`. -/
theorem lintegral_rpow_sub_mul_rpow_enorm_le {f : α → ε} {q M : ℝ≥0∞} (r : ℝ) (hq0 : q ≠ 0)
    (hq : q ≠ ∞) (hM0 : M ≠ 0) (hM : M ≠ ∞) (hf : AEStronglyMeasurable f μ)
    (hfM : eLpNorm f q μ ≤ M) :
    ∫⁻ x, M ^ (r - q.toReal) * ‖f x‖ₑ ^ q.toReal ∂μ ≤ M ^ r := by
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hM0 hM),
    lintegral_rpow_enorm_eq_eLpNorm_rpow hq0 hq hf]
  calc M ^ (r - q.toReal) * eLpNorm f q μ ^ q.toReal
      ≤ M ^ (r - q.toReal) * M ^ q.toReal := by gcongr
    _ = M ^ r := by rw [← ENNReal.rpow_add _ _ hM0 hM, sub_add_cancel]

/-- If `‖k x‖ ^ q ≤ t ^ (q - p) ‖f x‖ ^ p` pointwise, where `t = ‖f‖_p`, then `‖k‖_q ≤ t`. -/
theorem eLpNorm_le_of_rpow_le_rpow_mul {f k : α → ε} {p q : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hq0 : q ≠ 0) (hq : q ≠ ∞) (hf : AEStronglyMeasurable f μ)
    (hk : AEStronglyMeasurable k μ) (ht0 : eLpNorm f p μ ≠ 0) (ht : eLpNorm f p μ ≠ ∞)
    (hkf : ∀ x, ‖k x‖ₑ ^ q.toReal ≤
      eLpNorm f p μ ^ (q.toReal - p.toReal) * ‖f x‖ₑ ^ p.toReal) :
    eLpNorm k q μ ≤ eLpNorm f p μ :=
  eLpNorm_le_of_lintegral_rpow_le hq0 hq hk <| (lintegral_mono hkf).trans <|
    lintegral_rpow_sub_mul_rpow_enorm_le _ hp0 hp ht0 ht hf le_rfl

/-- **Monotone convergence for the `Lᵖ` seminorm.** The `Lᵖ` seminorm of the pointwise supremum
of an almost everywhere increasing sequence of almost everywhere measurable functions with values
in `[0, ∞]` is the supremum of their `Lᵖ` seminorms. -/
theorem eLpNorm_iSup_eq_iSup_eLpNorm {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ)
    (hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x) {p : ℝ≥0∞} :
    eLpNorm (fun x ↦ ⨆ n, f n x) p μ = ⨆ n, eLpNorm (f n) p μ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · -- At `p = ∞` each `f n` is bounded almost everywhere by its essential supremum.
    refine le_antisymm ?_ (iSup_le fun n ↦
      eLpNorm_mono_eNorm (hf n).aestronglyMeasurable fun x ↦ ?_)
    · rw [eLpNorm_exponent_top (AEMeasurable.iSup hf).aestronglyMeasurable, eLpNormEssSup]
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_all_iff.2 fun n ↦ ae_le_eLpNormEssSup (f := f n) (μ := μ)] with x hx
      simp only [eNorm_eq_self] at hx ⊢
      exact iSup_mono fun n ↦
        (hx n).trans_eq (eLpNorm_exponent_top (hf n).aestronglyMeasurable).symm
    · simpa only [eNorm_eq_self] using le_iSup (fun n ↦ f n x) n
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [eLpNorm_exponent_zero (AEMeasurable.iSup hf).aestronglyMeasurable,
      eLpNorm_exponent_zero (hf _).aestronglyMeasurable, iSup_const]
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      (AEMeasurable.iSup hf).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hf _).aestronglyMeasurable, eNorm_eq_self,
    ENNReal.iSup_rpow_of_pos hr]
  rw [lintegral_iSup' (fun n ↦ (hf n).pow_const _)
    (hmono.mono fun x hx m n hmn ↦ ENNReal.rpow_le_rpow (hx hmn) hr.le),
    ENNReal.iSup_rpow_of_pos (by positivity)]

end MeasureTheory

namespace MeasureTheory.MemLp

/-- A function in `Lᵖ` with `p ≠ 0` is finite almost everywhere. -/
theorem ae_enorm_lt_top {f : α → ε} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp : p ≠ 0) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ < ∞ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
    exact hx.trans_lt (eLpNormEssSup_le_eLpNorm_top.trans_lt hf.eLpNorm_lt_top)
  have hlt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp hp_top hf.eLpNorm_lt_top
  filter_upwards [ae_lt_top' (hf.aestronglyMeasurable.eNorm.pow_const _) hlt.ne] with x hx
  exact (ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hp hp_top)).1 hx

end MeasureTheory.MemLp

end
end


/- Source TauCeti.MeasureTheory.Function.Lp.LIntegralRpow, input SHA256 2d92734f11bdb63140e1e5cbbff817686855eae48ae1a9388336e51560767e6b -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/






/-!
# `Lᵖ` seminorm bounds out of bounds between the integrals `∫⁻ ‖·‖ₑ ^ p`

For `0 < p < ∞` the `Lᵖ` seminorm of an a.e. strongly measurable `v` is the `p`-th root of
`∫⁻ ‖v x‖ₑ ^ p ∂μ` (a function that is not a.e. strongly measurable has seminorm `∞`), so a
bound `∫⁻ ‖v‖ₑ ^ p ≤ c ^ p * ∫⁻ ‖w‖ₑ ^ p` between those integrals implies the bound
`‖v‖_p ≤ c * ‖w‖_p` between the seminorms. This file records that implication, which is the
direction an estimate proved by integration produces.

The two functions are allowed to take values in different spaces, and those spaces need carry
nothing beyond an extended norm, since that is all `eLpNorm` reads. In particular the statement
covers comparing a function with its derivative.

## Main declarations

* `TauCeti.eLpNorm_rpow_eq_lintegral`: for an a.e. measurable `ℝ≥0∞`-valued function, the `p`-th
  power of the `Lᵖ` seminorm is the integral `∫⁻ f ^ p`; `TauCeti.eLpNorm_eq_lintegral_rpow` is
  the same identity solved for the seminorm.
* `TauCeti.eLpNorm_ennreal_le_of_ae_tendsto`: the `ℝ≥0∞`-valued Fatou lemma for the `Lᵖ` seminorm,
  along any countably generated filter at arbitrary `p : ℝ≥0∞`.
* `TauCeti.ae_lt_top_of_eLpNorm_ne_top`: at any nonzero exponent, an `ℝ≥0∞`-valued function with
  finite `Lᵖ` seminorm is finite almost everywhere.
* `TauCeti.eLpNorm_le_eLpNorm_of_lintegral_rpow_le`: for an a.e. strongly measurable `v`, from
  `∫⁻ ‖v‖ₑ ^ p ≤ c ^ p * ∫⁻ ‖w‖ₑ ^ p` conclude `‖v‖_p ≤ c * ‖w‖_p`; no measurability of `w` is
  needed.
* `TauCeti.rpow_lintegral_le_measure_univ_rpow_mul`: Hölder's extended-valued integral inequality
  `(∫⁻ u) ^ r ≤ μ univ ^ (r - 1) * ∫⁻ u ^ r` for `u : α → ℝ≥0∞`.  On a finite measure space it
  expresses the nesting `L^r ⊆ L¹`; for a general `μ` it is only the inequality.
-/

section

namespace TauCeti

open Filter
open _root_.MeasureTheory
open scoped ENNReal Topology

/-- For a finite nonzero exponent, the `p`-th power of the `Lᵖ` seminorm of an a.e. measurable
`ℝ≥0∞`-valued function is the integral of the `p`-th power of that function. This is
`MeasureTheory.lintegral_rpow_eNorm_eq_rpow_eLpNorm'` read at an `ℝ≥0∞`-valued exponent and at a
function whose enorm is the identity, which is the shape the extended-valued estimates use. -/
theorem eLpNorm_rpow_eq_lintegral {α : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : α → ℝ≥0∞} {μ : Measure α}
    (hf : AEMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ a, f a ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_eLpNorm' hp0 hp hf.aestronglyMeasurable,
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp0 hp)]
  simp

/-- For a finite nonzero exponent, the `Lᵖ` seminorm of an a.e. measurable `ℝ≥0∞`-valued function
is the `p`-th root of the integral of the `p`-th power of that function. -/
theorem eLpNorm_eq_lintegral_rpow {α : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : α → ℝ≥0∞} {μ : Measure α}
    (hf : AEMeasurable f μ) :
    eLpNorm f p μ = (∫⁻ a, f a ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]

/-- **Fatou's lemma for the `Lᵖ` seminorm of `ℝ≥0∞`-valued functions**, at every exponent
`p : ℝ≥0∞` (including `0` and `∞`) and along any countably generated filter: an almost everywhere
pointwise limit of functions whose `Lᵖ` seminorms are frequently at most `C` also has `Lᵖ`
seminorm at most `C`. Almost everywhere measurability of the limit is deduced from the pointwise
convergence. -/
theorem eLpNorm_ennreal_le_of_ae_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {ι : Type*} {u : Filter ι} [IsCountablyGenerated u]
    {f : ι → α → ℝ≥0∞} {g : α → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) u (𝓝 (g x)))
    (hle : ∃ᶠ i in u, eLpNorm (f i) p μ ≤ C) :
    eLpNorm g p μ ≤ C := by
  -- Pass to a sequence along which the bound holds at every index.
  obtain ⟨v, hv, hle⟩ := exists_seq_forall_of_frequently hle
  replace hf (n : ℕ) : AEMeasurable (f (v n)) μ := hf (v n)
  replace hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f (v n) x) atTop (𝓝 (g x)) :=
    hlim.mono fun x hx ↦ hx.comp hv
  have hg : AEMeasurable g μ := ENNReal.aemeasurable_of_tendsto hf hlim
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNorm_exponent_zero hg.aestronglyMeasurable]
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [eLpNorm_exponent_top, hg.aestronglyMeasurable, (hf _).aestronglyMeasurable,
      eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_self] at hle ⊢
    rw [essSup_congr_ae (hlim.mono fun x hx ↦ hx.liminf_eq.symm)]
    exact (ENNReal.essSup_liminf_le _).trans (liminf_le_of_frequently_le' (.of_forall hle))
  · have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    rw [← ENNReal.rpow_le_rpow_iff hr, eLpNorm_rpow_eq_lintegral hp0 hp hg]
    calc ∫⁻ x, g x ^ p.toReal ∂μ
        = ∫⁻ x, atTop.liminf (fun n ↦ f (v n) x ^ p.toReal) ∂μ :=
          lintegral_congr_ae <| hlim.mono fun x hx ↦
            ((ENNReal.continuous_rpow_const.tendsto (g x)).comp hx).liminf_eq.symm
      _ ≤ atTop.liminf fun n ↦ ∫⁻ x, f (v n) x ^ p.toReal ∂μ :=
          lintegral_liminf_le' fun n ↦ (hf n).pow_const _
      _ ≤ C ^ p.toReal := by
          refine liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_)
          rw [← eLpNorm_rpow_eq_lintegral hp0 hp (hf n)]
          exact ENNReal.rpow_le_rpow (hle n) hr.le

/-- At any nonzero exponent (including `∞`), an `ℝ≥0∞`-valued function with finite `Lᵖ` seminorm is
finite almost everywhere. -/
theorem ae_lt_top_of_eLpNorm_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) {f : α → ℝ≥0∞} (h : eLpNorm f p μ ≠ ∞) :
    ∀ᵐ x ∂μ, f x < ∞ := by
  have hf : AEMeasurable f μ := (aestronglyMeasurable_of_eLpNorm_ne_top h).aemeasurable
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm] at h
    simp only [eNorm_eq_self] at h
    exact ae_lt_of_essSup_lt h.lt_top
  · have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hint : ∫⁻ x, f x ^ p.toReal ∂μ ≠ ∞ := by
      rw [← eLpNorm_rpow_eq_lintegral hp0 hp hf]
      exact (ENNReal.rpow_lt_top_of_nonneg hr.le h).ne
    filter_upwards [ae_lt_top' (hf.pow_const p.toReal) hint] with x hx
    rwa [← ENNReal.lt_rpow_inv_iff hr, ENNReal.top_rpow_of_pos (inv_pos.2 hr)] at hx

/-- Turn a bound between the `∫⁻ ‖·‖ₑ ^ p` integrals into a bound between the `Lᵖ` seminorms.
The two functions may have different codomains, which is what lets such a bound compare a
function with its derivative; only a topology and an extended norm on each is needed.

Only the function on the left has to be a.e. strongly measurable: without that its `Lᵖ` seminorm
is `∞` by definition, whatever the integral bound says, while a non-measurable `w` only makes the
right-hand side larger. The exponent `0` is allowed, where the left-hand side vanishes. The two
integrals may be taken against different measures `μ` and `ν`, as when an estimate is transported
by a change of variables. -/
theorem eLpNorm_le_eLpNorm_of_lintegral_rpow_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {G H : Type*} [ENorm G] [TopologicalSpace G] [ENorm H] [TopologicalSpace H]
    {v : α → G} {w : α → H} {c : ℝ}
    (hc : 0 ≤ c) {p : ℝ≥0∞} (hp : p ≠ ∞) (hv : AEStronglyMeasurable v μ)
    (h : ∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal (c ^ p.toReal) * ∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) :
    eLpNorm v p μ ≤ ENNReal.ofReal c * eLpNorm w p ν := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [eLpNorm_exponent_zero hv]
    exact zero_le
  have hr0 : (0 : ℝ) < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hwle : (∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) ≤ eLpNorm w p ν := by
    by_cases hw : AEStronglyMeasurable w ν
    · exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hw).ge
    · simp [eLpNorm_of_not_aestronglyMeasurable hw]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hv]
  calc (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (c ^ p.toReal) * ∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow h (by positivity)
    _ = ENNReal.ofReal c * (∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg hc hr0.le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal c * eLpNorm w p ν := by gcongr

/-- **Hölder's inequality in extended-valued `∫⁻` form**, raised to the power `r`: the `L¹`
integral of `u : α → ℝ≥0∞` is controlled by its `L^r` integral at the cost of the factor
`μ univ ^ (r - 1)`.  Stated for an `ℝ≥0∞`-valued `u`, so a norm-valued application passes
`fun x => ‖f x‖ₑ`; no measurability of `u` is needed.

On a finite measure space this is the nesting `L^r ⊆ L¹`; for a general `μ` it is only the
displayed inequality, which does not by itself give that inclusion.  No finiteness is assumed, and
the bound is not vacuous when `μ univ = ∞`: arithmetic in `ℝ≥0∞` makes the right-hand side `0`
rather than `∞` whenever `∫⁻ ‖f‖ₑ ^ r = 0`, and the inequality still holds there: a zero lower
integral of `u ^ r` forces a zero lower integral of `u`.  (This does not make a nonmeasurable `u`
vanish almost everywhere.) -/
theorem rpow_lintegral_le_measure_univ_rpow_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → ℝ≥0∞} {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x, u x ∂μ) ^ r ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, u x ^ r ∂μ := by
  have main (g : α → ℝ≥0∞) (hu : AEMeasurable g μ) :
      (∫⁻ x, g x ∂μ) ^ r ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, g x ^ r ∂μ := by
    have hf : AEStronglyMeasurable g μ := hu.aestronglyMeasurable
    have hr0 : (0 : ℝ) < r := one_pos.trans_le hr
    have hCr : eLpNorm g (ENNReal.ofReal r) μ = (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top hf,
        ENNReal.toReal_ofReal hr0.le]
      simp only [eNorm_eq_self]
    have holder : ∫⁻ x, g x ∂μ
        ≤ (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) * μ Set.univ ^ (1 - 1 / r) := by
      have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
      have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := g) (μ := μ) hle hf
      rw [eLpNorm_one_eq_lintegral_eNorm hf, hCr, ENNReal.toReal_one,
        ENNReal.toReal_ofReal hr0.le, div_one] at this
      simpa only [eNorm_eq_self] using this
    have hinv : 1 / r * r = 1 := by field_simp
    have hexp : (1 - 1 / r) * r = r - 1 := by field_simp
    calc (∫⁻ x, g x ∂μ) ^ r
        ≤ ((∫⁻ x, g x ^ r ∂μ) ^ (1 / r) * μ Set.univ ^ (1 - 1 / r)) ^ r :=
          ENNReal.rpow_le_rpow holder hr0.le
      _ = ((∫⁻ x, g x ^ r ∂μ) ^ (1 / r)) ^ r * (μ Set.univ ^ (1 - 1 / r)) ^ r :=
          ENNReal.mul_rpow_of_nonneg _ _ hr0.le
      _ = (∫⁻ x, g x ^ r ∂μ) * μ Set.univ ^ (r - 1) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hinv, hexp, ENNReal.rpow_one]
      _ = μ Set.univ ^ (r - 1) * ∫⁻ x, g x ^ r ∂μ := mul_comm _ _
  -- Replace `u` by a measurable minorant `g ≤ u` with the same lower integral.
  obtain ⟨g, hgm, hgu, hg⟩ := exists_measurable_le_lintegral_eq μ u
  calc (∫⁻ x, u x ∂μ) ^ r = (∫⁻ x, g x ∂μ) ^ r := by rw [hg]
    _ ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, g x ^ r ∂μ := main g hgm.aemeasurable
    _ ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, u x ^ r ∂μ := by
        gcongr with x
        exact hgu x

end TauCeti

end
end


/- Source TauCeti.MeasureTheory.Function.Lp.LinearIsometry, input SHA256 37e567bd383c07c99b381c50f2d0fa4ea8a99ad4e784ed7e9bf1068205c04ca2 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
# Postcomposition on `Lᵖ` by linear isometries and linear isometry equivalences

Mathlib defines `ContinuousLinearMap.compLpL` for postcomposing `Lp E p μ` classes with a
continuous linear map `E →SL[σ] F`, giving a continuous linear map `Lp E p μ →SL[σ] Lp F p μ`.
When the map is a linear isometry `f : E →ₛₗᵢ[σ] F` or a linear isometry equivalence
`e : E ≃ₛₗᵢ[σ] F`, pointwise postcomposition preserves `eLpNorm` identically (over any normed
rings, without requiring a nontrivially normed field) and therefore lifts to a linear isometry
`LinearIsometry.compLpₗᵢ` or linear isometry equivalence `LinearIsometryEquiv.compLpₗᵢ` between
`Lp E p μ` and `Lp F p μ`.

Moreover, for `1 ≤ p < ∞`, any strongly (pointwise) continuous family of linear isometries
`f : X → (E →ₛₗᵢ[σ] F)` induces a jointly continuous map
`(x, u) ↦ (f x).compLpₗᵢ p μ u` on `X × Lp E p μ`, proved by density of `Lᵖ` simple functions
and uniform 1-Lipschitzness in the `Lᵖ` variable.

## Main definitions

* `LinearIsometry.compLpₗᵢ`: postcomposition on `Lp E p μ` with a semilinear isometry
  `f : E →ₛₗᵢ[σ] F`, bundled as `Lp E p μ →ₛₗᵢ[σ] Lp F p μ`.
* `LinearIsometryEquiv.compLpₗᵢ`: postcomposition on `Lp E p μ` with a semilinear isometric
  equivalence `e : E ≃ₛₗᵢ[σ] F`, bundled as `Lp E p μ ≃ₛₗᵢ[σ] Lp F p μ`.

## Main results

* `LinearIsometry.coeFn_compLpₗᵢ` and `LinearIsometryEquiv.coeFn_compLpₗᵢ`: almost-everywhere
  pointwise formulas for postcomposition on `Lᵖ`.
* `LinearIsometry.compLpₗᵢ_id`, `LinearIsometry.compLpₗᵢ_comp`,
  `LinearIsometryEquiv.compLpₗᵢ_symm`, `LinearIsometryEquiv.compLpₗᵢ_refl`, and
  `LinearIsometryEquiv.compLpₗᵢ_trans`: functoriality and inverse compatibility.
* `LinearIsometry.compLpₗᵢ_indicatorConstLp` and
  `LinearIsometryEquiv.compLpₗᵢ_indicatorConstLp`: action on indicator `Lᵖ` classes.
* `LinearIsometry.continuous_compLpₗᵢ` and `LinearIsometryEquiv.continuous_compLpₗᵢ`: joint
  continuity on `X × Lp E p μ` for `1 ≤ p < ∞` from pointwise continuity in `X`.
-/

section

noncomputable section

open _root_.MeasureTheory
open scoped ENNReal

namespace LinearIsometry

variable {α 𝕜 𝕜' 𝕜'' E F G : Type*} [MeasurableSpace α]
  [NormedRing 𝕜] [NormedRing 𝕜'] [NormedRing 𝕜'']
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [NormedAddCommGroup F] [Module 𝕜' F] [IsBoundedSMul 𝕜' F]
  [NormedAddCommGroup G] [Module 𝕜'' G] [IsBoundedSMul 𝕜'' G]
  {σ : 𝕜 →+* 𝕜'} {τ : 𝕜' →+* 𝕜''} {ρ : 𝕜 →+* 𝕜''}

/-- Postcomposing `Lᵖ` classes with a semilinear isometry `f : E →ₛₗᵢ[σ] F`, bundled as a
semilinear isometry `Lp E p μ →ₛₗᵢ[σ] Lp F p μ`. -/
def compLpₗᵢ (f : E →ₛₗᵢ[σ] F) (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    Lp E p μ →ₛₗᵢ[σ] Lp F p μ where
  toFun u := f.isometry.lipschitzWith.compLp (map_zero f) u
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [f.isometry.lipschitzWith.coeFn_compLp (map_zero f) (u + v),
      Lp.coeFn_add u v,
      Lp.coeFn_add (f.isometry.lipschitzWith.compLp (map_zero f) u)
        (f.isometry.lipschitzWith.compLp (map_zero f) v),
      f.isometry.lipschitzWith.coeFn_compLp (map_zero f) u,
      f.isometry.lipschitzWith.coeFn_compLp (map_zero f) v] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₂, h₃, h₄, h₅, Function.comp_apply, Pi.add_apply, map_add]
  map_smul' c u := by
    refine Lp.ext ?_
    filter_upwards [f.isometry.lipschitzWith.coeFn_compLp (map_zero f) (c • u),
      Lp.coeFn_smul c u,
      Lp.coeFn_smul (σ c) (f.isometry.lipschitzWith.compLp (map_zero f) u),
      f.isometry.lipschitzWith.coeFn_compLp (map_zero f) u] with x h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₃, h₄, Function.comp_apply, Pi.smul_apply, map_smulₛₗ]
  norm_map' u := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (f.isometry.lipschitzWith.coeFn_compLp (map_zero f) u),
      eLpNorm_congr_norm_ae (f := ⇑f ∘ ↑↑u)
        (f.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
        (Lp.aestronglyMeasurable u) (.of_forall fun x => f.norm_map (u x))]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}

/-- Pointwise a.e. formula for `LinearIsometry.compLpₗᵢ`. -/
theorem coeFn_compLpₗᵢ (f : E →ₛₗᵢ[σ] F) (u : Lp E p μ) :
    f.compLpₗᵢ p μ u =ᵐ[μ] fun x => f (u x) :=
  f.isometry.lipschitzWith.coeFn_compLp (map_zero f) u

@[simp]
theorem compLpₗᵢ_id :
    (LinearIsometry.id : E →ₗᵢ[𝕜] E).compLpₗᵢ p μ = LinearIsometry.id := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [(LinearIsometry.id : E →ₗᵢ[𝕜] E).coeFn_compLpₗᵢ u] with x hx
  exact hx

theorem compLpₗᵢ_comp [RingHomCompTriple σ τ ρ] (g : F →ₛₗᵢ[τ] G) (f : E →ₛₗᵢ[σ] F) :
    (g.comp f).compLpₗᵢ p μ = (g.compLpₗᵢ p μ).comp (f.compLpₗᵢ p μ) := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [(g.comp f).coeFn_compLpₗᵢ u, g.coeFn_compLpₗᵢ (f.compLpₗᵢ p μ u),
    f.coeFn_compLpₗᵢ u] with x h₁ h₂ h₃
  simp only [h₁, h₂, h₃, coe_comp, Function.comp_apply]

/-- Postcomposition with a linear isometry commutes with `indicatorConstLp`. -/
@[simp]
theorem compLpₗᵢ_indicatorConstLp (f : E →ₛₗᵢ[σ] F) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (c : E) :
    f.compLpₗᵢ p μ (indicatorConstLp p hs hμs c) = indicatorConstLp p hs hμs (f c) := by
  refine Lp.ext ?_
  filter_upwards [f.coeFn_compLpₗᵢ (indicatorConstLp p hs hμs c),
    (indicatorConstLp_coeFn : ⇑(indicatorConstLp p hs hμs c) =ᵐ[μ] _),
    (indicatorConstLp_coeFn : ⇑(indicatorConstLp p hs hμs (f c)) =ᵐ[μ] _)]
    with x hx₁ hx₂ hx₃
  rw [hx₁, hx₂, hx₃]
  exact (congrFun (Set.indicator_comp_of_zero (f := fun _ => c) (map_zero f)) x).symm

/-- A pointwise continuous family of linear isometries acts jointly continuously on `X × Lp E p μ`
for `1 ≤ p < ∞`. -/
theorem continuous_compLpₗᵢ {X : Type*} [TopologicalSpace X] (hp : p ≠ ∞)
    {f : X → E →ₛₗᵢ[σ] F} (hf : ∀ c : E, Continuous fun x => f x c) :
    Continuous fun q : X × Lp E p μ => (f q.1).compLpₗᵢ p μ q.2 := by
  refine continuous_prod_of_dense_continuous_lipschitzWith' _ 1
    (Lp.simpleFunc.denseRange hp)
    (fun x => ((f x).compLpₗᵢ p μ).isometry.lipschitzWith) ?_
  rintro _ ⟨φ, rfl⟩
  induction φ using Lp.simpleFunc.induction (one_pos.trans_le Fact.out).ne' hp with
  | indicatorConst c hs hμs =>
    simp_rw [Lp.simpleFunc.coe_indicatorConst, compLpₗᵢ_indicatorConstLp]
    have hlip : LipschitzWith (Real.toNNReal (μ.real _ ^ (1 / p.toReal)))
        (fun d : F => indicatorConstLp p hs hμs.ne d) :=
      LipschitzWith.of_dist_le_mul fun d₁ d₂ => by
        rw [dist_eq_norm, dist_eq_norm, indicatorConstLp_sub]
        exact norm_indicatorConstLp_le.trans
          (by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
    exact hlip.continuous.comp (hf c)
  | add _ _ _ hu hv =>
    simpa only [AddSubgroup.coe_add, map_add, Pi.add_def] using hu.add hv

end LinearIsometry

namespace LinearIsometryEquiv

variable {α 𝕜 𝕜' 𝕜'' E F G : Type*} [MeasurableSpace α]
  [NormedRing 𝕜] [NormedRing 𝕜'] [NormedRing 𝕜'']
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [NormedAddCommGroup F] [Module 𝕜' F] [IsBoundedSMul 𝕜' F]
  [NormedAddCommGroup G] [Module 𝕜'' G] [IsBoundedSMul 𝕜'' G]
  {σ : 𝕜 →+* 𝕜'} {σ' : 𝕜' →+* 𝕜} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {τ : 𝕜' →+* 𝕜''} {τ' : 𝕜'' →+* 𝕜'} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
  {ρ : 𝕜 →+* 𝕜''} {ρ' : 𝕜'' →+* 𝕜} [RingHomInvPair ρ ρ'] [RingHomInvPair ρ' ρ]

/-- Postcomposing `Lᵖ` classes with a semilinear isometric equivalence `e : E ≃ₛₗᵢ[σ] F`, bundled
as a semilinear isometric equivalence `Lp E p μ ≃ₛₗᵢ[σ] Lp F p μ`. -/
def compLpₗᵢ (e : E ≃ₛₗᵢ[σ] F) (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    Lp E p μ ≃ₛₗᵢ[σ] Lp F p μ :=
  LinearIsometryEquiv.ofLinearIsometry
    (e.toLinearIsometry.compLpₗᵢ p μ)
    (e.symm.toLinearIsometry.compLpₗᵢ p μ).toLinearMap
    (LinearMap.ext fun v => by
      refine Lp.ext ?_
      filter_upwards [e.toLinearIsometry.coeFn_compLpₗᵢ (e.symm.toLinearIsometry.compLpₗᵢ p μ v),
        e.symm.toLinearIsometry.coeFn_compLpₗᵢ v] with x h₁ h₂
      simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, LinearMap.id_apply,
        h₁, h₂, coe_toLinearIsometry, apply_symm_apply])
    (LinearMap.ext fun u => by
      refine Lp.ext ?_
      filter_upwards [e.symm.toLinearIsometry.coeFn_compLpₗᵢ (e.toLinearIsometry.compLpₗᵢ p μ u),
        e.toLinearIsometry.coeFn_compLpₗᵢ u] with x h₁ h₂
      simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, LinearMap.id_apply,
        h₁, h₂, coe_toLinearIsometry, symm_apply_apply])

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}

@[simp]
theorem toLinearIsometry_compLpₗᵢ (e : E ≃ₛₗᵢ[σ] F) :
    (e.compLpₗᵢ p μ).toLinearIsometry = e.toLinearIsometry.compLpₗᵢ p μ :=
  (rfl)

/-- Pointwise a.e. formula for `LinearIsometryEquiv.compLpₗᵢ`. -/
theorem coeFn_compLpₗᵢ (e : E ≃ₛₗᵢ[σ] F) (u : Lp E p μ) :
    e.compLpₗᵢ p μ u =ᵐ[μ] fun x => e (u x) :=
  e.toLinearIsometry.coeFn_compLpₗᵢ u

@[simp]
theorem compLpₗᵢ_symm (e : E ≃ₛₗᵢ[σ] F) :
    (e.compLpₗᵢ p μ).symm = e.symm.compLpₗᵢ p μ := by
  ext1 v
  exact (rfl)

@[simp]
theorem compLpₗᵢ_refl :
    (LinearIsometryEquiv.refl 𝕜 E).compLpₗᵢ p μ = LinearIsometryEquiv.refl 𝕜 (Lp E p μ) := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [(LinearIsometryEquiv.refl 𝕜 E).coeFn_compLpₗᵢ u] with x hx
  exact hx

theorem compLpₗᵢ_trans [RingHomCompTriple σ τ ρ] [RingHomCompTriple τ' σ' ρ']
    (e : E ≃ₛₗᵢ[σ] F) (e' : F ≃ₛₗᵢ[τ] G) :
    (e.trans e').compLpₗᵢ p μ = (e.compLpₗᵢ p μ).trans (e'.compLpₗᵢ p μ) := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [(e.trans e').coeFn_compLpₗᵢ u, e'.coeFn_compLpₗᵢ (e.compLpₗᵢ p μ u),
    e.coeFn_compLpₗᵢ u] with x h₁ h₂ h₃
  rw [h₁, trans_apply, trans_apply, h₂, h₃]

/-- Postcomposition with a linear isometric equivalence commutes with `indicatorConstLp`. -/
@[simp]
theorem compLpₗᵢ_indicatorConstLp (e : E ≃ₛₗᵢ[σ] F) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (c : E) :
    e.compLpₗᵢ p μ (indicatorConstLp p hs hμs c) = indicatorConstLp p hs hμs (e c) :=
  e.toLinearIsometry.compLpₗᵢ_indicatorConstLp hs hμs c

/-- A pointwise continuous family of linear isometric equivalences acts jointly continuously on
`X × Lp E p μ` for `1 ≤ p < ∞`. -/
theorem continuous_compLpₗᵢ {X : Type*} [TopologicalSpace X] (hp : p ≠ ∞)
    {e : X → E ≃ₛₗᵢ[σ] F} (he : ∀ c : E, Continuous fun x => e x c) :
    Continuous fun q : X × Lp E p μ => (e q.1).compLpₗᵢ p μ q.2 :=
  LinearIsometry.continuous_compLpₗᵢ hp (f := fun x => (e x).toLinearIsometry) he

end LinearIsometryEquiv

end
end
end


/- Source TauCeti.MeasureTheory.Function.Lp.Basic, input SHA256 00c9bb06e71949493aab1022b546bf41434fbf61bc751ec405ea67a71d0179d4 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
# Sums, linear combinations, semilinear compositions, and `RCLike` coordinates in `Lᵖ`

Mathlib provides `MeasureTheory.MemLp.toLp_zero`, `MeasureTheory.MemLp.toLp_add`, and
`MeasureTheory.Lp.coeFn_finsetSum`, as well as `MeasureTheory.memLp_finsetSum` and
`MeasureTheory.memLp_finsetSum'`. This file records the companion identities identifying the `Lp`
class of a finite sum of `Lᵖ` functions with the sum of their `Lp` classes, for any `MemLp`
witness on the sum, and registers `Unique (Lp E p (0 : Measure α))` on the zero measure.

Mathlib describes the representatives of sums, negatives and scalar multiples in `Lᵖ` almost
everywhere (`MeasureTheory.Lp.coeFn_add` and its siblings); this file records the forms that
transport almost-everywhere descriptions `⇑u =ᵐ[μ] g` of the summands, which compute the
representatives of linear combinations.

Mathlib composes `f : Lp E p μ` with `L : E →SL[σ] F` both as an element `L.compLp f` and through
the bundled continuous semilinear map `L.compLpL p μ`; this file records that the two agree, and
that for `1 ≤ p` the postcomposition `LinearIsometry.compLpₗᵢ` by a semilinear isometry underlies
`ContinuousLinearMap.compLpL`. Specializing `compLpₗᵢ` and `compLpL` to `RCLike.ofRealLI`,
`RCLike.reCLM`, and `RCLike.imCLM` defines the scalar inclusion `MeasureTheory.Lp.ofRealLI` and the
real and imaginary coordinate operators `MeasureTheory.Lp.reCLM` and `MeasureTheory.Lp.imCLM`
between `Lp ℝ p μ` and `Lp 𝕜 p μ`.

## Main declarations

* `MeasureTheory.MemLp.toLp_finsetSum'`: `hsum.toLp (∑ i ∈ s, f i) = ∑ i ∈ s, (hf i).toLp (f i)`.
* `MeasureTheory.MemLp.toLp_finsetSum`:
  `hsum.toLp (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, (hf i).toLp (f i)`.
* `MeasureTheory.Lp.coeFn_add_ae_eq_of_ae_eq`, `MeasureTheory.Lp.coeFn_sub_ae_eq_of_ae_eq`,
  `MeasureTheory.Lp.coeFn_neg_ae_eq_of_ae_eq`, `MeasureTheory.Lp.coeFn_smul_ae_eq_of_ae_eq`: if
  `⇑u =ᵐ[μ] g` and `⇑v =ᵐ[μ] h`, then `⇑(u + v) =ᵐ[μ] g + h`, and similarly for `-` and `•`.
* `ContinuousLinearMap.compLpL_apply`: the bundled composition applied to `f` is `L.compLp f`.
* `LinearIsometry.toContinuousLinearMap_compLpₗᵢ`: postcomposition of `Lp` classes by a
  semilinear isometry (`LinearIsometry.compLpₗᵢ`) underlies `ContinuousLinearMap.compLpL`.
* `MeasureTheory.Lp.instUniqueZero`: `Unique (Lp E p (0 : Measure α))`.
* `MeasureTheory.Lp.ofRealLI`, `MeasureTheory.Lp.reCLM`, `MeasureTheory.Lp.imCLM`: scalar inclusion
  and real/imaginary parts on `Lp 𝕜 p μ` for an `RCLike` field `𝕜`.
-/

section

open scoped ENNReal

namespace MeasureTheory.MemLp

variable {α E ι : Type*} {_ : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  {p : ℝ≥0∞} {s : Finset ι} {f : ι → α → E}

/-- The `Lp` class of a finite sum of `Lᵖ` functions is the sum of their `Lp` classes. -/
theorem toLp_finsetSum' (hsum : MemLp (∑ i ∈ s, f i) p μ) (hf : ∀ i, MemLp (f i) p μ) :
    hsum.toLp (∑ i ∈ s, f i) = ∑ i ∈ s, (hf i).toLp (f i) :=
  Lp.ext_iff.2 <| hsum.coeFn_toLp.trans <|
    (eventuallyEq_sum fun i _ ↦ (hf i).coeFn_toLp.symm).trans
      (Lp.coeFn_finsetSum s fun i ↦ (hf i).toLp (f i)).symm

/-- The `Lp` class of a pointwise finite sum `fun x ↦ ∑ i ∈ s, f i x` of `Lᵖ` functions is the
sum of their `Lp` classes. -/
theorem toLp_finsetSum (hsum : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ) (hf : ∀ i, MemLp (f i) p μ) :
    hsum.toLp (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, (hf i).toLp (f i) := by
  convert (memLp_finsetSum' s fun i _ ↦ hf i).toLp_finsetSum' hf using 1
  exact toLp_congr _ _ (.of_forall fun x ↦ (Finset.sum_apply x s f).symm)

end MeasureTheory.MemLp

namespace MeasureTheory.Lp

variable {α E 𝕜 : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup E] {u v : Lp E p μ} {g h : α → E}

/-- If `u` and `v` are almost everywhere `g` and `h`, then `u + v` is almost everywhere `g + h`. -/
theorem coeFn_add_ae_eq_of_ae_eq (hu : ⇑u =ᵐ[μ] g) (hv : ⇑v =ᵐ[μ] h) : ⇑(u + v) =ᵐ[μ] g + h :=
  (coeFn_add u v).trans (hu.add hv)

/-- If `u` and `v` are almost everywhere `g` and `h`, then `u - v` is almost everywhere `g - h`. -/
theorem coeFn_sub_ae_eq_of_ae_eq (hu : ⇑u =ᵐ[μ] g) (hv : ⇑v =ᵐ[μ] h) : ⇑(u - v) =ᵐ[μ] g - h :=
  (coeFn_sub u v).trans (hu.sub hv)

/-- If `u` is almost everywhere `g`, then `-u` is almost everywhere `-g`. -/
theorem coeFn_neg_ae_eq_of_ae_eq (hu : ⇑u =ᵐ[μ] g) : ⇑(-u) =ᵐ[μ] -g :=
  (coeFn_neg u).trans hu.neg

/-- If `u` is almost everywhere `g`, then `c • u` is almost everywhere `c • g`. -/
theorem coeFn_smul_ae_eq_of_ae_eq [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (c : 𝕜)
    (hu : ⇑u =ᵐ[μ] g) : ⇑(c • u) =ᵐ[μ] c • g :=
  (coeFn_smul c u).trans (hu.const_smul c)

end MeasureTheory.Lp

namespace ContinuousLinearMap

open _root_.MeasureTheory

variable {α E F 𝕜 𝕜' : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜' F]

/-- The bundled composition `L.compLpL p μ` applied to `f` is the composition `L.compLp f`. -/
@[simp]
theorem compLpL_apply [Fact (1 ≤ p)] (L : E →SL[σ] F) (f : Lp E p μ) :
    L.compLpL p μ f = L.compLp f :=
  rfl

end ContinuousLinearMap

noncomputable section

namespace LinearIsometry

variable {α 𝕜₁ 𝕜₂ E F : Type*} {m : MeasurableSpace α}
  [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ]
  [NormedAddCommGroup E] [NormedSpace 𝕜₁ E] [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- The continuous linear map underlying `LinearIsometry.compLpₗᵢ` is
`ContinuousLinearMap.compLpL`. -/
@[simp]
theorem toContinuousLinearMap_compLpₗᵢ (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : MeasureTheory.Measure α)
    (L : E →ₛₗᵢ[σ] F) :
    (L.compLpₗᵢ p μ).toContinuousLinearMap = L.toContinuousLinearMap.compLpL p μ := by
  ext1 f
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [L.coeFn_compLpₗᵢ (p := p) (μ := μ) f,
    L.toContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ) f] with x h₁ h₂
  rw [coe_toContinuousLinearMap, h₁, h₂, coe_toContinuousLinearMap]

end LinearIsometry

namespace MeasureTheory.Lp

/-- On the zero measure, `Lp E p 0` has `0` as its unique element. -/
instance instUniqueZero {α E : Type*} {_ : MeasurableSpace α} [NormedAddCommGroup E]
    {p : ℝ≥0∞} : Unique (Lp E p (0 : Measure α)) where
  default := 0
  uniq _ := Lp.ext (by rw [Filter.EventuallyEq, ae_zero]; exact Filter.eventually_bot)

section RCLike

variable {α : Type*} {m : MeasurableSpace α} (𝕜 : Type*) [RCLike 𝕜]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α)

/-- Isometric scalar inclusion `Lp ℝ p μ →ₗᵢ[ℝ] Lp 𝕜 p μ` for an `RCLike` scalar field `𝕜`. -/
def ofRealLI : Lp ℝ p μ →ₗᵢ[ℝ] Lp 𝕜 p μ :=
  (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).compLpₗᵢ p μ

/-- Pointwise real-part operator `Lp 𝕜 p μ →L[ℝ] Lp ℝ p μ`. -/
def reCLM : Lp 𝕜 p μ →L[ℝ] Lp ℝ p μ :=
  (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).compLpL p μ

/-- Pointwise imaginary-part operator `Lp 𝕜 p μ →L[ℝ] Lp ℝ p μ`. -/
def imCLM : Lp 𝕜 p μ →L[ℝ] Lp ℝ p μ :=
  (RCLike.imCLM : 𝕜 →L[ℝ] ℝ).compLpL p μ

variable {𝕜 p μ}

/-- `Lp.ofRealLI` casts representatives from `ℝ` to `𝕜` almost everywhere. -/
theorem coeFn_ofRealLI (f : Lp ℝ p μ) :
    ofRealLI 𝕜 p μ f =ᵐ[μ] fun x ↦ (f x : 𝕜) :=
  (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).coeFn_compLpₗᵢ f

/-- `Lp.reCLM` takes the real part almost everywhere. -/
theorem coeFn_reCLM (f : Lp 𝕜 p μ) :
    reCLM 𝕜 p μ f =ᵐ[μ] fun x ↦ RCLike.re (f x) :=
  (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).coeFn_compLpL f

/-- `Lp.imCLM` takes the imaginary part almost everywhere. -/
theorem coeFn_imCLM (f : Lp 𝕜 p μ) :
    imCLM 𝕜 p μ f =ᵐ[μ] fun x ↦ RCLike.im (f x) :=
  (RCLike.imCLM : 𝕜 →L[ℝ] ℝ).coeFn_compLpL f

/-- Real part is a left inverse to `Lp.ofRealLI`. -/
@[simp]
theorem reCLM_ofRealLI (f : Lp ℝ p μ) : reCLM 𝕜 p μ (ofRealLI 𝕜 p μ f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reCLM (ofRealLI 𝕜 p μ f), coeFn_ofRealLI (𝕜 := 𝕜) f] with x h₁ h₂
  rw [h₁, h₂, RCLike.ofReal_re]

/-- Imaginary part vanishes on `Lp.ofRealLI`. -/
@[simp]
theorem imCLM_ofRealLI (f : Lp ℝ p μ) : imCLM 𝕜 p μ (ofRealLI 𝕜 p μ f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_imCLM (ofRealLI 𝕜 p μ f), coeFn_ofRealLI (𝕜 := 𝕜) f,
    coeFn_zero ℝ p μ] with x h₁ h₂ h₀
  rw [h₁, h₂, h₀, Pi.zero_apply, RCLike.ofReal_im]

/-- Over `ℝ`, `Lp.ofRealLI` is the identity linear isometry. -/
@[simp]
theorem ofRealLI_real : ofRealLI ℝ p μ = LinearIsometry.id := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_ofRealLI (𝕜 := ℝ) f] with x hx
  simpa using hx

/-- Over `ℝ`, `Lp.reCLM` is the identity continuous linear map. -/
@[simp]
theorem reCLM_real : reCLM ℝ p μ = ContinuousLinearMap.id ℝ (Lp ℝ p μ) := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_reCLM f] with x hx
  simpa using hx

/-- When `(RCLike.I : 𝕜) = 0`, `Lp.imCLM` is the zero operator. -/
theorem imCLM_eq_zero_of_I_eq_zero (hI : (RCLike.I : 𝕜) = 0) : imCLM 𝕜 p μ = 0 := by
  have him0 : (RCLike.imCLM : 𝕜 →L[ℝ] ℝ) = (0 : ℝ) • RCLike.imCLM := by
    ext z
    simp [RCLike.im_eq_zero hI]
  rw [imCLM, him0, ContinuousLinearMap.smul_compLpL]
  ext f : 1
  simp

/-- Over `ℝ`, `Lp.imCLM` is the zero operator. -/
@[simp]
theorem imCLM_real : imCLM ℝ p μ = 0 :=
  imCLM_eq_zero_of_I_eq_zero RCLike.I_to_real

/-- Multiplying by `RCLike.I` sends the real part to minus the imaginary part. -/
@[simp]
theorem reCLM_I_smul (f : Lp 𝕜 p μ) :
    reCLM 𝕜 p μ ((RCLike.I : 𝕜) • f) = -imCLM 𝕜 p μ f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reCLM ((RCLike.I : 𝕜) • f), coeFn_smul (RCLike.I : 𝕜) f,
    coeFn_neg (imCLM 𝕜 p μ f), coeFn_imCLM f] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, Pi.smul_apply, Pi.neg_apply, h₄, smul_eq_mul, RCLike.I_mul_re]

/-- Real part vanishes on `I • ofRealLI g`. -/
theorem reCLM_I_smul_ofRealLI (g : Lp ℝ p μ) :
    reCLM 𝕜 p μ ((RCLike.I : 𝕜) • ofRealLI 𝕜 p μ g) = 0 := by
  simp

/-- Multiplying by `RCLike.I` scales the real part by `RCLike.im (RCLike.I : 𝕜)` in the imaginary
coordinate. -/
@[simp]
theorem imCLM_I_smul (f : Lp 𝕜 p μ) :
    imCLM 𝕜 p μ ((RCLike.I : 𝕜) • f) = RCLike.im (RCLike.I : 𝕜) • reCLM 𝕜 p μ f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_imCLM ((RCLike.I : 𝕜) • f), coeFn_smul (RCLike.I : 𝕜) f,
    coeFn_smul (RCLike.im (RCLike.I : 𝕜)) (reCLM 𝕜 p μ f), coeFn_reCLM f] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₄]
  simp [RCLike.mul_im]

/-- When `RCLike.im (RCLike.I : 𝕜) = 1`, `Lp.imCLM` recovers `g` from `I • ofRealLI g`. -/
theorem imCLM_I_smul_ofRealLI (hI : RCLike.im (RCLike.I : 𝕜) = 1) (g : Lp ℝ p μ) :
    imCLM 𝕜 p μ ((RCLike.I : 𝕜) • ofRealLI 𝕜 p μ g) = g := by
  simp [hI]

/-- Every `f : Lp 𝕜 p μ` decomposes into real and imaginary parts in `Lp ℝ p μ`. -/
theorem ofRealLI_reCLM_add_I_smul_imCLM (f : Lp 𝕜 p μ) :
    ofRealLI 𝕜 p μ (reCLM 𝕜 p μ f) + (RCLike.I : 𝕜) • ofRealLI 𝕜 p μ (imCLM 𝕜 p μ f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_add (ofRealLI 𝕜 p μ (reCLM 𝕜 p μ f))
      ((RCLike.I : 𝕜) • ofRealLI 𝕜 p μ (imCLM 𝕜 p μ f)),
    coeFn_ofRealLI (𝕜 := 𝕜) (reCLM 𝕜 p μ f), coeFn_reCLM f,
    coeFn_smul (RCLike.I : 𝕜) (ofRealLI 𝕜 p μ (imCLM 𝕜 p μ f)),
    coeFn_ofRealLI (𝕜 := 𝕜) (imCLM 𝕜 p μ f), coeFn_imCLM f] with x hadd hre₁ hre₂ hsmul him₁ him₂
  simp only [hadd, Pi.add_apply, hre₁, hre₂, hsmul, Pi.smul_apply, him₁, him₂, smul_eq_mul]
  rw [mul_comm, RCLike.re_add_im]

end RCLike

end MeasureTheory.Lp

end

end
end


/- Source TauCeti.Data.ENNReal.Inv, input SHA256 e84c192a9099ef72a30697d2af038e289f67fa163f05c4386e21878004fe962d -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/






/-!
# Division estimates in `ℝ≥0∞`

For `a ≤ b` in `ℝ≥0∞` the difference `1 - a / b` lies in `[0, 1]`, and it is read in `ℝ` as
`1 - a.toReal / b.toReal`; when `a < b` it is positive. With `a = n` the dimension and `b = p` an
integrability exponent, this is the Hölder exponent `1 - n / p` of Morrey's embedding, which is `1`
for `p = ∞`.

The file also records exhaustion of an extended nonnegative function by its positive level sets,
and the absorption step of elliptic estimates: a finite quantity bounded by `b` plus half of itself
is at most `2 b`.

## Main declarations

* `ENNReal.toReal_one_sub_div`: `(1 - a / b).toReal = 1 - a.toReal / b.toReal` for `a ≤ b`.
* `ENNReal.one_sub_one_div_toReal_nonneg`: for `1 ≤ p`, the Hölder exponent `1 - 1 / p.toReal`
  is nonnegative.
* `ENNReal.one_le_toReal_sub_one`: a finite exponent `2 ≤ r` has `1 ≤ r.toReal - 1`.
* `ENNReal.one_div_toReal_sub_one_div_toReal_nonneg`: for `0 < p ≤ q`, the exponent
  `1 / p.toReal - 1 / q.toReal` is nonnegative.
* `ENNReal.two_le_of_toReal_inv_le`: an exponent `r ≠ 0` with `1 / r ≤ 1 / 2` satisfies `2 ≤ r`.
* `ENNReal.toNNReal_one_sub_div_pos`: `0 < (1 - a / b).toNNReal` for `a < b`.
* `ENNReal.inv_le_inv_mul_add_and_inv_mul_le_inv`: for `n ≤ (j + 1) p`, the exponent
  `q = (j + 1) p` satisfies `1/p ≤ 1/q + j/n` and `1/q ≤ 1/p`.
* `ENNReal.exists_nnreal_two_le_inv_sub_lt_and_inv_add_le_one`: for `r > 1` and `n > 0` with
  `n (2 - r) < 2 r`, a finite exponent `t ≥ 2` with `1/2 - 1/t < 1/n` and `1/r + 1/t ≤ 1`.
* `ENNReal.exists_inv_lt_inv_add_inv_two_and_inv_add_inv_le_iff`: for `0 < q < 2`, an exponent
  `s` with `q⁻¹ < s⁻¹ + 2⁻¹` and `p⁻¹ + s⁻¹ ≤ q⁻¹` exists exactly when `2 < p`.
* `ENNReal.le_mul_two_of_le_add_div_two`: the absorption step `a ≤ b + a / 2 → a ≤ 2 b` for
  finite `a`, as used in elliptic estimates.
* `ENNReal.ofReal_pow_div_natCast_div_mul_ofReal_natCast_mul`: the cancellation
  `ofReal (d ^ n / n) / m * ofReal (n * a) = ofReal (a * d ^ n / m.toReal)` for `m` finite and
  nonzero.
-/

section

open scoped ENNReal NNReal

namespace ENNReal

/-- Restricting a nonnegative function to the levels above `1 / (n + 1)` is monotone in `n`. -/
theorem monotone_indicator_inv_natCast_add_one_le {X : Type*} (f : X → ℝ≥0∞) :
    Monotone (fun n : ℕ => {x | (n + 1 : ℝ≥0∞)⁻¹ ≤ f x}.indicator f) := by
  intro m n hmn
  exact Set.indicator_le_indicator_of_subset
    (fun x hx => (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans hx)
    (fun _ => bot_le)

/-- The restrictions to the levels above `1 / (n + 1)` exhaust any nonnegative function. -/
theorem iSup_indicator_inv_natCast_add_one_le {X : Type*} (f : X → ℝ≥0∞) :
    (fun x => ⨆ n : ℕ, {x | (n + 1 : ℝ≥0∞)⁻¹ ≤ f x}.indicator f x) = f := by
  classical
  funext x
  apply le_antisymm
  · exact iSup_le fun n => Set.indicator_le_self _ f x
  · by_cases hx : f x = 0
    · simp [hx]
    obtain ⟨n, hn⟩ := exists_inv_nat_lt hx
    have hxn : (n + 1 : ℝ≥0∞)⁻¹ ≤ f x :=
      (ENNReal.inv_le_inv.mpr (le_add_of_nonneg_right zero_le)).trans hn.le
    exact le_iSup_of_le n (by simp [hxn])

/-- For `a ≤ b`, the difference `1 - a / b` is read in `ℝ` as `1 - a.toReal / b.toReal`. -/
@[simp]
theorem toReal_one_sub_div {a b : ℝ≥0∞} (hab : a ≤ b) :
    (1 - a / b).toReal = 1 - a.toReal / b.toReal := by
  rw [toReal_sub_of_le (div_le_of_le_mul (by simpa using hab)) one_ne_top, toReal_div, toReal_one]

/-- For `a < b`, the difference `1 - a / b` is positive, even after truncation to `ℝ≥0`. -/
theorem toNNReal_one_sub_div_pos {a b : ℝ≥0∞} (hab : a < b) : 0 < (1 - a / b).toNNReal :=
  toNNReal_pos (tsub_pos_of_lt (div_lt_of_lt_mul (by simpa using hab))).ne'
    (sub_ne_top one_ne_top)

/-- For `1 ≤ p`, the Hölder exponent `1 - 1 / p` is nonnegative (with `p = ∞` giving `1`). -/
theorem one_sub_one_div_toReal_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) : 0 ≤ 1 - 1 / p.toReal := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp
  · have h1p : (1 : ℝ) ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top hp
    exact sub_nonneg.2 (div_le_one_of_le₀ h1p (by positivity))

/-- A finite exponent `2 ≤ r` has `1 ≤ r - 1`, read in `ℝ`. -/
theorem one_le_toReal_sub_one {r : ℝ≥0∞} (hr : r ≠ ∞) (hr2 : 2 ≤ r) : 1 ≤ r.toReal - 1 := by
  have := toReal_mono hr hr2
  simp only [toReal_ofNat] at this
  linarith

/-- For `0 < p ≤ q`, the difference `1 / p - 1 / q` of reciprocal exponents is nonnegative (with
`1 / ∞` read as `0`). It is the exponent of the measure factor in the inclusion `L^q ⊆ Lᵖ` on a
finite measure space. -/
theorem one_div_toReal_sub_one_div_toReal_nonneg {p q : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) :
    0 ≤ 1 / p.toReal - 1 / q.toReal := by
  simpa only [one_div, toReal_inv, sub_nonneg] using
    toReal_mono (inv_ne_top.2 hp) (ENNReal.inv_le_inv.2 hpq)

/-- An exponent `r ≠ 0` with `1 / r ≤ 1 / 2` satisfies `2 ≤ r`. Along a Strichartz admissible
pair this is the fact that the space exponent `r` lies on the `L^r` side of `L²`. -/
theorem two_le_of_toReal_inv_le {r : ℝ≥0∞} (hr : r ≠ 0) (h : (r⁻¹).toReal ≤ 2⁻¹) : 2 ≤ r := by
  rw [← ENNReal.inv_le_inv, ← ofReal_toReal (inv_ne_top.2 hr),
    ← ofReal_toReal (a := 2⁻¹) (by simp)]
  exact ofReal_le_ofReal (h.trans_eq (by simp))

/-- **Absorption**: a finite quantity bounded by `b` plus half of itself is at most `2 b`. -/
theorem le_mul_two_of_le_add_div_two {a b : ℝ≥0∞} (ha : a ≠ ∞) (h : a ≤ b + a / 2) :
    a ≤ b * 2 := by
  rw [← ENNReal.div_le_iff two_ne_zero ofNat_ne_top, ← ENNReal.sub_half ha]
  exact tsub_le_iff_right.2 h

/-- **The equal-step exponent ladder.** For `n ≤ (j + 1) p`, the exponent `q = (j + 1) p`
satisfies `1/p ≤ 1/q + j/n` and `1/q ≤ 1/p`: the ladder from `1/p` down to `1/q` in `j` equal
steps `1/q` has every step at most `1/n`. These are the exponent hypotheses of the Sobolev
embedding `W^{j+1,p} → W^{1,q}`. -/
theorem inv_le_inv_mul_add_and_inv_mul_le_inv {n j : ℕ} {p : ℝ≥0}
    (hkp : (n : ℝ≥0) ≤ (j + 1 : ℕ) * p) :
    (p : ℝ≥0∞)⁻¹ ≤ (((j + 1 : ℕ) * p : ℝ≥0) : ℝ≥0∞)⁻¹ + j * (n : ℝ≥0∞)⁻¹ ∧
      (((j + 1 : ℕ) * p : ℝ≥0) : ℝ≥0∞)⁻¹ ≤ (p : ℝ≥0∞)⁻¹ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hkp0 : ((j + 1 : ℕ) * p : ℝ≥0) ≠ 0 := mul_ne_zero (by positivity) hp0
  have heq : (((j + 1 : ℕ) * p : ℝ≥0) : ℝ≥0∞)⁻¹ + j * (((j + 1 : ℕ) * p : ℝ≥0) : ℝ≥0∞)⁻¹ =
      (p : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_inv hkp0, ← ENNReal.coe_inv hp0]
    norm_cast
    field_simp
    push_cast
    ring
  refine ⟨heq.symm.le.trans ?_, le_self_add.trans_eq heq⟩
  gcongr
  exact_mod_cast hkp

/-- **A finite exponent `t ≥ 2` complementing `r`.** For `n > 0` and `r > 1` with
`n (2 - r) < 2 r`, there is a finite exponent `t ≥ 2` with `1/2 - 1/t < 1/n` and `1/r + 1/t ≤ 1`:
take `1/t = min (1/2) (1 - 1/r)`. -/
theorem exists_nnreal_two_le_inv_sub_lt_and_inv_add_le_one {n : ℝ} (hn : 0 < n) {r : ℝ≥0}
    (hr : 1 < r) (hrn : n * (2 - r) < 2 * r) :
    ∃ t : ℝ≥0, 0 < t ∧ (2 : ℝ≥0∞) ≤ t ∧ 2⁻¹ - (t : ℝ)⁻¹ < n⁻¹ ∧
      (r : ℝ)⁻¹ + (t : ℝ)⁻¹ ≤ 1 := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  have h2r : (r : ℝ)⁻¹ < 2⁻¹ + n⁻¹ := by
    field_simp
    linarith
  set τ : ℝ := min 2⁻¹ (1 - (r : ℝ)⁻¹)
  have hτ0 : 0 < τ := lt_min (by norm_num) (sub_pos.2 (inv_lt_one_of_one_lt₀ hr1))
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ)⁻¹ = τ :=
    ⟨τ⁻¹.toNNReal, by rw [Real.coe_toNNReal _ (inv_nonneg.2 hτ0.le), inv_inv]⟩
  have ht0 : (0 : ℝ) < t := inv_pos.1 (ht ▸ hτ0)
  refine ⟨t, mod_cast ht0, ?_, ht ▸ sub_lt_comm.1 (lt_min ?_ ?_),
    ht ▸ le_sub_iff_add_le'.1 (min_le_right _ _)⟩
  · have : (2 : ℝ) ≤ t := by rw [← inv_le_inv₀ ht0 two_pos, ht]; exact min_le_left _ _
    exact_mod_cast this
  · linarith [inv_pos.2 hn]
  · linarith

/-- For `0 < q < 2`, an exponent `s` with `q⁻¹ < s⁻¹ + 2⁻¹` and `p⁻¹ + s⁻¹ ≤ q⁻¹` exists exactly
when `2 < p`: at `p = 2` the two conditions would force `q⁻¹ < q⁻¹`.

This is the exponent bookkeeping for the compactness of multiplication by `α ∈ L^p` from
`W^{1,q}` to `L^q` in dimension two, for `1 < q < 2` on a compact surface or a bounded domain
with Lipschitz boundary (the local form of McDuff–Salamon, *J-holomorphic Curves and Symplectic
Topology*, Lemma C.2.2). There `W^{1,q}` embeds compactly in `L^s` for every `s` below the
Sobolev exponent `2q/(2-q)`, that is for `q⁻¹ < s⁻¹ + 2⁻¹`, and Hölder's inequality on the finite
measure space maps `L^p × L^s` to `L^q` when `p⁻¹ + s⁻¹ ≤ q⁻¹`. The arithmetic itself needs
neither a domain nor `1 < q`. -/
theorem exists_inv_lt_inv_add_inv_two_and_inv_add_inv_le_iff {p q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq2 : q < 2) :
    (∃ s : ℝ≥0∞, q⁻¹ < s⁻¹ + 2⁻¹ ∧ p⁻¹ + s⁻¹ ≤ q⁻¹) ↔ 2 < p := by
  have hqtop : q⁻¹ ≠ ∞ := inv_ne_top.2 hq0
  have h2q : (2 : ℝ≥0∞)⁻¹ < q⁻¹ := ENNReal.inv_lt_inv.2 hq2
  constructor
  · rintro ⟨s, hlt, hle⟩
    have hstop : s⁻¹ ≠ ∞ := ne_top_of_le_ne_top hqtop (le_add_self.trans hle)
    have h : s⁻¹ + p⁻¹ < s⁻¹ + 2⁻¹ := by rw [add_comm]; exact hle.trans_lt hlt
    exact ENNReal.inv_lt_inv.1 ((ENNReal.add_lt_add_iff_left hstop).1 h)
  · intro hp
    have hp2 : p⁻¹ < 2⁻¹ := ENNReal.inv_lt_inv.2 hp
    have hpq : p⁻¹ ≤ q⁻¹ := (hp2.trans h2q).le
    refine ⟨(q⁻¹ - p⁻¹)⁻¹, ?_, ?_⟩
    · rw [inv_inv]
      calc q⁻¹ = q⁻¹ - p⁻¹ + p⁻¹ := (tsub_add_cancel_of_le hpq).symm
        _ < q⁻¹ - p⁻¹ + 2⁻¹ := ENNReal.add_lt_add_left (sub_ne_top hqtop) hp2
    · rw [inv_inv, add_tsub_cancel_of_le hpq]

/-- Cancelling a finite nonzero denominator `m` against the factor `n` of a product:
`ofReal (d ^ n / n) / m * ofReal (n * a) = ofReal (a * d ^ n / m)`. -/
theorem ofReal_pow_div_natCast_div_mul_ofReal_natCast_mul {n : ℕ} {d a : ℝ} {m : ℝ≥0∞}
    (hn : 0 < n) (hd : 0 ≤ d) (hm₀ : m ≠ 0) (hm_top : m ≠ ∞) :
    ENNReal.ofReal (d ^ n / n) / m * ENNReal.ofReal (n * a) =
      ENNReal.ofReal (a * d ^ n / m.toReal) := by
  have hmpos : 0 < m.toReal := toReal_pos hm₀ hm_top
  conv_lhs => rw [← ofReal_toReal hm_top]
  rw [← ENNReal.ofReal_div_of_pos hmpos, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end ENNReal

end
end


/- Source TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure, input SHA256 11b44ca6a41d20b4714cae2cc7b4d09063becb7062d38428fcb559f2d2e8febe -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
# Monotonicity and subadditivity of `eLpNorm` in the measure

For `1 ≤ p`, the `Lᵖ` seminorm is subadditive in the measure:
`eLpNorm f p (μ + ν) ≤ eLpNorm f p μ + eLpNorm f p ν`
(`MeasureTheory.eLpNorm_add_measure_le`). For `p < ∞` this is the inequality
`(a + b) ^ (1 / p) ≤ a ^ (1 / p) + b ^ (1 / p)`, and for `p = ∞` the essential supremum for
`μ + ν` is the maximum of the two essential suprema. Mathlib has the equality for `p = 1`
(`MeasureTheory.eLpNorm_one_add_measure`); for `p < 1` the inequality fails.

Restricting to a finite union of sets gives the form used to pass from local estimates to an
estimate on a set covered by finitely many pieces
(`MeasureTheory.eLpNorm_restrict_biUnion_finset_le`):
`eLpNorm f p (μ.restrict (⋃ i ∈ t, s i)) ≤ ∑ i ∈ t, eLpNorm f p (μ.restrict (s i))`.
No measurability of the sets is needed. The same bound holds on any set covered by finitely many
pieces (`MeasureTheory.eLpNorm_restrict_le_sum_of_subset_iUnion`), so a function in `Lᵖ` on each
piece is in `Lᵖ` on the covered set (`MeasureTheory.MemLp.restrict_of_subset_iUnion`).
For a function in `Lᵖ` on each piece, the same subadditivity holds for the real-valued norm
`lpNorm` (`MeasureTheory.lpNorm_restrict_le_sum_of_subset_biUnion`).

For the real-valued norm `lpNorm`, monotonicity in the measure needs `f ∈ Lᵖ(μ)`, since
`lpNorm` is `0` off `Lᵖ` (`MeasureTheory.lpNorm_mono_measure`). In particular, if `ψ = 1` on `t`,
the `Lᵖ` norm of `f` on `t` is at most that of `ψ • f`
(`MeasureTheory.lpNorm_restrict_le_lpNorm_smul`).

## Main declarations

* `MeasureTheory.lpNorm_mono_measure`: monotonicity of `lpNorm` in the measure.
* `MeasureTheory.lpNorm_restrict_le_lpNorm_smul`: comparing `lpNorm` across a cutoff.
* `MeasureTheory.eLpNorm_add_measure_le`: subadditivity in the measure.
* `MeasureTheory.eLpNorm_add_measure_rpow_le`: the `p`-th power of the `Lᵖ` seminorm is
  subadditive in the measure, at every `p : ℝ≥0∞` (a pseudometrizable codomain with an extended
  norm suffices).
* `MeasureTheory.eLpNorm_restrict_biUnion_finset_le`: subadditivity over a finite union.
* `MeasureTheory.eLpNorm_restrict_le_sum_of_subset_iUnion`: subadditivity over a finite cover.
* `MeasureTheory.MemLp.restrict_of_subset_iUnion`: `Lᵖ` on each piece of a finite cover gives
  `Lᵖ` on the covered set.
* `MeasureTheory.lpNorm_restrict_le_sum_of_subset_biUnion`: subadditivity of `lpNorm` over a
  finite cover.
-/

section

open scoped ENNReal

namespace MeasureTheory

/-- The `p`-th power of the `Lᵖ` seminorm is subadditive under adding measures. For `p = 0` or
`p = ∞`, `p.toReal = 0` and the bound reduces to `1 ≤ 1 + 1`. No measurability is assumed: if the
function is not almost everywhere strongly measurable for one of the measures, its seminorm there
is `∞`. The codomain needs a pseudometrizable topology and an extended norm. -/
theorem eLpNorm_add_measure_rpow_le {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε] {p : ℝ≥0∞} (f : α → ε)
    (μ ν : Measure α) :
    eLpNorm f p (μ + ν) ^ p.toReal ≤ eLpNorm f p μ ^ p.toReal + eLpNorm f p ν ^ p.toReal := by
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hp : p = ∞
  · simp [hp]
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hpow {m : Measure α} (h : AEStronglyMeasurable f m) :
      eLpNorm f p m ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂m := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp h, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
  by_cases hm : AEStronglyMeasurable f μ ∧ AEStronglyMeasurable f ν
  · rw [hpow (hm.1.add_measure hm.2), lintegral_add_measure, hpow hm.1, hpow hm.2]
  · rcases not_and_or.1 hm with h | h
    · simp [eLpNorm_of_not_aestronglyMeasurable h, hr]
    · simp [eLpNorm_of_not_aestronglyMeasurable h, hr]

variable {α ε : Type*} {m : MeasurableSpace α} [TopologicalSpace ε] [ContinuousENorm ε]
  [TopologicalSpace.PseudoMetrizableSpace ε] {p : ℝ≥0∞} {μ ν : Measure α}

/-- **Monotonicity of `lpNorm` in the measure.** If `f ∈ Lᵖ(μ)` and `ν ≤ μ`, then
`lpNorm f p ν ≤ lpNorm f p μ`. -/
theorem lpNorm_mono_measure {E : Type*} [NormedAddCommGroup E] {f : α → E} (hf : MemLp f p μ)
    (hνμ : ν ≤ μ) :
    lpNorm f p ν ≤ lpNorm f p μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hνμ)

/-- **Comparing `lpNorm` across a cutoff.** If `ψ = 1` on a measurable set `t` and
`ψ • f ∈ Lᵖ(μ)`, then the `Lᵖ` norm of `f` on `t` is at most that of `ψ • f`. -/
theorem lpNorm_restrict_le_lpNorm_smul {R E : Type*} [Monoid R] [NormedAddCommGroup E]
    [MulAction R E] {t : Set α} (ht : MeasurableSet t) {ψ : α → R} (hψ : ∀ x ∈ t, ψ x = 1)
    {f : α → E} (hf : MemLp (fun x => ψ x • f x) p μ) :
    lpNorm f p (μ.restrict t) ≤ lpNorm (fun x => ψ x • f x) p μ := by
  have h : f =ᵐ[μ.restrict t] fun x => ψ x • f x := by
    filter_upwards [ae_restrict_mem ht] with x hx
    rw [hψ x hx, one_smul]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top ((eLpNorm_congr_ae h).trans_le
    (eLpNorm_mono_measure _ Measure.restrict_le_self))

/-- **Subadditivity of `eLpNorm` in the measure.** For `1 ≤ p`,
`eLpNorm f p (μ + ν) ≤ eLpNorm f p μ + eLpNorm f p ν`. -/
theorem eLpNorm_add_measure_le (f : α → ε) (hp : 1 ≤ p) :
    eLpNorm f p (μ + ν) ≤ eLpNorm f p μ + eLpNorm f p ν := by
  by_cases hadd : AEStronglyMeasurable f (μ + ν)
  · have hfμ : AEStronglyMeasurable f μ := hadd.mono_measure (Measure.le_add_right le_rfl)
    have hfν : AEStronglyMeasurable f ν := hadd.mono_measure (Measure.le_add_left le_rfl)
    by_cases hp_top : p = ∞
    · subst hp_top
      rw [eLpNorm_exponent_top hadd, eLpNorm_exponent_top hfμ, eLpNorm_exponent_top hfν,
        eLpNormEssSup_add_measure]
      exact max_le_add_of_nonneg (by simp) (by simp)
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hadd,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hfμ,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hfν, lintegral_add_measure]
      exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
        (sub_nonneg.1 (ENNReal.one_sub_one_div_toReal_nonneg hp))
  · by_cases hfμ : AEStronglyMeasurable f μ
    · have hfν : ¬ AEStronglyMeasurable f ν := fun hfν => hadd (hfμ.add_measure hfν)
      simp [eLpNorm_of_not_aestronglyMeasurable, hadd, hfν]
    · simp [eLpNorm_of_not_aestronglyMeasurable, hadd, hfμ]

/-- **Subadditivity of `eLpNorm` over a finite union.** For `1 ≤ p`, the `Lᵖ` seminorm of `f`
on a finite union of sets is at most the sum of its `Lᵖ` seminorms on the pieces. The sets need
not be measurable or disjoint. -/
theorem eLpNorm_restrict_biUnion_finset_le {ι : Type*} (f : α → ε) (hp : 1 ≤ p) (t : Finset ι)
    (s : ι → Set α) :
    eLpNorm f p (μ.restrict (⋃ i ∈ t, s i)) ≤ ∑ i ∈ t, eLpNorm f p (μ.restrict (s i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    calc eLpNorm f p (μ.restrict (s a ∪ ⋃ i ∈ t, s i))
        ≤ eLpNorm f p (μ.restrict (s a) + μ.restrict (⋃ i ∈ t, s i)) :=
          eLpNorm_mono_measure _ (Measure.restrict_union_le _ _)
      _ ≤ eLpNorm f p (μ.restrict (s a)) + eLpNorm f p (μ.restrict (⋃ i ∈ t, s i)) :=
          eLpNorm_add_measure_le f hp
      _ ≤ _ := by gcongr

/-- **Subadditivity of `eLpNorm` over a finite cover.** For `1 ≤ p`, the `Lᵖ` seminorm of `f`
on a set covered by finitely many sets is at most the sum of its `Lᵖ` seminorms on the pieces. -/
theorem eLpNorm_restrict_le_sum_of_subset_iUnion {ι : Type*} [Fintype ι] (f : α → ε)
    (hp : 1 ≤ p) {s : Set α} {t : ι → Set α} (hs : s ⊆ ⋃ i, t i) :
    eLpNorm f p (μ.restrict s) ≤ ∑ i, eLpNorm f p (μ.restrict (t i)) := by
  refine (eLpNorm_mono_measure f (Measure.restrict_mono_set μ hs)).trans ?_
  simpa only [Finset.mem_univ, Set.iUnion_true] using
    eLpNorm_restrict_biUnion_finset_le (μ := μ) f hp Finset.univ t

/-- **Subadditivity of `lpNorm` over a finite cover.** For `1 ≤ p`, the `Lᵖ` norm of `f` on a set
covered by the sets `s i`, `i ∈ t`, is at most the sum of its `Lᵖ` norms on the pieces, provided
`f` is in `Lᵖ` on each piece. -/
theorem lpNorm_restrict_le_sum_of_subset_biUnion {E ι : Type*} [NormedAddCommGroup E]
    {f : α → E} (hp : 1 ≤ p) {u : Set α} {t : Finset ι} {s : ι → Set α}
    (hu : u ⊆ ⋃ i ∈ t, s i) (hf : ∀ i ∈ t, MemLp f p (μ.restrict (s i))) :
    lpNorm f p (μ.restrict u) ≤ ∑ i ∈ t, lpNorm f p (μ.restrict (s i)) := by
  have hfin : ∀ i ∈ t, eLpNorm f p (μ.restrict (s i)) ≠ ∞ := fun i hi => (hf i hi).eLpNorm_ne_top
  calc lpNorm f p (μ.restrict u) ≤ (∑ i ∈ t, eLpNorm f p (μ.restrict (s i))).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin)
          ((eLpNorm_mono_measure f (Measure.restrict_mono_set μ hu)).trans
            (eLpNorm_restrict_biUnion_finset_le f hp t s))
    _ = ∑ i ∈ t, lpNorm f p (μ.restrict (s i)) := ENNReal.toReal_sum hfin

/-- A function in `Lᵖ` on each of finitely many sets is in `Lᵖ` on every set they cover. -/
theorem MemLp.restrict_of_subset_iUnion {ι : Type*} [Finite ι] {f : α → ε} {s : Set α}
    {t : ι → Set α} (hs : s ⊆ ⋃ i, t i) (hf : ∀ i, MemLp f p (μ.restrict (t i))) :
    MemLp f p (μ.restrict s) := by
  have := Fintype.ofFinite ι
  refine MemLp.mono_measure (Measure.restrict_mono_set μ hs) ?_
  -- For `1 ≤ p` this is subadditivity of `eLpNorm`; below `1`, that of `∫⁻ ‖f‖ₑ ^ p`.
  rcases le_or_gt 1 p with hp | hp
  · exact memLp_iff.2 ((eLpNorm_restrict_le_sum_of_subset_iUnion f hp subset_rfl).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ => (hf i).eLpNorm_lt_top))
  have hm : AEStronglyMeasurable f (μ.restrict (⋃ i, t i)) :=
    aestronglyMeasurable_iUnion_iff.2 fun i => (hf i).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.2 hm
  have hint := fun {ν : Measure α} (hν : AEStronglyMeasurable f ν) =>
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp.ne_top hν
  refine (hint hm).2 ((lintegral_iUnion_le t _).trans_lt ?_)
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.2 fun i _ =>
    (hint (hf i).aestronglyMeasurable).1 (hf i).eLpNorm_lt_top

end MeasureTheory

end
end


/- Source TauCeti.MeasureTheory.Function.Lp.Norm, input SHA256 5de19d7b5e1af11d1f1fd3b218d554bcd71a9bbe17cd9ce55a52331d4003a113 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/















/-!
# Norm inequalities in `Lᵖ` spaces

This file contains norm estimates for `Lᵖ` functions derived from almost-everywhere pointwise
bounds.

## Main declarations

* `MeasureTheory.Lp.normLp`: the pointwise norm `x ↦ ‖f x‖` bundled as an element of `Lp ℝ p μ`.
* `MeasureTheory.Lp.norm_le_add_of_ae_norm_le`: an `Lᵖ` norm bound from pointwise domination by a
  two-term linear combination.
* `TauCeti.exists_eLpNorm_le_mul_enorm_of_ae_eq`: on a finite measure space, a bounded linear map
  into `L^{p⋆}` representing `v` gives `‖v u‖_q ≤ C ‖u‖` for every `q ≤ p⋆`.
* `MeasureTheory.L1.norm_eq_integral_of_nonneg`: the norm of a nonnegative real `L¹` function is
  its integral.
* `MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow`: for `0 < p < ∞`, the integral of the `p`-th
  power of the pointwise norm of an `Lᵖ` function is the `p`-th power of its `Lᵖ` norm.
* `MeasureTheory.Lp.integral_norm_sq_eq_norm_sq`: the integral of the squared pointwise
  norm of an `L²` function is its squared `L²` norm.
* `MeasureTheory.MemLp.norm_toLp_sq`: the same for the class of a square-integrable function.
* `MeasureTheory.MemLp.eLpNorm_two_eq_ofReal_sqrt_integral`: the `L²` seminorm of a
  square-integrable function is the square root of the integral of its squared norm.
* `MeasureTheory.tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub`: L² convergence implies
  convergence of the integral of the squared norm.
* `MeasureTheory.lpNorm_congr_ae`: the `Lᵖ` norm of a function depends only on its almost
  everywhere class.
* `MeasureTheory.Lp.norm_eq_lpNorm_of_ae_eq`: the norm of an element of `Lᵖ(ν)` is the `Lᵖ` norm of
  any representative.
* `MeasureTheory.lpNorm_le_norm_of_ae_eq_of_le`: for `ν ≤ ν'`, the `Lᵖ(ν)` norm of a
  representative of an element of `Lᵖ(ν')` is at most its norm.
* `MeasureTheory.Lp.ae_norm_le_norm_top` and `MeasureTheory.Lp.norm_top_le_of_ae_bound`: an `L∞`
  function is bounded almost everywhere by its norm, and an almost everywhere bound bounds the
  norm, for any measure.
* `MeasureTheory.Lp.norm_le_norm_top_of_ae_eq_of_continuousAt`: when the measure is positive on
  open sets, a representative of an `L∞` class is bounded by its norm at every point where it is
  continuous.
* `MeasureTheory.Lp.ae_eq_max_min_norm_top`: a representative of a real `L∞` class agrees almost
  everywhere with its truncation to `[-‖f‖, ‖f‖]`.
* `MeasureTheory.Lp.measure_lt_norm_ne_zero`: every level strictly below the `L∞` norm is
  exceeded on a set of nonzero measure.
* `MeasureTheory.Lp.exists_measurableSet_mul_norm_lt_norm_apply_measure_lt_top`: on a σ-finite
  measure space, every nonnegative level strictly below the `L∞` norm of an operator-valued
  function is witnessed at a single vector on a measurable set of positive finite measure.
* `MeasureTheory.Lp.integral_norm_le_mul_norm`: on a finite measure space, the `L¹` norm of an
  `Lᵖ` function, `1 ≤ p`, is at most `μ(univ)^{1 - 1/p}` times its `Lᵖ` norm.
* `MeasureTheory.MemLp.integral_norm_le_mul_eLpNorm`: the same bound for a function in `Lᵖ`.
* `MeasureTheory.Lp.norm_integral_le_of_ae_norm_le_mul`: the resulting bound on the integral of a
  function dominated pointwise by a multiple of the norm of an `Lᵖ` function.
* `MeasureTheory.Lp.setIntegral_norm_sq_le_norm_sq`: so its integral over a subset of the set it
  lives on is at most its squared `L²` norm.
* `MeasureTheory.MemLp.integrableOn_of_subset` and
  `MeasureTheory.MemLp.integrableOn_norm_sub_sq_of_subset`: a function in `Lᵖ(t)`, `1 ≤ p`, is
  integrable on every subset of `t` of finite measure, and for `p = 2` so is its squared distance
  to any constant.
* `MeasureTheory.MemLp.setIntegral_norm_sq_le_eLpNorm_sq_mul_measureReal_rpow`: Hölder's
  inequality bounding the integral of `‖g‖²` over a subset `s ⊆ t` of finite measure by
  `‖g‖²_{L^q(t)} μ(s)^{1 - 2/q}`, `2 ≤ q`.
* `MeasureTheory.MemLp.norm_toLp_le_of_ae_bound`: on a finite measure space, a function in `Lᵖ`
  bounded almost everywhere in norm by `C ≥ 0` has `Lᵖ` norm at most
  `measureUnivNNReal μ ^ p.toReal⁻¹ * C`.
* `TauCeti.Lp.isBounded_range_of_ae_bound` and `TauCeti.isBounded_range_toLp_of_ae_bound`: on a
  finite measure space, a family in `Lᵖ` (`1 ≤ p`) with a uniform almost-everywhere pointwise norm
  bound has bounded range.
* `MeasureTheory.MemLp.norm_toLp_le_measureReal_rpow_mul`: on a set `s` of finite measure, a
  function bounded by `M` has `Lᵖ(s)` norm at most `μ(s)^{1/p} M`, `1 ≤ p < ∞`.
* `MeasureTheory.Lp.exists_ae_eq_norm_le_sum_of_subset_iUnion`: classes in `Lᵖ` on finitely many
  sets with a common representative glue to a class on any set they cover, with norm at most the
  sum of their norms.
* `MeasureTheory.Lp.norm_le_mul_norm_of_ae_eq_smul`: multiplying an `Lᵖ` class by a function
  bounded by `C` multiplies its norm by at most `C`.
* `MeasureTheory.MemLp.eLpNorm_rpow_toReal_eq_enorm_integral`: for `0 < q < ∞`, the `q`-th power of
  the `L^q` norm of `f` is the norm of the integral of `‖f‖ ^ q`.
-/

section

namespace MeasureTheory.Lp

open scoped ENNReal

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}

/-- Pointwise norm `x ↦ ‖f x‖` bundled as an element of `Lp ℝ p μ`. -/
noncomputable def normLp [NormedAddCommGroup E] (f : Lp E p μ) : Lp ℝ p μ :=
  (Lp.memLp f).norm.toLp fun x ↦ ‖f x‖

/-- `Lp.normLp f` equals `x ↦ ‖f x‖` almost everywhere. -/
theorem coeFn_normLp [NormedAddCommGroup E] (f : Lp E p μ) :
    normLp f =ᵐ[μ] fun x ↦ ‖f x‖ :=
  (Lp.memLp f).norm.coeFn_toLp

/-- `Lp.normLp f` is nonnegative in `Lp ℝ p μ`. -/
@[simp]
theorem normLp_nonneg [NormedAddCommGroup E] (f : Lp E p μ) : 0 ≤ normLp f := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [coeFn_normLp f] with x hx
  rw [Pi.zero_apply, hx]
  exact norm_nonneg _

/-- Taking `Lp.normLp` preserves the `Lᵖ` norm. -/
@[simp]
theorem norm_normLp [NormedAddCommGroup E] (f : Lp E p μ) : ‖normLp f‖ = ‖f‖ := by
  rw [normLp, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f), ← Lp.norm_def]

/-- On `Lp ℝ p μ`, `Lp.normLp` agrees with the lattice absolute value `|f|`. -/
@[simp]
theorem normLp_real_eq_abs (f : Lp ℝ p μ) : normLp f = |f| := by
  refine Lp.ext ?_
  filter_upwards [coeFn_normLp f, Lp.coeFn_abs f] with x h₁ h₂
  rw [h₁, h₂, Real.norm_eq_abs]

/-- `Lp.normLp` sends `0` to `0`. -/
@[simp]
theorem normLp_zero [NormedAddCommGroup E] : normLp (0 : Lp E p μ) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_normLp (0 : Lp E p μ), Lp.coeFn_zero E p μ,
    Lp.coeFn_zero ℝ p μ] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp

/-- `Lp.normLp f` vanishes if and only if `f` vanishes. -/
@[simp]
theorem normLp_eq_zero [NormedAddCommGroup E] (f : Lp E p μ) : normLp f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ Lp.ext ?_, fun h ↦ h ▸ normLp_zero⟩
  filter_upwards [coeFn_normLp f, Lp.ext_iff.mp h, Lp.coeFn_zero ℝ p μ,
    Lp.coeFn_zero E p μ] with x h₁ h₂ h₃ h₄
  rw [h₄, Pi.zero_apply]
  exact norm_eq_zero.mp (by rw [← h₁, h₂, h₃, Pi.zero_apply])

/-- `Lp.normLp` is invariant under negation. -/
@[simp]
theorem normLp_neg [NormedAddCommGroup E] (f : Lp E p μ) : normLp (-f) = normLp f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_normLp (-f), Lp.coeFn_neg f, coeFn_normLp f] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp

/-- `Lp.normLp` is invariant under the pointwise `star` involution. -/
@[simp]
theorem normLp_star [NormedAddCommGroup E] [StarAddMonoid E] [NormedStarGroup E]
    (f : Lp E p μ) : normLp (star f) = normLp f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_normLp (star f), Lp.coeFn_star f, coeFn_normLp f] with x h₁ h₂ h₃
  simp [h₁, h₂, h₃]

/-- Taking `Lp.normLp` after `Lp.ofRealLI` gives `|f|`. -/
@[simp]
theorem normLp_ofRealLI {𝕜 : Type*} [RCLike 𝕜] [Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    normLp (ofRealLI 𝕜 p μ f) = |f| := by
  refine Lp.ext ?_
  filter_upwards [coeFn_normLp (ofRealLI 𝕜 p μ f), coeFn_ofRealLI (𝕜 := 𝕜) f,
    Lp.coeFn_abs f] with x h₁ h₂ h₃
  simp [h₁, h₂, h₃]

/-- `Lp.normLp` pulls scalar multiplication out as multiplication by `‖c‖`. -/
@[simp]
theorem normLp_smul {𝕜 : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (f : Lp E p μ) :
    normLp (c • f) = ‖c‖ • normLp f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_normLp (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_smul ‖c‖ (normLp f), coeFn_normLp f] with x h₁ h₂ h₃ h₄
  simp [h₁, h₂, h₃, h₄, norm_smul]

end MeasureTheory.Lp

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal NNReal

/-- **Lower exponents on a finite measure space.** If a bounded linear map `S : X → L^{p⋆}(μ)`
represents `v`, that is `S u = v u` almost everywhere, and `μ` is finite, then
`‖v u‖_{L^q(μ)} ≤ C ‖u‖` for every `q ≤ p⋆`, by Hölder's inequality. -/
theorem exists_eLpNorm_le_mul_enorm_of_ae_eq {alpha X F : Type*} [MeasurableSpace alpha]
    {m : Measure alpha} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {pstar q : ℝ≥0∞} [Fact (1 ≤ pstar)] (hm : m Set.univ ≠ ∞)
    (hq : q ≤ pstar) (S : X →L[ℝ] Lp F pstar m) {v : X → alpha → F}
    (hS : ∀ u, S u =ᵐ[m] v u) :
    ∃ C : ℝ≥0, ∀ u, eLpNorm (v u) q m ≤ C * ‖u‖ₑ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · refine ⟨0, fun u => ?_⟩
    rw [eLpNorm_exponent_zero ((Lp.aestronglyMeasurable (S u)).congr (hS u))]
    exact zero_le
  have hexp : 0 ≤ 1 / q.toReal - 1 / pstar.toReal :=
    ENNReal.one_div_toReal_sub_one_div_toReal_nonneg hq0 hq
  have hc : m Set.univ ^ (1 / q.toReal - 1 / pstar.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hexp hm
  refine ⟨‖S‖₊ * (m Set.univ ^ (1 / q.toReal - 1 / pstar.toReal)).toNNReal, fun u => ?_⟩
  calc eLpNorm (v u) q m
      ≤ eLpNorm (v u) pstar m * m Set.univ ^ (1 / q.toReal - 1 / pstar.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hq (pos_iff_ne_zero.2 hq0)
    _ = ‖S u‖ₑ * m Set.univ ^ (1 / q.toReal - 1 / pstar.toReal) := by
        rw [Lp.eNorm_def, eLpNorm_congr_ae (hS u)]
    _ ≤ ‖S‖ₑ * ‖u‖ₑ * m Set.univ ^ (1 / q.toReal - 1 / pstar.toReal) := by
        gcongr
        exact S.le_opENorm u
    _ = ↑(‖S‖₊ * (m Set.univ ^ (1 / q.toReal - 1 / pstar.toReal)).toNNReal) * ‖u‖ₑ := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hc, eNorm_eq_nnNorm]
        ring

/-- On a finite measure space, a family in `Lᵖ` (`1 ≤ p`) with a uniform almost-everywhere
pointwise norm bound has bounded range. -/
theorem Lp.isBounded_range_of_ae_bound {ι : Sort*} {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ι → Lp E p μ} {C : ℝ} (hfC : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ C) :
    Bornology.IsBounded (Set.range f) :=
  isBounded_iff_forall_norm_le.2 ⟨measureUnivNNReal μ ^ p.toReal⁻¹ * max C 0,
    Set.forall_mem_range.2 fun i ↦ Lp.norm_le_of_ae_bound (le_max_right C 0)
      ((hfC i).mono fun _ hx ↦ hx.trans (le_max_left C 0))⟩

/-- On a finite measure space, a family of `Lᵖ` functions (`1 ≤ p`) with a uniform
almost-everywhere pointwise norm bound defines a bounded subset of `Lᵖ`. -/
theorem isBounded_range_toLp_of_ae_bound {ι : Sort*} {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ι → α → E} (hf : ∀ i, MemLp (f i) p μ) {C : ℝ} (hfC : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ C) :
    Bornology.IsBounded (Set.range fun i ↦ (hf i).toLp (f i)) :=
  Lp.isBounded_range_of_ae_bound fun i ↦
    (hf i).coeFn_toLp.mp ((hfC i).mono fun _ hx hxy ↦ hxy ▸ hx)

end TauCeti

namespace MeasureTheory

open Filter
open scoped ENNReal Topology

/-- The norm of an `Lᵖ` function dominated pointwise by a two-term combination of two other
`Lᵖ` functions obeys the same bound in norm. -/
theorem Lp.norm_le_add_of_ae_norm_le {alpha F G H : Type*} [MeasurableSpace alpha]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H] {m : Measure alpha}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : Lp F q m} {g : Lp G q m} {h : Lp H q m} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : ∀ᵐ z ∂m, ‖f z‖ ≤ a * ‖g z‖ + b * ‖h z‖) :
    ‖f‖ ≤ a * ‖g‖ + b * ‖h‖ := by
  calc ‖f‖ ≤ ‖a • Lp.normLp g + b • Lp.normLp h‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [hle, Lp.coeFn_normLp g, Lp.coeFn_normLp h,
          Lp.coeFn_add (a • Lp.normLp g) (b • Lp.normLp h),
          Lp.coeFn_smul a (Lp.normLp g), Lp.coeFn_smul b (Lp.normLp h)]
          with z hz hA hB hadd hsA hsB
        rw [hadd, Pi.add_apply, hsA, hsB, Pi.smul_apply, Pi.smul_apply, hA, hB, smul_eq_mul,
          smul_eq_mul, Real.norm_of_nonneg (add_nonneg (mul_nonneg ha (norm_nonneg _))
            (mul_nonneg hb (norm_nonneg _)))]
        exact hz
    _ ≤ ‖a • Lp.normLp g‖ + ‖b • Lp.normLp h‖ := norm_add_le _ _
    _ = a * ‖g‖ + b * ‖h‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          Lp.norm_normLp, Lp.norm_normLp]

/-- The `Lᵖ` norm of a function depends only on its almost everywhere class. -/
theorem lpNorm_congr_ae {alpha F : Type*} [MeasurableSpace alpha] [NormedAddCommGroup F]
    {ν : Measure alpha} {p : ℝ≥0∞} {f g : alpha → F} (h : f =ᵐ[ν] g) :
    lpNorm f p ν = lpNorm g p ν := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

/-- The norm of an element of `Lᵖ(ν)` is the `Lᵖ` norm of any of its representatives. -/
theorem Lp.norm_eq_lpNorm_of_ae_eq {alpha F : Type*} [MeasurableSpace alpha]
    [NormedAddCommGroup F] {ν : Measure alpha} {p : ℝ≥0∞} {f : Lp F p ν} {g : alpha → F}
    (h : f =ᵐ[ν] g) : ‖f‖ = lpNorm g p ν := by
  rw [← lpNorm_congr_ae h, Lp.norm_def, toReal_eLpNorm]

/-- The `Lᵖ(ν)` norm of a function agreeing `ν`-almost everywhere with an element of `Lᵖ(ν')`, for
`ν ≤ ν'`, is at most the norm of that element. -/
theorem lpNorm_le_norm_of_ae_eq_of_le {alpha F : Type*} [MeasurableSpace alpha]
    [NormedAddCommGroup F] {ν ν' : Measure alpha} {p : ℝ≥0∞} {f : alpha → F} {g : Lp F p ν'}
    (hν : ν ≤ ν') (h : f =ᵐ[ν] g) : lpNorm f p ν ≤ ‖g‖ := by
  rw [lpNorm_congr_ae h, ← toReal_eLpNorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hν)

/-- An `L∞` function is bounded almost everywhere by its norm. -/
theorem Lp.ae_norm_le_norm_top {alpha F : Type*} [MeasurableSpace alpha] [NormedAddCommGroup F]
    {m : Measure alpha} (f : Lp F ∞ m) : ∀ᵐ x ∂m, ‖f x‖ ≤ ‖f‖ := by
  simpa [Lp.norm_def, toReal_eLpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp f)

/-- If the measure is positive on nonempty open sets, a representative of an `L∞` class is
bounded by its norm at every point where it is continuous. -/
theorem Lp.norm_le_norm_top_of_ae_eq_of_continuousAt {alpha F : Type*} [TopologicalSpace alpha]
    [MeasurableSpace alpha] [NormedAddCommGroup F] {m : Measure alpha} [m.IsOpenPosMeasure]
    {f : Lp F ∞ m} {g : alpha → F} (hfg : f =ᵐ[m] g) {x : alpha} (hg : ContinuousAt g x) :
    ‖g x‖ ≤ ‖f‖ := by
  by_contra! h
  -- The points near `x` where `‖g‖` exceeds `‖f‖` form a set of positive but null measure.
  have hae : ∀ᵐ y ∂m, ¬‖f‖ < ‖g y‖ := by
    filter_upwards [hfg, Lp.ae_norm_le_norm_top f] with y hy h
    exact not_lt_of_ge (hy ▸ h)
  exact (m.measure_pos_of_mem_nhds (hg.norm.eventually (lt_mem_nhds h))).ne'
    (measure_eq_zero_iff_ae_notMem.2 hae)

/-- An almost everywhere bound on an `L∞` function bounds its norm, whatever the measure. Compare
`MeasureTheory.Lp.norm_le_of_ae_bound`, which needs a finite measure. -/
theorem Lp.norm_top_le_of_ae_bound {alpha F : Type*} [MeasurableSpace alpha]
    [NormedAddCommGroup F] {m : Measure alpha} {f : Lp F ∞ m} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂m, ‖f x‖ ≤ c) : ‖f‖ ≤ c := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_le_of_le_ofReal hc (eLpNormEssSup_le_of_ae_bound h)

/-- A representative `g` of a real `L∞` class `f` agrees almost everywhere with its truncation to
`[-‖f‖, ‖f‖]`. The truncation is bounded everywhere by `‖f‖` (`TauCeti.abs_max_min_le`). -/
theorem Lp.ae_eq_max_min_norm_top {alpha : Type*} [MeasurableSpace alpha] {m : Measure alpha}
    {f : Lp ℝ ∞ m} {g : alpha → ℝ} (hg : f =ᵐ[m] g) :
    g =ᵐ[m] fun x => max (-‖f‖) (min ‖f‖ (g x)) := by
  filter_upwards [hg, Lp.ae_norm_le_norm_top f] with x h hx
  rw [h, Real.norm_eq_abs, abs_le] at hx
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- Every nonnegative level strictly below the `L∞` norm of `f` is exceeded by `‖f‖` on a set
of nonzero measure. -/
theorem Lp.measure_lt_norm_ne_zero {alpha F : Type*} [MeasurableSpace alpha]
    [NormedAddCommGroup F] {m : Measure alpha} {f : Lp F ∞ m} {c : ℝ} (hc_nonneg : 0 ≤ c)
    (hc : c < ‖f‖) : m {x | c < ‖f x‖} ≠ 0 := by
  intro hms
  have hae : ∀ᵐ x ∂m, ‖f x‖ ≤ c :=
    (measure_eq_zero_iff_ae_notMem.mp hms).mono fun x hx ↦ le_of_not_gt hx
  exact (not_lt_of_ge (Lp.norm_top_le_of_ae_bound hc_nonneg hae)) hc

/-- The norm of a nonnegative real `L¹` function is its integral. -/
theorem L1.norm_eq_integral_of_nonneg {alpha : Type*} [MeasurableSpace alpha] {m : Measure alpha}
    {f : Lp ℝ 1 m} (hf : 0 ≤ f) : ‖f‖ = ∫ x, f x ∂m := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae (((Lp.coeFn_nonneg f).2 hf).mono fun x hx => Real.norm_of_nonneg hx)

/-- For `0 < p < ∞`, the integral of the `p`-th power of the pointwise norm of an `Lᵖ` function
is the `p`-th power of its `Lᵖ` norm. -/
theorem Lp.integral_norm_rpow_eq_norm_rpow {alpha F : Type*} [MeasurableSpace alpha]
    {m : Measure alpha} [NormedAddCommGroup F] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (f : Lp F p m) :
    ∫ x, ‖f x‖ ^ p.toReal ∂m = ‖f‖ ^ p.toReal := by
  have h_nonneg : 0 ≤ ∫ x, ‖f x‖ ^ p.toReal ∂m :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hp (Lp.aestronglyMeasurable f),
    ← Real.rpow_mul h_nonneg, inv_mul_cancel₀ (ENNReal.toReal_pos hp0 hp).ne', Real.rpow_one]

/-- The integral of the squared pointwise norm of an `L²` function is its squared `L²` norm. -/
theorem Lp.integral_norm_sq_eq_norm_sq {alpha F : Type*} [MeasurableSpace alpha]
    {m : Measure alpha} [NormedAddCommGroup F] (f : Lp F 2 m) :
    ∫ x, ‖f x‖ ^ 2 ∂m = ‖f‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) (by norm_num) f

/-- The `L²` seminorm of a square-integrable function is the square root of the integral of its
squared pointwise norm. -/
theorem MemLp.eLpNorm_two_eq_ofReal_sqrt_integral {alpha F : Type*} [MeasurableSpace alpha]
    {m : Measure alpha} [NormedAddCommGroup F] {f : alpha → F} (hf : MemLp f 2 m) :
    eLpNorm f 2 m = ENNReal.ofReal √(∫ x, ‖f x‖ ^ 2 ∂m) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div]

/-- The squared `L²` norm of the class of a square-integrable function is the integral of its
squared pointwise norm. -/
theorem MemLp.norm_toLp_sq {alpha F : Type*} [MeasurableSpace alpha] {m : Measure alpha}
    [NormedAddCommGroup F] {f : alpha → F} (hf : MemLp f 2 m) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂m := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- L² convergence implies convergence of the integral of the squared norm, for any measure
and any normed additive group of values. -/
theorem tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub {α F ι : Type*}
    [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α} {f : α → F}
    {g : ι → α → F} {l : Filter ι} (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (ht : Tendsto (fun i ↦ eLpNorm (g i - f) 2 μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, ‖g i x‖ ^ 2 ∂μ) l (𝓝 (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  have hLp : Tendsto (fun i ↦ (hg i).toLp (g i)) l (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp] using ht
  simpa only [MemLp.norm_toLp_sq] using hLp.norm.pow 2

/-- On a finite measure space, the `L¹` norm of an `Lᵖ` function, `1 ≤ p`, is at most
`μ(univ)^{1 - 1/p}` times its `Lᵖ` norm. -/
theorem Lp.integral_norm_le_mul_norm {alpha F : Type*} [MeasurableSpace alpha]
    {m : Measure alpha} [IsFiniteMeasure m] [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp F p m) :
    ∫ x, ‖f x‖ ∂m ≤ (m Set.univ ^ (1 - 1 / p.toReal)).toReal * ‖f‖ := by
  have hexp := ENNReal.one_sub_one_div_toReal_nonneg (Fact.out : 1 ≤ p)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := p) (μ := m) Fact.out
    (Lp.aestronglyMeasurable f)
  rw [ENNReal.toReal_one, div_one] at h
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), Lp.norm_def, mul_comm,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
    (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top m _))) h

/-- On a finite measure space, the `L¹` norm of a function in `Lᵖ`, `1 ≤ p`, is at most
`μ(univ)^{1 - 1/p}` times its `Lᵖ` norm. This is `MeasureTheory.Lp.integral_norm_le_mul_norm`
for a representative. -/
theorem MemLp.integral_norm_le_mul_eLpNorm {alpha F : Type*} [MeasurableSpace alpha]
    {m : Measure alpha} [IsFiniteMeasure m] [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : alpha → F} (hf : MemLp f p m) :
    ∫ x, ‖f x‖ ∂m ≤ (m Set.univ ^ (1 - 1 / p.toReal)).toReal * (eLpNorm f p m).toReal := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have h := Lp.integral_norm_le_mul_norm (hf.toLp f)
  rwa [integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by rw [hx]), Lp.norm_toLp] at h

/-- On a finite measure space, a function dominated pointwise by `K ‖f‖` for an `Lᵖ` function
`f`, `1 ≤ p`, has norm of its integral at most `K μ(univ)^{1 - 1/p} ‖f‖`. -/
theorem Lp.norm_integral_le_of_ae_norm_le_mul {alpha F G : Type*} [MeasurableSpace alpha]
    {m : Measure alpha} [IsFiniteMeasure m] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp F p m) {g : alpha → G} {K : ℝ}
    (hg : ∀ᵐ x ∂m, ‖g x‖ ≤ K * ‖f x‖) :
    ‖∫ x, g x ∂m‖ ≤ K * (m Set.univ ^ (1 - 1 / p.toReal)).toReal * ‖f‖ := by
  rcases le_or_gt 0 K with hK | hK
  · calc ‖∫ x, g x ∂m‖ ≤ ∫ x, K * ‖f x‖ ∂m :=
          norm_integral_le_of_norm_le (((Lp.memLp f).integrable Fact.out).norm.const_mul K) hg
      _ = K * ∫ x, ‖f x‖ ∂m := integral_const_mul _ _
      _ ≤ K * ((m Set.univ ^ (1 - 1 / p.toReal)).toReal * ‖f‖) := by
          gcongr
          exact Lp.integral_norm_le_mul_norm f
      _ = K * (m Set.univ ^ (1 - 1 / p.toReal)).toReal * ‖f‖ := (mul_assoc _ _ _).symm
  · -- a negative constant forces `f` and `g` to vanish almost everywhere
    have hf : ∀ᵐ x ∂m, ‖f x‖ = 0 := hg.mono fun x hx ↦ by
      nlinarith [norm_nonneg (g x), norm_nonneg (f x)]
    have hf0 : ‖f‖ = 0 := by
      rw [norm_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
      exact hf.mono fun x hx ↦ norm_eq_zero.1 hx
    have hg0 : ∀ᵐ x ∂m, g x = 0 := hg.mp (hf.mono fun x hx hgx ↦ by
      rw [hx, mul_zero] at hgx
      exact norm_le_zero_iff.1 hgx)
    rw [hf0, mul_zero, integral_eq_zero_of_ae hg0]
    simp

/-- For an `L²` function `f` on `t`, the integral of `‖f‖²` over a subset `s ⊆ t` is at most the
squared `L²` norm of `f`. -/
theorem Lp.setIntegral_norm_sq_le_norm_sq {alpha F : Type*} [MeasurableSpace alpha]
    {m : Measure alpha} [NormedAddCommGroup F] {s t : Set alpha} (f : Lp F 2 (m.restrict t))
    (hst : s ⊆ t) : ∫ x in s, ‖f x‖ ^ 2 ∂m ≤ ‖f‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact setIntegral_mono_set ((Lp.memLp f).integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun _ => by positivity) hst.eventuallySubset

/-- On a finite measure space, a function in `Lᵖ` bounded almost everywhere in norm by `C ≥ 0` has
`Lᵖ` norm at most `measureUnivNNReal μ ^ p.toReal⁻¹ * C`. -/
theorem MemLp.norm_toLp_le_of_ae_bound {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} {f : α → E} (hf : MemLp f p μ) {C : ℝ}
    (hC : 0 ≤ C) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ measureUnivNNReal μ ^ p.toReal⁻¹ * C :=
  Lp.norm_le_of_ae_bound hC (hf.coeFn_toLp.mp (hfC.mono fun _ hx hxy ↦ hxy ▸ hx))

section Restrict

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F] {g : X → F}
  {s t : Set X}

/-- A function in `Lᵖ(t)`, `1 ≤ p`, is integrable on every subset `s ⊆ t` of finite measure. -/
theorem MemLp.integrableOn_of_subset {p : ℝ≥0∞}
    (hg : MemLp g p (μ.restrict t)) (hp : 1 ≤ p) (hst : s ⊆ t) (hs : μ s ≠ ⊤) :
    IntegrableOn g s μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hgs : MemLp g p (μ.restrict s) := by
    simpa [Measure.restrict_restrict_of_subset hst] using hg.restrict s
  exact hgs.integrable hp

/-- For a function `g` in `L²(t)`, the squared distance `‖g - c‖²` to a constant `c` is integrable
on every subset `s ⊆ t` of finite measure. -/
theorem MemLp.integrableOn_norm_sub_sq_of_subset
    (hg : MemLp g 2 (μ.restrict t)) (hst : s ⊆ t) (hs : μ s ≠ ⊤) (c : F) :
    IntegrableOn (fun x ↦ ‖g x - c‖ ^ 2) s μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hgs : MemLp g 2 (μ.restrict s) := by
    simpa [Measure.restrict_restrict_of_subset hst] using hg.restrict s
  exact (hgs.sub (memLp_const c)).integrable_norm_pow two_ne_zero

/-- **Hölder's inequality for the `L²` mass on a subset.** For `2 ≤ q` and a function `g` in
`L^q(t)`, the integral of `‖g‖²` over a subset `s ⊆ t` of finite measure is at most
`‖g‖²_{L^q(t)} μ(s)^{1 - 2/q}`. -/
theorem MemLp.setIntegral_norm_sq_le_eLpNorm_sq_mul_measureReal_rpow {q : ℝ≥0∞}
    (hg : MemLp g q (μ.restrict t)) (hq : 2 ≤ q) (hst : s ⊆ t) (hs : μ s ≠ ⊤) :
    ∫ x in s, ‖g x‖ ^ 2 ∂μ ≤
      (eLpNorm g q (μ.restrict t)).toReal ^ 2 * μ.real s ^ (1 - 2 / q.toReal) := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hgs : MemLp g q (μ.restrict s) := hg.mono_measure (Measure.restrict_mono hst le_rfl)
  have hg2 : MemLp g 2 (μ.restrict s) := hgs.mono_exponent hq
  have hexp : 0 ≤ 1 / 2 - 1 / q.toReal := by
    rcases eq_or_ne q ∞ with rfl | hq'
    · simp
    · rw [sub_nonneg]
      exact one_div_le_one_div_of_le two_pos
        (by simpa using (ENNReal.toReal_le_toReal (by simp) hq').2 hq)
  -- Hölder's inequality on `s`: `‖g‖_{L²(s)} ≤ ‖g‖_{L^q(t)} μ(s)^{1/2-1/q}`.
  have hH : (eLpNorm g 2 (μ.restrict s)).toReal ≤
      (eLpNorm g q (μ.restrict t)).toReal * μ.real s ^ (1 / 2 - 1 / q.toReal) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s) (p := 2) (q := q) hq
      hgs.aestronglyMeasurable
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] at h
    have hmono := eLpNorm_mono_measure g (p := q) (Measure.restrict_mono hst (le_refl μ))
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hexp hs)) (h.trans (mul_le_mul_left hmono _))).trans_eq ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, measureReal_def]
  -- `∫_s ‖g‖² = ‖g‖²_{L²(s)}`.
  have hI : ∫ x in s, ‖g x‖ ^ 2 ∂μ = (eLpNorm g 2 (μ.restrict s)).toReal ^ 2 := by
    rw [← hg2.norm_toLp_sq, Lp.norm_toLp]
  rw [hI]
  calc _ ≤ ((eLpNorm g q (μ.restrict t)).toReal * μ.real s ^ (1 / 2 - 1 / q.toReal)) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg hH 2
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast measureReal_nonneg]
      congr 2
      push_cast
      ring

/-- On a set `s` of finite measure, a function in `Lᵖ(s)`, `1 ≤ p < ∞`, bounded almost
everywhere on `s` by `M` has `Lᵖ(s)` norm at most `μ(s)^{1/p} M`. Unlike
`MeasureTheory.Lp.norm_le_of_ae_bound`, no sign condition on `M` is needed. -/
theorem MemLp.norm_toLp_le_measureReal_rpow_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hs : μ s ≠ ⊤) (hg : MemLp g p (μ.restrict s)) {M : ℝ}
    (hgM : ∀ᵐ x ∂μ.restrict s, ‖g x‖ ≤ M) :
    ‖hg.toLp g‖ ≤ μ.real s ^ p.toReal⁻¹ * M := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · -- On a null set both sides vanish.
    have hp0 : p.toReal⁻¹ ≠ 0 :=
      inv_ne_zero (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp).ne'
    rw [Lp.norm_toLp, Measure.restrict_eq_zero.2 h0, eLpNorm_measure_zero, measureReal_def, h0,
      ENNReal.toReal_zero, Real.zero_rpow hp0, zero_mul]
  · -- Otherwise the bound holds at some point, so `0 ≤ M`.
    have : (ae (μ.restrict s)).NeBot := ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
    obtain ⟨x, hx⟩ := hgM.exists
    have h := hg.norm_toLp_le_of_ae_bound ((norm_nonneg _).trans hx) hgM
    rwa [← measureReal_restrict_apply_univ]

/-- **Gluing `Lᵖ` classes along a finite cover.** For `1 ≤ p`, let finitely many sets `u i` cover
`s`. If each `f i ∈ Lᵖ(u i)` agrees almost everywhere on `u i` with one function `g`, then some
class in `Lᵖ(s)` agrees almost everywhere on `s` with `g` and has norm at most `∑ᵢ ‖f i‖`. -/
theorem Lp.exists_ae_eq_norm_le_sum_of_subset_iUnion {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : ι → Set X} (hs : s ⊆ ⋃ i, u i) (f : ∀ i, Lp F p (μ.restrict (u i)))
    (hf : ∀ i, f i =ᵐ[μ.restrict (u i)] g) :
    ∃ G : Lp F p (μ.restrict s), G =ᵐ[μ.restrict s] g ∧ ‖G‖ ≤ ∑ i, ‖f i‖ := by
  have hg : ∀ i, MemLp g p (μ.restrict (u i)) := fun i => (Lp.memLp (f i)).ae_eq (hf i)
  have hgs := MemLp.restrict_of_subset_iUnion hs hg
  refine ⟨hgs.toLp g, hgs.coeFn_toLp, ?_⟩
  have hfi : ∀ i, ‖f i‖ = (eLpNorm g p (μ.restrict (u i))).toReal :=
    fun i => by rw [Lp.norm_def, eLpNorm_congr_ae (hf i)]
  rw [Lp.norm_toLp]
  simp only [hfi]
  rw [← ENNReal.toReal_sum fun i _ => (hg i).eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => (hg i).eLpNorm_ne_top)
    (eLpNorm_restrict_le_sum_of_subset_iUnion g Fact.out hs)

end Restrict

section Smul

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]

/-- **Multiplication by a bounded function.** If `‖ψ‖ ≤ C` almost everywhere and `v = ψ • u`
almost everywhere for `u, v ∈ Lᵖ`, then `‖v‖ ≤ C ‖u‖`. -/
theorem Lp.norm_le_mul_norm_of_ae_eq_smul {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SMulZeroClass 𝕜 F]
    [IsBoundedSMul 𝕜 F] {p : ℝ≥0∞} {ψ : X → 𝕜} {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C)
    {u v : Lp F p μ} (hv : v =ᵐ[μ] fun x ↦ ψ x • u x) :
    ‖v‖ ≤ C * ‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hv, hC] with x hx hCx
  rw [hx]
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hCx (norm_nonneg _))

end Smul

section IntegralRpow

variable {α 𝕜 : Type*} {mα : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]

/-- For `0 < q < ∞`, the `q`-th power of the `L^q` norm of `f` is the norm of the integral of
`‖f‖ ^ q`. -/
theorem MemLp.eLpNorm_rpow_toReal_eq_enorm_integral {V : Type*} [NormedAddCommGroup V]
    {f : α → V} {q : ℝ≥0∞} (hf : MemLp f q μ) (hq0 : q ≠ 0) (hq : q ≠ ∞) :
    eLpNorm f q μ ^ q.toReal = ‖∫ x, ((‖f x‖ ^ q.toReal : ℝ) : 𝕜) ∂μ‖ₑ := by
  have hr := ENNReal.toReal_pos hq0 hq
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ q.toReal ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [hf.eLpNorm_eq_integral_rpow_norm hq0 hq, ENNReal.ofReal_rpow_of_nonneg
    (Real.rpow_nonneg hI _) hr.le, Real.rpow_inv_rpow hI hr.ne', integral_ofReal, ← ofReal_norm,
    RCLike.norm_ofReal, abs_of_nonneg hI]

end IntegralRpow

section OperatorNorm
variable {α 𝕜 E F : Type*} [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- On a σ-finite measure space, every nonnegative `c < ‖A‖` is witnessed by a single vector
`u : E` and a measurable set `t` with `0 < μ t < ∞` on which `c * ‖u‖ < ‖A x u‖`. -/
theorem Lp.exists_measurableSet_mul_norm_lt_norm_apply_measure_lt_top [SigmaFinite μ]
    (A : Lp (E →L[𝕜] F) ∞ μ) {c : ℝ} (hc_nonneg : 0 ≤ c) (hc_lt : c < ‖A‖) :
    ∃ (u : E) (t : Set α), MeasurableSet t ∧ (∀ x ∈ t, c * ‖u‖ < ‖A x u‖) ∧ 0 < μ t ∧ μ t < ∞ := by
  obtain ⟨C, hC_count, hC_sub⟩ := (Lp.stronglyMeasurable A).isSeparable_range
  set δ := (‖A‖ - c) / 3 with hδ_def
  have hδ : 0 < δ := by linarith [hδ_def]
  set S : Set (E →L[𝕜] F) := {B ∈ C | c + δ < ‖B‖}
  have : Countable S := (hC_count.mono (Set.sep_subset _ _)).to_subtype
  choose u hu using fun B : S ↦ show ∃ u : E, (c + δ) * ‖u‖ < ‖(B : E →L[𝕜] F) u‖ by
    by_contra! h; exact (not_le_of_gt B.2.2) ((B : E →L[𝕜] F).opNorm_le_bound (by linarith) h)
  have hcover : {x | c + 2 * δ < ‖A x‖} ⊆ ⋃ B : S, {x | c * ‖u B‖ < ‖A x (u B)‖} := fun x hx ↦ by
    obtain ⟨B, hBC, hdist⟩ := Metric.mem_closure_iff.mp (hC_sub ⟨x, rfl⟩) δ hδ
    rw [dist_comm, _root_.dist_eq_norm] at hdist
    have hBS : B ∈ S := ⟨hBC, by
      have := norm_sub_le B (B - A x); rw [sub_sub_cancel] at this; linarith [Set.mem_ofPred.mp hx]⟩
    set v := u ⟨B, hBS⟩
    have htri : ‖B v‖ ≤ ‖(B - A x) v‖ + ‖A x v‖ := by
      simpa only [sub_apply, sub_add_cancel] using norm_add_le ((B - A x) v) (A x v)
    have hle := ((B - A x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _))
    exact Set.mem_iUnion.mpr ⟨⟨B, hBS⟩, Set.mem_ofPred.mpr (by nlinarith [hu ⟨B, hBS⟩])⟩
  have hμ_union : μ (⋃ B : S, {x | c * ‖u B‖ < ‖A x (u B)‖}) ≠ 0 :=
    mt (measure_mono_null hcover) (Lp.measure_lt_norm_ne_zero (by linarith) (by linarith [hδ_def]))
  obtain ⟨B, hμs⟩ : ∃ B : S, μ {x | c * ‖u B‖ < ‖A x (u B)‖} ≠ 0 := by
    by_contra! hzero; exact hμ_union (measure_iUnion_null hzero)
  have hs : MeasurableSet {x | c * ‖u B‖ < ‖A x (u B)‖} := measurableSet_lt measurable_const
    (((ContinuousLinearMap.apply 𝕜 F (u B)).continuous.norm.comp_stronglyMeasurable
      (Lp.stronglyMeasurable A)).measurable)
  obtain ⟨t, ht, hts, h1, h2⟩ := Measure.exists_subset_measure_lt_top hs (pos_iff_ne_zero.mpr hμs)
  exact ⟨u B, t, ht, hts, h1, h2⟩
end OperatorNorm

end MeasureTheory

end
end


/- Source TauCeti.Analysis.SpecialFunctions.Sqrt, input SHA256 82d6218cc69c3fb9afe915686ab59668ef77fd633b436be93519cd211528982a -/
section
/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Fable 5, Claude Opus 4.8, Claude Opus 5
-/







/-!
# Square-root displacement estimates and limits at zero

Two estimates comparing the real square-root and inverse-square-root functions
with the identity near `1`. These bounds control scalar spectral factors of
positive operators close to the identity. The file also records that the square root is
`1/2`-Hölder, `|√t - √s| ≤ √|t - s|`, that `1 ≤ √(1 + t²)`, `|t / √(1 + t²)| ≤ 1`, that the
modular `√(1 + t²) - 1` is at most `|t|` and `t² / 2` and is locally Lipschitz, that `c √u` tends
to `0` as
`u → 0`, and through positive values as `u → 0⁺` when `c > 0`, and the cancellation
`|d| (√(d² c p))⁻¹ = (√c)⁻¹ (√p)⁻¹` used in changes of variables, and that the radial profile
`t ↦ ψ (√t) / (√t) ^ n` of a `C^k` function supported in `(0, ∞)` is `C^k`.

## Main results

* `Real.abs_sqrt_sub_one_le_abs_sub_one`: for every real `μ`,
  `|√μ - 1| ≤ |μ - 1|`.
* `Real.abs_one_sub_inv_sqrt_le`: if `|μ - 1| ≤ δ ≤ 1/2`,
  `|1 - (√μ)⁻¹| ≤ δ`.
* `Real.abs_sqrt_sub_sqrt_le`: for all reals `t` and `s`, `|√t - √s| ≤ √|t - s|`.
* `Real.one_le_sqrt_one_add_sq`: for every real `t`, `1 ≤ √(1 + t²)`.
* `Real.abs_div_sqrt_one_add_sq_le_one`: for every real `t`, `|t / √(1 + t²)| ≤ 1`.
* `Real.sqrt_one_add_sq_sub_one_le_abs`: for every real `t`, `√(1 + t²) - 1 ≤ |t|`.
* `Real.sqrt_one_add_sq_sub_one_le_sq_div_two`: for every real `t`, `√(1 + t²) - 1 ≤ t² / 2`.
* `Real.abs_sqrt_one_add_sq_sub_sqrt_one_add_sq_le`: for all reals `a` and `b`,
  `|√(1 + a²) - √(1 + b²)| ≤ |a - b| (|a| + |b|)`.
* `Real.le_sqrt_mul_of_sq_le_mul`: if `0 ≤ b` and `a² ≤ c b²` then `a ≤ √c * b`.
* `Real.abs_mul_inv_sqrt_sq_mul_mul`: for `d ≠ 0` and `0 ≤ c`,
  `|d| (√(d² c p))⁻¹ = (√c)⁻¹ (√p)⁻¹`.
* `Real.inv_sqrt_two_sq_add_inv_sqrt_two_sq`: `((√2)⁻¹)² + ((√2)⁻¹)² = 1`.
* `Real.tendsto_mul_sqrt_nhds_zero`: `c √u → 0` as `u → 0`.
* `Real.tendsto_mul_sqrt_nhdsGT_zero`, `Real.tendsto_sqrt_nhdsGT_zero`: for `c > 0`,
  `c √u → 0⁺` as `u → 0⁺`.
* `Real.add_sqrt_sq_add_pos`, `Real.hasDerivAt_add_sqrt_sq_add`,
  `Real.image_add_sqrt_sq_add_eq_Ioi`: the substitution `t ↦ t + √(t² + p)`
  is positive, has an explicit derivative, and maps `ℝ` onto `(0, ∞)` for `p > 0`.
* `Real.contDiff_div_sqrt_pow`: if `ψ` is `C^k` with support in `(0, ∞)`, then
  `t ↦ ψ (√t) / (√t) ^ n` is `C^k`.

## References

[AIQ DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization),
`ForTauCeti/Analysis/SpecialFunctions/Sqrt.lean`.

`Real.add_sqrt_sq_add_pos`, `Real.hasDerivAt_add_sqrt_sq_add` and
`Real.image_add_sqrt_sq_add_eq_Ioi` are extracted from, and their proofs adapted from, Jeremy
Tan's [Mathlib PR #34397](https://github.com/leanprover-community/mathlib4/pull/34397),
commit `376352b6e080265bc0380074baaf9aafa0b70a80`.
-/

section

open Filter
open scoped Topology

namespace Real

/-- For every real `μ`, the square root is no farther from `1` than `μ` is:
`|√μ - 1| ≤ |μ - 1|`. -/
theorem abs_sqrt_sub_one_le_abs_sub_one {μ : ℝ} :
    |sqrt μ - 1| ≤ |μ - 1| := by
  rcases le_total 0 μ with hμ | hμ
  · have hs : 0 ≤ sqrt μ := sqrt_nonneg μ
    have hsq : sqrt μ * sqrt μ = μ := mul_self_sqrt hμ
    have key : |sqrt μ - 1| * (sqrt μ + 1) = |μ - 1| := by
      rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ sqrt μ + 1), ← abs_mul]
      congr 1
      nlinarith [hsq]
    nlinarith [key, mul_nonneg (abs_nonneg (sqrt μ - 1)) hs]
  · have hsqrt : sqrt μ = 0 := sqrt_eq_zero_of_nonpos hμ
    calc
      |sqrt μ - 1| = 1 := by rw [hsqrt]; norm_num
      _ ≤ |μ - 1| := by
        rw [abs_of_nonpos (by linarith : μ - 1 ≤ 0)]
        linarith

/-- If `|μ - 1| ≤ δ ≤ 1 / 2`, then `|1 - (√μ)⁻¹| ≤ δ`.

The hypotheses force `μ` to be positive and keep the inverse square root
bounded near `1`. -/
theorem abs_one_sub_inv_sqrt_le {μ δ : ℝ} (hδ : δ ≤ 1 / 2) (hμ : |μ - 1| ≤ δ) :
    |1 - (sqrt μ)⁻¹| ≤ δ := by
  have hμlb : 1 - δ ≤ μ := by rw [abs_le] at hμ; linarith
  have hμpos : (0 : ℝ) < μ := by linarith
  set s := sqrt μ
  have hs0 : 0 < s := sqrt_pos.mpr hμpos
  have hssq : s ^ 2 = μ := sq_sqrt (le_of_lt hμpos)
  -- `s ≥ 1/2` (since `s² = μ ≥ 1/2`)
  have hssqlb : (1 : ℝ) / 2 ≤ s ^ 2 := by rw [hssq]; linarith
  have hsge : (1 : ℝ) / 2 ≤ s := by nlinarith [hs0, hssqlb]
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hμ
  rw [abs_le] at hμ ⊢
  obtain ⟨hμ1, hμ2⟩ := hμ
  have hssq' : s * s = μ := by nlinarith [hssq]
  -- Lower bound `1 ≤ (1 + δ) * s`: its square is `(1 + δ)² μ ≥ (1 + δ)² (1 - δ) ≥ 1`.
  have hlow : 1 ≤ (1 + δ) * s := by
    have hpos : 0 < (1 + δ) * s := by positivity
    nlinarith [hpos, hssq', hμ1, hμ2, hδ0, hsge, mul_nonneg hδ0 hδ0,
      mul_nonneg (mul_nonneg hδ0 hδ0) hδ0]
  -- Upper bound `(1 - δ) * s ≤ 1`: equivalently `(1 - δ)² μ ≤ 1` when `1 - δ ≥ 0`.
  have hhigh : (1 - δ) * s ≤ 1 := by
    rcases le_or_gt (1 - δ) 0 with h | h
    · nlinarith [hs0, h]
    · nlinarith [hssq', hμ1, hμ2, hδ0, hsge, h, mul_nonneg hδ0 hδ0]
  -- Translate the two multiplicative bounds into bounds on `s⁻¹`.
  have hinv_le : s⁻¹ ≤ 1 + δ := by
    rw [inv_eq_one_div, div_le_iff₀ hs0]; linarith [hlow]
  have hle_inv : 1 - δ ≤ s⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hs0]; linarith [hhigh]
  exact ⟨by linarith [hinv_le], by linarith [hle_inv]⟩

/-- For all reals `t` and `s`, `√t ≤ √s + √|t - s|`. -/
theorem sqrt_le_sqrt_add_sqrt_abs_sub (t s : ℝ) : √t ≤ √s + √|t - s| := by
  rw [sqrt_le_left (by positivity)]
  have hts := sq_sqrt (abs_nonneg (t - s))
  rcases le_total 0 s with hs | hs
  · nlinarith [sq_sqrt hs, le_abs_self (t - s), mul_nonneg (sqrt_nonneg s) (sqrt_nonneg |t - s|)]
  · rw [sqrt_eq_zero_of_nonpos hs]
    nlinarith [le_abs_self (t - s)]

/-- **The square root is `1/2`-Hölder.** For all reals `t` and `s`, `|√t - √s| ≤ √|t - s|`. -/
theorem abs_sqrt_sub_sqrt_le (t s : ℝ) : |√t - √s| ≤ √|t - s| := by
  have h₁ := sqrt_le_sqrt_add_sqrt_abs_sub t s
  have h₂ := sqrt_le_sqrt_add_sqrt_abs_sub s t
  rw [abs_sub_comm s t] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- For every real `t`, `1 ≤ √(1 + t²)`. -/
theorem one_le_sqrt_one_add_sq (t : ℝ) : 1 ≤ √(1 + t ^ 2) :=
  one_le_sqrt.mpr (by nlinarith [sq_nonneg t])

/-- For every real `t`, `|t / √(1 + t²)| ≤ 1`. -/
theorem abs_div_sqrt_one_add_sq_le_one (t : ℝ) : |t / √(1 + t ^ 2)| ≤ 1 := by
  have hpos : 0 < √(1 + t ^ 2) := by linarith [one_le_sqrt_one_add_sq t]
  rw [abs_div, abs_of_pos hpos, div_le_one₀ hpos]
  exact abs_le_sqrt (by linarith)

/-- The modular `√(1 + t²) - 1` grows at most linearly: `√(1 + t²) - 1 ≤ |t|`. -/
theorem sqrt_one_add_sq_sub_one_le_abs (t : ℝ) : √(1 + t ^ 2) - 1 ≤ |t| := by
  rw [sub_le_iff_le_add', sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg t, sq_abs t]

/-- The modular `√(1 + t²) - 1` is at most quadratic: `√(1 + t²) - 1 ≤ t² / 2`. -/
theorem sqrt_one_add_sq_sub_one_le_sq_div_two (t : ℝ) : √(1 + t ^ 2) - 1 ≤ t ^ 2 / 2 := by
  rw [sub_le_iff_le_add', sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (t ^ 2)]

/-- The modular `√(1 + t²) - 1` is locally Lipschitz with a linear modulus:
`|√(1 + a²) - √(1 + b²)| ≤ |a - b| (|a| + |b|)`. -/
theorem abs_sqrt_one_add_sq_sub_sqrt_one_add_sq_le (a b : ℝ) :
    |√(1 + a ^ 2) - √(1 + b ^ 2)| ≤ |a - b| * (|a| + |b|) := by
  have ha := one_le_sqrt_one_add_sq a
  have hb := one_le_sqrt_one_add_sq b
  have hA : √(1 + a ^ 2) ^ 2 = 1 + a ^ 2 := sq_sqrt (by positivity)
  have hB : √(1 + b ^ 2) ^ 2 = 1 + b ^ 2 := sq_sqrt (by positivity)
  have key : (√(1 + a ^ 2) - √(1 + b ^ 2)) * (√(1 + a ^ 2) + √(1 + b ^ 2)) =
      (a - b) * (a + b) := by linear_combination hA - hB
  calc |√(1 + a ^ 2) - √(1 + b ^ 2)|
      ≤ |√(1 + a ^ 2) - √(1 + b ^ 2)| * (√(1 + a ^ 2) + √(1 + b ^ 2)) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    _ = |a - b| * |a + b| := by
        rw [← abs_of_pos (by linarith : 0 < √(1 + a ^ 2) + √(1 + b ^ 2)), ← abs_mul, key,
          abs_mul]
    _ ≤ |a - b| * (|a| + |b|) := mul_le_mul_of_nonneg_left (abs_add_le a b) (abs_nonneg _)

/-- If `a² ≤ c b²` with `0 ≤ b`, then `a ≤ √c * b`. -/
theorem le_sqrt_mul_of_sq_le_mul {a b c : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ c * b ^ 2) :
    a ≤ √c * b :=
  calc a ≤ |a| := le_abs_self a
    _ = √(a ^ 2) := (sqrt_sq_eq_abs a).symm
    _ ≤ √(c * b ^ 2) := sqrt_le_sqrt h
    _ = √c * b := by rw [sqrt_mul' _ (sq_nonneg b), sqrt_sq hb]

/-- **A square factor cancels against its absolute value.** For `d ≠ 0` and `0 ≤ c`,
`|d| (√(d² c p))⁻¹ = (√c)⁻¹ (√p)⁻¹`. This is the cancellation of the Jacobian `|d|` of a change
of variables against the square root of an integrand that has acquired the factor `d²`. -/
theorem abs_mul_inv_sqrt_sq_mul_mul {d c : ℝ} (hd : d ≠ 0) (hc : 0 ≤ c) (p : ℝ) :
    |d| * (√(d ^ 2 * c * p))⁻¹ = (√c)⁻¹ * (√p)⁻¹ := by
  rw [sqrt_mul (mul_nonneg (sq_nonneg d) hc), sqrt_mul (sq_nonneg d), sqrt_sq_eq_abs, mul_inv,
    mul_inv, mul_assoc, mul_inv_cancel_left₀ (abs_ne_zero.2 hd)]

/-- The vector `((√2)⁻¹, (√2)⁻¹)` has unit length: `((√2)⁻¹)² + ((√2)⁻¹)² = 1`. -/
theorem inv_sqrt_two_sq_add_inv_sqrt_two_sq : (√2)⁻¹ ^ 2 + (√2)⁻¹ ^ 2 = (1 : ℝ) := by
  rw [inv_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- For every `c`, `c √u` tends to `0` as `u → 0`. -/
theorem tendsto_mul_sqrt_nhds_zero (c : ℝ) : Tendsto (fun u => c * √u) (𝓝 0) (𝓝 0) := by
  have h : Continuous fun u => c * √u := by fun_prop
  simpa using h.tendsto 0

/-- For `c > 0`, `c √u` tends to `0` through positive values as `u → 0⁺`. -/
theorem tendsto_mul_sqrt_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u => c * √u) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_mul_sqrt_nhds_zero c).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact mul_pos hc (sqrt_pos.2 hu)

/-- The square root tends to `0` through positive values as `u → 0⁺`. -/
theorem tendsto_sqrt_nhdsGT_zero : Tendsto (√·) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
  simpa using tendsto_mul_sqrt_nhdsGT_zero one_pos

/-- The radial profile `t ↦ ψ (√t) / (√t) ^ n` of a `C^k` function `ψ` supported in `(0, ∞)` is
`C^k`. -/
lemma contDiff_div_sqrt_pow {k : WithTop ℕ∞} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ k ψ)
    (hψs : tsupport ψ ⊆ Set.Ioi 0) (n : ℕ) : ContDiff ℝ k fun t ↦ ψ (√t) / (√t) ^ n := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : √t ∈ tsupport ψ
  · have ht0 : 0 < t := sqrt_pos.mp (hψs ht)
    exact ((hψ.contDiffAt.comp t (contDiffAt_sqrt ht0.ne')).div
      ((contDiffAt_sqrt ht0.ne').pow _) (pow_ne_zero _ (sqrt_pos.mpr ht0).ne'))
  · have hev : ∀ᶠ s in 𝓝 t, ψ (√s) / (√s) ^ n = 0 := by
      have : ∀ᶠ s in 𝓝 t, √s ∉ tsupport ψ :=
        continuous_sqrt.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport ψ).isOpen_compl.mem_nhds ht)
      filter_upwards [this] with s hs
      simp [image_eq_zero_of_notMem_tsupport hs]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

/-- For `0 < p`, `t + √(t² + p)` is positive. -/
theorem add_sqrt_sq_add_pos {p : ℝ} (hp : 0 < p) (t : ℝ) : 0 < t + √(t ^ 2 + p) := by
  rcases le_or_gt 0 t with ht | ht; · positivity
  rw [← neg_lt_iff_pos_add']
  nth_rw 1 [← abs_of_nonpos ht.le, ← sqrt_sq_eq_abs, ← add_zero (t ^ 2)]
  gcongr

/-- The derivative of `t ↦ t + √(t² + p)` for `0 < p`. -/
theorem hasDerivAt_add_sqrt_sq_add {p : ℝ} (hp : 0 < p) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t + √(t ^ 2 + p)) ((t + √(t ^ 2 + p)) / √(t ^ 2 + p)) t := by
  rw [← div_add_one (by positivity), add_comm]
  apply (hasDerivAt_id' _).fun_add
  rw [← mul_div_mul_left _ _ two_ne_zero]
  refine ((HasDerivAt.add_const _) ?_).sqrt (by positivity)
  convert hasDerivAt_pow 2 t using 1
  ring

/-- For `0 < p`, the map `t ↦ t + √(t² + p)` sends `ℝ` onto `(0, ∞)`. -/
theorem image_add_sqrt_sq_add_eq_Ioi {p : ℝ} (hp : 0 < p) :
    (fun t : ℝ ↦ t + √(t ^ 2 + p)) '' Set.univ = Set.Ioi 0 := by
  ext x
  rw [Set.image_univ, Set.mem_range, Set.mem_Ioi]
  refine ⟨fun ⟨t, ht⟩ ↦ ht.symm ▸ add_sqrt_sq_add_pos hp t, fun hx ↦ ?_⟩
  use (x ^ 2 - p) / (2 * x)
  have hradicand : ((x ^ 2 - p) / (2 * x)) ^ 2 + p = ((x ^ 2 + p) / (2 * x)) ^ 2 := by
    field_simp
    ring
  have hsqrt : √(((x ^ 2 - p) / (2 * x)) ^ 2 + p) = (x ^ 2 + p) / (2 * x) := by
    rw [hradicand, sqrt_sq (by positivity)]
  rw [hsqrt]
  field_simp
  ring

/-- Subadditivity of the square root: `√(a + b) ≤ √a + √b`. -/
theorem sqrt_add_le_add_sqrt (a b : ℝ) : √(a + b) ≤ √a + √b := by
  rcases le_or_gt 0 a with ha | ha
  · rcases le_or_gt 0 b with hb | hb
    · have h := rpow_add_le_add_rpow (p := 1 / 2) (a := a) (b := b) ha hb (by norm_num)
        (by norm_num)
      simpa only [← sqrt_eq_rpow] using h
    · rw [sqrt_eq_zero_of_nonpos hb.le, add_zero]
      exact sqrt_le_sqrt (by linarith)
  · rw [sqrt_eq_zero_of_nonpos ha.le, zero_add]
    exact sqrt_le_sqrt (by linarith)

end Real

end

end


/- Source TauCeti.Topology.Algebra.Support, input SHA256 21fd3e97345f06dab397f3233b7037a0870ddc0cd1ae056821a9a651a30b25e0 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/




/-!
# Topological support of a translate

The topological support of a right translate of a function on a topological group, and of a
function transported along a homeomorphism, next to Mathlib's `mulTSupport_comp_eq_preimage`.

## Main results

* `TauCeti.mulTSupport_comp_div_right`: the topological multiplicative support of
  `fun y => f (y / x)` is the preimage of that of `f` under `(· / x)`, with additive version
  `TauCeti.tsupport_comp_sub_right`.
* `Homeomorph.tsupport_comp_symm`: transporting a function `F` along a homeomorphism `e` gives
  `F ∘ e⁻¹`, whose topological support is `e(tsupport F)`, with multiplicative version
  `Homeomorph.mulTSupport_comp_symm`.
* `Homeomorph.tsupport_comp_symm_subset_interior_image`: support in the interior of a set is
  transported to support in the interior of its image, with multiplicative version
  `Homeomorph.mulTSupport_comp_symm_subset_interior_image`.
* `Continuous.smul_of_continuousOn_of_tsupport_subset`: a continuous function supported
  in `U`, times a function continuous on `U`, is continuous.
* `TauCeti.tsupport_snd_smul_fst_subset`: the topological support of `(x, y) ↦ f y • g x` lies in
  `tsupport g ×ˢ tsupport f`.
* `HasCompactSupport.comp_of_forall_mem_imp_mem`: a function of `Ψ y` that vanishes outside `T` is
  compactly supported when the preimage of `T` under `Ψ` lies in a compact set.
* `HasCompactSupport.mono_of_eq_zero`: a function vanishing wherever a compactly supported
  function vanishes is compactly supported, with multiplicative version
  `HasCompactMulSupport.mono_of_eq_one`.
* `TauCeti.hasCompactSupport_pi_iff`: a function with values in a finite product is compactly
  supported exactly when every coordinate is, with multiplicative version
  `TauCeti.hasCompactMulSupport_pi_iff`.
-/

section

namespace TauCeti

variable {X G : Type*} [TopologicalSpace X] [Group X] [SeparatelyContinuousMul X] [One G]

/-- The topological multiplicative support of a right translate is the preimage of the
topological multiplicative support under the opposite translation. -/
@[to_additive /-- The topological support of a translate is the translated topological
support. -/]
theorem mulTSupport_comp_div_right (f : X → G) (x : X) :
    (mulTSupport fun y => f (y / x)) = (· / x) ⁻¹' mulTSupport f := by
  simpa [div_eq_mul_inv, Function.comp_def] using
    mulTSupport_comp_eq_preimage f (Homeomorph.mulRight x⁻¹)

section Prod

variable {Y R M : Type*} [Zero R] [Zero M] [SMulWithZero R M]

omit [TopologicalSpace X] [Group X] [SeparatelyContinuousMul X] in
/-- The function `(x, y) ↦ f y • g x` is supported in `support g ×ˢ support f`. -/
theorem support_snd_smul_fst_subset (f : Y → R) (g : X → M) :
    Function.support (fun p : X × Y ↦ f p.2 • g p.1) ⊆ Function.support g ×ˢ Function.support f :=
  fun _ hp ↦ ⟨right_ne_zero_of_smul hp, left_ne_zero_of_smul hp⟩

omit [Group X] [SeparatelyContinuousMul X] in
/-- The function `(x, y) ↦ f y • g x` is supported in `tsupport g ×ˢ tsupport f`. -/
theorem tsupport_snd_smul_fst_subset [TopologicalSpace Y] (f : Y → R) (g : X → M) :
    tsupport (fun p : X × Y ↦ f p.2 • g p.1) ⊆ tsupport g ×ˢ tsupport f :=
  closure_minimal ((support_snd_smul_fst_subset f g).trans
    (Set.prod_mono (subset_tsupport _) (subset_tsupport _)))
    ((isClosed_tsupport _).prod (isClosed_tsupport _))

end Prod

end TauCeti

namespace Continuous

/-- A function `b` continuous with topological support in `U`, times a function `a` continuous
on `U`, is continuous. The function `a` need not be continuous off `U`, and `U` need not be
open. -/
theorem smul_of_continuousOn_of_tsupport_subset {Z 𝕜 F : Type*} [TopologicalSpace Z]
    [TopologicalSpace 𝕜] [Zero F] [TopologicalSpace F] [SMulZeroClass 𝕜 F]
    [ContinuousSMul 𝕜 F] {a : Z → 𝕜} {b : Z → F} {U : Set Z} (hb : Continuous b)
    (hbU : tsupport b ⊆ U) (ha : ContinuousOn a U) : Continuous fun x ↦ a x • b x := by
  have hzero : ∀ x ∈ Uᶜ, b x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hbU h)
  refine continuous_of_tsupport fun x hx ↦ ?_
  have hxU : x ∈ U := hbU (tsupport_smul_subset_right _ _ hx)
  rw [← continuousWithinAt_univ, ← Set.union_compl_self U, continuousWithinAt_union]
  refine ⟨(ha x hxU).smul hb.continuousAt.continuousWithinAt, ?_⟩
  exact (continuousWithinAt_const.smul hb.continuousAt.continuousWithinAt).congr
    (fun y hy ↦ by simp [hzero y hy]) rfl

end Continuous

namespace Homeomorph

variable {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y] [One α]

/-- The topological multiplicative support of a function transported along a homeomorphism `e`
is the image under `e` of its topological multiplicative support. -/
@[to_additive /-- The topological support of a function transported along a homeomorphism `e` is
the image under `e` of its topological support. -/]
theorem mulTSupport_comp_symm (e : X ≃ₜ Y) (F : X → α) :
    mulTSupport (F ∘ e.symm) = e '' mulTSupport F := by
  rw [e.image_eq_preimage_symm, mulTSupport_comp_eq_preimage]

/-- A function whose topological multiplicative support lies in the interior of `s`, transported
along a homeomorphism `e`, has topological multiplicative support in the interior of `e(s)`. -/
@[to_additive /-- A function supported in the interior of `s`, transported along a homeomorphism
`e`, is supported in the interior of `e(s)`. -/]
theorem mulTSupport_comp_symm_subset_interior_image (e : X ≃ₜ Y) {F : X → α} {s : Set X}
    (h : mulTSupport F ⊆ interior s) : mulTSupport (F ∘ e.symm) ⊆ interior (e '' s) := by
  rw [e.mulTSupport_comp_symm, ← e.image_interior]
  exact Set.image_mono h

end Homeomorph

/-- A function of `Ψ y` that vanishes outside `T` is compactly supported when the preimage under
`Ψ` of `T` lies in a compact set. -/
theorem HasCompactSupport.comp_of_forall_mem_imp_mem {X Y Z : Type*} [TopologicalSpace X]
    [R1Space X] [Zero Z] {Ψ : X → Y} {T : Set Y} {K : Set X} (hK : IsCompact K)
    (hΨK : ∀ y, Ψ y ∈ T → y ∈ K) {k : Y → Z}
    (hkz : ∀ z ∉ T, k z = 0) : HasCompactSupport fun y ↦ k (Ψ y) :=
  HasCompactSupport.intro hK fun y hy ↦ hkz _ fun h ↦ hy (hΨK y h)

/-- A function equal to `1` wherever a function with compact multiplicative support is equal to
`1` has compact multiplicative support. -/
@[to_additive /-- A function vanishing wherever a compactly supported function vanishes is
compactly supported. -/]
theorem HasCompactMulSupport.mono_of_eq_one {X β γ : Type*} [TopologicalSpace X] [One β] [One γ]
    {f : X → β} {g : X → γ} (hf : HasCompactMulSupport f) (hg : ∀ x, f x = 1 → g x = 1) :
    HasCompactMulSupport g :=
  hf.mono <| Function.mulSupport_subset_iff'.2 fun x hx ↦ hg x (Function.notMem_mulSupport.1 hx)

namespace TauCeti

/-- A function with values in a finite product has compact multiplicative support exactly when
each coordinate has compact multiplicative support. -/
@[to_additive /-- A function with values in a finite product is compactly supported exactly when
each coordinate is compactly supported. -/]
theorem hasCompactMulSupport_pi_iff {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {M : ι → Type*} [∀ i, One (M i)] {f : X → ∀ i, M i} :
    HasCompactMulSupport f ↔ ∀ i, HasCompactMulSupport (f · i) := by
  simp [hasCompactMulSupport_iff_eventuallyEq, Filter.EventuallyEq, funext_iff]

end TauCeti

end
end


/- Source TauCeti.MeasureTheory.Function.LocallyIntegrable, input SHA256 4a78e81b433be71dfa4e0ec47e9c0d95369c3fa34f81fd3605da218f7218df08 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/












/-!
# Local integrability

Local integrability on an open set is equivalent to local integrability on every open subdomain
whose closure is compact and contained in the original set. This form is useful when a proof can be
localized to relatively compact subdomains.

For a right-translation-invariant measure on an additive group with continuous addition,
local integrability is preserved by translating a function onto any set whose translate stays
inside the original domain. Likewise, for an additive Haar measure on a finite-dimensional real
vector space, it is preserved by a nonzero dilation, and more generally by a linear change of
variables, onto any set whose image stays inside the original domain. For such a measure local
integrability does not depend on the choice of the Haar measure, since any two differ by a finite
positive factor.

In an order with compact closed intervals, a function locally integrable on `[a, ∞)` is
integrable on every interval `(a, b]`.

On a space with continuous addition and zero, a locally integrable function on an open set agrees
with a globally integrable one on any compact subset and on all sufficiently small translates of it.

A function locally integrable on a set `s`, vanishing almost everywhere on `s` off a
null-measurable compact `K ⊆ s`, is integrable on the whole space after extension by zero. This
is the step that turns a local hypothesis plus compact support into a global one. The set `K` is
asked to be null-measurable explicitly because nothing here ties the topology on `X` to its
measurable space -- there is no `OpensMeasurableSpace` or `BorelSpace` assumption, so neither
compactness nor closedness of `K` carries any measurability with it. (Absent a separation axiom
`K` need not even be closed, but that is the lesser obstacle.) The set `s` needs no measurability.

Pointwise suprema and infima of locally integrable functions are locally integrable in a
normed lattice with solid norm, and finite sums of functions locally integrable on a set are
locally integrable on it.

Local integrability on the trace `U ∩ s` of a closed set on an open set is local integrability on
`U` for the measure restricted to `s`.

Pairing a locally integrable function with a fixed vector in an inner product space gives a
locally integrable scalar function, as Mathlib records for `Integrable` and `MemLp`.

For a locally finite measure, Lipschitz postcomposition preserves local integrability on any
set, without a condition on the value of the outer map at zero.

An `Lᵖ` function for a locally finite restriction of a measure to a set, with `1 ≤ p`, is locally
integrable on that set.

Likewise, a function locally integrable on `s` times a continuous function whose compact support
lies in `s`, on either side, is integrable on the whole space, and applying a field of continuous
linear maps that is continuous on a locally closed set `s` to a function locally integrable on `s`
keeps it locally integrable on `s`, as does applying a locally integrable field of operators to a
continuous function.

A function continuous on a compact set is bounded there, so for a measure finite on compact sets
it lies in every `Lᵖ` on each measurable subset of that compact set.
In particular, the squared norm of a continuous compactly supported function is integrable, and so
is the product of a continuous function whose compact support lies in a set `U` with a
function continuous on `U`, as are the coordinatewise pairing `∑ₖ gₖ fₖ` and the weighted squared
length `h ∑ₖ fₖ²` of a continuous family of coordinate vectors `f` compactly supported in `U`, for
`g` and `h` continuous on `U`.

For a locally finite measure, the indicator of a constant on a set that is null-measurable for
the restriction of the measure to `s` is locally integrable on `s`.

A real function with values in `[0, 1]` almost everywhere on a set `s`, and almost everywhere
strongly measurable for the restriction of the measure to `s`, agrees almost everywhere there with a
function that is locally integrable on the whole space and everywhere `[0, 1]`-valued: clamp a
globally strongly measurable representative to `[0, 1]`. The set `s` needs no measurability.

## Main declarations

* `MeasureTheory.LocallyIntegrableOn.comp_add_right_of_mapsTo`: translation onto a smaller set
  preserves local integrability.
* `MeasureTheory.LocallyIntegrableOn.comp_continuousLinearEquiv_of_mapsTo`: a linear change of
  variables onto a smaller set preserves local integrability for an additive Haar measure.
* `MeasureTheory.LocallyIntegrableOn.comp_smul_of_mapsTo`: in particular, so does a nonzero
  dilation.
* `MeasureTheory.LocallyIntegrableOn.smul_measure`: multiplying the measure by a finite constant
  preserves local integrability.
* `MeasureTheory.LocallyIntegrableOn.of_isAddHaarMeasure`: on a locally compact second-countable
  group, local integrability for one additive Haar measure gives it for every other.
* `MeasureTheory.LocallyIntegrableOn.exists_integrable_eqOn_add_of_isCompact`: localization to
  a compact set and its small translates by a globally integrable function.
* `MeasureTheory.LocallyIntegrableOn.integrableOn_Ioc_of_Ici`: local integrability on `[a, ∞)`
  gives integrability on every `(a, b]`.
* `MeasureTheory.locallyIntegrableOn_iff_forall_isCompact_closure`: characterization by
  relatively compact open subdomains.
* `MeasureTheory.locallyIntegrableOn_indicator_const`: the indicator of a constant on a
  null-measurable set is locally integrable.
* `MeasureTheory.LocallyIntegrableOn.indicator_of_isClosed`: local integrability of relative
  zero extension when the support avoids the added boundary.
* `MeasureTheory.LocallyIntegrableOn.integrable_indicator_of_isCompact`: integrability of the
  extension by zero of a locally integrable function supported in a null-measurable compact subset.
* `MeasureTheory.LocallyIntegrableOn.integrable_smul_right_of_hasCompactSupport`: a function
  locally integrable on `s`, scaling a continuous function with compact support in `s`, is
  integrable.
* `MeasureTheory.LocallyIntegrableOn.continuousOn_smul_of_isOpen`: a function locally integrable
  on an open set, times a function continuous on it, is locally integrable on it.
* `MeasureTheory.locallyIntegrableOn_finsetSum`: finite sums preserve local integrability on a
  set.
* `MeasureTheory.LocallyIntegrable.inner_const`: pairing with a fixed vector preserves local
  integrability.
* `MeasureTheory.LocallyIntegrable.indicator₀`: restriction to a null-measurable set preserves
  local integrability.
* `MeasureTheory.Lp.locallyIntegrableOn`: an `Lᵖ` function on a set, with `1 ≤ p`, is locally
  integrable on it.
* `ContinuousOn.memLp_restrict_of_subset_isCompact`: a function continuous on a compact set is in
  every `Lᵖ` on its measurable subsets.
* `Continuous.integrable_of_support_subset_isCompact`: a continuous function supported in a
  compact set is integrable, without a separation assumption on the domain.
* `Continuous.integrable_norm_sq_of_hasCompactSupport`: the squared norm of a continuous
  compactly supported function is integrable.
* `Continuous.integrable_mul_of_continuousOn`: a continuous function compactly supported in
  a set `U`, times a function continuous on `U`, is integrable.
* `Continuous.integrable_smul_of_continuousOn`: the same for a scalar multiple of a continuous
  compactly supported function by a function continuous on `U`, with `U` not required to be open.
* `Continuous.integrable_clm_apply_of_continuousOn`: the same for a continuous compactly
  supported function to which an operator family continuous on `U` is applied.
* `Continuous.integrable_sum_mul_of_continuousOn` and
  `Continuous.integrable_mul_sum_sq_of_continuousOn`: the same for the coordinatewise pairing of a
  family of coordinate vectors continuous on `U` with a continuous one compactly supported in `U`,
  and for the squared length of the latter weighted by a function continuous on `U`.

A function locally integrable for a measure `ν` becomes locally integrable for any measure `ρ`
dominating `ν`, when `ν` has a Lebesgue decomposition with respect to `ρ`, after multiplication
by the Radon–Nikodym derivative `dν/dρ` (`locallyIntegrable_toReal_rnDeriv_smul`).

## Attribution

The characterization uses Mathlib's `exists_open_between_and_isCompact_closure`
to find relatively compact open neighborhoods of individual points. Extension by zero rests on
Mathlib's `LocallyIntegrableOn.integrableOn_compact_subset`, which gives integrability on the
compact support.
Compact localization adapts Mathlib's `LocallyIntegrable.integrableOn_nhds_isCompact` to
an open domain and uses `compact_open_separated_add_right` for the translation neighborhood.
Dilation rests on Mathlib's `map_addHaar_smul`, which computes the image of a Haar measure.
A factor continuous on a compact set keeps an integrable function integrable when the function
vanishes off that set (`MeasureTheory.integrable_continuousOn_smul_of_forall_notMem_eq_zero`).
-/

section

open _root_.MeasureTheory Set TopologicalSpace

namespace MeasureTheory.LocallyIntegrableOn

variable {X F : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [NormedAddCommGroup F] [Lattice F] [HasSolidNorm F] [IsOrderedAddMonoid F]
  {μ : Measure X} {s : Set X} {f g : X → F}

/-- The pointwise supremum of two locally integrable functions is locally integrable. -/
theorem sup (hf : LocallyIntegrableOn f s μ) (hg : LocallyIntegrableOn g s μ) :
    LocallyIntegrableOn (f ⊔ g) s μ := by
  intro x hx
  obtain ⟨U, hU, hfU⟩ := hf x hx
  obtain ⟨V, hV, hgV⟩ := hg x hx
  exact ⟨U ∩ V, Filter.inter_mem hU hV,
    (hfU.mono_set inter_subset_left).sup (hgV.mono_set inter_subset_right)⟩

/-- The pointwise infimum of two locally integrable functions is locally integrable. -/
theorem inf (hf : LocallyIntegrableOn f s μ) (hg : LocallyIntegrableOn g s μ) :
    LocallyIntegrableOn (f ⊓ g) s μ := by
  intro x hx
  obtain ⟨U, hU, hfU⟩ := hf x hx
  obtain ⟨V, hV, hgV⟩ := hg x hx
  exact ⟨U ∩ V, Filter.inter_mem hU hV,
    (hfU.mono_set inter_subset_left).inf (hgV.mono_set inter_subset_right)⟩

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory

/-- A finite sum of functions locally integrable on a set is locally integrable on it. This is the
local form of `MeasureTheory.locallyIntegrable_finsetSum`. -/
theorem locallyIntegrableOn_finsetSum {X F ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [NormedAddCommGroup F] {μ : Measure X} {s : Set X} (t : Finset ι) {f : ι → X → F}
    (hf : ∀ i ∈ t, LocallyIntegrableOn (f i) s μ) :
    LocallyIntegrableOn (fun x => ∑ i ∈ t, f i x) s μ := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction f
    (fun g => LocallyIntegrableOn g s μ) (fun _ _ => LocallyIntegrableOn.add)
    (fun _ _ => ⟨univ, Filter.univ_mem, integrableOn_zero⟩) hf

end MeasureTheory

namespace MeasureTheory

variable {E F : Type*} [MeasurableSpace E] [AddGroup E] [TopologicalSpace E]
  [ContinuousAdd E] [BorelSpace E]
  [TopologicalSpace F] [ContinuousENorm F] {mu : Measure E} [mu.IsAddRightInvariant]
  {Omega V : Set E} {u : E → F} {h : E}

/-- Local integrability is preserved by a translation whose image stays in the original
domain. -/
theorem LocallyIntegrableOn.comp_add_right_of_mapsTo
    (hu : LocallyIntegrableOn u Omega mu) (hVO : MapsTo (· + h) V Omega) :
    LocallyIntegrableOn (fun x => u (x + h)) V mu := by
  intro x hx
  obtain ⟨s, hs, hus⟩ := hu (x + h) (hVO hx)
  refine ⟨(· + h) ⁻¹' s, ?_, ?_⟩
  · exact ((continuous_id.add continuous_const).continuousWithinAt.tendsto_nhdsWithin hVO) hs
  · simpa only [Function.comp_def] using
      ((measurePreserving_add_right mu h).integrableOn_comp_preimage
        (Homeomorph.addRight h).measurableEmbedding).2 hus

end MeasureTheory

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [ESeminormedAddMonoid F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V : Set E} {u : E → F} {R : ℝ}

/-- Local integrability for an additive Haar measure is preserved by a linear change of variables
whose image stays in the original domain. -/
theorem LocallyIntegrableOn.comp_continuousLinearEquiv_of_mapsTo
    (hu : LocallyIntegrableOn u Ω μ) (e : E ≃L[ℝ] E) (hVΩ : MapsTo e V Ω) :
    LocallyIntegrableOn (fun x => u (e x)) V μ := by
  intro x hx
  obtain ⟨s, hs, hus⟩ := hu (e x) (hVΩ hx)
  refine ⟨e ⁻¹' s, e.continuous.continuousWithinAt.tendsto_nhdsWithin hVΩ hs, ?_⟩
  have he : μ.map e = ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ (LinearEquiv.isUnit_det' _).ne_zero
  have hmap : IntegrableOn u s (μ.map e) := by
    rw [he, IntegrableOn, Measure.restrict_smul]
    exact hus.integrable.smul_measure ENNReal.ofReal_ne_top
  exact e.toHomeomorph.measurableEmbedding.integrableOn_map_iff.1 hmap

/-- Local integrability for an additive Haar measure is preserved by a nonzero dilation whose
image stays in the original domain. -/
theorem LocallyIntegrableOn.comp_smul_of_mapsTo (hu : LocallyIntegrableOn u Ω μ) (hR : R ≠ 0)
    (hVΩ : MapsTo (R • ·) V Ω) :
    LocallyIntegrableOn (fun x => u (R • x)) V μ :=
  hu.comp_continuousLinearEquiv_of_mapsTo
    (LinearEquiv.smulOfNeZero ℝ E R hR).toContinuousLinearEquiv hVΩ

end MeasureTheory

namespace MeasureTheory

/-- Local integrability is preserved by multiplying the measure by a finite constant. -/
theorem LocallyIntegrableOn.smul_measure {X F : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [TopologicalSpace F] [ESeminormedAddMonoid F] {μ : Measure X} {s : Set X} {u : X → F}
    (hu : LocallyIntegrableOn u s μ) {c : ENNReal} (hc : c ≠ ⊤) :
    LocallyIntegrableOn u s (c • μ) := by
  intro x hx
  obtain ⟨t, ht, hut⟩ := hu x hx
  refine ⟨t, ht, ?_⟩
  rw [IntegrableOn, Measure.restrict_smul]
  exact hut.integrable.smul_measure hc

/-- Local integrability does not depend on the choice of additive Haar measure. -/
theorem LocallyIntegrableOn.of_isAddHaarMeasure {G F : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace F] [ESeminormedAddMonoid F]
    {μ : Measure G} [μ.IsAddHaarMeasure] {Ω : Set G} {u : G → F} (ν : Measure G)
    [ν.IsAddHaarMeasure] (hu : LocallyIntegrableOn u Ω μ) : LocallyIntegrableOn u Ω ν := by
  rw [Measure.isAddLeftInvariant_eq_smul ν μ]
  exact hu.smul_measure ENNReal.coe_ne_top

end MeasureTheory

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

section RelativelyCompactSubdomains

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
  [LocallyCompactSpace X] [RegularSpace X] {f : X → ε} {Ω : Opens X}

/-- A function is locally integrable on an open set exactly when it is locally integrable on every
open subdomain with compact closure contained in that set. -/
theorem locallyIntegrableOn_iff_forall_isCompact_closure :
    LocallyIntegrableOn f Ω μ ↔
      ∀ V : Opens X, IsCompact (closure (V : Set X)) → closure (V : Set X) ⊆ Ω →
        LocallyIntegrableOn f V μ := by
  constructor
  · intro hf V _ hV
    exact hf.mono_set (subset_closure.trans hV)
  · intro h x hx
    obtain ⟨V, hVo, hxV, hVΩ, hVc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton Ω.isOpen
        (singleton_subset_iff.mpr hx)
    have hf := h ⟨V, hVo⟩ hVc hVΩ x (hxV (mem_singleton x))
    simp only [Opens.coe_mk, hVo.nhdsWithin_eq (hxV (mem_singleton x))] at hf
    exact hf.filter_mono nhdsWithin_le_nhds

end RelativelyCompactSubdomains

/-- Local integrability on the trace `U ∩ s` of a closed set `s` on an open set `U` is local
integrability on `U` for the restriction of the measure to `s`: near points of `U` off `s` the
restricted measure vanishes. -/
theorem LocallyIntegrableOn.restrict_of_inter [OpensMeasurableSpace X] {F : Type*}
    [NormedAddCommGroup F] {f : X → F} {U s : Set X} (hU : IsOpen U) (hs : IsClosed s)
    (hf : LocallyIntegrableOn f (U ∩ s) μ) : LocallyIntegrableOn f U (μ.restrict s) := by
  intro x hx
  by_cases hxs : x ∈ s
  · obtain ⟨t, ht, hint⟩ := hf x ⟨hx, hxs⟩
    obtain ⟨u, hu, hxu, hut⟩ := mem_nhdsWithin.1 ht
    refine ⟨U ∩ u, inter_mem_nhdsWithin _ (hu.mem_nhds hxu), ?_⟩
    rw [IntegrableOn, Measure.restrict_restrict (hU.inter hu).measurableSet]
    exact hint.mono_set fun z hz ↦ hut ⟨hz.1.2, hz.1.1, hz.2⟩
  · refine ⟨sᶜ, mem_nhdsWithin_of_mem_nhds (hs.isOpen_compl.mem_nhds hxs), ?_⟩
    rw [IntegrableOn, Measure.restrict_restrict hs.isOpen_compl.measurableSet,
      compl_inter_self, Measure.restrict_empty]
    exact integrable_zero_measure

/-- For a locally finite measure, the indicator of a constant on a set `t` that is null-measurable
for the restriction of the measure to `s` is locally integrable on `s`. -/
theorem locallyIntegrableOn_indicator_const {F : Type*} [NormedAddCommGroup F]
    [IsLocallyFiniteMeasure μ] {s t : Set X} (ht : NullMeasurableSet t (μ.restrict s)) (c : F) :
    LocallyIntegrableOn (t.indicator fun _ => c) s μ :=
  (((locallyIntegrable_const c).indicator (measurableSet_toMeasurable _ t)).locallyIntegrableOn
    s).congr (indicator_ae_eq_of_ae_eq_set ht.toMeasurable_ae_eq)

/-- A real function with values in `[0, 1]` almost everywhere on a set `s` agrees almost
everywhere on `s` with a function that is locally integrable on the whole space and everywhere
`[0, 1]`-valued. -/
theorem exists_locallyIntegrable_mem_Icc_ae_eq [IsLocallyFiniteMeasure μ] {u : X → ℝ}
    {s : Set X} (hu : AEStronglyMeasurable u (μ.restrict s))
    (hu01 : ∀ᵐ x ∂μ.restrict s, u x ∈ Icc (0 : ℝ) 1) :
    ∃ w : X → ℝ, LocallyIntegrable w μ ∧ (∀ x, w x ∈ Icc (0 : ℝ) 1) ∧ w =ᵐ[μ.restrict s] u := by
  -- Clamp a strongly measurable representative of `u` to `[0, 1]`.
  let g : X → ℝ := fun x => max 0 (min (hu.mk u x) 1)
  have hmem (x : X) : g x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hgm : Measurable g := by
    have := hu.stronglyMeasurable_mk.measurable
    fun_prop
  refine ⟨g, (locallyIntegrable_const (1 : ℝ)).mono hgm.aestronglyMeasurable
    (ae_of_all _ fun x => ?_), hmem, ?_⟩
  · rw [Real.norm_eq_abs, norm_one, abs_le]
    exact ⟨by linarith [(hmem x).1], (hmem x).2⟩
  · filter_upwards [hu01, hu.ae_eq_mk] with x hx hxe
    simp [g, ← hxe, hx.1, hx.2]

end MeasureTheory

namespace MeasureTheory.LocallyIntegrableOn

section CompactLocalization

open Filter Topology

variable {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [AddZeroClass E]
  [ContinuousAdd E] [OpensMeasurableSpace E] [TopologicalSpace F]
  [ESeminormedAddMonoid F] [PseudoMetrizableSpace F]
  {μ : Measure E} {u : E → F} {s K : Set E}

/-- A function locally integrable on an open set agrees with a globally integrable function
on all sufficiently small translates of each compact subset; taking the translation `0` shows that
they agree on the subset itself. -/
theorem exists_integrable_eqOn_add_of_isCompact (hu : LocallyIntegrableOn u s μ)
    (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ w : E → F, Integrable w μ ∧ ∀ᶠ y in 𝓝 (0 : E), ∀ x ∈ K, w (x + y) = u (x + y) := by
  obtain ⟨U, hU, hKU, huU⟩ : ∃ U, IsOpen U ∧ K ⊆ U ∧ IntegrableOn u U μ := by
    refine hK.induction_on ?_ ?_ ?_ ?_
    · exact ⟨∅, isOpen_empty, Subset.rfl, integrableOn_empty⟩
    · rintro A B hAB ⟨U, hU, hBU, huU⟩
      exact ⟨U, hU, hAB.trans hBU, huU⟩
    · rintro A B ⟨U, hU, hAU, huU⟩ ⟨V, hV, hBV, huV⟩
      exact ⟨U ∪ V, hU.union hV, union_subset_union hAU hBV, huU.union huV⟩
    · intro x hx
      obtain ⟨V, hV, huV⟩ := hu x (hKs hx)
      rw [hs.nhdsWithin_eq (hKs hx)] at hV
      obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.1 hV
      exact ⟨U, nhdsWithin_le_nhds (hU.mem_nhds hxU),
        U, hU, Subset.rfl, huV.mono_set hUV⟩
  refine ⟨U.indicator u, (integrable_indicator_iff hU.measurableSet).2 huU, ?_⟩
  obtain ⟨V, hV, hKV⟩ := compact_open_separated_add_right hK hU hKU
  filter_upwards [hV] with y hy x hx
  exact indicator_of_mem (hKV ⟨x, hx, y, hy, rfl⟩) u

end CompactLocalization

section OrderIntervals

variable {X ε : Type*} [MeasurableSpace X] [TopologicalSpace X] [Preorder X] [CompactIccSpace X]
  [TopologicalSpace ε] [ContinuousENorm ε] [PseudoMetrizableSpace ε] {μ : Measure X} {f : X → ε}
  {a : X}

/-- A function locally integrable on `[a, ∞)` is integrable on every interval `(a, b]`. -/
theorem integrableOn_Ioc_of_Ici (hf : LocallyIntegrableOn f (Ici a) μ) (b : X) :
    IntegrableOn f (Ioc a b) μ :=
  (hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set Ioc_subset_Icc_self

end OrderIntervals

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

section ExtendByZero

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] [PseudoMetrizableSpace ε]
  {f : X → ε} {s K : Set X}

/-- A function locally integrable on a set `s` and vanishing almost everywhere on
`s` off a null-measurable compact `K ⊆ s` is, after extension by zero, integrable on the whole
space.

`K` carries its own null-measurability hypothesis rather than inheriting one from compactness:
no assumption here relates the topology on `X` to its measurable space, so a compact -- or even
closed -- set need not be measurable at all. -/
theorem integrable_indicator_of_isCompact (hloc : LocallyIntegrableOn f s μ)
    (hK : IsCompact K)
    (hKmeas : NullMeasurableSet K μ) (hKs : K ⊆ s)
    (hf : ∀ᵐ x ∂μ.restrict s, x ∉ K → f x = 0) :
    Integrable (s.indicator f) μ := by
  have hae : s.indicator f =ᵐ[μ] K.indicator f := by
    filter_upwards [ae_imp_of_ae_restrict hf] with x hx
    by_cases hxs : x ∈ s
    · by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxK]
      · rw [Set.indicator_of_mem hxs, Set.indicator_of_notMem hxK, hx hxs hxK]
    · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem fun hxK => hxs (hKs hxK)]
  exact ((hloc.integrableOn_compact_subset hKs hK).integrable_indicator₀ hKmeas).congr hae.symm

end ExtendByZero

section RelativeExtension

variable [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X]
  {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F] [PseudoMetrizableSpace F]
  {f : X → F} {s t K : Set X}

/-- Extension by zero preserves local integrability on `t` when the function vanishes off a
closed set `K` and `t ∩ K` lies in its original domain `s`, which is null-measurable. The support
may meet the boundary of `t`; it need not be compact. -/
theorem indicator_of_isClosed (hf : LocallyIntegrableOn f s μ) (hs : NullMeasurableSet s μ)
    (ht : IsLocallyClosed t) (hK : IsClosed K) (hKs : t ∩ K ⊆ s)
    (hzero : ∀ᵐ x ∂μ.restrict s, x ∉ K → f x = 0) :
    LocallyIntegrableOn (s.indicator f) t μ := by
  apply (locallyIntegrableOn_iff ht).2
  intro C hCt hC
  have hCK : C ∩ K ⊆ s := fun x hx => hKs ⟨hCt hx.1, hx.2⟩
  have hi := (hf.integrableOn_compact_subset hCK (hC.inter_right hK)).integrable_indicator
    (hC.isClosed.measurableSet.inter hK.measurableSet)
  refine (hi.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem hC.isClosed.measurableSet,
    ((ae_restrict_iff'₀ hs).1 hzero).filter_mono
      (ae_mono Measure.restrict_le_self)] with x hxC hx
  by_cases hxK : x ∈ K
  · simp [hxC, hxK, hCK ⟨hxC, hxK⟩]
  · by_cases hxs : x ∈ s
    · simp [hxC, hxK, hxs, hx hxs hxK]
    · simp [hxC, hxK, hxs]

end RelativeExtension

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrable

variable {X 𝕜 E : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {f : X → E}

/-- Pairing a locally integrable function with a fixed vector preserves local integrability, the
analogue of Mathlib's `MeasureTheory.Integrable.inner_const`. -/
theorem inner_const (hf : LocallyIntegrable f μ) (c : E) :
    LocallyIntegrable (fun x => inner 𝕜 (f x) c) μ := by
  simpa only [Function.comp_def, innerSLFlip_apply_apply] using
    locallyIntegrableOn_univ.1
      ((innerSLFlip 𝕜 c).locallyIntegrableOn_comp (hf.locallyIntegrableOn univ))

/-- Restricting a locally integrable function to a null-measurable set preserves local
integrability, the analogue of Mathlib's `MeasureTheory.Integrable.indicator₀`. -/
theorem indicator₀ {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F] {g : X → F}
    (hg : LocallyIntegrable g μ) {s : Set X} (hs : NullMeasurableSet s μ) :
    LocallyIntegrable (s.indicator g) μ :=
  (hg.indicator (measurableSet_toMeasurable μ s)).congr
    (indicator_ae_eq_of_ae_eq_set hs.toMeasurable_ae_eq)

end MeasureTheory.LocallyIntegrable

namespace MeasureTheory.LocallyIntegrable

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

/-- The product of a locally integrable function with an almost everywhere strongly measurable,
almost everywhere bounded one is locally integrable, the analogue of Mathlib's
`MeasureTheory.Integrable.mul_bdd`. -/
theorem mul_bdd {𝕜 : Type*} [NormedRing 𝕜] {u v : X → 𝕜} {C : ℝ} (hu : LocallyIntegrable u μ)
    (hv : AEStronglyMeasurable v μ) (hvC : ∀ᵐ x ∂μ, ‖v x‖ ≤ C) :
    LocallyIntegrable (fun x => u x * v x) μ := fun x => by
  obtain ⟨s, hs, hus⟩ := hu x
  exact ⟨s, hs, hus.mul_bdd hv.restrict (ae_restrict_of_ae hvC)⟩

end MeasureTheory.LocallyIntegrable

namespace MeasureTheory.Lp

variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace X]
  {μ : Measure X} {s : Set X} [IsLocallyFiniteMeasure (μ.restrict s)] [NormedAddCommGroup E]
  {p : ENNReal}

/-- An `Lᵖ` function on `s`, for `1 ≤ p` and a measure whose restriction to `s` is locally finite,
is locally integrable on `s`. -/
theorem locallyIntegrableOn (g : Lp E p (μ.restrict s)) (hp : 1 ≤ p) :
    LocallyIntegrableOn g s μ := by
  intro x _
  obtain ⟨U, hU, hgU⟩ := ((Lp.memLp g).locallyIntegrable hp) x
  refine ⟨s ∩ U, inter_mem_nhdsWithin s hU, ?_⟩
  rw [IntegrableOn, ← Measure.restrict_restrict_of_subset (inter_subset_left (s := s) (t := U))]
  exact Integrable.mono_measure hgU (Measure.restrict_mono inter_subset_right le_rfl)

end MeasureTheory.Lp

section ContinuousOn

variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup E]

/-- A continuous function supported in a compact set is integrable for any measure finite on
compact sets. Neither closedness nor measurability of the compact set is required. -/
theorem Continuous.integrable_of_support_subset_isCompact {f : X → E} {K : Set X}
    (hf : Continuous f) (hK : IsCompact K) (hsupp : Function.support f ⊆ K) :
    Integrable f μ := by
  have hmeas := hf.stronglyMeasurable_of_support_subset_isCompact hK hsupp
  exact (hf.continuousOn.integrableOn_of_subset_isCompact hK hmeas.measurableSet_support
    hsupp ((measure_mono hsupp).trans_lt hK.measure_lt_top).ne).integrable_of_forall_notMem_eq_zero
    (fun _ hx ↦ Function.notMem_support.mp hx)

/-- The squared norm of a continuous compactly supported function is integrable for any measure
finite on compact sets. -/
theorem Continuous.integrable_norm_sq_of_hasCompactSupport {F : Type*}
    [SeminormedAddCommGroup F] {f : X → F}
    (hf : Continuous f) (hcf : HasCompactSupport f) : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  exact hcf.comp_left (g := fun v ↦ ‖v‖ ^ 2) (by simp)

/-- The product of a continuous compactly supported function `f`, whose support lies in a set
`U`, with a function `g` continuous on `U` is integrable, for any measure finite on compact sets.
The function `g` need not be continuous, or even bounded, off `U`. -/
theorem Continuous.integrable_mul_of_continuousOn {R : Type*} [NormedRing R] {f g : X → R}
    {U : Set X} (hf : Continuous f) (hcf : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) (hg : ContinuousOn g U) : Integrable (fun x ↦ f x * g x) μ := by
  have hK : ContinuousOn (fun x ↦ f x * g x) (tsupport f) :=
    hf.continuousOn.mul (hg.mono hfU)
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport f)
    ((Function.support_mul_subset_left f g).trans (subset_tsupport f))]
  exact hK.integrableOn_compact' hcf.isCompact (isClosed_tsupport f).measurableSet

/-- The scalar multiple of a continuous compactly supported function `b`, whose support lies in a
set `U`, by a function `a` continuous on `U` is integrable, for any measure finite on compact
sets. The function `a` need not be continuous, or even bounded, off `U`, and `U` need not be
open. -/
theorem Continuous.integrable_smul_of_continuousOn {𝕜 F : Type*} [TopologicalSpace 𝕜]
    [NormedAddCommGroup F] [SMulZeroClass 𝕜 F] [ContinuousSMul 𝕜 F] {a : X → 𝕜} {b : X → F}
    {U : Set X} (hb : Continuous b) (hbc : HasCompactSupport b) (hbU : tsupport b ⊆ U)
    (ha : ContinuousOn a U) : Integrable (fun x ↦ a x • b x) μ :=
  (hb.smul_of_continuousOn_of_tsupport_subset hbU ha).integrable_of_hasCompactSupport
    hbc.smul_left

/-- An operator family `L` continuous on a set `U`, applied to a continuous compactly supported
function `u` whose support lies in `U`, is integrable, for any measure finite on compact sets. The
family `L` need not be continuous, or even bounded, off `U`. -/
theorem Continuous.integrable_clm_apply_of_continuousOn {𝕜 V W : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] {L : X → V →L[𝕜] W} {u : X → V} {U : Set X} (hu : Continuous u)
    (huc : HasCompactSupport u) (huU : tsupport u ⊆ U) (hL : ContinuousOn L U) :
    Integrable (fun x ↦ L x (u x)) μ := by
  have hK : ContinuousOn (fun x ↦ L x (u x)) (tsupport u) :=
    (hL.mono huU).clm_apply hu.continuousOn
  have hsupp : Function.support (fun x ↦ L x (u x)) ⊆ Function.support u :=
    fun x hx h0 ↦ hx (by simp [h0])
  rw [← integrableOn_iff_integrable_of_support_subset (hsupp.trans (subset_tsupport u))]
  exact hK.integrableOn_compact' huc.isCompact (isClosed_tsupport u).measurableSet

/-- The coordinatewise pairing `x ↦ ∑ k ∈ s, g x k * f x k` of a continuous compactly supported
family of coordinate vectors `f`, whose support lies in a set `U`, with a family `g` continuous on
`U` is integrable, for any measure finite on compact sets. The family `g` need not be continuous
off `U`. -/
theorem Continuous.integrable_sum_mul_of_continuousOn {R κ : Type*} [NormedRing R]
    {s : Finset κ} {g f : X → κ → R} {U : Set X} (hf : Continuous f) (hcf : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) (hg : ContinuousOn g U) :
    Integrable (fun x ↦ ∑ k ∈ s, g x k * f x k) μ :=
  integrable_finsetSum _ fun k _ ↦
    ((continuous_apply k).comp hf).integrable_smul_of_continuousOn
      (hcf.comp_left (g := fun a : κ → R ↦ a k) rfl)
      ((tsupport_comp_subset (g := fun a : κ → R ↦ a k) rfl f).trans hfU)
      ((continuous_apply k).comp_continuousOn hg)

/-- The weighted squared length `x ↦ h x * ∑ k ∈ s, f x k ^ 2` of a continuous compactly supported
family of coordinate vectors `f`, whose support lies in a set `U`, with a weight `h` continuous on
`U` is integrable, for any measure finite on compact sets. The weight `h` need not be continuous
off `U`. -/
theorem Continuous.integrable_mul_sum_sq_of_continuousOn {R κ : Type*} [NormedRing R]
    {s : Finset κ} {h : X → R} {f : X → κ → R} {U : Set X} (hf : Continuous f)
    (hcf : HasCompactSupport f) (hfU : tsupport f ⊆ U) (hh : ContinuousOn h U) :
    Integrable (fun x ↦ h x * ∑ k ∈ s, f x k ^ 2) μ := by
  set q : (κ → R) → R := fun a ↦ ∑ k ∈ s, a k ^ 2
  have hq : q 0 = 0 := by simp [q]
  exact (continuous_finsetSum s fun k _ ↦ ((continuous_apply k).comp hf).pow 2
    ).integrable_smul_of_continuousOn (hcf.comp_left hq)
      ((tsupport_comp_subset hq f).trans hfU) hh

/-- A function continuous on a compact set `K` lies in every `Lᵖ` on each measurable subset of
`K`, for a measure that is finite on compact sets: it is bounded there, and the subset has finite
measure. -/
theorem ContinuousOn.memLp_restrict_of_subset_isCompact {f : X → E} {K s : Set X}
    (hf : ContinuousOn f K) (hK : IsCompact K) (hs : MeasurableSet s) (hsK : s ⊆ K)
    (p : ENNReal) : MemLp f p (μ.restrict s) := by
  have : IsFiniteMeasure (μ.restrict s) :=
    isFiniteMeasure_restrict.2 (measure_lt_top_of_subset hsK hK.measure_lt_top.ne).ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable_of_subset_isCompact hK hs hsK) C
    ((ae_restrict_iff' hs).2 (ae_of_all _ fun x hx => hC x (hsK hx)))

end ContinuousOn

namespace MeasureTheory.LocallyIntegrableOn

variable {X A B : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [NormedAddCommGroup A] [NormedAddCommGroup B]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {s : Set X} {u : X → A}
  {g : A → B} {C : NNReal}

/-- For a locally finite measure, Lipschitz postcomposition preserves local integrability on any
set. No condition on the value of the outer map at zero is needed locally. -/
theorem comp_lipschitz (hu : LocallyIntegrableOn u s μ) (hg : LipschitzWith C g) :
    LocallyIntegrableOn (g ∘ u) s μ := by
  intro x hx
  obtain ⟨t, ht, hut⟩ := hu x hx
  obtain ⟨v, hv, hμv⟩ := μ.finiteAt_nhds x
  have huK := hut.mono_set (inter_subset_left (t := v))
  have : IsFiniteMeasure (μ.restrict (t ∩ v)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_right).trans_lt hμv).ne
  refine ⟨t ∩ v, Filter.inter_mem ht (mem_nhdsWithin_of_mem_nhds hv), ?_⟩
  refine ((huK.norm.const_mul (C : ℝ)).add (integrable_const ‖g 0‖)).mono'
    (hg.continuous.comp_aestronglyMeasurable huK.aestronglyMeasurable) (.of_forall fun x => ?_)
  calc ‖g (u x)‖ ≤ ‖g (u x) - g 0‖ + ‖g 0‖ := norm_le_norm_sub_add _ _
    _ ≤ C * ‖u x‖ + ‖g 0‖ := add_le_add (by simpa using hg.norm_sub_le (u x) 0) le_rfl

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrableOn

variable {X E 𝕜 : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {μ : Measure X} {s : Set X} {f : X → 𝕜} {g : X → E}

/-- If `f` is locally integrable on `s` and `g` is continuous with compact support contained in
`s`, then `f • g` is integrable. This is the relative form of Mathlib's
`LocallyIntegrable.integrable_smul_right_of_hasCompactSupport`. -/
theorem integrable_smul_right_of_hasCompactSupport (hf : LocallyIntegrableOn f s μ)
    (hg : Continuous g) (h'g : HasCompactSupport g) (hgs : tsupport g ⊆ s) :
    Integrable (fun x ↦ f x • g x) μ := by
  have : (tsupport g).indicator (fun x ↦ f x • g x) = fun x ↦ f x • g x :=
    indicator_eq_self.2 <| Function.support_subset_iff'.2 fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← this, indicator_smul_left]
  refine Integrable.smul_of_top_left ?_ (hg.memLp_top_of_hasCompactSupport h'g μ)
  rw [integrable_indicator_iff (isClosed_tsupport g).measurableSet]
  exact hf.integrableOn_compact_subset hgs h'g

/-- If `f` is locally integrable on `s` and `g` is continuous with compact support contained in
`s`, then `g • f` is integrable. This is the relative form of Mathlib's
`LocallyIntegrable.integrable_smul_left_of_hasCompactSupport`. -/
theorem integrable_smul_left_of_hasCompactSupport {f : X → E} {g : X → 𝕜}
    (hf : LocallyIntegrableOn f s μ) (hg : Continuous g) (h'g : HasCompactSupport g)
    (hgs : tsupport g ⊆ s) : Integrable (fun x ↦ g x • f x) μ := by
  have : (tsupport g).indicator (fun x ↦ g x • f x) = fun x ↦ g x • f x :=
    indicator_eq_self.2 <| Function.support_subset_iff'.2 fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← this, indicator_smul]
  refine Integrable.smul_of_top_right ?_ (hg.memLp_top_of_hasCompactSupport h'g μ)
  rw [integrable_indicator_iff (isClosed_tsupport g).measurableSet]
  exact hf.integrableOn_compact_subset hgs h'g

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrableOn

variable {X 𝕜 F G : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [T2Space X] [LocallyCompactSpace X] [NontriviallyNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {μ : Measure X} {s : Set X}

/-- Applying a field of continuous linear maps that is continuous on a locally closed set `s` to a
function locally integrable on `s` gives a function locally integrable on `s`. This is the
operator-valued counterpart of Mathlib's `LocallyIntegrableOn.continuousOn_smul`. -/
theorem continuousOn_clm_apply {f : X → F} {A : X → F →L[𝕜] G} (hs : IsLocallyClosed s)
    (hf : LocallyIntegrableOn f s μ) (hA : ContinuousOn A s) :
    LocallyIntegrableOn (fun x ↦ A x (f x)) s μ := by
  rw [locallyIntegrableOn_iff hs] at hf ⊢
  intro k hks hk
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hA.mono hks)
  refine Integrable.mono' ((hf k hks hk).norm.const_mul C) ?_
    ((ae_restrict_iff' hk.measurableSet).2 <| ae_of_all _ fun x hx ↦ (A x).le_of_opNorm_le
      (hC x hx) _)
  exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
    ((hA.mono hks).aestronglyMeasurable_of_isCompact hk hk.measurableSet)
    (hf k hks hk).aestronglyMeasurable

/-- Applying a field of continuous linear maps that is locally integrable on a locally closed set
`s` to a function continuous on `s` gives a function locally integrable on `s`. This is the
counterpart of `MeasureTheory.LocallyIntegrableOn.continuousOn_clm_apply` with the roles of the
operator and the vector exchanged. -/
theorem clm_apply_continuousOn {f : X → F} {A : X → F →L[𝕜] G} (hs : IsLocallyClosed s)
    (hA : LocallyIntegrableOn A s μ) (hf : ContinuousOn f s) :
    LocallyIntegrableOn (fun x ↦ A x (f x)) s μ := by
  rw [locallyIntegrableOn_iff hs] at hA ⊢
  intro k hks hk
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hf.mono hks)
  refine Integrable.mono' ((hA k hks hk).norm.mul_const C) ?_
    ((ae_restrict_iff' hk.measurableSet).2 <| ae_of_all _ fun x hx ↦ (A x).le_opNorm_of_le
      (hC x hx))
  exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
    (hA k hks hk).aestronglyMeasurable
    ((hf.mono hks).aestronglyMeasurable_of_isCompact hk hk.measurableSet)

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrableOn

variable {X E 𝕜 : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedRing 𝕜] [SecondCountableTopologyEither X 𝕜] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E] {μ : Measure X} {s : Set X} {f : X → E} {g : X → 𝕜}

/-- A function locally integrable on an open set stays locally integrable on it after
multiplication by a function continuous on the set. Unlike
`MeasureTheory.LocallyIntegrableOn.continuousOn_smul`, this needs no local compactness: near each
point the factor is bounded and measurable on a small open set. -/
theorem continuousOn_smul_of_isOpen (hs : IsOpen s) (hf : LocallyIntegrableOn f s μ)
    (hg : ContinuousOn g s) : LocallyIntegrableOn (fun x => g x • f x) s μ := by
  intro x hx
  obtain ⟨t, ht, hft⟩ := hf x hx
  rw [hs.nhdsWithin_eq hx] at ht
  have hgx : ∀ᶠ y in nhds x, ‖g y‖ ≤ ‖g x‖ + 1 :=
    ((hg.continuousAt (hs.mem_nhds hx)).norm.tendsto.eventually
      (gt_mem_nhds (lt_add_one ‖g x‖))).mono fun _ h => h.le
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem ht hgx)
    (hs.mem_nhds hx))
  refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), ?_⟩
  exact ((hft.mono_set (fun y hy => (hVsub hy).1.1)).bdd_smul (‖g x‖ + 1)
    ((hg.mono fun y hy => (hVsub hy).2).aestronglyMeasurable hV.measurableSet)
    (ae_restrict_of_forall_mem hV.measurableSet fun y hy => (hVsub hy).1.2))

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory

section CompactlySupportedSmul

variable {E F 𝕜 : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [T2Space E] [NormedAddCommGroup F] [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
  [SecondCountableTopologyEither E 𝕜] {μ : Measure E}

/-- A factor continuous on a compact set `s` keeps an integrable function integrable when the
function vanishes off `s`. -/
theorem integrable_continuousOn_smul_of_forall_notMem_eq_zero {s : Set E}
    (hs : IsCompact s) {w : E → F} (hw : Integrable w μ) (hw0 : ∀ x ∉ s, w x = 0)
    {f : E → 𝕜} (hf : ContinuousOn f s) : Integrable (fun x => f x • w x) μ :=
  (hw.integrableOn.continuousOn_smul hf hs).integrable_of_forall_notMem_eq_zero
    fun x hx => by simp [hw0 x hx]

end CompactlySupportedSmul

section RadonNikodym

variable {X F : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `ν ≪ ρ` and `g` is locally integrable for `ν`, then `(dν/dρ) g` is locally integrable for
`ρ`. -/
theorem locallyIntegrable_toReal_rnDeriv_smul {ν ρ : Measure X} [SigmaFinite ν]
    [Measure.HaveLebesgueDecomposition ν ρ] (hνρ : ν ≪ ρ) {g : X → F} (hg : LocallyIntegrable g ν) :
    LocallyIntegrable (fun x => (ν.rnDeriv ρ x).toReal • g x) ρ := by
  intro x
  obtain ⟨s, hs, hgs⟩ := hg x
  refine ⟨interior s, interior_mem_nhds.2 hs, ?_⟩
  have hi := (integrable_rnDeriv_smul_iff hνρ).2
    ((integrable_indicator_iff isOpen_interior.measurableSet).2 (hgs.mono_set interior_subset))
  apply (integrable_indicator_iff isOpen_interior.measurableSet).1
  convert hi using 1
  ext y
  by_cases hy : y ∈ interior s <;> simp [hy]

end RadonNikodym

end MeasureTheory

end
end


/- Source TauCeti.MeasureTheory.Integral.Bochner.Basic, input SHA256 5147b6fe3892e084fb315f09f6d7a51458d25553bc6574aec2684d006a6b9cb6 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/













/-!
# Additional lemmas for the Bochner integral

This file records general-purpose lemmas for Bochner integrals, including bridges between
real-valued Bochner integrals and extended-nonnegative Lebesgue integrals, as well as inequalities
for set and probability integrals.

## Continuous additive maps

* `AddMonoidHom.integral_comp_comm` commutes integration with a continuous additive map
  between real Banach spaces.
* `MeasureTheory.integral_comp_comm_of_addMonoidHomClass` is the same statement for a bundled
  continuous additive homomorphism of any class.

## Bounded multipliers

* `MeasureTheory.norm_integral_smul_le_of_support_subset`: a multiplier `g` bounded by `K` on a
  set containing the support of an integrable `f` gives `‖∫ g • f‖ ≤ K ∫ ‖f‖`.

## Differences of integrals

* `TauCeti.MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub` bounds the difference
  of two integrals by the integral of the norm of the difference, with no integrability
  assumption.
* `TauCeti.MeasureTheory.norm_integral_le_of_eLpNorm_one_le` bounds the norm of an integral by any
  real bound on the `L¹` norm of the integrand.

## Counting measures of multisets

* `Multiset.integrable_sum_map_dirac` and `Multiset.integral_sum_map_dirac`: every function is
  integrable against the counting measure `∑_{x ∈ s} δₓ` of a multiset `s`, with integral the sum
  of its values over `s`. Its measure-level facts are in `TauCeti.MeasureTheory.Measure.Dirac`.

## Measures carried by the roots of a polynomial

* `measure_compl_roots_eq_zero_of_integral_norm_eval_sq_eq_zero`: a measure against which the
  integrable function `|p|²` has integral zero is carried by the roots of the nonzero
  polynomial `p`.
* `Polynomial.integral_norm_eval_sq_sum_roots_eq_zero`: the root counting measure of a polynomial
  `p` gives integral zero to `|p|²`.

## Positive parts

* `ofReal_integral_le_lintegral_ofReal` bounds the positive part of a real-valued
  function's integral by the integral of its pointwise positive part.
* `ofReal_integral_sq_div_le_lintegral_enorm` bounds `∫ h² / C` by the `L¹` norm `∫⁻ ‖h‖ₑ` of
  a real-valued function `h` with `|h| ≤ C` almost everywhere.
* `lintegral_ofReal_eq_one` gives a probability density (almost everywhere nonnegative, with
  integral one) total extended mass one.
* `ofReal_integral_add_ofReal_integral_le` adds the positive parts of two integrals `∫ F` and
  `∫ G` whose integrands satisfy `0 ≤ F ≤ N` and `F + G ≤ N` almost everywhere, for an
  integrable function `N`.
* `integral_min_le_left` and `integral_le_integral_max` compare the integral of an integrable
  function with that of its pointwise minimum or maximum with another integrable function.
* `integral_mono_of_integral_nonneg` gives `∫ g ≤ ∫ h` for `g ≤ h` almost everywhere,
  with `h` integrable and `∫ h ≥ 0`, without assuming `g` integrable.
* `ofReal_setIntegral_norm_sq_eq` reads the set integral of `‖f‖²` in `ℝ≥0∞` as the lower
  integral of `‖f‖ₑ ^ 2`.
* `toReal_lintegral_coe_eq_integral` identifies `(∫⁻ ω, (f ω : ℝ≥0∞) ∂μ).toReal` with
  `∫ ω, (f ω : ℝ) ∂μ` for any almost-everywhere measurable `f : Ω → ℝ≥0`.

## Exponentials

* `integrable_exp_neg_of_ae_nonneg` shows that the negative exponential of an almost-everywhere
  nonnegative function is integrable on a finite measure space, and
  `integral_exp_neg_le_one_of_ae_nonneg` that its integral against a probability measure is at
  most `1`.

## Set and probability integrals

* `nonpos_nonneg_of_mem_Icc_of_integral_eq_zero`: a mean zero random variable with values in
  `[a, b]` has `a ≤ 0 ≤ b`.
* `setIntegral_norm_add_sq_le` integrates the pointwise bound
  `‖g + h‖² ≤ 2 ‖g‖² + 2 ‖h‖²` over a set.
* `setIntegral_norm_sub_sq_le_add_of_le` transfers a square-mean decay estimate from `K` on a
  pair of sets `s ⊆ S` to any `f` close to `K` in square mean on `S`.
* `sq_setIntegral_le_measureReal_mul_setIntegral_sq` is Cauchy--Schwarz for a real-valued set
  integral, in squared form; on a probability space, with `S` the whole space, it is the
  second-moment lower bound `(∫ f)² ≤ ∫ f²`.
* `measureReal_inter_lt_le_setIntegral_max_sub_sq_div` is Chebyshev's inequality for truncations:
  the level set `{l < g}` in `s` has measure at most `∫_s ((g - k)⁺)² / (l - k)²`.
* `ae_le_of_setIntegral_max_sub_sq_eq_zero` gives `g ≤ k` almost everywhere on `s` when the
  squared truncation `((g - k)⁺)²` has zero integral over `s`.
* `integral_sq_le_two_mul_integral_sq_add` and `sqrt_integral_sq_le_of_ae_abs_sub_le`: if `u²` is
  integrable and `|u - g| ≤ W` almost everywhere for a finite measure `ν`, then
  `∫ g² ≤ 2 ∫ u² + 2 W² ν(univ)` and `√∫ g² ≤ √2 √∫ u² + √2 W √(ν univ)`.
* `measure_eq_zero_of_integral_eq_zero_of_ae_pos`: a measure against which an integrable, almost
  everywhere positive function has integral zero is zero.
* `setIntegral_rpow_le_rpow_mul_setIntegral_rpow` interpolates `L^q` between `L^∞` and `Lᵖ`:
  `∫_s w^q ≤ F^{q-p} ∫_t wᵖ` for `0 ≤ F`, `p ≤ q`, `q ≠ 0`, `wᵖ` integrable on `t`, `0 ≤ w`
  almost everywhere on `t` and `w ≤ F` almost everywhere on `s ⊆ t`.
* `setIntegral_le_setIntegral_sq_mul_of_ae_sq_eq_one` compares an integral over a set with a
  weighted integral over a larger set, for a weight with `|ψ| ≤ 1` almost everywhere on the larger
  set whose square is one almost everywhere on the smaller set.
* `integral_max_sub_sq_le_mul_measureReal` bounds the integral of the squared truncation
  `((f - l)⁺)²` of a function `f ≤ M` by `(M - l)²` times the measure of `{l ≤ f}`, which is
  assumed to be finite.
* `exists_mem_sub_div_lt_of_sub_lt_integral`: if `f ≤ M` on a probability space has integral
  within `δ` of `M`, then `f` comes within `δ / μ B` of `M` on every set `B` of positive mass.

## `L¹` convergence

`L¹` convergence is often produced in the Bochner form `∫ ω, ‖f i ω - g ω‖ ∂μ → 0` but consumed
in the seminorm form `eLpNorm (f i - g) 1 μ → 0` (for instance by
`MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`).

* `tendsto_eLpNorm_one_of_tendsto_integral_norm_sub` converts the former into the latter.
* `tendsto_lintegral_enorm_of_tendsto_integral_norm` converts the vanishing of the
  integrals of `‖f j‖` over sets `B j`, for `f j` eventually integrable on `B j`, into that
  of the lower Lebesgue integrals of `‖f j‖ₑ`.

The conversion is `MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm`, whose home is
`Mathlib.MeasureTheory.Integral.Bochner.Basic`, plus continuity of `ENNReal.ofReal` at `0`.

* `tendsto_integral_smul_of_tendsto_lintegral_enorm_sub` turns `L¹(s)` convergence into
  convergence of integrals against an almost everywhere bounded scalar multiplier vanishing
  almost everywhere outside `s`.
* `TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub`: uniform convergence on a set of finite
  measure sends the lower integrals `∫⁻_s ‖f i - g‖ₑ` to `0`, which is `L¹` convergence on that set
  when the differences are almost everywhere strongly measurable.
* `TendstoUniformly.tendsto_integral_smul_of_integrable`: integrals against a fixed integrable
  weight `w` converge along any filter when scalar multipliers, in a space acting boundedly on the
  codomain of `w`, converge uniformly to `f`, with `f • w` integrable and the products `fs i • w`
  eventually almost everywhere strongly measurable.
* `tendsto_integral_smul_of_tendstoUniformlyOn`: integrals against a continuous weight with
  compact support pass to limits of maps, eventually continuous on the support of the weight, that
  converge uniformly on that support.
* `norm_integral_smul_sub_integral_smul_le` bounds the change of such an integral when the weight
  is perturbed uniformly on a set of finite measure.

## Integrals against measures of small mass

* `tendsto_integral_of_tendsto_measureReal_univ`: integrals of functions eventually bounded by a
  common constant on a set `s` against finite measures carried by `s`, with total mass tending
  to zero, tend to zero.
* `tendsto_integral_of_tendsto_measureReal_univ_of_tendstoUniformlyOn`: the same for functions
  converging uniformly on a compact set `K` to a function continuous on `K`, against measures
  carried by `K`.

## Tail lower bounds

A function on the real line whose norm stays above a positive constant on a set of infinite
measure cannot be integrable there.

* `not_integrableOn_Ioi_of_eventually_le_norm` is the half-line form, and
  `not_integrable_of_eventually_le_atTop` is its real-valued Lebesgue-integrability consequence.
* `not_memLp_of_tendsto_norm_atTop` and `not_memLp_of_tendsto_norm_atBot`: a function whose norm
  tends to infinity at one end of the line lies in no `Lᵖ` with `0 < p ≤ ∞`.

## Reflection across the origin

* `integrable_comp_abs` extends integrability on the positive half-line to an even function on the
  whole real line by reflection.

## Kernel averages on the real line

* `integral_kernel_mem_Icc_of_antitoneOn` squeezes the average of a function against a probability
  density supported in `[-ε, 0]` between the function's values at `t + ε` and `t`, given only
  antitonicity on the sampled interval `[t, t + ε]`.

## Almost-everywhere disjoint finite unions

Mathlib's `MeasureTheory.integral_biUnion_finset` splits an integral over a finite union into a
sum, but asks for genuinely measurable and genuinely disjoint pieces. A family of translates of
a fundamental domain need satisfy neither: they overlap on a null set, and
`MeasureTheory.IsFundamentalDomain` records its pieces as `MeasureTheory.NullMeasurableSet`,
pairwise `MeasureTheory.AEDisjoint`, rather than as disjoint measurable sets.

* `integral_biUnion_finset₀` is the almost-everywhere form, in the `₀` convention of
  `MeasureTheory.lintegral_biUnion_finset₀`.

Adapted from the AINTLIB `LeanModularForms` project,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>, commit
`6d87d596a5372d5b122c47b7082d4c3afa9b7c3b`, Apache-2.0 —
`HeckeRIngs/GL2/AdjointTheory/SummandAdjoint.lean`, `setIntegral_biUnion_finset_ae`, where it is
stated for the same purpose. The name here follows the Mathlib lemma it weakens rather than that
source's.
-/

section

open _root_.MeasureTheory Filter

open scoped ENNReal NNReal Function Topology

/-- Integration commutes with a continuous additive map between real Banach spaces. -/
theorem AddMonoidHom.integral_comp_comm {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure X} (T : E →+ F) (hT : Continuous T) {f : X → E} (hf : Integrable f μ) :
    ∫ x, T (f x) ∂μ = T (∫ x, f x ∂μ) := by
  simpa only [AddMonoidHom.coe_toRealLinearMap] using
    (T.toRealLinearMap hT).integral_comp_comm hf

/-- Integration commutes with a continuous additive map between real Banach spaces, for any bundled
homomorphism class: this is `AddMonoidHom.integral_comp_comm` without the coercion to a bare
additive homomorphism and the separate continuity argument. -/
theorem MeasureTheory.integral_comp_comm_of_addMonoidHomClass {G X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [FunLike G E F] [AddMonoidHomClass G E F] [ContinuousMapClass G E F]
    {μ : Measure X} (T : G) {f : X → E} (hf : Integrable f μ) :
    ∫ x, T (f x) ∂μ = T (∫ x, f x ∂μ) :=
  AddMonoidHom.integral_comp_comm (T : E →+ F) (map_continuous T) hf

/-- The integral of `g • f`, for a multiplier bounded by `K` on a set containing the support of
the integrable function `f`, is at most `K ∫ ‖f‖`. -/
theorem MeasureTheory.norm_integral_smul_le_of_support_subset {α 𝕜 E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [NormedSpace ℝ E] [MeasurableSpace α]
    {μ : Measure α} {f : α → E} {g : α → 𝕜} {s : Set α} {K : ℝ} (hf : Integrable f μ)
    (hsupp : Function.support f ⊆ s) (hK : ∀ x ∈ s, ‖g x‖ ≤ K) :
    ‖∫ x, g x • f x ∂μ‖ ≤ K * ∫ x, ‖f x‖ ∂μ := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hf.norm.const_mul K)
    (ae_of_all _ (TauCeti.norm_smul_le_mul_norm_of_support_subset hsupp hK))

namespace Multiset

variable {X E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [NormedAddCommGroup E]

/-- Every function is integrable against the counting measure `∑_{x ∈ s} δₓ` of a multiset. -/
theorem integrable_sum_map_dirac (s : Multiset X) (g : X → E) :
    Integrable g (s.map Measure.dirac).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simpa only [map_cons, sum_cons] using (integrable_dirac eNorm_lt_top).add_measure ih

/-- The integral against the counting measure of a multiset is the sum over the multiset. -/
@[simp]
theorem integral_sum_map_dirac [NormedSpace ℝ E] [CompleteSpace E] (s : Multiset X) (g : X → E) :
    ∫ x, g x ∂(s.map Measure.dirac).sum = (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [map_cons, sum_cons]
    rw [integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_sum_map_dirac s g),
      integral_dirac, ih]

end Multiset

namespace TauCeti

namespace MeasureTheory

/-- The negative exponential of an almost-everywhere nonnegative, almost-everywhere measurable
function is integrable on a finite measure space. -/
theorem integrable_exp_neg_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    Integrable (fun x ↦ Real.exp (-f x)) μ :=
  (integrable_const 1).mono' hf.neg.exp.aestronglyMeasurable <| by
    filter_upwards [hf0] with x hx
    simpa [Real.abs_exp] using hx

/-- The integral of the negative exponential of an almost-everywhere nonnegative function against
a probability measure is at most `1`. No measurability is needed: a non-integrable integrand has
integral `0`. -/
theorem integral_exp_neg_le_one_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf0 : 0 ≤ᵐ[μ] f) :
    ∫ x, Real.exp (-f x) ∂μ ≤ 1 :=
  (integral_mono_of_nonneg (ae_of_all _ fun x ↦ (Real.exp_pos _).le) (integrable_const 1)
    (hf0.mono fun x hx ↦ Real.exp_le_one_iff.2 (neg_nonpos.2 hx))).trans_eq (by simp)

/-- The difference of the integrals of two almost everywhere strongly measurable functions is at
most the integral of the norm of their difference. No integrability is assumed: when `u - v` is
integrable, `u` and `v` are either both integrable or both not, and in the latter case both
integrals vanish. -/
theorem enorm_integral_sub_integral_le_lintegral_enorm_sub {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : α → E}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    ‖∫ x, u x ∂μ - ∫ x, v x ∂μ‖ₑ ≤ ∫⁻ x, ‖u x - v x‖ₑ ∂μ := by
  rcases eq_or_ne (∫⁻ x, ‖u x - v x‖ₑ ∂μ) ∞ with h | h
  · simp [h]
  have huv : Integrable (fun x => u x - v x) μ := ⟨hu.sub hv, lt_top_iff_ne_top.2 h⟩
  by_cases hvi : Integrable v μ
  · rw [← integral_sub ((huv.add hvi).congr (.of_forall fun x => by simp)) hvi]
    exact eNorm_integral_le_lintegral_eNorm _
  · have hui : ¬Integrable u μ := fun hui =>
      hvi ((hui.sub huv).congr (.of_forall fun x => by simp))
    simp [integral_undef hui, integral_undef hvi]

/-- An integral is bounded in norm by any real bound on the `L¹` norm of the integrand. -/
theorem norm_integral_le_of_eLpNorm_one_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {ε : ℝ} (hε : 0 ≤ ε)
    (h : eLpNorm f 1 μ ≤ ENNReal.ofReal ε) : ‖∫ x, f x ∂μ‖ ≤ ε := by
  have h1 := eNorm_integral_le_lintegral_eNorm (μ := μ) f
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hε).1 (h1.trans (lintegral_eNorm_le_eLpNorm_one.trans h))

/-- An even function obtained by composing with absolute value is integrable on the whole real
line whenever the original function is integrable on the positive half-line. -/
theorem integrable_comp_abs {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioi 0)) : Integrable fun x : ℝ => f |x| := by
  have hIoi : IntegrableOn (fun x : ℝ => f |x|) (Set.Ioi 0) :=
    hf.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hIic : IntegrableOn (fun x : ℝ => f |x|) (Set.Iic 0) := by
    have hIoi' : IntegrableOn (fun x : ℝ => f |x|) (Set.Ioi (-(0 : ℝ))) := by
      simpa only [neg_zero] using hIoi
    have hIio : IntegrableOn (fun x : ℝ => f |-x|) (Set.Iio 0) :=
      hIoi'.comp_neg_Iio (μ := volume) (c := 0)
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    simpa only [abs_neg] using hIio
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- A function whose norm is eventually at least a positive constant at `atTop` is not integrable
on any right half-line: it is bounded below in norm on a set of infinite measure. -/
theorem not_integrableOn_Ioi_of_eventually_le_norm {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {ε : ℝ} (hε : 0 < ε) (c : ℝ) (hf : ∀ᶠ x in atTop, ε ≤ ‖f x‖) :
    ¬ IntegrableOn f (Set.Ioi c) := by
  intro hint
  obtain ⟨a, ha⟩ := eventually_atTop.mp hf
  have htail : IntegrableOn f (Set.Ioi (max a c)) :=
    hint.mono_set (Set.Ioi_subset_Ioi (le_max_right a c))
  have hconst : IntegrableOn (fun _ : ℝ => ε) (Set.Ioi (max a c)) volume := by
    refine Integrable.mono' htail.norm (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Real.norm_eq_abs, abs_of_pos hε] using ha x ((le_max_left a c).trans hx.le)
  rw [integrableOn_const_iff] at hconst
  simp [Real.volume_Ioi, hε.ne'] at hconst

/-- A real function that is eventually at least a positive constant at `atTop` is not Lebesgue
integrable. -/
theorem not_integrable_of_eventually_le_atTop {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ᶠ x in atTop, ε ≤ f x) : ¬ Integrable f volume := fun hint =>
  not_integrableOn_Ioi_of_eventually_le_norm hε 0
    (hf.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx.trans (le_abs_self _))
    hint.integrableOn

/-- A function on the real line whose norm tends to infinity at `+∞` lies in no `Lᵖ` with
`0 < p ≤ ∞`: for `p < ∞` the integrand `‖f‖ ^ p` is eventually at least `1`, and for `p = ∞`
the function would be essentially bounded. -/
theorem not_memLp_of_tendsto_norm_atTop {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hf : Tendsto (fun x => ‖f x‖) atTop atTop) :
    ¬ MemLp f p volume := fun hmem => by
  by_cases hp : p = ∞
  · subst hp
    obtain ⟨a, ha⟩ := eventually_atTop.mp (hf.eventually_gt_atTop (lpNorm f ∞ volume))
    have hnull : volume {x | ¬ ‖f x‖ ≤ lpNorm f ∞ volume} = 0 :=
      ae_iff.mp (ae_le_lpNorm_exponent_top hmem)
    have hsub : Set.Ici a ⊆ {x | ¬ ‖f x‖ ≤ lpNorm f ∞ volume} := fun x hx => not_le.mpr (ha x hx)
    have := measure_mono_null hsub hnull
    simp at this
  · exact not_integrableOn_Ioi_of_eventually_le_norm one_pos 0
      ((hf.eventually_ge_atTop 1).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact Real.one_le_rpow hx ENNReal.toReal_nonneg)
      (hmem.integrable_norm_rpow hp0 hp).integrableOn

/-- A function on the real line whose norm tends to infinity at `-∞` lies in no `Lᵖ` with
`0 < p ≤ ∞`. -/
theorem not_memLp_of_tendsto_norm_atBot {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hf : Tendsto (fun x => ‖f x‖) atBot atTop) :
    ¬ MemLp f p volume := fun hmem =>
  not_memLp_of_tendsto_norm_atTop hp0 (hf.comp tendsto_neg_atTop_atBot)
    (hmem.comp_measurePreserving (Measure.measurePreserving_neg volume))

/-- Integrating `‖g + h‖² ≤ 2 ‖g‖² + 2 ‖h‖²` over a set: if `‖g‖²` and `‖h‖²` are integrable on
`s`, then `∫_s ‖g + h‖² ≤ 2 ∫_s ‖g‖² + 2 ∫_s ‖h‖²`. -/
theorem setIntegral_norm_add_sq_le {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [SeminormedAddGroup F] {g h : X → F} {s : Set X}
    (hg : IntegrableOn (fun x => ‖g x‖ ^ 2) s μ) (hh : IntegrableOn (fun x => ‖h x‖ ^ 2) s μ) :
    ∫ x in s, ‖g x + h x‖ ^ 2 ∂μ ≤ 2 * ∫ x in s, ‖g x‖ ^ 2 ∂μ + 2 * ∫ x in s, ‖h x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hg.const_mul 2) (hh.const_mul 2)]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    ((hg.const_mul 2).add (hh.const_mul 2)) (ae_of_all _ fun x => ?_)
  have := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (g x) (h x)) 2).trans add_sq_le
  simpa only [Pi.add_apply, mul_add] using this

/-- **Transferring a square-mean decay estimate.** Let `s ⊆ S`, and suppose that `K` satisfies the
decay estimate `∫_s ‖K - k‖² ≤ D q ∫_S ‖K - c‖²` with `0 ≤ D` and `0 ≤ q ≤ 1`, and that the
constant `b` approximates `f` on `s` at least as well as `k` does. Then `f` inherits the decay of
`K` up to the distance between them:
`∫_s ‖f - b‖² ≤ 4 D q ∫_S ‖f - c‖² + (4 D + 2) ∫_S ‖f - K‖²`.
This is the comparison step of Campanato's method, with `K` a harmonic replacement of `f` and
`b`, `k` the best constants of `f`, `K` on `s`. -/
theorem setIntegral_norm_sub_sq_le_add_of_le {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [SeminormedAddCommGroup F] {f K : X → F} {s S : Set X} {b k c : F} {D q : ℝ}
    (hsS : s ⊆ S) (hD : 0 ≤ D) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hfc : IntegrableOn (fun x => ‖f x - c‖ ^ 2) S μ)
    (hKk : IntegrableOn (fun x => ‖K x - k‖ ^ 2) s μ)
    (hfK : IntegrableOn (fun x => ‖f x - K x‖ ^ 2) S μ)
    (hbest : ∫ x in s, ‖f x - b‖ ^ 2 ∂μ ≤ ∫ x in s, ‖f x - k‖ ^ 2 ∂μ)
    (hdecay : ∫ x in s, ‖K x - k‖ ^ 2 ∂μ ≤ D * q * ∫ x in S, ‖K x - c‖ ^ 2 ∂μ) :
    ∫ x in s, ‖f x - b‖ ^ 2 ∂μ ≤
      4 * D * q * (∫ x in S, ‖f x - c‖ ^ 2 ∂μ) + (4 * D + 2) * ∫ x in S, ‖f x - K x‖ ^ 2 ∂μ := by
  -- On `s`, split `f - k` into `K - k` and `f - K`.
  have h1 : ∫ x in s, ‖f x - k‖ ^ 2 ∂μ ≤
      2 * (∫ x in s, ‖K x - k‖ ^ 2 ∂μ) + 2 * ∫ x in s, ‖f x - K x‖ ^ 2 ∂μ := by
    simpa only [sub_add_sub_cancel'] using setIntegral_norm_add_sq_le hKk (hfK.mono_set hsS)
  -- On `S`, split `K - c` into `f - c` and `K - f`.
  have h2 : ∫ x in S, ‖K x - c‖ ^ 2 ∂μ ≤
      2 * (∫ x in S, ‖f x - c‖ ^ 2 ∂μ) + 2 * ∫ x in S, ‖f x - K x‖ ^ 2 ∂μ := by
    have hKf : IntegrableOn (fun x => ‖K x - f x‖ ^ 2) S μ := by
      simpa only [norm_sub_rev (f _)] using hfK
    simpa only [sub_add_sub_cancel', norm_sub_rev (K _) (f _)] using
      setIntegral_norm_add_sq_le hfc hKf
  have h3 : ∫ x in s, ‖f x - K x‖ ^ 2 ∂μ ≤ ∫ x in S, ‖f x - K x‖ ^ 2 ∂μ :=
    setIntegral_mono_set hfK (ae_of_all _ fun _ => by positivity) hsS.eventuallySubset
  have hE0 : 0 ≤ ∫ x in S, ‖f x - K x‖ ^ 2 ∂μ :=
    setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun _ => by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hD hq0)
  have h5 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hE0 hq1) hD
  linarith

/-- Cauchy--Schwarz for a real-valued set integral over a set of finite measure, in squared form. -/
theorem sq_setIntegral_le_measureReal_mul_setIntegral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω → ℝ) (S : Set Ω) (hS_top : μ S ≠ ⊤)
    (hf_sq : IntegrableOn (fun x => f x ^ 2) S μ) :
    (∫ x in S, f x ∂μ) ^ 2 ≤ μ.real S * ∫ x in S, f x ^ 2 ∂μ := by
  by_cases hf : IntegrableOn f S μ
  swap
  · rw [integral_undef hf]
    simpa using mul_nonneg measureReal_nonneg (integral_nonneg fun x => sq_nonneg (f x))
  by_cases hS : μ S = 0
  · rw [Measure.restrict_eq_zero.mpr hS]
    simp
  · have hS_pos : 0 < μ.real S := ENNReal.toReal_pos hS hS_top
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) :=
      Even.convexOn_pow (by norm_num : Even 2)
    have hjensen := hconv.map_set_average_le (continuous_pow 2).continuousOn isClosed_univ
      hS hS_top (ae_of_all _ fun _ => Set.mem_univ _) hf hf_sq
    simp only [setAverage_eq, smul_eq_mul, mul_pow] at hjensen
    have hkey := mul_le_mul_of_nonneg_left hjensen (sq_nonneg (μ.real S))
    field_simp at hkey
    exact hkey

/-- A weight `ψ` with `|ψ| ≤ 1` almost everywhere on `s` whose square equals one almost everywhere
on a subset `t ⊆ s` bounds the integral over `t` of a function nonnegative almost everywhere on `s`
by its `ψ²`-weighted integral over `s`. Only `ψ ^ 2` enters, so it need only be a.e. strongly
measurable. -/
theorem setIntegral_le_setIntegral_sq_mul_of_ae_sq_eq_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} {f ψ : X → ℝ} (hf : IntegrableOn f s μ)
    (hf0 : 0 ≤ᵐ[μ.restrict s] f) (hψ : AEStronglyMeasurable (fun x => ψ x ^ 2) (μ.restrict s))
    (hψ01 : ∀ᵐ x ∂μ.restrict s, |ψ x| ≤ 1)
    (hψ1 : ∀ᵐ x ∂μ.restrict t, ψ x ^ 2 = 1) (hts : t ⊆ s) :
    ∫ x in t, f x ∂μ ≤ ∫ x in s, ψ x ^ 2 * f x ∂μ := by
  have hint : IntegrableOn (fun x => ψ x ^ 2 * f x) s μ :=
    hf.bdd_mul hψ (c := 1) (by
      filter_upwards [hψ01] with x hx
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hx)
  calc ∫ x in t, f x ∂μ = ∫ x in t, ψ x ^ 2 * f x ∂μ :=
        integral_congr_ae (hψ1.mono fun x hx => by simp [hx])
    _ ≤ ∫ x in s, ψ x ^ 2 * f x ∂μ :=
      setIntegral_mono_set hint
        (hf0.mono fun x hx => mul_nonneg (sq_nonneg _) hx) hts.eventuallySubset

/-- Where `f ≤ M` almost everywhere and the upper level set `{l ≤ f}` has finite measure, the
integral of the squared truncation `((f - l)⁺)²` is at most `(M - l)²` times the measure of
`{l ≤ f}`. In De Giorgi's method this turns a measure estimate for upper level sets into an `L²`
estimate for truncations. No measurability of `f` is needed. -/
theorem integral_max_sub_sq_le_mul_measureReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {l M : ℝ} (hfin : μ {x | l ≤ f x} ≠ ∞) (hM : ∀ᵐ x ∂μ, f x ≤ M) :
    ∫ x, max (f x - l) 0 ^ 2 ∂μ ≤ (M - l) ^ 2 * μ.real {x | l ≤ f x} := by
  have hT : MeasurableSet (toMeasurable μ {x | l ≤ f x}) := measurableSet_toMeasurable _ _
  have hTfin : μ (toMeasurable μ {x | l ≤ f x}) ≠ ∞ := by rwa [measure_toMeasurable]
  have hST : μ.real {x | l ≤ f x} = μ.real (toMeasurable μ {x | l ≤ f x}) := by
    simp only [measureReal_def, measure_toMeasurable]
  rw [hST]
  calc ∫ x, max (f x - l) 0 ^ 2 ∂μ
      ≤ ∫ x, (toMeasurable μ {x | l ≤ f x}).indicator (fun _ => (M - l) ^ 2) x ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
          ((integrable_indicator_iff hT).2 (integrableOn_const hTfin)) ?_
        filter_upwards [hM] with x hx
        by_cases hlx : l ≤ f x
        · rw [Set.indicator_of_mem (subset_toMeasurable μ _ hlx)]
          exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by linarith)) 2
        · rw [max_eq_right (by linarith)]
          simpa using Set.indicator_nonneg (fun _ _ => sq_nonneg (M - l)) x
    _ = (M - l) ^ 2 * μ.real (toMeasurable μ {x | l ≤ f x}) := by
        rw [integral_indicator_const _ hT, smul_eq_mul, mul_comm]

/-- On a probability space, let `f ≤ M` almost everywhere have integral within `δ` of `M`. Then on
every set `B` of positive mass, `f` comes within `δ / μ B` of `M` somewhere. -/
theorem exists_mem_sub_div_lt_of_sub_lt_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {M δ : ℝ} (hf : Integrable f μ)
    (hfM : ∀ᵐ x ∂μ, f x ≤ M) (hδ : M - δ < ∫ x, f x ∂μ) {B : Set Ω}
    (hpB : 0 < μ.real B) : ∃ x ∈ B, M - δ / μ.real B < f x := by
  -- the case of a measurable set
  have key : ∀ {B : Set Ω}, MeasurableSet B → 0 < μ.real B → ∃ x ∈ B, M - δ / μ.real B < f x := by
    intro B hB hpB
    by_contra! hcon
    have hle : ∫ x, f x ∂μ ≤ ∫ x, (M - B.indicator (fun _ ↦ δ / μ.real B) x) ∂μ := by
      refine integral_mono_ae hf ((integrable_const M).sub
        ((integrable_const _).indicator hB)) ?_
      filter_upwards [hfM] with x hx
      by_cases hxB : x ∈ B
      · simpa [hxB, sub_div' hpB.ne'] using hcon x hxB
      · simpa [hxB] using hx
    rw [integral_sub (integrable_const M) ((integrable_const _).indicator hB), integral_const,
      integral_indicator_const _ hB, smul_eq_mul, smul_eq_mul, probReal_univ, one_mul,
      mul_div_cancel₀ _ hpB.ne'] at hle
    linarith
  -- a non-measurable `B` is handled through a measurable subset of `{f ≤ M - δ / μ B}`
  by_contra! hcon
  have hδ0 : 0 ≤ δ := by
    have := integral_mono_ae hf (integrable_const M) hfM
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at this
    linarith
  have hL : NullMeasurableSet {x | f x ≤ M - δ / μ.real B} μ :=
    hf.aemeasurable.nullMeasurable measurableSet_Iic
  obtain ⟨L, hLsub, hLmeas, hLae⟩ := hL.exists_measurable_subset_ae_eq
  have hBL : B ⊆ {x | f x ≤ M - δ / μ.real B} := fun x hx => hcon x hx
  have hLB : μ.real B ≤ μ.real L :=
    (measureReal_mono hBL (measure_ne_top _ _)).trans_eq (measureReal_congr hLae.symm)
  obtain ⟨x, hxL, hx⟩ := key hLmeas (hpB.trans_le hLB)
  have hxf : f x ≤ M - δ / μ.real B := hLsub hxL
  have hdiv : δ / μ.real L ≤ δ / μ.real B := div_le_div_of_nonneg_left hδ0 hpB hLB
  linarith

/-- The positive part of the integral of a real-valued function is at most the integral of its
pointwise positive part. No integrability or pointwise sign assumption on `f` is needed. -/
theorem ofReal_integral_le_lintegral_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hf : Integrable f μ
  · calc
      ENNReal.ofReal (∫ x, f x ∂μ) ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) :=
        ENNReal.ofReal_mono <| integral_mono hf hf.pos_part fun x ↦ le_max_left _ _
      _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hf.pos_part <|
          Filter.Eventually.of_forall fun x ↦ le_max_right (f x) 0
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by simp
  · rw [integral_undef hf]
    simp

/-- For a real-valued function bounded by `C` almost everywhere, the integral of its square
divided by `C` is at most its `L¹` norm. No integrability, measurability or sign assumption is
needed: for `C ≤ 0` the left-hand side vanishes. -/
theorem ofReal_integral_sq_div_le_lintegral_enorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → ℝ} {C : ℝ} (hb : ∀ᵐ x ∂μ, |h x| ≤ C) :
    ENNReal.ofReal ((∫ x, h x ^ 2 ∂μ) / C) ≤ ∫⁻ x, ‖h x‖ₑ ∂μ := by
  rcases le_or_gt C 0 with hC | hC
  · rw [ENNReal.ofReal_of_nonpos
      (div_nonpos_of_nonneg_of_nonpos (integral_nonneg fun x => sq_nonneg _) hC)]
    exact zero_le
  rw [← integral_div]
  refine ofReal_integral_le_lintegral_ofReal.trans (lintegral_mono_ae ?_)
  filter_upwards [hb] with x hx
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hC, ← sq_abs]
  nlinarith [abs_nonneg (h x)]

/-- The integral of the pointwise minimum of two integrable functions is at most the integral of
the first one. -/
theorem integral_min_le_left {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : ∫ x, min (f x) (g x) ∂μ ≤ ∫ x, f x ∂μ :=
  integral_mono (hf.inf hg) hf fun _ ↦ min_le_left _ _

/-- The integral of the first of two integrable functions is at most the integral of their
pointwise maximum. -/
theorem integral_le_integral_max {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : ∫ x, f x ∂μ ≤ ∫ x, max (f x) (g x) ∂μ :=
  integral_mono hf (hf.sup hg) fun _ ↦ le_max_left _ _

/-- `∫ g ≤ ∫ h` when `g ≤ h` almost everywhere, `h` is integrable and `∫ h ≥ 0`, also when `g` is
not integrable, since then `∫ g = 0`. -/
theorem integral_mono_of_integral_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g h : α → ℝ} (hgh : g ≤ᵐ[μ] h) (hh : Integrable h μ)
    (h0 : 0 ≤ ∫ x, h x ∂μ) : ∫ x, g x ∂μ ≤ ∫ x, h x ∂μ := by
  by_cases hg : Integrable g μ
  · exact integral_mono_ae hg hh hgh
  · rwa [integral_undef hg]

/-- A probability density `ρ`, almost everywhere nonnegative with `∫ ρ = 1`, has total extended
mass one: `∫⁻ ofReal (ρ t) dμ = 1`. -/
theorem lintegral_ofReal_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ} (hρ0 : 0 ≤ᵐ[μ] ρ) (hρ1 : ∫ t, ρ t ∂μ = 1) :
    ∫⁻ t, ENNReal.ofReal (ρ t) ∂μ = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hρ1) hρ0, hρ1,
    ENNReal.ofReal_one]

/-- Positive parts of integrals add up under an almost-everywhere bound: for `N` integrable and
`F`, `G` with `0 ≤ F ≤ N` and `F + G ≤ N` almost everywhere, the positive parts of `∫ F` and `∫ G`
sum to at most the positive part of `∫ N`. The function `G` may take negative values, in which
case `∫ G` may be negative and its positive part is `0`. -/
theorem ofReal_integral_add_ofReal_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G N : Ω → ℝ} (hN : Integrable N μ)
    (hF0 : 0 ≤ᵐ[μ] F) (hFN : F ≤ᵐ[μ] N) (hFG : ∀ᵐ x ∂μ, F x + G x ≤ N x) :
    ENNReal.ofReal (∫ x, F x ∂μ) + ENNReal.ofReal (∫ x, G x ∂μ) ≤
      ENNReal.ofReal (∫ x, N x ∂μ) := by
  by_cases hF : Integrable F μ
  · by_cases hG : Integrable G μ
    · rcases le_total 0 (∫ x, G x ∂μ) with hG0 | hG0
      · rw [← ENNReal.ofReal_add (integral_nonneg_of_ae hF0) hG0, ← integral_add hF hG]
        exact ENNReal.ofReal_le_ofReal (integral_mono_ae (hF.add hG) hN hFG)
      · rw [ENNReal.ofReal_of_nonpos hG0, add_zero]
        exact ENNReal.ofReal_le_ofReal (integral_mono_ae hF hN hFN)
    · rw [integral_undef hG]
      simpa using ENNReal.ofReal_le_ofReal (integral_mono_ae hF hN hFN)
  · rw [integral_undef hF, ENNReal.ofReal_zero, zero_add]
    by_cases hG : Integrable G μ
    · refine ENNReal.ofReal_le_ofReal (integral_mono_ae hG hN ?_)
      filter_upwards [hF0, hFG] with x h0 h1 using by simp only [Pi.zero_apply] at h0; linarith
    · rw [integral_undef hG]
      simp

/-- The set integral of `‖f‖²`, read in `ℝ≥0∞`, is the lower integral of `‖f‖ₑ ^ 2`. -/
theorem ofReal_setIntegral_norm_sq_eq {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {f : X → V} {S : Set X}
    (hf : IntegrableOn (fun x => ‖f x‖ ^ 2) S μ) :
    ENNReal.ofReal (∫ x in S, ‖f x‖ ^ 2 ∂μ) = ∫⁻ x in S, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The real value of the extended Lebesgue integral of an almost-everywhere measurable
`ℝ≥0`-valued function equals its Bochner integral. Neither finiteness of the measure nor
integrability is required: when the function is not integrable, both sides vanish. -/
theorem toReal_lintegral_coe_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0} (hf : AEMeasurable f μ) :
    (∫⁻ ω, (f ω : ℝ≥0∞) ∂μ).toReal = ∫ ω, (f ω : ℝ) ∂μ := by
  simpa using (integral_toReal hf.coe_nnreal_ennreal (.of_forall fun _ ↦ ENNReal.coe_lt_top)).symm

/-- **`L¹` convergence in Bochner form is `eLpNorm _ 1` convergence.** If `∫ ‖f i - g‖ → 0` along
`l` and the differences `f i - g` are eventually integrable, then `eLpNorm (f i - g) 1 μ → 0`. -/
theorem tendsto_eLpNorm_one_of_tendsto_integral_norm_sub {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {l : Filter ι} {f : ι → Ω → E} {g : Ω → E}
    (hf : ∀ᶠ i in l, Integrable (f i - g) μ)
    (h : Tendsto (fun i => ∫ ω, ‖f i ω - g ω‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i - g) 1 μ) l (𝓝 0) := by
  refine Tendsto.congr' ?_ (by
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h)
  filter_upwards [hf] with i hi
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  simp only [Function.comp_apply, Pi.sub_apply]

/-- If the integrals of `‖f j‖` over the sets `B j` tend to zero, and `f j` is eventually
integrable on `B j`, then the lower Lebesgue integrals of `‖f j‖ₑ` over `B j` tend to zero. -/
theorem tendsto_lintegral_enorm_of_tendsto_integral_norm {α E ι : Type*} {m : MeasurableSpace α}
    [NormedAddCommGroup E] {μ : Measure α} {l : Filter ι} {f : ι → α → E} {B : ι → Set α}
    (hf : ∀ᶠ j in l, IntegrableOn (f j) (B j) μ)
    (h : Tendsto (fun j ↦ ∫ x in B j, ‖f j x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun j ↦ ∫⁻ x in B j, ‖f j x‖ₑ ∂μ) l (𝓝 0) := by
  refine (ENNReal.tendsto_ofReal h).congr' ?_ |>.trans ?_
  · filter_upwards [hf] with j hj
    exact ofReal_integral_norm_eq_lintegral_eNorm hj
  · rw [ENNReal.ofReal_zero]

/-- Integrals against measures `ν i` carried by a set `s`, whose masses tend to zero, of functions
eventually bounded on `s` by a common constant tend to zero. -/
theorem tendsto_integral_of_tendsto_measureReal_univ {α G ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {L : Filter ι} {s : Set α} {ν : ι → Measure α}
    [∀ i, IsFiniteMeasure (ν i)] (hνs : ∀ i, ν i sᶜ = 0)
    (hν : Tendsto (fun i => (ν i).real Set.univ) L (𝓝 0)) {f : ι → α → G} {C : ℝ}
    (hf : ∀ᶠ i in L, ∀ w ∈ s, ‖f i w‖ ≤ C) :
    Tendsto (fun i => ∫ w, f i w ∂ν i) L (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using hν.const_mul C)
  filter_upwards [hf] with i hi
  have hνae : ∀ᵐ w ∂ν i, w ∈ s := mem_ae_iff.2 (hνs i)
  exact norm_integral_le_of_norm_le_const (hνae.mono hi)

/-- Integrals of functions converging uniformly on a compact set `K` to a function continuous on
`K`, against measures carried by `K` with total mass tending to zero, tend to zero. -/
theorem tendsto_integral_of_tendsto_measureReal_univ_of_tendstoUniformlyOn {E G ι : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : Filter ι} {K : Set E} (hK : IsCompact K)
    {ν : ι → Measure E} [∀ i, IsFiniteMeasure (ν i)]
    (hνK : ∀ i, ν i Kᶜ = 0) (hν : Tendsto (fun i => (ν i).real Set.univ) L (𝓝 0))
    {f : ι → E → G} {g : E → G} (hg : ContinuousOn g K) (hfg : TendstoUniformlyOn f g L K) :
    Tendsto (fun i => ∫ w, f i w ∂ν i) L (𝓝 0) := by
  obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn hg
  refine tendsto_integral_of_tendsto_measureReal_univ (s := K) hνK hν (C := Cg + 1) ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hfg 1 one_pos] with i hi w hw
  have h1 := hi w hw
  rw [dist_comm, dist_eq_norm] at h1
  linarith [norm_le_norm_add_norm_sub' (f i w) (g w), hCg w hw]

/-- If `a i → b` in `L¹(s)`, then the integrals `∫ x, c x • a i x ∂μ` converge to
`∫ x, c x • b x ∂μ` for an almost everywhere bounded scalar multiplier `c` vanishing
almost everywhere outside `s`.
The approximating pairings need only be eventually integrable, and the limiting pairing
needs only to be almost everywhere strongly measurable. -/
theorem tendsto_integral_smul_of_tendsto_lintegral_enorm_sub {α 𝕜 F ι : Type*}
    [MeasurableSpace α] [NormedField 𝕜] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace 𝕜 F] {μ : Measure α} {s : Set α} {l : Filter ι}
    {c : α → 𝕜} {K : ℝ}
    (hK : ∀ᵐ x ∂μ, ‖c x‖ ≤ K) (hcsupp : ∀ᵐ x ∂μ, x ∉ s → c x = 0)
    {a : ι → α → F} {b : α → F} (ha : ∀ᶠ i in l, Integrable (fun x => c x • a i x) μ)
    (hb : AEStronglyMeasurable (fun x => c x • b x) μ)
    (hab : Tendsto (fun i => ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, c x • a i x ∂μ) l (𝓝 (∫ x, c x • b x ∂μ)) := by
  refine tendsto_integral_of_L1 (fun x => c x • b x) hb ha ?_
  have hlim : Tendsto (fun i => ENNReal.ofReal K * ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ) l
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) hab
      (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun i => ?_
  calc ∫⁻ x, ‖c x • a i x - c x • b x‖ₑ ∂μ
      ≤ ∫⁻ x, s.indicator (fun x => ENNReal.ofReal K * ‖a i x - b x‖ₑ) x ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hK, hcsupp] with x hxK hxsupp
        rw [← smul_sub]
        by_cases hxs : x ∈ s
        · rw [Set.indicator_of_mem hxs, eNorm_smul]
          gcongr
          simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hxK
        · simp [Set.indicator_of_notMem hxs, hxsupp hxs]
    _ ≤ ∫⁻ x in s, ENNReal.ofReal K * ‖a i x - b x‖ₑ ∂μ :=
        lintegral_indicator_le _ _
    _ = ENNReal.ofReal K * ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Uniform convergence on a set of finite measure sends the lower integrals of the differences
to `0`.** If `f i → g` uniformly on a set `s` with `μ s ≠ ∞`, then
`∫⁻ x in s, ‖f i x - g x‖ₑ ∂μ → 0`. This is `L¹` convergence on `s` when the differences
`f i - g` are almost everywhere strongly measurable; neither the set nor the functions need be
measurable. -/
theorem _root_.TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub {α E ι : Type*}
    [MeasurableSpace α] [SeminormedAddCommGroup E] {μ : Measure α} {s : Set α} {l : Filter ι}
    {f : ι → α → E} {g : α → E} (h : TendstoUniformlyOn f g l s) (hμs : μ s ≠ ∞) :
    Tendsto (fun i => ∫⁻ x in s, ‖f i x - g x‖ₑ ∂μ) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt hμs hε.ne'
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h η (by exact_mod_cast hη)] with i hi
  calc ∫⁻ x in s, ‖f i x - g x‖ₑ ∂μ ≤ ∫⁻ _ in s, (η : ℝ≥0∞) ∂μ := by
        refine setLIntegral_mono measurable_const fun x hx => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm'] using (hi x hx).le)
    _ = η * μ s := setLIntegral_const _ _
    _ ≤ ε := hηε.le

/-- **Integrals against a compactly supported weight pass to uniform limits.** Let `a` be a
continuous weight with compact support. If maps `f i`, eventually continuous on the support of `a`,
converge to a map `g` uniformly on the support of `a`, then
`∫ x, a x • f i x ∂μ → ∫ x, a x • g x ∂μ`. -/
theorem tendsto_integral_smul_of_tendstoUniformlyOn {X F ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {l : Filter ι}
    {f : ι → X → F} {g : X → F} {a : X → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hf : ∀ᶠ i in l, ContinuousOn (f i) (tsupport a))
    (hlim : TendstoUniformlyOn f g l (tsupport a)) :
    Tendsto (fun i ↦ ∫ x, a x • f i x ∂μ) l (𝓝 (∫ x, a x • g x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hint : ∀ {h : X → F}, ContinuousOn h (tsupport a) → Integrable (fun x ↦ a x • h x) μ := by
    intro h hh
    exact (hh.integrableOn_compact' hac (isClosed_tsupport a).measurableSet
      ).locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport ha hac subset_rfl
  obtain ⟨B, hB⟩ := ha.bounded_above_of_compact_support hac
  exact tendsto_integral_smul_of_tendsto_lintegral_enorm_sub
    (Eventually.of_forall hB) (Eventually.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport hx)
    (hf.mono fun i hi ↦ hint hi) (hint (hlim.continuousOn hf.frequently)).aestronglyMeasurable
    (hlim.tendsto_setLIntegral_enorm_sub hac.measure_lt_top.ne)

/-- If functions `fᵢ` with values in a space `𝕜` acting boundedly on the codomain `G` of `w`
converge uniformly to `f` along any filter, then `∫ fᵢ w → ∫ f w` for every integrable `w` such
that `f w` is integrable and `fun x => fᵢ x • w x` is eventually almost everywhere strongly
measurable along the filter. -/
theorem _root_.TendstoUniformly.tendsto_integral_smul_of_integrable {α ι 𝕜 G : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [PseudoMetricSpace 𝕜] [Zero 𝕜] [SMul 𝕜 G] [IsBoundedSMul 𝕜 G] {l : Filter ι}
    {fs : ι → α → 𝕜} {f : α → 𝕜} {w : α → G} (hu : TendstoUniformly fs f l)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun x => fs i x • w x) μ) (hw : Integrable w μ)
    (hfw : Integrable (fun x => f x • w x) μ) :
    Tendsto (fun i => ∫ x, fs i x • w x ∂μ) l (𝓝 (∫ x, f x • w x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set I : ℝ := ∫ x, ‖w x‖ ∂μ
  have hδ0 : 0 < ε / (I + 1) := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.1 hu (ε / (I + 1)) hδ0, hmeas] with i hi hmi
  have hbound : ∀ x, ‖f x • w x - fs i x • w x‖ ≤ ε / (I + 1) * ‖w x‖ := fun x => by
    rw [← dist_eq_norm]
    have h := dist_pair_smul (f x) (fs i x) (w x)
    rw [dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hi x).le (norm_nonneg _))
  have hint : Integrable (fun x => fs i x • w x) μ :=
    integrable_of_norm_sub_le hmi hfw (hw.norm.const_mul _) (Eventually.of_forall hbound)
  rw [dist_eq_norm, ← integral_sub hint hfw]
  calc ‖∫ x, (fs i x • w x - f x • w x) ∂μ‖
      ≤ ∫ x, ε / (I + 1) * ‖w x‖ ∂μ :=
        norm_integral_le_of_norm_le (hw.norm.const_mul _) (Eventually.of_forall fun x => by
          rw [norm_sub_rev]
          exact hbound x)
    _ = ε / (I + 1) * I := integral_const_mul _ _
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- **Perturbing the weight of an integral.** Replacing the weight `a` by `b`, where the two agree
off a set `K` of finite measure, `|b - a| ≤ η` on `K`, and `h` is bounded by `B` on `K`, changes
the integral against `h` by at most `η B μ(K)`. All pointwise hypotheses hold almost everywhere. -/
theorem norm_integral_smul_sub_integral_smul_le {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {K : Set X} (hK : μ K < ∞)
    {a b : X → ℝ} {h : X → F} {η B : ℝ} (ha : Integrable (fun x ↦ a x • h x) μ)
    (hb : Integrable (fun x ↦ b x • h x) μ) (habK : ∀ᵐ x ∂μ, x ∉ K → a x = b x)
    (hab : ∀ᵐ x ∂μ, x ∈ K → |b x - a x| ≤ η) (hB : ∀ᵐ x ∂μ, x ∈ K → ‖h x‖ ≤ B) :
    ‖∫ x, a x • h x ∂μ - ∫ x, b x • h x ∂μ‖ ≤ η * B * μ.real K := by
  rw [← integral_sub ha hb, ← setIntegral_eq_integral_of_ae_compl_eq_zero
    (habK.mono fun x hx hxK ↦ by simp [hx hxK])]
  refine norm_setIntegral_le_of_norm_le_const_ae' hK ?_
  filter_upwards [hab, hB] with x hx hxB hxK
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul (hx hxK) (hxB hxK) (norm_nonneg _) ((abs_nonneg _).trans (hx hxK))

/-- **Averaging against a kernel supported in `[-ε, 0]` samples only `[t, t + ε]`.** If `ψ` is a
nonnegative probability density with respect to `μ` vanishing outside `[-ε, 0]`, and `F` is antitone
on `[t, t + ε]`, then the average `∫ s, ψ s * F (t - s) ∂μ` lies between `F (t + ε)` and `F t`.

Use this to bound a mollification of a monotone function by two of its values. No separate
integrability hypotheses or sign assumption on `ε` are needed. -/
theorem integral_kernel_mem_Icc_of_antitoneOn {μ : Measure ℝ} {ψ F : ℝ → ℝ} {ε t : ℝ}
    (hFanti : AntitoneOn F (Set.Icc t (t + ε))) (hψ0 : ∀ s, 0 ≤ ψ s)
    (hψint : ∫ s, ψ s ∂μ = 1)
    (hsupp : ∀ s : ℝ, ψ s ≠ 0 → s ∈ Set.Icc (-ε) 0) :
    (∫ s, ψ s * F (t - s) ∂μ) ∈ Set.Icc (F (t + ε)) (F t) := by
  have hψi : Integrable ψ μ := integrable_of_integral_eq_one hψint
  have hε : 0 ≤ ε := by
    obtain ⟨s, hs⟩ := exists_ne_zero_of_integral_ne_zero (hψint ▸ one_ne_zero)
    have := hsupp s hs
    linarith [this.1, this.2]
  have hmass : ∀ c : ℝ, ∫ s, ψ s * c ∂μ = c := by
    intro c
    rw [integral_mul_const, hψint, one_mul]
  have hsample : ∀ s : ℝ, -ε ≤ s → s ≤ 0 → t - s ∈ Set.Icc t (t + ε) := fun s h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hlo : t ∈ Set.Icc t (t + ε) := ⟨le_rfl, by linarith⟩
  have hhi : t + ε ∈ Set.Icc t (t + ε) := ⟨by linarith, le_rfl⟩
  have hbounds (s : ℝ) : ψ s * F (t + ε) ≤ ψ s * F (t - s) ∧
      ψ s * F (t - s) ≤ ψ s * F t := by
    by_cases hs : ψ s = 0
    · simp [hs]
    obtain ⟨hs1, hs2⟩ := hsupp s hs
    exact ⟨mul_le_mul_of_nonneg_left
      (hFanti (hsample s hs1 hs2) hhi (by linarith)) (hψ0 s),
      mul_le_mul_of_nonneg_left (hFanti hlo (hsample s hs1 hs2) (by linarith)) (hψ0 s)⟩
  -- Monotonicity gives measurability on the sampled interval. Cutting off outside it
  -- does not change the weighted integrand, which lies between two integrable functions.
  have hmono : MonotoneOn (fun s => F (t - s)) (Set.Icc (-ε) 0) := by
    intro x hx y hy hxy
    exact hFanti (hsample y hy.1 hy.2) (hsample x hx.1 hx.2) (by linarith)
  have hmeas :=
    (aemeasurable_restrict_of_monotoneOn (μ := μ) measurableSet_Icc hmono).aestronglyMeasurable
  have hprod : AEStronglyMeasurable (fun s => ψ s * F (t - s)) μ := by
    refine (hψi.aestronglyMeasurable.mul
      ((aestronglyMeasurable_indicator_iff measurableSet_Icc).2 hmeas)).congr
        (ae_of_all μ fun s => ?_)
    by_cases hs : ψ s = 0
    · simp [hs]
    · simp only [Pi.mul_apply, Set.indicator_of_mem (hsupp s hs)]
  have hintF := integrable_of_le_of_le hprod (ae_of_all μ fun s => (hbounds s).1)
    (ae_of_all μ fun s => (hbounds s).2) (hψi.mul_const _) (hψi.mul_const _)
  constructor
  · rw [← hmass (F (t + ε))]
    exact integral_mono (hψi.mul_const _) hintF fun s => (hbounds s).1
  · rw [← hmass (F t)]
    exact integral_mono hintF (hψi.mul_const _) fun s => (hbounds s).2

/-- **A Bochner integral over a finite almost-everywhere disjoint union splits as a sum.**

The almost-everywhere counterpart of `MeasureTheory.integral_biUnion_finset`, which asks for
genuinely measurable and genuinely disjoint pieces: here the pieces need only be
`MeasureTheory.NullMeasurableSet` and pairwise `MeasureTheory.AEDisjoint`, which is what
`MeasureTheory.IsFundamentalDomain` supplies for a family of translates of a fundamental domain.

Integrability is asked for once, on the union, rather than on each piece. The two are equivalent
— `MeasureTheory.integrableOn_finset_iUnion` — and the union is the form
`MeasureTheory.integral_iUnion_ae` consumes. -/
theorem integral_biUnion_finset₀ {X E ι : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} {f : X → E} (s : Finset ι) {t : ι → Set X}
    (hd : Set.Pairwise (↑s) (AEDisjoint μ on t)) (hm : ∀ i ∈ s, NullMeasurableSet (t i) μ)
    (hf : IntegrableOn f (⋃ i ∈ s, t i) μ) :
    ∫ x in ⋃ i ∈ s, t i, f x ∂μ = ∑ i ∈ s, ∫ x in t i, f x ∂μ := by
  have hcoe : (⋃ i ∈ s, t i) = ⋃ i : (↑s : Set ι), t (i : ι) := by
    simp only [← Finset.mem_coe, Set.biUnion_eq_iUnion]
  rw [hcoe] at hf ⊢
  rw [integral_iUnion_ae (s := fun i : (↑s : Set ι) ↦ t (i : ι))
    (fun i ↦ hm (i : ι) i.2) (hd.subtype _ _) hf]
  exact Finset.tsum_subtype' s fun i ↦ ∫ x in t i, f x ∂μ

open Polynomial in
/-- A measure against which the integrable function `|p|²` has integral zero is carried by the
roots of the nonzero polynomial `p`. -/
theorem measure_compl_roots_eq_zero_of_integral_norm_eval_sq_eq_zero {R : Type*}
    [NormedCommRing R] [IsDomain R] [DecidableEq R] [MeasurableSpace R] {ρ : Measure R} {p : R[X]}
    (hp : p ≠ 0)
    (hint : Integrable (fun w ↦ ‖p.eval w‖ ^ 2) ρ) (h : ∫ w, ‖p.eval w‖ ^ 2 ∂ρ = 0) :
    ρ (↑p.roots.toFinset)ᶜ = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg (fun w ↦ by positivity) hint).1 h
  refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.1 hae)
  have hw' : p.eval w ≠ 0 := fun h0 ↦ hw (by simp [mem_roots hp, h0])
  simpa using hw'

open Polynomial in
/-- The root counting measure of a polynomial `p` gives integral zero to `|p|²`. -/
theorem _root_.Polynomial.integral_norm_eval_sq_sum_roots_eq_zero {𝕜 : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [MeasurableSingletonClass 𝕜] (p : 𝕜[X]) :
    ∫ w, ‖p.eval w‖ ^ 2 ∂(p.roots.map Measure.dirac).sum = 0 := by
  rw [Multiset.integral_sum_map_dirac]
  refine Multiset.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
  simp [(mem_roots'.1 hr).2.eq_zero]

/-- **Chebyshev's inequality for truncations.** For `k < l`, the level set `{l < g}` in a
set `s` has measure at most `∫_s ((g - k)⁺)² / (l - k)²`, when `((g - k)⁺)²` is
integrable on `s`. -/
theorem measureReal_inter_lt_le_setIntegral_max_sub_sq_div {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {g : X → ℝ} {s : Set X}
    {k l : ℝ} (hkl : k < l) (hint : IntegrableOn (fun x => max (g x - k) 0 ^ 2) s ν) :
    ν.real (s ∩ {x | l < g x}) ≤ (∫ x in s, max (g x - k) 0 ^ 2 ∂ν) / (l - k) ^ 2 := by
  have hlk : 0 < (l - k) ^ 2 := by nlinarith
  rw [le_div_iff₀ hlk, mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => by positivity) hint ((l - k) ^ 2))
  have hfin : (ν.restrict s) {x | (l - k) ^ 2 ≤ max (g x - k) 0 ^ 2} ≠ ∞ := by
    exact (hint.measure_ge_lt_top hlk).ne
  simp only [measureReal_def]
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin
    ((measure_mono fun x hx => ?_).trans (Measure.le_restrict_apply s _))) hlk.le
  obtain ⟨hxs, hx⟩ := hx
  refine ⟨?_, hxs⟩
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rw [max_eq_left (by linarith)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- If the squared truncation `((g - k)⁺)²` is integrable on `s` with integral zero, then `g ≤ k`
almost everywhere on `s`. -/
theorem ae_le_of_setIntegral_max_sub_sq_eq_zero {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {g : X → ℝ} {s : Set X} {k : ℝ} (hint : IntegrableOn (fun x => max (g x - k) 0 ^ 2) s ν)
    (hzero : ∫ x in s, max (g x - k) 0 ^ 2 ∂ν = 0) : ∀ᵐ x ∂ν.restrict s, g x ≤ k := by
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => by positivity) hint).1 hzero
  filter_upwards [hae] with x hx
  have hmax : max (g x - k) 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 hx
  linarith [le_max_left (g x - k) 0]

/-- **Interpolation of `L^q` between `L^∞` and `Lᵖ`.** If `0 ≤ F`, `w ≥ 0` almost everywhere on
`t`, `w ≤ F` almost everywhere on `s ⊆ t`, `wᵖ` is integrable on `t`, `p ≤ q` and `q ≠ 0`, then
`∫_s w^q ≤ F^{q-p} ∫_t wᵖ`. -/
theorem setIntegral_rpow_le_rpow_mul_setIntegral_rpow {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {w : X → ℝ} {s t : Set X} {F p q : ℝ} (hF : 0 ≤ F) (hst : s ⊆ t)
    (hpq : p ≤ q) (hq : q ≠ 0) (hw0 : ∀ᵐ x ∂ν.restrict t, 0 ≤ w x)
    (hintp : IntegrableOn (fun x => w x ^ p) t ν) (hwF : ∀ᵐ x ∂ν.restrict s, w x ≤ F) :
    ∫ x in s, w x ^ q ∂ν ≤ F ^ (q - p) * ∫ x in t, w x ^ p ∂ν := by
  have hw0s : ∀ᵐ x ∂ν.restrict s, 0 ≤ w x := ae_restrict_of_ae_restrict_of_subset hst hw0
  calc ∫ x in s, w x ^ q ∂ν
      ≤ ∫ x in s, F ^ (q - p) * w x ^ p ∂ν := by
        refine integral_mono_of_nonneg (hw0s.mono fun x hx => Real.rpow_nonneg hx q)
          ((hintp.mono_set hst).const_mul _) ?_
        filter_upwards [hw0s, hwF] with x h0 hx
        have hqp : w x ^ q = w x ^ (q - p) * w x ^ p := by
          rw [← Real.rpow_add' h0 (by simpa using hq), sub_add_cancel]
        rw [hqp]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow h0 hx (by linarith : (0 : ℝ) ≤ q - p))
          (Real.rpow_nonneg h0 p)
    _ = F ^ (q - p) * ∫ x in s, w x ^ p ∂ν := integral_const_mul _ _
    _ ≤ F ^ (q - p) * ∫ x in t, w x ^ p ∂ν := by
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hintp
          (hw0.mono fun x hx => Real.rpow_nonneg hx p) hst.eventuallySubset)
          (Real.rpow_nonneg hF _)

/-- A measure against which an integrable, almost everywhere positive function has integral zero
is zero. -/
theorem measure_eq_zero_of_integral_eq_zero_of_ae_pos {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {g : α → ℝ} (hg : ∀ᵐ x ∂ν, 0 < g x) (hgi : Integrable g ν)
    (h0 : ∫ x, g x ∂ν = 0) : ν = 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg_ae (hg.mono fun x hx => hx.le) hgi).1 h0
  rw [← ae_eq_bot]
  exact Filter.eventually_false_iff_eq_bot.1 ((h1.and hg).mono fun x hx => hx.2.ne' hx.1)

/-- A mean zero random variable with values in `[a, b]` on a nonzero measure space has
`a ≤ 0 ≤ b`. -/
theorem nonpos_nonneg_of_mem_Icc_of_integral_eq_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [NeZero μ] {X : Ω → ℝ}
    {a b : ℝ} (hX : Integrable X μ) (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b)
    (hmean : ∫ ω, X ω ∂μ = 0) : a ≤ 0 ∧ 0 ≤ b := by
  constructor
  · by_contra! ha
    exact NeZero.ne μ (measure_eq_zero_of_integral_eq_zero_of_ae_pos
      (hbound.mono fun ω h => ha.trans_le h.1) hX hmean)
  · by_contra! hb
    exact NeZero.ne μ (measure_eq_zero_of_integral_eq_zero_of_ae_pos
      (g := fun ω => -X ω) (hbound.mono fun ω h => by linarith [h.2]) hX.neg
      (by rw [integral_neg, hmean, neg_zero]))

/-- If `|u - g| ≤ W` almost everywhere for a finite measure `ν`, then
`∫ g² ≤ 2 ∫ u² + 2 W² ν(univ)`, since `g² ≤ 2 u² + 2 (u - g)²`. -/
theorem integral_sq_le_two_mul_integral_sq_add {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {u g : α → ℝ} {W : ℝ} (hu : Integrable (fun x => u x ^ 2) ν)
    (h : ∀ᵐ x ∂ν, |u x - g x| ≤ W) :
    ∫ x, g x ^ 2 ∂ν ≤ 2 * ∫ x, u x ^ 2 ∂ν + 2 * W ^ 2 * ν.real Set.univ := by
  have hrhs : ∫ x, (2 * u x ^ 2 + 2 * W ^ 2) ∂ν =
      2 * ∫ x, u x ^ 2 ∂ν + 2 * W ^ 2 * ν.real Set.univ := by
    rw [integral_add (hu.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
      smul_eq_mul]
    ring
  rw [← hrhs]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((hu.const_mul 2).add (integrable_const _)) ?_
  filter_upwards [h] with x hx
  have habs : |u x - g x| ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at habs
  nlinarith [sq_nonneg (u x + (u x - g x))]

/-- If `|u - g| ≤ W` almost everywhere for a finite measure `ν`, then
`√∫ g² ≤ √2 √∫ u² + √2 W √(ν univ)`. -/
theorem sqrt_integral_sq_le_of_ae_abs_sub_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {u g : α → ℝ} {W : ℝ}
    (hu : Integrable (fun x => u x ^ 2) ν) (h : ∀ᵐ x ∂ν, |u x - g x| ≤ W) :
    √(∫ x, g x ^ 2 ∂ν) ≤ √2 * √(∫ x, u x ^ 2 ∂ν) + √2 * W * √(ν.real Set.univ) := by
  rcases lt_or_ge W 0 with hW | hW
  · -- the hypothesis forces `ν = 0`
    have hν : ν = 0 := by
      rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
      filter_upwards [h] with x hx using by linarith [abs_nonneg (u x - g x)]
    subst hν
    simp
  calc √(∫ x, g x ^ 2 ∂ν)
      ≤ √(2 * ∫ x, u x ^ 2 ∂ν + 2 * W ^ 2 * ν.real Set.univ) :=
        Real.sqrt_le_sqrt (integral_sq_le_two_mul_integral_sq_add hu h)
    _ ≤ √(2 * ∫ x, u x ^ 2 ∂ν) + √(2 * W ^ 2 * ν.real Set.univ) :=
        Real.sqrt_add_le_add_sqrt _ _
    _ = _ := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
          Real.sqrt_sq hW]

end MeasureTheory

end TauCeti

end
end


/- Source TauCeti.Analysis.Convex.Continuous, input SHA256 19265f8d3d61c89744d4b472073165ba9d900ff5e3c251591070b103e46c4cda -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/




/-!
# Continuity of monotone convex functions on a half-line

A function `Φ : ℝ → ℝ` that is convex and monotone on `[a, ∞)` is continuous there, including at
the endpoint `a` (`ConvexOn.continuousOn_Ici_of_monotoneOn`). Convexity alone gives continuity on
`(a, ∞)`; monotonicity squeezes `Φ` at `a` between `Φ a` and the chord from `a` to `a + 1`.
-/

section

open Set Filter

open scoped Topology

namespace ConvexOn

/-- A monotone function that is convex on `[a, ∞)` is continuous there, including at `a`. -/
theorem continuousOn_Ici_of_monotoneOn {a : ℝ} {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Ici a) Φ)
    (hΦm : MonotoneOn Φ (Ici a)) : ContinuousOn Φ (Ici a) := by
  refine hΦ.continuousOn_Ici ?_
  have hub : Tendsto (fun t : ℝ ↦ Φ a + (t - a) * (Φ (a + 1) - Φ a)) (𝓝[Ici a] a)
      (𝓝 (Φ a)) := by
    have hc : Continuous fun t : ℝ ↦ Φ a + (t - a) * (Φ (a + 1) - Φ a) := by fun_prop
    simpa using (hc.tendsto a).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hΦm (mem_Ici.2 le_rfl) ht ht
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one a))] with t ht ht1
    have h := hΦ.2 (mem_Ici.2 le_rfl) (mem_Ici.2 (lt_add_one a).le)
      (sub_nonneg.2 (sub_le_iff_le_add'.2 (mem_Iic.1 ht1))) (sub_nonneg.2 (mem_Ici.1 ht))
      (by ring)
    have hpt : (1 - (t - a)) • a + (t - a) • (a + 1) = t := by
      simp only [smul_eq_mul]
      ring
    rw [hpt] at h
    simp only [smul_eq_mul] at h
    linarith

end ConvexOn

end
end


/- Source TauCeti.MeasureTheory.Integral.Average, input SHA256 58e874db4648c6927ad8bd58d88889e23f6c78431f17ea346496070cf32c3e7c -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/












/-!
# Norms of averages

The extended norm of the average of a function is at most the average of its extended norm, and
consequently the measure of a set times the norm of the average over it is at most the integral of
the norm over it. These are the estimates used to bound a function that has been replaced by its
averages on the pieces of a partition, as in the Calderón–Zygmund decomposition.

Both hold without any integrability or finiteness assumption: when the average is not defined it
is `0` by convention.

Measuring the mean oscillation of a function about its own average rather than about a constant
`c` costs at most a factor `2`: `⨍_s ‖f - f_s‖ ≤ 2 ⨍_s ‖f - c‖`. So a bound on the oscillation
about any convenient constant gives one about the average, the form used by the John–Nirenberg
inequality.

The average of a function over a set `s` is also controlled by its average over a larger set
`t ⊇ s`, at the cost of the ratio `μ t / μ s` of their measures; together with the factor-`2`
bound above this compares mean oscillations on nested sets, as in the theory of functions of
bounded mean oscillation. In square mean the comparison with a constant reads
`∫_s ‖f - f_s‖² ≤ 4 ∫_s ‖f - c‖²` on a set of finite measure; in an inner product space the
factor `4` drops to `1`, by the orthogonal splitting
`∫_s ‖f - c‖² = ∫_s ‖f - f_s‖² + μ s ‖f_s - c‖²`. Consequently, on nested sets `s ⊆ t`, the square
mean oscillation of `f` inherits any decay from `t` to `s` of the square mean oscillation of a
comparison function `H`, up to the distance `∫_t ‖f - H‖²`; this is the comparison step of
Campanato's method.
For a function with values in the Euclidean product `ℝ × E`, the same splitting in the first
coordinate shows that among the constants `(c, 0)` the best one is the first coordinate of the
average.

Averages are unchanged when the measure is multiplied by a positive finite scalar. They are also
unchanged by a change of variables that rescales the measure by a constant factor,
such as an affine homothety of a finite-dimensional space with its Haar measure: if a measurable
equivalence `e` pushes `μ` forward to `a • ν` with `0 < a < ∞`, then the average of `f ∘ e` over
`e ⁻¹' s` with respect to `μ` is the average of `f` over `s` with respect to `ν`.

Along an increasing sequence of sets `V n` covering a set `s` of finite measure, the measures of
the pieces `s ∩ V n` converge to that of `s`, and so do the averages of an integrable function, as
used when an inequality proved on each set of an exhaustion is passed to the whole domain.

Since some point of a set lies at or above the average, a set of measure below `δ / c`, with
`c > 0`, over which a real function has integral at least `δ` contains a point where the function
exceeds `c`. No integrability assumption is needed, since otherwise the integral is `0`.

Hölder's inequality also bounds the average by the `Lᵖ` seminorm on the set, with the
normalizing factor `μ s ^ (-1/p)`, and bounds its `q`-th power by `(μ s)⁻¹ ∫⁻_s ‖f‖ₑ ^ q`.
These estimates hold for arbitrary sets, including zero or infinite measure, with only the
exponent restrictions `1 ≤ p < ∞` or `1 ≤ q`.

Jensen's inequality also holds for a function that is convex and monotone on a half-line `[a, ∞)`
applied to an integrable function that is almost everywhere at least `a`.

## Main results

* `ConvexOn.map_average_le_of_monotoneOn_Ici`: for `g` almost everywhere at least `a` over a
  finite nonzero measure, `Φ (⨍ g) ≤ ⨍ Φ ∘ g` when `Φ` is convex and monotone on `[a, ∞)` and
  `g`, `Φ ∘ g` are integrable; it rests on `ConvexOn.continuousOn_Ici_of_monotoneOn`.

* `TauCeti.enorm_setAverage_rpow_le`, `TauCeti.enorm_setAverage_le`: Hölder's bounds on an
  average over an arbitrary set, in `∫⁻` and `Lᵖ` form.
* `TauCeti.enorm_setAverage_le_setLAverage`: the extended norm of an average over a set is at most
  the average of the extended norm over the set.
* `TauCeti.measure_mul_enorm_setAverage_le`: the measure of a set times the extended norm of the
  average over it is at most the integral of the extended norm over it.
* `TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm`: the mean of the extended norm of an
  integrable function over a set is the `ENNReal.ofReal` of the mean of its norm.
* `TauCeti.ofReal_setAverage_norm_rpow`: the same for the power `‖h‖ ^ k`, `k ≥ 0`.
* `TauCeti.setLAverage_enorm_sub_setAverage_le`: the mean oscillation of `f` about its
  average is at most twice its mean oscillation about any constant.
* `TauCeti.eLpNorm_sub_setAverage_le`: the same factor-`2` comparison for the `Lᵖ` deviation on a
  set of finite measure, `1 ≤ p < ∞`.
* `ContinuousLinearMap.average_apply`: an average of continuous linear maps, applied to a vector,
  is the average of the applications.
* `TauCeti.setLAverage_enorm_sub_const_eq_top`, `TauCeti.setLAverage_enorm_add_const_sub` and
  `TauCeti.setLAverage_enorm_add_sub_le`: the mean oscillation is infinite off integrability on a
  set of finite measure, ignores constants and is subadditive.
* `TauCeti.setLAverage_enorm_sub_setAverage_congr_ae`,
  `TauCeti.setLAverage_enorm_const_smul_sub_setAverage`: the mean oscillation depends only on the
  a.e. class of `f` and is homogeneous.
* `TauCeti.ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero`: on a set of
  finite measure, a function with zero mean oscillation is a.e. equal to its average there.
* `TauCeti.norm_setAverage_sub_le_of_subset`: the average over a subset `s ⊆ t`
  differs from a constant `c` by at most `μ t / μ s` times the average of `‖f - c‖` over `t`.
* `TauCeti.setLAverage_le_div_mul_setLAverage_of_subset`: the average of a nonnegative function
  over a subset `s ⊆ t` is at most `μ t / μ s` times its average over `t`.
* `TauCeti.enorm_setAverage_sub_le_of_subset`: the extended-norm form of
  `TauCeti.norm_setAverage_sub_le_of_subset`.
* `TauCeti.enorm_setAverage_sub_le_setLAverage`: on a set of finite positive measure, the average
  differs from a constant `c` by at most the average of `‖f - c‖ₑ`, with no integrability
  assumption.
* `TauCeti.setLAverage_enorm_sub_setAverage_le_setLAverage_setLAverage`,
  `TauCeti.setLAverage_setLAverage_enorm_sub_le`: the mean oscillation of `f` on `s` and the
  average of `‖f x - f y‖ₑ` over pairs of points of `s` agree up to a factor `2`.
* `TauCeti.setIntegral_norm_sub_setAverage_sq_le`: the square mean oscillation of `f` about its
  average is at most four times its square mean oscillation about any constant.
* `TauCeti.setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add` and
  `TauCeti.setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq`: in an inner product
  space the square mean oscillation about a constant splits orthogonally, so the average is the
  best constant, with no loss.
* `TauCeti.setIntegral_norm_sub_setAverage_sq_le_add_of_subset`: the decay of the square mean
  oscillation from `t` to `s ⊆ t` passes from a comparison function `H` to `f`.
* `TauCeti.setIntegral_norm_sub_toLp_fst_setAverage_sq_le`: for a function with values in the
  Euclidean product `ℝ × E`, the best constant of the form `(c, 0)`.
* `TauCeti.sq_setAverage_norm_le_setAverage_norm_sq`: Jensen's inequality
  `(⨍_s ‖g‖)² ≤ ⨍_s ‖g‖²`, bounding the mean oscillation by the square mean oscillation.
* `TauCeti.laverage_const_mul`: a finite constant factor comes out of the lower average.
* `TauCeti.laverage_rpow_enorm_rpow_inv_eq`: `(⨍ ‖f‖ ^ p) ^ (1/p)` is the `Lᵖ` seminorm divided by
  the `p`-th root of the total mass.
* `TauCeti.setLAverage_enorm_sq_le_of_setIntegral_le`: an estimate between Bochner integrals of
  squared norms over sets `s` and `t` with `μ t = k μ s`, read between averages in `ℝ≥0∞`.
* `TauCeti.ofReal_div_sq_mul_setLAverage_eq`: a factor `1 / λ²` in front of the average of `f²`
  moves inside it as `(f / λ)²`.
* `TauCeti.rpow_laverage_le_laverage_rpow`: Jensen's inequality `(⨍ u) ^ r ≤ ⨍ u ^ r` for a
  nonnegative function and `r ≥ 1`.
* `TauCeti.sq_setLAverage_enorm_le_ofReal_setAverage_norm_sq`: Jensen's inequality
  `(⨍_s ‖h‖ₑ)² ≤ ofReal (⨍_s ‖h‖²)` between a lower average and a Bochner average.
* `TauCeti.laverage_smul_measure`, `TauCeti.average_smul_measure`,
  `TauCeti.setLAverage_smul_measure`, `TauCeti.setAverage_smul_measure`: averages are unchanged
  when the measure is multiplied by a positive finite scalar.
* `TauCeti.setLIntegral_comp_preimage_of_map_eq_smul`,
  `TauCeti.setIntegral_comp_preimage_of_map_eq_smul`,
  `TauCeti.setLAverage_comp_preimage_of_map_eq_smul`,
  `TauCeti.setAverage_comp_preimage_of_map_eq_smul`,
  `TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul`: integrals, averages
  and mean oscillations under a measurable equivalence that rescales the measure by a constant.
* `TauCeti.tendsto_measureReal_inter_of_monotone`, `TauCeti.tendsto_setAverage_inter_of_monotone`:
  along an increasing sequence of sets covering `s`, the measures of and averages over the pieces
  of `s` converge to those over `s`.
* `TauCeti.exists_lt_of_measure_lt_of_le_setIntegral`: a set of measure below `δ / c` with
  integral at least `δ` contains a point where the function exceeds `c`.
* `TauCeti.setAverage_mul_setAverage_le_of_setLIntegral_mul_le`: a bound `C μ(B)²` on the product of
  the integrals of two almost everywhere nonnegative functions over `B` is a bound `C` on the
  product of their averages.
* `TauCeti.setLIntegral_enorm_sub_setAverage_le_add_of_integrableOn`: the deviation of `u` from its
  mean over `T` on `A ⊆ U` is at most that of an approximation `v`, plus `(1 + μ(U) / μ(T))` times
  the `L¹(U)` distance from `v` to `u`.
* `TauCeti.integrable_and_average_rpow_le`: if `(f + δ) ^ s` is integrable then so is `f ^ s`, with
  a smaller average.
* `TauCeti.ae_eq_zero_of_setAverage_rpow_eq_zero`: a nonnegative `Lᵠ` function whose `p`-th power
  has vanishing average over a set of finite positive measure vanishes almost everywhere there.
* `TauCeti.average_rpow_le_average_add_const_rpow`: for `f ≥ 0` in `Lᵖ` on a finite measure
  space, the average of `f ^ p` is at most that of `(f + δ) ^ p`.
* `TauCeti.tendsto_average_add_rpow`: dominated convergence for the averages of
  `(f + δ k) ^ p` for `f` in `Lᵖ` on a finite measure space and `δ k ≥ 0` tending to `0`.
* `TauCeti.enorm_sub_setAverage_eq_zero_of_subsingleton`: the deviation from the mean vanishes on a
  subsingleton domain.
-/

section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal InnerProductSpace

section ENorm

variable {α E : Type*} {_ : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The extended norm of an average is at most the average of the extended norm. -/
theorem enorm_average_le_laverage (μ : Measure α) (f : α → E) :
    ‖⨍ x, f x ∂μ‖ₑ ≤ ⨍⁻ x, ‖f x‖ₑ ∂μ := by
  rw [average_eq', laverage_eq']
  exact eNorm_integral_le_lintegral_eNorm _

/-- The extended norm of an average over a set is at most the average of the extended norm over
the set. -/
theorem enorm_setAverage_le_setLAverage (μ : Measure α) (f : α → E) (s : Set α) :
    ‖⨍ x in s, f x ∂μ‖ₑ ≤ ⨍⁻ x in s, ‖f x‖ₑ ∂μ :=
  enorm_average_le_laverage _ _

/-- The measure of a set times the extended norm of the average over it is at most the integral of
the extended norm over it. -/
theorem measure_mul_enorm_setAverage_le (μ : Measure α) (f : α → E) (s : Set α) :
    μ s * ‖⨍ x in s, f x ∂μ‖ₑ ≤ ∫⁻ x in s, ‖f x‖ₑ ∂μ := by
  by_cases hs : μ s = ∞
  · simp [setAverage_eq, measureReal_def, hs]
  · rw [← measure_mul_setLAverage _ hs]
    gcongr
    exact enorm_setAverage_le_setLAverage μ f s

omit [NormedSpace ℝ E] in
/-- The mean of the extended norm of an integrable function over a set is the `ENNReal.ofReal` of
the mean of its norm. -/
theorem setLAverage_enorm_eq_ofReal_setAverage_norm {μ : Measure α} {s : Set α} {g : α → E}
    (hg : IntegrableOn g s μ) :
    ⨍⁻ x in s, ‖g x‖ₑ ∂μ = ENNReal.ofReal (⨍ x in s, ‖g x‖ ∂μ) := by
  rw [setLAverage_eq, ofReal_setAverage hg.norm (ae_of_all _ fun _ => norm_nonneg _)]
  simp only [ofReal_norm]

omit [NormedSpace ℝ E] in
/-- The `ENNReal.ofReal` of the mean of `‖h‖ ^ k` over a set, for `k ≥ 0` and `‖h‖ ^ k`
integrable there, is the mean of `‖h‖ₑ ^ k`. -/
theorem ofReal_setAverage_norm_rpow {μ : Measure α} {s : Set α} {h : α → E} {k : ℝ} (hk : 0 ≤ k)
    (hi : IntegrableOn (fun x => ‖h x‖ ^ k) s μ) :
    ENNReal.ofReal (⨍ x in s, ‖h x‖ ^ k ∂μ) = ⨍⁻ x in s, ‖h x‖ₑ ^ k ∂μ := by
  rw [ofReal_setAverage hi (ae_of_all _ fun x => by positivity), setLAverage_eq]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hk, ofReal_norm]

end ENorm

section Holder

variable {α F : Type*} [MeasurableSpace α] {mu : Measure α} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : α → F} {p : ℝ≥0∞} {s : Set α}

/-- **Hölder's bound on an average**, in `∫⁻` form: the `q`-th power of the average of `f` over a
set `s` is at most `(μ s)⁻¹` times the integral of `‖f‖ ^ q` over `s`.
The single factor `(μ s)⁻¹` is what survives after the `q`-th power of the normalization
`(μ s)⁻¹` cancels against the `(μ s) ^ (q - 1)` of Hölder's inequality.
No measurability or integrability hypothesis is needed, since a function not integrable on `s`
has average zero. -/
theorem enorm_setAverage_rpow_le {q : ℝ} (hq : 1 ≤ q) :
    ‖⨍ y in s, f y ∂mu‖ₑ ^ q ≤ (mu s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu := by
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq
  by_cases hs0 : mu s = 0
  · simp [setAverage_eq, measureReal_def, hs0, ENNReal.zero_rpow_of_pos hq0]
  by_cases hs : mu s = ∞
  · simp [setAverage_eq, measureReal_def, hs, ENNReal.zero_rpow_of_pos hq0]
  by_cases hf : IntegrableOn f s mu
  swap
  · simp [setAverage_eq, integral_undef hf, ENNReal.zero_rpow_of_pos hq0]
  have h0 : ‖⨍ y in s, f y ∂mu‖ₑ ≤ (mu s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ∂mu := by
    simpa only [setLAverage_eq, ENNReal.div_eq_inv_mul] using
      enorm_setAverage_le_setLAverage mu f s
  have hholder : (∫⁻ y in s, ‖f y‖ₑ ∂mu) ^ q ≤ mu s ^ (q - 1) * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu := by
    have := rpow_lintegral_le_measure_univ_rpow_mul (μ := mu.restrict s)
      (u := fun y => ‖f y‖ₑ) hq
    rwa [Measure.restrict_apply_univ] at this
  have hexp : -q + (q - 1) = (-1 : ℝ) := by ring
  calc ‖⨍ y in s, f y ∂mu‖ₑ ^ q
      ≤ ((mu s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ∂mu) ^ q := ENNReal.rpow_le_rpow h0 hq0.le
    _ = (mu s)⁻¹ ^ q * (∫⁻ y in s, ‖f y‖ₑ ∂mu) ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq0.le
    _ ≤ (mu s)⁻¹ ^ q * (mu s ^ (q - 1) * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu) := mul_le_mul' le_rfl hholder
    _ = (mu s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu := by
        rw [← mul_assoc, ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hs0 hs,
          hexp, ENNReal.rpow_neg_one]

/-- **Hölder's bound on an average**: the average of `f` over a set `s` is at most
`μ s ^ (-1/p)` times the `Lᵖ` seminorm of `f` on `s`. At `p = 1` this is the
bound by the average of `‖f‖`, and the volume factor sharpens as `p` grows because a larger
exponent controls the mass of `s` more efficiently. No measurability or integrability hypothesis
is needed, since a function not integrable on `s` has average zero. -/
theorem enorm_setAverage_le (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ‖⨍ y in s, f y ∂mu‖ₑ ≤ mu s ^ (-(p.toReal)⁻¹) * eLpNorm f p (mu.restrict s) := by
  by_cases hf : IntegrableOn f s mu
  swap
  · simp [setAverage_eq, integral_undef hf]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hq0 : (0 : ℝ) < p.toReal := one_pos.trans_le hq
  have hroot := ENNReal.rpow_le_rpow
    (enorm_setAverage_rpow_le (f := f) (mu := mu) (s := s) (q := p.toReal) hq) (inv_pos.mpr hq0).le
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one] at hroot
  refine hroot.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow, ← ENNReal.rpow_neg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hf.aestronglyMeasurable, one_div]

end Holder

section Oscillation

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} {s : Set X}

/-- The mean oscillation of `f` on `s` about its own average is at most twice its mean oscillation
about any constant `c`: `⨍_s ‖f - f_s‖ ≤ 2 ⨍_s ‖f - c‖`. -/
theorem setLAverage_enorm_sub_setAverage_le (hf : IntegrableOn f s μ) (c : F) :
    ⨍⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ ≤ 2 * ⨍⁻ x in s, ‖f x - c‖ₑ ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  have heq : (⨍ y in s, f y ∂μ) - c = ⨍ y in s, (f y - c) ∂μ := by
    rw [setAverage_fun_sub hf (integrableOn_const htop), setAverage_const h0 htop]
  calc ⨍⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ
      ≤ ⨍⁻ x in s, (‖f x - c‖ₑ + ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ) ∂μ := by
        refine setLAverage_mono_ae s (.of_forall fun x => ?_)
        calc ‖f x - ⨍ y in s, f y ∂μ‖ₑ = ‖(f x - c) - ((⨍ y in s, f y ∂μ) - c)‖ₑ := by
              congr 1; abel
          _ ≤ ‖f x - c‖ₑ + ‖(⨍ y in s, f y ∂μ) - c‖ₑ := eNorm_sub_le
          _ ≤ ‖f x - c‖ₑ + ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ := by
            rw [heq]
            gcongr
            exact enorm_setAverage_le_setLAverage μ _ s
    _ = 2 * ⨍⁻ x in s, ‖f x - c‖ₑ ∂μ := by
        rw [setLAverage_eq μ (fun x => ‖f x - c‖ₑ + ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ) s,
          lintegral_add_right _ measurable_const, setLIntegral_const,
          ENNReal.add_div, ENNReal.mul_div_cancel_right h0 htop, ← setLAverage_eq, two_mul]

/-- The `Lᵖ` deviation of `f` from its average over a set `s` of finite measure is at most twice
its `Lᵖ` deviation from any constant `c`: `‖f - f_s‖_{Lᵖ(s)} ≤ 2 ‖f - c‖_{Lᵖ(s)}` for
`1 ≤ p < ∞`. -/
theorem eLpNorm_sub_setAverage_le (hs : μ s ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (c : F) :
    eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) p (μ.restrict s) ≤
      2 * eLpNorm (fun x ↦ f x - c) p (μ.restrict s) := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  set N := eLpNorm (fun x ↦ f x - c) p (μ.restrict s)
  rcases eq_or_ne N ∞ with hN | hN
  · simp [hN]
  -- A finite `Lᵖ` deviation from `c` makes `f` integrable on `s`, so `f_s - c` is the average of
  -- `f - c`, which Hölder's inequality bounds by `N`.
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hg : MemLp (fun x ↦ f x - c) p (μ.restrict s) :=
    memLp_iff.2 (lt_top_iff_ne_top.2 hN)
  have hfi : IntegrableOn f s μ :=
    ((hg.integrable hp).add (integrable_const c)).congr (.of_forall fun x ↦ by simp)
  have heq : (⨍ y in s, f y ∂μ) - c = ⨍ y in s, (f y - c) ∂μ := by
    rw [setAverage_fun_sub hfi (integrableOn_const hs), setAverage_const h0 hs]
  have hcancel : μ s ^ (-(p.toReal)⁻¹) * μ s ^ (1 / p.toReal) = 1 := by
    rw [← ENNReal.rpow_add _ _ h0 hs, one_div, neg_add_cancel, ENNReal.rpow_zero]
  calc eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) p (μ.restrict s)
      = eLpNorm ((fun x ↦ f x - c) - fun _ ↦ ⨍ y in s, (f y - c) ∂μ) p (μ.restrict s) := by
        congr 1
        ext x
        simp [← heq]
    _ ≤ N + eLpNorm (fun _ ↦ ⨍ y in s, (f y - c) ∂μ) p (μ.restrict s) := eLpNorm_sub_le hp
    _ = N + ‖⨍ y in s, (f y - c) ∂μ‖ₑ * μ s ^ (1 / p.toReal) := by
        rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (by simpa using h0),
          Measure.restrict_apply_univ]
    _ ≤ N + μ s ^ (-(p.toReal)⁻¹) * N * μ s ^ (1 / p.toReal) := by
        gcongr
        exact enorm_setAverage_le hp hp'
    _ = 2 * N := by rw [mul_comm _ N, mul_assoc, hcancel, mul_one, two_mul]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- On a set of finite measure, the average of `‖f - b‖ₑ` is infinite for an `f` that is a.e.
strongly measurable but not integrable there, whatever the constant `b`. -/
theorem setLAverage_enorm_sub_const_eq_top (hf : AEStronglyMeasurable f (μ.restrict s))
    (hs : μ s ≠ ∞)
    (hfs : ¬IntegrableOn f s μ) (b : F) :
    ⨍⁻ y in s, ‖f y - b‖ₑ ∂μ = ∞ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hint : ∫⁻ y in s, ‖f y - b‖ₑ ∂μ = ∞ := by
    by_contra h
    have hsub : IntegrableOn (fun y => f y - b) s μ :=
      ⟨hf.sub aestronglyMeasurable_const,
        hasFiniteIntegral_iff_eNorm.2 (lt_top_iff_ne_top.2 h)⟩
    simp_rw [sub_eq_add_neg] at hsub
    exact hfs (integrable_add_const_iff.1 hsub)
  rw [setLAverage_eq, hint, ENNReal.top_div_of_ne_top hs]

/-- The mean oscillation of `f + b` on a set is that of `f`, for a constant `b`. -/
theorem setLAverage_enorm_add_const_sub (hf : AEStronglyMeasurable f (μ.restrict s)) (b : F) :
    ⨍⁻ y in s, ‖f y + b - ⨍ z in s, (f z + b) ∂μ‖ₑ ∂μ =
      ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 htop
  by_cases hfs : IntegrableOn f s μ
  · have havg : ⨍ z in s, (f z + b) ∂μ = ⨍ z in s, f z ∂μ + b := by
      have h := average_add hfs (integrable_const b)
      simp only [Pi.add_apply] at h
      rw [h, setAverage_const h0 htop]
    simp_rw [havg, add_sub_add_right_eq_sub]
  · have hfbs : ¬IntegrableOn (fun y => f y + b) s μ := fun h =>
      hfs (integrable_add_const_iff.1 h)
    rw [setLAverage_enorm_sub_const_eq_top hf htop hfs,
      setLAverage_enorm_sub_const_eq_top (f := fun y => f y + b)
        (hf.add aestronglyMeasurable_const) htop hfbs]

omit [CompleteSpace F] in
/-- The mean oscillation of `f + g` on a set is at most the sum of those of `f` and `g`. -/
theorem setLAverage_enorm_add_sub_le {g : X → F} (hf : AEStronglyMeasurable f (μ.restrict s))
    (hg : AEStronglyMeasurable g (μ.restrict s)) :
    ⨍⁻ y in s, ‖f y + g y - ⨍ z in s, (f z + g z) ∂μ‖ₑ ∂μ ≤
      ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ + ⨍⁻ y in s, ‖g y - ⨍ z in s, g z ∂μ‖ₑ ∂μ := by
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  -- Off integrability, one of the oscillations on the right is already infinite.
  by_cases hfs : IntegrableOn f s μ
  swap
  · simp [setLAverage_enorm_sub_const_eq_top hf htop hfs]
  by_cases hgs : IntegrableOn g s μ
  swap
  · simp [setLAverage_enorm_sub_const_eq_top hg htop hgs]
  have havg : ⨍ z in s, (f z + g z) ∂μ = ⨍ z in s, f z ∂μ + ⨍ z in s, g z ∂μ :=
    average_add hfs hgs
  rw [havg, setLAverage_eq, setLAverage_eq, setLAverage_eq, ← ENNReal.add_div]
  gcongr
  calc ∫⁻ y in s, ‖f y + g y - (⨍ z in s, f z ∂μ + ⨍ z in s, g z ∂μ)‖ₑ ∂μ
      ≤ ∫⁻ y in s, (‖f y - ⨍ z in s, f z ∂μ‖ₑ + ‖g y - ⨍ z in s, g z ∂μ‖ₑ) ∂μ :=
        lintegral_mono fun y => by
          rw [add_sub_add_comm]
          exact eNorm_add_le _ _
    _ = _ := lintegral_add_left' (hf.sub aestronglyMeasurable_const).eNorm _

omit [CompleteSpace F] in
/-- The mean oscillation of `f` on a set depends only on the a.e. class of `f`. -/
theorem setLAverage_enorm_sub_setAverage_congr_ae {g : X → F} (h : f =ᵐ[μ] g) (s : Set X) :
    ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ = ⨍⁻ y in s, ‖g y - ⨍ z in s, g z ∂μ‖ₑ ∂μ := by
  have hs : f =ᵐ[μ.restrict s] g := ae_restrict_of_ae h
  rw [average_congr hs]
  exact laverage_congr (hs.mono fun y hy => by simp only [hy])

omit [CompleteSpace F] in
/-- The mean oscillation of `k • f` on a set is `‖k‖ₑ` times that of `f`. -/
theorem setLAverage_enorm_const_smul_sub_setAverage {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [Module 𝕜 F] [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (k : 𝕜) (s : Set X) :
    ⨍⁻ y in s, ‖k • f y - ⨍ z in s, k • f z ∂μ‖ₑ ∂μ =
      ‖k‖ₑ * ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ := by
  have havg : ⨍ z in s, k • f z ∂μ = k • ⨍ z in s, f z ∂μ := integral_smul k f
  simp_rw [havg, ← smul_sub, eNorm_smul, setLAverage_eq,
    lintegral_const_mul' _ _ eNorm_ne_top, mul_div_assoc]

omit [CompleteSpace F] in
/-- On a set of finite measure, an a.e. strongly measurable `f` with zero mean oscillation agrees
a.e. on the set with its average. -/
theorem ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero
    (hf : AEStronglyMeasurable f (μ.restrict s)) (hs : μ s ≠ ∞)
    (h : ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ = 0) :
    ∀ᵐ y ∂μ.restrict s, f y = ⨍ z in s, f z ∂μ := by
  rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at h
  refine h.elim (fun h => ?_) fun h => absurd h hs
  filter_upwards [(lintegral_eq_zero_iff' (hf.sub aestronglyMeasurable_const).eNorm).1 h] with y hy
  exact sub_eq_zero.1 (eNorm_eq_zero.1 hy)

end Oscillation

section SquareIntegrable

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F] {g : X → F}
  {s : Set X}

/-- **Jensen's inequality for the square of a mean.** On a set `s` of finite nonzero measure, the
square of the mean of `‖g‖` is at most the mean of `‖g‖²`. -/
theorem sq_setAverage_norm_le_setAverage_norm_sq (hs0 : μ s ≠ 0) (hs : μ s ≠ ⊤)
    (hg : IntegrableOn g s μ) (hg2 : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) s μ) :
    (⨍ x in s, ‖g x‖ ∂μ) ^ 2 ≤ ⨍ x in s, ‖g x‖ ^ 2 ∂μ :=
  (Even.convexOn_pow even_two).map_set_average_le (continuous_pow 2).continuousOn isClosed_univ
    hs0 hs (ae_of_all _ fun _ ↦ Set.mem_univ _) hg.norm hg2

end SquareIntegrable

section LAverage

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A finite constant factor comes out of the lower average, as it does out of the average
(`MeasureTheory.average_const_mul`). -/
theorem laverage_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (f : X → ℝ≥0∞) :
    ⨍⁻ x, c * f x ∂μ = c * ⨍⁻ x, f x ∂μ := by
  rw [laverage_eq, laverage_eq, lintegral_const_mul' _ _ hc, mul_div_assoc]

/-- For `0 < p < ∞`, the `p`-th root of the lower average of `‖f‖ₑ ^ p` is the `Lᵖ` seminorm of
`f` divided by the `p`-th root of the total mass. -/
theorem laverage_rpow_enorm_rpow_inv_eq {F : Type*} [NormedAddCommGroup F] {f : X → F}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    (⨍⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ p.toReal⁻¹ = eLpNorm f p μ / μ Set.univ ^ p.toReal⁻¹ := by
  rw [laverage_eq, ENNReal.div_rpow_of_nonneg _ _ (inv_nonneg.2 ENNReal.toReal_nonneg),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf, one_div]

/-- An estimate `∫_s ‖g‖² ≤ α ∫_t ‖f‖² + β ∫_t ‖G‖²` between Bochner integrals, read as one
between averages in `ℝ≥0∞`, when the measure of `t` is finite and `k` times that of `s`. -/
theorem setLAverage_enorm_sq_le_of_setIntegral_le {V W Y : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup W] [NormedAddCommGroup Y] {g : X → V} {f : X → W} {G : X → Y}
    {s t : Set X} {k : ℝ≥0∞} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hst : μ t = k * μ s)
    (ht : μ t ≠ ∞) (hg : IntegrableOn (fun x => ‖g x‖ ^ 2) s μ)
    (hf : IntegrableOn (fun x => ‖f x‖ ^ 2) t μ) (hG : IntegrableOn (fun x => ‖G x‖ ^ 2) t μ)
    (h : ∫ x in s, ‖g x‖ ^ 2 ∂μ ≤ α * ∫ x in t, ‖f x‖ ^ 2 ∂μ + β * ∫ x in t, ‖G x‖ ^ 2 ∂μ) :
    ⨍⁻ x in s, ‖g x‖ₑ ^ (2 : ℝ) ∂μ ≤
      k * (ENNReal.ofReal α * ⨍⁻ x in t, ‖f x‖ₑ ^ (2 : ℝ) ∂μ +
        ENNReal.ofReal β * ⨍⁻ x in t, ‖G x‖ₑ ^ (2 : ℝ) ∂μ) := by
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← MeasureTheory.ofReal_setIntegral_norm_sq_eq hg]
  calc ENNReal.ofReal (∫ x in s, ‖g x‖ ^ 2 ∂μ)
      ≤ ENNReal.ofReal (α * ∫ x in t, ‖f x‖ ^ 2 ∂μ + β * ∫ x in t, ‖G x‖ ^ 2 ∂μ) :=
        ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal α * ENNReal.ofReal (∫ x in t, ‖f x‖ ^ 2 ∂μ)
          + ENNReal.ofReal β * ENNReal.ofReal (∫ x in t, ‖G x‖ ^ 2 ∂μ) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hα,
          ENNReal.ofReal_mul hβ]
    _ = ENNReal.ofReal α * (μ t * ⨍⁻ x in t, ‖f x‖ₑ ^ (2 : ℝ) ∂μ)
          + ENNReal.ofReal β * (μ t * ⨍⁻ x in t, ‖G x‖ₑ ^ (2 : ℝ) ∂μ) := by
        rw [MeasureTheory.ofReal_setIntegral_norm_sq_eq hf,
          MeasureTheory.ofReal_setIntegral_norm_sq_eq hG, measure_mul_setLAverage _ ht,
          measure_mul_setLAverage _ ht]
    _ = _ := by
        rw [hst]
        ring

/-- A factor `1 / λ²` in front of the average of `f²` moves inside it as `(f / λ)²`. -/
theorem ofReal_div_sq_mul_setLAverage_eq {S : Set X} (f : X → ℝ≥0∞) {lam : ℝ} (hlam : 0 < lam)
    (c : ℝ) :
    ENNReal.ofReal (c / lam ^ 2) * ⨍⁻ x in S, f x ^ (2 : ℝ) ∂μ =
      ENNReal.ofReal c * ⨍⁻ x in S, (f x / ENNReal.ofReal lam) ^ (2 : ℝ) ∂μ := by
  rw [← laverage_const_mul ENNReal.ofReal_ne_top, ← laverage_const_mul ENNReal.ofReal_ne_top]
  congr 1
  funext x
  rw [ENNReal.div_rpow_of_nonneg _ _ zero_le_two, ENNReal.ofReal_rpow_of_pos hlam, Real.rpow_two,
    ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv, div_eq_mul_inv]
  ring

end LAverage

section Jensen

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Jensen's inequality for the average of a nonnegative function**: for `r ≥ 1`, the `r`-th
power of the average of `u` is at most the average of `u ^ r`. No finiteness is assumed: if the
measure is zero or infinite, both averages vanish. -/
theorem rpow_laverage_le_laverage_rpow {u : X → ℝ≥0∞} {r : ℝ}
    (hr : 1 ≤ r) : (⨍⁻ x, u x ∂μ) ^ r ≤ ⨍⁻ x, u x ^ r ∂μ := by
  have hr0 : 0 < r := one_pos.trans_le hr
  rw [laverage_eq, laverage_eq]
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · rw [Measure.measure_univ_eq_zero.1 h0]
    simp [ENNReal.zero_rpow_of_pos hr0]
  rcases eq_or_ne (μ Set.univ) ∞ with htop | htop
  · simp [htop, ENNReal.zero_rpow_of_pos hr0]
  have key := rpow_lintegral_le_measure_univ_rpow_mul (μ := μ) (u := u) hr
  have hpow0 : μ Set.univ ^ r ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) htop).ne'
  have hpowtop : μ Set.univ ^ r ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr0.le htop
  rw [ENNReal.div_rpow_of_nonneg _ _ hr0.le, ENNReal.div_le_iff hpow0 hpowtop]
  calc (∫⁻ x, u x ∂μ) ^ r ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, u x ^ r ∂μ := key
    _ = (∫⁻ x, u x ^ r ∂μ) / μ Set.univ * μ Set.univ ^ r := by
      rw [ENNReal.rpow_sub _ _ h0 htop, ENNReal.rpow_one, ENNReal.div_eq_inv_mul,
        ENNReal.div_eq_inv_mul]
      ring

/-- **Jensen's inequality for the square of a mean, in `ℝ≥0∞`.** If `‖h‖²` is integrable on `s`,
the square of the mean of `‖h‖ₑ` over `s` is at most the mean of `‖h‖²`. No finiteness of the
measure of `s` is assumed. -/
theorem sq_setLAverage_enorm_le_ofReal_setAverage_norm_sq {E : Type*} [NormedAddCommGroup E]
    {s : Set X} {h : X → E} (hi : IntegrableOn (fun x => ‖h x‖ ^ 2) s μ) :
    (⨍⁻ x in s, ‖h x‖ₑ ∂μ) ^ 2 ≤ ENNReal.ofReal (⨍ x in s, ‖h x‖ ^ 2 ∂μ) := by
  have h2 := ofReal_setAverage_norm_rpow zero_le_two (by simpa only [Real.rpow_two] using hi)
  simp only [Real.rpow_two, ENNReal.rpow_two] at h2
  rw [h2]
  simpa only [ENNReal.rpow_two] using
    rpow_laverage_le_laverage_rpow (μ := μ.restrict s) (u := fun x => ‖h x‖ₑ) one_le_two

end Jensen

section Subset

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} {s t : Set X}

/-- The average of a nonnegative function over a subset `s` of `t` is at most `μ t / μ s` times
its average over `t`. -/
theorem setLAverage_le_div_mul_setLAverage_of_subset {g : X → ℝ≥0∞} (hst : s ⊆ t)
    (ht : μ t ≠ ⊤) : ⨍⁻ x in s, g x ∂μ ≤ μ t / μ s * ⨍⁻ x in t, g x ∂μ := by
  rcases eq_or_ne (μ t) 0 with ht0 | ht0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ (measure_mono_null hst ht0),
      ENNReal.zero_div]
    exact zero_le
  have h : μ t / μ s * ((∫⁻ x in t, g x ∂μ) / μ t) = (∫⁻ x in t, g x ∂μ) / μ s := by
    rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.mul_div_cancel ht0 ht,
      ← ENNReal.div_eq_inv_mul]
  rw [setLAverage_eq, setLAverage_eq, h]
  exact ENNReal.div_le_div_right (lintegral_mono_set hst) _

/-- The average of `f` over a subset `s` of `t` differs from a constant `c` by at most `μ t / μ s`
times the average of `‖f - c‖ₑ` over `t`. This is the extended-norm form of
`TauCeti.norm_setAverage_sub_le_of_subset`. No integrability is assumed: if `f` is not integrable
on `s`, the right-hand side is infinite. -/
theorem enorm_setAverage_sub_le_of_subset (hst : s ⊆ t) (hs : μ s ≠ 0) (ht : μ t ≠ ⊤)
    (hf : AEStronglyMeasurable f (μ.restrict s)) (c : F) :
    ‖(⨍ x in s, f x ∂μ) - c‖ₑ ≤ μ t / μ s * ⨍⁻ x in t, ‖f x - c‖ₑ ∂μ := by
  have hs' : μ s ≠ ⊤ := ne_top_of_le_ne_top ht (measure_mono hst)
  by_cases hfi : IntegrableOn f s μ
  · calc ‖(⨍ x in s, f x ∂μ) - c‖ₑ = ‖⨍ x in s, (f x - c) ∂μ‖ₑ := by
          rw [setAverage_fun_sub hfi (integrableOn_const hs'), setAverage_const hs hs']
      _ ≤ ⨍⁻ x in s, ‖f x - c‖ₑ ∂μ := enorm_setAverage_le_setLAverage _ _ _
      _ ≤ μ t / μ s * ⨍⁻ x in t, ‖f x - c‖ₑ ∂μ :=
          setLAverage_le_div_mul_setLAverage_of_subset hst ht
  -- If `f` is not integrable on `s`, then `‖f - c‖ₑ` has infinite integral over `s ⊆ t`.
  have htop : ∫⁻ x in t, ‖f x - c‖ₑ ∂μ = ⊤ := by
    refine top_le_iff.1 ((top_le_iff.2 ?_).trans (lintegral_mono_set hst))
    by_contra h
    have hfc : IntegrableOn (fun x => f x - c) s μ :=
      ⟨hf.sub aestronglyMeasurable_const, lt_top_iff_ne_top.2 h⟩
    exact hfi ((hfc.add (integrableOn_const hs')).congr (.of_forall fun x => by simp))
  have hts : μ t / μ s ≠ 0 := by
    rw [Ne, ENNReal.div_eq_zero_iff, not_or]
    exact ⟨fun h => hs (measure_mono_null hst h), hs'⟩
  rw [setLAverage_eq, htop, ENNReal.top_div_of_ne_top ht, ENNReal.mul_top hts]
  exact le_top

/-- On a set of finite positive measure, the average of an almost everywhere strongly measurable
`f` differs from a constant `c` by at most the average of `‖f - c‖ₑ`. No integrability is assumed:
if `f` is not integrable on `s`, the right-hand side is infinite. -/
theorem enorm_setAverage_sub_le_setLAverage (hf : AEStronglyMeasurable f (μ.restrict s))
    (hs : μ s ≠ 0) (hs' : μ s ≠ ⊤) (c : F) :
    ‖(⨍ x in s, f x ∂μ) - c‖ₑ ≤ ⨍⁻ x in s, ‖f x - c‖ₑ ∂μ := by
  simpa [ENNReal.div_self hs hs'] using enorm_setAverage_sub_le_of_subset subset_rfl hs hs' hf c

/-- The average of `f` over a subset `s` of `t` differs from a constant `c` by at most
`μ t / μ s` times the average of `‖f - c‖` over `t`. -/
theorem norm_setAverage_sub_le_of_subset (hst : s ⊆ t) (hs : μ s ≠ 0) (ht : μ t ≠ ⊤)
    (hf : IntegrableOn f t μ) (c : F) :
    ‖(⨍ x in s, f x ∂μ) - c‖ ≤ μ.real t / μ.real s * ⨍ x in t, ‖f x - c‖ ∂μ := by
  have hfc : IntegrableOn (fun x => f x - c) t μ := hf.sub (integrableOn_const ht)
  have hav : (⨍⁻ x in t, ‖f x - c‖ₑ ∂μ).toReal = ⨍ x in t, ‖f x - c‖ ∂μ := by
    simpa using toReal_setLAverage hfc.1.eNorm (ae_of_all _ fun _ => eNorm_ne_top)
  rw [← toReal_eNorm, measureReal_def, measureReal_def, ← ENNReal.toReal_div, ← hav,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.div_ne_top ht hs) (setLAverage_lt_top hfc.2.ne).ne)
    (enorm_setAverage_sub_le_of_subset hst hs ht (hf.mono_set hst).1 c)

/-- The mean oscillation of `f` on `s` is at most the average of `‖f x - f y‖ₑ` over pairs of
points of `s`. No integrability is assumed. -/
theorem setLAverage_enorm_sub_setAverage_le_setLAverage_setLAverage
    (hf : AEStronglyMeasurable f (μ.restrict s)) :
    ⨍⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ ≤ ⨍⁻ x in s, ⨍⁻ y in s, ‖f x - f y‖ₑ ∂μ ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ s) ⊤ with htop | htop
  · simp [setLAverage_eq, htop]
  refine setLAverage_mono_ae s (ae_of_all _ fun x => ?_)
  dsimp only
  rw [eNorm_sub_rev, laverage_congr (ae_of_all _ fun y => eNorm_sub_rev (f x) (f y))]
  exact enorm_setAverage_sub_le_setLAverage hf h0 htop (f x)

omit [CompleteSpace F] in
/-- The average of `‖f x - f y‖ₑ` over pairs of points of `s` is at most twice the mean
oscillation of `f` on `s`. -/
theorem setLAverage_setLAverage_enorm_sub_le :
    ⨍⁻ x in s, ⨍⁻ y in s, ‖f x - f y‖ₑ ∂μ ∂μ ≤ 2 * ⨍⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ := by
  set m := ⨍ y in s, f y ∂μ
  set A := ⨍⁻ x in s, ‖f x - m‖ₑ ∂μ with hA
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ s) ⊤ with htop | htop
  · simp [setLAverage_eq, htop]
  have hadd (c : ℝ≥0∞) : ⨍⁻ x in s, (c + ‖f x - m‖ₑ) ∂μ = c + A := by
    rw [setLAverage_eq, lintegral_add_left' aemeasurable_const, setLIntegral_const,
      ENNReal.add_div, ENNReal.mul_div_cancel_right h0 htop, hA, setLAverage_eq]
  calc ⨍⁻ x in s, ⨍⁻ y in s, ‖f x - f y‖ₑ ∂μ ∂μ
      ≤ ⨍⁻ x in s, (‖f x - m‖ₑ + A) ∂μ := by
        refine setLAverage_mono_ae s (ae_of_all _ fun x => ?_)
        dsimp only
        rw [← hadd]
        refine setLAverage_mono_ae s (ae_of_all _ fun y => ?_)
        dsimp only
        rw [← sub_sub_sub_cancel_right (f x) (f y) m]
        exact eNorm_sub_le
    _ = A + A := by simp_rw [add_comm _ A, hadd]
    _ = 2 * A := (two_mul A).symm

/-- The square mean oscillation of `f` on a set `s` of finite measure about its own average is at
most four times its square mean oscillation about any constant `c`:
`∫_s ‖f - f_s‖² ≤ 4 ∫_s ‖f - c‖²`. -/
theorem setIntegral_norm_sub_setAverage_sq_le (hs : μ s ≠ ⊤) (hf : IntegrableOn f s μ) {c : F}
    (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ 2) s μ) :
    ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ 2 ∂μ ≤ 4 * ∫ x in s, ‖f x - c‖ ^ 2 ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  have hm : 0 < μ.real s := ENNReal.toReal_pos h0 hs
  set a := ‖(⨍ y in s, f y ∂μ) - c‖
  set J := ∫ x in s, ‖f x - c‖ ^ 2 ∂μ
  -- The average lies within the mean of `‖f - c‖` of `c`, and Jensen's inequality bounds the
  -- square of that mean by the mean of `‖f - c‖²`, so `μ s * a² ≤ J`.
  have ha : a ≤ ⨍ x in s, ‖f x - c‖ ∂μ := by
    simpa [div_self hm.ne'] using norm_setAverage_sub_le_of_subset subset_rfl h0 hs hf c
  have hJ : (⨍ x in s, ‖f x - c‖ ∂μ) ^ 2 ≤ ⨍ x in s, ‖f x - c‖ ^ 2 ∂μ :=
    sq_setAverage_norm_le_setAverage_norm_sq h0 hs (hf.sub (integrableOn_const hs)) hfc
  have haJ : μ.real s * a ^ 2 ≤ J := by
    calc μ.real s * a ^ 2 ≤ μ.real s * ⨍ x in s, ‖f x - c‖ ^ 2 ∂μ := by
          gcongr
          exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans hJ
      _ = J := by rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  -- Pointwise, `‖f x - f_s‖² ≤ 2 ‖f x - c‖² + 2 a²`.
  calc ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ 2 ∂μ
      ≤ ∫ x in s, (2 * ‖f x - c‖ ^ 2 + 2 * a ^ 2) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
          ((hfc.const_mul 2).add (integrableOn_const hs)) (ae_of_all _ fun x ↦ ?_)
        have htri : ‖f x - ⨍ y in s, f y ∂μ‖ ≤ ‖f x - c‖ + a := by
          calc ‖f x - ⨍ y in s, f y ∂μ‖ = ‖(f x - c) - ((⨍ y in s, f y ∂μ) - c)‖ := by
                congr 1; abel
            _ ≤ ‖f x - c‖ + a := norm_sub_le _ _
        have h0' : 0 ≤ ‖f x - ⨍ y in s, f y ∂μ‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖f x - c‖ - a)]
    _ = 2 * J + 2 * (μ.real s * a ^ 2) := by
        rw [integral_add (hfc.const_mul 2) (integrableOn_const hs), integral_const_mul,
          setIntegral_const, smul_eq_mul]
        ring
    _ ≤ 4 * J := by linarith

end Subset

section InnerProduct

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] {s : Set X} {f : X → F}

/-- In a real inner product space, the square mean oscillation of `f` on a set `s` of finite
measure about a constant `c` splits orthogonally:
`∫_s ‖f - c‖² = ∫_s ‖f - f_s‖² + μ s ‖f_s - c‖²`. -/
theorem setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add (hs : μ s ≠ ⊤)
    (hf : IntegrableOn f s μ) {c : F} (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ 2) s μ) :
    ∫ x in s, ‖f x - c‖ ^ 2 ∂μ =
      ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ 2 ∂μ + μ.real s * ‖(⨍ y in s, f y ∂μ) - c‖ ^ 2 := by
  set m := ⨍ y in s, f y ∂μ
  have hfm : Integrable (fun x ↦ f x - m) (μ.restrict s) := hf.sub (integrableOn_const hs)
  -- The cross term vanishes, since `∫_s (f - m) = 0`.
  have hcross : ∫ x in s, ⟪f x - m, m - c⟫_ℝ ∂μ = 0 := by
    simp_rw [real_inner_comm (m - c)]
    rw [integral_inner hfm, integral_sub hf (integrableOn_const hs), setIntegral_const,
      measure_smul_setAverage f hs, sub_self, inner_zero_right]
  have hint : Integrable (fun x ↦ ⟪f x - m, m - c⟫_ℝ) (μ.restrict s) := hfm.inner_const _
  -- Pointwise, `‖f - m‖² = ‖f - c‖² - 2 ⟪f - m, m - c⟫ - ‖m - c‖²`.
  have hpt : ∀ x, ‖f x - m‖ ^ 2 = ‖f x - c‖ ^ 2 - 2 * ⟪f x - m, m - c⟫_ℝ - ‖m - c‖ ^ 2 :=
    fun x ↦ by
      have := norm_add_sq_real (f x - m) (m - c)
      rw [sub_add_sub_cancel] at this
      linarith
  have h2 : Integrable (fun x ↦ ‖f x - c‖ ^ 2 - 2 * ⟪f x - m, m - c⟫_ℝ) (μ.restrict s) :=
    hfc.sub (hint.const_mul 2)
  simp_rw [hpt]
  rw [integral_sub h2 (integrableOn_const hs), integral_sub hfc (hint.const_mul 2),
    integral_const_mul, hcross, setIntegral_const, smul_eq_mul]
  ring

/-- In a real inner product space, the average of `f` over a set `s` of finite measure minimizes
the square mean oscillation: `∫_s ‖f - f_s‖² ≤ ∫_s ‖f - c‖²` for every constant `c`. -/
theorem setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq (hs : μ s ≠ ⊤)
    (hf : IntegrableOn f s μ) {c : F} (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ 2) s μ) :
    ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ 2 ∂μ ≤ ∫ x in s, ‖f x - c‖ ^ 2 ∂μ := by
  rw [setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add hs hf hfc]
  exact le_add_of_nonneg_right (by positivity)

/-- **Comparison of square mean oscillations on nested sets.** Let `s ⊆ t` with `μ t < ∞`, let `f`
and `H` be square integrable on `t`, and suppose the square mean oscillation of `H` decays from
`t` to `s` with factor `K ≥ 0`, measured about the average of `f` on `t`:
`∫_s ‖H - H_s‖² ≤ K ∫_t ‖H - f_t‖²`. Then the square mean oscillation of `f` decays with the same
factor, up to the distance between `f` and `H`:
`∫_s ‖f - f_s‖² ≤ 4K ∫_t ‖f - f_t‖² + (4K + 2) ∫_t ‖f - H‖²`. -/
theorem setIntegral_norm_sub_setAverage_sq_le_add_of_subset {t : Set X} {f H : X → F}
    (hst : s ⊆ t) (ht : μ t ≠ ⊤) (hf : MemLp f 2 (μ.restrict t)) (hH : MemLp H 2 (μ.restrict t))
    {K : ℝ} (hK : 0 ≤ K)
    (hdecay : ∫ x in s, ‖H x - ⨍ y in s, H y ∂μ‖ ^ 2 ∂μ ≤
      K * ∫ x in t, ‖H x - ⨍ y in t, f y ∂μ‖ ^ 2 ∂μ) :
    ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ 2 ∂μ ≤
      4 * K * ∫ x in t, ‖f x - ⨍ y in t, f y ∂μ‖ ^ 2 ∂μ +
        (4 * K + 2) * ∫ x in t, ‖f x - H x‖ ^ 2 ∂μ := by
  have hs : μ s ≠ ⊤ := ne_top_of_le_ne_top ht (measure_mono hst)
  have hHint : ∀ c, IntegrableOn (fun x => ‖H x - c‖ ^ 2) t μ :=
    hH.integrableOn_norm_sub_sq_of_subset subset_rfl ht
  have hfH : IntegrableOn (fun x => ‖f x - H x‖ ^ 2) t μ :=
    (hf.sub hH).integrable_norm_pow two_ne_zero
  -- On `s`, compare `f` with the average of `H`, then split off `f - H`.
  have step1 := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq hs
    (hf.integrableOn_of_subset one_le_two hst hs)
    (hf.integrableOn_norm_sub_sq_of_subset hst hs (⨍ y in s, H y ∂μ))
  have step2 : ∫ x in s, ‖f x - ⨍ y in s, H y ∂μ‖ ^ 2 ∂μ ≤
      2 * (∫ x in s, ‖H x - ⨍ y in s, H y ∂μ‖ ^ 2 ∂μ) + 2 * ∫ x in s, ‖f x - H x‖ ^ 2 ∂μ := by
    simpa only [sub_add_sub_cancel'] using
      MeasureTheory.setIntegral_norm_add_sq_le ((hHint _).mono_set hst) (hfH.mono_set hst)
  -- On `t`, compare `H` with the average of `f`.
  have step3 : ∫ x in t, ‖H x - ⨍ y in t, f y ∂μ‖ ^ 2 ∂μ ≤
      2 * (∫ x in t, ‖f x - ⨍ y in t, f y ∂μ‖ ^ 2 ∂μ) + 2 * ∫ x in t, ‖f x - H x‖ ^ 2 ∂μ := by
    have hHf : IntegrableOn (fun x => ‖H x - f x‖ ^ 2) t μ := by
      simpa only [norm_sub_rev (f _)] using hfH
    simpa only [sub_add_sub_cancel', norm_sub_rev (H _)] using
      MeasureTheory.setIntegral_norm_add_sq_le
        (hf.integrableOn_norm_sub_sq_of_subset subset_rfl ht _) hHf
  have step4 : ∫ x in s, ‖f x - H x‖ ^ 2 ∂μ ≤ ∫ x in t, ‖f x - H x‖ ^ 2 ∂μ :=
    setIntegral_mono_set hfH (ae_of_all _ fun _ => by positivity) hst.eventuallySubset
  have := mul_le_mul_of_nonneg_left step3 hK
  linarith

end InnerProduct

section NormalConstant

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {s : Set X}

/-- **The best normal constant.** Among the vectors `(c, 0)` of the Euclidean product `ℝ × E`, the
first coordinate `((f_s).fst, 0)` of the average `f_s` of `f` over a set `s` of finite measure
minimizes the square mean distance to `f` on `s`. -/
theorem setIntegral_norm_sub_toLp_fst_setAverage_sq_le (hs : μ s ≠ ⊤)
    {f : X → WithLp 2 (ℝ × E)} (hf : MemLp f 2 (μ.restrict s)) (c : ℝ) :
    ∫ x in s, ‖f x - WithLp.toLp 2 ((⨍ y in s, f y ∂μ).fst, 0)‖ ^ 2 ∂μ ≤
      ∫ x in s, ‖f x - WithLp.toLp 2 (c, 0)‖ ^ 2 ∂μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  -- The squared distance to `(d, 0)` splits into the first and second coordinates.
  have hsplit (v : WithLp 2 (ℝ × E)) (d : ℝ) :
      ‖v - WithLp.toLp 2 (d, 0)‖ ^ 2 = (v.fst - d) ^ 2 + ‖v.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hfst : MemLp (fun x => (f x).fst) 2 (μ.restrict s) :=
    (WithLp.fstL 2 ℝ ℝ E).comp_memLp' hf
  have hsnd : Integrable (fun x => ‖(f x).snd‖ ^ 2) (μ.restrict s) :=
    ((WithLp.sndL 2 ℝ ℝ E).comp_memLp' hf).integrable_norm_pow two_ne_zero
  have hnsq (d : ℝ) : IntegrableOn (fun x => ‖(f x).fst - d‖ ^ 2) s μ :=
    (hfst.sub (memLp_const d)).integrable_norm_pow two_ne_zero
  have hsq (d : ℝ) : IntegrableOn (fun x => ((f x).fst - d) ^ 2) s μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hnsq d
  have havg : (⨍ y in s, f y ∂μ).fst = ⨍ y in s, (f y).fst ∂μ := by
    simp only [setAverage_eq, WithLp.smul_fst]
    congr 1
    exact ((WithLp.fstL 2 ℝ ℝ E).integral_comp_comm (hf.integrable one_le_two)).symm
  simp_rw [hsplit, havg]
  rw [integral_add (hsq _) hsnd, integral_add (hsq c) hsnd]
  gcongr ?_ + _
  simpa only [Real.norm_eq_abs, sq_abs] using
    setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq hs
      (hfst.integrable one_le_two) (hnsq c)

end NormalConstant

section ChangeOfVariables

variable {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : X ≃ᵐ Y} {a : ℝ≥0∞}

/-- If a measurable equivalence `e` pushes `μ` forward to `a • ν`, then the lower integral of
`g ∘ e` over `e ⁻¹' s` with respect to `μ` is `a` times the lower integral of `g` over `s` with
respect to `ν`. -/
theorem setLIntegral_comp_preimage_of_map_eq_smul (he : μ.map e = a • ν) (g : Y → ℝ≥0∞)
    (s : Set Y) : ∫⁻ x in e ⁻¹' s, g (e x) ∂μ = a * ∫⁻ y in s, g y ∂ν := by
  rw [← lintegral_map_equiv, ← e.measurableEmbedding.restrict_map, he, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul]

/-- Averages of nonnegative functions are invariant under a measurable equivalence `e` that pushes
`μ` forward to a positive finite multiple of `ν`. -/
theorem setLAverage_comp_preimage_of_map_eq_smul (he : μ.map e = a • ν) (ha : a ≠ 0)
    (ha' : a ≠ ∞) (g : Y → ℝ≥0∞) (s : Set Y) :
    ⨍⁻ x in e ⁻¹' s, g (e x) ∂μ = ⨍⁻ y in s, g y ∂ν := by
  rw [setLAverage_eq, setLAverage_eq, setLIntegral_comp_preimage_of_map_eq_smul he,
    ← e.map_apply, he, _root_.smul_apply, smul_eq_mul, ENNReal.mul_div_mul_left _ _ ha ha']

/-- If a measurable equivalence `e` pushes `μ` forward to `a • ν`, then the integral of `f ∘ e`
over `e ⁻¹' s` with respect to `μ` is `a.toReal` times the integral of `f` over `s` with respect
to `ν`. -/
theorem setIntegral_comp_preimage_of_map_eq_smul (he : μ.map e = a • ν) (f : Y → F) (s : Set Y) :
    ∫ x in e ⁻¹' s, f (e x) ∂μ = a.toReal • ∫ y in s, f y ∂ν := by
  rw [← setIntegral_map_equiv, he, Measure.restrict_smul, integral_smul_measure]

/-- Averages are invariant under a measurable equivalence `e` that pushes `μ` forward to a
positive finite multiple of `ν`. -/
theorem setAverage_comp_preimage_of_map_eq_smul (he : μ.map e = a • ν) (ha : a ≠ 0)
    (ha' : a ≠ ∞) (f : Y → F) (s : Set Y) :
    ⨍ x in e ⁻¹' s, f (e x) ∂μ = ⨍ y in s, f y ∂ν := by
  have hmeas : μ.real (e ⁻¹' s) = a.toReal * ν.real s := by
    rw [measureReal_def, ← e.map_apply, he, _root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      measureReal_def]
  rw [setAverage_eq, setAverage_eq, setIntegral_comp_preimage_of_map_eq_smul he, hmeas,
    smul_smul, mul_inv_rev, inv_mul_cancel_right₀ (ENNReal.toReal_ne_zero.2 ⟨ha, ha'⟩)]

/-- Mean oscillations are invariant under a measurable equivalence `e` that pushes `μ` forward to
a positive finite multiple of `ν`: the mean oscillation of `f ∘ e` on `e ⁻¹' s` is that of `f`
on `s`. -/
theorem setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul (he : μ.map e = a • ν)
    (ha : a ≠ 0) (ha' : a ≠ ∞) (f : Y → F) (s : Set Y) :
    ⨍⁻ x in e ⁻¹' s, ‖f (e x) - ⨍ z in e ⁻¹' s, f (e z) ∂μ‖ₑ ∂μ =
      ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂ν‖ₑ ∂ν := by
  rw [setAverage_comp_preimage_of_map_eq_smul he ha ha' f s]
  exact setLAverage_comp_preimage_of_map_eq_smul he ha ha' (fun y => ‖f y - ⨍ z in s, f z ∂ν‖ₑ) s

end ChangeOfVariables

section SMulMeasure

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} {a : ℝ≥0∞}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The lower average is unchanged when the measure is multiplied by a positive finite
scalar. -/
@[simp]
theorem laverage_smul_measure (ha : a ≠ 0) (ha' : a ≠ ∞) (g : X → ℝ≥0∞) :
    ⨍⁻ x, g x ∂(a • μ) = ⨍⁻ x, g x ∂μ := by
  -- The identity change of variables reuses the scalar cancellation proved above.
  -- Unfolding refl only normalizes its function and preimage of the whole space.
  simpa [MeasurableEquiv.refl] using
    setLAverage_comp_preimage_of_map_eq_smul (μ := a • μ) (ν := μ)
      (e := MeasurableEquiv.refl X) (by simp [MeasurableEquiv.refl]) ha ha' g Set.univ

/-- The lower average over a set is unchanged when the measure is multiplied by a positive finite
scalar. -/
theorem setLAverage_smul_measure (ha : a ≠ 0) (ha' : a ≠ ∞) (g : X → ℝ≥0∞) (s : Set X) :
    ⨍⁻ x in s, g x ∂(a • μ) = ⨍⁻ x in s, g x ∂μ := by
  simp only [Measure.restrict_smul, laverage_smul_measure ha ha']

/-- The average is unchanged when the measure is multiplied by a positive finite
scalar. -/
@[simp]
theorem average_smul_measure (ha : a ≠ 0) (ha' : a ≠ ∞) (f : X → F) :
    ⨍ x, f x ∂(a • μ) = ⨍ x, f x ∂μ := by
  -- Specialize the same transport identity rather than duplicate its scalar arithmetic;
  -- unfolding refl identifies its function and whole-space preimage with the identity.
  simpa [MeasurableEquiv.refl] using
    setAverage_comp_preimage_of_map_eq_smul (μ := a • μ) (ν := μ)
      (e := MeasurableEquiv.refl X) (by simp [MeasurableEquiv.refl]) ha ha' f Set.univ

/-- The average over a set is unchanged when the measure is multiplied by a positive finite
scalar. -/
theorem setAverage_smul_measure (ha : a ≠ 0) (ha' : a ≠ ∞) (f : X → F) (s : Set X) :
    ⨍ x in s, f x ∂(a • μ) = ⨍ x in s, f x ∂μ := by
  simp only [Measure.restrict_smul, average_smul_measure ha ha']

end SMulMeasure

section Exhaustion

open Filter Topology

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : X → F} {s : Set X} {V : ℕ → Set X}

/-- Along an increasing sequence of sets `V n` whose union contains `s`, the measures of the
pieces `s ∩ V n` converge to the measure of `s`, if it is finite. -/
theorem tendsto_measureReal_inter_of_monotone (hV : Monotone V) (hsV : s ⊆ ⋃ n, V n)
    (hs : μ s ≠ ⊤) : Tendsto (fun n ↦ μ.real (s ∩ V n)) atTop (𝓝 (μ.real s)) := by
  have hunion : ⋃ n, s ∩ V n = s := by rw [← Set.inter_iUnion, Set.inter_eq_left.2 hsV]
  refine (ENNReal.tendsto_toReal hs).comp ?_
  simpa [hunion, Function.comp_def] using
    tendsto_measure_iUnion_atTop (μ := μ) fun m n hmn ↦ Set.inter_subset_inter_right s (hV hmn)

/-- Along an increasing sequence of sets `V n` whose union contains `s`, the averages of a
function integrable on `s` over the pieces `s ∩ V n` converge to its average over `s`, if `s` has
finite measure. -/
theorem tendsto_setAverage_inter_of_monotone (hV : Monotone V) (hsV : s ⊆ ⋃ n, V n)
    (hm : ∀ n, NullMeasurableSet (s ∩ V n) μ) (hs : μ s ≠ ⊤) (hf : IntegrableOn f s μ) :
    Tendsto (fun n ↦ ⨍ x in s ∩ V n, f x ∂μ) atTop (𝓝 (⨍ x in s, f x ∂μ)) := by
  rcases eq_or_ne (μ s) 0 with hs0 | hs0
  · simp [setAverage_eq, measureReal_def, hs0, measure_mono_null Set.inter_subset_left hs0]
  have hunion : ⋃ n, s ∩ V n = s := by rw [← Set.inter_iUnion, Set.inter_eq_left.2 hsV]
  simp only [setAverage_eq]
  refine ((tendsto_measureReal_inter_of_monotone hV hsV hs).inv₀
    (ENNReal.toReal_pos hs0 hs).ne').smul ?_
  simpa [hunion] using tendsto_setIntegral_of_monotone₀ hm
    (fun m n hmn ↦ Set.inter_subset_inter_right s (hV hmn)) (by rwa [hunion])

end Exhaustion

section LargeValue

/-- **Large energy on a small set forces a large density.** If a set `S` of measure less than
`δ / c`, with `c > 0`, carries energy `∫_S f ≥ δ`, then `f` exceeds `c` at some point of `S`. No
integrability, measurability or sign condition on `f` is needed. -/
theorem exists_lt_of_measure_lt_of_le_setIntegral {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} {S : Set α} {δ c : ℝ} (hc : 0 < c)
    (hS : ν S < ENNReal.ofReal (δ / c)) (hδS : δ ≤ ∫ y in S, f y ∂ν) : ∃ y ∈ S, c < f y := by
  have hδ : 0 < δ := (div_pos_iff_of_pos_right hc).1 (ENNReal.ofReal_pos.1 (pos_of_gt hS))
  have hint : IntegrableOn f S ν := by
    by_contra h
    rw [integral_undef h] at hδS
    linarith
  have hν0 : ν S ≠ 0 := fun h ↦ by
    rw [setIntegral_measure_zero _ h] at hδS
    linarith
  have hνS : ν S ≠ ⊤ := (hS.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨y, hy, hle⟩ := exists_setAverage_le hν0 hνS hint
  have hpos : 0 < ν.real S := ENNReal.toReal_pos hν0 hνS
  have hlt : ν.real S * c < δ := by
    rw [← lt_div_iff₀ hc]
    exact ENNReal.toReal_lt_of_lt_ofReal hS
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div] at hle
  refine ⟨y, hy, lt_of_lt_of_le ?_ hle⟩
  rw [lt_div_iff₀ hpos]
  linarith

end LargeValue

section Rpow

/-- If `f ≥ 0` and `(f + δ)^s` is integrable, with `δ ≥ 0` and `s > 0`, then so is `f^s`, and its
average is at most that of `(f + δ)^s`. -/
theorem integrable_and_average_rpow_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {δ s : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ)
    (hf : AEStronglyMeasurable f μ) (hf0 : ∀ᵐ y ∂μ, 0 ≤ f y)
    (hint' : Integrable (fun y => (f y + δ) ^ s) μ) :
    Integrable (fun y => f y ^ s) μ ∧ ⨍ y, f y ^ s ∂μ ≤ ⨍ y, (f y + δ) ^ s ∂μ := by
  have hle : ∀ᵐ y ∂μ, f y ^ s ≤ (f y + δ) ^ s :=
    hf0.mono fun y hy => Real.rpow_le_rpow hy (by linarith) hs.le
  have hint : Integrable (fun y => f y ^ s) μ := by
    refine hint'.mono' (hf.aemeasurable.pow_const s).aestronglyMeasurable ?_
    filter_upwards [hf0, hle] with y hy hyle
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hy _)]
  refine ⟨hint, ?_⟩
  rw [average_eq, average_eq]
  exact smul_le_smul_of_nonneg_left (integral_mono_ae hint hint' hle) (by positivity)

/-- Dominated convergence for the averages of `(f + δ k)^p`, for `f ≥ 0` in `Lᵖ` on a finite
measure space, `0 < p` and `δ k ≥ 0` tending to `0`: `⨍ (f + δ k)^p → ⨍ f^p`. -/
theorem tendsto_average_add_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {p : ℝ} {δ : ℕ → ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hf0 : ∀ᵐ y ∂μ, 0 ≤ f y)
    (hδ0 : ∀ k, 0 ≤ δ k) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ => ⨍ y, (f y + δ k) ^ p ∂μ)
      Filter.atTop (nhds (⨍ y, f y ^ p ∂μ)) := by
  -- Eventually `0 ≤ δ ≤ 1`, so `(f + δ)^p ≤ (f + 1)^p`, which is integrable since `f ∈ Lᵖ`.
  have hbound : Integrable (fun y => (f y + 1) ^ p) μ :=
    (hf.add (memLp_const 1)).integrable_rpow hp
  have hlim : Filter.Tendsto (fun k : ℕ => ∫ y, (f y + δ k) ^ p ∂μ)
      Filter.atTop (nhds (∫ y, f y ^ p ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Filter.Eventually.of_forall fun k => ?_) ?_ hbound ?_
    · exact ((hf.aestronglyMeasurable.aemeasurable.add_const _).pow_const p).aestronglyMeasurable
    · filter_upwards [hδ.eventually (ge_mem_nhds one_pos)] with k hk
      filter_upwards [hf0] with y hy
      have := hδ0 k
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hp.le
    · refine Filter.Eventually.of_forall fun y => ?_
      have hδ' := (tendsto_const_nhds (x := f y)).add hδ
      rw [add_zero] at hδ'
      exact (Real.continuousAt_rpow_const _ p (Or.inr hp.le)).tendsto.comp hδ'
  simp only [average_eq, smul_eq_mul]
  exact hlim.const_mul _

/-- If a nonnegative function in `Lᵠ` of a set of finite positive measure has vanishing average of
its `p`-th power, for `0 < p ≤ q`, then it vanishes almost everywhere on the set. -/
theorem ae_eq_zero_of_setAverage_rpow_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {p : ℝ} {q : ℝ≥0∞} {g : α → ℝ} (hp : 0 < p)
    (hpq : ENNReal.ofReal p ≤ q) (hs0 : μ s ≠ 0) (hs : μ s ≠ ⊤)
    (hg : MemLp g q (μ.restrict s)) (hg0 : ∀ᵐ x ∂μ.restrict s, 0 ≤ g x)
    (havg : ⨍ x in s, g x ^ p ∂μ = 0) : ∀ᵐ x ∂μ.restrict s, g x = 0 := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hint : IntegrableOn (fun x => g x ^ p) s μ := by
    refine ((hg.mono_exponent hpq).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne'
      ENNReal.ofReal_ne_top).congr ?_
    filter_upwards [hg0] with x hx
    rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg hx]
  rw [setAverage_eq, smul_eq_mul, mul_eq_zero, inv_eq_zero] at havg
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (hg0.mono fun x hx => Real.rpow_nonneg hx _) hint).1
    (havg.resolve_left (ENNReal.toReal_pos hs0 hs).ne')
  filter_upwards [hzero, hg0] with x h1 h2
  exact (Real.rpow_eq_zero h2 hp.ne').1 h1

/-- For `f ≥ 0` in `Lᵖ` on a finite measure space and `p > 0`, the average of `f ^ p` is at most
that of `(f + δ) ^ p` for `δ ≥ 0`. -/
theorem average_rpow_le_average_add_const_rpow {α : Type*} [MeasurableSpace α]
    {m : Measure α} [IsFiniteMeasure m] {f : α → ℝ} {p δ : ℝ} (hp : 0 < p)
    (hδ : 0 ≤ δ) (hf : MemLp f (ENNReal.ofReal p) m) (hf0 : ∀ᵐ y ∂m, 0 ≤ f y) :
    ⨍ y, f y ^ p ∂m ≤ ⨍ y, (f y + δ) ^ p ∂m := by
  exact (integrable_and_average_rpow_le hp hδ hf.aestronglyMeasurable hf0
    ((hf.add (memLp_const δ)).integrable_rpow hp)).2

end Rpow

section ContinuousLinearMap

variable {X 𝕜 E F : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- Applying an average of continuous linear maps to a vector is the average of the
applications. -/
theorem _root_.ContinuousLinearMap.average_apply {H : X → E →L[𝕜] F} (hH : Integrable H μ)
    (v : E) : (⨍ y, H y ∂μ) v = ⨍ y, H y v ∂μ := by
  rw [average_eq, average_eq, smul_apply, ContinuousLinearMap.integral_apply hH]

end ContinuousLinearMap

section Product

/-- If two almost everywhere nonnegative functions on `B` have a product of integrals at most
`C μ(B)²`, then the product of their averages over `B` is at most `C`. A function which is not
almost everywhere strongly measurable on `B` has average zero. -/
theorem setAverage_mul_setAverage_le_of_setLIntegral_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {B : Set α} {f₁ f₂ : α → ℝ} {C : NNReal}
    (h₁ : ∀ᵐ x ∂μ.restrict B, 0 ≤ f₁ x) (h₂ : ∀ᵐ x ∂μ.restrict B, 0 ≤ f₂ x)
    (h : (∫⁻ x in B, ENNReal.ofReal (f₁ x) ∂μ) * ∫⁻ x in B, ENNReal.ofReal (f₂ x) ∂μ ≤
      C * μ B ^ 2) :
    (⨍ x in B, f₁ x ∂μ) * (⨍ x in B, f₂ x ∂μ) ≤ C := by
  have havg {f : α → ℝ} (hf : ∀ᵐ x ∂μ.restrict B, 0 ≤ f x)
      (hm : AEStronglyMeasurable f (μ.restrict B)) :
      ⨍ x in B, f x ∂μ = (μ.real B)⁻¹ * (∫⁻ x in B, ENNReal.ofReal (f x) ∂μ).toReal := by
    rw [setAverage_eq, smul_eq_mul, integral_eq_lintegral_of_nonneg_ae hf hm]
  have hzero {f : α → ℝ} (hm : ¬AEStronglyMeasurable f (μ.restrict B)) : ⨍ x in B, f x ∂μ = 0 := by
    rw [setAverage_eq, integral_non_aestronglyMeasurable hm, smul_zero]
  by_cases hm₁ : AEStronglyMeasurable f₁ (μ.restrict B)
  swap
  · rw [hzero hm₁, zero_mul]
    exact C.coe_nonneg
  by_cases hm₂ : AEStronglyMeasurable f₂ (μ.restrict B)
  swap
  · rw [hzero hm₂, mul_zero]
    exact C.coe_nonneg
  by_cases hB : μ B = 0 ∨ μ B = ⊤
  · have hB0 : μ.real B = 0 := by
      rcases hB with hB | hB <;> simp [measureReal_def, hB]
    rw [havg h₁ hm₁, havg h₂ hm₂, hB0]
    simp
  have hB0 : μ B ≠ 0 := fun h0 => hB (Or.inl h0)
  have hBt : μ B ≠ ⊤ := fun ht => hB (Or.inr ht)
  have hBpos : 0 < μ.real B := ENNReal.toReal_pos hB0 hBt
  rw [havg h₁ hm₁, havg h₂ hm₂]
  calc (μ.real B)⁻¹ * (∫⁻ x in B, ENNReal.ofReal (f₁ x) ∂μ).toReal *
        ((μ.real B)⁻¹ * (∫⁻ x in B, ENNReal.ofReal (f₂ x) ∂μ).toReal)
      = (μ.real B)⁻¹ ^ 2 * ((∫⁻ x in B, ENNReal.ofReal (f₁ x) ∂μ) *
          ∫⁻ x in B, ENNReal.ofReal (f₂ x) ∂μ).toReal := by
        rw [ENNReal.toReal_mul]
        ring
    _ ≤ (μ.real B)⁻¹ ^ 2 * ((C : ℝ≥0∞) * μ B ^ 2).toReal := by
        gcongr
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top hBt)
    _ = C := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ← measureReal_def]
        field_simp

end Product

section Approximation

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {u : X → F}

/-- The deviation of `u` from its mean over `T` on `A ⊆ U` is at most that of an approximation
`v`, plus `(1 + μ(U) / μ(T))` times the `L¹(U)` distance from `v` to `u`, for `u` and `v`
integrable on `U`. -/
theorem setLIntegral_enorm_sub_setAverage_le_add_of_integrableOn {U T A : Set X}
    (huU : IntegrableOn u U μ) {v : X → F} (hvU : IntegrableOn v U μ) (hT : T ⊆ U) (hA : A ⊆ U) :
    ∫⁻ x in A, ‖u x - ⨍ y in T, u y ∂μ‖ₑ ∂μ ≤
      (∫⁻ x in U, ‖v x - u x‖ₑ ∂μ) +
        μ U / μ T * ∫⁻ x in U, ‖v x - u x‖ₑ ∂μ +
        ∫⁻ x in A, ‖v x - ⨍ y in T, v y ∂μ‖ₑ ∂μ := by
  set e := ∫⁻ x in U, ‖v x - u x‖ₑ ∂μ
  -- The means over `T` differ by at most `e / μ(T)`.
  have hab : ‖(⨍ y in T, v y ∂μ) - ⨍ y in T, u y ∂μ‖ₑ ≤ e / μ T := by
    rw [← setAverage_fun_sub (hvU.mono_set hT) (huU.mono_set hT)]
    refine (enorm_setAverage_le_setLAverage μ _ T).trans ?_
    rw [setLAverage_eq]
    gcongr
    exact lintegral_mono_set hT
  -- The triangle inequality through `v` and its mean.
  have hdist : AEMeasurable (fun x => ‖v x - u x‖ₑ) (μ.restrict A) :=
    ((hvU.aestronglyMeasurable.sub huU.aestronglyMeasurable).eNorm.mono_measure
      (Measure.restrict_mono hA le_rfl))
  calc ∫⁻ x in A, ‖u x - ⨍ y in T, u y ∂μ‖ₑ ∂μ
      ≤ ∫⁻ x in A, (‖v x - u x‖ₑ + ‖v x - ⨍ y in T, v y ∂μ‖ₑ +
          ‖(⨍ y in T, v y ∂μ) - ⨍ y in T, u y ∂μ‖ₑ) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← eNorm_neg (v x - u x)]
        refine le_of_eq_of_le ?_
          ((eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _))
        congr 1
        abel
    _ = ∫⁻ x in A, ‖v x - u x‖ₑ ∂μ + ∫⁻ x in A, ‖v x - ⨍ y in T, v y ∂μ‖ₑ ∂μ +
          ‖(⨍ y in T, v y ∂μ) - ⨍ y in T, u y ∂μ‖ₑ * μ A := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left' hdist,
          setLIntegral_const]
    _ ≤ e + ∫⁻ x in A, ‖v x - ⨍ y in T, v y ∂μ‖ₑ ∂μ + e / μ T * μ U := by
        gcongr
        exact lintegral_mono_set hA
    _ = e + μ U / μ T * e + ∫⁻ x in A, ‖v x - ⨍ y in T, v y ∂μ‖ₑ ∂μ := by
        simp only [div_eq_mul_inv]
        ring

end Approximation

section Subsingleton

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {u : X → F} {S : Set X}

/-- On a subsingleton domain a function is constant, so its deviation from its mean over any set
`S` of finite positive measure vanishes. -/
theorem enorm_sub_setAverage_eq_zero_of_subsingleton [Subsingleton X] (x : X)
    (hS₀ : μ S ≠ 0) (hS_top : μ S ≠ ∞) : ‖u x - ⨍ y in S, u y ∂μ‖ₑ = 0 := by
  have hu : u = fun _ => u x := funext fun y => congrArg u (Subsingleton.elim y x)
  rw [hu, setAverage_const hS₀ hS_top, sub_self, eNorm_zero]

end Subsingleton

end TauCeti

namespace ConvexOn

open _root_.MeasureTheory Set Filter Topology

/-- **Jensen's inequality for a monotone function convex on a half-line.** For a finite nonzero
measure `μ`, an almost everywhere `a ≤ g`, and a function `Φ` that is convex and monotone
on `[a, ∞)`, if `g` and `Φ ∘ g` are integrable then `Φ` of the average of `g` is at most the
average of `Φ ∘ g`. -/
theorem map_average_le_of_monotoneOn_Ici {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {a : ℝ} {g : α → ℝ} {Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ (Ici a) Φ) (hΦm : MonotoneOn Φ (Ici a)) (hg : ∀ᵐ x ∂μ, a ≤ g x)
    (hgi : Integrable g μ) (hΦi : Integrable (fun x ↦ Φ (g x)) μ) :
    Φ (⨍ x, g x ∂μ) ≤ ⨍ x, Φ (g x) ∂μ :=
  hΦ.map_average_le (hΦ.continuousOn_Ici_of_monotoneOn hΦm) isClosed_Ici hg hgi hΦi

end ConvexOn

end
end


/- Source TauCeti.Analysis.SpecialFunctions.Pow.Integral, input SHA256 0e5fb1ef146e0c038cd3b6e1f536eb1ded0a46363813e19a998634caae693c15 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/




-- `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals` is imported privately: it supplies
-- `not_integrableOn_Ioi_rpow`, used only inside the proof of
-- `TauCeti.lintegral_ofReal_rpow_Ioi`.

-- `Mathlib.Analysis.SpecialFunctions.Integrals.Basic` is imported privately: it supplies the
-- interval integral of `t ^ s`, used only inside the proof of
-- `TauCeti.lintegral_ofReal_rpow_Ioo`.

-- `TauCeti.MeasureTheory.Integral.Average` is imported privately: it supplies
-- `setLIntegral_comp_preimage_of_map_eq_smul`, used only inside the proof of
-- `TauCeti.setLIntegral_comp_mul_left_mul_rpow`.


/-!
# Lower integrals of a real power, and the layer cake formula in `ℝ≥0∞`

This file collects the two lower integrals of `t ↦ t ^ s` on a half-line that the real
interpolation method needs, and uses them to transport Mathlib's layer cake formula from
real-valued to `ℝ≥0∞`-valued functions.

For `-1 < s` the function `t ↦ t ^ s` is integrable near `0` and not integrable near `∞`, and the
two computations below are the two halves of that dichotomy:
`TauCeti.lintegral_ofReal_rpow_Ioo` evaluates `∫⁻ t in (0, a), t ^ s` to the expected
antiderivative for such an `s`, while `TauCeti.lintegral_ofReal_rpow_Ioi` records that
`∫⁻ t in (0, ∞), t ^ s` diverges — the latter for *every* exponent `s`, since a power that is
integrable at the origin is not integrable at infinity and conversely.

`TauCeti.lintegral_indicator_ofReal_rpow_Ioi` packages the two together as the single formula the
real interpolation method uses: the integral over `(0, ∞)` of `t ^ s` cut off at the height where
`c * t` reaches a threshold `a : ℝ≥0∞`, which is the finite antiderivative when `a` is finite and
`∞` when it is not.

`TauCeti.lintegral_indicator_le_ofReal_rpow_Ioi` is the companion over the complementary region,
where `c * t` has already passed the threshold. There the roles of the two endpoints are
exchanged: the integral converges at infinity and diverges at the origin, so the exponent range is
`s < -1` and the value is `∞` exactly when the threshold is `0`. The two together are what the
real interpolation method between two finite exponents integrates against, the first for the part
of a function above a height and the second for the part below it.
`TauCeti.lintegral_indicator_ofReal_mul_rpow_lt_le` and
`TauCeti.lintegral_indicator_le_ofReal_mul_rpow_le` bound the same two integrals when the linear
threshold `c * t` is replaced by a power `c * t ^ γ` of either sign; this is the height at which
off-diagonal interpolation splits a function.

The layer cake formula `∫⁻ u ^ p = p * ∫⁻ t in (0, ∞), ν {u > t} * t ^ (p - 1)` is in Mathlib as
`MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`, but only for a nonnegative *real-valued*
`u`. Analysis in `ℝ≥0∞` — where the operators of interpolation theory naturally land, since a
supremum of averages such as the Hardy–Littlewood maximal function is defined without any
finiteness hypothesis — needs the version for `u : β → ℝ≥0∞`, which is
`TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul` below. The superlevel sets there are cut
at the `ℝ≥0∞`-valued threshold `ENNReal.ofReal t`, which is what distinguishes the statement from
Mathlib's.

The passage between the two is by `ENNReal.toReal`, which is faithful exactly where `u` is finite.
Where `u = ∞` on a set of positive measure both sides are `∞`: the left because `u ^ p = ∞`
there, and the right because every superlevel set then has measure at least that of `{u = ∞}`,
and `∫⁻ t in (0, ∞), t ^ (p - 1)` diverges. That is where `TauCeti.lintegral_ofReal_rpow_Ioi` is
used, and it is why the statement needs no finiteness hypothesis on `u`.

Finally, for `γ > 1` and a height `K > 0`, the primitive of `γ (min (t⁺, K)) ^ (γ - 1)` is a `C¹`
function with bounded derivative that agrees with `t ^ γ` on `[0, K]`. Composing a Sobolev
function with it is the standard way to raise a truncated positive part to the power `γ` without
leaving the Sobolev space.

## Main declarations

* `TauCeti.lintegral_ofReal_rpow_Ioo`: `∫⁻ t in (0, a), t ^ s = a ^ (s + 1) / (s + 1)` for
  `-1 < s` and `0 ≤ a`.
* `TauCeti.lintegral_ofReal_pow_Ioo`: `∫⁻ t in (0, a), t ^ k = a ^ (k + 1) / (k + 1)` for a natural
  number `k` and `0 ≤ a`.
* `TauCeti.lintegral_ofReal_rpow_Ioi`: `∫⁻ t in (0, ∞), t ^ s = ∞`, for every `s`.
* `TauCeti.lintegral_ofReal_rpow_Ioi_of_lt`: `∫⁻ t in (c, ∞), t ^ s = -c ^ (s + 1) / (s + 1)` for
  `s < -1` and `0 < c`.
* `TauCeti.lintegral_indicator_ofReal_rpow_Ioi`: the same integral truncated at the height where
  `c * t` reaches `a : ℝ≥0∞`, evaluated to `c ^ (-(s + 1)) / (s + 1) * a ^ (s + 1)`.
* `TauCeti.lintegral_indicator_le_ofReal_rpow_Ioi`: the integral over the complementary region,
  where `c * t` is at least `a`, evaluated to `c ^ (-(s + 1)) / (-(s + 1)) * a ^ (s + 1)` for
  `s < -1`.
* `TauCeti.lintegral_indicator_ofReal_mul_rpow_lt_le` and
  `TauCeti.lintegral_indicator_le_ofReal_mul_rpow_le`: the same two integrals cut off by the power
  threshold `c * t ^ γ` instead of `c * t`, for either sign of `γ`.
* `TauCeti.setLIntegral_Ioi_rpow_mul_ite_le`: an upper bound for the kernel `t ^ (-s - 1)`
  restricted by a linear threshold, with constant and linear weights.

* `TauCeti.setLIntegral_Ioo_mul_rpow_le_inv_two_mul_add`: the rescaling step of a good-`λ`
  estimate, bounding `∫₀ᴺ m(t) t^(p-1) dt` by half of itself plus a layer cake integral.
* `TauCeti.setLIntegral_Ioc_ite_rpow_le`: an upper-tail bound for a negative power restricted by
  a linear threshold.
* `TauCeti.setLIntegral_Ioc_rpow_mul_ite_le`: the same bound with constant and linear weights.
* `TauCeti.setLIntegral_comp_mul_left_mul_rpow`: the substitution `t = c s` in a lower integral
  against the weight `t ^ q`.
* `TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul`: the layer cake formula for an
  `ℝ≥0∞`-valued function.
* `TauCeti.lintegral_rpow_le_of_measure_lt_le_rpow_mul`: a power tail bound
  `ν {u > t} ≤ t ^ (-ε) W` above a level `m` bounds `∫⁻ u ^ p` for `p < ε`.
* `TauCeti.exists_contDiff_deriv_eq_rpow`: a `C¹` primitive of `γ (min (t⁺, K)) ^ (γ - 1)` with
  bounded derivative, vanishing on `(-∞, 0]` and dominating `(min (t⁺, K)) ^ γ`.
* `TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top`: a function with finite positive
  power integral is carried by a σ-finite part of the measure.

## References

* L. Grafakos, *Classical Fourier Analysis*, Proposition 1.1.4.
-/

section

namespace TauCeti

open _root_.MeasureTheory Set
open scoped ENNReal

variable {s : ℝ}

/-- The lower integral of `t ^ s` over a bounded interval `(0, a)`, for `-1 < s` and `0 ≤ a`: the
power is integrable at the origin and the value is the expected antiderivative.

Nonnegativity of `a` is needed: for `a < 0` the interval is empty while `a ^ (s + 1)`, a real power
at a negative base, need not vanish. -/
theorem lintegral_ofReal_rpow_Ioo (hs : -1 < s) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (a ^ (s + 1) / (s + 1)) := by
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => t ^ s) (Ioo 0 a) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := a) hs
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha] at h
    exact h.mono_set Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) a)] fun t : ℝ => t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le s
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl hs), Real.zero_rpow hs1.ne',
    sub_zero]

/-- The lower integral of `t ^ k` over `(0, a)` for a natural exponent `k` is
`a ^ (k + 1) / (k + 1)`: the natural-exponent case of `TauCeti.lintegral_ofReal_rpow_Ioo`. -/
theorem lintegral_ofReal_pow_Ioo (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ k) =
      ENNReal.ofReal (a ^ (k + 1) / (k + 1)) := by
  have h := lintegral_ofReal_rpow_Ioo (s := k) (by linarith [k.cast_nonneg (α := ℝ)]) ha
  have ha' : a ^ ((k : ℝ) + 1) = a ^ (k + 1) := by exact_mod_cast Real.rpow_natCast a (k + 1)
  simp_rw [Real.rpow_natCast] at h
  rw [h, ha']

/-- The lower integral of `t ^ s` over `(0, ∞)` diverges, for every exponent `s`: the power fails
to be integrable at the origin or at infinity, according as `s ≤ -1` or `-1 < s`. -/
theorem lintegral_ofReal_rpow_Ioi (s : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) = ∞ := by
  by_contra hne
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ => t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg ht.le s
  exact not_integrableOn_Ioi_rpow s
    ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).1 hne)

/-- The lower integral of `t ^ s` over a half-line `(c, ∞)`, for `s < -1` and `0 < c`: the power
is integrable at infinity and the value is `-c ^ (s + 1) / (s + 1)`, as for the Bochner integral
`integral_Ioi_rpow_of_lt`. -/
theorem lintegral_ofReal_rpow_Ioi_of_lt (hs : s < -1) {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (-c ^ (s + 1) / (s + 1)) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi c)] fun t : ℝ => t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hc.trans ht).le s
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hs hc) hnn,
    integral_Ioi_rpow_of_lt hs hc]

/-- **A finite threshold on `c * t` cuts `(0, ∞)` down to a bounded interval.** For `0 < c` and
`a ≠ ∞`, the indicator of `{t | ENNReal.ofReal (c * t) < a}` agrees at every positive `t` with the
indicator of `(0, a.toReal / c)`, whatever the integrand. -/
private theorem indicator_ofReal_mul_lt_eq_indicator_Ioo {a : ℝ≥0∞} (ha : a ≠ ∞) {c : ℝ}
    (hc : 0 < c) (f : ℝ → ℝ≥0∞) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    {t : ℝ | ENNReal.ofReal (c * t) < a}.indicator f t =
      (Ioo (0 : ℝ) (a.toReal / c)).indicator f t := by
  have ht' : (0 : ℝ) < t := ht
  have hiff : t ∈ {t : ℝ | ENNReal.ofReal (c * t) < a} ↔ t ∈ Ioo (0 : ℝ) (a.toReal / c) := by
    rw [Set.mem_ofPred, Set.mem_Ioo, ENNReal.ofReal_lt_iff_lt_toReal (by positivity) ha,
      lt_div_iff₀ hc, mul_comm c t]
    exact ⟨fun h => ⟨ht', h⟩, fun h => h.2⟩
  simp only [Set.indicator_apply, hiff]

/-- The lower integral of `t ^ s` over `(0, ∞)`, truncated at the height where `c * t` reaches a
threshold `a : ℝ≥0∞`: for `-1 < s` and `0 < c`,

`∫⁻ t in (0, ∞), [c * t < a] * t ^ s = c ^ (-(s + 1)) / (s + 1) * a ^ (s + 1)`.

For a finite `a` the cut-off makes this the integral over `(0, a / c)` evaluated by
`TauCeti.lintegral_ofReal_rpow_Ioo`; for `a = ∞` the cut-off is vacuous and both sides are `∞`, by
`TauCeti.lintegral_ofReal_rpow_Ioi`. This is the inner integral of the real interpolation method,
where `a` is the value of the function being interpolated at a point. -/
theorem lintegral_indicator_ofReal_rpow_Ioi (hs : -1 < s) {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal (c * t) < a}.indicator (fun t => ENNReal.ofReal (t ^ s)) t =
      ENNReal.ofReal (c ^ (-(s + 1)) / (s + 1)) * a ^ (s + 1) := by
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hconst : (0 : ℝ) < c ^ (-(s + 1)) / (s + 1) := by positivity
  rcases eq_or_ne a ∞ with rfl | ha
  · -- The cut-off is vacuous and the integral diverges.
    have hmem : ∀ t : ℝ, t ∈ {t : ℝ | ENNReal.ofReal (c * t) < ∞} := fun t =>
      Set.mem_ofPred.2 ENNReal.ofReal_lt_top
    rw [setLIntegral_congr_fun measurableSet_Ioi
        (fun t _ => Set.indicator_of_mem (hmem t) _),
      lintegral_ofReal_rpow_Ioi, ENNReal.top_rpow_of_pos hs1,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hconst).ne']
  rcases eq_or_ne a 0 with rfl | ha0
  · -- The cut-off is empty and both sides vanish.
    simp [ENNReal.zero_rpow_of_pos hs1]
  rw [setLIntegral_congr_fun measurableSet_Ioi
    (fun t ht => indicator_ofReal_mul_lt_eq_indicator_Ioo ha hc _ ht)]
  -- abbreviate only now: `set` folds `a.toReal`, which the cut-off lemma above spells out
  set b : ℝ := a.toReal
  have hb0 : 0 < b := ENNReal.toReal_pos ha0 ha
  have hab : a = ENNReal.ofReal b := (ENNReal.ofReal_toReal ha).symm
  -- The elementary real identity behind the constant `c ^ (-(s + 1))`.
  have hreal : (b / c) ^ (s + 1) / (s + 1) = c ^ (-(s + 1)) / (s + 1) * b ^ (s + 1) := by
    have hcp : c ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    rw [Real.div_rpow hb0.le hc.le, Real.rpow_neg hc.le]
    field_simp
  rw [lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
    lintegral_ofReal_rpow_Ioo hs (by positivity), hab,
    ENNReal.ofReal_rpow_of_nonneg hb0.le hs1.le, ← ENNReal.ofReal_mul hconst.le, hreal]

/-- **A threshold already passed by `c * t` cuts `(0, ∞)` down to a half-line.** For `0 < c` and
`a ≠ ∞`, the indicator of `{t | a ≤ ENNReal.ofReal (c * t)}` agrees at every positive `t` with the
indicator of `[a.toReal / c, ∞)`, whatever the integrand. -/
private theorem indicator_le_ofReal_mul_eq_indicator_Ici {a : ℝ≥0∞} (ha : a ≠ ∞) {c : ℝ}
    (hc : 0 < c) (f : ℝ → ℝ≥0∞) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    {t : ℝ | a ≤ ENNReal.ofReal (c * t)}.indicator f t =
      (Ici (a.toReal / c)).indicator f t := by
  have ht' : (0 : ℝ) < t := ht
  have hiff : t ∈ {t : ℝ | a ≤ ENNReal.ofReal (c * t)} ↔ t ∈ Ici (a.toReal / c) := by
    rw [Set.mem_ofPred, Set.mem_Ici,
      ENNReal.le_ofReal_iff_toReal_le ha (by positivity), div_le_iff₀ hc, mul_comm c t]
  simp only [Set.indicator_apply, hiff]

/-- The lower integral of `t ^ s` over `(0, ∞)`, restricted to the heights at which `c * t` has
already reached a threshold `a : ℝ≥0∞`: for `s < -1` and `0 < c`,

`∫⁻ t in (0, ∞), [a ≤ c * t] * t ^ s = c ^ (-(s + 1)) / (-(s + 1)) * a ^ (s + 1)`.

For a nonzero `a` this is the convergent tail integral over `[a / c, ∞)`; for `a = 0` the
restriction is vacuous and both sides are `∞`, by `TauCeti.lintegral_ofReal_rpow_Ioi`, while for
`a = ∞` the region is empty and both sides vanish. This is the inner integral that the real
interpolation method pairs with the part of a function *below* the height `c * t`, the exponent
range `s < -1` being the one in which the power is integrable at infinity; the complementary
region is `TauCeti.lintegral_indicator_ofReal_rpow_Ioi`. -/
theorem lintegral_indicator_le_ofReal_rpow_Ioi (hs : s < -1) {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | a ≤ ENNReal.ofReal (c * t)}.indicator (fun t => ENNReal.ofReal (t ^ s)) t =
      ENNReal.ofReal (c ^ (-(s + 1)) / (-(s + 1))) * a ^ (s + 1) := by
  have hs1 : s + 1 < 0 := by linarith
  have hs1' : (0 : ℝ) < -(s + 1) := by linarith
  have hconst : (0 : ℝ) < c ^ (-(s + 1)) / (-(s + 1)) := by positivity
  rcases eq_or_ne a ∞ with rfl | ha
  · -- No positive `t` reaches the threshold, and `∞ ^ (s + 1) = 0`.
    have hempty : ∀ t : ℝ, t ∉ {t : ℝ | (∞ : ℝ≥0∞) ≤ ENNReal.ofReal (c * t)} := fun t ht =>
      absurd (top_le_iff.1 ht) ENNReal.ofReal_ne_top
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (fun t _ => Set.indicator_of_notMem (hempty t) _)]
    simp [ENNReal.top_rpow_of_neg hs1]
  rcases eq_or_ne a 0 with rfl | ha0
  · -- Every positive `t` reaches the threshold, and the integral diverges at the origin.
    have hall : ∀ t : ℝ, t ∈ {t : ℝ | (0 : ℝ≥0∞) ≤ ENNReal.ofReal (c * t)} := fun _ =>
      Set.mem_ofPred.2 zero_le
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun t _ => Set.indicator_of_mem (hall t) _),
      lintegral_ofReal_rpow_Ioi, ENNReal.zero_rpow_of_neg hs1,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hconst).ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi
    (fun t ht => indicator_le_ofReal_mul_eq_indicator_Ici ha hc _ ht)]
  -- abbreviate only now: `set` folds `a.toReal`, which the cut-off lemma above spells out
  set b : ℝ := a.toReal
  have hb0 : 0 < b := ENNReal.toReal_pos ha0 ha
  have hbc : 0 < b / c := by positivity
  have hab : a = ENNReal.ofReal b := (ENNReal.ofReal_toReal ha).symm
  -- The elementary real identity behind the constant `c ^ (-(s + 1))`.
  have hreal : -(b / c) ^ (s + 1) / (s + 1) = c ^ (-(s + 1)) / (-(s + 1)) * b ^ (s + 1) := by
    have hcp : c ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    rw [Real.div_rpow hb0.le hc.le, Real.rpow_neg hc.le]
    field_simp
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Set.inter_eq_self_of_subset_left (Set.Ici_subset_Ioi.2 hbc),
    ← setLIntegral_congr Ioi_ae_eq_Ici, lintegral_ofReal_rpow_Ioi_of_lt hs hbc, hreal, hab,
    ENNReal.ofReal_rpow_of_pos hb0, ← ENNReal.ofReal_mul hconst.le]

/-- At a positive `t`, the power threshold `c * t ^ γ` is the `γ`-th power of the linear threshold
`c ^ γ⁻¹ * t`. -/
private theorem ofReal_mul_rpow_eq_ofReal_mul_rpow {c γ t : ℝ} (hc : 0 < c) (hγ : γ ≠ 0)
    (ht : 0 < t) : ENNReal.ofReal (c * t ^ γ) = ENNReal.ofReal (c ^ γ⁻¹ * t) ^ γ := by
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by positivity) ht.le,
    Real.rpow_inv_rpow hc.le hγ]

/-- Two cut-offs that agree at every positive `t` give the same integral over `(0, ∞)`. -/
private theorem setLIntegral_Ioi_indicator_congr {S S' : Set ℝ}
    (h : ∀ t : ℝ, 0 < t → (t ∈ S ↔ t ∈ S')) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), S.indicator g t = ∫⁻ t in Ioi (0 : ℝ), S'.indicator g t :=
  setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
    by_cases hS : t ∈ S
    · rw [indicator_of_mem hS, indicator_of_mem ((h t ht).1 hS)]
    · rw [indicator_of_notMem hS, indicator_of_notMem (mt (h t ht).2 hS)]

/-- The constant and the power of the level produced by the linear threshold `c ^ γ⁻¹ * t` and the
level `a ^ γ⁻¹`, rewritten in terms of `c` and `a`. -/
private theorem ofReal_rpow_inv_mul_rpow_inv_rpow {c γ : ℝ} (hc : 0 < c) (k : ℝ) (a : ℝ≥0∞) :
    ENNReal.ofReal ((c ^ γ⁻¹) ^ (-(s + 1)) / k) * (a ^ γ⁻¹) ^ (s + 1) =
      ENNReal.ofReal (c ^ (-((s + 1) / γ)) / k) * a ^ ((s + 1) / γ) := by
  have h₁ : γ⁻¹ * -(s + 1) = -((s + 1) / γ) := by ring
  have h₂ : γ⁻¹ * (s + 1) = (s + 1) / γ := by ring
  rw [← Real.rpow_mul hc.le, ← ENNReal.rpow_mul, h₁, h₂]

/-- The lower integral of `t ^ s` over `(0, ∞)`, cut off where the power threshold `c * t ^ γ`
stays below a level `a : ℝ≥0∞`. For `0 < c` and `(s + 1) / γ > 0`,

`∫⁻ t in (0, ∞), [c * t ^ γ < a] * t ^ s ≤ c ^ (-(s + 1) / γ) / |s + 1| * a ^ ((s + 1) / γ)`.

For `γ > 0` the cut-off is the interval `(0, (a / c) ^ (1 / γ))` and `s > -1`; for `γ < 0` it is
the half-line beyond that point and `s < -1`. The case `γ = 1` is
`TauCeti.lintegral_indicator_ofReal_rpow_Ioi`. -/
theorem lintegral_indicator_ofReal_mul_rpow_lt_le {c γ : ℝ} (hc : 0 < c)
    (hsγ : 0 < (s + 1) / γ) (a : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal (c * t ^ γ) < a}.indicator (fun t => ENNReal.ofReal (t ^ s)) t ≤
      ENNReal.ofReal (c ^ (-((s + 1) / γ)) / |s + 1|) * a ^ ((s + 1) / γ) := by
  have hγ : γ ≠ 0 := by rintro rfl; simp at hsγ
  have hc' : 0 < c ^ γ⁻¹ := Real.rpow_pos_of_pos hc _
  rw [← ofReal_rpow_inv_mul_rpow_inv_rpow hc]
  rcases hγ.lt_or_gt with hγ | hγ
  · -- For `γ < 0` the cut-off is a half-line, where `s < -1`.
    have hs : s + 1 < 0 := by
      by_contra! h
      exact (div_nonpos_of_nonneg_of_nonpos h hγ.le).not_gt hsγ
    rw [setLIntegral_Ioi_indicator_congr (S' := {t | a ^ γ⁻¹ < ENNReal.ofReal (c ^ γ⁻¹ * t)})
      (fun t ht => by simp only [mem_ofPred_eq, ofReal_mul_rpow_eq_ofReal_mul_rpow hc hγ.ne ht,
        ENNReal.rpow_inv_lt_iff_of_neg hγ]), abs_of_neg hs,
      ← lintegral_indicator_le_ofReal_rpow_Ioi (by linarith) hc']
    exact lintegral_mono fun t => indicator_le_indicator_of_subset
      (ofPred_subset_ofPred.2 fun _ h => h.le)
      (fun _ => zero_le) t
  · -- For `γ > 0` the cut-off is a bounded interval, where `s > -1`.
    have hs : 0 < s + 1 := by
      by_contra! h
      exact (div_nonpos_of_nonpos_of_nonneg h hγ.le).not_gt hsγ
    rw [setLIntegral_Ioi_indicator_congr (S' := {t | ENNReal.ofReal (c ^ γ⁻¹ * t) < a ^ γ⁻¹})
      (fun t ht => by simp only [mem_ofPred_eq, ofReal_mul_rpow_eq_ofReal_mul_rpow hc hγ.ne' ht,
        ENNReal.lt_rpow_inv_iff hγ]), abs_of_pos hs,
      lintegral_indicator_ofReal_rpow_Ioi (by linarith) hc']

/-- The lower integral of `t ^ s` over `(0, ∞)`, cut off where the power threshold `c * t ^ γ`
has reached a level `a : ℝ≥0∞`. For `0 < c` and `(s + 1) / γ < 0`,

`∫⁻ t in (0, ∞), [a ≤ c * t ^ γ] * t ^ s ≤ c ^ (-(s + 1) / γ) / |s + 1| * a ^ ((s + 1) / γ)`.

This is the region complementary to `TauCeti.lintegral_indicator_ofReal_mul_rpow_lt_le`; the case
`γ = 1` is `TauCeti.lintegral_indicator_le_ofReal_rpow_Ioi`. -/
theorem lintegral_indicator_le_ofReal_mul_rpow_le {c γ : ℝ} (hc : 0 < c)
    (hsγ : (s + 1) / γ < 0) (a : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | a ≤ ENNReal.ofReal (c * t ^ γ)}.indicator (fun t => ENNReal.ofReal (t ^ s)) t ≤
      ENNReal.ofReal (c ^ (-((s + 1) / γ)) / |s + 1|) * a ^ ((s + 1) / γ) := by
  have hγ : γ ≠ 0 := by rintro rfl; simp at hsγ
  have hc' : 0 < c ^ γ⁻¹ := Real.rpow_pos_of_pos hc _
  rw [← ofReal_rpow_inv_mul_rpow_inv_rpow hc]
  rcases hγ.lt_or_gt with hγ | hγ
  · -- For `γ < 0` the region is a bounded interval, where `s > -1`. It differs from the strict
    -- cut-off only at the single point where `c ^ γ⁻¹ * t` equals the level.
    have hs : 0 < s + 1 := by
      by_contra! h
      exact (div_nonneg_of_nonpos h hγ.le).not_gt hsγ
    rw [setLIntegral_Ioi_indicator_congr (S' := {t | ENNReal.ofReal (c ^ γ⁻¹ * t) ≤ a ^ γ⁻¹})
      (fun t ht => by simp only [mem_ofPred_eq, ofReal_mul_rpow_eq_ofReal_mul_rpow hc hγ.ne ht,
        ENNReal.le_rpow_inv_iff_of_neg hγ]), abs_of_pos hs,
      ← lintegral_indicator_ofReal_rpow_Ioi (by linarith) hc']
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Measure.ae_ne volume ((a ^ γ⁻¹).toReal / c ^ γ⁻¹))] with t ht hne
    simp only [indicator_apply, mem_ofPred_eq]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · refine absurd ?_ hne
      have heq : ENNReal.ofReal (c ^ γ⁻¹ * t) = a ^ γ⁻¹ := le_antisymm h₁ (not_lt.1 h₂)
      rw [← heq, ENNReal.toReal_ofReal (mul_pos hc' ht).le]
      field_simp
    · exact zero_le
    · exact le_rfl
  · -- For `γ > 0` the region is a half-line, where `s < -1`.
    have hs : s + 1 < 0 := by
      by_contra! h
      exact (div_nonneg h hγ.le).not_gt hsγ
    rw [setLIntegral_Ioi_indicator_congr (S' := {t | a ^ γ⁻¹ ≤ ENNReal.ofReal (c ^ γ⁻¹ * t)})
      (fun t ht => by simp only [mem_ofPred_eq, ofReal_mul_rpow_eq_ofReal_mul_rpow hc hγ.ne' ht,
        ENNReal.rpow_inv_le_iff hγ]), abs_of_neg hs,
      lintegral_indicator_le_ofReal_rpow_Ioi (by linarith) hc']

/-- The kernel `t ^ (-s - 1)`, integrated against the weight `a * r` over those `t ∈ (0, ∞)` with
`r ≤ t * D`, is at most `D ^ s / s * a * r ^ (1 - s)`, for `0 < s` and `0 ≤ r`. For `0 < D` and
`0 < r` the region is the half-line `[r / D, ∞)` and the bound is attained, the tail integral
`∫_{r / D}^∞ t ^ (-s - 1) dt` being `D ^ s r ^ (-s) / s`; for `D ≤ 0` and `0 < r` the region is
empty. For `r = 0` the weight `a * r` vanishes, so the integral is `0`. -/
theorem setLIntegral_Ioi_rpow_mul_ite_le (hs : 0 < s) (a : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) (D : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-s - 1)) *
        (a * if r ≤ t * D then ENNReal.ofReal r else 0) ≤
      ENNReal.ofReal (D ^ s / s) * (a * ENNReal.ofReal r ^ (1 - s)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rcases le_or_gt D 0 with hD | hD
  · -- No positive `t` reaches the threshold.
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun t (ht : 0 < t) => by
      simp [show ¬r ≤ t * D by nlinarith]]
    simp
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-s - 1)) *
      (a * if r ≤ t * D then ENNReal.ofReal r else 0) = a * ENNReal.ofReal r *
        {t : ℝ | ENNReal.ofReal r ≤ ENNReal.ofReal (D * t)}.indicator
          (fun t => ENNReal.ofReal (t ^ (-s - 1))) t := fun t _ => by
    simp only [indicator_apply, mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff', hr.not_ge, or_false,
      mul_comm D t]
    split_ifs <;> ring
  have hmeas : Measurable ({t : ℝ | ENNReal.ofReal r ≤ ENNReal.ofReal (D * t)}.indicator
      fun t => ENNReal.ofReal (t ^ (-s - 1))) :=
    (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-s - 1))).indicator
      (measurableSet_le measurable_const (by fun_prop))
  -- Evaluate the integral with the tail-integral formula.
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_const_mul _ hmeas,
    lintegral_indicator_le_ofReal_rpow_Ioi (by linarith) hD]
  -- What remains is algebra; splitting `r ^ (1 - s)` needs `r ≠ 0, ∞` in `ℝ≥0∞`.
  have hsplit : ENNReal.ofReal r ^ (1 - s) = ENNReal.ofReal r * ENNReal.ofReal r ^ (-s) := by
    rw [sub_eq_add_neg, ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top,
      ENNReal.rpow_one]
  simp only [sub_add_cancel, neg_neg, hsplit]
  exact le_of_eq (by ring)

/-- Substituting `t = c s`, for `c > 0`, in a lower integral against the weight `t ^ q` over a set
of nonnegative reals: the weight is homogeneous of degree `q`, so the substitution costs the factor
`c ^ (-(q + 1))`. Here `T` is the preimage of `S` under `s ↦ c s`. -/
theorem setLIntegral_comp_mul_left_mul_rpow (g : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c)
    {S T : Set ℝ} (hT : MeasurableSet T) (hST : ∀ s, s ∈ T ↔ c * s ∈ S) (hT0 : T ⊆ Ici 0)
    (q : ℝ) :
    ∫⁻ s in T, g (c * s) * ENNReal.ofReal (s ^ q) =
      ENNReal.ofReal (c ^ (-(q + 1))) * ∫⁻ t in S, g t * ENNReal.ofReal (t ^ q) := by
  set e := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  set G : ℝ → ℝ≥0∞ := fun t => g t * ENNReal.ofReal (t ^ q)
  have he : volume.map e = ENNReal.ofReal |c⁻¹| • volume := Real.map_volume_mul_left hc.ne'
  have h : ∫⁻ s in e ⁻¹' S, G (e s) = ENNReal.ofReal |c⁻¹| * ∫⁻ t in S, G t :=
    setLIntegral_comp_preimage_of_map_eq_smul he G S
  have hT' : e ⁻¹' S = T := by
    ext s
    exact (hST s).symm
  rw [hT'] at h
  simp only [e, G, Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulLeft₀, abs_inv,
    abs_of_pos hc] at h
  have hcongr : ∫⁻ s in T, g (c * s) * ENNReal.ofReal ((c * s) ^ q) =
      ∫⁻ s in T, ENNReal.ofReal (c ^ q) * (g (c * s) * ENNReal.ofReal (s ^ q)) :=
    setLIntegral_congr_fun hT fun s hs => by
      rw [Real.mul_rpow hc.le (hT0 hs), ENNReal.ofReal_mul (Real.rpow_nonneg hc.le q)]
      ring
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have hinv : ENNReal.ofReal (c ^ (-q)) * ENNReal.ofReal (c ^ q) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hc]
    simp
  calc ∫⁻ s in T, g (c * s) * ENNReal.ofReal (s ^ q)
      = ENNReal.ofReal (c ^ (-q)) *
          (ENNReal.ofReal (c ^ q) * ∫⁻ s in T, g (c * s) * ENNReal.ofReal (s ^ q)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = ENNReal.ofReal (c ^ (-q)) * ENNReal.ofReal c⁻¹ *
          ∫⁻ t in S, g t * ENNReal.ofReal (t ^ q) := by
        rw [h, mul_assoc]
    _ = ENNReal.ofReal (c ^ (-(q + 1))) * ∫⁻ t in S, g t * ENNReal.ofReal (t ^ q) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_neg_one, ← Real.rpow_add hc,
          neg_add]

/-- The rescaling step of the truncated Fefferman–Stein estimate. If `m (2 s)` is bounded by the
good-`λ` inequality `K γ m s + σ (γ s)`, with `2^p K γ = 1 / 2` and `σ` measurable, then
substituting `t = 2 s` bounds `∫₀ᴺ m(t) t^(p-1) dt` by half of itself plus `2^p γ^(-p) J`,
where `J` is the layer cake integral of `σ`. -/
theorem setLIntegral_Ioo_mul_rpow_le_inv_two_mul_add
    {m σ : ℝ → ℝ≥0∞} {p γ N : ℝ} (hγ : 0 < γ)
    (hN : 0 ≤ N) {K J : ℝ≥0∞} (hσ : Measurable σ)
    (hlevel : ∀ s : ℝ, 0 < s → m (2 * s) ≤ K * ENNReal.ofReal γ * m s + σ (γ * s))
    (hJ : ∫⁻ s in Ioi (0 : ℝ), σ (γ * s) * ENNReal.ofReal (s ^ (p - 1)) =
      ENNReal.ofReal (γ ^ (-p)) * J)
    (hconst : ENNReal.ofReal (2 ^ p) * (K * ENNReal.ofReal γ) = 2⁻¹) :
    ∫⁻ t in Ioo 0 N, m t * ENNReal.ofReal (t ^ (p - 1)) ≤
      2⁻¹ * (∫⁻ t in Ioo 0 N, m t * ENNReal.ofReal (t ^ (p - 1))) +
        ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J) := by
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (p - 1))
  set I : ℝ → ℝ≥0∞ := fun N => ∫⁻ t in Ioo 0 N, m t * w t
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have hscale := setLIntegral_comp_mul_left_mul_rpow m two_pos measurableSet_Ioo
    (S := Ioo 0 N) (T := Ioo 0 (N / 2)) (fun s => by
      simp only [mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)
    (fun s hs => le_of_lt hs.1) (p - 1)
  rw [sub_add_cancel] at hscale
  have h2p : ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (2 ^ (-p)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
    simp
  have hK : K ≠ ∞ := by
    rintro rfl
    rw [ENNReal.top_mul (ENNReal.ofReal_pos.2 hγ).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at hconst
    exact ENNReal.inv_ne_top.2 two_ne_zero hconst.symm
  have hσw : Measurable fun s => σ (γ * s) * w s :=
    (hσ.comp (measurable_id.const_mul γ)).mul hw
  -- fold the `set` abbreviations `I`, `w` in the goal; `set` cannot abstract under the binder
  change I N ≤ 2⁻¹ * I N + ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J)
  calc I N = ENNReal.ofReal (2 ^ p) * ∫⁻ s in Ioo 0 (N / 2), m (2 * s) * w s := by
        rw [hscale, ← mul_assoc, h2p, one_mul]
    _ ≤ ENNReal.ofReal (2 ^ p) * ∫⁻ s in Ioo 0 (N / 2),
          (K * ENNReal.ofReal γ * (m s * w s) + σ (γ * s) * w s) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_)
        rw [← mul_assoc, ← add_mul]
        gcongr
        exact hlevel s hs.1
    _ = ENNReal.ofReal (2 ^ p) * (K * ENNReal.ofReal γ * I (N / 2) +
          ∫⁻ s in Ioo 0 (N / 2), σ (γ * s) * w s) := by
        rw [lintegral_add_right' _ hσw.aemeasurable,
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top)]
    _ ≤ ENNReal.ofReal (2 ^ p) * (K * ENNReal.ofReal γ * I N +
          ∫⁻ s in Ioi (0 : ℝ), σ (γ * s) * w s) := by
        gcongr
        · exact lintegral_mono_set (Ioo_subset_Ioo_right (by linarith))
        · exact Ioo_subset_Ioi_self
    _ = 2⁻¹ * I N + ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J) := by
        rw [hJ, mul_add, ← mul_assoc, ← mul_assoc, ← hconst]
        ring

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞} {p : ℝ}

/-- A function with a finite `L^p` norm is carried by a σ-finite part of the measure: the level
sets `{f ≥ 1 / (n + 1)}` have finite measure by Chebyshev's inequality applied to `f ^ p`, and they
exhaust `{f > 0}`. -/
theorem sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top (hf : AEMeasurable f μ)
    (hp : 0 < p) (htop : ∫⁻ x, f x ^ p ∂μ ≠ ∞) : SigmaFinite (μ.restrict {x | 0 < f x}) := by
  have hlevel : ∀ n : ℕ, μ {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ f x} < ∞ := by
    intro n
    have hne : ((n : ℝ≥0∞) + 1)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simp)
    have hε : ((n : ℝ≥0∞) + 1)⁻¹ ^ p ≠ 0 := (ENNReal.rpow_pos (by simp) hne).ne'
    have hset : {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ f x} = {x | ((n : ℝ≥0∞) + 1)⁻¹ ^ p ≤ f x ^ p} :=
      Set.ext fun x => (ENNReal.rpow_le_rpow_iff hp).symm
    rw [hset]
    exact (meas_ge_le_lintegral_div (hf.pow_const p) hε
      (ENNReal.rpow_ne_top_of_nonneg hp.le hne)).trans_lt (ENNReal.div_lt_top htop hε)
  have hs : NullMeasurableSet {x | 0 < f x} μ := nullMeasurableSet_lt aemeasurable_const hf
  refine ⟨⟨⟨fun n => {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ f x} ∪ {x | 0 < f x}ᶜ,
    fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · rw [Measure.restrict_apply₀' hs]
    refine (measure_mono ?_).trans_lt (hlevel n)
    rintro x ⟨hx | hx, hx'⟩
    exacts [hx, absurd hx' hx]
  · refine Set.eq_univ_of_forall fun x => ?_
    rcases eq_or_ne (f x) 0 with hx | hx
    · exact Set.mem_iUnion.2 ⟨0, Set.mem_union_right _ (by simp [hx])⟩
    · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
      exact Set.mem_iUnion.2
        ⟨n, Set.mem_union_left _ ((ENNReal.inv_le_inv' le_self_add).trans hn.le)⟩

variable {β : Type*} [MeasurableSpace β]

/-- **The layer cake formula** for an `ℝ≥0∞`-valued function: for `0 < p`,

`∫⁻ u ^ p ∂ν = p * ∫⁻ t in (0, ∞), ν {u > t} * t ^ (p - 1)`,

where the superlevel set is cut at the threshold `ENNReal.ofReal t`.

This is `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul` for a function that is allowed to
take the value `∞`; no finiteness hypothesis is needed, because both sides are `∞` as soon as
`{u = ∞}` has positive measure. -/
theorem lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (ν : Measure β) {u : β → ℝ≥0∞}
    (hu : AEMeasurable u ν) {p : ℝ} (hp : 0 < p) :
    ∫⁻ y, u y ^ p ∂ν = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (p - 1)) := by
  rcases eq_or_ne (ν {y | u y = ∞}) 0 with hnull | hnull
  · -- `u` is finite almost everywhere, so `ENNReal.toReal` transports Mathlib's formula.
    have hfin : ∀ᵐ y ∂ν, u y ≠ ∞ := by rw [ae_iff]; simpa using hnull
    have hg : AEMeasurable (fun y => (u y).toReal) ν := hu.ennreal_toReal
    have hnn : 0 ≤ᵐ[ν] fun y => (u y).toReal := .of_forall fun _ => ENNReal.toReal_nonneg
    have hL : ∫⁻ y, u y ^ p ∂ν = ∫⁻ y, ENNReal.ofReal ((u y).toReal ^ p) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfin] with y hy
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hy]
    rw [hL, lintegral_rpow_eq_lintegral_meas_lt_mul ν hnn hg hp]
    refine congrArg _ (setLIntegral_congr_fun measurableSet_Ioi fun t ht => congrArg₂ _ ?_ rfl)
    refine measure_congr ?_
    filter_upwards [hfin] with y hy
    exact (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) hy).symm
  · -- `u = ∞` on a set of positive measure: both sides are `∞`.
    have hL : ∫⁻ y, u y ^ p ∂ν = ∞ := by
      have hlevel : {y | u y ^ p = ∞} = {y | u y = ∞} :=
        Set.ext fun y => ENNReal.rpow_eq_top_iff_of_pos hp
      refine lintegral_eq_top_of_measure_eq_top_ne_zero (hu.pow_const p) ?_
      rwa [hlevel]
    have hR : ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < u y} *
        ENNReal.ofReal (t ^ (p - 1)) = ∞ := by
      have hsub : ∀ {t : ℝ}, {y | u y = ∞} ⊆ {y | ENNReal.ofReal t < u y} := by
        intro t y (hy : u y = ∞)
        rw [Set.mem_ofPred_eq, hy]
        exact ENNReal.ofReal_lt_top
      refine top_le_iff.1 ?_
      calc (∞ : ℝ≥0∞)
          = ν {y | u y = ∞} * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) := by
            rw [lintegral_ofReal_rpow_Ioi (p - 1), ENNReal.mul_top hnull]
        _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | u y = ∞} * ENNReal.ofReal (t ^ (p - 1)) :=
            (lintegral_const_mul _ (by fun_prop)).symm
        _ ≤ _ := lintegral_mono fun t => mul_le_mul_left (measure_mono hsub) _
    rw [hL, hR, ENNReal.mul_top (ENNReal.ofReal_pos.2 hp).ne']

/-- **A power tail bound gives integrability below its exponent.** Let `0 ≤ p < ε` and `m > 0`,
and suppose that the superlevel sets of `u` above `m` decay like a power,
`ν {u > t} ≤ t ^ (-ε) W` for every `t > m`. Then

`∫⁻ u ^ p ∂ν ≤ m ^ p ν univ + p / (ε - p) m ^ (p - ε) W`.

On a finite measure space this is the quantitative inclusion of weak `L^ε` into `Lᵖ`: below the
level `m` the superlevel sets are bounded by the whole space, above it by the tail bound. -/
theorem lintegral_rpow_le_of_measure_lt_le_rpow_mul (ν : Measure β) {u : β → ℝ≥0∞}
    (hu : AEMeasurable u ν) {p ε m : ℝ} (hp : 0 ≤ p) (hpε : p < ε) (hm : 0 < m) {W : ℝ≥0∞}
    (h : ∀ t, m < t → ν {y | ENNReal.ofReal t < u y} ≤ ENNReal.ofReal (t ^ (-ε)) * W) :
    ∫⁻ y, u y ^ p ∂ν ≤
      ENNReal.ofReal (m ^ p) * ν univ + ENNReal.ofReal (p / (ε - p) * m ^ (p - ε)) * W := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  rw [lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hu hp, ← Ioc_union_Ioi_eq_Ioi hm.le,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  -- Below `m`, the superlevel sets are bounded by the whole space.
  have h₁ : ∫⁻ t in Ioc 0 m, ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ν univ * ENNReal.ofReal (m ^ p / p) := by
    calc _ ≤ ∫⁻ t in Ioc 0 m, ν univ * ENNReal.ofReal (t ^ (p - 1)) :=
          lintegral_mono fun t ↦ by gcongr; exact subset_univ _
      _ = ν univ * ENNReal.ofReal (m ^ p / p) := by
          rw [lintegral_const_mul _ (by fun_prop), setLIntegral_congr Ioo_ae_eq_Ioc.symm,
            lintegral_ofReal_rpow_Ioo (by linarith) hm.le, sub_add_cancel]
  -- Above `m`, they are bounded by the tail bound.
  have h₂ : ∫⁻ t in Ioi m, ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (p - 1)) ≤
      W * ENNReal.ofReal (m ^ (p - ε) / (ε - p)) := by
    calc _ ≤ ∫⁻ t in Ioi m, W * ENNReal.ofReal (t ^ (p - 1 - ε)) := by
          refine setLIntegral_mono (by fun_prop) fun t ht ↦ ?_
          have ht0 : 0 < t := hm.trans ht
          calc _ ≤ ENNReal.ofReal (t ^ (-ε)) * W * ENNReal.ofReal (t ^ (p - 1)) := by
                gcongr; exact h t ht
            _ = W * ENNReal.ofReal (t ^ (p - 1 - ε)) := by
                rw [mul_comm _ W, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                  ← Real.rpow_add ht0, neg_add_eq_sub]
      _ = W * ENNReal.ofReal (m ^ (p - ε) / (ε - p)) := by
          rw [lintegral_const_mul _ (by fun_prop),
            lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hm,
            show p - 1 - ε + 1 = p - ε by ring, neg_div, ← div_neg, neg_sub]
  calc _ ≤ ENNReal.ofReal p * (ν univ * ENNReal.ofReal (m ^ p / p) +
        W * ENNReal.ofReal (m ^ (p - ε) / (ε - p))) := by gcongr
    _ = ENNReal.ofReal (p * (m ^ p / p)) * ν univ +
        ENNReal.ofReal (p * (m ^ (p - ε) / (ε - p))) * W := by
      rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_mul hp.le]
      ring
    _ = _ := by rw [mul_div_cancel₀ _ hp.ne', mul_div_assoc', div_mul_eq_mul_div]

/-! ### A `C¹` primitive of a truncated power -/

/-- For `γ > 1` and `K > 0`, the primitive `F` of `γ (min (t⁺, K))^{γ - 1}` vanishing at `0` is a
`C¹` function with bounded derivative, vanishes on `(-∞, 0]` and dominates `(min (t⁺, K))^γ`. It
agrees with `t^γ` on `[0, K]` and continues linearly beyond `K`. -/
theorem exists_contDiff_deriv_eq_rpow (γ : ℝ) (hγ : 1 < γ) {K : ℝ} (hK : 0 < K) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ (∀ t, HasDerivAt F (γ * min (max t 0) K ^ (γ - 1)) t) ∧
      (∀ t ≤ 0, F t = 0) ∧ ∀ t, min (max t 0) K ^ γ ≤ F t := by
  set φ : ℝ → ℝ := fun t => γ * min (max t 0) K ^ (γ - 1)
  have hφc : Continuous φ := continuous_const.mul
    (((continuous_id.max continuous_const).min continuous_const).rpow_const fun _ =>
      Or.inr (by linarith))
  have hφ0 : ∀ t, 0 ≤ φ t := fun t =>
    mul_nonneg (by linarith) (Real.rpow_nonneg (le_min (le_max_right _ _) hK.le) _)
  set F : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, φ τ
  have hFd : ∀ t, HasDerivAt F (φ t) t := fun t => (hφc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hFderiv : deriv F = φ := funext fun t => (hFd t).deriv
  have hFdiff : Differentiable ℝ F := fun t => (hFd t).differentiableAt
  have hF0 : ∀ t ≤ 0, F t = 0 := fun t ht => by
    -- `φ` vanishes on `[t, 0]`, hence so does its integral from `0` to `t`.
    have hφt : EqOn φ (fun _ => 0) (uIcc 0 t) := fun τ hτ => by
      rw [uIcc_of_ge ht] at hτ
      simp only [φ, max_eq_right hτ.2, min_eq_left hK.le, Real.zero_rpow (by linarith : γ - 1 ≠ 0),
        mul_zero]
    exact (intervalIntegral.integral_congr hφt).trans intervalIntegral.integral_zero
  have hFpow : ∀ t, 0 ≤ t → t ≤ K → F t = t ^ γ := fun t ht0 htK => by
    have hd : ∀ τ ∈ uIcc 0 t, HasDerivAt (fun τ => τ ^ γ) (φ τ) τ := fun τ hτ => by
      rw [uIcc_of_le ht0] at hτ
      convert Real.hasDerivAt_rpow_const (x := τ) (Or.inr hγ.le) using 1
      simp only [φ, max_eq_left hτ.1, min_eq_left (hτ.2.trans htK)]
    have hFt : F t = t ^ γ - 0 ^ γ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hφc.intervalIntegrable _ _)
    rw [hFt, Real.zero_rpow (by linarith), sub_zero]
  refine ⟨F, contDiff_one_iff_deriv.2 ⟨hFdiff, hFderiv ▸ hφc⟩, hFd, hF0, fun t => ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, min_eq_left hK.le, Real.zero_rpow (by linarith), hF0 t ht]
  · rw [max_eq_left ht, ← hFpow _ (le_min ht hK.le) (min_le_right _ _)]
    exact monotone_of_deriv_nonneg hFdiff (fun t => hFderiv ▸ hφ0 t) (min_le_left _ _)

end TauCeti

end
end


/- Source TauCeti.MeasureTheory.Integral.PiSystem, input SHA256 430c2e3f29085b074a6ad2b05aa4ff82dd682d7ab995ddf15f716d3eb5328414 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
# A Dynkin (π-λ) step for Bochner integrals

If a function's integral vanishes on the whole space and on every member of a π-system generating
a sub-σ-algebra, then it vanishes on every set measurable for that sub-σ-algebra; in particular,
for a π-system generating the ambient σ-algebra, it vanishes on every measurable set.

This is the Bochner counterpart of Mathlib's `ℝ≥0∞`-valued
`MeasureTheory.lintegral_eq_lintegral_of_isPiSystem`. Stating it for an arbitrary π-system rather
than for a specific one (rectangles, boxes) lets a single theorem serve every product-measure
arity. A countable cover by members of the π-system gives an almost-everywhere uniqueness
criterion for functions integrable on the covering sets, without global integrability.
-/

section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal

/-- **The Dynkin (π-λ) step for Bochner integrals.** A function whose integral vanishes on the
whole space and on every member of a π-system generating a sub-σ-algebra `m` has vanishing
integral on every `m`-measurable set. Taking `m = m0` gives vanishing on every measurable set. -/
theorem setIntegral_eq_zero_of_isPiSystem {X E : Type*} {m m0 : MeasurableSpace X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : Measure X} {S : Set (Set X)} (hm : m ≤ m0)
    (hgen : m = MeasurableSpace.generateFrom S) (hpi : IsPiSystem S) {f : X → E}
    (hf : Integrable f ρ) (huniv : ∫ x, f x ∂ρ = 0) (hS : ∀ s ∈ S, ∫ x in s, f x ∂ρ = 0) :
    ∀ u, MeasurableSet[m] u → ∫ x in u, f x ∂ρ = 0 := by
  intro u hu
  induction u, hu using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic s hs => exact hS s hs
  | compl u hu ih => rw [setIntegral_compl (hm u hu) hf, huniv, ih, sub_zero]
  | iUnion u hd hu ih => simp [integral_iUnion (fun i => hm _ (hu i)) hd hf.integrableOn, ih]

/-- A function with zero integral on a generating π-system is zero almost everywhere if
members of that system give a countable cover on which the function is integrable.
No finiteness assumption on the ambient measure or global integrability is required. -/
theorem ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem
    {X E κ : Type*} {m : MeasurableSpace X} [Countable κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {C : Set (Set X)}
    (hgen : m = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (s : κ → Set X) (hs : ∀ n, s n ∈ C) (hcover : ⋃ n, s n = Set.univ)
    {f : X → E} (hf : ∀ n, IntegrableOn f (s n) μ)
    (hzero : ∀ R ∈ C, ∫ x in R, f x ∂μ = 0) : f =ᵐ[μ] 0 := by
  have hmeas {R} (hR : R ∈ C) : MeasurableSet R :=
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hR
  suffices h : f =ᵐ[μ.restrict (⋃ n, s n)] 0 by
    simpa only [hcover, Measure.restrict_univ] using h
  apply (ae_eq_restrict_iUnion_iff _ _ _).2
  intro n
  apply (hf n).ae_eq_zero_of_forall_setIntegral_eq_zero
  intro R hR _
  refine setIntegral_eq_zero_of_isPiSystem le_rfl hgen hpi (hf n) ?_ ?_ R hR
  · simpa only [Measure.restrict_univ] using hzero _ (hs n)
  · intro Q hQ
    rw [Measure.restrict_restrict (hmeas hQ)]
    by_cases hne : (Q ∩ s n).Nonempty
    · exact hzero _ (hpi _ hQ _ (hs n) hne)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp

end TauCeti

end
end


/- Source TauCeti.MeasureTheory.Integral.Prod, input SHA256 33a68ffba6427981520cf539c32b388672fb4a0856c62becd9e0dd61b5860bc8 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
# Product-measure helpers

Small pieces of product-measure theory with no `L²` or inner-product content.

* `TauCeti.ae_of_ae_fst` / `TauCeti.ae_of_ae_snd` transfer an a.e. statement about one factor to the
  product measure, along `Measure.quasiMeasurePreserving_fst` / `_snd`.
* `TauCeti.integrable_left_of_mul_prod_of_ae_ne_zero`: integrability of a separated product whose
  right factor is nonzero almost everywhere implies integrability of its left factor.
* `TauCeti.exists_ae_eq_const_of_ae_prod_eq`: if `f x = g y` for almost every `(x, y)` in a product
  of nonzero measures, then `f` and `g` are almost everywhere the same constant. This is the
  uniqueness of a function of the form `f(x) + g(y)` up to one additive constant.
* `TauCeti.measurable_setLIntegral_of_measurableSet` proves measurability of a set integral whose
  truncating relation is jointly measurable.
* `TauCeti.lintegral_mul_setLIntegral_eq` exchanges a weighted integral of set integrals over an
  arbitrary parameter measure with the corresponding integral over the sections of the truncating
  relation.
* `TauCeti.lintegral_cond_prod_le` bounds a lower Lebesgue integral over a product of two
  conditional laws by any bound the integrand satisfies on the rectangle conditioned on. Use it to
  estimate an integral against two independently conditioned coordinates when the integrand is
  controlled only on the pair of sets being conditioned on.
* `TauCeti.abs_integral_prod_sub_integral_prod_le_of_ae`: if the integrals over the second factor
  differ by at most `C` for almost every point of a probability first factor, the integrals over
  the product measures differ by at most `C`.
* `TauCeti.integrable_prod_restrict_of_continuous`: a continuous function on `α × β` vanishing on
  `(α \ K) × D` for compact `K` and `D` is integrable for `μ × ν|_D`, the integrability needed to
  apply Fubini's theorem to a compactly supported integrand over a compact parameter set.
* `TauCeti.setIntegral_eq_zero_of_forall_prod` is the binary-product specialization of the Dynkin
  (π-λ) step for Bochner integrals: a function whose integral vanishes on every measurable rectangle
  has vanishing integral on every measurable set. Rectangles are a π-system generating the product
  σ-algebra (`MeasureTheory.isPiSystem_prod`, `MeasureTheory.generateFrom_prod`), so this is the
  general `TauCeti.setIntegral_eq_zero_of_isPiSystem` instantiated at that π-system; the only work
  left here is extracting the whole-space hypothesis from the rectangle `univ ×ˢ univ`.
* `TauCeti.enorm_integral_setIntegral_le_lintegral_lintegral` bounds an iterated integral
  truncated to a region `s ∈ S t` (such as `s < t`) by the iterated integral of the norm, as used
  to pass from bilinear to retarded estimates.
* `TauCeti.integrable_and_integral_prod_le` deduces product-measure integrability and an integral
  bound for an a.e.-nonnegative kernel from a.e. slice integrability and an integrable slice
  majorant.
-/

section

namespace TauCeti

open _root_.MeasureTheory Set
open scoped ENNReal ProbabilityTheory

variable {α β γ E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ : Measure α} {ν : Measure β} {κ : Measure γ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The truncated integral `t ↦ ∫⁻ x in {x | R t x}, g x ∂μ` of an a.e.-measurable integrand is
measurable when the truncating relation is jointly measurable. -/
theorem measurable_setLIntegral_of_measurableSet [SFinite μ] {g : α → ℝ≥0∞}
    {R : γ → α → Prop} (hR : MeasurableSet {z : γ × α | R z.1 z.2})
    (hg : AEMeasurable g μ) :
    Measurable fun t => ∫⁻ x in {x | R t x}, g x ∂μ := by
  let g' := hg.mk g
  have hRx : ∀ t : γ, MeasurableSet {x | R t x} := fun t => measurable_prodMk_left hR
  have heq : (fun t => ∫⁻ x in {x | R t x}, g x ∂μ) =
      fun t => ∫⁻ x in {x | R t x}, g' x ∂μ := by
    funext t
    exact lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk)
  rw [heq]
  have hind : ∀ t : γ, ∫⁻ x in {x | R t x}, g' x ∂μ =
      ∫⁻ x, {z : γ × α | R z.1 z.2}.indicator (fun z => g' z.2) (t, x) ∂μ := by
    intro t
    rw [← lintegral_indicator (hRx t)]
    rfl
  simp_rw [hind]
  exact ((hg.measurable_mk.comp measurable_snd).indicator hR).lintegral_prod_right'

/-- **Tonelli for a weighted integral of truncated integrals.** For a jointly measurable
truncating relation `R` and a.e.-measurable integrand and weight, integrating first in `x` and then
against the parameter measure gives the same value as integrating the weight over each parameter
section and then in `x`. -/
theorem lintegral_mul_setLIntegral_eq [SFinite μ] [SFinite κ] {g : α → ℝ≥0∞} {w : γ → ℝ≥0∞}
    {R : γ → α → Prop} (hR : MeasurableSet {z : γ × α | R z.1 z.2})
    (hg : AEMeasurable g μ) (hw : AEMeasurable w κ) :
    ∫⁻ t, w t * ∫⁻ x in {x | R t x}, g x ∂μ ∂κ =
      ∫⁻ x, (∫⁻ t, {t : γ | R t x}.indicator w t ∂κ) * g x ∂μ := by
  let g' := hg.mk g
  let w' := hw.mk w
  have hRx : ∀ t : γ, MeasurableSet {x | R t x} := fun t => measurable_prodMk_left hR
  have hRt : ∀ x : α, MeasurableSet {t : γ | R t x} := fun x => measurable_prodMk_right hR
  set G : γ × α → ℝ≥0∞ :=
    {z : γ × α | R z.1 z.2}.indicator (fun z => w' z.1 * g' z.2) with hG
  have hGmeas : Measurable G :=
    ((hw.measurable_mk.comp measurable_fst).mul
      (hg.measurable_mk.comp measurable_snd)).indicator hR
  -- The same cut-off reads as a condition on `x` for a fixed `t`, or as one on `t` for a fixed `x`;
  -- each `show` names the set whose indicator is being unfolded, which a bare `hx` leaves open.
  have hGx : ∀ (t : γ) (x : α), G (t, x) = w' t * {x | R t x}.indicator g' x := by
    intro t x
    by_cases hx : R t x
    · rw [hG, Set.indicator_of_mem (show (t, x) ∈ {z : γ × α | R z.1 z.2} from hx),
        Set.indicator_of_mem (show x ∈ {x | R t x} from hx)]
    · rw [hG, Set.indicator_of_notMem (show (t, x) ∉ {z : γ × α | R z.1 z.2} from hx),
        Set.indicator_of_notMem (show x ∉ {x | R t x} from hx), mul_zero]
  have hGt : ∀ (t : γ) (x : α), G (t, x) = {t : γ | R t x}.indicator w' t * g' x := by
    intro t x
    by_cases hx : R t x
    · rw [hG, Set.indicator_of_mem (show (t, x) ∈ {z : γ × α | R z.1 z.2} from hx),
        Set.indicator_of_mem (show t ∈ {t : γ | R t x} from hx)]
    · rw [hG, Set.indicator_of_notMem (show (t, x) ∉ {z : γ × α | R z.1 z.2} from hx),
        Set.indicator_of_notMem (show t ∉ {t : γ | R t x} from hx), zero_mul]
  have hslice : ∀ t : γ, ∫⁻ x, G (t, x) ∂μ = w' t * ∫⁻ x in {x | R t x}, g' x ∂μ := by
    intro t
    rw [← lintegral_indicator (hRx t),
      ← lintegral_const_mul _ (hg.measurable_mk.indicator (hRx t))]
    exact lintegral_congr fun x => hGx t x
  have hinner : ∀ x : α, (∫⁻ t, G (t, x) ∂κ) =
      (∫⁻ t, {t : γ | R t x}.indicator w' t ∂κ) * g' x := by
    intro x
    rw [← lintegral_mul_const _ (hw.measurable_mk.indicator (hRt x))]
    exact lintegral_congr fun t => hGt t x
  calc
    ∫⁻ t, w t * ∫⁻ x in {x | R t x}, g x ∂μ ∂κ =
        ∫⁻ t, w' t * ∫⁻ x in {x | R t x}, g' x ∂μ ∂κ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hw.ae_eq_mk] with t ht
      exact congrArg₂ (fun a b : ℝ≥0∞ => a * b) ht
        (lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk))
    _ = ∫⁻ t, ∫⁻ x, G (t, x) ∂μ ∂κ := lintegral_congr fun t => (hslice t).symm
    _ = ∫⁻ x, ∫⁻ t, G (t, x) ∂κ ∂μ :=
      lintegral_lintegral_swap (μ := κ) (ν := μ) (f := fun t x => G (t, x))
        hGmeas.aemeasurable
    _ = ∫⁻ x, (∫⁻ t, {t : γ | R t x}.indicator w' t ∂κ) * g' x ∂μ :=
      lintegral_congr hinner
    _ = ∫⁻ x, (∫⁻ t, {t : γ | R t x}.indicator w t ∂κ) * g x ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg.ae_eq_mk] with x hx
      exact congrArg₂ (fun a b : ℝ≥0∞ => a * b)
        (lintegral_congr_ae (hw.ae_eq_mk.mono fun t ht => by
          by_cases htx : R t x <;> simp [htx, ht, w'])).symm hx.symm

/-- An a.e. statement on the first factor transfers to the product measure. -/
theorem ae_of_ae_fst {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ q : α × β ∂(μ.prod ν), p q.1 :=
  Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hp

/-- An a.e. statement on the second factor transfers to the product measure. -/
theorem ae_of_ae_snd {p : β → Prop} (hp : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ q : α × β ∂(μ.prod ν), p q.2 :=
  Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hp

/-- If a separated product `f x * g y` is integrable and `g` is nonzero almost everywhere
under a nonzero s-finite measure, then `f` is integrable. -/
theorem integrable_left_of_mul_prod_of_ae_ne_zero [SFinite μ] [SFinite ν] [NeZero ν]
    {L : Type*} [NormedDivisionRing L] {f : α → L} {g : β → L}
    (hfg : Integrable (fun z ↦ f z.1 * g z.2) (μ.prod ν))
    (hg : ∀ᵐ y ∂ν, g y ≠ 0) : Integrable f μ := by
  obtain ⟨y, hgy, hy⟩ := (hg.and hfg.prod_left_ae).exists
  exact (integrable_mul_const_iff (isUnit_iff_ne_zero.2 hgy) f).1 hy

/-- If `f x = g y` for `μ.prod ν`-almost every `(x, y)`, with both measures nonzero, then `f` and
`g` are almost everywhere equal to one and the same constant. -/
theorem exists_ae_eq_const_of_ae_prod_eq [SFinite ν] {δ : Type*} {f : α → δ} {g : β → δ}
    (hμ : μ ≠ 0) (hν : ν ≠ 0) (h : ∀ᵐ z ∂μ.prod ν, f z.1 = g z.2) :
    ∃ c, f =ᵐ[μ] (fun _ ↦ c) ∧ g =ᵐ[ν] (fun _ ↦ c) := by
  have h' := Measure.ae_ae_of_ae_prod h
  have : (ae μ).NeBot := ae_neBot.2 hμ
  have : (ae ν).NeBot := ae_neBot.2 hν
  obtain ⟨x₀, hx₀⟩ := h'.exists
  refine ⟨f x₀, ?_, hx₀.mono fun _ hy ↦ hy.symm⟩
  filter_upwards [h'] with x hx
  obtain ⟨y, hxy, hx₀y⟩ := (hx.and hx₀).exists
  rw [hxy, hx₀y]

/-- **A rectangle bound for an integral against a product of conditional laws.** If `f` is bounded
by `b` on `s ×ˢ t`, then its lower Lebesgue integral against the product of the laws of `μ` and `ν`
conditioned on `s` and on `t` is at most `b`. The sets need not be measurable, and their measures
may be zero or infinite: either case makes the corresponding conditional measure zero. Arbitrary
conditioning sets need not carry full conditional measure in the almost-everywhere sense, so the
bound is on the lower integral and not an almost-everywhere bound for `f` itself. -/
theorem lintegral_cond_prod_le {s : Set α} {t : Set β} {f : α × β → ℝ≥0∞} {b : ℝ≥0∞}
    (hf : ∀ x ∈ s, ∀ y ∈ t, f (x, y) ≤ b) :
    ∫⁻ z, f z ∂((μ[|s]).prod (ν[|t])) ≤ b := by
  rcases eq_zero_or_isProbabilityMeasure (μ := μ[|s]) with hμ | hμ
  · simp [hμ]
  rcases eq_zero_or_isProbabilityMeasure (μ := ν[|t]) with hν | hν
  · simp [hν]
  -- Pass to a measurable minorant `g ≤ f` with the same integral: the set `{b < g}` is measurable,
  -- and each of its sections at a point of `s` misses `t`, hence is null for the conditional law
  -- of `ν`, so the set is null for the product.
  obtain ⟨g, hgm, hgf, hg⟩ := exists_measurable_le_lintegral_eq (μ := (μ[|s]).prod (ν[|t])) f
  rw [hg]
  refine lintegral_le_const ?_
  have hA : MeasurableSet {z : α × β | b < g z} := measurableSet_lt measurable_const hgm
  have hsec : ∀ x ∈ s, ν[|t] (Prod.mk x ⁻¹' {z : α × β | b < g z}) = 0 := fun x hx => by
    have hm : MeasurableSet (Prod.mk x ⁻¹' {z : α × β | b < g z}) := measurable_prodMk_left hA
    rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply hm]
    have : Prod.mk x ⁻¹' {z : α × β | b < g z} ∩ t = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
      absurd (hy.1.trans_le ((hgf _).trans (hf x hx y hy.2))) (lt_irrefl _)
    rw [this]
    simp
  have hφ : Measurable fun x => ν[|t] (Prod.mk x ⁻¹' {z : α × β | b < g z}) :=
    measurable_measure_prodMk_left hA
  have hB : MeasurableSet {x | ν[|t] (Prod.mk x ⁻¹' {z : α × β | b < g z}) ≠ 0} :=
    hφ (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hnull : (μ[|s]) {x | ν[|t] (Prod.mk x ⁻¹' {z : α × β | b < g z}) ≠ 0} = 0 := by
    rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply hB]
    have : {x | ν[|t] (Prod.mk x ⁻¹' {z : α × β | b < g z}) ≠ 0} ∩ s = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx.1 (hsec x hx.2)
    rw [this]
    simp
  have hprod : ((μ[|s]).prod (ν[|t])) {z : α × β | b < g z} = 0 :=
    (Measure.measure_prod_null hA).2 hnull
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hprod] with z hz using not_lt.1 hz

/-- **The Dynkin (π-λ) step for Bochner integrals on a product space.** A function whose integral
vanishes on every measurable rectangle has vanishing integral on every measurable set.

This is `TauCeti.setIntegral_eq_zero_of_isPiSystem` at the π-system of measurable rectangles. -/
theorem setIntegral_eq_zero_of_forall_prod {ρ : Measure (α × β)} {f : α × β → E}
    (hf : Integrable f ρ)
    (hrect : ∀ s, MeasurableSet s → ∀ t, MeasurableSet t → ∫ p in s ×ˢ t, f p ∂ρ = 0) :
    ∀ u, MeasurableSet u → ∫ p in u, f p ∂ρ = 0 := by
  have huniv : ∫ p, f p ∂ρ = 0 := by
    have h := hrect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
    rwa [Set.univ_prod_univ, setIntegral_univ] at h
  exact setIntegral_eq_zero_of_isPiSystem le_rfl generateFrom_prod.symm isPiSystem_prod hf huniv
    fun _ ⟨s, hs, t, ht, h⟩ => h ▸ hrect s hs t ht

/-- If two integrals over the second factor of a product measure with a probability first factor
differ by at most `C` for almost every point of the first factor, then the two integrals over the
product measures differ by at most `C`. -/
theorem abs_integral_prod_sub_integral_prod_le_of_ae {ρ : Measure α} [IsProbabilityMeasure ρ]
    {κ₁ κ₂ : Measure β} [SFinite κ₁] [SFinite κ₂] {F : α × β → ℝ} {C : ℝ}
    (h₁ : Integrable F (ρ.prod κ₁)) (h₂ : Integrable F (ρ.prod κ₂))
    (h : ∀ᵐ t ∂ρ, |∫ w, F (t, w) ∂κ₁ - ∫ w, F (t, w) ∂κ₂| ≤ C) :
    |∫ p, F p ∂(ρ.prod κ₁) - ∫ p, F p ∂(ρ.prod κ₂)| ≤ C := by
  rw [integral_prod _ h₁, integral_prod _ h₂,
    ← integral_sub h₁.integral_prod_left h₂.integral_prod_left, ← Real.norm_eq_abs]
  exact le_trans (norm_integral_le_of_norm_le_const (C := C)
    (by simpa only [Real.norm_eq_abs] using h)) (by simp)

omit [NormedSpace ℝ E] in
/-- A continuous function on `α × β` that vanishes on `(α \ K) × D`, for compact sets `K` and
`D`, is integrable for `μ × ν|_D`. -/
theorem integrable_prod_restrict_of_continuous [TopologicalSpace α] [TopologicalSpace β]
    [T2Space α] [T2Space β] [OpensMeasurableSpace β] [OpensMeasurableSpace (α × β)]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] [SFinite μ] [SFinite ν]
    {G : α × β → E} (hG : Continuous G) {K : Set α} {D : Set β} (hK : IsCompact K)
    (hD : IsCompact D)
    (hGK : ∀ x y, y ∈ D → x ∉ K → G (x, y) = 0) : Integrable G (μ.prod (ν.restrict D)) := by
  rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
  refine IntegrableOn.of_forall_sdiff_eq_zero (hG.continuousOn.integrableOn_compact (hK.prod hD))
    (MeasurableSet.univ.prod hD.measurableSet) fun q hq ↦ ?_
  exact hGK q.1 q.2 hq.1.2 fun h ↦ hq.2 ⟨h, hq.1.2⟩

/-- If an almost everywhere nonnegative measurable function `G : α × β → ℝ` has integrable
`ν`-slices bounded above by an integrable majorant `H : α → ℝ` for `μ`-almost every `x`, then `G`
is integrable on `μ.prod ν` and its product integral is at most `∫ x, H x ∂μ`. -/
theorem integrable_and_integral_prod_le [SFinite μ] [SFinite ν] {G : α × β → ℝ}
    (hG_meas : AEStronglyMeasurable G (μ.prod ν)) (hG_nn : 0 ≤ᵐ[μ.prod ν] G)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hslice : ∀ᵐ x ∂μ, Integrable (fun y ↦ G (x, y)) ν ∧ ∫ y, G (x, y) ∂ν ≤ H x) :
    Integrable G (μ.prod ν) ∧ ∫ p, G p ∂(μ.prod ν) ≤ ∫ x, H x ∂μ := by
  have hG_int : Integrable G (μ.prod ν) := by
    rw [integrable_prod_iff hG_meas]
    refine ⟨hslice.mono fun _ h ↦ h.1, hH_int.mono' hG_meas.norm.integral_prod_right' ?_⟩
    filter_upwards [Measure.ae_ae_of_ae_prod hG_nn, hslice] with x hx h
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      integral_congr_ae (hx.mono fun _ hy ↦ Real.norm_of_nonneg hy)]
    exact h.2
  exact ⟨hG_int, (integral_prod G hG_int).trans_le
    (integral_mono_ae hG_int.integral_prod_left hH_int (hslice.mono fun _ h ↦ h.2))⟩

/-- The integral of `f s t` over a region `{(s, t) | s ∈ S t}` is bounded by the iterated
integral of `‖f s t‖`: `|∫ ∫_{s ∈ S t} f s t ds dt| ≤ ∫∫ |f s t| ds dt`.

With `f s t` a Duhamel pairing and `S = Iio`, this passes from a bilinear estimate to retarded
estimates. -/
theorem enorm_integral_setIntegral_le_lintegral_lintegral {S : α → Set β} {ρ : Measure β}
    (f : β → α → E) :
    ‖∫ t, ∫ s in S t, f s t ∂ρ ∂μ‖ₑ ≤ ∫⁻ t, ∫⁻ s, ‖f s t‖ₑ ∂ρ ∂μ :=
  calc _ ≤ ∫⁻ t, ‖∫ s in S t, f s t ∂ρ‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t, ∫⁻ s in S t, ‖f s t‖ₑ ∂ρ ∂μ :=
        lintegral_mono fun _ ↦ eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _

end TauCeti

end
end


/- Source TauCeti.MeasureTheory.Integral.Marcinkiewicz.Basic, input SHA256 311834326f5f2830606f058becedb17268e84befc0a4b986118e2e86c0e39799 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



-- `TauCeti.MeasureTheory.Integral.Prod` is imported privately: its Tonelli exchange
-- `TauCeti.lintegral_mul_setLIntegral_eq` appears only inside the proofs below.


/-!
# Marcinkiewicz interpolation between weak type `(1,1)` and `L^∞`

A **sublinear** operator `T` that is simultaneously of **weak type `(1,1)`** and bounded on `L^∞`
is bounded on `L^p` for every `1 < p < ∞`. This is the diagonal case `p₀ = 1`, `p₁ = ∞` of the
Marcinkiewicz interpolation theorem, and it is the mechanism that turns the Hardy–Littlewood
maximal inequality into the strong `(p,p)` bounds.

## The statements proved here

The analytic engine is stated in terms of the **distribution functions** of `T f` and of `f`.
The operator-level theorem then derives its hypothesis from subadditivity, weak type `(1,1)`, and
an `L^∞` bound. For each height `t`, these hypotheses produce the single inequality

`t * ν {T f > t} ≤ d⁻¹ * A * ∫⁻ x in {‖f‖ > c * t}, ‖f‖ ∂μ`,

which says that only the part of `f` above the height `c * t` can push `T f` above `t`. That
inequality is the hypothesis of `TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le`, and its
conclusion is the `L^p` bound

`∫⁻ (T f) ^ p ∂ν ≤ (p * c ^ (1 - p) / (p - 1)) * d⁻¹ * A * ∫⁻ ‖f‖ ^ p ∂μ`.

Retaining this distributional lemma keeps the analytic engine usable even when `T` is not defined
on a whole function space. The operator theorem lets `μ` and `ν` live on different spaces and makes
the dependence on the endpoint and splitting constants explicit. Its constant blows up as
`p → 1`, exactly as it must — an operator of weak type `(1,1)` need not be bounded on `L¹`.

## The proof

The layer cake formula (`TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul`) converts both
sides into integrals in the height variable `t`. The hypothesis, multiplied by `t ^ (p - 2)`,
bounds the integrand by `A * t ^ (p - 2) * ∫⁻ x in {‖f‖ > c * t}, ‖f‖ ∂μ`; Tonelli's theorem then
exchanges the `t` and `x` integrations, and for each fixed `x` the inner integral is the
elementary `∫⁻ t in (0, ‖f x‖ / c), t ^ (p - 2) = (‖f x‖ / c) ^ (p - 1) / (p - 1)`, evaluated by
`TauCeti.lintegral_indicator_ofReal_rpow_Ioi`, which reassembles into
`c ^ (1 - p) / (p - 1) * ‖f x‖ ^ p`. Convergence of that inner integral at the origin is where
`1 < p` is used, and it is why the constant carries the factor `1 / (p - 1)`. The exchange and the
inner evaluation together are `TauCeti.lintegral_mul_setLIntegral_lt` with `s = p - 2`, `q = 1`.

Tonelli's theorem needs `μ` to be s-finite, but the statement does not: both sides ignore the
part of `μ` outside `{f > 0}`, and once `∫⁻ f ^ p ∂μ` is finite that part is σ-finite, being
exhausted by the level sets `{f ≥ 1 / (n + 1)}`, each of finite measure by Chebyshev.

## Main declarations

* `TauCeti.lintegral_mul_setLIntegral_lt`: the weighted mass of the part of `f` above the height
  `c * t`, the double integral that the interpolation estimate reduces to.
* `TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le`: the interpolation estimate.
* `TauCeti.mul_meas_ofReal_lt_le_setLIntegral`: the reusable truncation argument from
  subadditivity and the two endpoint bounds.
* `TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup`: operator-level
  Marcinkiewicz interpolation.

## References

* L. Grafakos, *Classical Fourier Analysis*, Theorem 1.3.1.
* E. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter I, §4.
-/

section

namespace TauCeti

open _root_.MeasureTheory Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {f : α → ℝ≥0∞} {u : β → ℝ≥0∞} {p q s c : ℝ} {A : ℝ≥0∞}

/-- `TauCeti.lintegral_mul_setLIntegral_lt` for a measurable `f`. -/
private theorem lintegral_mul_setLIntegral_lt_of_measurable [SFinite μ] (hf : Measurable f)
    (hq : 0 ≤ q)
    (hs : -1 < s) (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) *
        ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ^ q ∂μ =
      ENNReal.ofReal (c ^ (-(s + 1)) / (s + 1)) * ∫⁻ x, f x ^ (q + (s + 1)) ∂μ := by
  have hs1 : (0 : ℝ) ≤ s + 1 := by linarith
  have hR : MeasurableSet {z : ℝ × α | ENNReal.ofReal (c * z.1) < f z.2} :=
    measurableSet_lt ((measurable_fst.const_mul c).ennreal_ofReal) (hf.comp measurable_snd)
  rw [lintegral_mul_setLIntegral_eq (κ := volume.restrict (Ioi (0 : ℝ)))
      (w := fun t : ℝ => ENNReal.ofReal (t ^ s))
      (R := fun t x => ENNReal.ofReal (c * t) < f x) hR (hf.pow_const q).aemeasurable
      ((measurable_id.pow measurable_const).ennreal_ofReal.aemeasurable),
    ← lintegral_const_mul _ (hf.pow_const _)]
  refine lintegral_congr fun x => ?_
  rw [lintegral_indicator_ofReal_rpow_Ioi hs hc (f x), ENNReal.rpow_add_of_nonneg q (s + 1) hq hs1]
  ring

/-- **The weighted mass of the part of `f` above the height `c * t`.** For `-1 < s` the weight
`t ^ s` is integrable at the origin, and the double integral of the upper truncations of `f ^ q`
against it is exactly a multiple of `∫⁻ f ^ (q + (s + 1))`. -/
theorem lintegral_mul_setLIntegral_lt [SFinite μ] (hf : AEMeasurable f μ) (hq : 0 ≤ q)
    (hs : -1 < s) (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) *
        ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ^ q ∂μ =
      ENNReal.ofReal (c ^ (-(s + 1)) / (s + 1)) * ∫⁻ x, f x ^ (q + (s + 1)) ∂μ := by
  let g := hf.mk f
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have hinner : ∀ t : ℝ,
      ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ^ q ∂μ =
        ∫⁻ x in {x | ENNReal.ofReal (c * t) < g x}, g x ^ q ∂μ := by
    intro t
    have hset : {x | ENNReal.ofReal (c * t) < f x} =ᵐ[μ]
        {x | ENNReal.ofReal (c * t) < g x} :=
      hfg.mono fun _ hx => by simp only [Set.mem_ofPred_eq]; rw [hx]
    rw [Measure.restrict_congr_set hset]
    exact lintegral_congr_ae (ae_restrict_of_ae (hfg.fun_comp fun z => z ^ q))
  calc
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) *
        ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ^ q ∂μ =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) *
          ∫⁻ x in {x | ENNReal.ofReal (c * t) < g x}, g x ^ q ∂μ := by
      exact lintegral_congr fun t => congrArg (ENNReal.ofReal (t ^ s) * ·) (hinner t)
    _ = ENNReal.ofReal (c ^ (-(s + 1)) / (s + 1)) *
        ∫⁻ x, g x ^ (q + (s + 1)) ∂μ :=
      lintegral_mul_setLIntegral_lt_of_measurable hf.measurable_mk hq hs hc
    _ = ENNReal.ofReal (c ^ (-(s + 1)) / (s + 1)) *
        ∫⁻ x, f x ^ (q + (s + 1)) ∂μ := by
      exact congrArg (ENNReal.ofReal (c ^ (-(s + 1)) / (s + 1)) * ·)
        (lintegral_congr_ae (hfg.fun_comp fun z => z ^ (q + (s + 1)))).symm

/-- The interpolation estimate for a measurable `f` and an s-finite `μ`, which is the generality
in which Tonelli's theorem is available; both hypotheses are removed below. -/
private theorem lintegral_rpow_le_of_mul_meas_ofReal_lt_le_of_measurable_of_sFinite [SFinite μ]
    (hf : Measurable f) (hu : AEMeasurable u ν) (hp : 1 < p) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * ν {y | ENNReal.ofReal t < u y} ≤
      A * ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ∂μ) :
    ∫⁻ y, u y ^ p ∂ν ≤
      ENNReal.ofReal (p * c ^ (1 - p) / (p - 1)) * A * ∫⁻ x, f x ^ p ∂μ := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hR : MeasurableSet {z : ℝ × α | ENNReal.ofReal (c * z.1) < f z.2} :=
    measurableSet_lt ((measurable_fst.const_mul c).ennreal_ofReal) (hf.comp measurable_snd)
  -- Multiplying the hypothesis by `t ^ (p - 2)` bounds the layer cake integrand.
  have hkey : ∀ t ∈ Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (p - 1)) ≤
      A * (ENNReal.ofReal (t ^ (p - 2)) *
        ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ^ (1 : ℝ) ∂μ) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have hpow : t ^ (p - 1) = t * t ^ (p - 2) := by
      rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add ht', Real.rpow_one]
    simp only [ENNReal.rpow_one]
    calc ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (p - 1))
        = ENNReal.ofReal t * ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (p - 2)) := by
          rw [hpow, ENNReal.ofReal_mul ht'.le]; ring
      _ ≤ (A * ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ∂μ) *
            ENNReal.ofReal (t ^ (p - 2)) := mul_le_mul_left (h t ht') _
      _ = A * (ENNReal.ofReal (t ^ (p - 2)) *
            ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ∂μ) := by ring
  -- Assemble: layer cake, the pointwise bound, and the weighted truncation identity.
  rw [lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hu hp0]
  calc ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (p - 1))
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), A * (ENNReal.ofReal (t ^ (p - 2)) *
          ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ^ (1 : ℝ) ∂μ) := by
        refine mul_le_mul_right (lintegral_mono_ae ?_) _
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hkey t ht
    _ = ENNReal.ofReal p * (A * (ENNReal.ofReal (c ^ (-(p - 2 + 1)) / (p - 2 + 1)) *
          ∫⁻ x, f x ^ ((1 : ℝ) + (p - 2 + 1)) ∂μ)) := by
        have hmeas : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (p - 2)) *
            ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ^ (1 : ℝ) ∂μ :=
          ((measurable_id.pow measurable_const).ennreal_ofReal).mul
            (measurable_setLIntegral_of_measurableSet
              (R := fun t x => ENNReal.ofReal (c * t) < f x) hR (hf.pow_const _).aemeasurable)
        rw [lintegral_const_mul _ hmeas,
          lintegral_mul_setLIntegral_lt_of_measurable (q := 1) (s := p - 2) hf zero_le_one
            (by linarith) hc]
    _ = ENNReal.ofReal (p * c ^ (1 - p) / (p - 1)) * A * ∫⁻ x, f x ^ p ∂μ := by
        rw [show -(p - 2 + 1) = 1 - p by ring, show p - 2 + 1 = p - 1 by ring,
          show (1 : ℝ) + (p - 1) = p by ring, mul_div_assoc, ENNReal.ofReal_mul hp0.le]
        ring

/-- The interpolation estimate for a measurable `f` and an arbitrary measure `μ`.

Only the part of `μ` carried by `{f > 0}` enters either side, and once `f` has finite `L^p` norm
that part is σ-finite by `TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top`. So the
s-finite case applies to `μ` restricted to `{f > 0}`, after the two degenerate cases — a vanishing
weak-type constant and an infinite right-hand side — are disposed of. -/
private theorem lintegral_rpow_le_of_mul_meas_ofReal_lt_le_of_measurable
    (hf : Measurable f) (hu : AEMeasurable u ν) (hp : 1 < p) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * ν {y | ENNReal.ofReal t < u y} ≤
      A * ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ∂μ) :
    ∫⁻ y, u y ^ p ∂ν ≤
      ENNReal.ofReal (p * c ^ (1 - p) / (p - 1)) * A * ∫⁻ x, f x ^ p ∂μ := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hK : (0 : ℝ) < p * c ^ (1 - p) / (p - 1) := by positivity
  rcases eq_or_ne A 0 with hA | hA
  · -- With `A = 0` the hypothesis holds over the zero measure as well, and there it already
    -- yields the bound `∫⁻ u ^ p ∂ν ≤ 0`.
    have hzero := lintegral_rpow_le_of_mul_meas_ofReal_lt_le_of_measurable_of_sFinite
      (μ := (0 : Measure α)) (A := A) hf hu hp hc fun t ht => by simpa [hA] using h t ht
    simpa [hA] using hzero
  rcases eq_or_ne (∫⁻ x, f x ^ p ∂μ) ∞ with htop | htop
  · -- The right-hand side is infinite.
    rw [htop, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 hK).ne' hA)]
    exact le_top
  -- `μ` restricted to `{f > 0}` is σ-finite, so in particular s-finite.
  have hσ : SigmaFinite (μ.restrict {x | 0 < f x}) :=
    sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top hf.aemeasurable hp0 htop
  -- The truncated integrals of the hypothesis do not see the complement of `{f > 0}`.
  have hsub : ∀ t : ℝ, 0 < t → {x | ENNReal.ofReal (c * t) < f x} ⊆ {x | 0 < f x} := by
    intro t _ x hx
    exact Set.mem_ofPred.2 (lt_of_le_of_lt zero_le (Set.mem_ofPred.1 hx))
  -- Neither does `∫⁻ f ^ p`, since `f ^ p` is supported in `{f > 0}`.
  have hpow : ∫⁻ x, f x ^ p ∂μ.restrict {x | 0 < f x} = ∫⁻ x, f x ^ p ∂μ := by
    refine setLIntegral_eq_of_support_subset fun x hx => ?_
    have hx' : f x ^ p ≠ 0 := hx
    refine Set.mem_ofPred.2 (pos_iff_ne_zero.2 fun h0 => hx' ?_)
    rw [h0, ENNReal.zero_rpow_of_pos hp0]
  have hmain := lintegral_rpow_le_of_mul_meas_ofReal_lt_le_of_measurable_of_sFinite
    (μ := μ.restrict {x | 0 < f x}) hf hu hp hc fun t ht => by
      rw [Measure.restrict_restrict_of_subset (hsub t ht)]
      exact h t ht
  rwa [hpow] at hmain

/-- **Marcinkiewicz interpolation**, the diagonal case `p₀ = 1`, `p₁ = ∞`, in distributional form.

If for every height `t > 0` the superlevel set `{u > t}` obeys the weak-type bound

`t * ν {u > t} ≤ A * ∫⁻ x in {f > c * t}, f ∂μ`

against the part of `f` above `c * t`, then for every `1 < p < ∞`

`∫⁻ u ^ p ∂ν ≤ (p * c ^ (1 - p) / (p - 1)) * A * ∫⁻ f ^ p ∂μ`.

Applied with `u = T f` for a sublinear `T`, the hypothesis is what the weak `(1,1)` and `L^∞`
endpoint bounds for `T` give after splitting `f` at the height `c * t`, and the conclusion is the
strong type `(p,p)` bound. The constant degenerates as `p → 1`, as it must. -/
theorem lintegral_rpow_le_of_mul_meas_ofReal_lt_le
    (hf : AEMeasurable f μ) (hu : AEMeasurable u ν) (hp : 1 < p) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * ν {y | ENNReal.ofReal t < u y} ≤
      A * ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ∂μ) :
    ∫⁻ y, u y ^ p ∂ν ≤
      ENNReal.ofReal (p * c ^ (1 - p) / (p - 1)) * A * ∫⁻ x, f x ^ p ∂μ := by
  have hae := hf.ae_eq_mk
  have hset : ∀ a : ℝ≥0∞,
      ∫⁻ x in {x | a < f x}, f x ∂μ = ∫⁻ x in {x | a < hf.mk f x}, hf.mk f x ∂μ := by
    intro a
    have hsets : {x | a < f x} =ᵐ[μ] {x | a < hf.mk f x} := by
      filter_upwards [hae] with x hx
      exact Iff.of_eq (congrArg (fun z : ℝ≥0∞ => a < z) hx)
    rw [Measure.restrict_congr_set hsets]
    exact lintegral_congr_ae (ae_restrict_of_ae hae)
  have hrpow : (fun x => f x ^ p) =ᵐ[μ] fun x => hf.mk f x ^ p :=
    hae.mono fun x hx => congrArg (fun z : ℝ≥0∞ => z ^ p) hx
  rw [lintegral_congr_ae hrpow]
  refine lintegral_rpow_le_of_mul_meas_ofReal_lt_le_of_measurable hf.measurable_mk hu hp hc
    fun t ht => ?_
  rw [← hset]
  exact h t ht

section Operator

variable {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G]
  [ESeminormedAddMonoid G] {T : (α → G) → β → ℝ≥0∞} {v : α → G} {b d t : ℝ}

/-- The reusable operator-level truncation argument for Marcinkiewicz interpolation.

Suppose `T` is subadditive, is of weak type `(1,1)` with constant `A`, and obeys the `L^∞`
bound `T g ≤ b · ‖g‖_∞`. Split `v` according to whether its
extended norm exceeds `c * t`. If `b * c + d ≤ 1`, then the low part contributes at most
`b * c * t`, so `T v > t` forces the image of the high part to exceed `d * t`. Applying the
weak-type bound to that high part gives

`t * ν {T v > t} ≤ d⁻¹ * A * ∫⁻ x in {‖v‖ₑ > c * t}, ‖v x‖ₑ ∂μ`.

The parameters `c` and `d` expose the choice of truncation rather than fixing the customary
`c = d = 1 / 2` for a normalized `L^∞` bound. -/
theorem mul_meas_ofReal_lt_le_setLIntegral
    (hv : AEMeasurable v μ) (ht : 0 < t) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (hbcd : b * c + d ≤ 1)
    (hadd : ∀ (g h : α → G), AEMeasurable g μ → AEMeasurable h μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak : ∀ (g : α → G), AEMeasurable g μ → ∀ s : ℝ≥0∞,
      s * ν {y | s < T g y} ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (hinfty : ∀ (g : α → G), AEMeasurable g μ → T g ≤ᵐ[ν]
      fun _ => ENNReal.ofReal b * eLpNormEssSup g μ) :
    ENNReal.ofReal t * ν {y | ENNReal.ofReal t < T v y} ≤
      ENNReal.ofReal d⁻¹ * A *
        ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖v x‖ₑ}, ‖v x‖ₑ ∂μ := by
  have hct : 0 ≤ c * t := (mul_pos hc ht).le
  have hdt : 0 ≤ d * t := (mul_pos hd ht).le
  have hbct : 0 ≤ b * (c * t) := mul_nonneg hb hct
  have hdinv : 0 ≤ d⁻¹ := inv_nonneg.2 hd.le
  set g : α → G := hv.mk v
  have hvg : v =ᵐ[μ] g := hv.ae_eq_mk
  have hgmeas : Measurable g := hv.measurable_mk
  set S : Set α := {x | ENNReal.ofReal (c * t) < ‖g x‖ₑ} with hSdef
  have hSmeas : MeasurableSet S := measurableSet_lt measurable_const hgmeas.eNorm
  set g₁ : α → G := S.indicator v with hg₁def
  set g₂ : α → G := Sᶜ.indicator v with hg₂def
  have hg₁meas : AEMeasurable g₁ μ := hv.indicator hSmeas
  have hg₂meas : AEMeasurable g₂ μ := hv.indicator hSmeas.compl
  have hsplit : g₁ + g₂ = v := by
    rw [hg₁def, hg₂def, Set.indicator_self_add_compl]
  have hTv : T v ≤ᵐ[ν] T g₁ + T g₂ := by
    rw [← hsplit]
    exact hadd g₁ g₂ hg₁meas hg₂meas
  have hg₂bound : ∀ᵐ x ∂μ, ‖g₂ x‖ₑ ≤ ENNReal.ofReal (c * t) := by
    filter_upwards [hvg] with x hx
    rw [hg₂def]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_notMem (by simp [hxS]), eNorm_zero]
      exact zero_le
    · rw [Set.indicator_of_mem (by simp [hxS]), hx]
      exact not_lt.1 (by simpa [hSdef] using hxS)
  have hTg₂ : ∀ᵐ y ∂ν, T g₂ y ≤ ENNReal.ofReal (b * (c * t)) := by
    filter_upwards [hinfty g₂ hg₂meas] with y hy
    exact hy.trans (calc
      ENNReal.ofReal b * eLpNormEssSup g₂ μ
          ≤ ENNReal.ofReal b * ENNReal.ofReal (c * t) := by
            gcongr
            exact essSup_le_of_ae_le _ hg₂bound
      _ = ENNReal.ofReal (b * (c * t)) := by rw [ENNReal.ofReal_mul hb])
  have hincl : {y | ENNReal.ofReal t < T v y} ≤ᵐ[ν]
      {y | ENNReal.ofReal (d * t) < T g₁ y} := by
    filter_upwards [hTv, hTg₂] with y hsum hlow
    intro hy
    have hconst : ENNReal.ofReal (d * t) + ENNReal.ofReal (b * (c * t)) ≤
        ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_add hdt hbct]
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.2 hbcd) ht.le]
    have hlt : ENNReal.ofReal (d * t) + ENNReal.ofReal (b * (c * t)) <
        T g₁ y + ENNReal.ofReal (b * (c * t)) :=
      hconst.trans_lt (hy.trans_le (hsum.trans (add_le_add le_rfl hlow)))
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1 hlt
  have hint : ∫⁻ x, ‖g₁ x‖ₑ ∂μ =
      ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖v x‖ₑ}, ‖v x‖ₑ ∂μ := by
    have henorm : (fun x => ‖v x‖ₑ) =ᵐ[μ] fun x => ‖g x‖ₑ :=
      hvg.mono fun _ hx => congrArg eNorm hx
    have hsets : {x | ENNReal.ofReal (c * t) < ‖v x‖ₑ} =ᵐ[μ] S := by
      filter_upwards [henorm] with x hx
      exact Iff.of_eq (congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (c * t) < z) hx)
    calc ∫⁻ x, ‖g₁ x‖ₑ ∂μ
        = ∫⁻ x in S, ‖v x‖ₑ ∂μ := by
          rw [hg₁def]
          simp_rw [eNorm_indicator_eq_indicator_eNorm]
          exact lintegral_indicator hSmeas _
      _ = ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖v x‖ₑ}, ‖v x‖ₑ ∂μ := by
          rw [Measure.restrict_congr_set hsets]
  calc ENNReal.ofReal t * ν {y | ENNReal.ofReal t < T v y}
      = ENNReal.ofReal d⁻¹ *
          (ENNReal.ofReal (d * t) * ν {y | ENNReal.ofReal t < T v y}) := by
        have hscale : d⁻¹ * (d * t) = t := by field_simp
        rw [← mul_assoc, ← ENNReal.ofReal_mul hdinv, hscale]
    _ ≤ ENNReal.ofReal d⁻¹ *
          (ENNReal.ofReal (d * t) * ν {y | ENNReal.ofReal (d * t) < T g₁ y}) := by
        exact mul_le_mul_right
          (mul_le_mul_right (measure_mono_ae hincl) (ENNReal.ofReal (d * t)))
          (ENNReal.ofReal d⁻¹)
    _ ≤ ENNReal.ofReal d⁻¹ * (A * ∫⁻ x, ‖g₁ x‖ₑ ∂μ) := by
        exact mul_le_mul_right
          (hweak g₁ hg₁meas (ENNReal.ofReal (d * t)))
          (ENNReal.ofReal d⁻¹)
    _ = ENNReal.ofReal d⁻¹ * A *
          ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖v x‖ₑ}, ‖v x‖ₑ ∂μ := by
        rw [hint, mul_assoc]

/-- **Marcinkiewicz interpolation at operator level**, between weak type `(1,1)` and `L^∞`.

This packages the operator-specific truncation step: a subadditive operator with weak-type
constant `A` and `L^∞` constant `b` is strong type `(p,p)` for
`1 < p < ∞`. The positive splitting parameters `c, d` may be chosen arbitrarily subject to
`b * c + d ≤ 1`. -/
theorem lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup
    (hv : AEMeasurable v μ) (hTv : AEMeasurable (T v) ν) (hp : 1 < p)
    (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) (hbcd : b * c + d ≤ 1)
    (hadd : ∀ (g h : α → G), AEMeasurable g μ → AEMeasurable h μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak : ∀ (g : α → G), AEMeasurable g μ → ∀ s : ℝ≥0∞,
      s * ν {y | s < T g y} ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (hinfty : ∀ (g : α → G), AEMeasurable g μ → T g ≤ᵐ[ν]
      fun _ => ENNReal.ofReal b * eLpNormEssSup g μ) :
    ∫⁻ y, T v y ^ p ∂ν ≤
      ENNReal.ofReal (p * c ^ (1 - p) / (p - 1)) * (ENNReal.ofReal d⁻¹ * A) *
        ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
  apply lintegral_rpow_le_of_mul_meas_ofReal_lt_le hv.eNorm hTv hp hc
  intro t ht
  exact mul_meas_ofReal_lt_le_setLIntegral hv ht hb hc hd hbcd hadd hweak hinfty

end Operator

end TauCeti

end
end


/- Source TauCeti.MeasureTheory.Covering.Vitali, input SHA256 b35c0d51e99c0897596cb201171be858cde65d3a4482c14cfdfe2dd8138470d5 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



-- `Mathlib.MeasureTheory.Constructions.BorelSpace.Metric` is imported privately: it supplies only
-- the measurability of balls inside the proofs.


/-!
# Vitali covering estimates

Mathlib's `Vitali.exists_disjoint_subfamily_covering_enlargement_ball` extracts, from a family of
balls of bounded radii, a disjoint subfamily whose enlargements cover every ball of the family.
This file records the integral estimate that the extraction is usually applied for: if the
integral of `G` over each enlarged ball `B(x, 4 r x)` is controlled by the integral of `F` over
`B(x, r x)`, and all the balls `B(x, r x)` lie in a set `S`, then the integral of `G` over a
measurable set containing every centre is controlled by the integral of `F` over `S`.
Stopping-time arguments, such as the proof of Gehring's lemma, use it in place of a
Calderón–Zygmund decomposition.

The closed-ball form `Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall` gives a
measure estimate for two measures: if `t` times the `ν`-measure of each fourfold enlarged ball is
at most the `μ`-integral of `g` over the original ball, then `t * ν S ≤ ∫⁻ g ∂μ`. Taking `ν = μ`
an additive Haar measure gives the weak-type `(1, 1)` Hardy–Littlewood maximal inequality, and a
weight `ν = μ.withDensity w` gives its weighted form of Fefferman and Stein.

## Main statements

* `TauCeti.exists_superset_setLIntegral_le`: summing ball-wise integral estimates over a disjoint
  Vitali subfamily.
* `TauCeti.mul_measure_le_lintegral_of_forall_exists_ball`: the Vitali covering estimate for two
  measures.
-/

section

namespace TauCeti

open _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal

section Summation

variable {α : Type*} [PseudoMetricSpace α] [SeparableSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] {μ : Measure α}

/-- **Summing over a Vitali subfamily.** Let every centre `x ∈ X` carry a radius `0 < r x ≤ rm`
with `B(x, r x) ⊆ S`, and suppose the integral of `G` over each enlarged ball `B(x, 4 r x)` is at
most the integral of `F` over `B(x, r x)`. Then `X` lies in a measurable set `U` on which the
integral of `G` is at most the integral of `F` over `S`. -/
theorem exists_superset_setLIntegral_le {X S : Set α} {r : α → ℝ} {rm : ℝ}
    (hr : ∀ x ∈ X, 0 < r x ∧ r x ≤ rm) (hS : ∀ x ∈ X, ball x (r x) ⊆ S) {G F : α → ℝ≥0∞}
    (hball : ∀ x ∈ X, ∫⁻ y in ball x (4 * r x), G y ∂μ ≤ ∫⁻ y in ball x (r x), F y ∂μ) :
    ∃ U, MeasurableSet U ∧ X ⊆ U ∧ ∫⁻ y in U, G y ∂μ ≤ ∫⁻ y in S, F y ∂μ := by
  -- A disjoint subfamily whose `4`-fold enlargements cover the balls `B(x, r x)`.
  obtain ⟨u, huX, hudisj, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball X
    id r rm (fun a ha => (hr a ha).2) 4 (by norm_num)
  have hucount : u.Countable := hudisj.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun a ha => nonempty_ball.2 (hr a (huX ha)).1)
  have : Countable u := hucount.to_subtype
  refine ⟨⋃ a : u, ball (a : α) (4 * r a),
    (isOpen_iUnion fun _ => isOpen_ball).measurableSet, fun x hx => ?_, ?_⟩
  · obtain ⟨c, hcu, hc⟩ := hucov x hx
    exact mem_iUnion.2 ⟨⟨c, hcu⟩, hc (mem_ball_self (hr x hx).1)⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun a : u => ball (a : α) (r a)) :=
    fun a a' haa' => hudisj a.2 a'.2 (Subtype.coe_injective.ne haa')
  have hUS : (⋃ a : u, ball (a : α) (r a)) ⊆ S := iUnion_subset fun a => hS a (huX a.2)
  calc _ ≤ ∑' a : u, ∫⁻ y in ball (a : α) (4 * r a), G y ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' a : u, ∫⁻ y in ball (a : α) (r a), F y ∂μ := tsum_le_tsum fun a => hball a (huX a.2)
    _ = ∫⁻ y in ⋃ a : u, ball (a : α) (r a), F y ∂μ :=
        (lintegral_iUnion (fun _ => measurableSet_ball) hdisj _).symm
    _ ≤ _ := lintegral_mono_set hUS

end Summation

section TwoMeasures

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [TopologicalSpace.SeparableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X} {t : ℝ≥0∞}

/-- **The Vitali covering estimate**, for two measures. If every point of `S` is the centre of a
ball `ball x r` of radius at most `R` such that `t` times the `ν`-measure of the fourfold enlarged
closed ball `closedBall x (4 * r)` is at most `∫⁻ y in ball x r, g y ∂μ`, then
`t * ν S ≤ ∫⁻ g ∂μ`.

Mathlib's `Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall` extracts a pairwise
disjoint subfamily of those balls whose fourfold enlargements still cover `S`, and disjointness
turns the sum of the integrals over the selected balls into a single integral over their union.
With `ν = μ` an additive Haar measure this is `TauCeti.mul_measure_le_of_forall_exists_ball`; a
weight `ν = μ.withDensity w` gives the weighted maximal inequality. -/
theorem mul_measure_le_lintegral_of_forall_exists_ball {S : Set X} {R : ℝ} {g : X → ℝ≥0∞}
    (hS : ∀ x ∈ S, ∃ r ∈ Ioc 0 R, t * ν (closedBall x (4 * r)) ≤ ∫⁻ y in ball x r, g y ∂μ) :
    t * ν S ≤ ∫⁻ y, g y ∂μ := by
  choose! r hr hle using hS
  obtain ⟨u, hu, hdisj, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall S id r R
      (fun x hx => (hr x hx).2) 4 (by norm_num)
  simp only [id_eq] at hdisj hcov
  have hcount : u.Countable :=
    hdisj.countable_of_nonempty_interior fun x hx =>
      ⟨x, ball_subset_interior_closedBall (mem_ball_self (hr x (hu hx)).1)⟩
  have : Countable u := hcount.to_subtype
  -- The fourfold enlargements of the selected balls cover `S`.
  have hsub : S ⊆ ⋃ b ∈ u, closedBall b (4 * r b) := fun x hx => by
    obtain ⟨b, hb, hball⟩ := hcov x hx
    exact mem_biUnion hb (hball (mem_closedBall_self (hr x hx).1.le))
  -- The selected balls are pairwise disjoint, so the integrals over them add up to at most `∫⁻ g`.
  have hdisj' : Pairwise (Function.onFun Disjoint fun b : u => ball (b : X) (r b)) :=
    fun b b' hbb' =>
      (hdisj b.2 b'.2 (Subtype.coe_injective.ne hbb')).mono ball_subset_closedBall
        ball_subset_closedBall
  calc t * ν S
      ≤ t * ∑' b : u, ν (closedBall (b : X) (4 * r b)) := by
        gcongr
        exact (measure_mono hsub).trans (measure_biUnion_le ν hcount _)
    _ = ∑' b : u, t * ν (closedBall (b : X) (4 * r b)) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' b : u, ∫⁻ y in ball (b : X) (r b), g y ∂μ :=
        _root_.tsum_le_tsum fun b => hle b (hu b.2)
    _ = ∫⁻ y in ⋃ b : u, ball (b : X) (r b), g y ∂μ := by
        rw [lintegral_iUnion (fun b => measurableSet_ball) hdisj']
    _ ≤ ∫⁻ y, g y ∂μ := setLIntegral_le_lintegral _ _

end TwoMeasures

end TauCeti

end
end


/- Source TauCeti.MeasureTheory.Integral.Lebesgue.Truncation, input SHA256 aea702c88a9d8d9c3f4b1856c69fabc925904b61a78e2856e7268201c5146803 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/




-- `Mathlib.Analysis.SpecialFunctions.Pow.Continuity` and
-- `Mathlib.MeasureTheory.Function.SpecialFunctions.Basic` are imported privately: they supply the
-- continuity and measurability of `x ↦ x ^ q` on `ℝ≥0∞` inside the proof of
-- `TauCeti.lintegral_rpow_le_of_forall_le`.



/-!
# Lebesgue integrals of truncations

The truncations `min f M` of a function `f : α → ℝ≥0∞` at finite levels `M` increase to `f`, so by
monotone convergence their Lebesgue integrals tend to that of `f` as `M → ∞`. Neither `f` nor its
integral needs to be finite.

A function `f : α → ℝ≥0∞` of finite Lebesgue integral exceeds a large constant `M` only by an
amount of small integral: `∫⁻ x, f x - M ∂μ → 0` as `M → ∞`. The excess and the truncation
`min f M` add up to `f`, so by superadditivity of the integral the integral of the excess is at
most `∫⁻ f - ∫⁻ min f M`, which tends to `0` by monotone convergence for the truncations.

Cutting the truncations off outside the sets spanning a σ-finite measure also makes every
power of them integrable, so a bound on `∫⁻ φ ^ q` proved for all `φ ≤ G` with `∫⁻ φ ^ q`
finite passes to `∫⁻ G ^ q`. This is the usual way to divide an inequality by a power of the
quantity being estimated.

## Main statements

* `TauCeti.tendsto_lintegral_min_atTop`: `∫⁻ x, min (f x) M ∂μ → ∫⁻ x, f x ∂μ` as `M → ∞`.
* `TauCeti.tendsto_lintegral_tsub_atTop`: the integral of the excess of `f` over the constant `M`
  tends to `0` as `M → ∞`.
* `TauCeti.lintegral_enorm_rpow_eq_setLIntegral`: the `q`-th power integral of a truncation to a
  measurable set is the truncated integral.
* `TauCeti.lintegral_rpow_le_of_forall_le`: a bound on `∫⁻ φ ^ q` for the measurable `φ ≤ G` with
  `∫⁻ φ ^ q` finite is a bound on `∫⁻ G ^ q`.
* `TauCeti.measurable_rpow_mul_setLIntegral_lt`, `TauCeti.measurable_rpow_mul_setLIntegral_le`:
  the weighted upper and lower truncated integrals of `f ^ q` are measurable in the height.
-/

section

namespace TauCeti

open Filter _root_.MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Integrals of truncations.** For `f : α → ℝ≥0∞`, the integrals of its truncations `min f M`
tend to the integral of `f` as the finite level `M` tends to `∞`, whether or not that integral is
finite. -/
theorem tendsto_lintegral_min_atTop {f : α → ℝ≥0∞} :
    Tendsto (fun M : ℝ≥0 ↦ ∫⁻ x, min (f x) M ∂μ) atTop (𝓝 (∫⁻ x, f x ∂μ)) := by
  -- Replace `f` by a measurable minorant with the same integral.
  obtain ⟨g, hgm, hgf, hint⟩ := exists_measurable_le_lintegral_eq μ f
  rw [hint]
  -- Monotone convergence along integer levels for `g`; the integral of `min f M` lies between
  -- the integral of `min g ⌊M⌋₊` and the integral of `f`.
  have hnat : Tendsto (fun n : ℕ ↦ ∫⁻ x, min (g x) n ∂μ) atTop (𝓝 (∫⁻ x, g x ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun _ ↦ (hgm.min measurable_const).aemeasurable)
      (.of_forall fun _ _ _ hmn ↦ min_le_min_left _ (by exact_mod_cast hmn))
      (.of_forall fun x ↦ ?_)
    simpa using tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hnat.comp tendsto_nat_floor_atTop)
    tendsto_const_nhds (fun M ↦ lintegral_mono fun x ↦ min_le_min (hgf x) ?_)
    fun _ ↦ (lintegral_mono fun _ ↦ min_le_left _ _).trans_eq hint
  simpa using ENNReal.coe_le_coe.2 (Nat.floor_le (a := M) zero_le)

/-- **Uniformly small tails.** If `f : α → ℝ≥0∞` has finite Lebesgue integral, then the integral
of its excess `f x - M` over a finite level `M` tends to `0` as `M → ∞`. -/
theorem tendsto_lintegral_tsub_atTop {f : α → ℝ≥0∞} (hfi : ∫⁻ x, f x ∂μ ≠ ∞) :
    Tendsto (fun M : ℝ≥0 ↦ ∫⁻ x, f x - M ∂μ) atTop (𝓝 0) := by
  -- The excess and the truncation at level `M` add up to `f`, and the integral is superadditive.
  have hle (M : ℝ≥0) : ∫⁻ x, f x - M ∂μ ≤ ∫⁻ x, f x ∂μ - ∫⁻ x, min (f x) M ∂μ :=
    ENNReal.le_sub_of_add_le_right
      (ne_top_of_le_ne_top hfi (lintegral_mono fun _ ↦ min_le_left _ _))
      ((le_lintegral_add _ _).trans (lintegral_mono fun x ↦ (tsub_add_min (a := f x)).le))
  have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ∫⁻ x, f x ∂μ))
    (tendsto_lintegral_min_atTop (f := f) (μ := μ)) (.inl hfi)
  rw [tsub_self] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) hle

/-- The `q`-th power integral of a truncation of `f` is a truncated integral of `‖f‖ ^ q`. -/
theorem lintegral_enorm_rpow_eq_setLIntegral {E : Type*} [TopologicalSpace E]
    [ESeminormedAddMonoid E] {q : ℝ} {f g : α → E} {R : Set α} (hR : MeasurableSet R)
    (hg : g =ᵐ[μ] R.indicator f) (hq : 0 < q) :
    ∫⁻ x, ‖g x‖ₑ ^ q ∂μ = ∫⁻ x in R, ‖f x‖ₑ ^ q ∂μ := by
  rw [← lintegral_indicator hR]
  refine lintegral_congr_ae ?_
  filter_upwards [hg] with x hx
  by_cases hxR : x ∈ R <;> simp [hx, hxR, ENNReal.zero_rpow_of_pos hq]

/-- The case of `TauCeti.lintegral_rpow_le_of_forall_le` for a measurable `G`: the truncations
`min G N`, cut off outside the `N`-th spanning set of `μ`, have finite `∫⁻ φ ^ q` and increase to
`G`. -/
private theorem lintegral_rpow_le_of_forall_le_of_measurable [SigmaFinite μ] {G : α → ℝ≥0∞}
    (hG : Measurable G)
    {q : ℝ} (hq : 0 < q) {C : ℝ≥0∞} (h : ∀ φ : α → ℝ≥0∞, Measurable φ → (∀ x, φ x ≤ G x) →
      ∫⁻ x, φ x ^ q ∂μ ≠ ∞ → ∫⁻ x, φ x ^ q ∂μ ≤ C) :
    ∫⁻ x, G x ^ q ∂μ ≤ C := by
  let φ : ℕ → α → ℝ≥0∞ := fun N => (spanningSets μ N).indicator fun x => min (G x) N
  have hφm (N : ℕ) : Measurable (φ N) :=
    (hG.min measurable_const).indicator (measurableSet_spanningSets μ N)
  have hφG (N : ℕ) (x : α) : φ N x ≤ G x := indicator_le (fun x _ => min_le_left _ _) x
  have hφfin (N : ℕ) : ∫⁻ x, φ N x ^ q ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top
      (b := ∫⁻ x, (spanningSets μ N).indicator (fun _ => (N : ℝ≥0∞) ^ q) x ∂μ) ?_
      (lintegral_mono fun x => ?_)
    · rw [lintegral_indicator_const (measurableSet_spanningSets μ N)]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (by simp))
        (measure_spanningSets_lt_top μ N).ne
    · by_cases hx : x ∈ spanningSets μ N
      · simp only [φ, indicator_of_mem hx]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hq.le
      · simp [φ, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hq]
  have hφmono : Monotone φ := fun N N' h x => by
    by_cases hx : x ∈ spanningSets μ N
    · have hx' : x ∈ spanningSets μ N' := monotone_spanningSets μ h hx
      simp only [φ, indicator_of_mem hx, indicator_of_mem hx']
      exact min_le_min_left _ (by exact_mod_cast h)
    · simp [φ, indicator_of_notMem hx]
  -- The truncations increase to `G` pointwise, hence their `q`-th powers increase to `G ^ q`.
  have hsup (x : α) : G x ^ q = ⨆ N, φ N x ^ q := by
    have hGx : G x = ⨆ N, φ N x := by
      refine le_antisymm (le_of_forall_lt fun c hc => ?_) (iSup_le fun N => hφG N x)
      obtain ⟨N₁, hN₁⟩ := ENNReal.exists_nat_gt (hc.trans_le le_top).ne
      obtain ⟨N₂, hN₂⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
      have hx : x ∈ spanningSets μ (max N₁ N₂) := monotone_spanningSets μ (le_max_right _ _) hN₂
      refine lt_iSup_iff.2 ⟨max N₁ N₂, ?_⟩
      simp only [φ, indicator_of_mem hx]
      exact lt_min hc (hN₁.trans_le (by exact_mod_cast le_max_left N₁ N₂))
    rw [hGx]
    exact Monotone.map_iSup_of_continuousAt ENNReal.continuous_rpow_const.continuousAt
      (ENNReal.monotone_rpow_of_nonneg hq.le) (by simp [hq])
  calc ∫⁻ x, G x ^ q ∂μ = ∫⁻ x, ⨆ N, φ N x ^ q ∂μ := by simp_rw [hsup]
    _ = ⨆ N, ∫⁻ x, φ N x ^ q ∂μ :=
        lintegral_iSup (fun N => (hφm N).pow_const q) fun N N' h x =>
          ENNReal.rpow_le_rpow (hφmono h x) hq.le
    _ ≤ C := iSup_le fun N => h (φ N) (hφm N) (hφG N) (hφfin N)

/-- **Monotone convergence through truncations.** For a σ-finite measure `μ` and `0 < q`, if
`∫⁻ φ ^ q ≤ C` for every measurable `φ ≤ G` with `∫⁻ φ ^ q` finite, then `∫⁻ G ^ q ≤ C`, with no
measurability assumption on `G`. -/
theorem lintegral_rpow_le_of_forall_le [SigmaFinite μ] {G : α → ℝ≥0∞} {q : ℝ} (hq : 0 < q)
    {C : ℝ≥0∞} (h : ∀ φ : α → ℝ≥0∞, Measurable φ → (∀ x, φ x ≤ G x) →
      ∫⁻ x, φ x ^ q ∂μ ≠ ∞ → ∫⁻ x, φ x ^ q ∂μ ≤ C) :
    ∫⁻ x, G x ^ q ∂μ ≤ C := by
  -- `G ^ q` has a measurable minorant `g` with the same integral, and `g ^ (1 / q)` is a
  -- measurable minorant of `G`.
  obtain ⟨g, hgm, hgG, hint⟩ := exists_measurable_le_lintegral_eq μ (fun x ↦ G x ^ q)
  have hgG' (x : α) : g x ^ q⁻¹ ≤ G x :=
    (ENNReal.rpow_le_rpow (hgG x) (inv_nonneg.2 hq.le)).trans_eq (ENNReal.rpow_rpow_inv hq.ne' _)
  rw [hint]
  calc ∫⁻ x, g x ∂μ = ∫⁻ x, (g x ^ q⁻¹) ^ q ∂μ := by
        simp_rw [ENNReal.rpow_inv_rpow hq.ne']
    _ ≤ C := lintegral_rpow_le_of_forall_le_of_measurable (hgm.pow_const _) hq
        (fun φ hφ hφg => h φ hφ fun x => (hφg x).trans (hgG' x))

/-- The weighted upper truncated integral of `f ^ q` is measurable in the height: it is the product
of a measurable function and a monotone or antitone one. -/
theorem measurable_rpow_mul_setLIntegral_lt {f : α → ℝ≥0∞} {c : ℝ} (q s : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal (t ^ s) *
      ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ^ q ∂μ := by
  refine ((measurable_id.pow measurable_const).ennreal_ofReal).mul ?_
  rcases le_total 0 c with hc | hc
  · refine Antitone.measurable fun t₁ t₂ ht => lintegral_mono_set fun x hx => ?_
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by nlinarith)) hx
  · refine Monotone.measurable fun t₁ t₂ ht => lintegral_mono_set fun x hx => ?_
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by nlinarith)) hx

/-- The weighted lower truncated integral of `f ^ q` is measurable in the height: it is the product
of a measurable function and a monotone or antitone one. -/
theorem measurable_rpow_mul_setLIntegral_le {f : α → ℝ≥0∞} {c : ℝ} (q s : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal (t ^ s) *
      ∫⁻ x in {x | f x ≤ ENNReal.ofReal (c * t)}, f x ^ q ∂μ := by
  refine ((measurable_id.pow measurable_const).ennreal_ofReal).mul ?_
  rcases le_total 0 c with hc | hc
  · refine Monotone.measurable fun t₁ t₂ ht => lintegral_mono_set fun x hx => ?_
    exact le_trans hx (ENNReal.ofReal_le_ofReal (by nlinarith))
  · refine Antitone.measurable fun t₁ t₂ ht => lintegral_mono_set fun x hx => ?_
    exact le_trans hx (ENNReal.ofReal_le_ofReal (by nlinarith))

end TauCeti

end
end


/- Source TauCeti.Analysis.SpecialFunctions.Pow.Real, input SHA256 c55e84179ba906b5cdfae21766772c4b544ccf9b476471e32cda36c1367c04e1 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
# Real powers

The inverse square root is the real power with exponent `-1/2`: `(√x)⁻¹ = x ^ (-1 / 2)`. Like
Mathlib's `Real.sqrt_eq_rpow`, this holds for every real `x`. For `x < 0` both sides vanish: the
square root is `0`, and `x ^ y = exp (log x * y) * cos (y * π)` has the factor `cos (-π / 2) = 0`.
This is the form in which a kernel `1 / √d` is compared with the singular powers `|x - c| ^ (-1/2)`.
For `0 ≤ t`, its natural powers are `(√t)⁻¹ ^ n = t ^ (-n/2)`, the factor of a parabolic scaling.
Splitting `1 - x² = (1 - x) (1 + x)` gives `(1 - x) (1 - x²)^(-1/2) = √(1 - x) / √(1 + x)`,
again for every real `x`.

Eventually along a filter on which `x` is positive, the power `x ^ q` is `exp (q * log x)`. This is
the form in which power weights `x ^ q` are compared with exponential tilting weights.

The square root of a natural power of a nonnegative real is the real power with half the exponent:
`√(x ^ n) = x ^ (n / 2)`. This is the form in which a determinant `det (c • G) = c ^ n det G` of
an `n × n` matrix contributes to a volume density `√(det G)`.

In particular `x ^ (3 / 2) = x * √x`.

A real power of a nonnegative base can also be written as a power of its square:
`(x ^ 2) ^ (s / 2) = x ^ s`, and as the square of a power: `(x ^ (s / 2)) ^ 2 = x ^ s`.

For `i < d`, comparing the `(d - i)`-th root `x ^ (1 / (d - i))` with `y` is comparing `x` with
the natural power `y ^ (d - i)`, the form in which spectral values of polynomials are bounded.

For `n ≠ 0`, the `n`-th power of `x ^ (1 - 1/n)` is `x ^ (n - 1)` for nonnegative `x`, the form in
which the volume factor `V ^ (1 - 1/n)` of an isoperimetric inequality is raised to the `n`-th
power.

Rescaling a power law: if `X ≤ N` and `C = C₀ N / R ^ α / 2`, then `C₀ (r / R) ^ α X ≤ 2 (C r ^ α)`
for `r ≥ 0`, `R > 0` and `C₀ ≥ 0`.

A natural power `b ^ n` with `1 ≤ b` and `n ≤ δ r` is at most `(b ^ δ) ^ r`, which turns a degree
bound with a real factor `δ` into a bound by an `r`-th power.

For a positive base `a`, the real powers `(a ^ (n + 1)) ^ B` and `(a ^ n) ^ C` multiply to
`a ^ B * (a ^ (B + C)) ^ n`, a geometric term in `n`. This is how dyadic annuli are summed against
a geometric series.
For `1 ≤ b`, moving the exponent of `b ^ (s y)` to `s x` with `|x - y| ≤ L` costs at most the
factor `b ^ (|s| L)`. This compares dyadic weights `2 ^ (s j)` and `2 ^ (s k)` at nearby indices.
For `1 ≤ b`, `s ≤ 0` and `y ≤ x`, `b ^ (s x) b ^ (-s y) = b ^ (s (x - y)) ≤ 1`: a weight of
nonpositive regularity at a larger index absorbs the inverse weight at a smaller one.
For `0 < x` and natural numbers `a ≤ b`, `(x ^ a / x ^ b) ^ M = x ^ (-(M |b - a|))`, the form of the
off-diagonal decay `2 ^ (-M |j - k|)` between dyadic indices `j` and `k`.

The geometric weight `(b ^ (-s)) ^ d` cancels the excess of the dyadic weight `b ^ (s (d + k))`
over `b ^ (s k)`, which is how the pieces of higher index are summed against a geometric series.

A power `x ^ y` of a nonnegative real with exponent `0 ≤ y ≤ 1` is at most `1 + x`, which bounds
the fractional powers `T ^ (α / 2)` and `√T` of a time horizon uniformly by `1 + T`.

A positive power `x ↦ x ^ a` maps the open unit interval onto itself, with inverse `y ↦ y ^ a⁻¹`.
This is the image needed when a change of variables `y = x ^ a` is performed on `(0, 1)`.

A real number whose natural powers grow at most polynomially, `r ^ n ≤ C * (1 + n) ^ s` for all
`n`, is at most `1`. This is how a spectral radius bound is read off from polynomially growing
norms, as for the monomials of a weighted Sobolev algebra.
Likewise, if `n ^ b ≤ C * n ^ a` for every natural number `n`, then `b ≤ a`; this is how a
power-law exponent is read off from testing an inequality on `n` copies of one vector.

A two-sided real exponential with positive decay rate is little-o of every real power of
`|x|` outside compact subsets of the real line.

A positive real raised to a finitely supported sum of exponents is the product of the powers:
`a ^ (∑ᶠ i, f i) = ∏ᶠ i, a ^ f i`, the `finsum` form of `Real.rpow_sum_of_pos`.

An exponential upper bound on a nonnegative base passes to its nonnegative real powers: if
`0 ≤ A ≤ e^{-t}` and `0 ≤ c`, then `A ^ c ≤ e^{-c t}`. This is how a bound `|q| ≤ e^{-t}` on a
nome is turned into bounds on the fractional powers `|q| ^ c` in a product estimate.

A nonnegative factor splits off a real power of any real number, including a negative one:
`(a t) ^ z = a ^ z t ^ z` for `0 ≤ a`. For `t < 0` both sides carry the factor `cos (z π)`. This is
the form in which a positive rescaling is pulled out of a power without a sign hypothesis.

A common nonnegative factor comes out of a weighted geometric mean:
`(c a) ^ (1 - θ) (c b) ^ θ = c a ^ (1 - θ) b ^ θ` for `0 ≤ c`. This is how a common factor is
pulled out of the bound `A ^ (1 - θ) B ^ θ` produced by an interpolation argument.

For nonnegative `a`, `C`, `I` and `q > 0`, a bound `a ≤ C * I ^ (1 / q)` is equivalent to its
`q`-th power `a ^ q ≤ C ^ q * I`. This is how a domination estimate by an `L^q` norm is compared
with the corresponding integral of `q`-th powers.

## Main results

* `Real.inv_sqrt_eq_rpow`: `(√x)⁻¹ = x ^ (-1 / 2)` for every real `x`.
* `Real.inv_sqrt_pow_eq_rpow`: `(√t)⁻¹ ^ n = t ^ (-n/2)` for `0 ≤ t`.
* `Real.one_sub_mul_one_sub_sq_rpow_neg_one_div_two`:
  `(1 - x) (1 - x²)^(-1/2) = √(1 - x) / √(1 + x)` for every real `x`.
* `Real.rpow_eventuallyEq_exp_mul_log`: `x ^ q = exp (q * log x)` eventually along a filter on
  which `x` is eventually positive.
* `Real.sqrt_pow_eq_rpow`: `√(x ^ n) = x ^ (n / 2)` for `0 ≤ x`.
* `Real.pow_sqrt_eq_rpow`: `√x ^ n = x ^ (n / 2)` for `0 ≤ x`.
* `Real.sq_rpow_div_two`: `(x ^ 2) ^ (s / 2) = x ^ s` for `0 ≤ x`.
* `Real.rpow_div_two_sq`: `(x ^ (s / 2)) ^ 2 = x ^ s` for `0 ≤ x`.
* `Real.rpow_one_div_natCast_sub_le_iff`: `x ^ (1 / (d - i)) ≤ y ↔ x ≤ y ^ (d - i)` for `i < d`
  and nonnegative `x`, `y`.
* `Real.rpow_one_sub_inv_natCast_pow`: `(x ^ (1 - 1/n)) ^ n = x ^ (n - 1)` for `0 ≤ x` and
  `n ≠ 0`.
* `Real.pow_le_rpow_pow_of_le_mul`: `b ^ n ≤ (b ^ δ) ^ r` when `1 ≤ b` and `n ≤ δ r`.
* `Real.pow_succ_rpow_mul_pow_rpow`: `(a ^ (n + 1)) ^ B * (a ^ n) ^ C = a ^ B * (a ^ (B + C)) ^ n`
  for `0 < a`.
* `Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul`: `b ^ (s x) ≤ b ^ (|s| L) b ^ (s y)` when `1 ≤ b`
  and `|x - y| ≤ L`.
* `Real.rpow_mul_mul_rpow_neg_mul_le_one`: `b ^ (s x) b ^ (-s y) ≤ 1` when `1 ≤ b`, `s ≤ 0` and
  `y ≤ x`.
* `Real.pow_div_pow_pow_eq_rpow_of_le`: `(x ^ a / x ^ b) ^ M = x ^ (-(M |b - a|))` for `0 < x`
  and `a ≤ b`.
* `Real.rpow_mul_natCast_le_of_mem_Ico`, `Real.rpow_mul_natCast_le_of_mem_Ico'`:
  `b ^ (s k) ≤ b ^ (|s| L) b ^ (s j)` and `b ^ (s j) ≤ b ^ (|s| L) b ^ (s k)` when `1 ≤ b` and
  the natural number `k` lies in the window `j - L ≤ k < j + L`.
* `Real.rpow_neg_pow_mul_rpow_mul_natCast_add`: `(b ^ (-s)) ^ d b ^ (s (d + k)) = b ^ (s k)` for
  `0 < b` and natural numbers `d`, `k`.
* `Real.rpow_le_one_add`: `x ^ y ≤ 1 + x` for `0 ≤ x` and `0 ≤ y ≤ 1`.
* `Real.image_rpow_Ioo_zero_one`: a positive power maps the open unit interval onto itself.
* `Real.tendsto_pow_div_mul_sub_pow_atTop`: `D ^ n / (n ω (D ^ n - ρ ^ n)) → (n ω)⁻¹` as `D → ∞`.
* `Real.le_one_of_forall_pow_le_mul_rpow`: `r ≤ 1` when `r ^ n ≤ C * (1 + n) ^ s` for all `n`.
* `Real.le_of_forall_natCast_rpow_le_mul_rpow`: `b ≤ a` when `n ^ b ≤ C * n ^ a` for all `n`.
* `TauCeti.exp_neg_mul_abs_isLittleO_abs_rpow_cocompact`: a positive-rate exponential beats every
  real power at both ends of the real line.
* `Real.rpow_le_exp_neg_mul`: `A ^ c ≤ e^{-c t}` when `0 ≤ A ≤ e^{-t}` and `0 ≤ c`.
* `Real.mul_rpow_of_nonneg_left`: `(a t) ^ z = a ^ z t ^ z` for `0 ≤ a` and every real `t`.
* `Real.mul_rpow_one_sub_mul_mul_rpow`: `(c a) ^ (1 - θ) (c b) ^ θ = c a ^ (1 - θ) b ^ θ` for
  `0 ≤ c`.
* `Real.le_rpow_mul_rpow_of_le_of_le`: `P ≤ A` and `P ≤ B` give `P ≤ A ^ δ B ^ (1 - δ)` for
  `0 ≤ P` and `0 ≤ δ ≤ 1`.
* `Real.rpow_le_mul_of_mul_le_of_inv_le`: from `a * b ≤ K` and `t⁻¹ ≤ c * b ^ q`, deduce
  `a ^ q ≤ K ^ q * c * t`.
* `Real.le_mul_rpow_one_div_iff`: `a ≤ C * I ^ (1 / q) ↔ a ^ q ≤ C ^ q * I` for nonnegative
  `a`, `C`, `I` and `0 < q`.
* `Real.exists_le_mul_rpow_lt_of_neg`: for `0 < ε` and `p < 0`, arbitrarily large `R'` satisfy
  `M * R' ^ p < ε`.
* `Real.rpow_sub_mul_mul_rpow_mul`: `x ^ ((s - a) t) x ^ (a t) = x ^ (s t)` for `0 < x`.
* `Real.rpow_mul_le_rpow_add_one`: `T ^ S * x ≤ R' ^ (S + 1)` for `0 < R' ≤ T`, `x ≤ T` and
  `S + 1 ≤ 0`.
* `Function.HasFiniteSupport.hasFiniteMulSupport_fun_rpow`: real powers with finitely supported
  exponents have finite multiplicative support.
* `Real.rpow_finsum_of_pos`: `a ^ (∑ᶠ i, f i) = ∏ᶠ i, a ^ f i` for `0 < a` and finitely supported
  `f`.
* `Real.le_sqrt_mul_rpow_sub_one_of_sq_le`: `x ≤ √B * d ^ (β - 1)` when
  `d ^ 2 * x ^ 2 ≤ B * d ^ (2 * β)` with `d > 0`, the step turning a mean-value bound on `d ^ 2 *
  x ^ 2` into a pointwise power bound on `x`.
* `Finsupp.prod_pow_rpow`: `(μ.prod (c · ^ ·)) ^ a = μ.prod fun i k ↦ (c i ^ a) ^ k` for `c`
  nonnegative on `μ.support`.
-/

section

open Filter Topology Asymptotics

namespace Real

/-- The inverse square root is the real power with exponent `-1 / 2`: `(√x)⁻¹ = x ^ (-1 / 2)`,
for every real `x`. -/
theorem inv_sqrt_eq_rpow (x : ℝ) : (√x)⁻¹ = x ^ (-1 / 2 : ℝ) := by
  rw [show (-1 / 2 : ℝ) = -2⁻¹ by norm_num]
  rcases le_or_gt 0 x with hx | hx
  · rw [sqrt_eq_rpow, rpow_neg hx, one_div]
  · rw [sqrt_eq_zero'.mpr hx.le, inv_zero, rpow_def_of_neg hx, neg_mul, cos_neg, inv_mul_eq_div,
      cos_pi_div_two, mul_zero]

/-- A natural power of the inverse square root is a real power: `(√t)⁻¹ ^ n = t ^ (-n/2)` for
`0 ≤ t`. This is the factor of a parabolic scaling `x ↦ (√t)⁻¹ • x` in dimension `n`. -/
theorem inv_sqrt_pow_eq_rpow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : (√t)⁻¹ ^ n = t ^ (-(n : ℝ) / 2) := by
  rw [rpow_div_two_eq_sqrt _ ht, rpow_neg (sqrt_nonneg t), rpow_natCast, inv_pow]

/-- For every real `x`, `(1 - x) (1 - x²)^(-1/2) = √(1 - x) / √(1 + x)`. For `|x| > 1` both
sides vanish, and at `x = -1` both are `0` by the conventions `0 ^ y = 0` for `y ≠ 0` and
`a / 0 = 0`. This is the form in which the integrand `(1 - k sin θ) (1 - k² sin² θ)^(-1/2)` of a
complete elliptic integral is bounded. -/
theorem one_sub_mul_one_sub_sq_rpow_neg_one_div_two (x : ℝ) :
    (1 - x) * (1 - x ^ 2) ^ (-1 / 2 : ℝ) = √(1 - x) / √(1 + x) := by
  rw [← inv_sqrt_eq_rpow,
    show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
  rcases le_or_gt 0 (1 - x) with h | h
  · have hs := mul_self_mul_inv √(1 - x)
    rw [mul_self_sqrt h] at hs
    rw [sqrt_mul h, mul_inv, ← mul_assoc, hs, div_eq_mul_inv]
  · rw [sqrt_eq_zero'.2 h.le, zero_div, sqrt_eq_zero'.2 (by nlinarith), inv_zero, mul_zero]

/-- Along a filter on which `x` is eventually positive, `x ^ q` is eventually `exp (q * log x)`. -/
theorem rpow_eventuallyEq_exp_mul_log {l : Filter ℝ} (hpos : ∀ᶠ x in l, 0 < x) (q : ℝ) :
    (fun x => x ^ q) =ᶠ[l] fun x => exp (q * log x) :=
  hpos.mono fun _ hx => (rpow_def_of_pos hx q).trans (congrArg exp (mul_comm _ _))

/-- The square root of a natural power of a nonnegative real is the real power with half the
exponent: `√(x ^ n) = x ^ (n / 2)`. -/
theorem sqrt_pow_eq_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √(x ^ n) = x ^ ((n : ℝ) / 2) := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx, mul_one_div]

/-- A natural power of the square root of a nonnegative real is the real power with half the
exponent: `√x ^ n = x ^ (n / 2)`. -/
theorem pow_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √x ^ n = x ^ ((n : ℝ) / 2) := by
  rw [← rpow_natCast, ← rpow_div_two_eq_sqrt _ hx]

/-- The power `x ^ (3 / 2)` is `x * √x` for every real `x`. For `x < 0` both sides vanish: the
square root is `0`, and `x ^ (3 / 2)` has the factor `cos (3 π / 2) = 0`. -/
theorem rpow_three_div_two_eq_mul_sqrt (x : ℝ) : x ^ (3 / 2 : ℝ) = x * √x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add' hx (by norm_num), rpow_one,
      ← sqrt_eq_rpow]
  · rw [sqrt_eq_zero'.mpr hx.le, mul_zero, rpow_def_of_neg hx,
      show 3 / 2 * π = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero, mul_zero]

/-- For a nonnegative real number `a`, taking the real power `s / 2` of `a ^ 2` gives `a ^ s`. -/
@[simp]
theorem sq_rpow_div_two {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (a ^ 2) ^ (s / 2) = a ^ s := by
  rw [rpow_div_two_eq_sqrt s (sq_nonneg a), sqrt_sq ha]

/-- For a nonnegative real number `a`, squaring the real power `a ^ (s / 2)` gives `a ^ s`. -/
@[simp]
theorem rpow_div_two_sq {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (a ^ (s / 2)) ^ 2 = a ^ s := by
  rw [← rpow_mul_natCast ha, Nat.cast_ofNat, div_mul_cancel₀ s two_ne_zero]

/-- For `i < d`, the `(d - i)`-th root of a nonnegative `x` is at most a nonnegative `y` exactly
when `x ≤ y ^ (d - i)`. -/
theorem rpow_one_div_natCast_sub_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {d i : ℕ}
    (h : i < d) : x ^ (1 / (d - i : ℝ)) ≤ y ↔ x ≤ y ^ (d - i) := by
  rw [← Nat.cast_sub h.le, one_div,
    rpow_inv_le_iff_of_pos hx hy (by exact_mod_cast Nat.sub_pos_of_lt h), rpow_natCast]

/-- For `n ≠ 0` and nonnegative `x`, the `n`-th power of `x ^ (1 - 1/n)` is `x ^ (n - 1)`. -/
theorem rpow_one_sub_inv_natCast_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ (1 - (n : ℝ)⁻¹)) ^ n = x ^ (n - 1) := by
  rw [← rpow_mul_natCast hx, sub_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul,
    ← Nat.cast_pred (Nat.pos_of_ne_zero hn), rpow_natCast]

/-- A natural power `b ^ n` with `1 ≤ b` and `n ≤ δ r` is at most `(b ^ δ) ^ r`. This converts a
degree bound `n ≤ δ r` with a real factor `δ` into a bound by an `r`-th power. -/
theorem pow_le_rpow_pow_of_le_mul {b δ : ℝ} (hb : 1 ≤ b) {n r : ℕ} (hn : (n : ℝ) ≤ δ * r) :
    b ^ n ≤ (b ^ δ) ^ r := by
  rw [← rpow_mul_natCast (by linarith), ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hb hn

/-- Real powers of consecutive natural powers of a positive base combine into a geometric term:
`(a ^ (n + 1)) ^ B * (a ^ n) ^ C = a ^ B * (a ^ (B + C)) ^ n`. This is the form in which the
contributions of the annuli `a ^ n ≤ r < a ^ (n + 1)` are compared with a geometric series. -/
theorem pow_succ_rpow_mul_pow_rpow {a : ℝ} (ha : 0 < a) (B C : ℝ) (n : ℕ) :
    (a ^ (n + 1)) ^ B * (a ^ n) ^ C = a ^ B * (a ^ (B + C)) ^ n := by
  rw [← rpow_natCast_mul ha.le, ← rpow_natCast_mul ha.le, ← rpow_add ha,
    ← rpow_mul_natCast ha.le, ← rpow_add ha]
  congr 1
  push_cast
  ring

/-- For `1 ≤ b`, moving the exponent of `b ^ (s y)` to `s x` with `|x - y| ≤ L` costs at most the
factor `b ^ (|s| L)`. -/
theorem rpow_mul_le_rpow_abs_mul_mul_rpow_mul {b : ℝ} (hb : 1 ≤ b) (s : ℝ) {x y L : ℝ}
    (h : |x - y| ≤ L) : b ^ (s * x) ≤ b ^ (|s| * L) * b ^ (s * y) := by
  rw [← rpow_add (by linarith)]
  refine rpow_le_rpow_of_exponent_le hb ?_
  have : s * (x - y) ≤ |s| * L := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg s)
  linarith

/-- For `1 ≤ b` and a natural number `k` in the window `j - L ≤ k < j + L`, moving the exponent
of `b ^ (s j)` to `s k` costs at most the factor `b ^ (|s| L)`. -/
theorem rpow_mul_natCast_le_of_mem_Ico {b : ℝ} (hb : 1 ≤ b) (s : ℝ) {j k L : ℕ}
    (hk : k ∈ Finset.Ico (j - L) (j + L)) : b ^ (s * k) ≤ b ^ (|s| * L) * b ^ (s * j) := by
  rw [Finset.mem_Ico] at hk
  refine rpow_mul_le_rpow_abs_mul_mul_rpow_mul hb s (abs_sub_le_iff.2 ⟨?_, ?_⟩)
  all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)

/-- For `1 ≤ b` and a natural number `k` in the window `j - L ≤ k < j + L`, moving the exponent
of `b ^ (s k)` to `s j` costs at most the factor `b ^ (|s| L)`. -/
theorem rpow_mul_natCast_le_of_mem_Ico' {b : ℝ} (hb : 1 ≤ b) (s : ℝ) {j k L : ℕ}
    (hk : k ∈ Finset.Ico (j - L) (j + L)) : b ^ (s * j) ≤ b ^ (|s| * L) * b ^ (s * k) := by
  rw [Finset.mem_Ico] at hk
  refine rpow_mul_le_rpow_abs_mul_mul_rpow_mul hb s (abs_sub_le_iff.2 ⟨?_, ?_⟩)
  all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)

/-- For `1 ≤ b`, `s ≤ 0` and `y ≤ x`, `b ^ (s x) b ^ (-s y) = b ^ (s (x - y)) ≤ 1`. -/
theorem rpow_mul_mul_rpow_neg_mul_le_one {b : ℝ} (hb : 1 ≤ b) {s : ℝ} (hs : s ≤ 0) {x y : ℝ}
    (hxy : y ≤ x) : b ^ (s * x) * b ^ (-s * y) ≤ 1 := by
  rw [← rpow_add (by linarith)]
  refine rpow_le_one_of_one_le_of_nonpos hb ?_
  nlinarith

/-- For `0 < b`, the geometric weight `(b ^ (-s)) ^ d` turns the dyadic weight `b ^ (s (d + k))`
back into `b ^ (s k)`. -/
theorem rpow_neg_pow_mul_rpow_mul_natCast_add {b : ℝ} (hb : 0 < b) (s : ℝ) (d k : ℕ) :
    (b ^ (-s)) ^ d * b ^ (s * (d + k : ℕ)) = b ^ (s * k) := by
  rw [← rpow_mul_natCast hb.le, ← rpow_add hb]
  push_cast
  ring_nf

/-- A power of a nonnegative real with exponent in `[0, 1]` is at most `1 + x`: `x ^ y ≤ 1` for
`x ≤ 1` and `x ^ y ≤ x` for `1 ≤ x`. -/
theorem rpow_le_one_add {x y : ℝ} (hx : 0 ≤ x) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) : x ^ y ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · linarith [rpow_le_one hx h hy₀]
  · linarith [rpow_le_self_of_one_le h hy₁]

/-- A positive power `x ↦ x ^ a` maps the open unit interval onto itself. -/
theorem image_rpow_Ioo_zero_one {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ ↦ x ^ a) '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨y ^ a⁻¹, ⟨rpow_pos_of_pos hy.1 _,
    rpow_lt_one hy.1.le hy.2 (inv_pos.mpr ha)⟩, rpow_inv_rpow hy.1.le ha.ne'⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨rpow_pos_of_pos hx.1 a, rpow_lt_one hx.1.le hx.2 ha⟩

/-- A real number whose natural powers grow at most polynomially is at most `1`: otherwise
`r ^ x = exp (log r * x)` with `log r > 0` outgrows every power of `1 + x`. -/
theorem le_one_of_forall_pow_le_mul_rpow {r C s : ℝ}
    (h : ∀ n : ℕ, r ^ n ≤ C * (1 + n) ^ s) : r ≤ 1 := by
  by_contra! h1
  have h0 : 0 < r := zero_lt_one.trans h1
  have hlim : Tendsto (fun n : ℕ ↦ C * r * ((1 + n) ^ s / r ^ (1 + (n : ℝ)))) atTop (𝓝 0) := by
    simpa [rpow_def_of_pos h0] using
      (((isLittleO_rpow_exp_pos_mul_atTop s (log_pos h1)).comp_tendsto
        (tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop)).tendsto_div_nhds_zero
          ).const_mul (C * r)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  refine hn.not_ge ?_
  rw [rpow_add h0, rpow_one, rpow_natCast, mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
  calc r * r ^ n ≤ r * (C * (1 + n) ^ s) := by gcongr; exact h n
    _ = C * r * (1 + n) ^ s := by ring

/-- If `n ^ b ≤ C * n ^ a` for every natural number `n`, then `b ≤ a`: otherwise
`n ^ (b - a)` eventually exceeds `C`. -/
theorem le_of_forall_natCast_rpow_le_mul_rpow {a b C : ℝ}
    (h : ∀ n : ℕ, (n : ℝ) ^ b ≤ C * (n : ℝ) ^ a) : b ≤ a := by
  by_contra! hab
  have hev := ((tendsto_rpow_atTop (sub_pos.2 hab)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop C)
  obtain ⟨n, hCn, hn⟩ := (hev.and (eventually_gt_atTop 0)).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := h n
  rw [← sub_add_cancel b a, rpow_add hn'] at hb
  have hpos := rpow_pos_of_pos hn' a
  simp only [Function.comp_apply] at hCn
  nlinarith

/-- If `0 ≤ A ≤ e^{-t}` and `0 ≤ c`, then `A ^ c ≤ e^{-c t}`. -/
theorem rpow_le_exp_neg_mul {A t c : ℝ} (hA : 0 ≤ A) (hAt : A ≤ exp (-t)) (hc : 0 ≤ c) :
    A ^ c ≤ exp (-(c * t)) := by
  refine (rpow_le_rpow hA hAt hc).trans_eq ?_
  rw [← exp_mul]
  ring_nf

/-- Real powers distribute over a product whose first factor is nonnegative, with no condition on
the second factor: for `t < 0` both sides carry the same factor `cos (z π)`. -/
theorem mul_rpow_of_nonneg_left {a : ℝ} (ha : 0 ≤ a) (t z : ℝ) :
    (a * t) ^ z = a ^ z * t ^ z := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp [zero_rpow hz]
  · rcases le_or_gt 0 t with ht | ht
    · exact mul_rpow ha.le ht
    · rw [rpow_def_of_neg (mul_neg_of_pos_of_neg ha ht), rpow_def_of_neg ht, rpow_def_of_pos ha,
        log_mul ha.ne' ht.ne, add_mul, exp_add]
      ring

/-- A common factor `c ≥ 0` comes out of a weighted geometric mean:
`(c a) ^ (1 - θ) (c b) ^ θ = c (a ^ (1 - θ) b ^ θ)`, for all real `a`, `b` and `θ`. -/
theorem mul_rpow_one_sub_mul_mul_rpow {c : ℝ} (hc : 0 ≤ c) (a b θ : ℝ) :
    (c * a) ^ (1 - θ) * (c * b) ^ θ = c * (a ^ (1 - θ) * b ^ θ) := by
  rw [mul_rpow_of_nonneg_left hc, mul_rpow_of_nonneg_left hc, mul_mul_mul_comm,
    ← rpow_add' hc (by simp), sub_add_cancel, rpow_one]

/-- **Interpolating two upper bounds.** If `0 ≤ P ≤ A` and `P ≤ B`, then `P ≤ A^δ B^(1 - δ)` for
every `0 ≤ δ ≤ 1`; in particular `min A B ≤ A^δ B^(1 - δ)` for `A, B ≥ 0`. -/
theorem le_rpow_mul_rpow_of_le_of_le {P A B δ : ℝ} (hP : 0 ≤ P) (hA : P ≤ A) (hB : P ≤ B)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : P ≤ A ^ δ * B ^ (1 - δ) := by
  calc P = P ^ δ * P ^ (1 - δ) := by
        rw [← rpow_add' hP (by norm_num), add_sub_cancel, rpow_one]
    _ ≤ A ^ δ * B ^ (1 - δ) := mul_le_mul (rpow_le_rpow hP hA hδ0)
        (rpow_le_rpow hP hB (by linarith)) (by positivity)
        (rpow_nonneg (hP.trans hA) _)

/-- For `a, C, I ≥ 0` and `q > 0`, `a ≤ C * I ^ (1 / q)` if and only if `a ^ q ≤ C ^ q * I`. -/
theorem le_mul_rpow_one_div_iff {a C I q : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hI : 0 ≤ I)
    (hq : 0 < q) : a ≤ C * I ^ (1 / q) ↔ a ^ q ≤ C ^ q * I := by
  rw [← rpow_le_rpow_iff ha (by positivity) hq, mul_rpow hC (by positivity), one_div,
    rpow_inv_rpow hI hq.ne']

/-- For `0 < ε` and `p < 0`, arbitrarily large `R'` satisfy `M * R' ^ p < ε`. -/
theorem exists_le_mul_rpow_lt_of_neg {M ε p : ℝ} (R : ℝ) (hε : 0 < ε) (hp : p < 0) :
    ∃ R', R ≤ R' ∧ M * R' ^ p < ε := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.2 hp)).const_mul M
  rw [mul_zero] at h
  simp only [neg_neg] at h
  exact ((Filter.eventually_ge_atTop R).and (h.eventually_lt_const hε)).exists

/-- If `0 < R' ≤ T`, `x ≤ T` and `S + 1 ≤ 0`, then `T ^ S * x ≤ R' ^ (S + 1)`: the bound
`T ^ S * x ≤ T ^ (S + 1)` followed by antitonicity of `r ↦ r ^ (S + 1)` for a nonpositive
exponent. -/
theorem rpow_mul_le_rpow_add_one {T S R' x : ℝ} (hR' : 0 < R') (hTR' : R' ≤ T)
    (hS1 : S + 1 ≤ 0) (hx : x ≤ T) : T ^ S * x ≤ R' ^ (S + 1) :=
  have hT : 0 < T := hR'.trans_le hTR'
  calc T ^ S * x ≤ T ^ S * T := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = T ^ (S + 1) := (rpow_add_one hT.ne' S).symm
    _ ≤ R' ^ (S + 1) := rpow_le_rpow_of_nonpos hR' hTR' hS1

/-- The limit of the ratio `D ^ n / (n ω (D ^ n - ρ ^ n))` as `D → ∞` is `(n ω)⁻¹`, for every real
`ρ` and `n ≠ 0`. -/
theorem tendsto_pow_div_mul_sub_pow_atTop {n : ℕ} {ω : ℝ} (hn0 : n ≠ 0) (ρ : ℝ) :
    Tendsto (fun D : ℝ => D ^ n / (n * ω * (D ^ n - ρ ^ n))) atTop (𝓝 ((n * ω)⁻¹)) := by
  have h₁ : Tendsto (fun D : ℝ => (ρ / D) ^ n) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := ρ)).div_atTop tendsto_id).pow n
    rwa [zero_pow hn0] at h
  have h₂ := (tendsto_const_nhds (x := (n * ω)⁻¹)).mul
    ((tendsto_const_nhds (x := (1 : ℝ)).sub h₁).inv₀ (by norm_num))
  rw [sub_zero, inv_one, mul_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop |ρ|] with D hD
  have hD0 : 0 < D := (abs_nonneg ρ).trans_lt hD
  have hDρ : D ^ n - ρ ^ n ≠ 0 := by
    have : ρ ^ n < D ^ n :=
      (le_abs_self _).trans_lt (by rw [abs_pow]; exact pow_lt_pow_left₀ hD (abs_nonneg ρ) hn0)
    exact (sub_pos.2 this).ne'
  rw [div_pow, one_sub_div (pow_pos hD0 n).ne', inv_div]
  field_simp

/-- `ρ ^ γ ≤ R₁ ^ (γ - β) ρ ^ β` for `0 < ρ ≤ R₁` and `β ≤ γ`. -/
theorem rpow_le_rpow_sub_mul_rpow {ρ R₁ β γ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R₁) (hβγ : β ≤ γ) :
    ρ ^ γ ≤ R₁ ^ (γ - β) * ρ ^ β :=
  calc ρ ^ γ = ρ ^ (γ - β) * ρ ^ β := by rw [← rpow_add hρ, sub_add_cancel]
    _ ≤ R₁ ^ (γ - β) * ρ ^ β := by gcongr

/-- Trading `a` orders in a scaled exponent: `x ^ ((s - a) t) x ^ (a t) = x ^ (s t)` for
`0 < x`. -/
theorem rpow_sub_mul_mul_rpow_mul {x : ℝ} (hx : 0 < x) (s a t : ℝ) :
    x ^ ((s - a) * t) * x ^ (a * t) = x ^ (s * t) := by
  rw [← rpow_add hx, ← add_mul, sub_add_cancel]

/-- For `0 < x` and natural numbers `a ≤ b`, `(x ^ a / x ^ b) ^ M = x ^ (-(M |b - a|))`. -/
theorem pow_div_pow_pow_eq_rpow_of_le {x : ℝ} (hx : 0 < x) {a b : ℕ} (hab : a ≤ b) (M : ℕ) :
    (x ^ a / x ^ b) ^ M = x ^ (-(M * |(b : ℝ) - a|)) := by
  rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hab)), ← rpow_natCast _ M, ← rpow_natCast x a,
    ← rpow_natCast x b, ← rpow_sub hx, ← rpow_mul hx.le]
  congr 1
  ring

/-- If `a * b ≤ K` and `t⁻¹ ≤ c * b ^ q` with `a, b ≥ 0`, `t > 0` and `q ≥ 0`, then
`a ^ q ≤ K ^ q * c * t`. -/
theorem rpow_le_mul_of_mul_le_of_inv_le {a b K c t q : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b ≤ K) (hx : t⁻¹ ≤ c * b ^ q) (ht : 0 < t) :
    a ^ q ≤ K ^ q * c * t := by
  have hc : 0 ≤ c := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hc).le (rpow_nonneg hb q)
    linarith [inv_pos.2 ht]
  have hone : 1 ≤ c * b ^ q * t := by
    rw [← inv_mul_cancel₀ ht.ne']
    exact mul_le_mul_of_nonneg_right hx ht.le
  calc a ^ q ≤ a ^ q * (c * b ^ q * t) := le_mul_of_one_le_right (by positivity) hone
    _ = (a * b) ^ q * (c * t) := by
        rw [mul_rpow ha hb]
        ring
    _ ≤ K ^ q * (c * t) := by gcongr
    _ = K ^ q * c * t := by ring

/-- Dividing the base of a real power by a positive number divides the power by the same power
of that number, whatever the sign of the base. Mathlib's `Real.div_rpow` needs a nonnegative
base. -/
theorem div_rpow_of_pos_right {c : ℝ} (hc : 0 < c) (r a : ℝ) :
    (r / c) ^ a = r ^ a / c ^ a := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [rpow_def_of_neg hr, rpow_def_of_neg (div_neg_of_neg_of_pos hr hc),
      rpow_def_of_pos hc, log_div hr.ne hc.ne', sub_mul, exp_sub]
    ring
  · exact div_rpow hr hc.le a

/-- Rescaling a power law: if `X ≤ N` and `C = C₀ N / R ^ α / 2`, then
`C₀ (r / R) ^ α X ≤ 2 (C r ^ α)` for `r ≥ 0`, `R > 0` and `C₀ ≥ 0`. -/
lemma mul_rpow_div_mul_le_two_mul {α C₀ N R r X C : ℝ} (hC₀ : 0 ≤ C₀) (hr : 0 ≤ r)
    (hR : 0 < R) (hX : X ≤ N) (hC : C = C₀ * N / R ^ α / 2) :
    C₀ * (r / R) ^ α * X ≤ 2 * (C * r ^ α) :=
  calc _ ≤ C₀ * (r / R) ^ α * N := by gcongr
    _ = 2 * (C * r ^ α) := by rw [hC, div_rpow hr hR.le]; field_simp

/-- If `d ^ 2 * x ^ 2 ≤ B * d ^ (2 * β)` with `d > 0`, then `x ≤ √B * d ^ (β - 1)`. -/
theorem le_sqrt_mul_rpow_sub_one_of_sq_le {x d B β : ℝ} (hd : 0 < d)
    (h : d ^ 2 * x ^ 2 ≤ B * d ^ (2 * β)) : x ≤ sqrt B * d ^ (β - 1) := by
  have hsq : (d * x) ^ 2 ≤ B * (d ^ β) ^ 2 := by
    have hp : d ^ (2 * β) = (d ^ β) ^ 2 := by
      simpa only [Nat.cast_ofNat, mul_comm] using rpow_mul_natCast hd.le β 2
    rwa [hp, ← mul_pow] at h
  have h' := le_sqrt_mul_of_sq_le_mul (rpow_nonneg hd.le β) hsq
  rw [rpow_sub_one hd.ne', ← mul_div_assoc, le_div_iff₀ hd]
  linarith

end Real

/-- Real powers `g i ^ f i` with finitely supported exponents `f` have finite multiplicative
support. -/
theorem Function.HasFiniteSupport.hasFiniteMulSupport_fun_rpow {α : Type*} (g : α → ℝ)
    {f : α → ℝ} (hf : f.HasFiniteSupport) : (fun i ↦ g i ^ f i).HasFiniteMulSupport :=
  hf.subset fun i hi h ↦ hi (by simp [h])

/-- A positive real raised to a finitely supported sum is the product of the powers. -/
theorem Real.rpow_finsum_of_pos {α : Type*} {a : ℝ} (ha : 0 < a) {f : α → ℝ}
    (hf : f.HasFiniteSupport) : a ^ (∑ᶠ i, f i) = ∏ᶠ i, a ^ f i := by
  rw [finsum_eq_sum f hf, finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset)
    fun i hi ↦ hf.mem_toFinset.mpr fun h ↦ hi (by simp [h]), Real.rpow_sum_of_pos ha]

/-- Raising a finitely supported product of natural powers `∏ᵢ cᵢ ^ μᵢ` of nonnegative reals to a
real exponent `a` raises each base `cᵢ` to `a`. -/
theorem Finsupp.prod_pow_rpow {σ : Type*} (μ : σ →₀ ℕ) {c : σ → ℝ}
    (hc : ∀ i ∈ μ.support, 0 ≤ c i) (a : ℝ) :
    (μ.prod (c · ^ ·)) ^ a = μ.prod fun i k ↦ (c i ^ a) ^ k := by
  rw [Finsupp.prod, Finsupp.prod,
    ← Real.finsetProd_rpow _ _ fun i hi ↦ pow_nonneg (hc i hi) _]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hc i hi),
    ← Real.rpow_mul (hc i hi), mul_comm]

/-! ### Two-sided exponential decay -/

namespace TauCeti

/-- **Rapid decay of the two-sided real exponential.** For any positive real rate `a`,
`exp (-(a * |x|))` is little-o of `|x| ^ s` at `cocompact ℝ`, for every real exponent `s`.

Adapted from `ForTauCeti/Analysis/Fourier/ExponentialAbs.lean` in
[AIQ-Kitware/aiq-dkps-formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization)
(Apache-2.0; copyright 2026 Kitware, Inc.; authors Jon Crall and GPT 5.6 High). -/
theorem exp_neg_mul_abs_isLittleO_abs_rpow_cocompact {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (fun x : ℝ => Real.exp (-(a * |x|))) =o[cocompact ℝ]
      (fun x : ℝ => |x| ^ s) := by
  simpa only [Function.comp_def, Real.norm_eq_abs, neg_mul] using
    (isLittleO_exp_neg_mul_rpow_atTop ha s).comp_tendsto
      (tendsto_norm_cocompact_atTop (E := ℝ))

end TauCeti

end
end


/- Source TauCeti.Analysis.SpecialFunctions.Pow.NNReal, input SHA256 a21aca881f05c33790fbbf9207f8b2e64bbe1239eada094144ec5785f329ea5e -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
# Real powers in `ℝ≥0∞`

If `X ^ r ≤ C * X ^ (r - 1)` for a finite `X`, then `X ≤ C`: the factor `X ^ (r - 1)` cancels,
since it is neither `0` nor `∞` unless `X = 0`, in which case the conclusion is trivial. This is
the last step of every norming argument for `Lᵖ` norms, where `X` is a norm and `X ^ r` is its
pairing with the extremal function. In the same way, `m ≤ K * m ^ p` for a finite `m` and an
exponent `p < 1` gives `m ^ (1 - p) ≤ K`, which turns an estimate `μ(A) ≤ K μ(A) ^ (1/n)` into the
isoperimetric form `μ(A) ^ (1 - 1/n) ≤ K`. Two variants of this cancellation, with an extra
factor `x` or an outer power `s`, turn the inequalities of Maz'ya's truncation method into
Sobolev–Poincaré inequalities.

The product `x ^ y * x ^ z` is at most `x ^ (y + z)` for all real exponents `y` and `z`, with no
hypothesis on `x`; this combines the powers of a function at two exponents when one of them may be
negative.

For `0 ≤ α ≤ 1`, `C = C₀ N / R ^ α / 2`, `M = D N` and `ρ = R / 2`, the number
`max (2 C) (2 M / ρ ^ α)` is at most `max C₀ (4 D) * R ^ (-α) * N`; this bounds a maximum of
rescaled constants in a power-law scaling argument.

For an exponent `p ∈ [0, 1]` the powers `x ^ p` and `x ^ (1 - p)` multiply back to `x`, with no
finiteness or positivity hypothesis on `x`. This is the case `s = t` of geometric interpolations
`t ^ p s ^ (1 - p)`, such as the distortion coefficient `τ_{K,N}^{(t)}(θ)` with `p = 1 / N`.
Rescaling the factors of a weighted geometric mean `a ^ p * b ^ q` by finite `F⁻¹` and `G⁻¹`
rescales it by `(F ^ p * G ^ q)⁻¹`; this normalizes suprema to one in Prékopa–Leindler.
For distinct `x` and `y` such a weighted geometric mean `x ^ (1 - p) * y ^ p` still dominates
`min x y`, which compares the hypotheses of the Prékopa–Leindler inequality and of its version
for the minimum.

A nonpositive real power is antitone on `ℝ≥0∞`. Because `0 ^ z = ∞` for `z < 0`, no positivity
hypothesis is needed, unlike its `ℝ≥0` counterpart `NNReal.rpow_le_rpow_of_nonpos`; this is what
makes `ℝ≥0∞`-valued bounds on weakly singular integrands such as `|x - c| ^ (-1/2)` hold
everywhere, the pole included. In the same spirit, the inverse square root of a real `x` is at
most `‖x‖ₑ ^ (-1/2)`, with equality for `x > 0`. Two bounds on kernels `1 / √d` with `d` a
product of three linear factors follow: at infinity the kernel decays like `y ^ (-3/2)`, and near
three distinct poles the product of the factors `‖z - eᵢ‖ₑ ^ (-1/2)` is controlled by their sum,
since at most one of them can be large.

Writing `a ^ p = a ^ (p - q) * a ^ q` for `a ≠ 0, ∞`, a bound `a ^ (p - q) ≤ b ^ (p - q)` turns into
`a ^ p ≤ b ^ (p - q) * a ^ q`. Applied to `a = ‖f x‖ₑ` and integrated, this compares `Lᵖ` and
`L^q` norms of a function whose values are bounded above or below by `b`.

A real power `y ↦ y ^ d` on `ℝ≥0∞` is upper semicontinuous from the right uniformly on intervals:
for `ε ≠ 0`, every `y ∈ [x, z]` satisfies `y ^ d ≤ x ^ d + ε` once `z` is close enough to `x`.
For `d ≥ 0` this is monotonicity and continuity; for `d < 0` the power is antitone. Enlarging a
set slightly thus changes its `d`-dimensional diameter sum by little, as in Hausdorff measure
approximations by open covers. In the exponent, the roots `c ^ (1 / p)` of a finite nonzero `c`
tend to `1` as `p → ∞`, which turns a lower or upper bound weighted by a power of a measure into
the corresponding bound in the limit of the `Lᵖ` seminorms.

A real power of `ENNReal.ofReal (a * r)` with `0 ≤ a` splits as `ofReal a ^ d * ofReal r ^ d`
for every exponent `d`, since neither factor is `∞`. This rescales the gauge `(2 r) ^ d` of
densities and Hausdorff measures.
For nonnegative bases and exponents, `ofReal a ^ p * ofReal b ^ q` is the image under
`ENNReal.ofReal` of the real product `a ^ p * b ^ q`; this transfers weighted geometric means
of nonnegative real functions to `ℝ≥0∞`.

For a finite `x`, or a negative exponent `q`, the extended product `x * x ^ q` is the image under
`ENNReal.ofReal` of the real product `x.toReal * x.toReal ^ q`; both sides vanish at `x = 0` and,
for `q < 0`, at `x = ∞`.

Marcinkiewicz interpolation at the height `t / 2` produces the constant
`p * 2⁻¹ ^ (1 - p) / (p - 1)` times twice the weak-type constant; this simplifies to
`2 * p * 2 ^ (p - 1) / (p - 1)` times that constant.

For a base in `ℝ≥0` greater than one, power comparisons also express rational bounds and
closed intervals for a reciprocal radius parameter `α / r`.

On a seminormed group, `x ↦ c * ‖x‖₊ ^ a` tends to `0` at `0` for every positive exponent `a`.

## Main declarations

* `ENNReal.pow_rpow_comm`: natural and real powers commute in `ℝ≥0∞`.
* `ENNReal.le_of_rpow_le_mul_rpow_sub_one`: `X ^ r ≤ C * X ^ (r - 1)` gives `X ≤ C` for a finite
  `X`.
* `ENNReal.rpow_one_sub_le_of_le_mul_rpow`: `m ≤ K * m ^ p` gives `m ^ (1 - p) ≤ K` for a finite
  `m` and `p < 1`.
* `ENNReal.rpow_mul_le_rpow_of_mul_le_mul_rpow`: `x a ≤ c a ^ θ` gives
  `x ^ (1 - θ)⁻¹ a ≤ c ^ (1 - θ)⁻¹` for a finite `a` and `θ < 1`.
* `ENNReal.rpow_le_of_le_rpow_mul_rpow`: `X ≤ (Z X ^ a) ^ s` gives `X ^ b ≤ Z` for a finite `X`
  when `s⁻¹ = b + a` and `b, s > 0`.
* `ENNReal.rpow_mul_rpow_one_sub`: `x ^ p * x ^ (1 - p) = x` for `p ∈ [0, 1]`.
* `ENNReal.le_rpow_add`: `x ^ y * x ^ z ≤ x ^ (y + z)` for all real `y` and `z`.
* `ENNReal.inv_mul_rpow_mul_inv_mul_rpow`:
  `(F⁻¹ * a) ^ p * (G⁻¹ * b) ^ q = (F ^ p * G ^ q)⁻¹ * (a ^ p * b ^ q)` for finite `F`, `G`.
* `ENNReal.sq_rpow_one_half`: `(x ^ 2) ^ (1 / 2) = x`, with no hypothesis on `x`.
* `ENNReal.ofReal_mul_rpow`: `ofReal (a * r) ^ d = ofReal a ^ d * ofReal r ^ d` for `0 ≤ a`.
* `ENNReal.ofReal_rpow_mul_ofReal_rpow`: `ofReal a ^ p * ofReal b ^ q = ofReal (a ^ p * b ^ q)`
  for nonnegative `a`, `b`, `p`, `q`.
* `ENNReal.min_le_rpow_one_sub_mul_rpow`: `min x y ≤ x ^ (1 - p) * y ^ p` for `p ∈ [0, 1]`.
* `ENNReal.rpow_le_rpow_of_nonpos`: `x ≤ y` gives `y ^ z ≤ x ^ z` for `z ≤ 0`.
* `ENNReal.rpow_le_rpow_sub_mul_rpow`: `a ^ (p - q) ≤ b ^ (p - q)` gives
  `a ^ p ≤ b ^ (p - q) * a ^ q` for `a ≠ ∞` and `0 < p`.
* `ENNReal.eventually_forall_mem_Icc_rpow_le_add`: `y ^ d ≤ x ^ d + ε` for `y ∈ [x, z]` and `z`
  near `x`.
* `ENNReal.exists_pos_forall_mem_Icc_rpow_le_add`: for `x < r`, a radius `η > 0` with
  `x + η ≤ r` and `y ^ d ≤ x ^ d + ε` for `y ∈ [x, x + η]`.
* `ENNReal.tendsto_rpow_one_div_atTop`: `c ^ (1 / p) → 1` as `p → ∞` for `c ∉ {0, ∞}`.
* `ENNReal.ofReal_inv_sqrt_le_enorm_rpow`: `ofReal (√x)⁻¹ ≤ ‖x‖ₑ ^ (-2⁻¹)` for every real `x`.
* `ENNReal.ofReal_inv_sqrt_le_of_pow_three_le`: `y³ ≤ 2 |d|` gives `1 / √d ≤ √2 y^(-3/2)`.
* `ENNReal.exists_enorm_sub_rpow_neg_half_mul_le`: for three distinct points `eᵢ`, the product of
  the `‖z - eᵢ‖ₑ ^ (-1/2)` is at most a constant times their sum.
* `ENNReal.le_two_rpow_mul_inv_rpow_mul`: a bound `(s / 2) ^ q * a ≤ B` gives
  `a ≤ 2 ^ q * (s ^ q)⁻¹ * B` for `s ≠ 0, ∞`.
* `ENNReal.ofReal_toReal_mul_rpow`: `ofReal (x.toReal * x.toReal ^ q) = x * x ^ q` for `q < 0` or
  finite `x`.
* `ENNReal.ofReal_mul_inv_two_rpow_div_mul_two_mul`: the Marcinkiewicz constant at height `t / 2`,
  `ofReal (p * 2⁻¹ ^ (1 - p) / (p - 1)) * (2 * A) = ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * A`.
* `NNReal.rpow_neg_mem_Icc_iff`: an interval of negative powers is equivalent to an interval
  for the reciprocal parameter `α / r`.
* `TauCeti.tendsto_const_mul_nnnorm_rpow_nhds_zero`: `c * ‖x‖₊ ^ a → 0` as `x → 0` for `0 < a`.
-/

section

open scoped ENNReal NNReal Topology

namespace ENNReal

/-- Natural and real powers commute in `ℝ≥0∞`. -/
theorem pow_rpow_comm (x : ℝ≥0∞) (n : ℕ) (y : ℝ) : (x ^ n) ^ y = (x ^ y) ^ n := by
  rw [← rpow_natCast_mul, mul_comm, rpow_mul_natCast]

/-- If `X ^ r ≤ C * X ^ (r - 1)` for a finite `X`, then `X ≤ C`. -/
theorem le_of_rpow_le_mul_rpow_sub_one {X C : ℝ≥0∞} {r : ℝ} (hX : X ≠ ∞)
    (h : X ^ r ≤ C * X ^ (r - 1)) : X ≤ C := by
  rcases eq_or_ne X 0 with hX0 | hX0
  · simp [hX0]
  have hXr : X ^ r = X ^ (r - 1) * X := by
    conv_lhs => rw [show r = (r - 1) + 1 by ring]
    rw [rpow_add _ _ hX0 hX, rpow_one]
  have hpow0 : X ^ (r - 1) ≠ 0 := by simp [rpow_eq_zero_iff, hX0, hX]
  rw [hXr, mul_comm C] at h
  exact (ENNReal.mul_le_mul_iff_right hpow0 (rpow_ne_top_of_ne_zero hX0 hX)).1 h

/-- If `m ≤ K * m ^ p` for a finite `m` and an exponent `p < 1`, then `m ^ (1 - p) ≤ K`: the
factor `m ^ p` cancels. -/
theorem rpow_one_sub_le_of_le_mul_rpow {m K : ℝ≥0∞} {p : ℝ} (hp : p < 1) (hm : m ≠ ∞)
    (h : m ≤ K * m ^ p) : m ^ (1 - p) ≤ K := by
  rcases eq_or_ne m 0 with rfl | h0
  · rw [zero_rpow_of_pos (sub_pos.2 hp)]
    exact zero_le
  rwa [rpow_sub _ _ h0 hm, rpow_one, ENNReal.div_le_iff
    (rpow_pos (pos_iff_ne_zero.2 h0) hm).ne' (rpow_ne_top_of_ne_zero h0 hm)]

/-- From `x a ≤ c a^θ` with `a` finite and `θ < 1`, cancelling `a^θ` and raising to the power
`(1 - θ)⁻¹` gives `x^{(1 - θ)⁻¹} a ≤ c^{(1 - θ)⁻¹}`. -/
theorem rpow_mul_le_rpow_of_mul_le_mul_rpow {x a c : ℝ≥0∞} {θ : ℝ} (hθ1 : θ < 1)
    (ha : a ≠ ∞) (h : x * a ≤ c * a ^ θ) :
    x ^ (1 - θ)⁻¹ * a ≤ c ^ (1 - θ)⁻¹ := by
  rcases eq_or_ne a 0 with ha0 | ha0
  · simp [ha0]
  have hr : 0 < (1 - θ)⁻¹ := inv_pos.2 (sub_pos.2 hθ1)
  have h' : x * a ^ (1 - θ) ≤ c := by
    refine (ENNReal.mul_le_mul_iff_left (rpow_pos (pos_iff_ne_zero.2 ha0) ha).ne'
      (rpow_ne_top_of_ne_zero (y := θ) ha0 ha)).1 ?_
    rwa [mul_assoc, ← rpow_add _ _ ha0 ha, sub_add_cancel, rpow_one]
  calc x ^ (1 - θ)⁻¹ * a = (x * a ^ (1 - θ)) ^ (1 - θ)⁻¹ := by
        rw [mul_rpow_of_nonneg _ _ hr.le, ← rpow_mul, mul_inv_cancel₀ (sub_pos.2 hθ1).ne',
          rpow_one]
    _ ≤ c ^ (1 - θ)⁻¹ := rpow_le_rpow h' hr.le

/-- From `X ≤ (Z X^a)^s` with `X` finite and `s⁻¹ = b + a`, `b > 0`, cancelling `X^a` gives
`X^b ≤ Z`. -/
theorem rpow_le_of_le_rpow_mul_rpow {X Z : ℝ≥0∞} {a b s : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hsab : s⁻¹ = b + a) (hX : X ≠ ∞) (h : X ≤ (Z * X ^ a) ^ s) : X ^ b ≤ Z := by
  rcases eq_or_ne X 0 with h0 | h0
  · simp [h0, zero_rpow_of_pos hb]
  have h1 : X ^ s⁻¹ ≤ Z * X ^ a :=
    calc X ^ s⁻¹ ≤ ((Z * X ^ a) ^ s) ^ s⁻¹ := rpow_le_rpow h (inv_nonneg.2 hs.le)
      _ = Z * X ^ a := by rw [← rpow_mul, mul_inv_cancel₀ hs.ne', rpow_one]
  rw [hsab, rpow_add _ _ h0 hX] at h1
  exact (ENNReal.mul_le_mul_iff_left (rpow_pos (pos_iff_ne_zero.2 h0) hX).ne'
    (rpow_ne_top_of_ne_zero h0 hX)).1 h1

/-- For `p ∈ [0, 1]`, the powers `x ^ p` and `x ^ (1 - p)` multiply back to `x`. -/
theorem rpow_mul_rpow_one_sub (x : ℝ≥0∞) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    x ^ p * x ^ (1 - p) = x := by
  rw [← rpow_add_of_nonneg _ _ hp₀ (sub_nonneg.2 hp₁), add_sub_cancel, rpow_one]

/-- The product `x ^ y * x ^ z` is at most `x ^ (y + z)`, for every `x` and all real `y` and `z`;
this is the `ℝ≥0∞` form of `Real.le_rpow_add`. Away from `0` and `∞` it is an equality. At `0` and
at `∞` either the right side is `∞`, or one of the two factors on the left vanishes, or both
exponents vanish. -/
theorem le_rpow_add (x : ℝ≥0∞) (y z : ℝ) : x ^ y * x ^ z ≤ x ^ (y + z) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases lt_or_ge (y + z) 0 with hyz | hyz
    · simp [zero_rpow_of_neg hyz]
    rcases lt_or_ge 0 y with hy | hy
    · simp [zero_rpow_of_pos hy]
    rcases lt_or_ge 0 z with hz | hz
    · simp [zero_rpow_of_pos hz]
    obtain rfl : y = 0 := by linarith
    obtain rfl : z = 0 := by linarith
    simp
  rcases eq_or_ne x ∞ with rfl | hxtop
  · rcases lt_or_ge 0 (y + z) with hyz | hyz
    · simp [top_rpow_of_pos hyz]
    rcases lt_or_ge y 0 with hy | hy
    · simp [top_rpow_of_neg hy]
    rcases lt_or_ge z 0 with hz | hz
    · simp [top_rpow_of_neg hz]
    obtain rfl : y = 0 := by linarith
    obtain rfl : z = 0 := by linarith
    simp
  exact (rpow_add _ _ hx0 hxtop).ge

/-- Scaling the factors of `a ^ p * b ^ q` by `F⁻¹` and `G⁻¹` scales it by `(F ^ p * G ^ q)⁻¹`,
for finite `F` and `G` and nonnegative exponents. -/
theorem inv_mul_rpow_mul_inv_mul_rpow {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {F G : ℝ≥0∞} (hF : F ≠ ∞) (hG : G ≠ ∞) (a b : ℝ≥0∞) :
    (F⁻¹ * a) ^ p * (G⁻¹ * b) ^ q = (F ^ p * G ^ q)⁻¹ * (a ^ p * b ^ q) := by
  rw [mul_rpow_of_nonneg _ _ hp, mul_rpow_of_nonneg _ _ hq, inv_rpow, inv_rpow,
    ENNReal.mul_inv (.inr (rpow_ne_top_of_nonneg hq hG)) (.inl (rpow_ne_top_of_nonneg hp hF))]
  ring

/-- The square root of a square in `ℝ≥0∞`, written as a real power: `(x ^ 2) ^ (1 / 2) = x`. -/
theorem sq_rpow_one_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← rpow_two, ← rpow_mul]
  norm_num

/-- A real power of `ENNReal.ofReal (a * r)` with `0 ≤ a` splits as a product, for every
exponent `d`. -/
theorem ofReal_mul_rpow {a : ℝ} (ha : 0 ≤ a) (r d : ℝ) :
    ENNReal.ofReal (a * r) ^ d = ENNReal.ofReal a ^ d * ENNReal.ofReal r ^ d := by
  rw [ofReal_mul ha, mul_rpow_of_ne_top ofReal_ne_top ofReal_ne_top]

/-- For nonnegative bases and exponents, `ENNReal.ofReal` commutes with a product of real powers
`a ^ p * b ^ q`. -/
theorem ofReal_rpow_mul_ofReal_rpow {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hq : 0 ≤ q) :
    ENNReal.ofReal a ^ p * ENNReal.ofReal b ^ q = ENNReal.ofReal (a ^ p * b ^ q) := by
  rw [ofReal_rpow_of_nonneg ha hp, ofReal_rpow_of_nonneg hb hq,
    ofReal_mul (Real.rpow_nonneg ha p)]

/-- For `p ∈ [0, 1]`, the weighted geometric mean `x ^ (1 - p) * y ^ p` dominates `min x y`. -/
theorem min_le_rpow_one_sub_mul_rpow (x y : ℝ≥0∞) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    min x y ≤ x ^ (1 - p) * y ^ p :=
  calc min x y = min x y ^ (1 - p) * min x y ^ p := by
        rw [mul_comm, rpow_mul_rpow_one_sub _ hp₀ hp₁]
    _ ≤ x ^ (1 - p) * y ^ p := mul_le_mul' (rpow_le_rpow (min_le_left _ _) (sub_nonneg.2 hp₁))
        (rpow_le_rpow (min_le_right _ _) hp₀)

/-- A nonpositive real power is antitone on `ℝ≥0∞`: `x ≤ y` gives `y ^ z ≤ x ^ z` for `z ≤ 0`. -/
theorem rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {z : ℝ} (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ z = -w := ⟨-z, neg_nonneg.mpr hz, (neg_neg z).symm⟩
  rw [rpow_neg, rpow_neg]
  exact ENNReal.inv_le_inv.mpr (rpow_le_rpow hxy hw)

/-- Since `a ^ p = a ^ (p - q) * a ^ q` for `a ≠ 0, ∞`, a bound `a ^ (p - q) ≤ b ^ (p - q)` gives
`a ^ p ≤ b ^ (p - q) * a ^ q`, trading the power `p` of `a` for the power `q`. For `0 < p` the
case `a = 0` holds trivially, so only `a ≠ ∞` is assumed. -/
theorem rpow_le_rpow_sub_mul_rpow {a b : ℝ≥0∞} {p q : ℝ} (hp : 0 < p) (ha : a ≠ ∞)
    (h : a ^ (p - q) ≤ b ^ (p - q)) : a ^ p ≤ b ^ (p - q) * a ^ q := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_rpow_of_pos hp]
    exact zero_le
  rw [← sub_add_cancel p q, rpow_add _ _ ha0 ha, add_sub_cancel_right]
  gcongr

/-- For `ε ≠ 0`, every `y ∈ [x, z]` satisfies `y ^ d ≤ x ^ d + ε` once `z` is close enough to
`x`. -/
theorem eventually_forall_mem_Icc_rpow_le_add (x : ℝ≥0∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) (d : ℝ) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ Set.Icc x z, y ^ d ≤ x ^ d + ε := by
  rcases le_or_gt 0 d with hd | hd
  · rcases eq_or_ne (x ^ d) ∞ with hx | hx
    · exact Filter.Eventually.of_forall fun _ _ _ ↦ by simp [hx]
    filter_upwards [(continuous_rpow_const.tendsto x).eventually_lt_const
      (lt_add_right hx hε)] with z hz y hy
    exact (rpow_le_rpow hy.2 hd).trans hz.le
  · exact Filter.Eventually.of_forall fun _ y hy ↦
      (rpow_le_rpow_of_nonpos hy.1 hd.le).trans le_self_add

/-- For `x < r` and `ε ≠ 0` there is `η > 0` with `x + η ≤ r` such that every `y ∈ [x, x + η]`
satisfies `y ^ d ≤ x ^ d + ε`. -/
theorem exists_pos_forall_mem_Icc_rpow_le_add {x r ε : ℝ≥0∞} (hxr : x < r) (hε : ε ≠ 0) (d : ℝ) :
    ∃ η : ℝ≥0, 0 < η ∧ x + η ≤ r ∧ ∀ y ∈ Set.Icc x (x + η), y ^ d ≤ x ^ d + ε := by
  have hg : Filter.Tendsto (fun η : ℝ≥0 ↦ x + η) (𝓝 0) (𝓝 x) := by
    have hc : Continuous fun η : ℝ≥0 ↦ x + η := continuous_const.add continuous_coe
    simpa using hc.tendsto 0
  obtain ⟨η, ⟨hηr, hηd⟩, hη0⟩ := (((hg.eventually_lt_const hxr).and
    (hg.eventually (eventually_forall_mem_Icc_rpow_le_add x hε d))).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ≥0))
  exact ⟨η, hη0, hηr.le, hηd⟩

/-- For a finite nonzero `c`, the roots `c ^ (1 / p)` tend to `1` as the real exponent `p` tends
to infinity. -/
theorem tendsto_rpow_one_div_atTop {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    Filter.Tendsto (fun p : ℝ ↦ c ^ (1 / p)) Filter.atTop (𝓝 1) := by
  lift c to ℝ≥0 using hc
  have hc0 : c ≠ 0 := by simpa using hc0
  have hexp : Filter.Tendsto (fun p : ℝ ↦ 1 / p) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  simpa [coe_rpow_of_ne_zero hc0] using tendsto_coe.2 (tendsto_const_nhds.nnrpow hexp (.inl hc0))

/-- The inverse square root of a real `x` is at most `‖x‖ₑ ^ (-1/2)`, as a value in `ℝ≥0∞`. The two
agree for `x > 0`; for `x ≤ 0` the left side is `0`. -/
theorem ofReal_inv_sqrt_le_enorm_rpow (x : ℝ) : ENNReal.ofReal (√x)⁻¹ ≤ ‖x‖ₑ ^ (-2⁻¹ : ℝ) := by
  rcases le_or_gt x 0 with hx | hx
  · simp [Real.sqrt_eq_zero'.mpr hx]
  rw [Real.inv_sqrt_eq_rpow, ← ofReal_rpow_of_pos hx, Real.eNorm_of_nonneg hx.le]
  norm_num

/-- If `y > 0` and `y³ ≤ 2 |d|`, then `1 / √d ≤ √2 y^(-3/2)`, as values in `ℝ≥0∞`. This is the
decay at infinity of a kernel `1 / √d(x)` for a cubic `d` with leading coefficient `4`, with
`y = 1 + |x|`. -/
theorem ofReal_inv_sqrt_le_of_pow_three_le {d y : ℝ} (hy : 0 < y) (h : y ^ 3 ≤ 2 * |d|) :
    ENNReal.ofReal (√d)⁻¹ ≤ ENNReal.ofReal √2 * ENNReal.ofReal (y ^ (-(3 / 2 : ℝ))) := by
  rcases le_or_gt d 0 with hd | hd
  · simp [Real.sqrt_eq_zero'.mpr hd]
  rw [abs_of_pos hd] at h
  rw [← ofReal_mul (Real.sqrt_nonneg 2)]
  refine ofReal_le_ofReal ?_
  have hy3 : 0 < y ^ 3 / 2 := by positivity
  calc (√d)⁻¹ ≤ (√(y ^ 3 / 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr hy3) (Real.sqrt_le_sqrt (by linarith))
    _ = √2 * (y ^ 3) ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_div' _ zero_le_two, inv_div, div_eq_mul_inv, Real.inv_sqrt_eq_rpow]
    _ = √2 * y ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast_mul hy.le]; norm_num

/-- For three distinct points `e₁, e₂, e₃` of a normed additive group, at most one of the factors
`‖z - eᵢ‖ₑ ^ (-1/2)` is large: the product of the three is at most a constant times their sum. -/
theorem exists_enorm_sub_rpow_neg_half_mul_le {E : Type*} [NormedAddGroup E] {e₁ e₂ e₃ : E}
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ z : E,
      ‖z - e₁‖ₑ ^ (-2⁻¹ : ℝ) * ‖z - e₂‖ₑ ^ (-2⁻¹ : ℝ) * ‖z - e₃‖ₑ ^ (-2⁻¹ : ℝ) ≤
        K * (‖z - e₁‖ₑ ^ (-2⁻¹ : ℝ) + ‖z - e₂‖ₑ ^ (-2⁻¹ : ℝ) + ‖z - e₃‖ₑ ^ (-2⁻¹ : ℝ)) := by
  set δ := min (min ‖e₁ - e₂‖ ‖e₁ - e₃‖) ‖e₂ - e₃‖
  have hδ : 0 < δ := lt_min (lt_min (norm_sub_pos_iff.mpr h₁₂) (norm_sub_pos_iff.mpr h₁₃))
    (norm_sub_pos_iff.mpr h₂₃)
  set k := ENNReal.ofReal (δ / 2) ^ (-2⁻¹ : ℝ)
  have hk : k ≠ ∞ := by simp [k, rpow_eq_top_iff, hδ]
  -- a point at distance at least `δ / 2` contributes a factor at most `k`
  have far {z e : E} (h : δ / 2 ≤ ‖z - e‖) : ‖z - e‖ₑ ^ (-2⁻¹ : ℝ) ≤ k :=
    rpow_le_rpow_of_nonpos (by rw [← ofReal_norm]; exact ofReal_le_ofReal h)
      (by norm_num)
  -- no point is within `δ / 2` of two of the `eᵢ`
  have near {z a b : E} (hab : δ ≤ ‖a - b‖) : δ / 2 ≤ ‖z - a‖ ∨ δ / 2 ≤ ‖z - b‖ := by
    by_contra! h
    have := norm_sub_le_norm_sub_add_norm_sub a z b
    rw [norm_sub_rev a z] at this
    linarith
  refine ⟨k * k, mul_ne_top hk hk, fun z ↦ ?_⟩
  set h₁ := ‖z - e₁‖ₑ ^ (-2⁻¹ : ℝ)
  set h₂ := ‖z - e₂‖ₑ ^ (-2⁻¹ : ℝ)
  set h₃ := ‖z - e₃‖ₑ ^ (-2⁻¹ : ℝ)
  have hδ₁₂ : δ ≤ ‖e₁ - e₂‖ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₁₃ : δ ≤ ‖e₁ - e₃‖ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₂₃ : δ ≤ ‖e₂ - e₃‖ := min_le_right _ _
  by_cases f₁ : δ / 2 ≤ ‖z - e₁‖
  · by_cases f₂ : δ / 2 ≤ ‖z - e₂‖
    · calc h₁ * h₂ * h₃ ≤ k * k * h₃ := by gcongr <;> exact far ‹_›
        _ ≤ k * k * (h₁ + h₂ + h₃) := by gcongr; exact le_add_self
    · have f₃ := (near hδ₂₃).resolve_left f₂
      calc h₁ * h₂ * h₃ ≤ k * h₂ * k := by gcongr <;> exact far ‹_›
        _ = k * k * h₂ := by ring
        _ ≤ k * k * (h₁ + h₂ + h₃) := by gcongr; exact le_add_self.trans le_self_add
  · have f₂ := (near hδ₁₂).resolve_left f₁
    have f₃ := (near hδ₁₃).resolve_left f₁
    calc h₁ * h₂ * h₃ ≤ h₁ * k * k := by gcongr <;> exact far ‹_›
      _ = k * k * h₁ := by ring
      _ ≤ k * k * (h₁ + h₂ + h₃) := by gcongr; exact le_self_add.trans le_self_add

/-- A bound on `(s / 2) ^ q * a` bounds `a`. -/
theorem le_two_rpow_mul_inv_rpow_mul {q : ℝ} {s a B : ℝ≥0∞} (hs : s ≠ 0) (hs' : s ≠ ∞)
    (h : (s / 2) ^ q * a ≤ B) : a ≤ 2 ^ q * (s ^ q)⁻¹ * B := by
  have hs2 : s / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hs, ofNat_ne_top⟩
  have hs2' : s / 2 ≠ ∞ := div_ne_top hs' two_ne_zero
  rw [mul_le_iff_le_inv (rpow_pos (pos_iff_ne_zero.2 hs2) hs2').ne'
    (rpow_ne_top_of_ne_zero hs2 hs2')] at h
  convert h using 2
  rw [div_eq_mul_inv, mul_rpow_of_ne_zero hs (by simp), inv_rpow]
  rw [ENNReal.mul_inv
    (Or.inr (inv_ne_top.2 (rpow_pos two_pos ofNat_ne_top).ne'))
    (Or.inl (rpow_ne_top_of_ne_zero hs hs')), inv_inv, mul_comm]

/-- The constant that Marcinkiewicz interpolation at the height `2⁻¹ * t` produces from a weak-type
`(1, 1)` constant `A` and the `L^∞` constant `1`: the factor `2` of `2 * A` and the power
`2⁻¹ ^ (1 - p) = 2 ^ (p - 1)` combine into `2 * p * 2 ^ (p - 1) / (p - 1)`. -/
theorem ofReal_mul_inv_two_rpow_div_mul_two_mul (p : ℝ) (A : ℝ≥0∞) :
    ENNReal.ofReal (p * (2 : ℝ)⁻¹ ^ (1 - p) / (p - 1)) * (2 * A) =
      ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * A := by
  have hinv : ((2 : ℝ))⁻¹ ^ (1 - p) = 2 ^ (p - 1) := by
    rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
  have hsplit : 2 * p * 2 ^ (p - 1) / (p - 1) = 2 * (p * 2 ^ (p - 1) / (p - 1)) := by ring
  rw [hinv, hsplit, ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ofReal_ofNat]
  ring

/-- The real and extended forms of `x * x ^ q` agree everywhere, including at `0` and `∞`, provided
`q < 0` (both sides vanish at `∞`) or `x` is finite. -/
theorem ofReal_toReal_mul_rpow {x : ℝ≥0∞} {q : ℝ} (h : q < 0 ∨ x ≠ ∞) :
    ENNReal.ofReal (x.toReal * x.toReal ^ q) = x * x ^ q := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp [ENNReal.top_rpow_of_neg (h.resolve_right (by simp))]
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx, ENNReal.toReal_rpow,
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_ne_zero hx₀ hx)]

end ENNReal

namespace NNReal

/-- For a base greater than one, real powers are ordered exactly by their exponents. -/
theorem rpow_le_rpow_iff_of_one_lt {b : ℝ≥0} (hb : 1 < b) {x y : ℝ} :
    b ^ x ≤ b ^ y ↔ x ≤ y := by
  constructor
  · contrapose!
    exact rpow_lt_rpow_of_exponent_lt hb
  · exact rpow_le_rpow_of_exponent_le hb.le

/-- **Reciprocal radius interval dictionary.** For a base `c > 1`, the interval
`c ^ (-α/a) ≤ c ^ (-r) ≤ c ^ (-α/b)` is equivalent to `a ≤ α / r ≤ b` when
`r`, `a`, and `b` are positive. -/
theorem rpow_neg_mem_Icc_iff {c : ℝ≥0} (hc : 1 < c) (α r a b : ℝ)
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    c ^ (-r) ∈ Set.Icc (c ^ (-α / a)) (c ^ (-α / b)) ↔
      α / r ∈ Set.Icc a b := by
  simp only [Set.mem_Icc]
  rw [rpow_le_rpow_iff_of_one_lt hc, rpow_le_rpow_iff_of_one_lt hc]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · apply (le_div_iff₀ hr).2
      have := (div_le_iff₀ ha).1 h₁
      nlinarith
    · apply (div_le_iff₀ hr).2
      have := (le_div_iff₀ hb).1 h₂
      nlinarith
  · rintro ⟨h₁, h₂⟩
    constructor
    · have := (le_div_iff₀ hr).1 h₁
      exact (div_le_iff₀ ha).2 (by nlinarith)
    · have := (div_le_iff₀ hr).1 h₂
      exact (le_div_iff₀ hb).2 (by nlinarith)

/-- A rational lower bound on the ratio `α / r`, expressed as a comparison of powers.

For `r > 0`, the inequality `(b ^ (-α)) ^ q.den ≤ (b ^ (-r)) ^ q.num` is equivalent to
`q ≤ α / r`; the base is arbitrary above one. -/
theorem rpow_num_den_le_iff {b : ℝ≥0} (hb : 1 < b) (r : ℝ) (hr : 0 < r)
    (α : ℝ) (q : ℚ≥0) :
    (b ^ (-α)) ^ q.den ≤ (b ^ (-r)) ^ q.num ↔ (q : ℝ) ≤ α / r := by
  rw [← rpow_mul_natCast, ← rpow_mul_natCast, rpow_le_rpow_iff_of_one_lt hb,
    NNRat.cast_def, div_le_div_iff₀ (by exact_mod_cast q.den_pos) hr]
  constructor <;> intro h <;> nlinarith

/-- A rational upper bound on the ratio `α / r`, expressed as a comparison of powers.

For `r > 0`, the inequality `(b ^ (-r)) ^ q.num ≤ (b ^ (-α)) ^ q.den` is equivalent to
`α / r ≤ q`; the base is arbitrary above one. -/
theorem rpow_den_num_le_iff {b : ℝ≥0} (hb : 1 < b) (r : ℝ) (hr : 0 < r)
    (α : ℝ) (q : ℚ≥0) :
    (b ^ (-r)) ^ q.num ≤ (b ^ (-α)) ^ q.den ↔ α / r ≤ (q : ℝ) := by
  rw [← rpow_mul_natCast, ← rpow_mul_natCast, rpow_le_rpow_iff_of_one_lt hb,
    NNRat.cast_def, div_le_div_iff₀ hr (by exact_mod_cast q.den_pos)]
  constructor <;> intro h <;> nlinarith

/-- Bounding a maximum of rescaled constants: for `0 ≤ α ≤ 1`, `C = C₀ N / R ^ α / 2`, `M = D N`
and `ρ = R / 2`, the number `max (2 C) (2 M / ρ ^ α)` is at most `max C₀ (4 D) * R ^ (-α) * N`. -/
lemma max_two_mul_le_toNNReal {α C M ρ : ℝ≥0} {C₀ D N R : ℝ} (hα1 : (α : ℝ) ≤ 1)
    (hR : 0 < R) (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hN : 0 ≤ N) (hC : (C : ℝ) = C₀ * N / R ^ (α : ℝ) / 2)
    (hM : (M : ℝ) = D * N) (hρ : (ρ : ℝ) = R / 2) :
    max (2 * C) (2 * M / ρ ^ (α : ℝ)) ≤ (max C₀ (4 * D) * R ^ (-(α : ℝ)) * N).toNNReal := by
  have h2α : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hα1
  rw [Real.le_toNNReal_iff_coe_le (by positivity)]
  push_cast
  rw [hC, hM, hρ, Real.div_rpow hR.le zero_le_two, Real.rpow_neg hR.le]
  refine max_le ?_ ?_
  · calc 2 * (C₀ * N / R ^ (α : ℝ) / 2) = C₀ * (R ^ (α : ℝ))⁻¹ * N := by field_simp
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc 2 * (D * N) / (R ^ (α : ℝ) / 2 ^ (α : ℝ))
        = 2 * 2 ^ (α : ℝ) * D * (R ^ (α : ℝ))⁻¹ * N := by field_simp
      _ ≤ 2 * 2 * D * (R ^ (α : ℝ))⁻¹ * N := by gcongr
      _ ≤ _ := by
        rw [show (2 : ℝ) * 2 * D = 4 * D by ring]
        gcongr
        exact le_max_right _ _

end NNReal

namespace TauCeti

/-- For a positive exponent `a`, the map `x ↦ c * ‖x‖₊ ^ a` on a seminormed group tends to `0`
at `0`. -/
theorem tendsto_const_mul_nnnorm_rpow_nhds_zero {E : Type*} [SeminormedAddGroup E] (c : ℝ≥0)
    {a : ℝ} (ha : 0 < a) : Filter.Tendsto (fun x : E ↦ c * ‖x‖₊ ^ a) (𝓝 0) (𝓝 0) := by
  have h : Continuous fun x : E ↦ c * ‖x‖₊ ^ a :=
    continuous_const.mul ((NNReal.continuous_rpow_const ha.le).comp continuous_nnNorm)
  simpa [NNReal.zero_rpow ha.ne'] using h.tendsto 0

end TauCeti

end
end


/- Source TauCeti.Algebra.Order.Ring.Abs, input SHA256 844ad7319e89980c001fd33fc5314aa3a83a374c33722bd4276258aeb7479dda -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/






/-!
# Products of nearby reals

If `x` and `y` are each within `e` of a nonnegative `q`, their product is within
`e (2q + e)` of `q²`: the quantitative form of continuity of multiplication used when a measure is
compared with its own square. When `|b| ≤ 1` and `|c| ≤ 1`, the products `a c` and `b d` differ by
at most `|a - b| + |c - d|`. When `|d| ≤ 1`, replacing `b` by `c` inside `|a - d b|` costs at
most `|b - c|`. All are stated for any linearly ordered commutative ring.
-/

section

namespace TauCeti

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `|x y - q²| ≤ e (2q + e)` when `x` and `y` are each within `e` of `q ≥ 0`; neither `x` nor
`y` need be nonnegative. -/
theorem abs_mul_sub_mul_self_le {x y q e : R} (hx : |x - q| ≤ e) (hy : |y - q| ≤ e)
    (hq0 : 0 ≤ q) :
    |x * y - q * q| ≤ e * (2 * q + e) := by
  have he : 0 ≤ e := (abs_nonneg _).trans hx
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg he he, mul_nonneg he hq0, hx'.1, hx'.2, hy'.1, hy'.2]

/-- `|a c - b d| ≤ |a - b| + |c - d|` when `|b| ≤ 1` and `|c| ≤ 1`. -/
theorem abs_mul_sub_mul_le {a b c d : R} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a * c - b * d| ≤ |a - b| + |c - d| :=
  calc |a * c - b * d| = |(a - b) * c + b * (c - d)| := by ring_nf
    _ ≤ |a - b| * |c| + |b| * |c - d| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ |a - b| * 1 + 1 * |c - d| := by gcongr
    _ = |a - b| + |c - d| := by ring

/-- Replacing `b` by `c` inside `|a - d * b|` costs at most `|b - c|` when `|d| ≤ 1`. -/
theorem abs_sub_mul_le_of_abs_le_one {a b c d : R} (hd : |d| ≤ 1) :
    |a - d * c| ≤ |a - d * b| + |b - c| :=
  calc |a - d * c| = |(a - d * b) + d * (b - c)| := by congr 1; ring
    _ ≤ |a - d * b| + |d * (b - c)| := abs_add_le _ _
    _ ≤ |a - d * b| + |b - c| := by
      rw [abs_mul]
      exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hd) _

end TauCeti

end
end


/- Source TauCeti.Analysis.Normed.Module.RCLike.Real, input SHA256 8b9d1356a6ec1fd82f4f03e9f57dcb09bd7b395a50c3cbde7b435fd5982896ba -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/







/-!
# Norms of combinations with coefficients in `[0, 1]`

For `x, y ∈ [0, 1]` and vectors `a`, `b` in a real normed space,
`‖x • b + y • a‖ + ‖(1 - y) • a + (1 - x) • b‖ ≤ ‖a‖ + ‖b‖`. The two vectors on the left are the
derivatives of the product `u v` and of `u + v - u v` at a point where `u = x`, `v = y`, `Du = a`
and `Dv = b`, so this is the pointwise inequality behind the submodularity of the perimeter.

Replacing the factors `a` and `b` of a product, or of the inclusion-exclusion expression
`a + b - a b`, by `a'` and `b'` in `[0, 1]` changes it by at most the sum of the two changes.

Half the difference of two vectors has at most half their distance as its norm.
-/

section

namespace TauCeti

open Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Half the difference of two points at distance at most `d` has norm at most `d / 2`. -/
theorem norm_half_smul_sub_le {a b : E} {d : ℝ} (h : ‖a - b‖ ≤ d) :
    ‖(1 / 2 : ℝ) • (a - b)‖ ≤ d / 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

/-- For `x, y ∈ [0, 1]`, the vectors `x • b + y • a` and `(1 - y) • a + (1 - x) • b` have total
norm at most `‖a‖ + ‖b‖`. -/
theorem norm_smul_add_add_norm_smul_add_le {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (a b : E) :
    ‖x • b + y • a‖ + ‖(1 - y) • a + (1 - x) • b‖ ≤ ‖a‖ + ‖b‖ := by
  have h₁ := norm_add_le (x • b) (y • a)
  have h₂ := norm_add_le ((1 - y) • a) ((1 - x) • b)
  rw [norm_smul_of_nonneg hx.1, norm_smul_of_nonneg hy.1] at h₁
  rw [norm_smul_of_nonneg (sub_nonneg.2 hy.2), norm_smul_of_nonneg (sub_nonneg.2 hx.2)] at h₂
  linarith

/-- Replacing the factors `a` and `b` in `[0, 1]` by `a'` and `b'` in `[0, 1]` changes the product
by at most the sum of the two changes. -/
theorem enorm_mul_sub_mul_le_of_mem_Icc {a a' b b' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb' : b' ∈ Icc (0 : ℝ) 1) : ‖a' * b' - a * b‖ₑ ≤ ‖a' - a‖ₑ + ‖b' - b‖ₑ := by
  simp only [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_mul_sub_mul_le (abs_le.2 ⟨by linarith [ha.1], ha.2⟩)
    (abs_le.2 ⟨by linarith [hb'.1], hb'.2⟩))

/-- Replacing the factors `a` and `b` in `[0, 1]` by `a'` and `b'` in `[0, 1]` changes `a + b - a b`
by at most the sum of the two changes. -/
theorem enorm_add_sub_mul_sub_le_of_mem_Icc {a a' b b' : ℝ} (ha' : a' ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    ‖(a' + b' - a' * b') - (a + b - a * b)‖ₑ ≤ ‖a' - a‖ₑ + ‖b' - b‖ₑ := by
  have h := enorm_mul_sub_mul_le_of_mem_Icc (a := 1 - a') (a' := 1 - a) (b := 1 - b')
    (b' := 1 - b) ⟨by linarith [ha'.2], by linarith [ha'.1]⟩
    ⟨by linarith [hb.2], by linarith [hb.1]⟩
  rwa [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left,
    show (1 - a) * (1 - b) - (1 - a') * (1 - b') = (a' + b' - a' * b') - (a + b - a * b) by ring]
    at h

end TauCeti

end
end


/- Source TauCeti.Analysis.Normed.Module.Ball, input SHA256 67896311e262562941b986ea61bf15a1d0598c7ce9139dbc98353f7c2c5eb63b -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/











/-!
# Metric balls and spheres in normed spaces

This file records how the affine map `y ↦ c • y +ᵥ x` pulls metric balls, closed balls, and
spheres back to their corresponding sets centered at zero.

The preimage formulas need only `[Norm 𝕜] [SMul 𝕜 E] [NormSMulClass 𝕜 E]` on the
scalars and their action. Balls and closed balls require `0 < ‖c‖`; spheres only require
`‖c‖ ≠ 0`. Over a normed division ring these conditions are equivalent to `c ≠ 0`, via
`norm_pos_iff` and `norm_ne_zero_iff` respectively. For a distributive action, scaling by `c`
pulls `Metric.ball (c • x) (‖c‖ * r)` back to `Metric.ball x r`
(`TauCeti.preimage_smul_ball_smul_norm`).

Sets that agree on `ball x (r * R)` have preimages under the blow-up map `y ↦ x + r • y`,
`r > 0`, that agree on `ball 0 R` (`TauCeti.preimage_add_smul_inter_ball_eq`), and hence the same
symmetric difference with any set inside it (`TauCeti.preimage_add_smul_symmDiff_inter_eq`).

The range formula identifies a positive real scaling of the unit sphere with the sphere
of that radius in a seminormed real vector space. Two points on a sphere of nonzero radius
centered at zero lie on the same line exactly when they are equal or antipodal.

The normalization lemmas compute the norm of `R⁻¹ • z` when `R ≥ 0` and characterize the unit
norm conditions for `R⁻¹ • z` when `R > 0`.
They need only a norm homogeneous under real scalar multiplication; no additive structure
or metric on the vector type is required.

For `0 < ε`, the rescaling `z ↦ ε⁻¹ • (z - y)` pulls `closedBall 0 R` back to
`closedBall y (ε * R)` (`TauCeti.inv_smul_sub_mem_closedBall_zero_iff`), so composing it with a
function supported in the closed unit ball gives a function supported in `closedBall y ε`
(`TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall`).

In a nontrivial real normed space, one ball lies in another exactly when its radius plus the
distance between the centres is at most the radius of the other. The sufficiency holds in every
pseudometric space (`Metric.closedBall_subset_closedBall'`, `Metric.ball_subset_ball'`); the
necessity uses a point of the smaller ball on the far side of its centre. A concentric annulus
`ball x R \ closedBall x r` in a seminormed real space with nontrivial topology is nonempty
exactly when `r < R` and `0 < R` (`TauCeti.ball_sdiff_closedBall_nonempty_iff`).

In a seminormed real space, no point of an open ball disjoint from `ball c r`, `r ≠ 0`, lies on
the sphere of radius `r` about `c` (`TauCeti.norm_sub_ne_of_disjoint_ball`).

For `t ≥ 0`, the outer parallel set `K + t • closedBall 0 1` of a compact set `K` is its closed
`t`-thickening (`IsCompact.add_smul_closedBall_eq_cthickening`).

A scalar of norm one maps the product of a set with a ball about zero to itself when it acts on the
ball factor (`TauCeti.mapsTo_prodMk_smul_ball`). A scalar `c` maps the ball of radius `R` about
zero into the ball of radius `ρ` once `‖c‖ * R < ρ` (`TauCeti.smul_mem_ball_zero_of_norm_mul_lt`).

A closed ball of positive radius is homeomorphic to the closed unit ball by a rescaling that
matches the boundary spheres (`TauCeti.exists_homeomorph_closedBall_one_norm_eq`).

Half the difference body of a bounded set lies in a ball of half its diameter. A bounded set
centrally symmetric up to translation lies in a ball of half its diameter about its center.

The balls of radius `‖v‖ / 2` about the points `x + j • v`, `j : ℕ`, are pairwise disjoint
(`TauCeti.pairwise_disjoint_ball_add_natCast_smul`).

For `ρ ≤ ‖ξ‖ / 2`, the points of the dilate `t • ball ξ ρ` with `t > 0` have norms strictly between
`t ‖ξ‖ / 2` and `3 t ‖ξ‖ / 2` (`TauCeti.norm_bounds_of_mem_smul_ball`), so the dilates
`c ^ k • ball ξ ρ` with `c ≥ 3` are pairwise disjoint (`TauCeti.pairwise_disjoint_pow_smul_ball`).
-/

section

namespace TauCeti

section Preimage

variable {𝕜 E P : Type*} [Norm 𝕜] [SeminormedAddCommGroup E]
  [SMul 𝕜 E] [NormSMulClass 𝕜 E] [PseudoMetricSpace P] [NormedAddTorsor E P]

/-- The affine normalization map `y ↦ c • y +ᵥ x` pulls the ball `Metric.ball x (‖c‖ * r)` back
to `Metric.ball 0 r`, for a scale `c` of positive norm. -/
@[simp]
theorem preimage_smul_vadd_ball_norm (x : P) {c : 𝕜} (hc : 0 < ‖c‖) (r : ℝ) :
    ((fun y : E ↦ c • y +ᵥ x) ⁻¹' Metric.ball x (‖c‖ * r)) = Metric.ball 0 r := by
  ext y
  simp only [Set.mem_preimage, Metric.mem_ball, dist_vadd_left, dist_zero_right, norm_smul]
  exact mul_lt_mul_iff_right₀ hc

/-- The affine map `y ↦ c • y +ᵥ x` pulls the closed ball of radius `‖c‖ * r` about `x`
back to the closed ball of radius `r` about `0`. -/
@[simp]
theorem preimage_smul_vadd_closedBall (x : P) {c : 𝕜} (hc : 0 < ‖c‖) (r : ℝ) :
    ((fun y : E ↦ c • y +ᵥ x) ⁻¹' Metric.closedBall x (‖c‖ * r)) =
      Metric.closedBall 0 r := by
  ext y
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_vadd_left, dist_zero_right, norm_smul]
  exact mul_le_mul_iff_right₀ hc

/-- The affine map `y ↦ c • y +ᵥ x` pulls the sphere of radius `‖c‖ * r` about `x`
back to the sphere of radius `r` about `0`, provided `‖c‖ ≠ 0`. -/
@[simp]
theorem preimage_smul_vadd_sphere (x : P) {c : 𝕜} (hc : ‖c‖ ≠ 0) (r : ℝ) :
    ((fun y : E ↦ c • y +ᵥ x) ⁻¹' Metric.sphere x (‖c‖ * r)) = Metric.sphere 0 r := by
  ext y
  simp only [Set.mem_preimage, Metric.mem_sphere, dist_vadd_left, dist_zero_right, norm_smul]
  exact mul_right_inj' hc

end Preimage

section PreimageSMul

variable {𝕜 E : Type*} [Norm 𝕜] [SeminormedAddCommGroup E] [DistribSMul 𝕜 E]
  [NormSMulClass 𝕜 E]

/-- Scaling by `c` pulls the ball `Metric.ball (c • x) (‖c‖ * r)` back to `Metric.ball x r`, for a
scale `c` of positive norm. -/
@[simp]
theorem preimage_smul_ball_smul_norm (x : E) {c : 𝕜} (hc : 0 < ‖c‖) (r : ℝ) :
    ((fun y : E ↦ c • y) ⁻¹' Metric.ball (c • x) (‖c‖ * r)) = Metric.ball x r := by
  ext y
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← smul_sub, norm_smul]
  exact mul_lt_mul_iff_right₀ hc

end PreimageSMul

section Locality

open scoped symmDiff

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r R : ℝ}

/-- Sets that agree on `Metric.ball x (r * R)` have preimages under `y ↦ x + r • y`, `r > 0`, that
agree on `Metric.ball 0 R`. -/
theorem preimage_add_smul_inter_ball_eq {a b : Set E} (hr : 0 < r)
    (h : a ∩ Metric.ball x (r * R) = b ∩ Metric.ball x (r * R)) :
    (fun y ↦ x + r • y) ⁻¹' a ∩ Metric.ball 0 R = (fun y ↦ x + r • y) ⁻¹' b ∩ Metric.ball 0 R := by
  have hball : (fun y ↦ x + r • y) ⁻¹' Metric.ball x (r * R) = Metric.ball 0 R := by
    simpa [abs_of_pos hr, add_comm] using
      preimage_smul_vadd_ball_norm x (c := r) (norm_pos_iff.2 hr.ne') R
  rw [← hball, ← Set.preimage_inter, ← Set.preimage_inter, h]

/-- Sets that agree on `Metric.ball x (r * R)` have preimages under `y ↦ x + r • y`, `r > 0`, with
the same symmetric difference with `c` inside every `K ⊆ Metric.ball 0 R`. -/
theorem preimage_add_smul_symmDiff_inter_eq {a b c K : Set E} (hr : 0 < r)
    (h : a ∩ Metric.ball x (r * R) = b ∩ Metric.ball x (r * R)) (hK : K ⊆ Metric.ball 0 R) :
    (((fun y ↦ x + r • y) ⁻¹' a) ∆ c) ∩ K = (((fun y ↦ x + r • y) ⁻¹' b) ∆ c) ∩ K := by
  have hK' : (fun y ↦ x + r • y) ⁻¹' a ∩ K = (fun y ↦ x + r • y) ⁻¹' b ∩ K := by
    rw [← Set.inter_eq_right.2 hK, ← Set.inter_assoc, preimage_add_smul_inter_ball_eq hr h,
      Set.inter_assoc]
  rw [Set.inter_symmDiff_distrib_right, Set.inter_symmDiff_distrib_right, hK']

end Locality

section ProdBall

open Metric Set

variable {α 𝕜 E : Type*} [Norm 𝕜] [SeminormedAddCommGroup E] [SMul 𝕜 E] [NormSMulClass 𝕜 E]

/-- Acting on the second factor by a scalar of norm one maps the product of a set with a ball about
zero to itself. -/
theorem mapsTo_prodMk_smul_ball {U : Set α} {R : ℝ} {ζ : 𝕜} (hζ : ‖ζ‖ = 1) :
    MapsTo (fun b : α × E ↦ (b.1, ζ • b.2)) (U ×ˢ ball 0 R) (U ×ˢ ball 0 R) := by
  intro b hb
  refine ⟨hb.1, ?_⟩
  simpa only [mem_ball_zero_iff, norm_smul, hζ, one_mul] using hb.2

end ProdBall

section SMulBall

open Metric

variable {𝕜 E : Type*} [SeminormedAddGroup 𝕜] [SeminormedAddGroup E] [SMul 𝕜 E]
  [NormSMulClass 𝕜 E]

/-- Scaling by `c` maps the ball of radius `R` about zero into the ball of radius `ρ` once
`‖c‖ * R < ρ`. -/
theorem smul_mem_ball_zero_of_norm_mul_lt {c : 𝕜} {R ρ : ℝ} (hc : ‖c‖ * R < ρ) {z : E}
    (hz : z ∈ ball (0 : E) R) : c • z ∈ ball (0 : E) ρ := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left hz.le (norm_nonneg c)).trans_lt hc

end SMulBall

section Sphere

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The image of the unit sphere under scaling by a positive real `c` is the sphere of radius
`c`. -/
@[simp]
theorem range_smul_coe_sphere {c : ℝ} (hc : 0 < c) :
    Set.range (fun u : Metric.sphere (0 : E) 1 ↦ c • (u : E)) = Metric.sphere 0 c := by
  rw [Set.range_comp' (c • ·) Subtype.val, Subtype.range_coe, Set.image_smul,
    smul_sphere' hc.ne', smul_zero, Real.norm_of_nonneg hc.le, mul_one]

/-- Two points of a sphere of nonzero radius centered at zero in a real seminormed space
lie on the same line exactly when they are equal or antipodal. -/
@[simp]
theorem coe_mem_span_singleton_iff {r : ℝ} (hr : r ≠ 0) {x p : Metric.sphere (0 : E) r} :
    (x : E) ∈ ℝ ∙ (p : E) ↔ x = p ∨ x = -p := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have habs : |a| = 1 := by
      apply (mul_eq_right₀ hr).1
      simpa [← ha, norm_smul] using norm_eq_of_mem_sphere x
    rcases (abs_eq zero_le_one).1 habs with rfl | rfl
    · exact Or.inl (Subtype.ext (by rw [← ha, one_smul]))
    · exact Or.inr (Subtype.ext (by rw [← ha, coe_neg_sphere, neg_one_smul]))
  · rintro (rfl | rfl)
    · exact Submodule.mem_span_singleton_self _
    · rw [coe_neg_sphere]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)

/-- The unit sphere minus `p` and `-p` is the set of its points off the line through `p`. -/
theorem compl_singleton_inter_compl_singleton_neg_eq (p : Metric.sphere (0 : E) 1) :
    ({p}ᶜ ∩ {-p}ᶜ : Set (Metric.sphere (0 : E) 1)) =
      ({x | (x : E) ∉ ℝ ∙ (p : E)} : Set (Metric.sphere (0 : E) 1)) := by
  ext x
  simp [not_or]

end Sphere

section Normalization

variable {E : Type*} [Norm E] [SMul ℝ E] [NormSMulClass ℝ E]

/-- Scaling a vector by the inverse of a positive radius puts it inside the unit norm bound
exactly when its original norm is less than that radius. -/
@[simp]
theorem norm_inv_smul_lt_one_iff {z : E} {R : ℝ} (hR : 0 < R) :
    ‖R⁻¹ • z‖ < 1 ↔ ‖z‖ < R := by
  simp [norm_smul, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR]

/-- Scaling a vector by the inverse of a positive radius gives unit norm exactly when its
original norm equals that radius. -/
@[simp]
theorem norm_inv_smul_eq_one_iff {z : E} {R : ℝ} (hR : 0 < R) :
    ‖R⁻¹ • z‖ = 1 ↔ ‖z‖ = R := by
  simp [norm_smul, Real.norm_of_nonneg hR.le, inv_mul_eq_iff_eq_mul₀ hR.ne']

/-- Scaling a vector by the inverse of a nonnegative real divides its norm by that real. -/
theorem norm_inv_smul_of_nonneg {z : E} {R : ℝ} (hR : 0 ≤ R) : ‖R⁻¹ • z‖ = ‖z‖ / R := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hR, inv_mul_eq_div]

end Normalization

section Rescaling

open Metric

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `0 < ε`, the rescaled point `ε⁻¹ • (z - y)` lies in `closedBall 0 R` exactly when `z` lies
in `closedBall y (ε * R)`. -/
theorem inv_smul_sub_mem_closedBall_zero_iff {ε : ℝ} (hε : 0 < ε) {R : ℝ} {y z : E} :
    ε⁻¹ • (z - y) ∈ closedBall (0 : E) R ↔ z ∈ closedBall y (ε * R) := by
  simp [norm_smul, abs_of_pos hε, dist_eq_norm, inv_mul_le_iff₀ hε]

/-- Rescaling a function supported in the closed unit ball to `z ↦ χ (ε⁻¹ • (z - y))` gives a
function supported in `closedBall y ε`. -/
theorem tsupport_comp_inv_smul_sub_subset_closedBall {α : Type*} [Zero α] {χ : E → α}
    (hχs : tsupport χ ⊆ closedBall 0 1) {ε : ℝ} (hε : 0 < ε) (y : E) :
    tsupport (fun z ↦ χ (ε⁻¹ • (z - y))) ⊆ closedBall y ε := by
  intro z hz
  have h := hχs (tsupport_comp_subset_preimage χ (f := fun z ↦ ε⁻¹ • (z - y)) (by fun_prop) hz)
  rwa [inv_smul_sub_mem_closedBall_zero_iff hε, mul_one] at h

end Rescaling

section Subset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {x y : E} {r s : ℝ}

/-- In a nontrivial real normed space, the closed ball of nonnegative radius `r` about `x` lies in
the closed ball of radius `s` about `y` exactly when `r + dist x y ≤ s`. -/
theorem closedBall_subset_closedBall_iff (hr : 0 ≤ r) :
    Metric.closedBall x r ⊆ Metric.closedBall y s ↔ r + dist x y ≤ s := by
  refine ⟨fun h => ?_, Metric.closedBall_subset_closedBall'⟩
  -- A vector `v` of norm `r` pointing away from `y`, so that `x + v` is as far from `y` as
  -- the closed ball about `x` allows.
  obtain ⟨v, hv, hxyv⟩ : ∃ v : E, ‖v‖ = r ∧ ‖x - y + v‖ = ‖x - y‖ + r := by
    rcases eq_or_ne x y with rfl | hxy
    · obtain ⟨v, hv⟩ := exists_norm_eq E hr
      exact ⟨v, hv, by simp [hv]⟩
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      refine ⟨(r / ‖x - y‖) • (x - y), ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
      · nth_rw 1 [← one_smul ℝ (x - y)]
        rw [← add_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
  have hmem := h (Metric.mem_closedBall.2 (by rw [dist_eq_norm, add_sub_cancel_left, hv]))
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm, hxyv] at hmem
  rwa [dist_eq_norm, add_comm]

/-- In a nontrivial real normed space, the ball of positive radius `r` about `x` lies in the ball
of radius `s` about `y` exactly when `r + dist x y ≤ s`. -/
theorem ball_subset_ball_iff (hr : 0 < r) :
    Metric.ball x r ⊆ Metric.ball y s ↔ r + dist x y ≤ s := by
  refine ⟨fun h => ?_, Metric.ball_subset_ball'⟩
  -- Every closed ball of radius `t < r` about `x` lies in the closed ball of radius `s`.
  suffices ∀ t < r, t ≤ s - dist x y by linarith [le_of_forall_lt_imp_le_of_dense this]
  intro t ht
  have hsub : Metric.closedBall x (max t 0) ⊆ Metric.closedBall y s :=
    (Metric.closedBall_subset_ball (max_lt ht hr)).trans (h.trans Metric.ball_subset_closedBall)
  linarith [le_max_left t 0, (closedBall_subset_closedBall_iff (le_max_right t 0)).1 hsub]

end Subset

section Annulus

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NontrivialTopology E]
  {x : E} {r R : ℝ}

/-- In a seminormed real vector space with nontrivial topology, the open-closed concentric annulus
`Metric.ball x R \ Metric.closedBall x r` is nonempty if and only if `r < R` and `0 < R`. -/
@[simp]
theorem ball_sdiff_closedBall_nonempty_iff :
    (Metric.ball x R \ Metric.closedBall x r).Nonempty ↔ r < R ∧ 0 < R := by
  refine ⟨?_, fun ⟨hrR, hR⟩ ↦ ?_⟩
  · rintro ⟨y, hyR, hyr⟩
    rw [Metric.mem_ball] at hyR
    rw [Metric.mem_closedBall, not_le] at hyr
    exact ⟨hyr.trans hyR, dist_nonneg.trans_lt hyR⟩
  · obtain ⟨y, hy⟩ :=
      (NormedSpace.sphere_nonempty (x := x) (r := (max 0 r + R) / 2)).2
        (by linarith [le_max_left 0 r])
    refine ⟨y, Metric.mem_ball.2 ?_, fun h ↦ ?_⟩
    · rw [Metric.mem_sphere.1 hy]
      linarith [max_lt hR hrR]
    · linarith [Metric.mem_closedBall.1 h, Metric.mem_sphere.1 hy, max_lt hR hrR, le_max_right 0 r]

end Annulus

section DisjointBall

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a seminormed real vector space, a point of an open ball disjoint from `Metric.ball c r`,
`r ≠ 0`, does not lie on the sphere of radius `r` about `c`: that sphere lies in the closure of
`Metric.ball c r`, which the open ball still misses. -/
theorem norm_sub_ne_of_disjoint_ball {x c c' : E} {r r' : ℝ} (hr : r ≠ 0)
    (hd : Disjoint (Metric.ball c r) (Metric.ball c' r')) (hx : x ∈ Metric.ball c' r') :
    ‖x - c‖ ≠ r := by
  intro hxc
  have hd' := hd.closure_left Metric.isOpen_ball
  rw [closure_ball c hr] at hd'
  exact Set.disjoint_left.1 hd' (mem_closedBall_iff_norm.2 hxc.le) hx

end DisjointBall

end TauCeti

section Parallel

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `t ≥ 0`, the outer parallel set `K + t • closedBall 0 1` of a compact set `K` is the closed
`t`-thickening of `K`. -/
theorem IsCompact.add_smul_closedBall_eq_cthickening {K : Set E} (hK : IsCompact K) {t : ℝ}
    (ht : 0 ≤ t) : K + t • Metric.closedBall (0 : E) 1 = Metric.cthickening t K := by
  rw [smul_unitClosedBall_of_nonneg ht, hK.add_closedBall_zero ht]

end Parallel

namespace TauCeti

open Metric Set
open scoped Pointwise

section Diameter

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Half the difference body `(1 / 2) • K + (-(1 / 2)) • K` of a bounded set `K` lies in the closed
ball about `0` whose radius is half the diameter of `K`. -/
theorem half_smul_add_neg_half_smul_subset_closedBall_diam_div_two {K : Set E}
    (hK : Bornology.IsBounded K) :
    (1 / 2 : ℝ) • K + (-(1 / 2) : ℝ) • K ⊆ closedBall 0 (diam K / 2) := by
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  dsimp only
  rw [mem_closedBall_zero_iff, neg_smul, ← sub_eq_add_neg, ← smul_sub]
  exact norm_half_smul_sub_le (dist_eq_norm a b ▸ dist_le_diam_of_mem hK ha hb)

/-- A bounded set `H` with `-H = v +ᵥ H` is symmetric about `-(1 / 2) • v`, so it lies in the
closed ball of radius `diam H / 2` about that point. -/
theorem subset_closedBall_diam_div_two_of_neg_eq_vadd {H : Set E}
    (hH : Bornology.IsBounded H) {v : E} (hv : -H = v +ᵥ H) :
    H ⊆ closedBall (-((1 / 2 : ℝ) • v)) (diam H / 2) := by
  intro y hy
  have hy' : -v + -y ∈ H := (mem_vadd_set_iff_neg_vadd_mem).1 (hv ▸ Set.neg_mem_neg.2 hy)
  have hcenter : y + (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • (y - (-v + -y)) := by module
  rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, hcenter]
  exact norm_half_smul_sub_le (dist_eq_norm y _ ▸ dist_le_diam_of_mem hH hy hy')

end Diameter

section Dilate

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of the dilate `t • ball ξ ρ`, for `t > 0` and `ρ ≤ ‖ξ‖ / 2`, has norm between
`t ‖ξ‖ / 2` and `3 t ‖ξ‖ / 2`. -/
theorem norm_bounds_of_mem_smul_ball {ξ : E} {ρ t : ℝ} (hρ : ρ ≤ ‖ξ‖ / 2) (ht : 0 < t)
    {x : E} (hx : x ∈ t • ball ξ ρ) : t * ‖ξ‖ / 2 < ‖x‖ ∧ ‖x‖ < 3 * t * ‖ξ‖ / 2 := by
  obtain ⟨y, hy, rfl⟩ := mem_smul_set.1 hx
  have hy' : ‖y - ξ‖ < ‖ξ‖ / 2 := (mem_ball_iff_norm.1 hy).trans_le hρ
  have h₁ := norm_sub_norm_le y ξ
  have h₂ := norm_sub_norm_le ξ y
  rw [norm_sub_rev] at h₂
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  constructor <;> nlinarith

/-- For `ρ ≤ ‖ξ‖ / 2` and `c ≥ 3`, the dilates `c ^ k • ball ξ ρ` are pairwise disjoint: their
norms lie in the disjoint intervals `(c ^ k ‖ξ‖ / 2, 3 c ^ k ‖ξ‖ / 2)`. -/
theorem pairwise_disjoint_pow_smul_ball {c : ℝ} (hc : 3 ≤ c) {ξ : E} {ρ : ℝ}
    (hρ : ρ ≤ ‖ξ‖ / 2) :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦ (c ^ k) • ball ξ ρ) := by
  have hc0 : 0 < c := by linarith
  refine (pairwise_disjoint_on _).2 fun j k hjk ↦ Set.disjoint_left.2 fun x hxj hxk ↦ ?_
  have h₁ := (norm_bounds_of_mem_smul_ball hρ (pow_pos hc0 j) hxj).2
  have h₂ := (norm_bounds_of_mem_smul_ball hρ (pow_pos hc0 k) hxk).1
  -- `3 c ^ j ≤ c ^ (j + 1) ≤ c ^ k`, so the two norm intervals cannot overlap.
  have hpow : 3 * c ^ j ≤ c ^ k :=
    calc 3 * c ^ j ≤ c * c ^ j := by gcongr
      _ = c ^ (j + 1) := (pow_succ' c j).symm
      _ ≤ c ^ k := pow_le_pow_right₀ (by linarith) hjk
  nlinarith [norm_nonneg ξ]

end Dilate

section Rescaling

/-- The closed ball of radius `r > 0` is homeomorphic to the unit closed ball by a rescaling that
carries the boundary sphere onto the boundary sphere. -/
theorem exists_homeomorph_closedBall_one_norm_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {r : ℝ} (hr : 0 < r) :
    ∃ S : Metric.closedBall (0 : V) r ≃ₜ Metric.closedBall (0 : V) 1,
      ∀ v : Metric.closedBall (0 : V) r, ‖(S v : V)‖ = 1 ↔ ‖(v : V)‖ = r := by
  refine ⟨(Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')).subtype fun v ↦ by
    simp [norm_smul, abs_of_pos hr, inv_mul_le_iff₀ hr], fun v ↦ ?_⟩
  simp [norm_smul, abs_of_pos hr, inv_mul_eq_one₀ hr.ne', eq_comm]

end Rescaling

section Disjoint

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The balls of radius `‖v‖ / 2` about the points `x + j • v`, `j : ℕ`, are pairwise disjoint. -/
theorem pairwise_disjoint_ball_add_natCast_smul (x v : E) :
    Pairwise (Function.onFun Disjoint fun j : ℕ => ball (x + (j : ℝ) • v) (‖v‖ / 2)) := by
  intro i j hij
  refine ball_disjoint_ball ?_
  have h : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    simpa only [Nat.dist_eq] using Nat.pairwise_one_le_dist hij
  have hdist : dist (x + (i : ℝ) • v) (x + (j : ℝ) • v) = |(i : ℝ) - j| * ‖v‖ := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  rw [hdist, add_halves]
  nlinarith [norm_nonneg v]

end Disjoint

end TauCeti

end
end


/- Source TauCeti.MeasureTheory.Integral.MaximalFunction, input SHA256 a10f17bcf78c315f43c5e1b3284ae545a77ec050ddd695063365ce4c67d78516 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





-- `TauCeti.MeasureTheory.Integral.Marcinkiewicz.Basic` is imported privately: its operator-level
-- interpolation API is used only to prove the strong maximal inequalities below.

-- `Mathlib.MeasureTheory.Constructions.BorelSpace.Order` is imported privately: it is used only
-- for `LowerSemicontinuous.measurable`, inside the proof of `TauCeti.measurable_maximalFunction`.

-- `TauCeti.MeasureTheory.Covering.Vitali` is imported privately: its Vitali summation lemma and
-- covering estimate appear only inside the proofs of the weak-type inequalities.

-- `TauCeti.MeasureTheory.Integral.Lebesgue.Truncation` is imported privately: it supplies
-- `TauCeti.lintegral_rpow_le_of_forall_le` inside the proof of the vector-valued inequality.

-- `TauCeti.Analysis.SpecialFunctions.Pow.NNReal` is imported privately: it supplies the
-- cancellation `ENNReal.rpow_one_sub_le_of_le_mul_rpow` inside the proof of the vector-valued
-- inequality, and the constant identity `ENNReal.ofReal_mul_inv_two_rpow_div_mul_two_mul` inside
-- the proofs of the strong-type inequalities.

-- `TauCeti.MeasureTheory.Integral.Average` is imported privately: its change of variables for
-- averages, `TauCeti.setLAverage_comp_preimage_of_map_eq_smul`, is used only inside the proofs of
-- the translation and dilation invariance of the maximal function.

-- `TauCeti.Analysis.Normed.Module.Ball` is imported privately: it supplies
-- `TauCeti.preimage_smul_ball_smul_norm` inside the proof of the dilation invariance.


/-!
# The Hardy–Littlewood maximal function

The **centred Hardy–Littlewood maximal function** of `f` is

`M f x = ⨆ r > 0, ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ`,

the largest average of `‖f‖` over a ball centred at `x`. This file defines it, records the two
endpoint bounds it satisfies, and proves the **maximal inequality** in both of its forms: the weak
type `(1,1)` bound

`t * μ {x | t < M f x} ≤ 4 ^ n * ∫⁻ x, ‖f x‖ₑ ∂μ`

and, for `1 < p < ∞`, the strong type `(p, p)` bound `‖M f‖_p ≤ C(n, p) * ‖f‖_p`, for `μ` an
additive Haar measure on a real normed space of finite dimension `n`.

It also proves the two maximal inequalities of Fefferman and Stein: the **weighted** inequality

`∫⁻ (M f) ^ p * w ∂μ ≤ C(n, p) * ∫⁻ ‖f‖ₑ ^ p * M w ∂μ`

for every weight `w` and `1 < p < ∞`, and from it the **vector-valued** inequality

`∫⁻ (∑' i, (M fᵢ) ^ r) ^ (p / r) ∂μ ≤ C(n, r, p) * ∫⁻ (∑' i, ‖fᵢ‖ₑ ^ r) ^ (p / r) ∂μ`

for countable families and `1 < r ≤ p < ∞`. With `r = 2` the latter bounds the maximal functions of
the pieces of a square function, which is the form Littlewood–Paley theory uses.

The maximal inequality drives Calderón–Zygmund theory and, through it, the `Lᵖ` regularity
theory for elliptic equations.
It is also where the classical *asymmetric* pair of endpoints originates: `M` is bounded on `L^∞`
(`TauCeti.maximalFunction_le_eLpNormEssSup`) but, in positive dimension, not on `L¹`: the maximal
function of the indicator of an interval decays like `1 / |x|` and is not integrable
(`TauCeti.lintegral_maximalFunction_indicator_Icc_eq_top`, in
`TauCeti.MeasureTheory.Integral.MaximalFunction.Indicator`). So the correct `L¹` statement is the
weak-type bound, and the strong `(p, p)` bounds are obtained from those two ends by Marcinkiewicz
interpolation. The qualification matters:
the `L¹` failure is a positive-dimensional phenomenon, since in dimension `0` every ball is the
whole space and the averages defining `M f` collapse to `‖f‖ₑ`.

## The proof

The weak-type bound is the Vitali covering argument, isolated here as
`TauCeti.mul_measure_le_of_forall_exists_ball`: if every point of a set `S` is the centre of a ball
of radius at most `R` on which `∫⁻ g` is at least `t` times the measure of the ball, then
`t * μ S ≤ 4 ^ n * ∫⁻ g`. It is a case of `TauCeti.exists_superset_setLIntegral_le`, which
extracts a pairwise disjoint subfamily of those balls whose fourfold enlargements still cover `S`
and sums the ball-wise estimates over it; the enlargement costs the factor `4 ^ n` because a Haar
measure scales a ball of radius `r` by `r ^ n`. The weighted inequalities use instead the
two-measure form `TauCeti.mul_measure_le_lintegral_of_forall_exists_ball` of the covering
argument, from `TauCeti.MeasureTheory.Covering.Vitali`.

Applying this to `S = {x | t < M f x}` needs a uniform bound on the radii it selects, and that is
where finiteness of `∫⁻ ‖f‖ₑ` enters: a ball whose average exceeds `t` has measure less than
`∫⁻ ‖f‖ₑ / t`, which in positive dimension bounds its radius. In dimension `0` it does not — every
ball is the whole space — and that degenerate case is proved separately.

The strong type `(p, p)` bound then comes from
`TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup`, the operator-level diagonal
case of Marcinkiewicz interpolation. That theorem performs the reusable split at height `c * t`.
Here `c = d = 2⁻¹`, so the low part is bounded by `t / 2`, its maximal function never reaches
`t`, and the weak-type bound applied to the high part gives
`t * μ {M f > t} ≤ 2 * 4 ^ n * ∫⁻ x in {‖f‖ₑ > t / 2}, ‖f x‖ₑ ∂μ`.

The weighted weak type `(1, 1)` bound
`t * ∫⁻ x in {x | t < M f x}, w x ∂μ ≤ 5 ^ n * ∫⁻ ‖f‖ₑ * M w ∂μ` is the same covering argument
with the `w`-mass of the enlarged balls in place of their measure: the closed ball of radius `4 r`
around the centre of `ball x r` lies in the ball of radius `5 r` around any point `y` of `ball x r`,
so its `w`-mass is at most `5 ^ n * μ (ball x r) * M w y`. The radii are bounded by exhausting the
superlevel set with balls of radius at most `N`. Since `M w` vanishes nowhere unless `w = 0` almost
everywhere, `μ` and `μ.withDensity (M w)` then have the same null sets, the `L^∞` endpoint is the
unweighted one, and Marcinkiewicz interpolation from `μ.withDensity (M w)` to `μ.withDensity w`
gives the weighted strong bound.

For the vector-valued bound with `r < p`, write `q = p / r`, `F = ∑' i, (M fᵢ) ^ r` and
`G = ∑' i, ‖fᵢ‖ₑ ^ r`, and let `g ≤ F` be a truncation of `F` with `∫⁻ g ^ q` finite. Then
`∫⁻ g ^ q ≤ ∫⁻ F * g ^ (q - 1)`, the weighted inequality with the weight `g ^ (q - 1)` bounds this
by a multiple of `∫⁻ G * M (g ^ (q - 1))`, and Hölder's inequality together with the scalar maximal
inequality in `Lˢ`, `s` the exponent conjugate to `q`, bounds that by a multiple of
`(∫⁻ G ^ q) ^ (1 / q) * (∫⁻ g ^ q) ^ (1 / s)`. Dividing by the finite factor `(∫⁻ g ^ q) ^ (1 / s)`
and letting the truncations increase to `F` gives the bound for `∫⁻ F ^ q`.

## Main declarations

* `TauCeti.maximalFunction`: the centred Hardy–Littlewood maximal function, with
  `TauCeti.setLAverage_le_maximalFunction`, `TauCeti.maximalFunction_le` and
  `TauCeti.lt_maximalFunction_iff` as its interface.
* `TauCeti.maximalFunction_const`: the maximal function of a constant is that constant, so the
  normalisation is the intended one.
* `TauCeti.maximalFunction_mono_ae`, `TauCeti.maximalFunction_congr_ae`: `M` is monotone in `‖f‖ₑ`
  almost everywhere, so `M f` depends on `f` only through `‖f‖ₑ` and only up to a null set.
* `TauCeti.maximalFunction_enorm`: replacing a function by its extended norm leaves its maximal
  function unchanged.
* `TauCeti.maximalFunction_zero`, `TauCeti.maximalFunction_add_le`,
  `TauCeti.maximalFunction_const_smul`: `M` is sublinear. Subadditivity and the endpoint bounds
  feed directly into `TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup`.
* `TauCeti.maximalFunction_le_eLpNormEssSup`: the `L^∞` endpoint.
* `TauCeti.maximalFunction_comp_add_right`, `TauCeti.maximalFunction_comp_smul`: `M` commutes with
  translations and, for an additive Haar measure, with dilations, so the constants of the maximal
  inequalities cannot depend on position or scale.
* `TauCeti.ae_enorm_eq_zero_of_maximalFunction_eq_zero`: `M f` vanishes nowhere unless `f = 0`
  almost everywhere.
* `TauCeti.lowerSemicontinuous_maximalFunction`, `TauCeti.measurable_maximalFunction`: the
  superlevel sets `{x | t < M f x}` are open, so `M f` is Borel measurable.
* `TauCeti.setLIntegral_ball_le_two_pow_mul_measure_mul_maximalFunction`: the average of `‖f‖ₑ`
  over any ball containing `x` is at most `2ⁿ M f x`.
* `TauCeti.mul_measure_le_of_forall_exists_ball`: the Vitali covering estimate for a Haar
  measure.
* `TauCeti.mul_measure_lt_maximalFunction_le`, `TauCeti.measure_lt_maximalFunction_le`: the
  **maximal inequality**, in product and in quotient form.
* `TauCeti.ae_maximalFunction_lt_top`: the maximal function of an `L¹` function is finite almost
  everywhere.
* `TauCeti.lintegral_rpow_maximalFunction_le`, `TauCeti.eLpNorm_maximalFunction_le`: the
  **strong type `(p, p)` maximal inequality** for `1 < p < ∞`, with the explicit constant
  `TauCeti.maximalFunctionConst`.
* `TauCeti.eLpNorm_maximalFunction_rpow_rpow_inv_le`: the maximal function
  `M_q f = (M (‖f‖ₑ ^ q)) ^ (1 / q)` is bounded on `Lᵖ` for `0 < q < p < ∞`.
* `TauCeti.lintegral_rpow_le_of_sq_le_maximalFunction`: integrating a pointwise bound of `g²` by
  three maximal functions, as in the sharp function method.
* `TauCeti.mul_setLIntegral_lt_maximalFunction_le`,
  `TauCeti.lintegral_rpow_maximalFunction_mul_le`: the **weighted maximal inequality** of
  Fefferman and Stein, of weak type `(1, 1)` and of strong type `(p, p)` for `1 < p < ∞`.
* `TauCeti.lintegral_tsum_maximalFunction_rpow_le`,
  `TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le`: the **vector-valued maximal inequality**
  of Fefferman and Stein for `1 < r ≤ p < ∞`.
* `TauCeti.eLpNorm_maximalFunction_lt_top`,
  `TauCeti.ae_maximalFunction_lt_top_of_eLpNorm_ne_top`: a function with finite `Lᵖ` seminorm
  has a maximal function with finite `Lᵖ` seminorm for `1 < p ≤ ∞`, and the maximal function
  is finite almost everywhere for every `1 ≤ p ≤ ∞`.

The maximal function defined here is the *centred* one, whose averages are over the balls centred
at the point. The uncentred variant, over all balls containing the point, is comparable to it with
a dimensional constant and is not needed downstream.

## References

* E. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter I.
* L. Grafakos, *Classical Fourier Analysis*, Sections 2.1 and 5.6.
* C. Fefferman, E. M. Stein, *Some maximal inequalities*, Amer. J. Math. **93** (1971), 107–115.
-/

section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

section PseudoMetricSpace

variable {X F F' : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] [ENorm F']

/-- The **centred Hardy–Littlewood maximal function** of `f` with respect to `μ`: the supremum
over the radii `r > 0` of the average of `‖f‖ₑ` over the ball of radius `r` centred at `x`.

The averages are taken in `ℝ≥0∞`, so this is defined for every `f`, taking the value `∞` at the
points where the averages are unbounded. -/
noncomputable def maximalFunction (μ : Measure X) (f : X → F) (x : X) : ℝ≥0∞ :=
  ⨆ r > 0, ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ

variable {μ : Measure X} {f : X → F} {g : X → F'} {x : X} {r : ℝ} {a t : ℝ≥0∞}

theorem maximalFunction_def (μ : Measure X) (f : X → F) (x : X) :
    maximalFunction μ f x = ⨆ r > 0, ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ := (rfl)

/-- Every ball average is at most the maximal function: the introduction rule. -/
theorem setLAverage_le_maximalFunction (μ : Measure X) (f : X → F) (x : X) (hr : 0 < r) :
    ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ ≤ maximalFunction μ f x := by
  rw [maximalFunction_def]
  exact le_iSup₂ (f := fun r (_ : 0 < r) => ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ) r hr

/-- The integral of `‖f‖ₑ` over a ball of finite measure is at most the measure of the ball times
the maximal function at its centre. -/
theorem setLIntegral_ball_le_measure_mul_maximalFunction (hr : 0 < r) (hμ : μ (ball x r) ≠ ∞) :
    ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ ≤ μ (ball x r) * maximalFunction μ f x := by
  rw [← measure_mul_setLAverage _ hμ]
  gcongr
  exact setLAverage_le_maximalFunction μ f x hr

/-- A bound holding for every ball average bounds the maximal function: the elimination rule. -/
theorem maximalFunction_le (h : ∀ r > 0, ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ ≤ a) :
    maximalFunction μ f x ≤ a := by
  rw [maximalFunction_def]
  exact iSup₂_le h

/-- The maximal function exceeds `t` exactly when some ball average does. -/
theorem lt_maximalFunction_iff :
    t < maximalFunction μ f x ↔ ∃ r > 0, t < ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ := by
  rw [maximalFunction_def]
  simp only [lt_iSup_iff, exists_prop]

/-- If `‖f‖ₑ ≤ ‖g‖ₑ` almost everywhere, then `M f ≤ M g`. -/
theorem maximalFunction_mono_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    maximalFunction μ f x ≤ maximalFunction μ g x :=
  maximalFunction_le fun _ hr =>
    (setLAverage_mono_ae _ h).trans (setLAverage_le_maximalFunction μ g x hr)

/-- Functions whose norms agree almost everywhere have the same maximal function. -/
theorem maximalFunction_congr_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) :
    maximalFunction μ f x = maximalFunction μ g x :=
  le_antisymm (maximalFunction_mono_ae (h.mono fun _ hy => hy.le))
    (maximalFunction_mono_ae (h.mono fun _ hy => hy.ge))

/-- Replacing a function by its extended norm leaves its maximal function unchanged. -/
@[simp]
theorem maximalFunction_enorm (μ : Measure X) (f : X → F) :
    maximalFunction μ (fun x => ‖f x‖ₑ) = maximalFunction μ f :=
  funext fun _ => maximalFunction_congr_ae (.of_forall fun _ => by simp)

/-- The `L^∞` endpoint of the maximal inequality: the maximal function of `f` is bounded by the
essential supremum of `‖f‖`, with constant `1`. -/
theorem maximalFunction_le_eLpNormEssSup (μ : Measure X) (f : X → F) (x : X) :
    maximalFunction μ f x ≤ eLpNormEssSup f μ := by
  rw [eLpNormEssSup_eq_essSup_eNorm]
  exact maximalFunction_le fun r _ => setLAverage_le_essSup _ _

/-- The maximal function of a constant is its extended norm for any open positive, locally finite
measure. Local finiteness supplies a ball with positive finite measure at each point. -/
@[simp]
theorem maximalFunction_const (μ : Measure X) [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ]
    (c : F) (x : X) : maximalFunction μ (fun _ => c) x = ‖c‖ₑ := by
  refine le_antisymm ((maximalFunction_le_eLpNormEssSup μ _ x).trans
    (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun _ => le_rfl))) ?_
  obtain ⟨r, hr, hfinite⟩ := (μ.finiteAt_nhds x).exists_mem_basis nhds_basis_ball
  exact (setLAverage_const (measure_ball_pos μ x hr).ne' hfinite.ne ‖c‖ₑ).ge.trans
    (setLAverage_le_maximalFunction μ _ x hr)

/-- The maximal inequality, with constant `1`, in the degenerate case of a space with at most one
point, where every positive-radius ball is the whole space. -/
private theorem mul_measure_lt_maximalFunction_le_of_subsingleton [Subsingleton X] (μ : Measure X)
    (f : X → F) (t : ℝ≥0∞) :
    t * μ {x | t < maximalFunction μ f x} ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
  rcases eq_empty_or_nonempty {x | t < maximalFunction μ f x} with hS | ⟨x, hx⟩
  · simp [hS]
  obtain ⟨r, hr, hlt⟩ := lt_maximalFunction_iff.mp hx
  have hball : ball x r = univ :=
    eq_univ_of_forall fun y => by simpa [Subsingleton.elim y x] using hr
  rw [setLAverage_eq, hball, Measure.restrict_univ] at hlt
  calc t * μ {x | t < maximalFunction μ f x}
      ≤ t * μ univ := by gcongr; exact subset_univ _
    _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := (ENNReal.mul_lt_of_lt_div hlt).le

section Sublinear

/-- The maximal function is positively homogeneous: scaling `f` by `c` scales `M f` by `‖c‖ₑ`.
This is the first half of the sublinearity of `M`, the second being
`TauCeti.maximalFunction_add_le`. -/
@[simp]
theorem maximalFunction_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (μ : Measure X) (c : 𝕜) (f : X → F) (x : X) :
    maximalFunction μ (c • f) x = ‖c‖ₑ * maximalFunction μ f x := by
  rw [maximalFunction_def, maximalFunction_def]
  simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  exact iSup_congr fun r => iSup_congr fun _ => by
    rw [laverage_eq', laverage_eq', lintegral_const_mul' _ _ eNorm_ne_top]

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G] {f g : X → G}

/-- The maximal function of the zero function is zero. -/
@[simp]
theorem maximalFunction_zero (μ : Measure X) (x : X) : maximalFunction μ (0 : X → G) x = 0 := by
  simp [maximalFunction_def]

/-- The maximal function is subadditive, the second half of that sublinearity. Only the norm of the
first summand need be measurable. -/
theorem maximalFunction_add_le (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) (x : X) :
    maximalFunction μ (f + g) x ≤ maximalFunction μ f x + maximalFunction μ g x := by
  refine maximalFunction_le fun r hr => ?_
  calc ⨍⁻ y in ball x r, ‖(f + g) y‖ₑ ∂μ
      ≤ ⨍⁻ y in ball x r, (‖f y‖ₑ + ‖g y‖ₑ) ∂μ :=
        setLAverage_mono_ae _ (.of_forall fun y => eNorm_add_le (f y) (g y))
    _ = ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ + ⨍⁻ y in ball x r, ‖g y‖ₑ ∂μ := by
        rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, lintegral_add_left' hf.restrict,
          ENNReal.add_div]
    _ ≤ maximalFunction μ f x + maximalFunction μ g x :=
        add_le_add (setLAverage_le_maximalFunction μ f x hr)
          (setLAverage_le_maximalFunction μ g x hr)

end Sublinear

end PseudoMetricSpace

/-! ### Translation and dilation invariance -/

section Invariance

variable {X Y F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Y] [ENorm F] {μ : Measure X} {ν : Measure Y} {a : ℝ≥0∞}

/-- The maximal function commutes with a measurable equivalence `e` that pushes `μ` forward to a
positive finite multiple of `ν` and maps each ball `B(x, r)` onto the ball `B(e x, k r)`, for a
fixed `k > 0`. -/
private theorem maximalFunction_comp_of_map_eq_smul {e : X ≃ᵐ Y} (he : μ.map e = a • ν)
    (ha : a ≠ 0) (ha' : a ≠ ∞) {k : ℝ} (hk : 0 < k)
    (hball : ∀ x r, e ⁻¹' ball (e x) (k * r) = ball x r) (f : Y → F) (x : X) :
    maximalFunction μ (fun y => f (e y)) x = maximalFunction ν f (e x) := by
  refine le_antisymm (maximalFunction_le fun r hr => ?_) (maximalFunction_le fun r hr => ?_)
  · rw [← hball x r, setLAverage_comp_preimage_of_map_eq_smul he ha ha' (fun y => ‖f y‖ₑ)]
    exact setLAverage_le_maximalFunction ν f (e x) (mul_pos hk hr)
  · have h := setLAverage_le_maximalFunction μ (fun y => f (e y)) x (div_pos hr hk)
    rwa [← hball x (r / k), mul_div_cancel₀ r hk.ne',
      setLAverage_comp_preimage_of_map_eq_smul he ha ha' (fun y => ‖f y‖ₑ)] at h

/-- **The maximal function commutes with translations** for a right-invariant measure:
`M (f (· + b)) x = M f (x + b)`. -/
@[simp]
theorem maximalFunction_comp_add_right {G : Type*} [SeminormedAddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd G] {μ : Measure G} [μ.IsAddRightInvariant] (f : G → F) (b x : G) :
    maximalFunction μ (fun y => f (y + b)) x = maximalFunction μ f (x + b) :=
  maximalFunction_comp_of_map_eq_smul (e := MeasurableEquiv.addRight b) (a := 1)
    (by simpa using map_add_right_eq_self μ b) one_ne_zero ENNReal.one_ne_top one_pos
    (fun x r => by simp [preimage_add_right_ball]) f x

/-- **The maximal function commutes with dilations** for an additive Haar measure on a
finite-dimensional real normed space: `M (f (t • ·)) x = M f (t • x)` for `t ≠ 0`. The averages
over `B(x, r)` and `B(t • x, |t| r)` agree, because the dilation scales every measure by the same
factor `|t|ⁿ`. -/
@[simp]
theorem maximalFunction_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (f : E → F) {t : ℝ} (ht : t ≠ 0) (x : E) :
    maximalFunction μ (fun y => f (t • y)) x = maximalFunction μ f (t • x) :=
  maximalFunction_comp_of_map_eq_smul (e := MeasurableEquiv.smul₀ t ht)
    (Measure.map_addHaar_smul μ ht) (by simp [ht]) ENNReal.ofReal_ne_top (norm_pos_iff.2 ht)
    (fun x r => by
      rw [MeasurableEquiv.coe_smul₀]; exact preimage_smul_ball_smul_norm x (norm_pos_iff.2 ht) r)
    f x

end Invariance

section Haar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [ENorm F] {μ : Measure E} [μ.IsAddHaarMeasure] {t : ℝ≥0∞}

/-- Enlarging a ball by the factor `4` multiplies its measure by `4 ^ n`: the dimensional cost of
the Vitali enlargement. -/
private theorem addHaar_ball_four_mul (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) {r : ℝ}
    (hr : 0 < r) : μ (ball x (4 * r)) = 4 ^ finrank ℝ E * μ (ball x r) := by
  rw [Measure.addHaar_ball_of_pos μ x (by positivity : (0 : ℝ) < 4 * r),
    Measure.addHaar_ball_of_pos μ x hr, ← mul_assoc, mul_pow,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 ^ finrank ℝ E),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- **The uncentred average is controlled by the centred maximal function.** If `x` lies in the
ball `B(c, r)`, then `∫_{B(c, r)} ‖f‖ₑ ≤ 2ⁿ μ (B(c, r)) M f x`, with `n` the dimension of the space:
the ball `B(c, r)` lies in the ball `B(x, 2 r)` centred at `x`, of measure `2ⁿ μ (B(c, r))`. -/
theorem setLIntegral_ball_le_two_pow_mul_measure_mul_maximalFunction (μ : Measure E)
    [μ.IsAddHaarMeasure] (f : E → F) {x c : E} {r : ℝ} (hx : x ∈ ball c r) :
    ∫⁻ y in ball c r, ‖f y‖ₑ ∂μ ≤ 2 ^ finrank ℝ E * μ (ball c r) * maximalFunction μ f x := by
  have hr : 0 < r := pos_of_mem_ball hx
  have hsub : ball c r ⊆ ball x (2 * r) := fun y hy => by
    rw [mem_ball] at hx hy ⊢
    linarith [dist_triangle y c x, dist_comm x c]
  have hμ : μ (ball x (2 * r)) = 2 ^ finrank ℝ E * μ (ball c r) := by
    rw [μ.addHaar_ball_mul_of_pos x two_pos, μ.addHaar_ball_center c,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  calc ∫⁻ y in ball c r, ‖f y‖ₑ ∂μ ≤ ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ := lintegral_mono_set hsub
    _ ≤ μ (ball x (2 * r)) * maximalFunction μ f x :=
        setLIntegral_ball_le_measure_mul_maximalFunction (by positivity) measure_ball_lt_top.ne
    _ = 2 ^ finrank ℝ E * μ (ball c r) * maximalFunction μ f x := by rw [hμ]

/-- **The Vitali covering estimate.** If every point of `S` is the centre of a ball of radius at
most `R` on which `∫⁻ g` is at least `t` times the measure of the ball, then
`t * μ S ≤ 4 ^ n * ∫⁻ g`, with `n` the dimension of the space.

The factor `4 ^ n` is the cost of passing from a pairwise disjoint subfamily of those balls to its
fourfold enlargement, which still covers `S`. -/
theorem mul_measure_le_of_forall_exists_ball {S : Set E} {R : ℝ} {g : E → ℝ≥0∞}
    (hS : ∀ x ∈ S, ∃ r ∈ Ioc 0 R, t * μ (ball x r) ≤ ∫⁻ y in ball x r, g y ∂μ) :
    t * μ S ≤ 4 ^ finrank ℝ E * ∫⁻ y, g y ∂μ := by
  choose! r hr hle using hS
  -- On each enlarged ball, `∫⁻ t = t * μ (B(x, 4 r x)) = 4 ^ n * t * μ (B(x, r x))`.
  obtain ⟨U, -, hSU, hU⟩ := exists_superset_setLIntegral_le (μ := μ) (S := univ)
    (G := fun _ => t) (F := fun y => 4 ^ finrank ℝ E * g y) hr (fun _ _ => subset_univ _)
    fun x hx => by
      rw [setLIntegral_const, lintegral_const_mul' _ _ (by simp),
        addHaar_ball_four_mul μ x (hr x hx).1, mul_left_comm]
      gcongr
      exact hle x hx
  calc t * μ S ≤ t * μ U := by gcongr
    _ = ∫⁻ _ in U, t ∂μ := (setLIntegral_const _ _).symm
    _ ≤ _ := by simpa [lintegral_const_mul' _ _ (by simp : (4 : ℝ≥0∞) ^ finrank ℝ E ≠ ⊤)] using hU

/-- The superlevel sets of the maximal function are open: enlarging the radius slightly keeps the
average of `‖f‖ₑ` above `t`, at every nearby centre. -/
theorem lowerSemicontinuous_maximalFunction (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) :
    LowerSemicontinuous (maximalFunction μ f) := by
  intro x t ht
  obtain ⟨r, hr, hlt⟩ := lt_maximalFunction_iff.mp ht
  have hc₀ : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hc_top : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hpos : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal (s ^ finrank ℝ E) * μ (ball (0 : E) 1) ≠ 0 := fun s hs =>
    mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hs _)).ne' hc₀
  have hne : ∀ s : ℝ, ENNReal.ofReal (s ^ finrank ℝ E) * μ (ball (0 : E) 1) ≠ ∞ := fun _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc_top
  rw [setLAverage_eq] at hlt
  have hmul : t * (ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball (0 : E) 1)) <
      ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ := by
    rw [← Measure.addHaar_ball_of_pos μ x hr]
    exact ENNReal.mul_lt_of_lt_div hlt
  -- A slightly larger radius still works, by continuity of `s ↦ t * (s ^ n * μ (ball 0 1))`.
  have hcont : Tendsto
      (fun s : ℝ => t * (ENNReal.ofReal (s ^ finrank ℝ E) * μ (ball (0 : E) 1))) (𝓝 r)
      (𝓝 (t * (ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball (0 : E) 1)))) :=
    ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.tendsto _).comp ((continuous_pow _).tendsto r)) (.inr hc_top))
      (.inl (hpos r hr))
  have hev : ∀ᶠ s : ℝ in 𝓝[>] r,
      t * (ENNReal.ofReal (s ^ finrank ℝ E) * μ (ball (0 : E) 1)) <
        ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ :=
    (hcont.mono_left nhdsWithin_le_nhds).eventually_lt_const hmul
  obtain ⟨s, hs, hrs⟩ := (hev.and self_mem_nhdsWithin).exists
  have hrs' : r < s := hrs
  have hs_pos : 0 < s := hr.trans hrs'
  -- Every centre within `s - r` of `x` then has a ball average exceeding `t`.
  filter_upwards [ball_mem_nhds x (sub_pos.mpr hrs')] with y hy
  refine lt_of_lt_of_le ?_ (setLAverage_le_maximalFunction μ f y hs_pos)
  rw [setLAverage_eq, Measure.addHaar_ball_of_pos μ y hs_pos,
    ENNReal.lt_div_iff_mul_lt (.inl (hpos s hs_pos)) (.inl (hne s))]
  refine hs.trans_le (lintegral_mono_set (ball_subset_ball' ?_))
  rw [dist_comm]
  linarith [mem_ball.mp hy]

/-- The maximal function is Borel measurable, being lower semicontinuous. No hypothesis on `f` is
needed: the supremum defining `M f` is over balls, not over values of `f`. -/
@[fun_prop]
theorem measurable_maximalFunction (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) :
    Measurable (maximalFunction μ f) :=
  (lowerSemicontinuous_maximalFunction μ f).measurable

/-- **The Hardy–Littlewood maximal inequality**, the weak-type `(1,1)` bound: the measure of the
set where the maximal function exceeds `t`, multiplied by `t`, is at most `4 ^ n` times the `L¹`
norm of `f`, with `n` the dimension of the space.

No integrability hypothesis is needed: the bound is vacuous when `∫⁻ x, ‖f x‖ₑ ∂μ = ∞`. -/
theorem mul_measure_lt_maximalFunction_le (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F)
    (t : ℝ≥0∞) :
    t * μ {x | t < maximalFunction μ f x} ≤ 4 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ ∂μ) ∞ with hI | hI
  · rw [hI, ENNReal.mul_top (pow_ne_zero _ (by norm_num))]
    exact le_top
  rcases eq_or_ne t 0 with rfl | ht₀
  · simp
  rcases eq_or_ne t ∞ with rfl | ht_top
  · -- the superlevel set at `∞` is empty
    simp
  rcases subsingleton_or_nontrivial E with _ | _
  · exact (mul_measure_lt_maximalFunction_le_of_subsingleton μ f t).trans
      (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num)))
  have hc₀ : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hc_top : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have htc₀ : t * μ (ball (0 : E) 1) ≠ 0 := mul_ne_zero ht₀ hc₀
  have htc_top : t * μ (ball (0 : E) 1) ≠ ∞ := ENNReal.mul_ne_top ht_top hc_top
  -- Every point of the superlevel set is the centre of a ball whose average exceeds `t`.
  have hex : ∀ x ∈ {x | t < maximalFunction μ f x},
      ∃ r : ℝ, 0 < r ∧ t * μ (ball x r) < ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ := by
    intro x hx
    obtain ⟨r, hr, hlt⟩ := lt_maximalFunction_iff.mp hx
    rw [setLAverage_eq] at hlt
    exact ⟨r, hr, ENNReal.mul_lt_of_lt_div hlt⟩
  choose! r hr₀ hrlt using hex
  -- Those radii are bounded, because `∫⁻ ‖f‖ₑ ∂μ` is finite and the dimension is positive.
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ {x | t < maximalFunction μ f x}, r x ∈ Ioc 0 R := by
    refine ⟨max 1 ((∫⁻ x, ‖f x‖ₑ ∂μ) / (t * μ (ball (0 : E) 1))).toReal,
      fun x hx => ⟨hr₀ x hx, ?_⟩⟩
    have hlt : ENNReal.ofReal (r x ^ finrank ℝ E) * (t * μ (ball (0 : E) 1)) <
        ∫⁻ y, ‖f y‖ₑ ∂μ := by
      rw [mul_left_comm, ← Measure.addHaar_ball_of_pos μ x (hr₀ x hx)]
      exact (hrlt x hx).trans_le (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.lt_div_iff_mul_lt (.inl htc₀) (.inl htc_top),
      ENNReal.ofReal_lt_iff_lt_toReal (pow_nonneg (hr₀ x hx).le _)
        (ENNReal.div_ne_top hI htc₀)] at hlt
    by_contra! hcon
    have h₁ : (1 : ℝ) ≤ r x := le_trans (le_max_left _ _) hcon.le
    have h₂ : r x ≤ r x ^ finrank ℝ E := le_self_pow₀ h₁ Module.finrank_pos.ne'
    linarith [le_max_right (1 : ℝ) ((∫⁻ x, ‖f x‖ₑ ∂μ) / (t * μ (ball (0 : E) 1))).toReal]
  exact mul_measure_le_of_forall_exists_ball fun x hx => ⟨r x, hR x hx, (hrlt x hx).le⟩

/-- **The Hardy–Littlewood maximal inequality**, in quotient form. -/
theorem measure_lt_maximalFunction_le (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F)
    (ht : t ≠ 0) :
    μ {x | t < maximalFunction μ f x} ≤ 4 ^ finrank ℝ E * (∫⁻ x, ‖f x‖ₑ ∂μ) / t := by
  rcases eq_or_ne t ∞ with rfl | ht_top
  · -- the superlevel set at `∞` is empty
    simp
  refine (ENNReal.le_div_iff_mul_le (.inl ht) (.inl ht_top)).2 ?_
  rw [mul_comm]
  exact mul_measure_lt_maximalFunction_le μ f t

/-- The maximal function of an `L¹` function is finite almost everywhere: the maximal inequality
with `t → ∞`. -/
theorem ae_maximalFunction_lt_top (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F)
    (hf : ∫⁻ x, ‖f x‖ₑ ∂μ ≠ ∞) : ∀ᵐ x ∂μ, maximalFunction μ f x < ∞ := by
  have hC : 4 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hf
  have hsub : ∀ t : ℝ≥0∞, t ≠ ∞ →
      t * μ {x | maximalFunction μ f x = ∞} ≤ 4 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ := by
    refine fun t ht => le_trans (mul_le_mul_right (measure_mono fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact lt_of_lt_of_le (lt_top_iff_ne_top.2 ht) hx.ge) t)
      (mul_measure_lt_maximalFunction_le μ f t)
  have hm : μ {x | maximalFunction μ f x = ∞} = 0 := by
    by_contra hm'
    rcases eq_or_ne (μ {x | maximalFunction μ f x = ∞}) ∞ with hm_top | hm_top
    · exact hC (top_le_iff.1 (by simpa [hm_top] using hsub 1 ENNReal.one_ne_top))
    · have hle := hsub ((4 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ + 1) /
        μ {x | maximalFunction μ f x = ∞}) (ENNReal.div_ne_top (by simp [hC]) hm')
      rw [ENNReal.div_mul_cancel hm' hm_top] at hle
      exact absurd hle (not_le.2 (ENNReal.lt_add_right hC one_ne_zero))
  rw [ae_iff]
  simpa only [not_lt, top_le_iff] using hm

section StrongType

/-- The constant `(2 p 2 ^ (p - 1) / (p - 1)) 4 ^ n` of the strong type `(p, p)` maximal inequality
`TauCeti.lintegral_rpow_maximalFunction_le` in dimension `n`. -/
noncomputable def maximalFunctionConst (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 ^ n

theorem maximalFunctionConst_def (n : ℕ) (p : ℝ) :
    maximalFunctionConst n p = ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 ^ n := (rfl)

/-- The constant `TauCeti.maximalFunctionConst n p` is finite. -/
@[simp, aesop (rule_sets := [finiteness]) safe apply]
theorem maximalFunctionConst_ne_top (n : ℕ) (p : ℝ) : maximalFunctionConst n p ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)

/-- **The Hardy–Littlewood maximal inequality**, the strong-type `(p, p)` bound for `1 < p < ∞`,
as an inequality between the integrals `∫⁻ ‖·‖ₑ ^ p`:

`∫⁻ (M f) ^ p ∂μ ≤ (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 ^ n * ∫⁻ ‖f‖ₑ ^ p ∂μ`.

The constant degenerates as `p → 1`, as it must in positive dimension, where `M` is not bounded on
`L¹`. -/
theorem lintegral_rpow_maximalFunction_le (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F}
    (hf : AEMeasurable (fun x => ‖f x‖ₑ) μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, maximalFunction μ f x ^ p ∂μ ≤
      maximalFunctionConst (finrank ℝ E) p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [maximalFunctionConst_def, ← ENNReal.ofReal_mul_inv_two_rpow_div_mul_two_mul,
    ← maximalFunction_enorm μ f]
  simpa only [inv_inv, ENNReal.ofReal_ofNat, eNorm_eq_self] using
    lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup
      (T := fun g => maximalFunction μ g) (A := 4 ^ finrank ℝ E) (b := 1)
      (c := 2⁻¹) (d := 2⁻¹) hf
      (measurable_maximalFunction μ fun x => ‖f x‖ₑ).aemeasurable hp
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun g h hg _hh => .of_forall fun y => maximalFunction_add_le
        (by simpa only [eNorm_eq_self] using hg) y)
      (fun g _hg s => by
        simpa only [eNorm_eq_self] using mul_measure_lt_maximalFunction_le μ g s)
      (fun (g : E → ℝ≥0∞) (_hg : AEMeasurable g μ) =>
        .of_forall fun y : E => by simpa only [ENNReal.ofReal_one, one_mul] using
          maximalFunction_le_eLpNormEssSup μ g y)

/-- **The maximal inequality for `M_q f = (M (‖f‖ₑ ^ q)) ^ (1 / q)`.** For `0 < q < p < ∞`, the
strong type `(p / q, p / q)` bound applied to `‖f‖ₑ ^ q` bounds `M_q` on `Lᵖ`:

`‖M_q f‖_p ≤ C ^ (1 / p) ‖f‖_p`, where `C = TauCeti.maximalFunctionConst n (p / q)`.

The hypothesis `q < p.toReal` excludes `p = ∞`. -/
theorem eLpNorm_maximalFunction_rpow_rpow_inv_le [TopologicalSpace F] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → F} (hf : AEMeasurable (fun x => ‖f x‖ₑ) μ) {q : ℝ} {p : ℝ≥0∞}
    (hq : 0 < q) (hqp : q < p.toReal) :
    eLpNorm (fun x => maximalFunction μ (fun y => ‖f y‖ₑ ^ q) x ^ q⁻¹) p μ ≤
      maximalFunctionConst (finrank ℝ E) (p.toReal / q) ^ (1 / p.toReal) * eLpNorm f p μ := by
  have hp : 0 < p.toReal := hq.trans hqp
  have hp₀ : p ≠ 0 := fun h => by simp [h] at hp
  have hp_top : p ≠ ∞ := fun h => by simp [h] at hp
  -- `f` itself need not be a.e. strongly measurable; if it is not, its `Lᵖ` seminorm is `∞`.
  have hfle : (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) ≤ eLpNorm f p μ := by
    by_cases hfm : AEStronglyMeasurable f μ
    · exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top hfm).ge
    · simp [eLpNorm_of_not_aestronglyMeasurable hfm]
  have hM := lintegral_rpow_maximalFunction_le μ (f := fun y => ‖f y‖ₑ ^ q) (hf.pow_const q)
    ((one_lt_div hq).2 hqp)
  simp only [eNorm_eq_self, ← ENNReal.rpow_mul, mul_div_cancel₀ p.toReal hq.ne'] at hM
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top
    ((measurable_maximalFunction μ _).pow_const _).aestronglyMeasurable]
  simp only [eNorm_eq_self, ← ENNReal.rpow_mul, inv_mul_eq_div]
  calc (∫⁻ x, maximalFunction μ (fun y => ‖f y‖ₑ ^ q) x ^ (p.toReal / q) ∂μ) ^ (1 / p.toReal)
      ≤ (maximalFunctionConst (finrank ℝ E) (p.toReal / q) * ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^
          (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hM (by positivity)
    _ = maximalFunctionConst (finrank ℝ E) (p.toReal / q) ^ (1 / p.toReal) *
          (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ _ := by gcongr

/-- **The Hardy–Littlewood maximal inequality**, the strong-type `(p, p)` bound for `1 < p < ∞`,
in terms of representative-level `Lᵖ` seminorms.

Together with `TauCeti.maximalFunction_le_eLpNormEssSup` (the case `p = ∞`) and
`TauCeti.mul_measure_lt_maximalFunction_le` (the weak-type substitute at `p = 1`), this gives the
representative-level strong estimate for the maximal function. The resulting finiteness statement
is recorded by
`TauCeti.eLpNorm_maximalFunction_lt_top` below. -/
theorem eLpNorm_maximalFunction_le [TopologicalSpace F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → F} (hf : AEMeasurable (fun x => ‖f x‖ₑ) μ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (maximalFunction μ f) p μ ≤
      maximalFunctionConst (finrank ℝ E) p.toReal ^ (1 / p.toReal) * eLpNorm f p μ := by
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  simpa only [ENNReal.rpow_one, inv_one, div_one, maximalFunction_enorm] using
    eLpNorm_maximalFunction_rpow_rpow_inv_le μ hf one_pos hpr

/- The integration step below follows the corresponding helper of
https://github.com/TauCetiProject/TauCeti/pull/33788. -/
/-- Integrating a pointwise bound of `g²` by three maximal functions, the integration step of
Krylov's sharp function method. If `1 < q`, `2q < s` and
`g² ≤ α₁ M h₁ + α₂ M h₂ + α₃ (M h₃)^(1/q)` everywhere, then `∫ g^s` is at most a combination of
`∫ h₁^(s/2)` and `∫ h₂^(s/2)`, with the constant `maximalFunctionConst n (s / 2)`, and of
`∫ h₃^(s/(2q))`, with the constant `maximalFunctionConst n (s / (2q))`. -/
theorem lintegral_rpow_le_of_sq_le_maximalFunction (μ : Measure E) [μ.IsAddHaarMeasure]
    {g h₁ h₂ h₃ : E → ℝ≥0∞} (h₁m : AEMeasurable h₁ μ) (h₂m : AEMeasurable h₂ μ)
    (h₃m : AEMeasurable h₃ μ) {α₁ α₂ α₃ : ℝ≥0∞} {q s : ℝ} (hq : 1 < q) (hqs : 2 * q < s)
    (hg : ∀ x, g x ^ 2 ≤ α₁ * maximalFunction μ h₁ x + α₂ * maximalFunction μ h₂ x +
      α₃ * maximalFunction μ h₃ x ^ q⁻¹) :
    ∫⁻ x, g x ^ s ∂μ ≤ 2 ^ (s / 2 - 1) * (2 ^ (s / 2 - 1) *
        (α₁ ^ (s / 2) * (maximalFunctionConst (finrank ℝ E) (s / 2) * ∫⁻ x, h₁ x ^ (s / 2) ∂μ) +
          α₂ ^ (s / 2) * (maximalFunctionConst (finrank ℝ E) (s / 2) * ∫⁻ x, h₂ x ^ (s / 2) ∂μ)) +
        α₃ ^ (s / 2) *
          (maximalFunctionConst (finrank ℝ E) (s / 2 / q) * ∫⁻ x, h₃ x ^ (s / 2 / q) ∂μ)) := by
  set r := s / 2
  have hr : 1 < r := by simp only [r]; linarith
  have hrq : 1 < r / q := by rw [one_lt_div (by linarith)]; simp only [r]; linarith
  have hr0 : 0 ≤ r := by linarith
  set M₁ := maximalFunction μ h₁
  set M₂ := maximalFunction μ h₂
  set M₃ := maximalFunction μ h₃
  have hM₁ : Measurable M₁ := measurable_maximalFunction μ h₁
  have hM₂ : Measurable M₂ := measurable_maximalFunction μ h₂
  have hM₃ : Measurable M₃ := measurable_maximalFunction μ h₃
  -- The maximal inequality; the `‖·‖ₑ` of `ℝ≥0∞` is the identity.
  have hmax : ∀ {h : E → ℝ≥0∞}, AEMeasurable h μ → ∀ {e : ℝ}, 1 < e →
      ∫⁻ x, maximalFunction μ h x ^ e ∂μ ≤
        maximalFunctionConst (finrank ℝ E) e * ∫⁻ x, h x ^ e ∂μ := fun {h} hh {e} he => by
    simpa only [eNorm_eq_self] using lintegral_rpow_maximalFunction_le μ (f := h) hh he
  -- Pointwise: `g^s = (g²)^r ≤ 2^(r-1) (2^(r-1) ((α₁ M₁)^r + (α₂ M₂)^r) + (α₃ M₃^(1/q))^r)`.
  have hpt : ∀ x, g x ^ s ≤ 2 ^ (r - 1) * (2 ^ (r - 1) *
      (α₁ ^ r * M₁ x ^ r + α₂ ^ r * M₂ x ^ r) + α₃ ^ r * M₃ x ^ (r / q)) := fun x => by
    have hgs : g x ^ s = (g x ^ 2) ^ r := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1; simp only [r]; push_cast; ring
    rw [hgs]
    refine (ENNReal.rpow_le_rpow (hg x) hr0).trans ?_
    refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr.le).trans ?_
    gcongr
    · refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0, ENNReal.mul_rpow_of_nonneg _ _ hr0]
    · rw [ENNReal.mul_rpow_of_nonneg _ _ hr0, ← ENNReal.rpow_mul, inv_mul_eq_div]
  have m₁ : Measurable fun x => α₁ ^ r * M₁ x ^ r := (hM₁.pow_const r).const_mul _
  have m₂ : Measurable fun x => α₂ ^ r * M₂ x ^ r := (hM₂.pow_const r).const_mul _
  have m₃ : Measurable fun x => α₃ ^ r * M₃ x ^ (r / q) := (hM₃.pow_const _).const_mul _
  have m₁₂ : Measurable fun x => α₁ ^ r * M₁ x ^ r + α₂ ^ r * M₂ x ^ r := m₁.add m₂
  have m : Measurable fun x => 2 ^ (r - 1) * (α₁ ^ r * M₁ x ^ r + α₂ ^ r * M₂ x ^ r) +
      α₃ ^ r * M₃ x ^ (r / q) := (m₁₂.const_mul _).add m₃
  calc ∫⁻ x, g x ^ s ∂μ
      ≤ ∫⁻ x, 2 ^ (r - 1) * (2 ^ (r - 1) *
          (α₁ ^ r * M₁ x ^ r + α₂ ^ r * M₂ x ^ r) + α₃ ^ r * M₃ x ^ (r / q)) ∂μ :=
        lintegral_mono hpt
    _ = 2 ^ (r - 1) * (2 ^ (r - 1) * (α₁ ^ r * ∫⁻ x, M₁ x ^ r ∂μ +
          α₂ ^ r * ∫⁻ x, M₂ x ^ r ∂μ) + α₃ ^ r * ∫⁻ x, M₃ x ^ (r / q) ∂μ) := by
        rw [lintegral_const_mul _ m, lintegral_add_right _ m₃, lintegral_const_mul _ m₁₂,
          lintegral_add_right _ m₂, lintegral_const_mul _ (hM₁.pow_const r),
          lintegral_const_mul _ (hM₂.pow_const r), lintegral_const_mul _ (hM₃.pow_const _)]
    _ ≤ _ := by
        gcongr
        · exact hmax h₁m hr
        · exact hmax h₂m hr
        · exact hmax h₃m hrq

end StrongType

section Finiteness

variable [TopologicalSpace F] {p : ℝ≥0∞} {f : E → F}

/-- The maximal function of an `Lᵖ` function has finite `Lᵖ` seminorm when `1 < p ≤ ∞`. -/
theorem eLpNorm_maximalFunction_lt_top (μ : Measure E) [μ.IsAddHaarMeasure]
    (hf : AEMeasurable (fun x => ‖f x‖ₑ) μ) (hf_top : eLpNorm f p μ ≠ ∞)
    (hp : 1 < p) : eLpNorm (maximalFunction μ f) p μ < ∞ := by
  have hfm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_eLpNorm_ne_top hf_top
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top (measurable_maximalFunction μ f).aestronglyMeasurable]
    refine (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x => ?_)).trans_lt (by
        simpa only [eLpNorm_exponent_top hfm] using hf_top.lt_top)
    rw [eNorm_eq_self]
    exact maximalFunction_le_eLpNormEssSup μ f x
  · exact (eLpNorm_maximalFunction_le μ hf hp hp_top).trans_lt
      (ENNReal.mul_lt_top (by finiteness) hf_top.lt_top)

/-- The maximal function of a function with finite `Lᵖ` seminorm is finite almost everywhere
when `1 ≤ p`, including both endpoints. -/
theorem ae_maximalFunction_lt_top_of_eLpNorm_ne_top (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → F) (hf_top : eLpNorm f p μ ≠ ∞)
    (hp : 1 ≤ p) : ∀ᵐ x ∂μ, maximalFunction μ f x < ∞ := by
  have hfm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_eLpNorm_ne_top hf_top
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact .of_forall fun x => (maximalFunction_le_eLpNormEssSup μ f x).trans_lt
      (by simpa only [eLpNorm_exponent_top hfm] using hf_top.lt_top)
  rcases hp.eq_or_lt with rfl | hp
  · exact ae_maximalFunction_lt_top μ f (by
      simpa only [eLpNorm_one_eq_lintegral_eNorm hfm] using hf_top)
  · have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hpr : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
    let g : E → ℝ≥0∞ := fun x => if 1 < ‖f x‖ₑ then ‖f x‖ₑ else 0
    have hg_le (x : E) : g x ≤ ‖f x‖ₑ ^ p.toReal := by
      simp only [g]
      split_ifs with hx
      · exact ENNReal.le_rpow_self_of_one_le hx.le hpr.le
      · exact bot_le
    have hfp : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ < ∞ :=
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp₀ hp_top hfm).mp hf_top.lt_top
    have hg_int : ∫⁻ x, ‖g x‖ₑ ∂μ ≠ ∞ := by
      simpa only [eNorm_eq_self] using (lt_of_le_of_lt (lintegral_mono hg_le) hfp).ne
    have hfg (x : E) : ‖f x‖ₑ ≤ 1 + g x := by
      simp only [g]
      split_ifs with hx
      · exact le_add_left le_rfl
      · simpa only [add_zero] using le_of_not_gt hx
    have hM (x : E) : maximalFunction μ f x ≤ 1 + maximalFunction μ g x := by
      calc
        maximalFunction μ f x ≤
            maximalFunction μ ((fun _ : E => (1 : ℝ≥0∞)) + g) x :=
          maximalFunction_mono_ae (.of_forall fun y => by
            simpa only [Pi.add_apply, eNorm_eq_self] using hfg y)
        _ ≤ maximalFunction μ (fun _ : E => (1 : ℝ≥0∞)) x + maximalFunction μ g x :=
          maximalFunction_add_le aemeasurable_const x
        _ = 1 + maximalFunction μ g x := by
          rw [maximalFunction_const]
          simp only [eNorm_eq_self]
    exact (ae_maximalFunction_lt_top μ g hg_int).mono fun x hx =>
      (hM x).trans_lt (ENNReal.add_lt_top.2 ⟨by finiteness, hx⟩)

end Finiteness

omit [BorelSpace E] in
/-- If the maximal function of `f` vanishes at a single point, then `f` vanishes almost everywhere:
every ball around that point has average `0`. -/
theorem ae_enorm_eq_zero_of_maximalFunction_eq_zero {f : E → F}
    (hf : AEMeasurable (fun x => ‖f x‖ₑ) μ) {x₀ : E} (hx₀ : maximalFunction μ f x₀ = 0) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ = 0 := by
  rw [← Measure.restrict_univ (μ := μ), ← iUnion_ball_nat_succ x₀, ae_restrict_iUnion_iff]
  intro n
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hav : ⨍⁻ y in ball x₀ (n + 1), ‖f y‖ₑ ∂μ = 0 :=
    le_antisymm (hx₀ ▸ setLAverage_le_maximalFunction μ f x₀ hn) bot_le
  rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at hav
  exact (lintegral_eq_zero_iff' hf.restrict).1 (hav.resolve_right measure_ball_lt_top.ne)

section Weighted

/-- The `w`-mass of the closed ball `closedBall x (4 * r)` is at most `5 ^ n` times the measure of
`ball x r` times the maximal function of `w` at any point `y` of `ball x r`: the enlarged ball lies
in `ball y (5 * r)`, on which the average of `w` is at most `M w y`. -/
private theorem setLIntegral_closedBall_four_mul_le (w : E → ℝ≥0∞) {x y : E} {r : ℝ}
    (hr : 0 < r) (hy : y ∈ ball x r) :
    ∫⁻ z in closedBall x (4 * r), w z ∂μ ≤
      5 ^ finrank ℝ E * μ (ball x r) * maximalFunction μ w y := by
  have h5 : 0 < 5 * r := by positivity
  have hsub : closedBall x (4 * r) ⊆ ball y (5 * r) := fun z hz => by
    rw [mem_closedBall] at hz
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle z x y, dist_comm x y]
  have hμ : μ (ball y (5 * r)) = 5 ^ finrank ℝ E * μ (ball x r) := by
    rw [Measure.addHaar_ball_of_pos μ y h5, Measure.addHaar_ball_of_pos μ x hr, mul_pow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      mul_assoc]
  calc ∫⁻ z in closedBall x (4 * r), w z ∂μ ≤ ∫⁻ z in ball y (5 * r), w z ∂μ :=
        lintegral_mono_set hsub
    _ = μ (ball y (5 * r)) * ⨍⁻ z in ball y (5 * r), w z ∂μ :=
        (measure_mul_setLAverage _ measure_ball_lt_top.ne).symm
    _ ≤ μ (ball y (5 * r)) * maximalFunction μ w y := by
        gcongr
        simpa only [eNorm_eq_self] using setLAverage_le_maximalFunction μ w y h5
    _ = 5 ^ finrank ℝ E * μ (ball x r) * maximalFunction μ w y := by rw [hμ]

/-- **The weighted maximal inequality of Fefferman and Stein**, weak type `(1, 1)`: for every weight
`w`, the `w`-mass of the set where the maximal function of `f` exceeds `t`, multiplied by `t`, is at
most `5 ^ n` times the integral of `‖f‖` against the maximal function of `w`:

`t * ∫⁻ x in {x | t < M f x}, w x ∂μ ≤ 5 ^ n * ∫⁻ x, ‖f x‖ₑ * M w x ∂μ`.

No hypothesis is needed on `f` or on `w`. -/
theorem mul_setLIntegral_lt_maximalFunction_le (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F)
    (w : E → ℝ≥0∞) (t : ℝ≥0∞) :
    t * ∫⁻ x in {x | t < maximalFunction μ f x}, w x ∂μ ≤
      5 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ * maximalFunction μ w x ∂μ := by
  -- The superlevel set is the increasing union of the sets `S N` of centres of balls of radius at
  -- most `N` whose average of `‖f‖ₑ` exceeds `t`; the Vitali covering estimate applies to each.
  let S : ℕ → Set E := fun N =>
    {x | ∃ r ∈ Ioc 0 (N : ℝ), t * μ (ball x r) < ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ}
  have hS : {x | t < maximalFunction μ f x} = ⋃ N, S N := by
    ext x
    simp only [S, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨r, hr, hlt⟩ := lt_maximalFunction_iff.mp hx
      obtain ⟨N, hN⟩ := exists_nat_ge r
      rw [setLAverage_eq] at hlt
      exact ⟨N, r, ⟨hr, hN⟩, ENNReal.mul_lt_of_lt_div hlt⟩
    · rintro ⟨N, r, hr, hlt⟩
      refine lt_maximalFunction_iff.mpr ⟨r, hr.1, ?_⟩
      rw [setLAverage_eq]
      exact (ENNReal.lt_div_iff_mul_lt (.inl (measure_ball_pos μ x hr.1).ne')
        (.inl measure_ball_lt_top.ne)).2 hlt
  have hmono : Monotone S := fun N N' h x ⟨r, hr, hlt⟩ =>
    ⟨r, ⟨hr.1, hr.2.trans (by exact_mod_cast h)⟩, hlt⟩
  rw [← withDensity_apply' w, hS, hmono.measure_iUnion, ENNReal.mul_iSup,
    ← lintegral_const_mul' _ _ (by simp)]
  refine iSup_le fun N => mul_measure_le_lintegral_of_forall_exists_ball fun x ⟨r, hr, hlt⟩ =>
    ⟨r, hr, ?_⟩
  -- Multiply by `μ (ball x r)`, bound `t * μ (ball x r)` by `∫⁻ ‖f‖ₑ` and the `w`-mass of the
  -- enlarged ball pointwise on `ball x r`, then cancel `μ (ball x r)`.
  have hB0 : μ (ball x r) ≠ 0 := (measure_ball_pos μ x hr.1).ne'
  have hBtop : μ (ball x r) ≠ ∞ := measure_ball_lt_top.ne
  rw [withDensity_apply' w, ← ENNReal.mul_le_mul_iff_left hB0 hBtop]
  calc t * (∫⁻ z in closedBall x (4 * r), w z ∂μ) * μ (ball x r)
      = t * μ (ball x r) * ∫⁻ z in closedBall x (4 * r), w z ∂μ := by ring
    _ ≤ (∫⁻ y in ball x r, ‖f y‖ₑ ∂μ) * ∫⁻ z in closedBall x (4 * r), w z ∂μ := by
        gcongr
    _ ≤ ∫⁻ y in ball x r, ‖f y‖ₑ * ∫⁻ z in closedBall x (4 * r), w z ∂μ ∂μ :=
        lintegral_mul_const_le _ _
    _ ≤ ∫⁻ y in ball x r, μ (ball x r) *
          (5 ^ finrank ℝ E * (‖f y‖ₑ * maximalFunction μ w y)) ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
        calc ‖f y‖ₑ * ∫⁻ z in closedBall x (4 * r), w z ∂μ
            ≤ ‖f y‖ₑ * (5 ^ finrank ℝ E * μ (ball x r) * maximalFunction μ w y) := by
              gcongr
              exact setLIntegral_closedBall_four_mul_le w hr.1 hy
          _ = μ (ball x r) * (5 ^ finrank ℝ E * (‖f y‖ₑ * maximalFunction μ w y)) := by ring
    _ = (∫⁻ y in ball x r, 5 ^ finrank ℝ E * (‖f y‖ₑ * maximalFunction μ w y) ∂μ) *
          μ (ball x r) := by
        rw [lintegral_const_mul' _ _ hBtop, mul_comm]

/-- **The weighted maximal inequality of Fefferman and Stein**, strong type `(p, p)` for
`1 < p < ∞`: for every weight `w`,

`∫⁻ (M f) ^ p * w ∂μ ≤ (2 * p * 2 ^ (p - 1) / (p - 1)) * 5 ^ n * ∫⁻ ‖f‖ₑ ^ p * M w ∂μ`.

With `w = 1` this recovers the unweighted bound `TauCeti.lintegral_rpow_maximalFunction_le`, with
`5 ^ n` in place of `4 ^ n`. Applied to `w = g ^ (q - 1)` it controls the pairing of `(M f) ^ p`
with an `Lᵠ'` function, which is how `TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le` reaches
the vector-valued maximal inequality. -/
theorem lintegral_rpow_maximalFunction_mul_le (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F}
    (hf : AEMeasurable (fun x => ‖f x‖ₑ) μ) {w : E → ℝ≥0∞} (hw : AEMeasurable w μ) {p : ℝ}
    (hp : 1 < p) :
    ∫⁻ x, maximalFunction μ f x ^ p * w x ∂μ ≤
      ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * 5 ^ finrank ℝ E *
        ∫⁻ x, ‖f x‖ₑ ^ p * maximalFunction μ w x ∂μ := by
  by_cases hpos : ∃ x₀, maximalFunction μ w x₀ = 0
  · -- If `M w` vanishes somewhere, then `w = 0` almost everywhere and the left side vanishes.
    obtain ⟨x₀, hx₀⟩ := hpos
    refine le_of_eq_of_le ?_ zero_le
    rw [← lintegral_zero]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_enorm_eq_zero_of_maximalFunction_eq_zero (f := w) hw hx₀] with x hx
    rw [eNorm_eq_self] at hx
    simp [hx]
  simp only [not_exists] at hpos
  -- Otherwise `μ` and `μ.withDensity (M w)` have the same null sets, so the `L^∞` endpoint is the
  -- unweighted one, and Marcinkiewicz interpolation runs from `μ.withDensity (M w)` to
  -- `μ.withDensity w`.
  have hMw : Measurable (maximalFunction μ w) := measurable_maximalFunction μ w
  have hac : μ ≪ μ.withDensity (maximalFunction μ w) := fun s hs => by
    rw [withDensity_apply_eq_zero' hMw.aemeasurable] at hs
    simpa [hpos] using hs
  have hac' := withDensity_absolutelyContinuous μ (maximalFunction μ w)
  have hT := lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup
    (μ := μ.withDensity (maximalFunction μ w)) (ν := μ.withDensity w)
    (T := fun g => maximalFunction μ g) (A := 5 ^ finrank ℝ E) (b := 1) (c := 2⁻¹) (d := 2⁻¹)
    (v := fun x => ‖f x‖ₑ) (hf.mono_ac hac') (measurable_maximalFunction μ _).aemeasurable hp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun g h hg _hh => .of_forall fun y => maximalFunction_add_le
      (by simpa only [eNorm_eq_self] using hg.mono_ac hac) y)
    (fun g hg s => by
      rw [withDensity_apply' w, lintegral_withDensity_eq_lintegral_mul₀ hMw.aemeasurable
        (hg.mono_ac hac).eNorm]
      simpa only [Pi.mul_apply, mul_comm (maximalFunction μ w _)] using
        mul_setLIntegral_lt_maximalFunction_le μ g w s)
    (fun g _hg => .of_forall fun y => by
      simpa only [ENNReal.ofReal_one, one_mul] using
        (maximalFunction_le_eLpNormEssSup μ g y).trans (eLpNormEssSup_mono_measure g hac))
  simp only [eNorm_eq_self, maximalFunction_enorm] at hT
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw
      ((measurable_maximalFunction μ f).pow_const p).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hMw.aemeasurable (hf.pow_const p)] at hT
  simpa only [inv_inv, ENNReal.ofReal_ofNat, eNorm_eq_self, maximalFunction_enorm,
    ENNReal.ofReal_mul_inv_two_rpow_div_mul_two_mul, Pi.mul_apply, mul_comm (w _),
    mul_comm (maximalFunction μ w _)] using hT

end Weighted

section VectorValued

variable {ι : Type*} [Countable ι]

/-- **The vector-valued maximal inequality** for `1 < p < ∞` on the diagonal: the `ℓᵖ`-valued
maximal function is bounded on `Lᵖ(ℓᵖ)`, with the constant of the scalar inequality
`TauCeti.lintegral_rpow_maximalFunction_le`:

`∫⁻ ∑' i, (M fᵢ) ^ p ∂μ ≤ (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 ^ n * ∫⁻ ∑' i, ‖fᵢ‖ₑ ^ p ∂μ`. -/
theorem lintegral_tsum_maximalFunction_rpow_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : ι → E → F} (hf : ∀ i, AEMeasurable (fun x => ‖f i x‖ₑ) μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, ∑' i, maximalFunction μ (f i) x ^ p ∂μ ≤
      maximalFunctionConst (finrank ℝ E) p * ∫⁻ x, ∑' i, ‖f i x‖ₑ ^ p ∂μ := by
  rw [lintegral_tsum fun i => ((measurable_maximalFunction μ (f i)).pow_const p).aemeasurable,
    lintegral_tsum fun i => (hf i).pow_const p, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i => lintegral_rpow_maximalFunction_le μ (hf i) hp

/-- The core of the vector-valued maximal inequality: for conjugate exponents `q` and `s` and a
measurable `φ ≤ ∑' i, (M fᵢ) ^ r` with `∫⁻ φ ^ q` finite, `∫⁻ φ ^ q` is bounded by a constant
multiple of `∫⁻ (∑' i, ‖fᵢ‖ₑ ^ r) ^ q`. -/
private theorem lintegral_rpow_le_of_le_tsum_maximalFunction_rpow {f : ι → E → F}
    (hf : ∀ i, AEMeasurable (fun x => ‖f i x‖ₑ) μ) {r q s : ℝ} (hr : 1 < r)
    (hqs : q.HolderConjugate s) {φ : E → ℝ≥0∞} (hφ : Measurable φ)
    (hφF : ∀ x, φ x ≤ ∑' i, maximalFunction μ (f i) x ^ r) (hfin : ∫⁻ x, φ x ^ q ∂μ ≠ ∞) :
    ∫⁻ x, φ x ^ q ∂μ ≤
      (ENNReal.ofReal (2 * r * 2 ^ (r - 1) / (r - 1)) * 5 ^ finrank ℝ E *
        (ENNReal.ofReal (2 * s * 2 ^ (s - 1) / (s - 1)) * 4 ^ finrank ℝ E) ^ (1 / s)) ^ q *
        ∫⁻ x, (∑' i, ‖f i x‖ₑ ^ r) ^ q ∂μ := by
  set cw := ENNReal.ofReal (2 * r * 2 ^ (r - 1) / (r - 1)) * 5 ^ finrank ℝ E
  set cM := ENNReal.ofReal (2 * s * 2 ^ (s - 1) / (s - 1)) * 4 ^ finrank ℝ E
  set G : E → ℝ≥0∞ := fun x => ∑' i, ‖f i x‖ₑ ^ r with hG_def
  set ψ : E → ℝ≥0∞ := fun x => φ x ^ (q - 1) with hψ_def
  have hq1 : 1 < q := hqs.lt
  have hψ : Measurable ψ := hφ.pow_const _
  have hMψ := measurable_maximalFunction μ ψ
  -- Test `φ ^ q ≤ (∑' i, (M fᵢ) ^ r) * ψ` against the weighted inequality with the weight `ψ`.
  have h1 : ∫⁻ x, φ x ^ q ∂μ ≤ cw * ∫⁻ x, G x * maximalFunction μ ψ x ∂μ := by
    calc ∫⁻ x, φ x ^ q ∂μ
        ≤ ∫⁻ x, ∑' i, maximalFunction μ (f i) x ^ r * ψ x ∂μ := lintegral_mono fun x => by
          calc φ x ^ q = φ x ^ ((1 : ℝ) + (q - 1)) := by ring_nf
            _ = φ x * ψ x := by
                rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]
            _ ≤ ∑' i, maximalFunction μ (f i) x ^ r * ψ x := by
                rw [ENNReal.tsum_mul_right]
                gcongr
                exact hφF x
      _ = ∑' i, ∫⁻ x, maximalFunction μ (f i) x ^ r * ψ x ∂μ :=
          lintegral_tsum fun i =>
            (((measurable_maximalFunction μ (f i)).pow_const r).mul hψ).aemeasurable
      _ ≤ ∑' i, cw * ∫⁻ x, ‖f i x‖ₑ ^ r * maximalFunction μ ψ x ∂μ :=
          tsum_le_tsum fun i => lintegral_rpow_maximalFunction_mul_le μ (hf i) hψ.aemeasurable hr
      _ = cw * ∫⁻ x, G x * maximalFunction μ ψ x ∂μ := by
          rw [ENNReal.tsum_mul_left, ← lintegral_tsum (f := fun i x => ‖f i x‖ₑ ^ r *
            maximalFunction μ ψ x) fun i => ((hf i).pow_const r).mul hMψ.aemeasurable]
          simp_rw [hG_def, ENNReal.tsum_mul_right]
  -- The scalar maximal inequality in `Lˢ`, with `ψ ^ s = φ ^ q`.
  have h2 : ∫⁻ x, maximalFunction μ ψ x ^ s ∂μ ≤ cM * ∫⁻ x, φ x ^ q ∂μ := by
    have := lintegral_rpow_maximalFunction_le μ (f := ψ)
      (by simpa only [eNorm_eq_self] using hψ.aemeasurable) hqs.symm.lt
    simpa only [hψ_def, eNorm_eq_self, ← ENNReal.rpow_mul, hqs.sub_one_mul_conj,
      maximalFunctionConst_def] using this
  -- Hölder's inequality, then cancel the finite factor `(∫⁻ φ ^ q) ^ (1 / s)`.
  have hs0 : 0 ≤ 1 / s := hqs.symm.one_div_pos.le
  have h3 : ∫⁻ x, φ x ^ q ∂μ ≤ cw * cM ^ (1 / s) * (∫⁻ x, G x ^ q ∂μ) ^ (1 / q) *
      (∫⁻ x, φ x ^ q ∂μ) ^ (1 / s) := by
    calc ∫⁻ x, φ x ^ q ∂μ
        ≤ cw * ((∫⁻ x, G x ^ q ∂μ) ^ (1 / q) * (cM * ∫⁻ x, φ x ^ q ∂μ) ^ (1 / s)) := by
          refine h1.trans ?_
          gcongr
          exact (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hqs (AEMeasurable.tsum fun i =>
            (hf i).pow_const r) hMψ.aemeasurable).trans (by gcongr)
      _ = cw * cM ^ (1 / s) * (∫⁻ x, G x ^ q ∂μ) ^ (1 / q) * (∫⁻ x, φ x ^ q ∂μ) ^ (1 / s) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0]
          ring
  have h4 := ENNReal.rpow_one_sub_le_of_le_mul_rpow
    (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hqs.symm.lt) hfin h3
  rw [one_div s, hqs.symm.one_sub_inv, ← one_div, ← one_div] at h4
  calc ∫⁻ x, φ x ^ q ∂μ = ((∫⁻ x, φ x ^ q ∂μ) ^ (1 / q)) ^ q := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hqs.pos.ne', ENNReal.rpow_one]
    _ ≤ (cw * cM ^ (1 / s) * (∫⁻ x, G x ^ q ∂μ) ^ (1 / q)) ^ q :=
        ENNReal.rpow_le_rpow h4 hqs.pos.le
    _ = (cw * cM ^ (1 / s)) ^ q * ∫⁻ x, G x ^ q ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqs.pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hqs.pos.ne', ENNReal.rpow_one]

/-- **The vector-valued maximal inequality of Fefferman and Stein** for `1 < r < p < ∞`: the
`ℓʳ`-valued maximal function is bounded on `Lᵖ(ℓʳ)`,

`∫⁻ (∑' i, (M fᵢ) ^ r) ^ (p / r) ∂μ ≤ C * ∫⁻ (∑' i, ‖fᵢ‖ₑ ^ r) ^ (p / r) ∂μ`,

with `C = (c(r) * 5 ^ n * (c(s) * 4 ^ n) ^ (1 / s)) ^ (p / r)`, where
`c(t) = 2 t 2 ^ (t - 1) / (t - 1)`, `n` is the dimension and `s = p / (p - r)` is the exponent
conjugate to `p / r`; it depends only on `n`, `r` and `p`. The family is indexed by any countable
type, so this covers sequences. For `r = 2` this is the square-function form
`‖(∑' i, (M fᵢ) ^ 2) ^ (1 / 2)‖_p ≤ C' ‖(∑' i, ‖fᵢ‖ ^ 2) ^ (1 / 2)‖_p` for `2 < p < ∞`; the diagonal
case `p = r` is `TauCeti.lintegral_tsum_maximalFunction_rpow_le`. -/
theorem lintegral_rpow_tsum_maximalFunction_rpow_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : ι → E → F} (hf : ∀ i, AEMeasurable (fun x => ‖f i x‖ₑ) μ) {r p : ℝ} (hr : 1 < r)
    (hrp : r < p) :
    ∫⁻ x, (∑' i, maximalFunction μ (f i) x ^ r) ^ (p / r) ∂μ ≤
      (ENNReal.ofReal (2 * r * 2 ^ (r - 1) / (r - 1)) * 5 ^ finrank ℝ E *
        (ENNReal.ofReal (2 * (p / (p - r)) * 2 ^ (p / (p - r) - 1) / (p / (p - r) - 1)) *
          4 ^ finrank ℝ E) ^ ((p - r) / p)) ^ (p / r) *
        ∫⁻ x, (∑' i, ‖f i x‖ₑ ^ r) ^ (p / r) ∂μ := by
  have hr0 : 0 < r := by linarith
  -- `p / r` and `p / (p - r)` are conjugate exponents.
  have hqs : (p / r).HolderConjugate (p / (p - r)) := by
    rw [Real.holderConjugate_iff_eq_conjExponent ((one_lt_div hr0).2 hrp)]
    field_simp
  rw [← one_div_div p (p - r)]
  exact lintegral_rpow_le_of_forall_le hqs.pos
    fun φ hφ hφF hfin => lintegral_rpow_le_of_le_tsum_maximalFunction_rpow hf hr hqs hφ hφF hfin

end VectorValued

end Haar

end TauCeti

end
end


/- Source TauCeti.MeasureTheory.Measure.Haar.Unique, input SHA256 49855fb9f530be972335af21d80b693caee5df2c1ee37c5a8519576fb2a1b7be -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-!
# Consequences of the uniqueness of Haar measure

A continuous group isomorphism into a second-countable locally compact group is nonsingular for
any Haar measures chosen on its source and target. Thus null sets can be transported between the
groups independently of the normalizations of their measures. Both multiplicative and additive
versions are provided.

This uses `MeasureTheory.Measure.absolutelyContinuous_isHaarMeasure` for the pushforward,
which is again a Haar measure.

A finite Haar measure lives on a compact group, where every finite left-invariant measure is a
multiple of it (`MeasureTheory.Measure.isMulInvariant_eq_smul_of_compactSpace`). Hence it is
determined by its total mass among left-invariant measures, and it is also right-invariant and
inversion-invariant.

## Main results

* `ContinuousMulEquiv.quasiMeasurePreserving_haar`: a continuous group isomorphism
  is quasi measure preserving for Haar measures on its source and target.
* `ContinuousAddEquiv.quasiMeasurePreserving_addHaar`: the additive version.
* `MeasureTheory.Measure.haar_apply_le_haar_apply_iff`: two Haar measures on a second-countable
  locally compact group compare sets the same way, since they differ by a positive finite factor.
  The additive version is `MeasureTheory.Measure.addHaar_apply_le_addHaar_apply_iff`.
* `MeasureTheory.Measure.isMulLeftInvariant_eq_of_measure_univ_eq`: a left-invariant measure
  with the same total mass as a finite Haar measure coincides with it.
* `MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure` and
  `MeasureTheory.Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure`: a finite Haar
  measure is right-invariant and inversion-invariant.

All three have additive versions.
-/

section

open _root_.MeasureTheory _root_.MeasureTheory.Measure

/-- A continuous group isomorphism into a second-countable locally compact group is nonsingular
for any Haar measures on its source and target. -/
@[to_additive
/-- A continuous additive equivalence into a second-countable locally compact group is nonsingular
for any additive Haar measures on its source and target. -/]
theorem ContinuousMulEquiv.quasiMeasurePreserving_haar {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H)
    [IsHaarMeasure μ] [IsHaarMeasure ν] : QuasiMeasurePreserving e μ ν :=
  ⟨e.continuous.measurable.aemeasurable, absolutelyContinuous_isHaarMeasure (μ.map e) ν⟩

namespace MeasureTheory.Measure

section FiniteHaar

open Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A left-invariant measure with the same total mass as a finite Haar measure on a locally
compact group coincides with it. -/
@[to_additive /-- A left-invariant measure with the same total mass as a finite additive Haar
measure on a locally compact additive group coincides with it. -/]
theorem isMulLeftInvariant_eq_of_measure_univ_eq (μ' μ : Measure G)
    [μ'.IsMulLeftInvariant] [μ.IsHaarMeasure] [IsFiniteMeasure μ] (h : μ' univ = μ univ) :
    μ' = μ := by
  have : CompactSpace G := by
    by_contra H
    rw [not_compactSpace_iff] at H
    exact measure_ne_top μ univ (measure_univ_of_isMulLeftInvariant μ)
  have : IsFiniteMeasure μ' := ⟨h ▸ measure_lt_top μ univ⟩
  obtain ⟨c, rfl⟩ : ∃ c : NNReal, μ' = c • μ :=
    ⟨_, isMulInvariant_eq_smul_of_compactSpace μ' μ⟩
  have hc : (c : ENNReal) * μ univ = 1 * μ univ := by simpa using h
  rw [ENNReal.mul_left_inj (NeZero.ne _) (measure_ne_top _ _), ENNReal.coe_eq_one] at hc
  rw [hc, one_smul]

/-- Every finite Haar measure on a locally compact group is right-invariant. -/
@[to_additive /-- Every finite additive Haar measure on a locally compact additive group is
right-invariant. -/]
theorem isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (μ : Measure G)
    [μ.IsHaarMeasure] [IsFiniteMeasure μ] : μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have : (map (· * g) μ).IsHaarMeasure := isHaarMeasure_map_mul_right μ g
    refine isMulLeftInvariant_eq_of_measure_univ_eq _ _ ?_
    rw [map_apply (measurable_mul_const g) .univ, preimage_univ]

/-- Every finite Haar measure on a locally compact group is invariant under inversion. -/
@[to_additive /-- Every finite additive Haar measure on a locally compact additive group is
invariant under negation. -/]
theorem isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (μ : Measure G)
    [μ.IsHaarMeasure] [IsFiniteMeasure μ] : μ.IsInvInvariant := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  exact ⟨isMulLeftInvariant_eq_of_measure_univ_eq _ _ <| by simp [inv_apply]⟩

end FiniteHaar

/-- Two Haar measures on a second-countable locally compact group are positive finite multiples
of each other, so they compare sets the same way. -/
@[to_additive /-- Two additive Haar measures on a second-countable locally compact group are
positive finite multiples of each other, so they compare sets the same way. -/]
theorem haar_apply_le_haar_apply_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ ν : Measure G) [IsHaarMeasure μ] [IsHaarMeasure ν]
    {s t : Set G} : μ s ≤ μ t ↔ ν s ≤ ν t := by
  rw [isMulLeftInvariant_eq_smul μ ν]
  simp [ENNReal.mul_le_mul_iff_right, (haarScalarFactor_pos_of_isHaarMeasure μ ν).ne']

end MeasureTheory.Measure

end

end


/- Source TauCeti.MeasureTheory.Measure.OpenPos, input SHA256 a160c5ac6c6225559685c2a45ee5cb69d9a35f292164f1ccfaf8e509d56d2ad9 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-!
# Consequences of positivity on open sets

Mathlib's `Metric.measure_ball_pos` says that a measure positive on nonempty open sets gives
positive measure to every ball of positive radius. In a proper space, where balls are bounded and
so have finite measure under a measure finite on compact sets, the same holds for the real-valued
measure `μ.real`, and likewise for closed balls. For a locally finite measure, closed balls of
small positive radius around a point have positive finite measure, so proportions of sets in
shrinking balls are well behaved. Since a property holding almost everywhere holds on a dense
set, an almost everywhere inequality between continuous functions holds everywhere.

An almost-everywhere inclusion of an open set in another set implies inclusion in its closure.
In particular, two almost-everywhere equal open sets have the same closure. Taking interiors
then shows that regular open sets are determined by their almost-everywhere classes. Likewise a
continuous function on the closure of an open set is determined by its values almost everywhere on
the set.

On a discrete space, such a measure charges every point, so the only null set is empty and
almost everywhere means everywhere.

## Main results

* `IsOpen.subset_closure_of_ae_le`: an open set lies in the closure of any set containing it a.e.
* `IsOpen.closure_eq_of_ae_eq`: a.e. equal open sets have equal closures.
* `IsOpen.ext_closure_of_ae_eq`: a continuous function on the closure of an open set is determined
  by its values at almost every point of the set.
* `TauCeti.eq_of_ae_eq_of_interior_closure_eq`: a.e. equal regular open sets are equal.
* `Metric.measureReal_ball_pos`: a ball of positive radius has positive real measure.
* `Metric.measureReal_closedBall_pos`: a closed ball of positive radius has positive real
  measure.
* `Metric.eventually_measure_closedBall_ne_zero_ne_top`: closed balls of small positive radius
  have positive finite measure.
* `MeasureTheory.Measure.restrict_closedBall_ne_zero_of_mul_le`: a closed ball of positive radius
  in which a set has positive density charges the restriction of the measure to that set.
* `Continuous.ae_le_iff_le`: continuous functions satisfy `f ≤ᵐ[μ] g` if and only if `f ≤ g`.
* `ContinuousOn.le_of_ae_le`: an almost everywhere inequality on an open set `U` between functions
  continuous on `U` holds at every point of `U`.
* `MeasureTheory.ae_eq_top_of_discreteTopology`: on a discrete space, for a measure positive on
  open sets, almost everywhere means everywhere.
-/

section

open _root_.MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsOpen

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  [μ.IsOpenPosMeasure] {s t : Set X}

/-- An open set contained almost everywhere in another set is contained in its closure.
No measurability assumption on either set is needed. -/
theorem subset_closure_of_ae_le (hs : IsOpen s) (hst : s ≤ᵐ[μ] t) : s ⊆ closure t :=
  ((Measure.dense_of_ae hst).open_subset_closure_inter hs).trans <|
    closure_mono fun _ hx => hx.2 hx.1

/-- Almost-everywhere equal open sets have the same closure for a measure positive on nonempty
open sets. The open sets themselves need not be equal. -/
theorem closure_eq_of_ae_eq (hs : IsOpen s) (ht : IsOpen t) (hst : s =ᵐ[μ] t) :
    closure s = closure t :=
  Subset.antisymm
    (closure_minimal (hs.subset_closure_of_ae_le (hst.mono fun _ h ↦ h.1)) isClosed_closure)
    (closure_minimal (ht.subset_closure_of_ae_le (hst.mono fun _ h ↦ h.2)) isClosed_closure)

/-- A continuous function on the closure of an open set `U` is determined by its values at almost
every point of `U`, for a measure which charges every nonempty open set. -/
theorem ext_closure_of_ae_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U : Set X}
    (hU : IsOpen U) {f g : closure U → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ x ∂μ, ∀ hx : x ∈ U, f ⟨x, subset_closure hx⟩ = g ⟨x, subset_closure hx⟩) :
    f = g := by
  by_contra hne
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
  obtain ⟨V, hV, hVS⟩ := isOpen_induced_iff.1 (isOpen_ne_fun hf hg)
  have hyV : (y : X) ∈ V := by
    have : y ∈ (Subtype.val ⁻¹' V : Set (closure U)) := hVS ▸ hy
    exact this
  have hne' : (V ∩ U).Nonempty := mem_closure_iff.1 y.2 V hV hyV
  have hpos : 0 < μ (V ∩ U) := (hV.inter hU).measure_pos μ hne'
  have hnull : μ (V ∩ U) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 h)
    simp only [not_forall]
    refine ⟨hx.2, ?_⟩
    have : (⟨x, subset_closure hx.2⟩ : closure U) ∈ (Subtype.val ⁻¹' V : Set (closure U)) := hx.1
    rw [hVS] at this
    exact this
  exact hpos.ne' hnull

end IsOpen

namespace TauCeti

/-- Regular open sets are determined by their almost-everywhere classes for a measure positive
on nonempty open sets. Regular openness is expressed by `interior (closure s) = s`; ordinary
openness alone does not suffice. -/
theorem eq_of_ae_eq_of_interior_closure_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {s t : Set X}
    (hs : interior (closure s) = s) (ht : interior (closure t) = t) (hst : s =ᵐ[μ] t) :
    s = t := by
  have hsopen : IsOpen s := hs ▸ isOpen_interior
  rw [← hs, ← ht, hsopen.closure_eq_of_ae_eq (ht ▸ isOpen_interior) hst]

/-- In a proper space, a measure that is positive on nonempty open sets and finite on compact sets
gives every ball of positive radius positive real measure. -/
theorem _root_.Metric.measureReal_ball_pos {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (x : X) {r : ℝ} (hr : 0 < r) : 0 < μ.real (Metric.ball x r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne

/-- In a proper space, a measure that is positive on nonempty open sets and finite on compact sets
gives every closed ball of positive radius positive real measure. -/
theorem _root_.Metric.measureReal_closedBall_pos {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (x : X) {r : ℝ} (hr : 0 < r) : 0 < μ.real (Metric.closedBall x r) :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos μ x hr).ne' measure_closedBall_lt_top.ne

/-- For a locally finite measure that is positive on nonempty open sets, closed balls of small
positive radius around a point have positive finite measure. -/
theorem _root_.Metric.eventually_measure_closedBall_ne_zero_ne_top {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (x : X) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.closedBall x r) ≠ 0 ∧ μ (Metric.closedBall x r) ≠ ∞ := by
  obtain ⟨U, hU, hUμ⟩ := μ.finiteAt_nhds x
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  exact ⟨(Metric.measure_closedBall_pos μ x hr.1).ne',
    ((measure_mono ((Metric.closedBall_subset_ball hr.2).trans hεU)).trans_lt hUμ).ne⟩

/-- A closed ball in which a set `s` has density at least `c > 0`, in the sense that
`c μ(closedBall y ε) ≤ μ(closedBall y ε ∩ s)`, charges `μ.restrict s`. -/
theorem _root_.MeasureTheory.Measure.restrict_closedBall_ne_zero_of_mul_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {s : Set X} {c : NNReal} {y : X} {ε : ℝ} (hc : 0 < c)
    (hε : 0 < ε) (hd : (c : ENNReal) * μ (Metric.closedBall y ε) ≤ μ (Metric.closedBall y ε ∩ s)) :
    μ.restrict s (Metric.closedBall y ε) ≠ 0 := by
  rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
  exact ((ENNReal.mul_pos (by exact_mod_cast hc.ne')
    (Metric.measure_closedBall_pos μ y hε).ne').trans_le hd).ne'

/-- Under a measure positive on nonempty open sets, an almost everywhere inequality on an open set
`U` between functions continuous on `U` into an order-closed space holds at every point of `U`. -/
theorem _root_.ContinuousOn.le_of_ae_le {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] [TopologicalSpace Y] [Preorder Y]
    [OrderClosedTopology Y] {f g : X → Y} {U : Set X} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (h : f ≤ᵐ[μ.restrict U] g) : ∀ x ∈ U, f x ≤ g x := by
  -- The points of `U` where `f ≤ g` fails form an open null set, hence an empty one.
  have hW : IsOpen (U ∩ (fun y ↦ (f y, g y)) ⁻¹' {p : Y × Y | p.1 ≤ p.2}ᶜ) :=
    (hf.prodMk hg).isOpen_inter_preimage hU OrderClosedTopology.isClosed_le'.isOpen_compl
  have hnull : μ (U ∩ (fun y ↦ (f y, g y)) ⁻¹' {p : Y × Y | p.1 ≤ p.2}ᶜ) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 (ae_imp_of_ae_restrict h))
    exact fun y hy hle ↦ hy.2 (hle hy.1)
  intro x hx
  by_contra hfg
  exact (hW.eq_empty_of_measure_zero hnull).subset ⟨hx, hfg⟩

/-- Under a measure positive on nonempty open sets, an almost everywhere inequality between
continuous functions into an order-closed space holds everywhere. -/
theorem _root_.Continuous.ae_le_iff_le {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] [TopologicalSpace Y] [Preorder Y]
    [OrderClosedTopology Y] {f g : X → Y} (hf : Continuous f) (hg : Continuous g) :
    f ≤ᵐ[μ] g ↔ f ≤ g :=
  ⟨fun h x => ContinuousOn.le_of_ae_le isOpen_univ hf.continuousOn hg.continuousOn
    (by rwa [Measure.restrict_univ]) x trivial, Eventually.of_forall⟩

/-- On a discrete space, a measure positive on nonempty open sets charges every point, so
almost everywhere means everywhere. -/
theorem _root_.MeasureTheory.ae_eq_top_of_discreteTopology {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [MeasurableSpace α] (μ : Measure α) [μ.IsOpenPosMeasure] :
    ae μ = ⊤ :=
  ae_eq_top.2 fun x => (isOpen_discrete {x}).measure_ne_zero μ (Set.singleton_nonempty x)

end TauCeti

end

end


/- Source TauCeti.RingTheory.Norm.RCLike, input SHA256 1e7589a3dd23b13114f3485298aab5322c2bbbdd1902066fa791296fadd762dd -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/




/-!
# The real field norm of an `RCLike` field

For `z` in an `RCLike` field `𝕜`, the field norm `Algebra.norm ℝ z` has absolute value
`‖z‖ ^ finrank ℝ 𝕜`. This is the `RCLike` counterpart of Mathlib's `Algebra.norm_complex_apply`.

Its purpose is to move determinant estimates between `𝕜` and `ℝ`. By
`LinearMap.det_restrictScalars`, the real determinant of a `𝕜`-linear map, viewed as an
`ℝ`-linear map, is the field norm of its `𝕜`-determinant. This identity turns that field norm into
a power of the scalar norm, so real determinant bounds (for instance in terms of operator norms)
give the corresponding bounds over any `RCLike` field.

## Main results

* `TauCeti.RCLike.abs_algebraNorm_eq_norm_pow`: `|Algebra.norm ℝ z| = ‖z‖ ^ finrank ℝ 𝕜`.
-/

section

open Module

namespace TauCeti

/-- The real field norm of `z` in an `RCLike` field `𝕜` has absolute value `‖z‖ ^ finrank ℝ 𝕜`. -/
theorem RCLike.abs_algebraNorm_eq_norm_pow {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    |Algebra.norm ℝ z| = ‖z‖ ^ finrank ℝ 𝕜 := by
  -- Conjugation is an `ℝ`-algebra automorphism, so `N z ^ 2 = N (z * conj z)`, which is the
  -- norm of the real number `‖z‖ ^ 2`.
  have h : Algebra.norm ℝ z ^ 2 = (‖z‖ ^ finrank ℝ 𝕜) ^ 2 := by
    calc Algebra.norm ℝ z ^ 2
        = Algebra.norm ℝ z * Algebra.norm ℝ (RCLike.conjAe z) := by
          rw [Algebra.norm_eq_of_algEquiv, sq]
      _ = Algebra.norm ℝ (algebraMap ℝ 𝕜 (‖z‖ ^ 2)) := by
          rw [← map_mul, RCLike.conjAe_coe, RCLike.mul_conj, RCLike.algebraMap_eq_ofReal,
            RCLike.ofReal_pow]
      _ = (‖z‖ ^ finrank ℝ 𝕜) ^ 2 := by
          rw [Algebra.norm_algebraMap, ← pow_mul, ← pow_mul, mul_comm]
  rw [← sq_abs] at h
  exact (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h

end TauCeti

end
end


/- Source TauCeti.MeasureTheory.Measure.Haar.NormedSpace, input SHA256 3b6981c6df496d2374a999110572160f4632c4971cce07b80cb6b2436a8a6b42 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


















/-!
# Additive Haar measures on real normed spaces

In a finite-dimensional real normed space, the real measure of a positive-radius ball is its radius
raised to the dimension times the real measure of the unit ball, independently of its centre;
equivalently, `n / r` times the measure of the ball of radius `r` is `n rⁿ⁻¹` times the measure of
the unit ball, where `n` is the dimension, and this is the derivative in `r` of the measure of the
ball. It agrees with the measure of the closed ball, which
therefore differs from the open ball by a null set. A set inside a closed ball with the measure of a
ball of the same radius likewise agrees with it up to a null set. In a nontrivial space, concentric
balls are ordered by measure as by radius, so the points `x` whose centered ball of radius `‖x‖` has
measure below `m` form a set of measure `m`. The ratio of the measures of two closed balls is
controlled by the ratio of their radii raised to the dimension, also for the restriction of the
measure to a set of positive density in the balls, the shell between concentric balls
has measure the difference of the powers of the radii, and the part of a ball outside a translate of
itself is controlled by the distance between the centres. The measure of an affine image
`y + r • S` relative to a ball of radius `r` is that of `S` relative to the unit ball, and a
homothety of ratio `r ≠ 0` pushes the measure forward to its multiple by `|r|⁻ⁿ`, and an
invertible affine map `x ↦ c + A x` pushes it to its multiple by `|det A|⁻¹`. Comparing the
measure of the image of the closed unit ball under a linear endomorphism `f` with that of the
closed ball of radius `‖f‖` bounds `|det f|` by `‖f‖` raised to the dimension; restricting scalars
to `ℝ` gives the same bound for `‖det f‖` over `ℂ`, or any `RCLike` field.

For a continuous linear equivalence `L` and a scale `t`, the rescaled coordinate
`t⁻¹ • L (y - x)` turns integrals of functions of it into integrals over the target scaled by
`tⁿ / ρ`, when `L` carries the measure to `ρ⁻¹` times a Haar measure of the target. In positive
dimension `n`, rescaling a set of positive finite measure by the inverse `n`-th root of its measure
gives a set of measure one.

## Main results

* `MeasureTheory.Measure.addHaar_real_ball_of_pos`: the real measure of a positive-radius ball.
* `MeasureTheory.Measure.addHaar_real_ball_rpow`: `μ (ball x r) ^ e = r ^ (n e) μ (ball 0 1) ^ e` in
  dimension `n`.
* `MeasureTheory.Measure.finrank_div_mul_addHaar_real_ball`:
  `(n / r) μ (ball x r) = n rⁿ⁻¹ μ (ball 0 1)` in dimension `n`.
* `MeasureTheory.Measure.hasDerivAt_measureReal_ball`: `ρ ↦ μ (ball x ρ)` has derivative
  `n rⁿ⁻¹ μ (ball 0 1)` at every `r > 0`.
* `MeasureTheory.Measure.addHaar_real_ball_mul_diam_ball_pow_div_le`:
  `μ (ball 0 1) (diam (ball x r))ⁿ⁺¹ / μ (ball x r) ≤ 2ⁿ⁺¹ r` in dimension `n`.
* `MeasureTheory.Measure.addHaar_real_ball_rpow_mul_diam_ball_pow_div_le`:
  `μ (ball 0 1) ^ (1 - 1/n) (diam (ball x r))ⁿ / μ (ball x r) ≤ 2ⁿ μ (ball 0 1) ^ (-1/n)` in
  dimension `n`.
* `MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball`: closed and open balls agree up to a null
  set in a nontrivial space.
* `MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball_of_ne_zero`: the same agreement at nonzero
  radius, including trivial spaces.
* `MeasureTheory.Measure.restrict_closedBall_eq_restrict_ball`,
  `MeasureTheory.Measure.restrict_closedBall_eq_restrict_ball_of_ne_zero`: restricting to a closed
  ball or to the open ball of the same radius gives the same measure.
* `MeasureTheory.Measure.ae_eq_closedBall_of_subset_of_measure_eq`: a set inside a closed ball,
  with the measure of a closed ball of the same radius, agrees with it up to a null set.
* `MeasureTheory.Measure.addHaar_ball_lt_addHaar_ball_iff`: concentric balls are ordered by
  measure as by radius.
* `MeasureTheory.Measure.exists_nonneg_addHaar_ball_eq`: every finite nonnegative value is the
  measure of a centered ball in a nontrivial space.
* `MeasureTheory.Measure.setOf_addHaar_ball_norm_lt_addHaar_ball`: the points whose centered
  norm-radius ball has measure below that of the radius-`r` ball form exactly the radius-`r` ball.
* `MeasureTheory.Measure.addHaar_setOf_addHaar_ball_norm_lt`: in a nontrivial space, the set where
  the centered ball has measure below `m` has measure `m`.
* `MeasureTheory.Measure.addHaar_real_closedBall_div_le`: a closed ball of radius `R ≤ c r` has
  at most `cⁿ` times the measure of a closed ball of radius `r`.
* `MeasureTheory.Measure.addHaar_real_restrict_closedBall_div_le`,
  `MeasureTheory.Measure.ofReal_mul_rpow_mul_le_addHaar_restrict_closedBall`: for the restriction
  of the measure to a set `s` with density at least `c > 0` in a closed ball, the ratio of the
  measures of nearby balls is at most `2ⁿ / c`, and the measure of a ball of radius `r` is at
  least `c rⁿ` times that of the unit ball.
* `MeasureTheory.Measure.addHaar_real_closedBall_mul_eq_pow_mul_addHaar_real_ball`: the closed ball
  of radius `c r` has `cⁿ` times the measure of the open ball of radius `r`.
* `MeasureTheory.Measure.addHaar_real_closedBall_sdiff_ball`: the shell between the open ball of
  radius `r > 0` and the concentric closed ball of radius `s ≥ r` has measure `(sⁿ - rⁿ)` times
  that of the unit ball.
* `MeasureTheory.Measure.addHaar_real_ball_sdiff_ball_le`: the part of a ball outside a ball of the
  same radius `s` whose centre is at distance `d` is no larger than a spherical shell of radii `s`
  and `s + d`.
* `MeasureTheory.Measure.addHaar_image_add_smul_div_addHaar_closedBall`: the measure of
  `y + r • S` relative to a closed ball of radius `r > 0` is the measure of `S` relative to the
  unit ball.
* `MeasureTheory.Measure.map_addHaar_homothety`: a homothety of nonzero ratio `r` pushes an
  additive Haar measure to its multiple by `|r ^ n|⁻¹`.
* `MeasureTheory.Measure.map_affine_addHaar_eq_smul`: an invertible affine map `x ↦ c + A x` pushes
  an additive Haar measure to its multiple by `|det A|⁻¹`.
* `MeasureTheory.Measure.eLpNorm_ball_le_mul_rpow`: Hölder's inequality on a ball, with the volume
  of a ball of radius `R > 0` written through that of the unit ball (for `R ≤ 0` the ball is
  empty).
* `MeasureTheory.Measure.rpow_neg_mul_toReal_eLpNorm_ball_le`: the same in scale-invariant form,
  `R^(-n/p₀) ‖f‖_{L^{p₀}(B(x₀, R))} ≤ |B(0, 1)|^(1/p₀ - 1/p) R^(-n/p) ‖f‖_{L^p(B(x₀, R))}`.
* `MeasureTheory.Measure.rpow_neg_mul_toReal_eLpNorm_ball_le_of_ae_norm_le`: a function bounded by
  `B` almost everywhere on `B(x₀, R)` has `R^(-n/p) ‖f‖_{L^p(B(x₀, R))} ≤ |B(0, 1)|^(1/p) B`.
* `MeasureTheory.MemLp.setIntegral_ball_norm_sq_le_eLpNorm_sq_mul_rpow`: Hölder's inequality
  bounding the integral of `‖g‖²` over a ball `B(x, r) ⊆ t` by
  `‖g‖²_{L^q(t)} |B(0, 1)|^{1 - 2/q} r^{n (1 - 2/q)}` in dimension `n`, `2 ≤ q`.
* `ContinuousAffineMap.measurePreserving_of_abs_det_eq_one`: a continuous affine self-map whose
  linear part has `|det| = 1` preserves an additive Haar measure.
* `ContinuousLinearMap.abs_det_le_opNorm_pow`: `|det f| ≤ ‖f‖ ^ n` in dimension `n`.
* `ContinuousLinearMap.norm_det_le_opNorm_pow`: `‖det f‖ ≤ ‖f‖ ^ n` in dimension `n` over an
  `RCLike` field.
* `TauCeti.integral_comp_rescale_eq`: integrals of functions of the rescaled coordinate are the
  target integrals scaled by `tⁿ / ρ`.
* `TauCeti.addHaar_inv_measureReal_rpow_smul_eq_one`: rescaling a set `s` of positive finite
  measure by `(μ.real s ^ (n : ℝ)⁻¹)⁻¹` gives measure one in positive dimension `n`.
-/

section

open _root_.MeasureTheory _root_.MeasureTheory.Measure Metric Module TauCeti

namespace MeasureTheory.Measure

/-- The real measure of a ball of positive radius is the corresponding power of the radius times
the real measure of the unit ball. -/
theorem addHaar_real_ball_of_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) :
    mu.real (ball x r) = r ^ finrank ℝ E * mu.real (ball 0 1) := by
  rw [measureReal_def, mu.addHaar_ball_of_pos x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def]

/-- The square root of the real measure of a ball of radius `R` is `R ^ (n / 2)` times that of the
unit ball, where `n` is the dimension. -/
theorem _root_.MeasureTheory.Measure.sqrt_addHaar_real_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {R : ℝ} (hR : 0 < R) :
    √(mu.real (ball x R)) = R ^ ((finrank ℝ E : ℝ) / 2) * √(mu.real (ball 0 1)) := by
  rw [addHaar_real_ball_of_pos _ _ hR, ← Real.rpow_natCast, Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le]
  ring_nf

/-- A real power of the real measure of a ball of radius `r > 0` is `r ^ (n e)` times the same power
of the real measure of the unit ball, where `n` is the dimension. -/
theorem addHaar_real_ball_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) (e : ℝ) :
    mu.real (ball x r) ^ e = r ^ ((finrank ℝ E : ℝ) * e) * mu.real (ball 0 1) ^ e := by
  rw [addHaar_real_ball_of_pos _ _ hr, Real.mul_rpow (by positivity) measureReal_nonneg,
    ← Real.rpow_natCast, ← Real.rpow_mul hr.le]

/-- Hölder's inequality on a ball: for `p₀ ≤ p`, the `L^{p₀}` norm on `B(x₀, R)` is at most the
`L^p` norm times `(Rⁿ |B(0, 1)|)^{1/p₀ - 1/p}`, where `n` is the dimension. For `R > 0` this
factor is `|B(x₀, R)|^{1/p₀ - 1/p}`; for `R ≤ 0` the ball is empty, so the inequality holds
trivially and the factor need not be the volume. -/
theorem eLpNorm_ball_le_mul_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] {f : E → F} {p₀ p R : ℝ} {x₀ : E}
    (hp₀0 : 0 < p₀) (hp₀p : p₀ ≤ p) (hf : AEStronglyMeasurable f (mu.restrict (ball x₀ R))) :
    eLpNorm f (ENNReal.ofReal p₀) (mu.restrict (ball x₀ R)) ≤
      eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball x₀ R)) *
        ENNReal.ofReal ((R ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ (1 / p₀ - 1 / p)) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.2 hR]
  have he : 0 ≤ 1 / p₀ - 1 / p := sub_nonneg.2 (one_div_le_one_div_of_le hp₀0 hp₀p)
  have hV : mu (ball (0 : E) 1) = ENNReal.ofReal (mu.real (ball (0 : E) 1)) :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hvol : mu.restrict (ball x₀ R) Set.univ =
      ENNReal.ofReal (R ^ finrank ℝ E * mu.real (ball (0 : E) 1)) := by
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_of_pos mu x₀ hR, hV,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hp₀p) hf
  rwa [hvol, ENNReal.toReal_ofReal hp₀0.le, ENNReal.toReal_ofReal (hp₀0.le.trans hp₀p),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) he] at h

/-- Hölder's inequality on a ball, in scale-invariant form: for `0 < p₀ ≤ p`, `R > 0` and `f` in
`L^p` on `B = B(x₀, R)` in dimension `n`, `R^(-n/p₀) ‖f‖_{L^{p₀}(B)}` is at most
`|B(0, 1)|^(1/p₀ - 1/p) R^(-n/p) ‖f‖_{L^p(B)}`. -/
theorem rpow_neg_mul_toReal_eLpNorm_ball_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] {f : E → F} {p₀ p R : ℝ} {x₀ : E} (hR : 0 < R)
    (hp₀0 : 0 < p₀) (hp₀p : p₀ ≤ p) (hf : MemLp f (ENNReal.ofReal p) (mu.restrict (ball x₀ R))) :
    R ^ (-((finrank ℝ E : ℝ) / p₀)) *
        (eLpNorm f (ENNReal.ofReal p₀) (mu.restrict (ball x₀ R))).toReal ≤
      mu.real (ball (0 : E) 1) ^ (1 / p₀ - 1 / p) *
        (R ^ (-((finrank ℝ E : ℝ) / p)) *
          (eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball x₀ R))).toReal) := by
  have hω : 0 ≤ mu.real (ball (0 : E) 1) := measureReal_nonneg
  have hV : 0 ≤ (R ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ (1 / p₀ - 1 / p) :=
    Real.rpow_nonneg (mul_nonneg (by positivity) hω) _
  have hhol := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top ENNReal.ofReal_ne_top)
    (eLpNorm_ball_le_mul_rpow mu (x₀ := x₀) hp₀0 hp₀p hf.aestronglyMeasurable)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hV] at hhol
  -- `R^(-n/p₀) (Rⁿ |B(0, 1)|)^(1/p₀ - 1/p) = |B(0, 1)|^(1/p₀ - 1/p) R^(-n/p)`.
  have hRpow : R ^ (-((finrank ℝ E : ℝ) / p₀)) *
      (R ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ (1 / p₀ - 1 / p) =
        mu.real (ball (0 : E) 1) ^ (1 / p₀ - 1 / p) * R ^ (-((finrank ℝ E : ℝ) / p)) := by
    rw [Real.mul_rpow (by positivity) hω, ← Real.rpow_natCast, ← Real.rpow_mul hR.le,
      ← mul_assoc, ← Real.rpow_add hR, mul_comm]
    congr 2
    field_simp
    ring
  calc R ^ (-((finrank ℝ E : ℝ) / p₀)) *
        (eLpNorm f (ENNReal.ofReal p₀) (mu.restrict (ball x₀ R))).toReal
      ≤ R ^ (-((finrank ℝ E : ℝ) / p₀)) *
          ((eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball x₀ R))).toReal *
            (R ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ (1 / p₀ - 1 / p)) := by
        gcongr
    _ = _ := by rw [mul_left_comm, hRpow]; ring

/-- A function bounded by `B` almost everywhere on the ball `B(x₀, R)` of radius `R > 0`, in
dimension `n`, has scale-invariant `L^p` norm there at most a constant times `B`:
`R^(-n/p) ‖f‖_{L^p(B(x₀, R))} ≤ |B(0, 1)|^(1/p) B`. For `p ≤ 0` the `L^p` norm vanishes. -/
theorem rpow_neg_mul_toReal_eLpNorm_ball_le_of_ae_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] {f : E → F} {p R B : ℝ} {x₀ : E} (hR : 0 < R)
    (hf : AEStronglyMeasurable f (mu.restrict (ball x₀ R)))
    (hfB : ∀ᵐ x ∂mu.restrict (ball x₀ R), ‖f x‖ ≤ B) :
    R ^ (-((finrank ℝ E : ℝ) / p)) *
        (eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball x₀ R))).toReal ≤
      mu.real (ball (0 : E) 1) ^ (1 / p) * B := by
  have hne : mu.restrict (ball x₀ R) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (measure_ball_pos mu x₀ hR).ne'
  have hB : 0 ≤ B := by
    have := ae_neBot.2 hne
    obtain ⟨x, hx⟩ := hfB.exists
    exact (norm_nonneg _).trans hx
  have hω : 0 ≤ mu.real (ball (0 : E) 1) := measureReal_nonneg
  rcases le_or_gt p 0 with hp | hp
  · rw [ENNReal.ofReal_of_nonpos hp, eLpNorm_exponent_zero hf]
    simpa using mul_nonneg (Real.rpow_nonneg hω _) hB
  have hle := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) hf hfB
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp.le] at hle
  have hnorm : (eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball x₀ R))).toReal ≤
      mu.real (ball x₀ R) ^ p⁻¹ * B := by
    refine (ENNReal.toReal_mono (by finiteness) hle).trans_eq ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hB, measureReal_def]
  calc R ^ (-((finrank ℝ E : ℝ) / p)) *
        (eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball x₀ R))).toReal
      ≤ R ^ (-((finrank ℝ E : ℝ) / p)) * (mu.real (ball x₀ R) ^ p⁻¹ * B) := by gcongr
    _ = _ := by
        rw [addHaar_real_ball_rpow _ _ hR, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hR,
          one_div]
        congr 1
        rw [← div_eq_mul_inv, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Hölder's inequality for the `L²` mass on a ball: for `2 ≤ q` and a function `g` in `L^q(t)`,
the integral of `‖g‖²` over a ball `B(x, r) ⊆ t` of radius `r > 0` is at most
`‖g‖²_{L^q(t)} |B(0, 1)|^{1 - 2/q} r^{n (1 - 2/q)}`, where `n` is the dimension. -/
theorem _root_.MeasureTheory.MemLp.setIntegral_ball_norm_sq_le_eLpNorm_sq_mul_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] {g : E → F} {t : Set E} {q : ENNReal}
    (hg : MemLp g q (mu.restrict t)) (hq : 2 ≤ q) {x : E} {r : ℝ} (hr : 0 < r)
    (hsub : ball x r ⊆ t) :
    ∫ y in ball x r, ‖g y‖ ^ 2 ∂mu ≤ (eLpNorm g q (mu.restrict t)).toReal ^ 2 *
      (mu.real (ball (0 : E) 1) ^ (1 - 2 / q.toReal) *
        r ^ ((finrank ℝ E : ℝ) * (1 - 2 / q.toReal))) := by
  have h := hg.setIntegral_norm_sq_le_eLpNorm_sq_mul_measureReal_rpow hq hsub
    measure_ball_lt_top.ne
  rwa [addHaar_real_ball_of_pos mu x hr, Real.mul_rpow (by positivity) measureReal_nonneg,
    ← Real.rpow_natCast r, ← Real.rpow_mul hr.le, mul_comm (r ^ _)] at h

/-- For a ball of radius `r > 0` in dimension `n`, `n / r` times its real measure is
`n rⁿ⁻¹` times the real measure of the unit ball, the derivative in `r` of its measure. -/
theorem finrank_div_mul_addHaar_real_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) :
    finrank ℝ E / r * mu.real (ball x r) =
      finrank ℝ E * r ^ (finrank ℝ E - 1) * mu.real (ball 0 1) := by
  rcases (finrank ℝ E).eq_zero_or_pos with h0 | hpos
  · simp [h0]
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos hpos
  rw [mu.addHaar_real_ball_of_pos x hr]
  cases hn : finrank ℝ E with
  | zero => simp
  | succ k =>
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    field_simp
    ring

/-- The real measure of the ball of radius `ρ` about `x`, as a function of `ρ`, has derivative
`n rⁿ⁻¹` times the real measure of the unit ball at every `r > 0`, where `n` is the dimension. -/
theorem hasDerivAt_measureReal_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun ρ => mu.real (ball x ρ))
      (finrank ℝ E * r ^ (finrank ℝ E - 1) * mu.real (ball 0 1)) r := by
  refine ((hasDerivAt_pow (finrank ℝ E) r).mul_const (mu.real (ball 0 1))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with ρ hρ
  exact mu.addHaar_real_ball_of_pos x hρ

/-- For a ball of radius `r > 0` in dimension `n`, the ratio
`μ (ball 0 1) * (diam (ball x r)) ^ (n + 1) / μ (ball x r)` of real measures is at most
`2 ^ (n + 1) * r`. This is the constant of the Poincaré–Wirtinger inequality on a convex domain,
evaluated on a ball. -/
theorem addHaar_real_ball_mul_diam_ball_pow_div_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) :
    mu.real (ball 0 1) * diam (ball x r) ^ (finrank ℝ E + 1) / mu.real (ball x r) ≤
      2 ^ (finrank ℝ E + 1) * r := by
  have homega : 0 < mu.real (ball (0 : E) 1) :=
    Metric.measureReal_ball_pos mu 0 one_pos
  rw [mu.addHaar_real_ball_of_pos x hr, div_le_iff₀ (by positivity)]
  calc mu.real (ball (0 : E) 1) * diam (ball x r) ^ (finrank ℝ E + 1)
      ≤ mu.real (ball (0 : E) 1) * (2 * r) ^ (finrank ℝ E + 1) := by
        gcongr
        exact diam_ball hr.le
    _ = 2 ^ (finrank ℝ E + 1) * r * (r ^ finrank ℝ E * mu.real (ball (0 : E) 1)) := by ring

/-- For a ball of radius `r > 0` in dimension `n`, the ratio
`μ (ball 0 1) ^ (1 - 1/n) * (diam (ball x r)) ^ n / μ (ball x r)` of real measures is at most
`2 ^ n / μ (ball 0 1) ^ (1/n)`, whatever the radius. This is the constant of the localized
Poincaré–Wirtinger inequality on a convex domain, evaluated on a ball. -/
theorem addHaar_real_ball_rpow_mul_diam_ball_pow_div_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) :
    mu.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) * diam (ball x r) ^ finrank ℝ E /
        mu.real (ball x r) ≤
      2 ^ finrank ℝ E / mu.real (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹ := by
  set n := finrank ℝ E
  set ω := mu.real (ball (0 : E) 1)
  have homega : 0 < ω :=
    Metric.measureReal_ball_pos mu 0 one_pos
  rw [mu.addHaar_real_ball_of_pos x hr]
  calc ω ^ (1 - (n : ℝ)⁻¹) * diam (ball x r) ^ n / (r ^ n * ω)
      ≤ ω ^ (1 - (n : ℝ)⁻¹) * (2 * r) ^ n / (r ^ n * ω) := by
        gcongr
        exact diam_ball hr.le
    _ = 2 ^ n / ω ^ (n : ℝ)⁻¹ := by
        rw [Real.rpow_sub homega, Real.rpow_one]
        field_simp
        ring

/-- Closed and open balls agree up to a null set in a nontrivial finite-dimensional space. -/
theorem addHaar_closedBall_ae_eq_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (x : E) (r : ℝ) :
    closedBall x r =ᵐ[mu] ball x r :=
  (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (mu.addHaar_closedBall_eq_addHaar_ball x r).le
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm

/-- At nonzero radius, closed and open balls agree up to a null set even in a trivial space. -/
theorem addHaar_closedBall_ae_eq_ball_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (x : E) (r : ℝ) (hr : r ≠ 0) :
    closedBall x r =ᵐ[mu] ball x r := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · apply Filter.EventuallyEqSet.of_eq
    ext y
    simp [mem_closedBall, mem_ball, Subsingleton.elim y x, le_iff_lt_or_eq, Ne.symm hr]
  · exact mu.addHaar_closedBall_ae_eq_ball x r

/-- In a nontrivial finite-dimensional space, restricting an additive Haar measure to a closed
ball or to the open ball of the same radius gives the same measure. -/
theorem _root_.MeasureTheory.Measure.restrict_closedBall_eq_restrict_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (x : E) (r : ℝ) :
    mu.restrict (closedBall x r) = mu.restrict (ball x r) :=
  Measure.restrict_congr_set (mu.addHaar_closedBall_ae_eq_ball x r)

/-- At nonzero radius, restricting an additive Haar measure to a closed ball or to the open ball
of the same radius gives the same measure, even in a trivial space. -/
theorem _root_.MeasureTheory.Measure.restrict_closedBall_eq_restrict_ball_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (x : E) {r : ℝ} (hr : r ≠ 0) :
    mu.restrict (closedBall x r) = mu.restrict (ball x r) :=
  Measure.restrict_congr_set (mu.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr)

/-- A null-measurable set inside a closed ball of radius `r`, with the measure of some closed ball
of radius `r`, agrees up to a null set with the ball containing it. -/
theorem ae_eq_closedBall_of_subset_of_measure_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure] {s : Set E}
    (hsm : NullMeasurableSet s mu) {c x : E} {r : ℝ} (hc : s ⊆ closedBall c r)
    (h : mu s = mu (closedBall x r)) :
    s =ᵐ[mu] closedBall c r :=
  ae_eq_of_subset_of_measure_ge hc
    (by rw [mu.addHaar_closedBall_center c, ← mu.addHaar_closedBall_center x, h]) hsm
    measure_closedBall_lt_top.ne

/-- In a nontrivial finite-dimensional space, comparing the measures of two concentric balls is
comparing their radii, as long as the first radius is nonnegative. -/
theorem addHaar_ball_lt_addHaar_ball_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {a b : ℝ} (ha : 0 ≤ a) :
    mu (ball x a) < mu (ball x b) ↔ a < b := by
  refine ⟨fun h ↦ lt_of_not_ge fun hba ↦ h.not_ge (measure_mono (ball_subset_ball hba)),
    fun hab ↦ ?_⟩
  rw [mu.addHaar_ball x ha, mu.addHaar_ball x (ha.trans hab.le)]
  exact ENNReal.mul_lt_mul_left (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
      (pow_lt_pow_left₀ hab ha finrank_pos.ne'))

/-- Every finite nonnegative value is the measure of a centered ball in a nontrivial
finite-dimensional real normed space. -/
theorem exists_nonneg_addHaar_ball_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    {m : ENNReal} (hm : m ≠ ⊤) : ∃ r : ℝ, 0 ≤ r ∧ mu (ball (0 : E) r) = m := by
  have hω0 : mu (ball (0 : E) 1) ≠ 0 := (measure_ball_pos mu 0 one_pos).ne'
  refine ⟨(m / mu (ball (0 : E) 1)).toReal ^ (finrank ℝ E : ℝ)⁻¹, by positivity, ?_⟩
  rw [mu.addHaar_ball 0 (by positivity),
    Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg finrank_pos.ne',
    ENNReal.ofReal_toReal (ENNReal.div_ne_top hm hω0),
    ENNReal.div_mul_cancel hω0 measure_ball_lt_top.ne]

/-- In a finite-dimensional real normed space, the points whose centered norm-radius
ball has measure strictly below that of the centered radius-`r` ball form exactly that ball.
No sign condition on `r` is needed. -/
theorem setOf_addHaar_ball_norm_lt_addHaar_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (r : ℝ) :
    {x : E | mu (ball (0 : E) ‖x‖) < mu (ball 0 r)} = ball 0 r := by
  ext x
  rcases subsingleton_or_nontrivial E with hE | hE
  · obtain rfl : x = 0 := Subsingleton.elim _ _
    rcases le_or_gt r 0 with hr | hr
    · simp [Metric.ball_eq_empty.2 hr]
    · simp [measure_ball_pos mu 0 hr, hr]
  rw [Set.mem_ofPred_eq, mu.addHaar_ball_lt_addHaar_ball_iff 0 (norm_nonneg x),
    mem_ball_zero_iff]

/-- In a nontrivial finite-dimensional space, `{x | μ (ball 0 ‖x‖) < m}` is the centered open ball
of `μ`-measure `m` when `m` is finite, and the whole space when `m = ∞`; in both cases its
measure is `m`. -/
theorem addHaar_setOf_addHaar_ball_norm_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (m : ENNReal) :
    mu {x | mu (ball (0 : E) ‖x‖) < m} = m := by
  rcases eq_or_ne m ⊤ with rfl | hm
  · simp [measure_ball_lt_top, measure_univ_of_isAddLeftInvariant]
  -- For finite `m`, pick the radius `r` of the centered ball of measure `m`.
  obtain ⟨r, _, hr⟩ := mu.exists_nonneg_addHaar_ball_eq hm
  rw [← hr, mu.setOf_addHaar_ball_norm_lt_addHaar_ball]

/-- A closed ball of radius `R ≤ c r` has at most `cⁿ` times the real measure of a closed ball of
radius `r > 0`, whatever their centres, where `n` is the dimension. -/
theorem addHaar_real_closedBall_div_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x y : E) {c r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hRr : R ≤ c * r) :
    mu.real (closedBall x R) / mu.real (closedBall y r) ≤ c ^ finrank ℝ E := by
  have hball : 0 < mu.real (ball (0 : E) 1) :=
    Metric.measureReal_ball_pos mu 0 one_pos
  rw [mu.addHaar_real_closedBall x hR, mu.addHaar_real_closedBall y hr.le,
    mul_div_mul_right _ _ hball.ne', div_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ hR hRr _

/-- If a set `s` has density at least `c > 0` in `closedBall y ε`, in the sense that
`c μ(closedBall y ε) ≤ μ(closedBall y ε ∩ s)`, then for `0 ≤ r ≤ 2 ε` a closed ball of radius `r`
has at most `2ⁿ / c` times the `μ.restrict s`-measure of `closedBall y ε`, whatever its centre,
where `n` is the dimension. -/
theorem addHaar_real_restrict_closedBall_div_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x y : E) {s : Set E} {c : NNReal} {ε r : ℝ} (hc : 0 < c) (hε : 0 < ε) (hr : 0 ≤ r)
    (hrε : r ≤ 2 * ε) (hd : (c : ENNReal) * mu (closedBall y ε) ≤ mu (closedBall y ε ∩ s)) :
    (mu.restrict s).real (closedBall x r) / (mu.restrict s).real (closedBall y ε) ≤
      2 ^ finrank ℝ E / c := by
  have hy : 0 < mu.real (closedBall y ε) :=
    ENNReal.toReal_pos (measure_closedBall_pos mu y hε).ne' measure_closedBall_lt_top.ne
  have hden : c * mu.real (closedBall y ε) ≤ (mu.restrict s).real (closedBall y ε) := by
    rw [measureReal_restrict_apply measurableSet_closedBall, measureReal_def, measureReal_def,
      ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne hd
  have hnum : (mu.restrict s).real (closedBall x r) ≤ mu.real (closedBall x r) :=
    ENNReal.toReal_mono measure_closedBall_lt_top.ne (Measure.restrict_apply_le _ _)
  calc (mu.restrict s).real (closedBall x r) / (mu.restrict s).real (closedBall y ε)
      ≤ mu.real (closedBall x r) / (c * mu.real (closedBall y ε)) :=
        div_le_div₀ measureReal_nonneg hnum (mul_pos (NNReal.coe_pos.2 hc) hy) hden
    _ = mu.real (closedBall x r) / mu.real (closedBall y ε) / c := by rw [mul_comm, div_div]
    _ ≤ 2 ^ finrank ℝ E / c := by
        gcongr
        exact mu.addHaar_real_closedBall_div_le x y hε hr hrε

/-- If a set `s` has density at least `c` in `closedBall x r`, `r > 0`, in the sense that
`c μ(closedBall x r) ≤ μ(closedBall x r ∩ s)`, then the `μ.restrict s`-measure of the ball is at
least `c rⁿ μ(closedBall 0 1)`, where `n` is the dimension. -/
theorem ofReal_mul_rpow_mul_le_addHaar_restrict_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {s : Set E} {c : NNReal} {r : ℝ} (hr : 0 < r)
    (hd : (c : ENNReal) * mu (closedBall x r) ≤ mu (closedBall x r ∩ s)) :
    ENNReal.ofReal (c * r ^ (finrank ℝ E : ℝ) * mu.real (closedBall 0 1)) ≤
      mu.restrict s (closedBall x r) := by
  rw [Measure.restrict_apply measurableSet_closedBall]
  refine le_trans (le_of_eq ?_) hd
  rw [mu.addHaar_closedBall' x hr.le, ← Real.rpow_natCast, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, mul_assoc, measureReal_def,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

/-- The closed ball of radius `c r`, for `c ≥ 0` and `r > 0`, has `cⁿ` times the real measure of
the open ball of radius `r` with the same centre, where `n` is the dimension. -/
theorem addHaar_real_closedBall_mul_eq_pow_mul_addHaar_real_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    mu.real (closedBall x (c * r)) = c ^ finrank ℝ E * mu.real (ball x r) := by
  rw [mu.addHaar_real_closedBall x (by positivity), mu.addHaar_real_ball_of_pos x hr, mul_pow]
  ring

/-- The shell between the open ball of radius `r > 0` and the concentric closed ball of radius
`s ≥ r` has real measure `(sⁿ - rⁿ)` times the real measure of the unit ball, where `n` is the
dimension. -/
theorem addHaar_real_closedBall_sdiff_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    mu.real (closedBall x s \ ball x r) =
      (s ^ finrank ℝ E - r ^ finrank ℝ E) * mu.real (ball 0 1) := by
  rw [measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hrs))
    measurableSet_ball measure_closedBall_lt_top.ne, mu.addHaar_real_closedBall x (hr.le.trans hrs),
    mu.addHaar_real_ball_of_pos x hr, sub_mul]

/-- The part of the ball `ball y s` outside the ball `ball z s` of the same radius `s > 0` has
measure at most `((s + dist y z)ⁿ - sⁿ)` times the measure of the unit ball, the measure of the
shell between the spheres of radii `s` and `s + dist y z` about `z`. Here `n` is the dimension. -/
theorem addHaar_real_ball_sdiff_ball_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (y z : E) {s : ℝ} (hs : 0 < s) :
    mu.real (ball y s \ ball z s) ≤
      ((s + dist y z) ^ finrank ℝ E - s ^ finrank ℝ E) * mu.real (ball 0 1) := by
  have hsub : ball y s \ ball z s ⊆ ball z (s + dist y z) \ ball z s := by
    refine Set.sdiff_subset_sdiff_left fun x hx ↦ ?_
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle x y z]
  have hss : ball z s ⊆ ball z (s + dist y z) :=
    ball_subset_ball (by linarith [dist_nonneg (x := y) (y := z)])
  calc mu.real (ball y s \ ball z s) ≤ mu.real (ball z (s + dist y z) \ ball z s) :=
        measureReal_mono hsub (measure_ne_top_of_subset Set.sdiff_subset measure_ball_lt_top.ne)
    _ = _ := by
        rw [measureReal_sdiff hss measurableSet_ball measure_ball_lt_top.ne,
          mu.addHaar_real_ball_of_pos z (by positivity), mu.addHaar_real_ball_of_pos z hs]
        ring

open scoped Pointwise in
/-- The measure of `y + r • S`, relative to that of a closed ball of radius `r > 0`, is the measure
of `S` relative to that of the closed unit ball. -/
theorem addHaar_image_add_smul_div_addHaar_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x y : E) {r : ℝ} (hr : 0 < r) (S : Set E) :
    mu ((fun w => y + r • w) '' S) / mu (closedBall x r) = mu S / mu (closedBall 0 1) := by
  have himage : (fun w => y + r • w) '' S = y +ᵥ r • S := by
    rw [← Set.image_smul, ← Set.image_vadd, Set.image_image]
    rfl
  rw [himage, measure_vadd, addHaar_smul, addHaar_closedBall' mu x hr.le,
    abs_of_pos (pow_pos hr _)]
  exact ENNReal.mul_div_mul_left _ _ (by simpa using pow_pos hr _) ENNReal.ofReal_ne_top

/-- A homothety of nonzero ratio `r` pushes an additive Haar measure to its multiple by
`|r ^ n|⁻¹`, where `n` is the dimension. -/
theorem map_addHaar_homothety
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : r ≠ 0) :
    mu.map (AffineMap.homothety x r) = ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| • mu := by
  have hfun : ⇑(AffineMap.homothety x r) = (x - r • x + ·) ∘ (r • ·) := by
    ext y
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, Function.comp_apply, smul_sub]
    abel
  rw [hfun, ← Measure.map_map (measurable_const_add _) (measurable_const_smul _),
    map_addHaar_smul mu hr, Measure.map_smul _ (measurable_const_add _).aemeasurable,
    map_add_left_eq_self]

/-- **Image of an additive Haar measure under an invertible affine map.** The image of `μ` under
`x ↦ c + A x` is `μ` scaled by the reciprocal absolute determinant `|det A|⁻¹`. -/
theorem map_affine_addHaar_eq_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E ≃L[ℝ] E) (c : E) :
    μ.map (fun x => c + A x) =
      ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ := by
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := ((A : E ≃ₗ[ℝ] E).isUnit_det').ne_zero
  have hmapA : μ.map A = ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  calc
    μ.map (fun x ↦ c + A x) = (μ.map A).map (fun y : E ↦ c + y) :=
      (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = (ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ).map (fun y : E ↦ c + y) := by
      rw [hmapA]
    _ = ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ := by
      rw [Measure.map_smul _ ((by fun_prop : Measurable fun y : E ↦ c + y).aemeasurable),
        map_add_left_eq_self]

end MeasureTheory.Measure

namespace ContinuousLinearMap

/-- **The determinant is bounded by the operator norm**: `|det f| ≤ ‖f‖ ^ n` for a linear
endomorphism `f` of a real normed space of finite dimension `n`. The image of the closed unit ball
under `f` lies in the closed ball of radius `‖f‖`, and its measure is `|det f|` times that of the
closed unit ball. -/
theorem abs_det_le_opNorm_pow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →L[ℝ] E) : |f.det| ≤ ‖f‖ ^ finrank ℝ E := by
  borelize E
  set mu : Measure E := addHaar
  have hsub : (f : E →ₗ[ℝ] E) '' closedBall 0 1 ⊆ closedBall 0 ‖f‖ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    calc ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ ≤ ‖f‖ * 1 := by gcongr
      _ = ‖f‖ := mul_one _
  have h := measure_mono (μ := mu) hsub
  rw [mu.addHaar_image_linearMap, mu.addHaar_closedBall 0 (norm_nonneg f),
    mu.addHaar_closedBall 0 zero_le_one, one_pow, ENNReal.ofReal_one, one_mul] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 <|
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne).1 h

/-- **The determinant is bounded by the operator norm** over an `RCLike` field: `‖det f‖ ≤ ‖f‖ ^ n`
for a linear endomorphism `f` of a normed space of finite dimension `n`. -/
theorem norm_det_le_opNorm_pow {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (f : E →L[𝕜] E) :
    ‖f.det‖ ≤ ‖f‖ ^ finrank 𝕜 E := by
  -- Restricting scalars to `ℝ` turns the determinant into its field norm, whose absolute value is
  -- `‖det f‖ ^ finrank ℝ 𝕜` and is bounded by `abs_det_le_opNorm_pow`.
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := ⟨fun r c x ↦ by simp [Algebra.smul_def, mul_smul]⟩
  have : FiniteDimensional ℝ E := Module.Finite.trans 𝕜 E
  have h := (f.restrictScalars ℝ).abs_det_le_opNorm_pow
  have hdet : (f.restrictScalars ℝ).det = Algebra.norm ℝ f.det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
      LinearMap.det_restrictScalars]
  rw [hdet, RCLike.abs_algebraNorm_eq_norm_pow, ContinuousLinearMap.norm_restrictScalars,
    ← finrank_mul_finrank ℝ 𝕜 E, pow_mul'] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) finrank_pos.ne').1 h

end ContinuousLinearMap

namespace ContinuousAffineMap

/-- A continuous affine self-map of a finite-dimensional real space whose linear part has
determinant of absolute value `1` preserves an additive Haar measure. -/
theorem measurePreserving_of_abs_det_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (T : E →ᴬ[ℝ] E) (habs : |T.contLinear.det| = 1) : MeasurePreserving T μ μ := by
  have hdet : T.contLinear.det ≠ 0 := fun h ↦ by simp [h] at habs
  have hT0 : (T : E → E) = (fun y ↦ y + T 0) ∘ T.contLinear := T.decomp
  have hL : μ.map T.contLinear = μ := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
    rw [ContinuousLinearMap.coe_coe] at h
    have h1 : |(LinearMap.det (T.contLinear : E →ₗ[ℝ] E))⁻¹| = 1 := by
      rw [abs_inv]; exact inv_eq_one.2 habs
    rw [h, h1]
    simp
  refine ⟨T.continuous.measurable, ?_⟩
  rw [hT0, ← Measure.map_map (measurable_add_const _) T.contLinear.continuous.measurable, hL,
    map_add_right_eq_self]

end ContinuousAffineMap

namespace MeasureTheory.Measure

section Fubini

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [IsAddHaarMeasure ν]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

/-- Fubini for a measurable set in a split space: if `F ≃L[ℝ] H × G` and almost every slice
`{y | (t, y) ∈ e S}` of the image of a measurable set `S` is null for an additive Haar measure
`μG` of `G` (for almost every `t` for an additive Haar measure `μH` of `H`), then `S` is null
for any additive Haar measure of `F`. -/
theorem addHaar_eq_zero_of_prod_mk_preimage_image_eq_zero (μH : Measure H) [IsAddHaarMeasure μH]
    (μG : Measure G) [IsAddHaarMeasure μG] (e : F ≃L[ℝ] H × G) {S : Set F}
    (hS : MeasurableSet S) (h : ∀ᵐ t ∂μH, μG (Prod.mk t ⁻¹' (e '' S)) = 0) :
    ν S = 0 := by
  have hprod : (μH.prod μG) (e '' S) = 0 :=
    measure_prod_null_of_ae_null (e.toHomeomorph.measurableEmbedding.measurableSet_image.2 hS) h
  have := (e.toContinuousAddEquiv.quasiMeasurePreserving_addHaar ν (μH.prod μG)).preimage_null hprod
  rwa [ContinuousLinearEquiv.toContinuousAddEquiv_coe,
    Set.preimage_image_eq _ e.injective] at this

end Fubini

end MeasureTheory.Measure

namespace TauCeti

section Rescale

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Integrals of functions of the rescaled coordinate `Ψ y = t⁻¹ • L (y - x)` are integrals over
the target scaled by `t ^ n / ρ`, when `L` carries the measure `μ` to `ρ⁻¹` times a Haar measure
`ν` of the target (here `n` is the dimension of the target). The integrand may take values in any
real normed space. -/
theorem integral_comp_rescale_eq [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure E} [μ.IsAddRightInvariant]
    {ν : Measure F} [ν.IsAddHaarMeasure] {ρ t : ℝ} (hρ : 0 < ρ) (ht0 : 0 < t) (L : E ≃L[ℝ] F)
    (hmap : Measure.map L μ = ρ⁻¹.toNNReal • ν) (x : E) {Ψ : E → F}
    (hΨ : Ψ = fun y ↦ t⁻¹ • L (y - x)) (k : F → G) :
    ∫ y, k (Ψ y) ∂μ = (ρ⁻¹ * t ^ finrank ℝ F) • ∫ z, k z ∂ν := by
  subst hΨ
  have h := integral_map_equiv L.toHomeomorph.toMeasurableEquiv (μ := μ) fun z ↦ k (t⁻¹ • z)
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at h
  calc ∫ y, k (t⁻¹ • L (y - x)) ∂μ
      = ∫ z, k (t⁻¹ • z) ∂Measure.map L μ := by
        rw [integral_sub_right_eq_self (fun y ↦ k (t⁻¹ • L y)) x, h]
    _ = ρ⁻¹ • ∫ z, k (t⁻¹ • z) ∂ν := by
        rw [hmap, integral_smul_nnreal_measure]
        simp [NNReal.smul_def, hρ.le]
    _ = (ρ⁻¹ * t ^ finrank ℝ F) • ∫ z, k z ∂ν := by
        rw [Measure.integral_comp_inv_smul_of_nonneg _ _ ht0.le, smul_smul]

open scoped Pointwise in
/-- Rescaling a set `s` of positive finite measure by the inverse of the `n`-th root of its
measure, where `n ≠ 0` is the dimension, gives a set of measure one. -/
theorem addHaar_inv_measureReal_rpow_smul_eq_one [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s : Set E} (hn : finrank ℝ E ≠ 0)
    (hs : 0 < μ.real s) :
    μ ((μ.real s ^ (finrank ℝ E : ℝ)⁻¹)⁻¹ • s) = 1 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hn)
  rw [addHaar_smul_of_nonneg _ (inv_nonneg.2 (Real.rpow_nonneg hs.le _)),
    ← ofReal_measureReal (ENNReal.toReal_pos_iff.1 hs).2.ne, ← ENNReal.ofReal_mul (by positivity),
    inv_pow, Real.rpow_inv_natCast_pow hs.le hn, inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one]

end Rescale

end TauCeti

end

end


/- Source TauCeti.MeasureTheory.Integral.NormRpow, input SHA256 021a99c06bede6be16ca5e44b6f004c03250b5ccaac94a31983ee2edd063b3d3 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/











/-!
# Integrals of a weakly singular norm power

Let `E` be a finite-dimensional real normed space of dimension `d`.  This file
computes the integral of the kernel `x ↦ ‖x‖ ^ s` on a ball centred at the origin, for every
exponent `s > -d`.  The singularity is locally integrable because the radial Jacobian is
`r ^ (d - 1)`.  For an additive Haar measure `μ` and `R ≥ 0`,

`\int x in ball 0 R, ‖x‖ ^ s ∂μ = d * μ.real (ball 0 1) * (R ^ (d + s) / (d + s))`.

The weakly singular exponent `s = 1 - d` gives the value `d * μ.real (ball 0 1) * R`; this is
the kernel bound used when the straight-segment estimate is averaged over a ball in the proof of
the Poincaré--Wirtinger inequality.  When `d > 1`, the exponents `s = (1 - d) q` with
`q < d / (d - 1)` are the ones met in Hölder's inequality against the Riesz potential in Morrey's
inequality.  When `d = 1`, the kernel is constant and imposes no upper bound on `q`.

On the real line, a pole may also sit off the line: for `e ∈ ℂ` and `s > -1`, the kernel
`x ↦ |x - e| ^ s` has finite lower integral over every closed interval, since for `s ≤ 0` it is
at most `|x - Re e| ^ s`.

## Main declarations

* `TauCeti.integrableOn_norm_rpow_ball`: integrability on a centred ball, and
  `TauCeti.integrableOn_norm_rpow_ball_iff`: its converse on a nontrivial space.
* `TauCeti.integral_norm_rpow_ball`: the exact radial integral.
* `MeasureTheory.Measure.not_integrable_norm_sub_rpow`: a power of the distance to a point is
  never integrable over the whole space, for an additive Haar measure on a nontrivial space.
* `TauCeti.integrableOn_norm_sub_rpow_ball`: integrability after translation.
* `TauCeti.integral_norm_sub_rpow_ball`: the exact integral with any centre.
* `TauCeti.locallyIntegrable_norm_sub_rpow`: local integrability after translation.
* `TauCeti.setLIntegral_closedBall_enorm_sub_rpow`: the lower integral with any centre, over a
  closed ball.
* `TauCeti.integral_norm_sub_rpow_one_sub_finrank_le`: the translated-ball bound, for `s = 1 - d`.
* `TauCeti.memLp_div_pow_compl_closedBall_iff` and
  `TauCeti.memLp_div_sub_pow_compl_closedBall_iff`: `a / (z - c) ^ m` is in `Lᵖ` off a disc
  centred at `c` exactly when `2 < m p`.
* `IsCompact.memLp_norm_inv_restrict`, `TauCeti.not_memLp_norm_inv_closedBall`: `‖x‖⁻¹` is
  `Lʳ` on compact sets for `r < dim E`, and not near the origin for `r ≥ dim E`.
* `Complex.setLIntegral_closedBall_enorm_ofReal_sub_rpow_lt_top`: for `e ∈ ℂ` and `s > -1`,
  `∫⁻ x in closedBall c R, ‖(x : ℂ) - e‖ₑ ^ s < ∞` over the real line.

## References

The statements and radial proof are adapted from Scott Armstrong and Julia Kempe's Apache-2.0
`scottnarmstrong/DeGiorgi/DeGiorgi/Poincare.lean`, commit
`4c1b3077d3782b24065184df4ba59501b2e56fc7`, lines 750--870.  The formulation here uses an
arbitrary additive Haar measure and Mathlib's `MeasureTheory.integral_fun_norm_addHaar`.
-/

section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {mu : Measure E} [mu.IsAddHaarMeasure]

/-- The kernel `x ↦ ‖x‖ ^ s` is integrable on every ball centred at the origin when
`-dim E < s`. -/
theorem integrableOn_norm_rpow_ball {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) {R : ℝ} :
    IntegrableOn (fun x : E => ‖x‖ ^ s) (ball 0 R) mu := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hs0 : 0 < s := by simpa [Module.finrank_zero_of_subsingleton] using hs
    simp only [norm_of_subsingleton, Real.zero_rpow hs0.ne']
    exact integrableOn_zero
  refine integrableOn_ball_of_norm_le_rpow (μ := mu) Module.finrank_pos
    (C := 1) (α := -s) (by linarith) ?_ ?_
  · filter_upwards with x
    rw [neg_neg, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  · exact (by fun_prop : Measurable fun x : E => ‖x‖ ^ s).aestronglyMeasurable

/-- On a nontrivial space, the kernel `x ↦ ‖x‖ ^ s` is integrable on a ball of positive radius
centred at the origin exactly when `-dim E < s`. -/
theorem integrableOn_norm_rpow_ball_iff [Nontrivial E] {s R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ s) (ball 0 R) mu ↔ -(Module.finrank ℝ E : ℝ) < s := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hcongr : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E - 1) • y ^ s) (Ioo 0 R) ↔
      IntegrableOn (fun y : ℝ => y ^ ((Module.finrank ℝ E : ℝ) - 1 + s)) (Ioo 0 R) :=
    integrableOn_congr_fun (fun y hy => by
      rw [smul_eq_mul, Real.rpow_add hy.1, ← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one])
      measurableSet_Ioo
  rw [integrableOn_fun_norm_addHaar mu (f := fun r : ℝ => r ^ s), hcongr,
    intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  constructor <;> intro h <;> linarith

/-- A norm power is integrable outside a positive-radius closed ball exactly below the
negative dimension. This includes divergence at the logarithmic borderline. -/
theorem integrableOn_norm_rpow_compl_closedBall_iff [Nontrivial E] {s R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ s) (closedBall 0 R)ᶜ mu ↔
      s < -(Module.finrank ℝ E : ℝ) := by
  let d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  let f : ℝ → ℝ := (Ioi R).indicator (fun r => r ^ s)
  have hnorm : (fun x : E => f ‖x‖) =
      (closedBall (0 : E) R)ᶜ.indicator (fun x => ‖x‖ ^ s) := by
    funext x
    simp [f, Set.indicator, mem_closedBall, not_le]
  have hrad := integrable_fun_norm_addHaar mu (f := f)
  rw [hnorm, integrable_indicator_iff isClosed_closedBall.measurableSet.compl] at hrad
  have heq : EqOn (fun r : ℝ => r ^ (d-1) • f r)
      ((Ioi R).indicator (fun r => r ^ ((d : ℝ)-1+s))) (Ioi 0) := by
    intro r hr
    have hr0 : 0 < r := hr
    by_cases h : R < r
    · have hrmem : r ∈ Ioi R := h
      simp only [f, indicator_of_mem hrmem, smul_eq_mul]
      rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr0]
    · simp [f, h]
  have hsupp : Function.support ((Ioi R).indicator (fun r : ℝ => r ^ ((d : ℝ)-1+s))) ⊆ Ioi 0 :=
    (support_indicator_subset).trans (Ioi_subset_Ioi hR.le)
  rw [integrableOn_congr_fun heq measurableSet_Ioi,
    integrableOn_iff_integrable_of_support_subset hsupp,
    integrable_indicator_iff measurableSet_Ioi, integrableOn_Ioi_rpow_iff hR] at hrad
  exact hrad.trans (by dsimp [d]; constructor <;> intro h <;> linarith)

/-- The exact integral of the kernel `x ↦ ‖x‖ ^ s` on a ball centred at the origin, for
`-dim E < s`. The coefficient is stated using the chosen additive Haar measure, so the result
applies to both Lebesgue volume and its scalar multiples. -/
theorem integral_norm_rpow_ball {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) {R : ℝ}
    (hR : 0 ≤ R) :
    ∫ x in ball (0 : E) R, ‖x‖ ^ s ∂mu =
      (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) *
        (R ^ ((Module.finrank ℝ E : ℝ) + s) / ((Module.finrank ℝ E : ℝ) + s)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hs0 : 0 < s := by simpa [Module.finrank_zero_of_subsingleton] using hs
    simp [norm_of_subsingleton, Real.zero_rpow hs0.ne', Module.finrank_zero_of_subsingleton]
  let d := Module.finrank ℝ E
  let f : ℝ → ℝ := fun r => if 0 < r ∧ r < R then r ^ s else 0
  have hconv : ∫ x in ball (0 : E) R, ‖x‖ ^ s ∂mu = ∫ x : E, f ‖x‖ ∂mu := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    have hzero : mu ({0} : Set E) = 0 := measure_singleton 0
    filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
    simp only [f, indicator, mem_ball, dist_zero_right]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [and_iff_right hxpos]
  have hradial : ∫ x : E, f ‖x‖ ∂mu =
      d • mu.real (ball (0 : E) 1) • ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r :=
    integral_fun_norm_addHaar mu f
  have hd : 1 ≤ d := Module.finrank_pos
  have hds : -1 < (d : ℝ) - 1 + s := by linarith
  have hradialIntegral : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r =
      R ^ ((d : ℝ) + s) / ((d : ℝ) + s) := by
    have heq : Set.EqOn (fun r : ℝ => r ^ (d - 1) • f r)
        ((Ioo (0 : ℝ) R).indicator fun r => r ^ ((d : ℝ) - 1 + s)) (Ioi 0) := by
      intro r hr
      simp only [mem_Ioi] at hr
      simp only [f, smul_eq_mul, indicator, mem_Ioo]
      split_ifs with h
      · rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr]
      · simp
    have hsupport : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r =
        ∫ r in Ioo (0 : ℝ) R, r ^ ((d : ℝ) - 1 + s) := by
      rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr Ioo_subset_Ioi_self]
    have hpower : ∫ r in Ioo (0 : ℝ) R, r ^ ((d : ℝ) - 1 + s) =
        R ^ ((d : ℝ) + s) / ((d : ℝ) + s) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
        integral_rpow (Or.inl hds), Real.zero_rpow (by linarith), sub_zero]
      congr 1 <;> ring_nf
    exact hsupport.trans hpower
  rw [hconv, hradial, hradialIntegral]
  simp only [nsmul_eq_mul, smul_eq_mul]
  simp [d, mul_assoc]

/-- The kernel with pole `x` and exponent `s > -dim E` is integrable on every ball centred
at `x`. -/
theorem integrableOn_norm_sub_rpow_ball {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) (x : E)
    {R : ℝ} : IntegrableOn (fun y : E => ‖x - y‖ ^ s) (ball x R) mu := by
  have hpres := measurePreserving_add_right mu x
  have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
  have hpre : (fun z : E => z + x) ⁻¹' ball x R = ball (0 : E) R := by
    ext z
    simp [mem_ball]
  rw [← hpres.integrableOn_comp_preimage hemb, hpre]
  exact (integrableOn_norm_rpow_ball (mu := mu) hs (R := R)).congr
    (ae_of_all _ fun z => by simp [norm_neg])

/-- The kernel with pole `x` and exponent `s > -dim E` is locally integrable. -/
theorem locallyIntegrable_norm_sub_rpow {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) (x : E) :
    LocallyIntegrable (fun y : E => ‖x - y‖ ^ s) mu := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball x
  exact (integrableOn_norm_sub_rpow_ball (mu := mu) hs x).mono_set hKR

/-- The integral of the kernel with pole `x` and exponent `s > -dim E` over a ball centred at `x`
does not depend on the centre and has the same exact value as the radial integral at the
origin. -/
theorem integral_norm_sub_rpow_ball {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) {R : ℝ}
    (hR : 0 ≤ R) (x : E) :
    ∫ y in ball x R, ‖x - y‖ ^ s ∂mu =
      (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) *
        (R ^ ((Module.finrank ℝ E : ℝ) + s) / ((Module.finrank ℝ E : ℝ) + s)) := by
  have hpres := measurePreserving_add_right mu x
  have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
  have hpre : (fun z : E => z + x) ⁻¹' ball x R = ball (0 : E) R := by
    ext z
    simp [mem_ball]
  rw [← hpres.setIntegral_preimage_emb hemb, hpre]
  have hfun : (fun z : E => ‖x - (z + x)‖ ^ s) = fun z => ‖z‖ ^ s := by
    funext z
    simp [norm_neg]
  rw [hfun, integral_norm_rpow_ball hs hR]

/-- The integral of `‖x - x₀‖ ^ 2` over the ball of radius `R` about `x₀` in dimension `n` is
`n / (n + 2) * R ^ 2` times the measure of the ball. -/
theorem integral_norm_sub_sq_ball {R : ℝ} (x₀ : E) :
    ∫ x in ball x₀ R, ‖x - x₀‖ ^ 2 ∂mu =
      Module.finrank ℝ E / (Module.finrank ℝ E + 2) * R ^ 2 * mu.real (ball x₀ R) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.2 hR]
  have h := integral_norm_sub_rpow_ball (mu := mu) (s := 2) (by linarith) hR.le x₀
  simp_rw [norm_sub_rev x₀, Real.rpow_two] at h
  have hball : mu.real (ball x₀ R) = R ^ Module.finrank ℝ E * mu.real (ball (0 : E) 1) := by
    exact mu.addHaar_real_ball_of_pos x₀ hR
  rw [h, hball, Real.rpow_add hR, Real.rpow_two, Real.rpow_natCast]
  field_simp

/-- If `x` lies in `closedBall z R`, then the integral over `ball z R` of the kernel with pole
`x` is bounded by the exact integral on `ball 0 (2R)`. -/
theorem integral_norm_sub_rpow_one_sub_finrank_le {R : ℝ} (x : E) {z : E}
    (hx : x ∈ closedBall z R) :
    ∫ y in ball z R, ‖x - y‖ ^ (1 - (Module.finrank ℝ E : ℝ)) ∂mu ≤
      (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) * (2 * R) := by
  have hxR : dist x z ≤ R := mem_closedBall.mp hx
  have hR : 0 ≤ R := dist_nonneg.trans hxR
  have hsub : ball z R ⊆ ball x (2 * R) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    calc
      dist y x ≤ dist y z + dist z x := dist_triangle y z x
      _ < R + R := by rw [dist_comm] at hxR; exact add_lt_add_of_lt_of_le hy hxR
      _ = 2 * R := by ring
  have htwoR : 0 ≤ 2 * R := by positivity
  have hintegrable :
      IntegrableOn (fun y : E => ‖x - y‖ ^ (1 - (Module.finrank ℝ E : ℝ)))
        (ball x (2 * R)) mu :=
    integrableOn_norm_sub_rpow_ball (by linarith) x
  calc
    ∫ y in ball z R, ‖x - y‖ ^ (1 - (Module.finrank ℝ E : ℝ)) ∂mu ≤
        ∫ y in ball x (2 * R), ‖x - y‖ ^ (1 - (Module.finrank ℝ E : ℝ)) ∂mu := by
      apply setIntegral_mono_set hintegrable
      · exact ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _
      · exact hsub.eventuallySubset
    _ = (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) * (2 * R) :=
      by rw [integral_norm_sub_rpow_ball (by linarith) htwoR, add_sub_cancel, Real.rpow_one,
        div_one]

/-- The lower integral of the kernel with pole `x` and exponent `s > -dim E` over the closed
ball of radius `R` about `x`. Unlike its Bochner counterpart `TauCeti.integral_norm_sub_rpow_ball`,
the kernel takes the value `∞` at the pole when `s < 0`; this does not change the integral, since
the pole is a null set. -/
theorem setLIntegral_closedBall_enorm_sub_rpow {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s)
    {R : ℝ} (hR : 0 ≤ R) (x : E) :
    ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ s ∂mu =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) *
        (R ^ ((Module.finrank ℝ E : ℝ) + s) / ((Module.finrank ℝ E : ℝ) + s))) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero the exponent is positive, so the kernel vanishes identically.
    have hs0 : 0 < s := by simpa [Module.finrank_zero_of_subsingleton] using hs
    have h0 : (fun y : E => ‖x - y‖ₑ ^ s) = 0 := funext fun y => by
      rw [Subsingleton.elim (x - y) 0, eNorm_zero, ENNReal.zero_rpow_of_pos hs0, Pi.zero_apply]
    simp [h0, lintegral_zero_fun, Module.finrank_zero_of_subsingleton]
  rw [mu.restrict_closedBall_eq_restrict_ball x R, ← integral_norm_sub_rpow_ball hs hR x,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_sub_rpow_ball hs x)
      (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (μ := mu) x))]
    with y hy
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hy (h ▸ rfl))
  rw [← ENNReal.ofReal_rpow_of_pos hxy, ofReal_norm]

/-- On a bounded set `Ω` containing `x`, the Riesz kernel `‖x - y‖ ^ (1 - n)` has integral over
`Ω` at most `n μ(B(0, 1)) diam Ω`, since `Ω` lies in the closed ball of radius `diam Ω` about
`x`. -/
theorem lintegral_enorm_sub_rpow_le_of_mem {Ω : Set E} {x : E}
    (hb : Bornology.IsBounded Ω) (hx : x ∈ Ω) :
    ∫⁻ y in Ω, ‖x - y‖ₑ ^ (1 - (Module.finrank ℝ E : ℝ)) ∂mu ≤
      ENNReal.ofReal (Module.finrank ℝ E * mu.real (ball 0 1) * diam Ω) := by
  calc
    _ ≤ ∫⁻ y in closedBall x (diam Ω), ‖x - y‖ₑ ^ (1 - (Module.finrank ℝ E : ℝ)) ∂mu :=
      lintegral_mono_set fun _ hy => mem_closedBall.2 (dist_le_diam_of_mem hb hy hx)
    _ = _ := by
      rw [setLIntegral_closedBall_enorm_sub_rpow (by linarith) diam_nonneg, add_sub_cancel,
        Real.rpow_one, div_one]

section Inverse

open scoped ENNReal

/-- On a compact set, `‖x‖⁻¹` is `Lʳ` for every exponent `r < dim E`. -/
theorem _root_.IsCompact.memLp_norm_inv_restrict {K : Set E} (hK : IsCompact K) {r : ℝ≥0∞}
    (hr : r < Module.finrank ℝ E) : MemLp (fun x : E => ‖x‖⁻¹) r (mu.restrict K) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact memLp_zero_iff_aestronglyMeasurable.2 (by fun_prop)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  have hrtop : r ≠ ∞ := (hr.trans_le le_top).ne
  refine MemLp.mono_measure (Measure.restrict_mono hR le_rfl) ?_
  rw [← integrable_norm_rpow_iff (by fun_prop) hr0 hrtop]
  have heq : (fun x : E => ‖‖x‖⁻¹‖ ^ r.toReal) = fun x => ‖x‖ ^ (-r.toReal) := by
    funext x
    rw [Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)), Real.inv_rpow (norm_nonneg x),
      Real.rpow_neg (norm_nonneg x)]
  rw [heq]
  refine integrableOn_norm_rpow_ball ?_
  have : r.toReal < Module.finrank ℝ E := by
    simpa using (ENNReal.toReal_lt_toReal hrtop (by simp)).2 hr
  linarith

/-- On a nontrivial space, `‖x‖⁻¹` is not `Lʳ` on a closed ball of positive radius about the
origin when `dim E ≤ r`. -/
theorem not_memLp_norm_inv_closedBall [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {r : ℝ≥0∞}
    (hr : Module.finrank ℝ E ≤ r) :
    ¬ MemLp (fun x : E => ‖x‖⁻¹) r (mu.restrict (closedBall 0 ε)) := by
  intro h
  have : IsFiniteMeasure (mu.restrict (closedBall (0 : E) ε)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have h2 := h.mono_exponent hr
  rw [← integrable_norm_rpow_iff (by fun_prop) (by simp [Module.finrank_pos.ne'])
    (by simp)] at h2
  have heq : (fun x : E => ‖‖x‖⁻¹‖ ^ (Module.finrank ℝ E : ℝ≥0∞).toReal) =
      fun x => ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) := by
    funext x
    rw [Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)), Real.inv_rpow (norm_nonneg x),
      Real.rpow_neg (norm_nonneg x), ENNReal.toReal_natCast]
  rw [heq] at h2
  have h3 : IntegrableOn (fun x : E => ‖x‖ ^ (-(Module.finrank ℝ E : ℝ))) (ball 0 ε) mu :=
    IntegrableOn.mono_set h2 ball_subset_closedBall
  exact lt_irrefl _ ((integrableOn_norm_rpow_ball_iff hε).1 h3)

end Inverse

end TauCeti

namespace Complex

open _root_.MeasureTheory

/-- For a complex point `e` and an exponent `s > -1`, the kernel `x ↦ |x - e| ^ s` on the real line
has finite lower integral over every closed interval. For `s ≤ 0` it is at most `|x - Re e| ^ s`,
whose pole is integrable; for `s ≥ 0` it is bounded on the interval. -/
theorem setLIntegral_closedBall_enorm_ofReal_sub_rpow_lt_top (e : ℂ) {s : ℝ} (hs : -1 < s)
    (c R : ℝ) : ∫⁻ x in Metric.closedBall c R, ‖(x : ℂ) - e‖ₑ ^ s < ⊤ := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [Metric.closedBall_eq_empty.mpr hR]
  rcases le_total s 0 with hs0 | hs0
  · calc ∫⁻ x in Metric.closedBall c R, ‖(x : ℂ) - e‖ₑ ^ s
        ≤ ∫⁻ x in Metric.closedBall e.re (R + |c - e.re|), ‖e.re - x‖ₑ ^ s := by
          refine (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow_of_nonpos ?_ hs0).trans
            (lintegral_mono_set fun x hx ↦ ?_)
          · rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, abs_sub_comm]
            exact ENNReal.ofReal_le_ofReal (by simpa using abs_re_le_norm ((x : ℂ) - e))
          · rw [Metric.mem_closedBall, Real.dist_eq] at hx ⊢
            linarith [abs_sub_le x c e.re]
      _ < ⊤ := by
          rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow (by simpa using hs) (by positivity)]
          exact ENNReal.ofReal_lt_top
  · calc ∫⁻ x in Metric.closedBall c R, ‖(x : ℂ) - e‖ₑ ^ s
        ≤ ∫⁻ _ in Metric.closedBall c R, ENNReal.ofReal (|c| + R + ‖e‖) ^ s := by
          refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x hx ↦ ?_)
          refine ENNReal.rpow_le_rpow ?_ hs0
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Metric.mem_closedBall, Real.dist_eq] at hx
          calc ‖(x : ℂ) - e‖ ≤ ‖(x : ℂ)‖ + ‖e‖ := norm_sub_le _ _
            _ ≤ |c| + R + ‖e‖ := by
              rw [norm_real, Real.norm_eq_abs]
              linarith [abs_sub_abs_le_abs_sub x c]
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.ofReal_ne_top).lt_top
            measure_closedBall_lt_top

end Complex

namespace TauCeti

open _root_.MeasureTheory Metric Set
open scoped ENNReal

/-- A nonzero multiple of an inverse power has a finite positive `Lp` tail precisely when
its decay order times the exponent exceeds the real dimension two. -/
theorem memLp_div_pow_compl_closedBall_iff {a : ℂ} (ha : a ≠ 0) {R : ℝ} (hR : 0 < R)
    (m : ℕ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    MemLp (fun z : ℂ => a/z^m) p (volume.restrict (closedBall 0 R)ᶜ) ↔
      2 < (m : ℝ)*p.toReal := by
  have hscale : MemLp (fun z : ℂ => a/z^m) p (volume.restrict (closedBall 0 R)ᶜ) ↔
      MemLp (fun z : ℂ => (z^m)⁻¹) p (volume.restrict (closedBall 0 R)ᶜ) := by
    constructor
    · intro h
      have hi := h.const_mul a⁻¹
      simpa only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ ha, one_mul] using hi
    · intro h
      simpa only [div_eq_mul_inv] using h.const_mul a
  rw [hscale, ← integrable_norm_rpow_iff (by fun_prop) hp0 hp_top]
  have heq : (fun z : ℂ => ‖(z^m)⁻¹‖ ^ p.toReal) =
      (fun z => ‖z‖ ^ (-((m : ℝ)*p.toReal))) := by
    funext z
    rw [norm_inv, norm_pow, Real.inv_rpow (by positivity),
      ← Real.rpow_natCast_mul (norm_nonneg z), Real.rpow_neg (norm_nonneg z)]
  rw [heq]
  simpa only [IntegrableOn, Complex.finrank_real_complex, Nat.cast_ofNat, neg_lt_neg_iff] using
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := ℂ) (mu := volume)
      (s := -((m : ℝ)*p.toReal)) hR)

/-- The translate of `memLp_div_pow_compl_closedBall_iff` to an arbitrary centre `c`. -/
theorem memLp_div_sub_pow_compl_closedBall_iff {a : ℂ} (ha : a ≠ 0) (c : ℂ) {R : ℝ}
    (hR : 0 < R) (m : ℕ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    MemLp (fun z : ℂ => a/(z - c)^m) p (volume.restrict (closedBall c R)ᶜ) ↔
      2 < (m : ℝ)*p.toReal := by
  have hpres := (measurePreserving_add_right (volume : Measure ℂ) c).restrict_preimage
    (measurableSet_closedBall (x := c) (ε := R)).compl
  have hpre : (fun z : ℂ => z + c) ⁻¹' (closedBall c R)ᶜ = (closedBall 0 R)ᶜ := by
    ext z
    simp [mem_closedBall, dist_eq_norm]
  rw [hpre] at hpres
  rw [← hpres.map_eq, (measurableEmbedding_addRight c).memLp_map_measure_iff]
  simpa [Function.comp_def] using memLp_div_pow_compl_closedBall_iff ha hR m hp0 hp_top

end TauCeti

namespace MeasureTheory.Measure

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A power of the distance to a point is not integrable for an additive Haar measure on a
nontrivial finite-dimensional space, for every real exponent: integrability near the point needs
`-finrank < p` and integrability away from it needs `p < -finrank`. -/
theorem not_integrable_norm_sub_rpow [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (p : ℝ) (b : E) : ¬ Integrable (fun x ↦ ‖x - b‖ ^ p) μ := fun hint ↦ by
  have h0 : Integrable (fun x : E ↦ ‖x‖ ^ p) μ :=
    ((measurePreserving_sub_right μ b).integrable_comp_emb
      (MeasurableEquiv.subRight b).measurableEmbedding).1 hint
  have h1 := (TauCeti.integrableOn_norm_rpow_ball_iff (E := E) (mu := μ) (s := p)
    (R := 1) one_pos).1 h0.integrableOn
  have h2 := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := μ) (s := p)
    (R := 1) one_pos).1 h0.integrableOn
  linarith

end MeasureTheory.Measure

end
end
end


/- Source TauCeti.MeasureTheory.Integral.MeanInequalities, input SHA256 64dfca3e3ecc943dbf233e69277b6717d43eaaa1ef068d2807e72bf3ce2c7edc -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/











/-!
# Variants of Hölder's inequality

For `1 ≤ p ≤ q` and `1/p + 1/r = 1 + 1/q`, and functions `k g : β → ℝ≥0∞`,

`∫⁻ k g ≤ (∫⁻ k ^ r g ^ p) ^ (1/q) (∫⁻ k ^ r) ^ (1 - 1/p) (∫⁻ g ^ p) ^ (1/p - 1/q)`.

This is the pointwise step in the proof of Young's inequality for integral kernels,
`TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq`: integrating it in the remaining
variable and applying Tonelli's theorem gives the `Lᵖ → L^q` bound for the integral operator.

The statement is in `ℝ≥0∞`, so it needs no integrability hypotheses.

For conjugate exponents `p'` and `p` and `(γ - 1) p' = q`, Hölder's inequality also bounds
`∫⁻ w ^ (γ - 1) ‖g‖ₑ` by `(∫⁻ w ^ q) ^ (1/p') ‖g‖_{Lᵖ}`. This is the step of Maz'ya's truncation
method that bounds the gradient of a power `w ^ γ` of a truncation through the `Lᵖ` norm of the
gradient of the original function.

The file also records the weighted Young inequality for a pairing,
`∫ w ⟪G, η⟫ ≤ (δ / 2) ∫ w ‖η‖² + (2 δ)⁻¹ ∫ w ‖G‖²` for a nonnegative weight `w` and `δ > 0`,
which absorbs a pairing into a coercive term in energy estimates.

On a finite measure space, a weight `0 ≤ θ ≤ K` and a function with `‖g‖ ∈ L^{2q}` satisfy

`∫ θ² ‖g‖² ≤ (K^(2q' - 1) ∫ θ)^(1/q') (∫ ‖g‖^(2q))^(1/q)`

for Hölder conjugate exponents `q, q'`, so the weighted integral is small when the mean of `θ` is
small. This is how the mean oscillation of the coefficients enters regularity estimates for
divergence-form equations.

For a product of `k` functions, the norm of its integral is at most the average of their `k`th
absolute moments. This form of the arithmetic-geometric mean inequality gives uniform bounds on
expected products without any independence assumption.

## Main declarations

* `TauCeti.lintegral_mul_le_of_inv_add_inv_eq`: the three-exponent Hölder inequality.
* `TauCeti.lintegral_ofReal_rpow_mul_eNorm_le`: Hölder's inequality for `w ^ (γ - 1) ‖g‖ₑ`.
* `TauCeti.integral_mul_inner_le`: the weighted Young inequality for a pairing.
* `TauCeti.integral_sq_mul_norm_sq_le_of_ae_le`: Hölder's inequality with a bounded weight.
* `MeasureTheory.norm_integral_prod_le_inv_card_mul_sum_integral_norm_pow`:
  the absolute-moment bound for an integral of a finite product.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  proof of Proposition 6.36.
-/

section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal InnerProductSpace

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- **Hölder's inequality for Young's exponents.** Let `1 ≤ p ≤ q` and let `r` be the exponent with
`1/p + 1/r = 1 + 1/q`. Then
`∫⁻ k g ≤ (∫⁻ k ^ r g ^ p) ^ (1/q) (∫⁻ k ^ r) ^ (1 - 1/p) (∫⁻ g ^ p) ^ (1/p - 1/q)`. -/
theorem lintegral_mul_le_of_inv_add_inv_eq {k g : β → ℝ≥0∞} (hk : AEMeasurable k ν)
    (hg : AEMeasurable g ν) {p q r : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    ∫⁻ y, k y * g y ∂ν ≤ (∫⁻ y, k y ^ r * g y ^ p ∂ν) ^ q⁻¹ * (∫⁻ y, k y ^ r ∂ν) ^ (1 - p⁻¹) *
      (∫⁻ y, g y ^ p ∂ν) ^ (p⁻¹ - q⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have ha : 0 ≤ q⁻¹ := by positivity
  have hb : 0 ≤ 1 - p⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hp)
  have hc : 0 ≤ p⁻¹ - q⁻¹ := sub_nonneg.2 (inv_anti₀ hp0 hpq)
  have hr0 : 0 < r := inv_pos.1 (by linarith [inv_pos.2 hq0])
  have hr' : q⁻¹ + (1 - p⁻¹) = r⁻¹ := by linarith
  have hkr : r * (q⁻¹ + (1 - p⁻¹)) = 1 := by rw [hr', mul_inv_cancel₀ hr0.ne']
  have hgp : p * (q⁻¹ + (p⁻¹ - q⁻¹)) = 1 := by rw [add_sub_cancel, mul_inv_cancel₀ hp0.ne']
  -- Hölder's inequality with the three exponents `1/q`, `1 - 1/p` and `1/p - 1/q`, which add up
  -- to `1`, applied to the factorization
  -- `k g = (k ^ r g ^ p) ^ (1/q) (k ^ r) ^ (1 - 1/p) (g ^ p) ^ (1/p - 1/q)`.
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := ν) Finset.univ
    (f := ![fun y => k y ^ r * g y ^ p, fun y => k y ^ r, fun y => g y ^ p])
    (p := ![q⁻¹, 1 - p⁻¹, p⁻¹ - q⁻¹])
    (fun i _ => by
      fin_cases i
      · exact (hk.pow_const r).mul (hg.pow_const p)
      · exact hk.pow_const r
      · exact hg.pow_const p)
    (by simp [Fin.sum_univ_three]; ring)
    (fun i _ => by fin_cases i <;> [exact ha; exact hb; exact hc])
  simp only [Fin.prod_univ_three, Matrix.cons_val] at h
  refine le_trans (lintegral_mono fun y => le_of_eq ?_) h
  -- The pointwise factorization: expand the powers, split the exponents of `k y` and `g y`
  -- with `hkr` and `hgp`, and regroup.
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  calc k y * g y = k y ^ (r * (q⁻¹ + (1 - p⁻¹))) * g y ^ (p * (q⁻¹ + (p⁻¹ - q⁻¹))) := by
        rw [hkr, hgp, ENNReal.rpow_one, ENNReal.rpow_one]
    _ = _ := by
        rw [mul_add, mul_add,
          ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr0.le ha) (mul_nonneg hr0.le hb),
          ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hp0.le ha) (mul_nonneg hp0.le hc)]
        ring

/-- **Hölder's inequality for a power times a norm.** If `p'` and `p` are conjugate exponents and
`(γ - 1) p' = q`, then `∫⁻ w ^ (γ - 1) ‖g‖ₑ ≤ (∫⁻ w ^ q) ^ (1/p') ‖g‖_{Lᵖ}`. -/
theorem lintegral_ofReal_rpow_mul_eNorm_le {F : Type*} [NormedAddCommGroup F] {w : β → ℝ}
    {g : β → F} (hw : AEMeasurable w ν) (hg : AEStronglyMeasurable g ν) {p : ℝ≥0∞} {γ p' q : ℝ}
    (hconj : p'.HolderConjugate p.toReal) (hγp' : (γ - 1) * p' = q) :
    ∫⁻ x, ENNReal.ofReal (w x) ^ (γ - 1) * ‖g x‖ₑ ∂ν ≤
      (∫⁻ x, ENNReal.ofReal (w x) ^ q ∂ν) ^ p'⁻¹ * eLpNorm g p ν := by
  have hp : 0 < p.toReal := zero_lt_one.trans hconj.symm.lt
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
    (f := fun x => ENNReal.ofReal (w x) ^ (γ - 1)) (g := fun x => ‖g x‖ₑ)
    ((ENNReal.measurable_ofReal.comp_aemeasurable hw).pow_const _) hg.eNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.toReal_pos_iff.1 hp).1.ne'
    (ENNReal.toReal_pos_iff.1 hp).2.ne hg]
  refine h.trans_eq ?_
  simp_rw [← ENNReal.rpow_mul, hγp', one_div]

/-- **Weighted Young inequality for a pairing.** For a nonnegative weight `w` and `δ > 0`,

`∫ w ⟪G, η⟫ ≤ (δ / 2) ∫ w ‖η‖² + (2 δ)⁻¹ ∫ w ‖G‖²`,

provided the two integrals on the right exist. -/
theorem integral_mul_inner_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {w : β → ℝ} {G η : β → F} (hw : ∀ z, 0 ≤ w z)
    (hη : Integrable (fun z ↦ w z * ‖η z‖ ^ 2) ν) (hG : Integrable (fun z ↦ w z * ‖G z‖ ^ 2) ν)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ z, w z * ⟪G z, η z⟫_ℝ ∂ν ≤
      δ / 2 * (∫ z, w z * ‖η z‖ ^ 2 ∂ν) + 1 / (2 * δ) * ∫ z, w z * ‖G z‖ ^ 2 ∂ν := by
  have i₁ := hη.const_mul (δ / 2)
  have i₂ := hG.const_mul (1 / (2 * δ))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  by_cases hi : Integrable (fun z ↦ w z * ⟪G z, η z⟫_ℝ) ν
  · refine integral_mono hi (i₁.add i₂) fun z ↦ ?_
    have h := real_inner_le_norm (G z) (η z)
    have hq : ‖G z‖ * ‖η z‖ ≤ δ / 2 * ‖η z‖ ^ 2 + 1 / (2 * δ) * ‖G z‖ ^ 2 := by
      have e : δ / 2 * ‖η z‖ ^ 2 + 1 / (2 * δ) * ‖G z‖ ^ 2 =
          (δ ^ 2 * ‖η z‖ ^ 2 + ‖G z‖ ^ 2) / (2 * δ) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (δ * ‖η z‖ - ‖G z‖)]
    have := mul_le_mul_of_nonneg_left (h.trans hq) (hw z)
    linarith
  · rw [integral_undef hi]
    exact integral_nonneg fun z ↦ by
      have := hw z
      positivity

/-- **Hölder's inequality with a bounded weight.** On a finite measure space, let `θ` be a
measurable weight with `0 ≤ θ ≤ K` almost everywhere, and let `‖g‖ ∈ L^{2q}` for a pair of Hölder
conjugate exponents `q, q'`. Then
`∫ θ² ‖g‖² ≤ (K^(2q' - 1) ∫ θ)^(1/q') (∫ ‖g‖^(2q))^(1/q)`. -/
theorem integral_sq_mul_norm_sq_le_of_ae_le {E : Type*} [NormedAddCommGroup E]
    [IsFiniteMeasure ν] {θ : β → ℝ} {g : β → E} {K q q' : ℝ} (hq : q.HolderConjugate q')
    (hθm : AEStronglyMeasurable θ ν) (hθ : ∀ᵐ x ∂ν, 0 ≤ θ x ∧ θ x ≤ K)
    (hg : MemLp g (ENNReal.ofReal (2 * q)) ν) :
    ∫ x, θ x ^ 2 * ‖g x‖ ^ 2 ∂ν ≤
      (K ^ (2 * q' - 1) * ∫ x, θ x ∂ν) ^ q'⁻¹ * (∫ x, ‖g x‖ ^ (2 * q) ∂ν) ^ q⁻¹ := by
  have hθi : Integrable θ ν := Integrable.of_bound hθm K (hθ.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2)
  -- Hölder's inequality with exponents `q'` and `q`.
  have hg2 : MemLp (fun x => ‖g x‖ ^ 2) (ENNReal.ofReal q) ν := by
    have h := hg.norm_rpow_div (ENNReal.ofReal 2)
    rw [← ENNReal.ofReal_div_of_pos two_pos, ENNReal.toReal_ofReal zero_le_two,
      show 2 * q / 2 = q by ring] at h
    simpa only [Real.rpow_two] using h
  have hθ2 : MemLp (fun x => θ x ^ 2) (ENNReal.ofReal q') ν :=
    MemLp.of_bound (hθm.pow 2) (K ^ 2) (hθ.mono fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hx.1 hx.2 2)
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg hq.symm
    (ae_of_all _ fun x => sq_nonneg (θ x)) (ae_of_all _ fun x => sq_nonneg ‖g x‖) hθ2 hg2
  -- Since `0 ≤ θ ≤ K`, `(θ²)^q' = θ^(2q' - 1) θ ≤ K^(2q' - 1) θ`.
  have hθq : ∫ x, (θ x ^ 2) ^ q' ∂ν ≤ K ^ (2 * q' - 1) * ∫ x, θ x ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (hθi.const_mul _)
      (hθ.mono fun x hx => ?_)
    have h1 : 0 < 2 * q' - 1 := by linarith [hq.symm.lt]
    calc (θ x ^ 2) ^ q' = θ x ^ (2 * q' - 1) * θ x := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1, ← Real.rpow_add_one' hx.1 (by linarith)]
          norm_num
      _ ≤ K ^ (2 * q' - 1) * θ x :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.1 hx.2 h1.le) hx.1
  have hgq : ∫ x, (‖g x‖ ^ 2) ^ q ∂ν = ∫ x, ‖g x‖ ^ (2 * q) ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  refine hHolder.trans ?_
  rw [hgq, one_div, one_div]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (integral_nonneg fun x => by positivity)
    hθq hq.symm.inv_nonneg) (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)

end TauCeti

namespace MeasureTheory

/-- For a nonempty finite set `s` of cardinality `k`, the norm of the integral of the product
over `s` is bounded by the average of the `k`th absolute moments. No independence or finiteness
of the underlying measure is needed. -/
theorem norm_integral_prod_le_inv_card_mul_sum_integral_norm_pow {Ω ι 𝕜 : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [NormedCommRing 𝕜] [NormedSpace ℝ 𝕜]
    (f : ι → Ω → 𝕜) {s : Finset ι} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, Integrable (fun x ↦ ‖f i x‖ ^ s.card) μ) :
    ‖∫ x, ∏ i ∈ s, f i x ∂μ‖ ≤
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, ∫ x, ‖f i x‖ ^ s.card ∂μ := by
  classical
  have hk : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hpoint (x : Ω) : ‖∏ i ∈ s, f i x‖ ≤
      ∑ i ∈ s, (s.card : ℝ)⁻¹ * ‖f i x‖ ^ s.card := by
    refine (Finset.norm_prod_le' s hs (fun i ↦ f i x)).trans ?_
    have h := Real.geom_mean_le_arith_mean_weighted s
      (fun _ : ι ↦ (s.card : ℝ)⁻¹)
      (fun i ↦ ‖f i x‖ ^ s.card)
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
      (by simp [hk]) (fun _ _ ↦ by positivity)
    convert h using 1
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hk,
      Real.rpow_one]
  have hbound := norm_integral_le_of_norm_le
    (integrable_finsetSum _ fun i hi ↦ (hf i hi).const_mul (s.card : ℝ)⁻¹)
    (Filter.Eventually.of_forall hpoint)
  simpa only [integral_finsetSum _ fun i hi ↦ (hf i hi).const_mul _, integral_const_mul,
    Finset.mul_sum] using hbound

end MeasureTheory

end
end


/- Source TauCeti.MeasureTheory.Measure.Typeclasses.Finite, input SHA256 00102a07cfcb3b43e7862008bb66f1f2214e5d62bb5b0053ad987fc165391326 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-!
# Criteria and interval bounds for locally finite measures

In an order with a least element whose closed intervals are compact, such as `ℝ≥0` or `ℕ`, a
locally finite measure gives finite mass to each interval `Iic a = Icc ⊥ a`. Dually, with a
greatest element, it gives finite mass to each `Ici a`. These complement Mathlib's
`MeasureTheory.measure_Icc_lt_top`.

A compact exhaustion also gives a countable criterion for local finiteness and for finiteness
on compact sets. This criterion is useful when checking these properties simultaneously
almost surely for a random measure.

## Main results

* `MeasureTheory.measure_Iic_lt_top`
* `MeasureTheory.measure_Ici_lt_top`
* `MeasureTheory.Measure.isLocallyFiniteMeasure_of_measure_Iic_lt_top`
* `MeasureTheory.Measure.isLocallyFiniteMeasure_of_measure_Ici_lt_top`
-/

section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-- A measure on a linearly ordered space is locally finite if every closed initial interval
has finite mass and strict lower rays are open. -/
theorem Measure.isLocallyFiniteMeasure_of_measure_Iic_lt_top {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [ClosedIciTopology α] [MeasurableSpace α] (μ : Measure α)
    (hfin : ∀ t : α, μ (Iic t) < ∞) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun t ↦ ?_⟩
  by_cases ht : ∃ u, t < u
  · obtain ⟨u, hu⟩ := ht
    exact ⟨Iic u, Iic_mem_nhds hu, hfin u⟩
  · exact ⟨Iic t, Filter.mem_of_superset Filter.univ_mem
      (fun u _ ↦ le_of_not_gt (fun hu ↦ ht ⟨u, hu⟩)), hfin t⟩

/-- A measure on a linearly ordered space is locally finite if every closed final interval
has finite mass and strict upper rays are open. -/
theorem Measure.isLocallyFiniteMeasure_of_measure_Ici_lt_top {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [ClosedIicTopology α] [MeasurableSpace α] (μ : Measure α)
    (hfin : ∀ t : α, μ (Ici t) < ∞) : IsLocallyFiniteMeasure μ :=
  μ.isLocallyFiniteMeasure_of_measure_Iic_lt_top (α := αᵒᵈ) hfin

/-- Scaling a locally finite measure by a finite extended nonnegative scalar preserves
local finiteness. -/
instance isLocallyFiniteMeasureSMulCoeNNReal {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] (μ : Measure α) [IsLocallyFiniteMeasure μ] (c : ℝ≥0) :
    IsLocallyFiniteMeasure ((c : ℝ≥0∞) • μ) :=
  μ.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top

variable {α : Type*} [Preorder α] [TopologicalSpace α] [CompactIccSpace α]
  {m : MeasurableSpace α} {μ : Measure α} [IsLocallyFiniteMeasure μ] {a : α}

/-- A locally finite measure gives finite mass to `Iic a` in an order with a least element whose
closed intervals are compact. -/
theorem measure_Iic_lt_top [OrderBot α] : μ (Iic a) < ∞ := by
  rw [← Icc_bot]
  exact measure_Icc_lt_top

/-- A locally finite measure gives finite mass to `Ici a` in an order with a greatest element
whose closed intervals are compact. -/
theorem measure_Ici_lt_top [OrderTop α] : μ (Ici a) < ∞ := by
  rw [← Icc_top]
  exact measure_Icc_lt_top

end MeasureTheory

namespace CompactExhaustion

open _root_.MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Local finiteness can be tested on the countably many sets of a compact exhaustion. -/
theorem isLocallyFiniteMeasure_iff (K : CompactExhaustion X) (μ : Measure X) :
    IsLocallyFiniteMeasure μ ↔ ∀ n, μ (K n) < ∞ := by
  refine ⟨fun _ n => (K.isCompact n).measure_lt_top, fun h => ⟨fun x => ?_⟩⟩
  obtain ⟨n, hn⟩ := K.exists_mem_nhds x
  exact ⟨K n, hn, h n⟩

/-- Finiteness on compact sets can be tested on any compact exhaustion. -/
theorem isFiniteMeasureOnCompacts_iff (K : CompactExhaustion X) (μ : Measure X) :
    IsFiniteMeasureOnCompacts μ ↔ ∀ n, μ (K n) < ∞ := by
  refine ⟨fun _ n => (K.isCompact n).measure_lt_top, fun h => ⟨fun s hs => ?_⟩⟩
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hs
  exact (measure_mono hn).trans_lt (h n)

end CompactExhaustion

end
end


/- Source TauCeti.MeasureTheory.Measure.Prod, input SHA256 aa92acd78b9dad9530ff8b66b737c0acf56e2a6e6a99e4846ba42c70ac7774c9 -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/









/-!
# Marginal masses and sections of product measures

For a measure `π` on `α × β` with measurable singletons, the mass that the first marginal
`π.map Prod.fst` gives to a point `x` is the sum of the masses of the points `(x, y)` of the row
over `x`, when `β` is finite, and symmetrically for the second marginal. Mathlib records this for
the extended masses (`MeasureTheory.measure_preimage_fst_singleton_eq_sum`); this file states it
for the real masses `Measure.real`. A set of zero first-marginal mass carries no mass in any
rectangle over it (`MeasureTheory.Measure.measure_prod_eq_zero_of_fst_eq_zero`). The graph
`{z | z.2 = f z.1}` of a measurable function is null for `μ.prod ν` whenever `ν` gives no mass to
points (`MeasureTheory.Measure.prod_graph_eq_zero`).
For a probability measure `μ`, the pairs with a coordinate in a set `s` have `μ.prod μ`-measure
at most `2 * μ s` (`MeasureTheory.Measure.prod_self_union_le_two_mul`). Weighting by a function
of the first coordinate commutes with taking the first marginal (`fst_withDensity`).
Projecting a measurable restriction of a product weights the first factor by the masses of
its vertical sections (`map_fst_restrict_prod_eq_withDensity`). Rectangle bounds also give
finite interval-selection masses and a local-finiteness criterion for projected restrictions
away from an initial endpoint.

If the pushforward of a product `(μ.map Z).prod ρ` along `(z, t) ↦ (z, f z t)` is the joint law of
`(Z, X)` for a nonzero finite `μ`, then `ρ` is a probability measure
(`MeasureTheory.Measure.isProbabilityMeasure_of_map_prod_eq`). If such a coding `g` has a joint law
with its base point invariant under a measurable involution `sw` of the base and the swap of the
pair, then coding at the swapped base point and swapping the output has the same joint law
(`MeasureTheory.Measure.map_prod_swap_apply_eq`).

It also records that almost every section of an almost-everywhere measurable function on a
product `μ.prod ν` is almost-everywhere measurable (`AEMeasurable.prodMk_left`), the counterpart of
Mathlib's `MeasureTheory.AEStronglyMeasurable.prodMk_left`.
For a countable first factor with measurable singletons, the converse is characterized by
`MeasureTheory.Measure.aemeasurable_uncurry_prod_iff`. Mapping an indexed family over a product
then gives a measure bind (`MeasureTheory.Measure.map_uncurry_prod_eq_bind_map`), with evaluation
specializations for function-valued and product laws.

Finally, for a measurable map `f` into an additive group, the law of `f z.1 - f z.2` under
`μ.prod μ` is symmetric (`MeasureTheory.Measure.map_neg_map_sub_prod_self`): swapping the two
identical factors negates the difference.

If the second factor has a negation-invariant law, negating the second coordinate exactly when
the first satisfies a measurable predicate preserves the product measure
(`MeasureTheory.Measure.measurePreserving_prod_skew_neg`). For real-valued coordinates, the
quotient `z.1 / z.2` has the same law as `z.1 / |z.2|` when the numerator's law is reflection
invariant (`MeasureTheory.Measure.map_div_prod_eq_map_div_abs`).

A coupling that moves almost every point by less than `r` and is carried in its second marginal
by a set `s` gives no first-marginal mass to a point at distance at least `r` from every point of
`s` (`MeasureTheory.measure_fst_singleton_eq_zero_of_ae_edist_lt`).
-/

section

open scoped ENNReal

namespace MeasureTheory.Measure

/-- Projecting a joint measure restricted to `u ×ˢ A` assigns mass `μ ((s ∩ u) ×ˢ A)`
to each measurable set `s` in the first coordinate. -/
@[simp]
theorem map_fst_restrict_prod_apply {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure (α × β)) (u : Set α) (A : Set β)
    {s : Set α} (hs : MeasurableSet s) :
    ((μ.restrict (u ×ˢ A)).map Prod.fst) s = μ ((s ∩ u) ×ˢ A) := by
  rw [map_apply measurable_fst hs, ← Set.prod_univ,
    restrict_apply (hs.prod MeasurableSet.univ)]
  simp only [Set.prod_inter_prod, Set.univ_inter]

/-- The mass of a rectangle under a product measure is bounded by the product of its masses,
without measurability or s-finiteness assumptions. -/
theorem prod_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (s : Set α) (t : Set β) :
    μ.prod ν (s ×ˢ t) ≤ μ s * ν t := by
  by_cases hν : SFinite ν
  · let := hν
    exact le_of_eq (prod_prod s t)
  · simp [prod_eq_zero_of_not_sfinite hν]

/-- A bounded right-closed interval paired with a finite-mass selection has finite product
mass when the first measure is locally finite. The second measure need not be s-finite. -/
theorem prod_Ioc_prod_lt_top {α β : Type*} [Preorder α] [TopologicalSpace α]
    [CompactIccSpace α] [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsLocallyFiniteMeasure μ] (ν : Measure β)
    {A : Set β} (hνA : ν A ≠ ∞) (a b : α) : (μ.prod ν) (Set.Ioc a b ×ˢ A) < ∞ :=
  (prod_prod_le μ ν _ _).trans_lt (ENNReal.mul_lt_top measure_Ioc_lt_top hνA.lt_top)

/-- A rectangle consisting of a bounded right-closed interval and a singleton has finite mass
under any measure finite on compact sets. -/
theorem measure_Ioc_prod_singleton_lt_top {α β : Type*} [Preorder α]
    [TopologicalSpace α] [CompactIccSpace α] [MeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] (μ : Measure (α × β))
    [IsFiniteMeasureOnCompacts μ] (y : β) (a b : α) : μ (Set.Ioc a b ×ˢ {y}) < ∞ :=
  (measure_mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Subset.rfl)).trans_lt
    (isCompact_Icc.prod isCompact_singleton).measure_lt_top

/-- A projected restriction above an endpoint is locally finite if all its bounded
right-closed windows have finite mass. No finiteness at the excluded endpoint is needed. -/
theorem isLocallyFiniteMeasure_map_fst_restrict_Ioi_prod {α β : Type*} [LinearOrder α]
    [TopologicalSpace α] [ClosedIciTopology α] [ClosedIicTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) (a : α) (A : Set β)
    (hfin : ∀ t : α, μ (Set.Ioc a t ×ˢ A) < ∞) :
    IsLocallyFiniteMeasure ((μ.restrict (Set.Ioi a ×ˢ A)).map Prod.fst) := by
  apply Measure.isLocallyFiniteMeasure_of_measure_Iic_lt_top
  intro t
  rw [map_fst_restrict_prod_apply _ _ _ measurableSet_Iic,
    Set.inter_comm (Set.Iic t), Set.Ioi_inter_Iic]
  exact hfin t

/-- A first marginal is locally finite when the joint measure is locally finite and the
second space is compact. -/
theorem isLocallyFiniteMeasure_map_fst {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [TopologicalSpace α] [TopologicalSpace β] [OpensMeasurableSpace α]
    [CompactSpace β] (μ : Measure (α × β))
    [IsLocallyFiniteMeasure μ] : IsLocallyFiniteMeasure (μ.map Prod.fst) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨W, hW, hWo, hWfin⟩ :=
    (isCompact_singleton (x := x)).prod isCompact_univ |>.exists_open_superset_measure_lt_top μ
  obtain ⟨u, v, huo, _, hxu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hWo hW
  refine ⟨u, huo.mem_nhds (hxu (Set.mem_singleton x)), ?_⟩
  rw [map_apply measurable_fst huo.measurableSet, ← Set.prod_univ]
  exact (measure_mono ((Set.prod_mono Set.Subset.rfl hv).trans huv)).trans_lt hWfin

/-- Projecting the part of a product measure in a measurable set gives the first measure
weighted by the masses of the vertical sections. Only the second factor must be s-finite. -/
theorem map_fst_restrict_prod_eq_withDensity {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite ν]
    {A : Set (α × β)} (hA : MeasurableSet A) :
    ((μ.prod ν).restrict A).map Prod.fst =
      μ.withDensity (fun x ↦ ν (Prod.mk x ⁻¹' A)) := by
  ext s hs
  rw [map_apply measurable_fst hs, restrict_apply (measurable_fst hs),
    prod_apply ((measurable_fst hs).inter hA), withDensity_apply _ hs,
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s <;> simp [Set.preimage, hx]

/-- Weighting a joint measure by a function of its first coordinate weights its first marginal
by the same function. The weight only needs to be almost everywhere measurable for the first
marginal, and no finiteness assumption is needed. -/
@[simp]
theorem fst_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) {f : α → ℝ≥0∞} (hf : AEMeasurable f ρ.fst) :
    (ρ.withDensity (fun p ↦ f p.1)).fst = ρ.fst.withDensity f := by
  ext s hs
  have hfs : AEMeasurable f ((ρ.restrict (Prod.fst ⁻¹' s)).map Prod.fst) := by
    rw [← restrict_map measurable_fst hs]
    exact hf.restrict
  rw [fst_apply hs, withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs, fst,
    restrict_map measurable_fst hs, lintegral_map' hfs measurable_fst.aemeasurable]

/-- A weight on the first marginal with finite integral makes the weighted joint measure
finite. -/
theorem isFiniteMeasure_withDensity_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) {f : α → ℝ≥0∞} (hf : AEMeasurable f ρ.fst)
    (hint : ∫⁻ x, f x ∂ρ.fst ≠ ∞) :
    IsFiniteMeasure (ρ.withDensity (fun p ↦ f p.1)) :=
  isFiniteMeasure_withDensity <| by
    rwa [fst, lintegral_map' hf measurable_fst.aemeasurable] at hint

/-- A set of zero first-marginal mass carries no mass in any rectangle over it: if
`σ.fst t = 0`, then `σ (t ×ˢ s) = 0` for every `s`. Neither set needs to be measurable. -/
theorem measure_prod_eq_zero_of_fst_eq_zero {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (σ : Measure (α × β)) {t : Set α} (ht : σ.fst t = 0) (s : Set β) :
    σ (t ×ˢ s) = 0 :=
  measure_mono_null (Set.prod_subset_preimage_fst t s)
    (preimage_null_of_map_null measurable_fst.aemeasurable ht)

/-- The graph of a measurable function is null for a product measure whose second factor gives
no mass to points, since each vertical section of the graph is a single point. No
sigma-finiteness assumption is needed. -/
theorem prod_graph_eq_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableEq β] {μ : Measure α} {ν : Measure β} [NullSingletonClass ν] {f : α → β}
    (hf : Measurable f) : μ.prod ν {z : α × β | z.2 = f z.1} = 0 :=
  measure_prod_null_of_ae_null (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))
    (Filter.Eventually.of_forall fun x ↦ by simp)

/-- For a probability measure `μ` and any set `s`, the pairs having a first or a second coordinate
in `s` have `μ.prod μ`-measure at most twice `μ s`. No measurability is needed. -/
theorem prod_self_union_le_two_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) :
    (μ.prod μ) ((s ×ˢ (Set.univ : Set α)) ∪ ((Set.univ : Set α) ×ˢ s)) ≤ 2 * μ s := by
  calc _ ≤ (μ.prod μ) (s ×ˢ (Set.univ : Set α)) + (μ.prod μ) ((Set.univ : Set α) ×ˢ s) :=
        measure_union_le _ _
    _ = μ s + μ s := by
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
    _ = 2 * μ s := (two_mul _).symm

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
  [MeasurableSingletonClass β] {π : Measure (α × β)}

/-- The real mass of a point under the first marginal of a measure on `α × β`, with `β` finite, is
the sum of the real masses of the points of its row. -/
theorem map_fst_real_singleton [Fintype β] (x : α)
    (h : ∀ y, π {(x, y)} ≠ ∞ := by finiteness) :
    (π.map Prod.fst).real {x} = ∑ y, π.real {(x, y)} := by
  rw [map_measureReal_apply measurable_fst (measurableSet_singleton x), measureReal_def,
    measure_preimage_fst_singleton_eq_sum, ENNReal.toReal_sum fun y _ ↦ h y]
  simp_rw [measureReal_def]

/-- The real mass of a point under the second marginal of a measure on `α × β`, with `α` finite,
is the sum of the real masses of the points of its column. -/
theorem map_snd_real_singleton [Fintype α] (y : β)
    (h : ∀ x, π {(x, y)} ≠ ∞ := by finiteness) :
    (π.map Prod.snd).real {y} = ∑ x, π.real {(x, y)} := by
  rw [map_measureReal_apply measurable_snd (measurableSet_singleton y), measureReal_def,
    measure_preimage_snd_singleton_eq_sum, ENNReal.toReal_sum fun x _ ↦ h x]
  simp_rw [measureReal_def]

/-- The law of the difference `f z.1 - f z.2` of two coordinates of a product measure `μ.prod μ`
is symmetric: swapping the two identical factors negates the difference. No finiteness
assumption on `μ` is needed. -/
theorem map_neg_map_sub_prod_self {γ G : Type*} [MeasurableSpace γ] [MeasurableSpace G]
    [AddGroup G] [MeasurableNeg G] [MeasurableSub₂ G] (μ : Measure γ) {f : γ → G}
    (hf : Measurable f) :
    ((μ.prod μ).map fun z => f z.1 - f z.2).map Neg.neg =
      (μ.prod μ).map fun z => f z.1 - f z.2 := by
  -- The product with a measure that is not s-finite is zero.
  by_cases hμ : SFinite μ
  swap
  · simp [prod_eq_zero_of_not_sfinite hμ]
  rw [map_map measurable_neg (by fun_prop)]
  conv_lhs => rw [← prod_swap]
  rw [map_map (measurable_neg.comp (by fun_prop)) measurable_swap]
  congr 1
  funext z
  simp

/-- Negating the second coordinate exactly when the first satisfies a measurable predicate `p`
preserves the product of a measure with a negation-invariant measure, because every fibre
transformation preserves the second measure. No finiteness assumption is needed. -/
theorem measurePreserving_prod_skew_neg {α G : Type*} [MeasurableSpace α] [MeasurableSpace G]
    [Neg G] [MeasurableNeg G] {μ : Measure α} {ν : Measure G} {p : α → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) (hν : ν.map (fun y : G ↦ -y) = ν) :
    MeasurePreserving (fun z : α × G ↦ (z.1, if p z.1 then -z.2 else z.2))
      (μ.prod ν) (μ.prod ν) := by
  have hmeas : Measurable fun z : α × G ↦ (z.1, if p z.1 then -z.2 else z.2) :=
    measurable_fst.prodMk (Measurable.ite (measurable_fst hp) measurable_snd.neg measurable_snd)
  refine ⟨hmeas, ?_⟩
  -- The product with a measure that is not s-finite is zero.
  by_cases hsf : SFinite ν
  swap
  · simp [prod_eq_zero_of_not_sfinite hsf]
  ext s hs
  rw [map_apply hmeas hs, prod_apply (hmeas hs), prod_apply hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : p x
  · have hset : Prod.mk x ⁻¹' (fun z : α × G ↦ (z.1, if p z.1 then -z.2 else z.2)) ⁻¹' s =
        (fun y : G ↦ -y) ⁻¹' (Prod.mk x ⁻¹' s) := by
      ext y
      simp [hx]
    rw [hset, ← Measure.map_apply measurable_neg (measurable_prodMk_left hs), hν]
  · congr 1 with y
    simp [hx]

/-- The quotient of independent coordinates, the numerator having a reflection-invariant law, has
the same law as the quotient by the absolute value of the denominator. Only the numerator's law
must be s-finite. -/
theorem map_div_prod_eq_map_div_abs {μ ν : Measure ℝ} [SFinite μ]
    (hμ : μ.map (fun x : ℝ ↦ -x) = μ) :
    ((μ.prod ν).map fun z : ℝ × ℝ ↦ z.1 / z.2) =
      (μ.prod ν).map fun z : ℝ × ℝ ↦ z.1 / |z.2| := by
  -- The product with a measure that is not s-finite is zero.
  by_cases hν : SFinite ν
  swap
  · simp [prod_eq_zero_of_not_sfinite hν]
  let twist : ℝ × ℝ → ℝ × ℝ := fun z ↦ (if z.2 < 0 then -z.1 else z.1, z.2)
  -- Conjugating the skew map by coordinate swaps reflects the numerator exactly when the
  -- denominator is negative.
  have htwist : MeasurePreserving twist (μ.prod ν) (μ.prod ν) :=
    measurePreserving_swap.comp
      ((measurePreserving_prod_skew_neg (measurableSet_lt measurable_id measurable_const)
        hμ).comp measurePreserving_swap)
  calc
    (μ.prod ν).map (fun z : ℝ × ℝ ↦ z.1 / z.2)
        = ((μ.prod ν).map twist).map (fun z : ℝ × ℝ ↦ z.1 / z.2) := by rw [htwist.map_eq]
    _ = (μ.prod ν).map fun z : ℝ × ℝ ↦ z.1 / |z.2| := by
      rw [map_map (by fun_prop) htwist.measurable]
      congr 1 with z
      obtain hz | hz := lt_or_ge z.2 0
      · simp [twist, hz, abs_of_neg hz, neg_div, div_neg]
      · simp [twist, hz.not_gt, abs_of_nonneg hz]

open scoped symmDiff in
/-- Swapping the coordinates of an approximant of a swap-invariant set does not change the
measure of the symmetric difference. -/
theorem measure_symmDiff_preimage_swap_of_preimage_swap_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u s : Set (X × X)} (hsymm : Prod.swap ⁻¹' s = s) :
    (μ.prod μ) ((Prod.swap ⁻¹' u) ∆ s) = (μ.prod μ) (u ∆ s) := by
  -- The product with a measure that is not s-finite is zero.
  by_cases hμ : SFinite μ
  swap
  · simp [prod_eq_zero_of_not_sfinite hμ]
  calc
    (μ.prod μ) ((Prod.swap ⁻¹' u) ∆ s) = (μ.prod μ) (Prod.swap ⁻¹' (u ∆ s)) := by
      rw [Set.preimage_symmDiff, hsymm]
    _ = (μ.prod μ) (u ∆ s) :=
      (measurePreserving_swap (μ := μ) (ν := μ)).measure_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding _

/-- If a randomization `f` realizes a nonzero finite law, its noise is a probability measure. -/
theorem isProbabilityMeasure_of_map_prod_eq {Ω β δ ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace δ] [MeasurableSpace ξ] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {X : Ω → β} {Z : Ω → δ} (hZ : Measurable Z) (hX : Measurable X)
    {ρ : Measure ξ} {f : δ → ξ → β} (hf : Measurable (Function.uncurry f))
    (hfX : ((μ.map Z).prod ρ).map (fun p => (p.1, f p.1 p.2)) = μ.map fun ω => (Z ω, X ω)) :
    IsProbabilityMeasure ρ := by
  have h := congrArg (fun m => m Set.univ) hfX
  have hF : Measurable (fun p : δ × ξ => (p.1, f p.1 p.2)) := measurable_fst.prodMk hf
  simp only [Measure.map_apply hF MeasurableSet.univ, Set.preimage_univ,
    Measure.map_apply (hZ.prodMk hX) MeasurableSet.univ] at h
  have hμu : μ Set.univ ≠ 0 := by simpa using hμ
  by_cases hs : SFinite ρ
  · have hprod := Measure.prod_prod (μ := μ.map Z) (ν := ρ) Set.univ Set.univ
    rw [Set.univ_prod_univ, Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ] at hprod
    rw [hprod] at h
    refine ⟨(ENNReal.mul_right_inj hμu (measure_ne_top _ _)).1 ?_⟩
    rw [mul_one]
    exact h
  · rw [Measure.prod_eq_zero_of_not_sfinite hs, FunLike.coe_zero, Pi.zero_apply] at h
    exact absurd h.symm hμu

/-- **Swapping the output and the context of a swap-invariant coding.** Let `sw` be a measurable
involution preserving a measure `L`, and let `g` code a pair from a point of the base and a point
of a second space carrying a measure `ν`. If the joint law of the base point and the coded pair
under `L.prod ν` is invariant under `sw` on the base point and the swap of the pair, then coding at
the swapped base point and swapping the output gives the same joint law as the coding itself. -/
theorem map_prod_swap_apply_eq {Z Y β : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSpace β] {sw : Z → Z} (hsw : Measurable sw) (hsw₂ : ∀ z, sw (sw z) = z)
    {L : Measure Z} (hL : L.map sw = L) {ν : Measure Y} {g : Z → Y → β × β}
    (hg : Measurable (Function.uncurry g))
    (hJ : ((L.prod ν).map (fun p => (p.1, g p.1 p.2))).map (Prod.map sw Prod.swap) =
      (L.prod ν).map (fun p => (p.1, g p.1 p.2))) :
    (L.prod ν).map (fun p => (p.1, (g (sw p.1) p.2).swap)) =
      (L.prod ν).map (fun p => (p.1, g p.1 p.2)) := by
  -- A product with a measure that is not s-finite is zero.
  by_cases hν : SFinite ν
  swap
  · simp [prod_eq_zero_of_not_sfinite hν]
  have hg' : Measurable (Function.uncurry fun z s => (g (sw z) s).swap) :=
    measurable_swap.comp (hg.comp (hsw.prodMap measurable_id))
  have hfun : (fun p : Z × Y => (p.1, (g (sw p.1) p.2).swap)) ∘ Prod.map sw id =
      Prod.map sw Prod.swap ∘ fun p => (p.1, g p.1 p.2) := by
    funext p
    simp [hsw₂]
  have hF : Measurable fun p : Z × Y => (p.1, g p.1 p.2) := measurable_fst.prodMk hg
  have hF' : Measurable fun p : Z × Y => (p.1, (g (sw p.1) p.2).swap) :=
    measurable_fst.prodMk hg'
  conv_lhs => rw [← hL, ← Measure.map_id (μ := ν),
    Measure.map_prod_map _ _ hsw measurable_id,
    Measure.map_map hF' (hsw.prodMap measurable_id), hfun,
    ← Measure.map_map (hsw.prodMap measurable_swap) hF, hJ]

end MeasureTheory.Measure

namespace MeasureTheory

/-- A coupling `π` that moves almost every point by less than `r` and is carried in its second
marginal by a set `s` has no first-marginal mass at a point `a` lying at distance at least `r`
from every point of `s`. -/
theorem measure_fst_singleton_eq_zero_of_ae_edist_lt {α : Type*} [PseudoEMetricSpace α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {π : Measure (α × α)} {r : ℝ≥0∞}
    {s : Set α} {a : α} (hdist : ∀ᵐ z ∂π, edist z.1 z.2 < r) (hsnd : ∀ᵐ z ∂π, z.2 ∈ s)
    (ha : ∀ x ∈ s, r ≤ edist a x) : π.fst {a} = 0 := by
  rw [Measure.fst_apply (MeasurableSet.singleton _), measure_eq_zero_iff_ae_notMem]
  filter_upwards [hdist, hsnd] with z hzdist hzs hz
  exact (not_lt_of_ge (ha _ hzs)) ((Set.mem_singleton_iff.mp hz) ▸ hzdist)

end MeasureTheory

/-- Almost every section of an almost-everywhere measurable function on `μ.prod ν` is
almost-everywhere measurable. This is the counterpart for `AEMeasurable` of
`MeasureTheory.AEStronglyMeasurable.prodMk_left`. -/
theorem AEMeasurable.prodMk_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β}
    [MeasureTheory.SFinite ν] {f : α × β → γ} (hf : AEMeasurable f (μ.prod ν)) :
    ∀ᵐ x ∂μ, AEMeasurable (fun y ↦ f (x, y)) ν := by
  filter_upwards [MeasureTheory.Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with x hx
  exact ⟨_, hf.measurable_mk.comp measurable_prodMk_left, hx⟩

namespace MeasureTheory.Measure

variable {I A B : Type*} [MeasurableSpace I] [MeasurableSpace A] [MeasurableSpace B]

/-- An indexed family over a countable measurable space is a.e. measurable for a product measure
exactly when every component carried by the first measure is a.e. measurable. -/
theorem aemeasurable_uncurry_prod_iff [Countable I] [MeasurableSingletonClass I]
    (μ : Measure I) (ρ : Measure A) [SFinite ρ] {f : I → A → B} :
    AEMeasurable (Function.uncurry f) (μ.prod ρ) ↔
      ∀ i, μ {i} ≠ 0 → AEMeasurable (f i) ρ := by
  constructor
  · intro hf
    exact ae_iff_of_countable.1 hf.prodMk_left
  · intro hf
    rw [← Measure.sum_smul_dirac μ, Measure.prod_sum_left]
    apply AEMeasurable.sum_measure
    intro i
    rw [Measure.prod_smul_left]
    by_cases hi : μ {i} = 0
    · simp [hi]
    · apply AEMeasurable.smul_measure
      rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left i).aemeasurable_map_iff]
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using hf i hi

/-- Mapping a product measure by an almost-everywhere measurable indexed family gives the bind of
the component pushforwards. -/
theorem map_uncurry_prod_eq_bind_map (μ : Measure I) (ρ : Measure A) [SFinite ρ]
    {f : I → A → B} (hf : AEMeasurable (Function.uncurry f) (μ.prod ρ)) :
    (μ.prod ρ).map (Function.uncurry f) = μ.bind (fun i ↦ ρ.map (f i)) := by
  rw [Measure.prod_eq_of_sfinite] at hf ⊢
  rw [Measure.map_bind Measurable.map_prodMk_left.aemeasurable hf]
  apply Measure.bind_congr_right
  filter_upwards [Measurable.map_prodMk_left.aemeasurable.ae_of_bind hf] with i hi
  rw [hi.map_map_of_aemeasurable measurable_prodMk_left.aemeasurable]
  simp only [Function.comp_def, Function.uncurry_apply_pair]

/-- Mapping a product by evaluation gives the bind of the coordinate pushforwards. -/
theorem map_eval_prod_eq_bind_map [Countable I] [MeasurableSingletonClass I]
    (μ : Measure I) (ρ : Measure (I → B)) [SFinite ρ] :
    (μ.prod ρ).map (fun z ↦ z.2 z.1) = μ.bind (fun i ↦ ρ.map (Function.eval i)) := by
  simpa only [Function.uncurry_def, Function.eval] using
    map_uncurry_prod_eq_bind_map μ ρ
      ((aemeasurable_uncurry_prod_iff μ ρ).2 fun i _ ↦
        (measurable_pi_apply i).aemeasurable)

/-- Mapping a mixing law times a finite product probability law by evaluation gives the bind of
the component laws. -/
theorem map_eval_prod_pi_eq_bind [Fintype I] [MeasurableSingletonClass I]
    (μ : Measure I) (K : I → Measure B) [∀ i, IsProbabilityMeasure (K i)] :
    (μ.prod (Measure.pi K)).map (fun z ↦ z.2 z.1) = μ.bind K := by
  rw [map_eval_prod_eq_bind_map]
  apply Measure.bind_congr_right
  exact ae_of_all _ fun i ↦ (measurePreserving_eval K i).map_eq

end MeasureTheory.Measure

end
end


/- Source TauCeti.MeasureTheory.Integral.SchurTest, input SHA256 0c5cfcc395fb7b3768fe571b723d5261e912ffb813072a3ad03ac4eea6a1ebbd -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/










/-!
# Schur's test and Young's inequality for integral operators

Let `k : α → β → ℝ≥0∞` be an a.e. measurable kernel whose row integrals `∫⁻ y, k x y ∂ν` are
at most `A` and whose column integrals `∫⁻ x, k x y ∂μ` are at most `B`. Then, for `1 ≤ p`, the
integral operator `g ↦ (x ↦ ∫⁻ y, k x y * g y ∂ν)` satisfies

`∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ p ∂μ ≤ A ^ (p - 1) * B * ∫⁻ y, g y ^ p ∂ν`.

When `A` and `B` are finite, this says that it maps `Lᵖ(ν)` to `Lᵖ(μ)` with norm at most
`A ^ (1 - 1/p) * B ^ (1/p)`; `TauCeti.eLpNorm_lintegral_mul_le` states this for `1 ≤ p ≤ ∞`,
where for `p = ∞` only the row bound is used. For a translation-invariant kernel
`k x y = K (x - y)` with `K` integrable this is Young's inequality for convolution with an `L¹`
function; a typical use is for weakly singular kernels such as `‖x - y‖ ^ (1 - n)` restricted to
a bounded set, which bound Riesz potentials in `Lᵖ`.

More generally, for `1 ≤ p ≤ q` and `1/p + 1/r = 1 + 1/q`, bounds `A` and `B` on the row and
column integrals of `k ^ r` give

`∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ q ∂μ ≤ A ^ (q (1 - 1/p)) * B * (∫⁻ y, g y ^ p ∂ν) ^ (q / p)`,

so that the operator maps `Lᵖ(ν)` to `L^q(μ)` with norm at most `A ^ (1 - 1/p) * B ^ (1/q)`. This
is the form needed for operators which improve integrability, such as Riesz potentials on sets
of finite measure. Schur's test is the case `p = q`, `r = 1`.

The proof writes `k g = (k ^ r g ^ p) ^ (1/q) (k ^ r) ^ (1 - 1/p) (g ^ p) ^ (1/p - 1/q)`, applies
Hölder's inequality with these three exponents for each fixed `x`
(`TauCeti.lintegral_mul_le_of_inv_add_inv_eq`), and then exchanges the order of integration by
Tonelli's theorem.

The statements are in `ℝ≥0∞`, so they need no integrability hypotheses, and the bounds on the row
and column integrals are only required almost everywhere.

## Main declarations

* `TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq`: Young's inequality for integral
  kernels.
* `TauCeti.lintegral_rpow_lintegral_mul_le`: Schur's test.
* `TauCeti.eLpNorm_lintegral_mul_le`: Schur's test as an `Lᵖ` bound, including `p = ∞`.
* `TauCeti.rpow_one_sub_toReal_inv_mul_rpow_toReal_inv_lt_top`: the constant
  `A ^ (1 - 1/p) * B ^ (1/p)` of this bound is finite for finite `A` and `B`.
* `TauCeti.memLp_lintegral_mul`: hence the kernel maps `Lᵖ` to `Lᵖ` for finite `A` and `B`.
* `TauCeti.lintegral_lintegral_mul_mul_le`: Schur's test for the bilinear form
  `∫∫ f(x) k(x, y) g(y)`, bounded by `‖f‖_p ‖g‖_q` for Hölder conjugate `p` and `q`.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  Theorem 6.18 and Proposition 6.36.
-/

section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal NNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- Young's inequality for integral kernels for a jointly measurable kernel; see
`TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq` for the a.e. measurable case. -/
private theorem lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq_of_measurable
    [SFinite μ] [SFinite ν]
    {k : α → β → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {g : β → ℝ≥0∞}
    (hg : AEMeasurable g ν) {p q r : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hr : p⁻¹ + r⁻¹ = 1 + q⁻¹)
    {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂μ, ∫⁻ y, k x y ^ r ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y ^ r ∂μ ≤ B) :
    ∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ q ∂μ ≤
      A ^ (q * (1 - p⁻¹)) * B * (∫⁻ y, g y ^ p ∂ν) ^ (q / p) := by
  have hq0 : 0 < q := by linarith
  have hc : 0 ≤ p⁻¹ - q⁻¹ := sub_nonneg.2 (inv_anti₀ (by linarith) hpq)
  have hky : ∀ y, Measurable fun x => k x y := fun y => hk.comp measurable_prodMk_right
  set G := ∫⁻ y, g y ^ p ∂ν
  -- Hölder's inequality for each fixed `x`, then Tonelli's theorem.
  have hrow : ∀ x, ∫⁻ y, k x y * g y ∂ν ≤ (∫⁻ y, k x y ^ r * g y ^ p ∂ν) ^ q⁻¹ *
      (∫⁻ y, k x y ^ r ∂ν) ^ (1 - p⁻¹) * G ^ (p⁻¹ - q⁻¹) := fun x =>
    lintegral_mul_le_of_inv_add_inv_eq (hk.comp measurable_prodMk_left).aemeasurable hg hp hpq hr
  have hjoint : AEMeasurable (Function.uncurry fun x y => k x y ^ r * g y ^ p) (μ.prod ν) :=
    (hk.pow_const r).aemeasurable.mul (hg.pow_const p).comp_snd
  calc
    ∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ q ∂μ
        ≤ ∫⁻ x, A ^ (q * (1 - p⁻¹)) * G ^ (q * (p⁻¹ - q⁻¹)) *
            ∫⁻ y, k x y ^ r * g y ^ p ∂ν ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hA] with x hx
      calc
        _ ≤ ((∫⁻ y, k x y ^ r * g y ^ p ∂ν) ^ q⁻¹ * (∫⁻ y, k x y ^ r ∂ν) ^ (1 - p⁻¹) *
              G ^ (p⁻¹ - q⁻¹)) ^ q := ENNReal.rpow_le_rpow (hrow x) hq0.le
        _ = (∫⁻ y, k x y ^ r * g y ^ p ∂ν) * (∫⁻ y, k x y ^ r ∂ν) ^ (q * (1 - p⁻¹)) *
              G ^ (q * (p⁻¹ - q⁻¹)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one, mul_comm (1 - p⁻¹), mul_comm (p⁻¹ - q⁻¹)]
        _ ≤ (∫⁻ y, k x y ^ r * g y ^ p ∂ν) * A ^ (q * (1 - p⁻¹)) * G ^ (q * (p⁻¹ - q⁻¹)) := by
          have := mul_nonneg hq0.le (sub_nonneg.2 (inv_le_one_of_one_le₀ hp))
          gcongr
        _ = _ := by ring
    _ = A ^ (q * (1 - p⁻¹)) * G ^ (q * (p⁻¹ - q⁻¹)) *
          ∫⁻ y, ∫⁻ x, k x y ^ r * g y ^ p ∂μ ∂ν := by
      have hmeas : AEMeasurable (fun x => ∫⁻ y, k x y ^ r * g y ^ p ∂ν) μ :=
        hjoint.lintegral_prod_right'
      rw [lintegral_const_mul'' _ hmeas, lintegral_lintegral_swap hjoint]
    _ = A ^ (q * (1 - p⁻¹)) * G ^ (q * (p⁻¹ - q⁻¹)) *
          ∫⁻ y, (∫⁻ x, k x y ^ r ∂μ) * g y ^ p ∂ν := by
      simp_rw [lintegral_mul_const _ ((hky _).pow_const r)]
    _ ≤ A ^ (q * (1 - p⁻¹)) * G ^ (q * (p⁻¹ - q⁻¹)) * ∫⁻ y, B * g y ^ p ∂ν := by
      gcongr 1
      refine lintegral_mono_ae ?_
      filter_upwards [hB] with y hy
      gcongr
    _ = A ^ (q * (1 - p⁻¹)) * B * G ^ (q / p) := by
      rw [lintegral_const_mul'' _ (hg.pow_const p),
        show q / p = q * (p⁻¹ - q⁻¹) + 1 by field_simp; ring,
        ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hq0.le hc) zero_le_one, ENNReal.rpow_one]
      ring

/-- **Young's inequality for integral kernels.** Let `1 ≤ p ≤ q` and let `r` be the exponent with
`1/p + 1/r = 1 + 1/q`. If the `r`-th powers of the kernel `k` have row integrals
`∫⁻ y, k x y ^ r ∂ν` at most `A` for almost every `x` and column integrals `∫⁻ x, k x y ^ r ∂μ`
at most `B` for almost every `y`, then the integral operator with kernel `k` satisfies
`∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ q ∂μ ≤ A ^ (q (1 - 1/p)) * B * (∫⁻ y, g y ^ p ∂ν) ^ (q / p)`.

The kernel need only be a.e. measurable: the proof applies the measurable case to a measurable
modification of `k`, which agrees with `k` on almost every row and on almost every column.
For `p = q` this is Schur's test, `TauCeti.lintegral_rpow_lintegral_mul_le`. -/
theorem lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq [SFinite μ] [SFinite ν]
    {k : α → β → ℝ≥0∞} (hk : AEMeasurable (Function.uncurry k) (μ.prod ν)) {g : β → ℝ≥0∞}
    (hg : AEMeasurable g ν) {p q r : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hr : p⁻¹ + r⁻¹ = 1 + q⁻¹)
    {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂μ, ∫⁻ y, k x y ^ r ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y ^ r ∂μ ≤ B) :
    ∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ q ∂μ ≤
      A ^ (q * (1 - p⁻¹)) * B * (∫⁻ y, g y ^ p ∂ν) ^ (q / p) := by
  set k' : α → β → ℝ≥0∞ := Function.curry (hk.mk _)
  have hrow : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, k x y = k' x y := Measure.ae_ae_of_ae_prod hk.ae_eq_mk
  have hcol : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, k x y = k' x y := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hk.ae_eq_mk)
  have h := lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq_of_measurable (k := k')
    hk.measurable_mk hg hp hpq hr
    (by
      filter_upwards [hA, hrow] with x hx hx'
      rwa [lintegral_congr_ae (hx'.mono fun y hy ↦ by rw [hy])] at hx)
    (by
      filter_upwards [hB, hcol] with y hy hy'
      rwa [lintegral_congr_ae (hy'.mono fun x hx ↦ by rw [hx])] at hy)
  refine le_of_eq_of_le (lintegral_congr_ae ?_) h
  filter_upwards [hrow] with x hx
  rw [lintegral_congr_ae (hx.mono fun y hy ↦ by rw [hy])]

/-- **Schur's test.** If the kernel `k` has row integrals `∫⁻ y, k x y ∂ν` at most `A` for almost
every `x` and column integrals `∫⁻ x, k x y ∂μ` at most `B` for almost every `y`, then for
`1 ≤ p` the integral operator with kernel `k` satisfies
`∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ p ∂μ ≤ A ^ (p - 1) * B * ∫⁻ y, g y ^ p ∂ν`. -/
theorem lintegral_rpow_lintegral_mul_le [SFinite μ] [SFinite ν] {k : α → β → ℝ≥0∞}
    (hk : AEMeasurable (Function.uncurry k) (μ.prod ν)) {g : β → ℝ≥0∞} (hg : AEMeasurable g ν)
    {p : ℝ} (hp : 1 ≤ p) {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂μ, ∫⁻ y, k x y ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y ∂μ ≤ B) :
    ∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ p ∂μ ≤ A ^ (p - 1) * B * ∫⁻ y, g y ^ p ∂ν := by
  have h := lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq (r := 1) hk hg hp le_rfl
    (by rw [inv_one, add_comm]) (by simpa only [ENNReal.rpow_one] using hA)
    (by simpa only [ENNReal.rpow_one] using hB)
  rwa [mul_one_sub, mul_inv_cancel₀ (by linarith), div_self (by linarith), ENNReal.rpow_one] at h

/-- For finite `A` and `B`, the constant `A ^ (1 - 1/p) * B ^ (1/p)` of Schur's test is the
coercion of the same expression in `ℝ≥0`. -/
theorem coe_rpow_one_sub_toReal_inv_mul_rpow_toReal_inv {p : ℝ≥0∞} (hp : 1 ≤ p) (A B : ℝ≥0) :
    ((A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ : ℝ≥0) : ℝ≥0∞) =
      (A : ℝ≥0∞) ^ (1 - p.toReal⁻¹) * (B : ℝ≥0∞) ^ p.toReal⁻¹ := by
  have h₀ : 0 ≤ 1 - p.toReal⁻¹ := by
    simpa only [one_div] using ENNReal.one_sub_one_div_toReal_nonneg hp
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ h₀,
    ENNReal.coe_rpow_of_nonneg _ (by positivity)]

/-- The constant `A ^ (1 - 1/p) * B ^ (1/p)` of Schur's test is finite for finite `A` and `B`. -/
theorem rpow_one_sub_toReal_inv_mul_rpow_toReal_inv_lt_top {p : ℝ≥0∞} (hp : 1 ≤ p)
    (A B : ℝ≥0) : (A : ℝ≥0∞) ^ (1 - p.toReal⁻¹) * (B : ℝ≥0∞) ^ p.toReal⁻¹ < ∞ :=
  coe_rpow_one_sub_toReal_inv_mul_rpow_toReal_inv hp A B ▸ ENNReal.coe_lt_top

/-- **Schur's test** as an `Lᵖ` bound: if the kernel `k` has row integrals `∫⁻ y, k x y ∂ν` at
most `A` for almost every `x` and column integrals `∫⁻ x, k x y ∂μ` at most `B` for almost every
`y`, then for `1 ≤ p ≤ ∞`,
`‖x ↦ ∫⁻ y, k x y * g y ∂ν‖_p ≤ A ^ (1 - 1/p) * B ^ (1/p) * ‖g‖_p`.
For `p = ∞` the exponent `1/p` is `0`, so the bound is `A * ‖g‖_∞`. -/
theorem eLpNorm_lintegral_mul_le [SFinite μ] [SFinite ν] {k : α → β → ℝ≥0∞}
    (hk : AEMeasurable (Function.uncurry k) (μ.prod ν)) {g : β → ℝ≥0∞} (hg : AEMeasurable g ν)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂μ, ∫⁻ y, k x y ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y ∂μ ≤ B) :
    eLpNorm (fun x ↦ ∫⁻ y, k x y * g y ∂ν) p μ ≤
      A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ * eLpNorm g p ν := by
  have hmeas : AEMeasurable (fun x ↦ ∫⁻ y, k x y * g y ∂ν) μ :=
    (hk.mul hg.comp_snd).lintegral_prod_right'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [eLpNorm_exponent_top hmeas.aestronglyMeasurable,
      eLpNorm_exponent_top hg.aestronglyMeasurable, ENNReal.toReal_top, inv_zero, sub_zero,
      ENNReal.rpow_one, ENNReal.rpow_zero, mul_one]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hA, Measure.ae_ae_of_ae_prod hk.ae_eq_mk] with x hx hx'
    have hkx : AEMeasurable (k x) ν :=
      (hk.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr (hx'.mono fun _ ↦ Eq.symm)
    calc ‖(∫⁻ y, k x y * g y ∂ν : ℝ≥0∞)‖ₑ ≤ ∫⁻ y, k x y * eLpNormEssSup g ν ∂ν := by
          rw [eNorm_eq_self]
          refine lintegral_mono_ae ?_
          filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := ν)] with y hy
          gcongr
          simpa only [eNorm_eq_self] using hy
      _ = (∫⁻ y, k x y ∂ν) * eLpNormEssSup g ν := lintegral_mul_const'' _ hkx
      _ ≤ A * eLpNormEssSup g ν := by gcongr
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc (∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (A ^ (p.toReal - 1) * B * ∫⁻ y, g y ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
        gcongr
        exact lintegral_rpow_lintegral_mul_le hk hg hr hA hB
    _ = A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ *
          (∫⁻ y, g y ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, one_div,
          show (p.toReal - 1) * p.toReal⁻¹ = 1 - p.toReal⁻¹ by field_simp]

/-- **Schur's test** as `Lᵖ` membership: if the kernel `k` has row integrals `∫⁻ y, k x y ∂ν` at
most `A < ∞` for almost every `x` and column integrals `∫⁻ x, k x y ∂μ` at most `B < ∞` for almost
every `y`, then for `1 ≤ p ≤ ∞` and `g ∈ Lᵖ(ν)` the function `x ↦ ∫⁻ y, k x y * g y ∂ν` is in
`Lᵖ(μ)`. -/
theorem memLp_lintegral_mul [SFinite μ] [SFinite ν] {k : α → β → ℝ≥0∞}
    (hk : AEMeasurable (Function.uncurry k) (μ.prod ν)) {p : ℝ≥0∞} {g : β → ℝ≥0∞}
    (hg : MemLp g p ν) (hp : 1 ≤ p) {A B : ℝ≥0} (hA : ∀ᵐ x ∂μ, ∫⁻ y, k x y ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y ∂μ ≤ B) :
    MemLp (fun x ↦ ∫⁻ y, k x y * g y ∂ν) p μ :=
  (eLpNorm_lintegral_mul_le hk hg.aestronglyMeasurable.aemeasurable hp hA hB).trans_lt
    (ENNReal.mul_lt_top (rpow_one_sub_toReal_inv_mul_rpow_toReal_inv_lt_top hp A B)
      hg.eLpNorm_lt_top)

/-- **Schur's test** for the bilinear form of a kernel: if `k` has row integrals
`∫⁻ y, k x y ∂ν` at most `A` for almost every `x` and column integrals `∫⁻ x, k x y ∂μ` at most
`B` for almost every `y`, then for Hölder conjugate `p` and `q`,
`∫∫ f(x) k(x, y) g(y) ≤ A ^ (1 - 1/q) * B ^ (1/q) * ‖f‖_p * ‖g‖_q`. -/
theorem lintegral_lintegral_mul_mul_le [SFinite μ] [SFinite ν] {k : α → β → ℝ≥0∞}
    (hk : AEMeasurable (Function.uncurry k) (μ.prod ν)) {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂μ, ∫⁻ y, k x y ∂ν ≤ A) (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y ∂μ ≤ B) :
    ∫⁻ x, ∫⁻ y, f x * (k x y * g y) ∂ν ∂μ ≤
      A ^ (1 - q.toReal⁻¹) * B ^ q.toReal⁻¹ * eLpNorm f p μ * eLpNorm g q ν := by
  have hkg : AEMeasurable (Function.uncurry fun x y ↦ k x y * g y) (μ.prod ν) :=
    hk.mul hg.comp_snd
  set H := fun x ↦ ∫⁻ y, k x y * g y ∂ν
  have hH : AEMeasurable H μ := hkg.lintegral_prod_right'
  calc ∫⁻ x, ∫⁻ y, f x * (k x y * g y) ∂ν ∂μ = eLpNorm (f * H) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hf.mul hH).aestronglyMeasurable]
        refine lintegral_congr_ae ?_
        filter_upwards [hkg.prodMk_left] with x hx
        rw [eNorm_eq_self, Pi.mul_apply]
        exact lintegral_const_mul'' _ hx
    _ ≤ eLpNorm f p μ * eLpNorm H q μ := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos one_pos
    _ ≤ eLpNorm f p μ * (A ^ (1 - q.toReal⁻¹) * B ^ q.toReal⁻¹ * eLpNorm g q ν) := by
        gcongr
        exact eLpNorm_lintegral_mul_le hk hg (ENNReal.HolderConjugate.one_le (p := q) (q := p))
          hA hB
    _ = _ := by ring

end TauCeti

end
end


/- Source TauCeti.Topology.MetricSpace.Pseudo.Defs, input SHA256 472c44f78d0b3e3b14d1ac97c71fc7da8f8176356784e01f7c4815633c41cafa -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/






/-!
# Spheres and balls in pseudo-metric spaces

A sphere of positive radius `r < R` lies in the open ball of radius `R` about the same centre
(`Metric.sphere_abs_subset_ball`); the radius is written `|r|`, as in circle integrals.

For `R > 0` and a ratio `c > 1`, the annuli `R c ^ k ≤ dist y x < R c ^ (k + 1)`, `k ∈ ℤ`, cover
the points at positive distance from `x` (`Metric.iUnion_ball_diff_ball_mul_zpow`). With `c = 2`
this is the dyadic decomposition used to split singular integrals into shells.

Along `l ×ˢ 𝓝 x`, a radius sequence tending to zero plus the distance to `x` eventually
stays below any positive `r` (`Metric.eventually_add_dist_lt_of_tendsto_zero`), so the closed
balls of those radii about the points near `x` eventually lie in `ball x r`.

The bounded transform `dist x y / (1 + dist x y)` satisfies the triangle inequality
(`Metric.dist_div_one_add_dist_le`).

On the real line, the extended distance from `b` to `a ≤ b` is `b - a`
(`Real.edist_eq_ofReal_sub_of_le`).
-/

section

open Metric

/-- A sphere of positive radius `r < R` lies in the open ball of radius `R` about the same
centre; the radius is written `|r|`, as in circle integrals. -/
theorem Metric.sphere_abs_subset_ball {X : Type*} [PseudoMetricSpace X] {x : X} {r R : ℝ}
    (hr : r ∈ Set.Ioo 0 R) : sphere x |r| ⊆ ball x R := by
  rw [abs_of_pos hr.1]
  exact sphere_subset_ball hr.2

/-- For `R > 0` and `c > 1`, the annuli `R c ^ k ≤ dist y x < R c ^ (k + 1)`, `k ∈ ℤ`, cover
exactly the points at positive distance from `x`, the complement of `closedBall x 0`. In a metric
space that complement is `{x}ᶜ` (`Metric.closedBall_zero`). -/
theorem Metric.iUnion_ball_diff_ball_mul_zpow {X : Type*} [PseudoMetricSpace X] (x : X)
    {R c : ℝ} (hR : 0 < R) (hc : 1 < c) :
    ⋃ k : ℤ, ball x (R * c ^ (k + 1)) \ ball x (R * c ^ k) = (closedBall x 0)ᶜ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_sdiff, mem_ball, not_lt, Set.mem_compl_iff, mem_closedBall,
    not_le]
  constructor
  · rintro ⟨k, -, hk⟩
    exact (mul_pos hR (zpow_pos (zero_lt_one.trans hc) k)).trans_le hk
  · intro hy
    obtain ⟨k, hk₁, hk₂⟩ := exists_mem_Ico_zpow (div_pos hy hR) hc
    refine ⟨k, ?_, ?_⟩
    · rwa [div_lt_iff₀ hR, mul_comm] at hk₂
    · rwa [le_div_iff₀ hR, mul_comm] at hk₁

open Filter Topology in
/-- Eventually along `l ×ˢ 𝓝 x`, a radius sequence tending to zero plus the distance to `x`
stays below any positive `r`. -/
theorem Metric.eventually_add_dist_lt_of_tendsto_zero {ι X : Type*} [PseudoMetricSpace X] {x : X}
    {l : Filter ι} {r : ℝ} (hr : 0 < r) {rho : ι → ℝ} (hrho : Tendsto rho l (𝓝 0)) :
    ∀ᶠ p : ι × X in l ×ˢ 𝓝 x, rho p.1 + dist p.2 x < r := by
  have ht : Tendsto (fun p : ι × X => rho p.1 + dist p.2 x)
      (l ×ˢ 𝓝 x) (𝓝 (0 + dist x x)) :=
    (hrho.comp tendsto_fst).add
      (((continuous_id.dist continuous_const).tendsto x).comp tendsto_snd)
  have ht0 : Tendsto (fun p : ι × X => rho p.1 + dist p.2 x)
      (l ×ˢ 𝓝 x) (𝓝 0) := by simpa only [dist_self, zero_add] using ht
  exact (tendsto_order.1 ht0).2 r hr

/-- On the real line, the extended distance from `b` to `a ≤ b` is `b - a`. -/
theorem Real.edist_eq_ofReal_sub_of_le {a b : ℝ} (h : a ≤ b) :
    edist b a = ENNReal.ofReal (b - a) := by
  rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]

/-- The bounded transform `d / (1 + d)` of a pseudometric satisfies the triangle inequality. -/
theorem Metric.dist_div_one_add_dist_le {X : Type*} [PseudoMetricSpace X] (a b c : X) :
    dist a c / (1 + dist a c) ≤
      dist a b / (1 + dist a b) + dist b c / (1 + dist b c) := by
  have hab : 0 ≤ dist a b := dist_nonneg
  have hbc : 0 ≤ dist b c := dist_nonneg
  have ht := dist_triangle a b c
  have hm : dist a c / (1 + dist a c) ≤
      (dist a b + dist b c) / (1 + (dist a b + dist b c)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [dist_nonneg (x := a) (y := c)]
  refine hm.trans ?_
  rw [add_div]
  exact add_le_add
    (div_le_div_of_nonneg_left hab (by positivity) (by linarith))
    (div_le_div_of_nonneg_left hbc (by positivity) (by linarith))

end
end


/- Source TauCeti.MeasureTheory.Integral.RieszPotential, input SHA256 b3ae6430a919ed0dd9a647b91bf6c6adaea1b65a63e2f745dc85c652d2eb928c -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/











/-!
# Riesz potentials

Let `E` be a real normed space of finite dimension `n ≥ 1` with an additive Haar measure `μ`, and
let `ω = μ(B(0, 1))`. The **Riesz kernel** of order `α ∈ (0, n)` is `‖x - y‖ ^ (α - n)`, and the
Riesz potential of a function is its integral against this kernel. This file proves the two kinds
of `Lᵖ`-`L^q` estimates for Riesz potentials: the non-sharp ones on a set of finite measure, and
the Hardy–Littlewood–Sobolev inequality on the whole space, at the exponent `q` forced by scaling.
The constant there is only shown to exist; its best value is not computed.

## Riesz potentials on sets of finite measure

Let `Ω ⊆ E` be measurable. For `0 < κ ≤ 1` consider the potential

`V f (x) = ∫_Ω ‖x - y‖ ^ (n (κ - 1)) f(y) dy`,

whose kernel is the Riesz kernel of order `n κ`. Its two main estimates are those of
Gilbarg–Trudinger, Lemma 7.12, which drive the Sobolev embeddings in the potential-theoretic
approach:

* the kernel integral `∫_Ω ‖x - y‖ ^ (n (κ - 1)) dy` is at most `κ⁻¹ ω ^ (1 - κ) μ(Ω) ^ κ`,
  uniformly in `x`;
* for `1 ≤ p ≤ q < ∞` with `δ = 1/p - 1/q < κ`, the potential maps `Lᵖ(Ω)` to `L^q(Ω)`:
  `‖V f‖_q ≤ ((1 - δ) / (κ - δ)) ^ (1 - δ) ω ^ (1 - κ) μ(Ω) ^ (κ - δ) ‖f‖_p`.

The kernel bound follows from a rearrangement inequality, valid in any metric measure space: a
radially nonincreasing function of `dist x y` integrates over `Ω` to at most its integral over a
closed ball about `x` of no smaller measure. The `Lᵖ`-`L^q` bound is then Young's inequality for
integral kernels (`TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq`), applied to the
kernel raised to the power `r = 1 / (1 - δ)`, which is again a Riesz kernel, of order
`n (κ - δ) / (1 - δ)`.

The case `κ = 1/n`, `p = n`, where the kernel is `‖x - y‖ ^ (1 - n)` and the bound holds for
every finite `q ≥ n` with a constant of order `q ^ (1 - 1/n)`, is the input to the borderline
Sobolev embedding of `W^{1,n}_0(Ω)`.

## The Hardy–Littlewood–Sobolev inequality

On the whole space, the **Riesz potential** of order `α` of a function `f` is

`I_α f (x) = ∫ ‖x - y‖ ^ (α - n) ‖f y‖ dμ(y)`,

the convolution of `‖f‖` with the locally integrable kernel `‖·‖ ^ (α - n)`
(`TauCeti.rieszPotential`). It is taken in `ℝ≥0∞`, so it is defined for every `f` without any
integrability hypothesis, and it dominates the potential of `f` itself for vector-valued `f`.
No normalising constant is included.

The **Hardy–Littlewood–Sobolev inequality** (`TauCeti.exists_eLpNorm_rieszPotential_le`) says that
`I_α` is bounded from `Lᵖ` to `L^q` whenever `1 < p` and `1 / q = 1 / p - α / n`:

`‖I_α f‖_q ≤ C ‖f‖_p`,

with `C` depending only on `μ`, `α` and `p`. Since `q ∈ ℝ≥0` and `0⁻¹ = 0`, the relation also
admits `q = 0`, the case `α p = n`, and there the bound is degenerate. The exponent-zero seminorm
`eLpNorm g 0` vanishes when `g` is almost everywhere strongly measurable. If `‖f‖_p < ∞`, then `f`
is almost everywhere strongly measurable, hence so is `I_α f`, and the left side vanishes. If
`‖f‖_p = ∞`, the bound is trivial. It has content only for `q ≠ 0`, that is, `α p < n`.

This is the endpoint `δ = κ` excluded on sets of finite measure above, and the exponent `q` is
forced by scaling. It is the fractional integration theorem behind the non-endpoint Strichartz
estimates, where it is applied in the time variable, and behind the Sobolev embedding of the
Bessel-potential spaces.

The proof is Hedberg's. Split the integral defining `I_α f (x)` into dyadic shells
`r ≤ ‖x - y‖ < 2 r` with `r = R 2ᵏ`, `k ∈ ℤ`. On a shell the kernel is at most `r ^ (α - n)`
and the shell lies in the ball `B(x, 2 r)`. For the shells inside `B(x, R)` the integral of `‖f‖`
over that ball is at most `μ (B(x, 2 r)) M f (x)`, where `M` is the Hardy–Littlewood maximal
function. Since `α > 0` these shells sum to at most a multiple of `R ^ α M f (x)`. For the shells
outside `B(x, R)` Hölder's inequality bounds the same integral by
`μ (B(x, 2 r)) ^ (1 - 1 / p) ‖f‖_p`. Since `α < n / p` these shells sum to at most a multiple of
`R ^ (α - n / p) ‖f‖_p`. Choosing the radius `R` that balances the two terms gives **Hedberg's
inequality** (`TauCeti.exists_rieszPotential_le_mul_maximalFunction_rpow_mul_eLpNorm_rpow`)

`I_α f (x) ≤ C (M f (x)) ^ (1 - θ) ‖f‖_p ^ θ`, where `θ = α p / n`,

valid for `1 ≤ p < n / α`. Since `(1 - θ) q = p`, the strong-type `(p, p)` maximal inequality
`TauCeti.eLpNorm_maximalFunction_le` turns this pointwise bound into the
Hardy–Littlewood–Sobolev inequality when `p > 1`. The strong-type bound fails at `p = 1`.

## Main declarations

* `TauCeti.setLIntegral_le_setLIntegral_closedBall_of_antitone`: balls maximise the integrals of
  radially nonincreasing kernels among sets of no larger measure.
* `TauCeti.setLIntegral_enorm_sub_rpow_le`: the kernel bound.
* `TauCeti.setLIntegral_enorm_sub_rpow_le_finrank`: the same bound for the kernel of exponent
  `1 - n`, in terms of the dimension `n`.
* `TauCeti.eLpNorm_setLIntegral_enorm_sub_rpow_mul_le`: the `Lᵖ`-`L^q` bound for the potential on
  a set of finite measure.
* `TauCeti.rieszPotential`: the Riesz potential `I_α f` of order `α` on the whole space.
* `TauCeti.rieszPotential_zero`, `TauCeti.rieszPotential_add_le`,
  `TauCeti.rieszPotential_const_smul`: `I_α` is sublinear.
* `TauCeti.exists_rieszPotential_le_mul_maximalFunction_rpow_mul_eLpNorm_rpow`: Hedberg's
  inequality.
* `TauCeti.exists_eLpNorm_rieszPotential_le`: the Hardy–Littlewood–Sobolev inequality.
* `TauCeti.enorm_integral_norm_sub_rpow_smul_le_rieszPotential`,
  `TauCeti.exists_eLpNorm_integral_norm_sub_rpow_smul_le`: the potential of a vector-valued `f`
  is dominated by `I_α f`, so it satisfies the Hardy–Littlewood–Sobolev inequality too.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 7.12.
* L. I. Hedberg, *On certain convolution inequalities*, Proc. Amer. Math. Soc. **36** (1972),
  505–510.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V,
  §1.2, Theorem 1.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Theorem 1.2.3.
-/

section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Metric Set Module
open scoped ENNReal NNReal

section Rearrangement

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- **Balls maximise integrals of radially nonincreasing kernels.** If `f` is antitone and the
measurable set `Ω` has measure at most that of the closed ball `closedBall x R`, then
`∫_Ω f (dist x y) dy ≤ ∫_{closedBall x R} f (dist x y) dy`. -/
theorem setLIntegral_le_setLIntegral_closedBall_of_antitone {f : ℝ → ℝ≥0∞} (hf : Antitone f)
    {Ω : Set X} (hΩ : MeasurableSet Ω) (x : X) {R : ℝ}
    (hΩR : μ Ω ≤ μ (closedBall x R)) :
    ∫⁻ y in Ω, f (dist x y) ∂μ ≤ ∫⁻ y in closedBall x R, f (dist x y) ∂μ := by
  set B := closedBall x R
  have hB : MeasurableSet B := measurableSet_closedBall
  -- Off `B` the kernel is at most `f R`, and on `B` it is at least `f R`.
  have hout : ∫⁻ y in Ω \ B, f (dist x y) ∂μ ≤ f R * μ (Ω \ B) := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset (fun y hy => hy.2)
      (ae_restrict_of_forall_mem hB.compl fun y hy => hf ?_))
    exact (not_le.1 fun h => hy (mem_closedBall'.2 h)).le
  have hin : f R * μ (B \ Ω) ≤ ∫⁻ y in B \ Ω, f (dist x y) ∂μ := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset sdiff_subset
      (ae_restrict_of_forall_mem hB fun y hy => hf (mem_closedBall'.1 hy)))
  -- The kernel is at least `f R` on `B`, so if `B` has infinite measure and `f R ≠ 0`, the
  -- integral over `B` is infinite.
  have hB' : f R * μ B ≤ ∫⁻ y in B, f (dist x y) ∂μ := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_forall_mem hB fun y hy => hf (mem_closedBall'.1 hy))
  by_cases hR : μ B = ∞
  · by_cases h0 : f R = 0
    · -- Off `B` the kernel vanishes, so the integral over `Ω` is that over `Ω ∩ B ⊆ B`.
      calc ∫⁻ y in Ω, f (dist x y) ∂μ
          = ∫⁻ y in Ω ∩ B, f (dist x y) ∂μ + ∫⁻ y in Ω \ B, f (dist x y) ∂μ :=
            (lintegral_inter_add_sdiff _ Ω hB).symm
        _ ≤ ∫⁻ y in B, f (dist x y) ∂μ + 0 := by
            refine add_le_add (lintegral_mono_set inter_subset_right) ?_
            simpa [h0] using hout
        _ = _ := add_zero _
    · rw [hR, ENNReal.mul_top h0] at hB'
      exact le_top.trans hB'
  -- The part of `Ω` outside `B` is no larger than the part of `B` outside `Ω`.
  have hmeas : μ (Ω \ B) ≤ μ (B \ Ω) := by
    have h₁ := measure_inter_add_sdiff (μ := μ) Ω hB
    have h₂ := measure_inter_add_sdiff (μ := μ) B hΩ
    rw [inter_comm] at h₂
    have hfin : μ (Ω ∩ B) ≠ ∞ := ne_top_of_le_ne_top hR (measure_mono inter_subset_right)
    exact (ENNReal.add_le_add_iff_left hfin).1 (h₁.trans_le (hΩR.trans h₂.ge))
  calc
    ∫⁻ y in Ω, f (dist x y) ∂μ
        = ∫⁻ y in Ω ∩ B, f (dist x y) ∂μ + ∫⁻ y in Ω \ B, f (dist x y) ∂μ :=
      (lintegral_inter_add_sdiff _ Ω hB).symm
    _ ≤ ∫⁻ y in B ∩ Ω, f (dist x y) ∂μ + ∫⁻ y in B \ Ω, f (dist x y) ∂μ := by
      refine add_le_add (le_of_eq (by rw [inter_comm])) ?_
      exact hout.trans ((by gcongr : f R * μ (Ω \ B) ≤ f R * μ (B \ Ω)).trans hin)
    _ = ∫⁻ y in B, f (dist x y) ∂μ := lintegral_inter_add_sdiff _ B hΩ

end Rearrangement

section FiniteMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E}

/-- **The kernel bound for Riesz potentials.** For `0 < κ ≤ 1`, a measurable `Ω` and any pole
`x`, `∫_Ω ‖x - y‖ ^ (n (κ - 1)) dy ≤ κ⁻¹ ω ^ (1 - κ) μ(Ω) ^ κ`, where `n` is the dimension and
`ω = μ(B(0, 1))`. Equality holds when `Ω` is a ball about `x` in positive dimension, and
in dimension zero when `κ = 1`. -/
theorem setLIntegral_enorm_sub_rpow_le {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hΩ : MeasurableSet Ω) (x : E) :
    ∫⁻ y in Ω, ‖x - y‖ₑ ^ ((finrank ℝ E : ℝ) * (κ - 1)) ∂μ ≤
      ENNReal.ofReal (κ⁻¹ * μ.real (ball 0 1) ^ (1 - κ)) * μ Ω ^ κ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space the kernel is `1` and `Ω` is empty or the whole space.
    have hball : ball (0 : E) 1 = univ := eq_univ_of_forall fun y ↦ by
      rw [Subsingleton.elim y 0]; exact mem_ball_self one_pos
    have hω : 0 < μ.real (ball (0 : E) 1) := ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne'
      measure_ball_lt_top.ne
    have huniv : μ univ = ENNReal.ofReal (μ.real (ball (0 : E) 1)) := by
      rw [← hball, ofReal_measureReal measure_ball_lt_top.ne]
    have hreal : μ.real (ball (0 : E) 1) ≤
        κ⁻¹ * μ.real (ball (0 : E) 1) ^ (1 - κ) * μ.real (ball (0 : E) 1) ^ κ := by
      rw [mul_assoc, ← Real.rpow_add hω, sub_add_cancel, Real.rpow_one]
      exact le_mul_of_one_le_left hω.le ((one_le_inv₀ hκ).2 hκ1)
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, zero_mul]
    simp_rw [ENNReal.rpow_zero]
    rcases Ω.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Subsingleton.eq_univ_of_nonempty hne, setLIntegral_univ, lintegral_const, one_mul, huniv,
        ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hκ.le,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal
  set n := finrank ℝ E
  have hn : (0 : ℝ) < n := by exact_mod_cast finrank_pos
  set ω := μ.real (ball (0 : E) 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne'
    measure_ball_lt_top.ne
  rcases eq_or_ne (μ Ω) ∞ with hΩt | hΩt
  · rw [hΩt, ENNReal.top_rpow_of_pos hκ, ENNReal.mul_top (by positivity)]
    exact le_top
  -- The closed ball about `x` with the same measure as `Ω`.
  set R := (μ.real Ω / ω) ^ (n : ℝ)⁻¹
  have hR : 0 ≤ R := by positivity
  have hRn : R ^ n = μ.real Ω / ω := Real.rpow_inv_natCast_pow (by positivity) finrank_pos.ne'
  have hball : μ (closedBall x R) = μ Ω := by
    rw [Measure.addHaar_closedBall μ x hR, hRn, ← ofReal_measureReal measure_ball_lt_top.ne,
      ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hω.ne', ofReal_measureReal hΩt]
  -- The kernel is a nonincreasing function of the distance to the pole.
  have hanti : Antitone fun t : ℝ => ENNReal.ofReal t ^ ((n : ℝ) * (κ - 1)) := by
    intro s t hst
    have hexp : (n : ℝ) * (κ - 1) = -((n : ℝ) * (1 - κ)) := by ring
    dsimp only
    rw [hexp, ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hst)
      (mul_nonneg hn.le (by linarith)))
  have hkernel : ∀ y, ‖x - y‖ₑ ^ ((n : ℝ) * (κ - 1)) =
      ENNReal.ofReal (dist x y) ^ ((n : ℝ) * (κ - 1)) := fun y => by
    rw [dist_eq_norm, ofReal_norm]
  calc
    ∫⁻ y in Ω, ‖x - y‖ₑ ^ ((n : ℝ) * (κ - 1)) ∂μ
        ≤ ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ ((n : ℝ) * (κ - 1)) ∂μ := by
      simp_rw [hkernel]
      exact setLIntegral_le_setLIntegral_closedBall_of_antitone hanti hΩ x hball.ge
    _ = ENNReal.ofReal (n * ω * (R ^ ((n : ℝ) + n * (κ - 1)) / (n + n * (κ - 1)))) :=
      setLIntegral_closedBall_enorm_sub_rpow (by nlinarith) hR x
    _ = ENNReal.ofReal (κ⁻¹ * ω ^ (1 - κ)) * μ Ω ^ κ := by
      have hpow : R ^ ((n : ℝ) + n * (κ - 1)) = (μ.real Ω / ω) ^ κ := by
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        field_simp
        ring
      have hω' : ω ^ (1 - κ) = ω / ω ^ κ := by rw [Real.rpow_sub hω, Real.rpow_one]
      rw [hpow, Real.div_rpow measureReal_nonneg hω.le, ← ofReal_measureReal hΩt,
        ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hκ.le,
        ← ENNReal.ofReal_mul (by positivity), hω']
      rw [show (n : ℝ) + n * (κ - 1) = n * κ by ring]
      congr 1
      field_simp

/-- Raising `(κ'⁻¹ ω ^ (1 - κ')) m ^ κ'`, `κ' = (κ - δ) / (1 - δ)`, to the power `1 - δ` gives
`((1 - δ) / (κ - δ)) ^ (1 - δ) ω ^ (1 - κ) m ^ (κ - δ)`. -/
private theorem ofReal_mul_rpow_rpow_one_sub_eq {κ δ ω : ℝ} {m : ℝ≥0∞} (hω : 0 ≤ ω)
    (hκ : δ ≤ κ) (hδ1 : δ < 1) :
    (ENNReal.ofReal (((κ - δ) / (1 - δ))⁻¹ * ω ^ (1 - (κ - δ) / (1 - δ))) *
        m ^ ((κ - δ) / (1 - δ))) ^ (1 - δ) =
      ENNReal.ofReal (((1 - δ) / (κ - δ)) ^ (1 - δ) * ω ^ (1 - κ)) * m ^ (κ - δ) := by
  have hexp : (κ - δ) / (1 - δ) * (1 - δ) = κ - δ := by field_simp [(sub_pos.2 hδ1).ne']
  have hexp' : (1 - (κ - δ) / (1 - δ)) * (1 - δ) = 1 - κ := by
    field_simp [(sub_pos.2 hδ1).ne']
    ring
  have hκδ : 0 ≤ κ - δ := sub_nonneg.2 hκ
  have hδ1' : 0 < 1 - δ := sub_pos.2 hδ1
  have hq : 0 ≤ (κ - δ) / (1 - δ) := div_nonneg hκδ hδ1'.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, hexp,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.2 hq) (Real.rpow_nonneg hω _))
      (by linarith),
    Real.mul_rpow (inv_nonneg.2 hq) (Real.rpow_nonneg hω _), ← Real.rpow_mul hω, hexp', inv_div]

/-- **Riesz potentials on sets of finite measure map `Lᵖ` to `L^q`** (Gilbarg–Trudinger,
Lemma 7.12). Let `1 ≤ p ≤ q < ∞`, let `δ = 1/p - 1/q` and let `δ < κ ≤ 1`. For a measurable
`Ω` and `f` almost everywhere measurable on `Ω`, the potential
`V f (x) = ∫_Ω ‖x - y‖ ^ (n (κ - 1)) f(y) dy` satisfies

`‖V f‖_{L^q(Ω)} ≤ ((1 - δ) / (κ - δ)) ^ (1 - δ) ω ^ (1 - κ) μ(Ω) ^ (κ - δ) ‖f‖_{Lᵖ(Ω)}`,

where `n` is the dimension and `ω = μ(B(0, 1))`. -/
theorem eLpNorm_setLIntegral_enorm_sub_rpow_mul_le {p q : ℝ≥0} {κ δ : ℝ} (hp : 1 ≤ p)
    (hpq : p ≤ q) (hδ : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ = δ) (hκ : δ < κ) (hκ1 : κ ≤ 1)
    (hΩ : MeasurableSet Ω) {f : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict Ω)) :
    eLpNorm (fun x => ∫⁻ y in Ω, ‖x - y‖ₑ ^ ((finrank ℝ E : ℝ) * (κ - 1)) * f y ∂μ) q
        (μ.restrict Ω) ≤
      ENNReal.ofReal (((1 - δ) / (κ - δ)) ^ (1 - δ) * μ.real (ball 0 1) ^ (1 - κ)) *
        μ Ω ^ (κ - δ) * eLpNorm f p (μ.restrict Ω) := by
  set n := finrank ℝ E
  set ω := μ.real (ball (0 : E) 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne'
    measure_ball_lt_top.ne
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hq0 : (0 : ℝ) < q := by linarith
  have hδ1 : δ < 1 := hκ.trans_le hκ1
  -- Young's inequality applies with the exponent `r = 1 / (1 - δ)`, and the `r`-th power of the
  -- kernel is the Riesz kernel of order `n κ'`, `κ' = (κ - δ) / (1 - δ)`.
  set r : ℝ := (1 - δ)⁻¹
  set κ' : ℝ := (κ - δ) / (1 - δ)
  have hκ'0 : 0 < κ' := div_pos (sub_pos.2 hκ) (sub_pos.2 hδ1)
  have hκ'1 : κ' ≤ 1 := (div_le_one (sub_pos.2 hδ1)).2 (by linarith)
  have hr : (p : ℝ)⁻¹ + r⁻¹ = 1 + (q : ℝ)⁻¹ := by rw [inv_inv]; linarith
  set A := ENNReal.ofReal (κ'⁻¹ * ω ^ (1 - κ')) * μ Ω ^ κ'
  have hA : ∀ x, ∫⁻ y in Ω, (‖x - y‖ₑ ^ ((n : ℝ) * (κ - 1))) ^ r ∂μ ≤ A := fun x => by
    have hexp : (n : ℝ) * (κ - 1) * r = n * (κ' - 1) := by
      simp only [r, κ']
      field_simp [(sub_pos.2 hδ1).ne']
      ring
    simp_rw [← ENNReal.rpow_mul, hexp]
    exact setLIntegral_enorm_sub_rpow_le hκ'0 hκ'1 hΩ x
  have hk : Measurable (Function.uncurry fun x y : E => ‖x - y‖ₑ ^ ((n : ℝ) * (κ - 1))) := by
    fun_prop
  have hyoung := lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq hk.aemeasurable hf hp' hpq' hr
    (ae_of_all _ hA) (ae_of_all _ fun y => by simpa only [eNorm_sub_rev y] using hA y)
  have hV : AEMeasurable
      (fun x => ∫⁻ y in Ω, ‖x - y‖ₑ ^ ((n : ℝ) * (κ - 1)) * f y ∂μ) (μ.restrict Ω) :=
    (hk.aemeasurable.mul hf.comp_snd).lintegral_prod_right'
  rw [eLpNorm_nnreal_eq_lintegral (zero_lt_one.trans_le (hp.trans hpq)).ne'
      hV.aestronglyMeasurable,
    eLpNorm_nnreal_eq_lintegral (zero_lt_one.trans_le hp).ne' hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc
    _ ≤ (A ^ ((q : ℝ) * (1 - (p : ℝ)⁻¹)) * A *
          (∫⁻ y in Ω, f y ^ (p : ℝ) ∂μ) ^ ((q : ℝ) / p)) ^ (1 / (q : ℝ)) :=
      ENNReal.rpow_le_rpow hyoung (by positivity)
    _ = A ^ (1 - δ) * (∫⁻ y in Ω, f y ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) := by
      have hb : 0 ≤ (q : ℝ) * (1 - (p : ℝ)⁻¹) :=
        mul_nonneg hq0.le (sub_nonneg.2 (inv_le_one_of_one_le₀ hp'))
      have hA1 : A ^ ((q : ℝ) * (1 - (p : ℝ)⁻¹)) * A = A ^ ((q : ℝ) * (1 - (p : ℝ)⁻¹) + 1) := by
        rw [ENNReal.rpow_add_of_nonneg _ _ hb zero_le_one, ENNReal.rpow_one]
      rw [hA1, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      congr 2
      · rw [← hδ]
        field_simp
        ring
      · field_simp
    _ = _ := by
      rw [ofReal_mul_rpow_rpow_one_sub_eq hω.le hκ.le hδ1, mul_assoc]

/-- The integral of the Riesz kernel `‖y - x‖ ^ (1 - n)` in `x` over a measurable set `A` is at
most `n μ(B(0, 1)) ^ (1 - 1/n) μ(A) ^ (1/n)`, where `n` is the dimension. In dimension zero both
sides vanish. -/
theorem setLIntegral_enorm_sub_rpow_le_finrank {A : Set E} (hA : MeasurableSet A) (y : E) :
    ∫⁻ x in A, ‖y - x‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ ≤
      ENNReal.ofReal (finrank ℝ E * μ.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹)) *
        μ A ^ (finrank ℝ E : ℝ)⁻¹ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 : (fun x : E => ‖y - x‖ₑ ^ (1 - (finrank ℝ E : ℝ))) = 0 := funext fun x => by
      rw [Subsingleton.elim (y - x) 0, eNorm_zero, ENNReal.zero_rpow_of_pos
        (by simp [finrank_zero_of_subsingleton]), Pi.zero_apply]
    rw [h0, lintegral_zero_fun]
    exact bot_le
  have hn : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  have h := setLIntegral_enorm_sub_rpow_le (μ := μ) (inv_pos.2 hn)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 finrank_pos)) hA y
  rwa [inv_inv, mul_sub, mul_inv_cancel₀ hn.ne', mul_one] at h

end FiniteMeasure

section WholeSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

section Definition

variable [ENorm F]

/-- The **Riesz potential** of order `α` of `f` with respect to `μ`, without normalising constant:
`I_α f (x) = ∫⁻ ‖x - y‖ ^ (α - n) ‖f y‖ dμ(y)`, where `n` is the dimension of `E`.

It is taken in `ℝ≥0∞`, so it is defined for every `f`, taking the value `∞` where the integral
diverges. It is meant for `0 < α < n`, where the kernel `‖·‖ ^ (α - n)` is locally integrable
for a Haar measure. -/
noncomputable def rieszPotential (μ : Measure E) (α : ℝ) (f : E → F) (x : E) : ℝ≥0∞ :=
  ∫⁻ y, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ

variable {μ : Measure E} {α : ℝ} {f : E → F} {x : E}

theorem rieszPotential_def (μ : Measure E) (α : ℝ) (f : E → F) (x : E) :
    rieszPotential μ α f x = ∫⁻ y, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ := (rfl)

/-- If `‖f‖ₑ ≤ ‖g‖ₑ` almost everywhere, then `I_α f ≤ I_α g`. -/
theorem rieszPotential_mono_ae {F' : Type*} [ENorm F'] {g : E → F'}
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) : rieszPotential μ α f x ≤ rieszPotential μ α g x :=
  lintegral_mono_ae (h.mono fun _ hy => mul_le_mul_right hy _)

/-- Functions whose norms agree almost everywhere have the same Riesz potential. -/
theorem rieszPotential_congr_ae {F' : Type*} [ENorm F'] {g : E → F'}
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) : rieszPotential μ α f x = rieszPotential μ α g x :=
  le_antisymm (rieszPotential_mono_ae (h.mono fun _ hy => hy.le))
    (rieszPotential_mono_ae (h.mono fun _ hy => hy.ge))

/-- Replacing a function by its extended norm leaves its Riesz potential unchanged. -/
@[simp]
theorem rieszPotential_enorm (μ : Measure E) (α : ℝ) (f : E → F) :
    rieszPotential μ α (fun y => ‖f y‖ₑ) = rieszPotential μ α f :=
  funext fun _ => rieszPotential_congr_ae (.of_forall fun _ => by simp)

/-- The Riesz potential is positively homogeneous: scaling `f` by `c` scales `I_α f` by `‖c‖ₑ`. -/
@[simp]
theorem rieszPotential_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (μ : Measure E) (α : ℝ) (c : 𝕜) (f : E → F) (x : E) :
    rieszPotential μ α (c • f) x = ‖c‖ₑ * rieszPotential μ α f x := by
  rw [rieszPotential_def, rieszPotential_def, ← lintegral_const_mul' _ _ eNorm_ne_top]
  exact lintegral_congr fun y => by rw [Pi.smul_apply, eNorm_smul, mul_left_comm]

end Definition

section Sublinear

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G] {μ : Measure E} {α : ℝ}
  {f g : E → G}

/-- The Riesz potential of the zero function is zero. -/
@[simp]
theorem rieszPotential_zero (μ : Measure E) (α : ℝ) (x : E) :
    rieszPotential μ α (0 : E → G) x = 0 := by
  simp [rieszPotential_def]

/-- The Riesz potential is subadditive. Only the norm of the first summand need be measurable. -/
theorem rieszPotential_add_le [BorelSpace E] (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) (x : E) :
    rieszPotential μ α (f + g) x ≤ rieszPotential μ α f x + rieszPotential μ α g x := by
  have hk : Measurable fun y : E => ‖x - y‖ₑ ^ (α - finrank ℝ E) := by fun_prop
  calc rieszPotential μ α (f + g) x
      ≤ ∫⁻ y, (‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ +
          ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖g y‖ₑ) ∂μ := by
        rw [rieszPotential_def]
        refine lintegral_mono fun y => ?_
        rw [← mul_add]
        gcongr
        exact eNorm_add_le (f y) (g y)
    _ = rieszPotential μ α f x + rieszPotential μ α g x :=
        lintegral_add_left' (hk.aemeasurable.mul hf) _

end Sublinear

variable [BorelSpace E] [TopologicalSpace F] [ContinuousENorm F] {μ : Measure E} {α : ℝ}
  {f : E → F} {x : E}

/-- On the dyadic shell `r ≤ ‖x - y‖ < 2 r` the kernel `‖x - y‖ ^ (α - n)` is at most
`r ^ (α - n)`, and the shell lies in the ball `B(x, 2 r)`. -/
private theorem setLIntegral_shell_le (hα : α ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball x (2 * r) \ ball x r, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ := by
  calc ∫⁻ y in ball x (2 * r) \ ball x r, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ
      ≤ ∫⁻ y in ball x (2 * r) \ ball x r,
          ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ‖f y‖ₑ ∂μ := by
        refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy => ?_
        have hy' : r ≤ ‖x - y‖ := by
          simpa [mem_ball', dist_eq_norm, norm_sub_rev] using hy.2
        gcongr
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hr.trans_le hy')]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hr hy' (sub_nonpos.2 hα))
    _ = ENNReal.ofReal (r ^ (α - finrank ℝ E)) *
          ∫⁻ y in ball x (2 * r) \ ball x r, ‖f y‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr
        exact sdiff_subset

/-- The Riesz potential of a function whose norm is almost everywhere measurable is almost
everywhere measurable. -/
theorem aemeasurable_rieszPotential [FiniteDimensional ℝ E] [SFinite μ]
    (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) : AEMeasurable (rieszPotential μ α f) μ := by
  have hk : Measurable fun z : E × E => ‖z.1 - z.2‖ₑ ^ (α - finrank ℝ E) := by fun_prop
  rw [funext (rieszPotential_def μ α f)]
  exact (hk.aemeasurable.mul hf.comp_snd).lintegral_prod_right'

/-- **The dyadic shell decomposition** of the Riesz potential: for every radius `R > 0`,
`I_α f (x)` is at most the sum over `k ∈ ℤ` of `(R 2ᵏ) ^ (α - n)` times the integral of `‖f‖`
over the ball `B(x, 2 R 2ᵏ)`. -/
private theorem rieszPotential_le_tsum [Nontrivial E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] (hα : α ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) :
    rieszPotential μ α f x ≤ ∑' k : ℤ, ENNReal.ofReal ((R * 2 ^ k) ^ (α - finrank ℝ E)) *
      ∫⁻ y in ball x (2 * (R * 2 ^ k)), ‖f y‖ₑ ∂μ := by
  have hnull : ({x}ᶜ : Set E) =ᵐ[μ] univ := by
    simp [ae_eq_univ, measure_singleton]
  calc rieszPotential μ α f x
      = ∫⁻ y in {x}ᶜ, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ := by
        rw [setLIntegral_congr hnull, setLIntegral_univ, rieszPotential_def]
    _ ≤ ∫⁻ y in ⋃ k : ℤ, ball x (2 * (R * 2 ^ k)) \ ball x (R * 2 ^ k),
          ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ :=
        lintegral_mono_set (by
          rw [← closedBall_zero, ← iUnion_ball_diff_ball_mul_zpow x hR one_lt_two]
          exact (iUnion_congr fun k => by
            rw [zpow_add_one₀ two_ne_zero, ← mul_assoc, mul_comm _ (2 : ℝ)]).subset)
    _ ≤ ∑' k : ℤ, ∫⁻ y in ball x (2 * (R * 2 ^ k)) \ ball x (R * 2 ^ k),
          ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ :=
        lintegral_iUnion_le _ _
    _ ≤ _ := tsum_le_tsum fun k => setLIntegral_shell_le hα (by positivity)

/-- If every ball integral of `‖f‖` around `x` vanishes, so does `I_α f (x)`. -/
private theorem rieszPotential_eq_zero_of_forall_setLIntegral_ball [Nontrivial E]
    [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] (hα : α ≤ finrank ℝ E)
    (h : ∀ r > 0, ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ = 0) : rieszPotential μ α f x = 0 := by
  refine le_antisymm ((rieszPotential_le_tsum hα one_pos).trans ?_) zero_le
  refine (tsum_eq_zero_iff.2 fun k => ?_).le
  rw [h _ (by positivity), mul_zero]

/-- The shells inside `B(x, R)`: a shell of radius `r` contributes at most a multiple of
`r ^ α M f (x)`. -/
private theorem ofReal_rpow_mul_setLIntegral_ball_le_maximalFunction [Nontrivial E]
    [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (2 ^ finrank ℝ E * r ^ α) * μ (ball 0 1) * maximalFunction μ f x := by
  calc ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ
      ≤ ENNReal.ofReal (r ^ (α - finrank ℝ E)) *
          (μ (ball x (2 * r)) * maximalFunction μ f x) := by
        gcongr
        exact setLIntegral_ball_le_measure_mul_maximalFunction (by positivity)
          measure_ball_lt_top.ne
    _ = ENNReal.ofReal (2 ^ finrank ℝ E * r ^ α) * μ (ball 0 1) * maximalFunction μ f x := by
        rw [Measure.addHaar_ball μ x (by positivity), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_natCast hr.ne', mul_pow]
        congr 3
        field_simp

/-- The shells outside `B(x, R)`: by Hölder's inequality a shell of radius `r` contributes at most
a multiple of `r ^ (α - n / p) ‖f‖_p`. -/
private theorem ofReal_rpow_mul_setLIntegral_ball_le_eLpNorm [Nontrivial E]
    [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] (hf : AEStronglyMeasurable f μ) {p : ℝ≥0}
    (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p)) * r ^ (α - finrank ℝ E / p)) *
        μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) * eLpNorm f p μ := by
  have hs : 0 ≤ 1 - 1 / (p : ℝ) :=
    sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast hp) p.coe_nonneg)
  have hHolder : ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ ≤
      eLpNorm f p μ * μ (ball x (2 * r)) ^ (1 - 1 / (p : ℝ)) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict (ball x (2 * r)))
      (p := 1) (q := p) (by exact_mod_cast hp) hf.restrict
    rw [eLpNorm_one_eq_lintegral_eNorm hf.restrict, Measure.restrict_apply_univ] at this
    simpa using this.trans (mul_le_mul_left (eLpNorm_restrict_le f _ _ _) _)
  calc ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ
      ≤ ENNReal.ofReal (r ^ (α - finrank ℝ E)) *
          (eLpNorm f p μ * μ (ball x (2 * r)) ^ (1 - 1 / (p : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p)) * r ^ (α - finrank ℝ E / p)) *
          μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) * eLpNorm f p μ := by
        rw [Measure.addHaar_ball μ x (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hs,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hs]
        have hreal : r ^ (α - finrank ℝ E) * ((2 * r) ^ finrank ℝ E) ^ (1 - 1 / (p : ℝ)) =
            2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p)) * r ^ (α - finrank ℝ E / p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            Real.mul_rpow (by norm_num) hr.le, mul_left_comm, ← Real.rpow_add hr]
          congr 2
          field_simp
          ring
        rw [← hreal, ENNReal.ofReal_mul (by positivity)]
        ring

/-- The constant in front of `R ^ α M f (x)` in Hedberg's splitting: the sum of the shells inside
`B(x, R)`, a geometric series of ratio `2 ^ (-α)`. -/
private noncomputable def hedbergNearConst (μ : Measure E) (α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ finrank ℝ E) * μ (ball 0 1) *
    (ENNReal.ofReal (2 ^ α)⁻¹ * (1 - ENNReal.ofReal (2 ^ α)⁻¹)⁻¹)

/-- The constant in front of `R ^ (α - n / p) ‖f‖_p` in Hedberg's splitting: the sum of the shells
outside `B(x, R)`, a geometric series of ratio `2 ^ (α - n / p)`. -/
private noncomputable def hedbergFarConst (μ : Measure E) (α : ℝ) (p : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p))) * μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) *
    (1 - ENNReal.ofReal (2 ^ (α - finrank ℝ E / p)))⁻¹

/-- **Hedberg's splitting**: for every radius `R > 0`, the shells inside `B(x, R)` contribute at
most a multiple of `R ^ α M f (x)` and those outside at most a multiple of
`R ^ (α - n / p) ‖f‖_p`. -/
private theorem rieszPotential_le_add [Nontrivial E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] (hα : α ≤ finrank ℝ E) (hf : AEStronglyMeasurable f μ) {p : ℝ≥0}
    (hp : 1 ≤ p) {R : ℝ} (hR : 0 < R) :
    rieszPotential μ α f x ≤
      hedbergNearConst μ α * ENNReal.ofReal (R ^ α) * maximalFunction μ f x +
        hedbergFarConst μ α p * ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) * eLpNorm f p μ := by
  set g : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal ((R * 2 ^ k) ^ (α - finrank ℝ E)) *
    ∫⁻ y in ball x (2 * (R * 2 ^ k)), ‖f y‖ₑ ∂μ
  -- Both halves cross into `ℝ≥0∞` here: `c (R 2ᵏ) ^ s = c R ^ s (2 ^ s) ^ k`.
  have hpow (c s : ℝ) (hc : 0 ≤ c) (k : ℤ) : ENNReal.ofReal (c * (R * 2 ^ k) ^ s) =
      ENNReal.ofReal c * ENNReal.ofReal (R ^ s) * ENNReal.ofReal ((2 ^ s) ^ k) := by
    rw [Real.mul_rpow hR.le (by positivity), ← Real.rpow_intCast_mul (by norm_num),
      mul_comm (k : ℝ), Real.rpow_mul_intCast (by norm_num), ← mul_assoc,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc]
  have hnear (n : ℕ) : g (-(n + 1)) ≤
      ENNReal.ofReal (2 ^ finrank ℝ E) * μ (ball 0 1) * ENNReal.ofReal (R ^ α) *
        maximalFunction μ f x * ENNReal.ofReal (2 ^ α)⁻¹ ^ (n + 1) := by
    refine (ofReal_rpow_mul_setLIntegral_ball_le_maximalFunction (by positivity)).trans_eq ?_
    rw [hpow _ _ (by positivity), zpow_neg, ← inv_zpow, ← Nat.cast_add_one, zpow_natCast,
      ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (2 ^ α)⁻¹)]
    ring
  have hfar (n : ℕ) : g n ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p))) * μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) *
        ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) * eLpNorm f p μ *
          ENNReal.ofReal (2 ^ (α - finrank ℝ E / p)) ^ n := by
    refine (ofReal_rpow_mul_setLIntegral_ball_le_eLpNorm hf hp (by positivity)).trans_eq ?_
    rw [hpow _ _ (by positivity), zpow_natCast, ENNReal.ofReal_pow (by positivity)]
    ring
  calc rieszPotential μ α f x ≤ ∑' k : ℤ, g k := rieszPotential_le_tsum hα hR
    _ = ∑' n : ℕ, g n + ∑' n : ℕ, g (-(n + 1)) := by
        rw [← tsum_nat_add_neg_add_one CompleteLattice.summable, tsum_add]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p))) *
            μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) * ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) *
              eLpNorm f p μ * ENNReal.ofReal (2 ^ (α - finrank ℝ E / p)) ^ n +
          ∑' n : ℕ, ENNReal.ofReal (2 ^ finrank ℝ E) * μ (ball 0 1) * ENNReal.ofReal (R ^ α) *
            maximalFunction μ f x * ENNReal.ofReal (2 ^ α)⁻¹ ^ (n + 1) := by
        gcongr with n n
        exacts [hfar n, hnear n]
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.tsum_geometric_add_one, hedbergNearConst, hedbergFarConst, add_comm]
        ring

omit [BorelSpace E] in
private theorem hedbergNearConst_ne_top [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hα : 0 < α) : hedbergNearConst μ α ≠ ∞ := by
  have hρ : ENNReal.ofReal (2 ^ α)⁻¹ < 1 := ENNReal.ofReal_lt_one.2
    (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hα))
  rw [hedbergNearConst]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ).ne'))

omit [BorelSpace E] in
private theorem hedbergNearConst_ne_zero [μ.IsAddHaarMeasure] :
    hedbergNearConst μ α ≠ 0 := by
  rw [hedbergNearConst]
  refine mul_ne_zero (mul_ne_zero (by positivity) (measure_ball_pos μ 0 one_pos).ne')
    (mul_ne_zero (by positivity) (ENNReal.inv_ne_zero.2 ?_))
  exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self

omit [BorelSpace E] in
private theorem hedbergFarConst_ne_top [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] {p : ℝ≥0}
    (hp : 1 ≤ p) (hαp : α * p < finrank ℝ E) : hedbergFarConst μ α p ≠ ∞ := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans_le hp
  have hσ : ENNReal.ofReal (2 ^ (α - finrank ℝ E / p)) < 1 := by
    refine ENNReal.ofReal_lt_one.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_)
    rw [sub_neg, lt_div_iff₀ hp₀]
    exact hαp
  rw [hedbergFarConst]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne))
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hσ).ne')

/-- The constant of Hedberg's inequality: the sum of the constants of the two halves of the
splitting. -/
private noncomputable def hedbergConst (μ : Measure E) (α : ℝ) (p : ℝ≥0) : ℝ≥0∞ :=
  hedbergNearConst μ α + hedbergFarConst μ α p

omit [BorelSpace E] in
private theorem hedbergConst_ne_top [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] (hα : 0 < α)
    {p : ℝ≥0} (hp : 1 ≤ p) (hαp : α * p < finrank ℝ E) : hedbergConst μ α p ≠ ∞ :=
  ENNReal.add_ne_top.2 ⟨hedbergNearConst_ne_top hα, hedbergFarConst_ne_top hp hαp⟩

omit [BorelSpace E] in
private theorem hedbergConst_ne_zero [μ.IsAddHaarMeasure] {p : ℝ≥0} : hedbergConst μ α p ≠ 0 :=
  fun h => hedbergNearConst_ne_zero (add_eq_zero.1 h).1

/-- Hedberg's inequality with the explicit constant of the splitting. -/
private theorem rieszPotential_le_hedbergConst [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hα : 0 < α) {p : ℝ≥0} (hp : 1 ≤ p) (hαp : α * p < finrank ℝ E) (f : E → F) (x : E) :
    rieszPotential μ α f x ≤
      hedbergConst μ α p * maximalFunction μ f x ^ (1 - α * p / finrank ℝ E) *
        eLpNorm f p μ ^ (α * p / finrank ℝ E) := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans_le hp
  have hd : (0 : ℝ) < finrank ℝ E := (mul_pos hα hp₀).trans hαp
  have hθ₀ : 0 < α * p / finrank ℝ E := by positivity
  have hθ₁ : 0 < 1 - α * p / finrank ℝ E := sub_pos.2 ((div_lt_one hd).2 hαp)
  have : Nontrivial E := Module.finrank_pos_iff.1 (by exact_mod_cast hd)
  have hαd : α ≤ finrank ℝ E :=
    (le_mul_of_one_le_right hα.le (by exact_mod_cast hp)).trans hαp.le
  set θ := α * p / finrank ℝ E with hθ
  have hC : hedbergConst μ α p ≠ 0 := hedbergConst_ne_zero
  set M := maximalFunction μ f x with hM_def
  set N := eLpNorm f p μ
  -- If `M f (x) = 0`, every ball integral around `x` vanishes.
  rcases eq_or_ne M 0 with hM | hM
  · rw [rieszPotential_eq_zero_of_forall_setLIntegral_ball hαd fun r hr => le_antisymm
      ((setLIntegral_ball_le_measure_mul_maximalFunction hr measure_ball_lt_top.ne).trans_eq
        (by rw [← hM_def, hM, mul_zero])) zero_le]
    exact zero_le
  have hMθ : M ^ (1 - θ) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hM h; linarith]
  rcases eq_or_ne N ∞ with hN | hN
  · rw [hN, ENNReal.top_rpow_of_pos hθ₀, ENNReal.mul_top (mul_ne_zero hC hMθ)]
    exact le_top
  have hf : AEStronglyMeasurable f μ := aestronglyMeasurable_of_eLpNorm_ne_top hN
  -- If `‖f‖_p = 0`, then `f = 0` almost everywhere.
  rcases eq_or_ne N 0 with hN₀ | hN₀
  · have hf₀ : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖(0 : E → ℝ≥0∞) y‖ₑ := by
      filter_upwards [(eLpNorm_eq_zero_iff (f := fun y => ‖f y‖ₑ) (p := p) (by positivity)).1
        (by rw [eLpNorm_eNorm _ hf]; exact hN₀)] with y hy
      simpa using hy
    rw [rieszPotential_congr_ae hf₀, rieszPotential_zero]
    exact zero_le
  rcases eq_or_ne M ∞ with hMt | hMt
  · rw [hMt, ENNReal.top_rpow_of_pos hθ₁, ENNReal.mul_top hC,
      ENNReal.top_mul (by
        rw [Ne, ENNReal.rpow_eq_zero_iff]
        rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hN₀ h; linarith])]
    exact le_top
  -- The main case: split at the radius `R = (N / M) ^ (p / n)`, which makes `R ^ α M` and
  -- `R ^ (α - n / p) N` both equal to `M ^ (1 - θ) N ^ θ`.
  have ha : 0 < M.toReal := ENNReal.toReal_pos hM hMt
  have hb : 0 < N.toReal := ENNReal.toReal_pos hN₀ hN
  have hval : ENNReal.ofReal ((N.toReal / M.toReal) ^ θ * M.toReal) = M ^ (1 - θ) * N ^ θ := by
    have : (N.toReal / M.toReal) ^ θ * M.toReal = M.toReal ^ (1 - θ) * N.toReal ^ θ := by
      rw [Real.div_rpow hb.le ha.le, Real.rpow_sub ha, Real.rpow_one]
      field_simp
    rw [this, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg ha.le hθ₁.le,
      ← ENNReal.ofReal_rpow_of_nonneg hb.le hθ₀.le, ENNReal.ofReal_toReal hMt,
      ENNReal.ofReal_toReal hN]
  set R := (N.toReal / M.toReal) ^ ((p : ℝ) / finrank ℝ E) with hR
  have hR₀ : 0 < R := by positivity
  have hnear : ENNReal.ofReal (R ^ α) * M = M ^ (1 - θ) * N ^ θ := by
    rw [← hval, ← ENNReal.ofReal_toReal hMt, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal ha.le, hR, ← Real.rpow_mul (by positivity)]
    congr 3
    rw [hθ]
    ring
  have hfar : ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) * N = M ^ (1 - θ) * N ^ θ := by
    rw [← hval, ← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal hb.le, hR, ← Real.rpow_mul (by positivity)]
    have hexp : (p : ℝ) / finrank ℝ E * (α - finrank ℝ E / p) = θ - 1 := by
      rw [hθ]
      field_simp
    rw [hexp, Real.rpow_sub_one (by positivity)]
    congr 1
    field_simp
  calc rieszPotential μ α f x
      ≤ hedbergNearConst μ α * ENNReal.ofReal (R ^ α) * M +
          hedbergFarConst μ α p * ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) * N :=
        rieszPotential_le_add hαd hf hp hR₀
    _ = hedbergConst μ α p * M ^ (1 - θ) * N ^ θ := by
        rw [mul_assoc (hedbergNearConst μ α), hnear, mul_assoc (hedbergFarConst μ α p), hfar,
          hedbergConst]
        ring

/-- **Hedberg's inequality**: for `0 < α`, `1 ≤ p` and `α p < n`, the Riesz potential is controlled
pointwise by the Hardy–Littlewood maximal function and the `Lᵖ` norm,

`I_α f (x) ≤ C (M f (x)) ^ (1 - θ) ‖f‖_p ^ θ`, where `θ = α p / n`,

with `C` depending only on `μ`, `α` and `p`. -/
theorem exists_rieszPotential_le_mul_maximalFunction_rpow_mul_eLpNorm_rpow
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (hα : 0 < α) {p : ℝ≥0} (hp : 1 ≤ p)
    (hαp : α * p < finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (f : E → F) (x : E), rieszPotential μ α f x ≤
      C * maximalFunction μ f x ^ (1 - α * p / finrank ℝ E) *
        eLpNorm f p μ ^ (α * p / finrank ℝ E) := by
  refine ⟨(hedbergConst μ α p).toNNReal, fun f x => ?_⟩
  rw [ENNReal.coe_toNNReal (hedbergConst_ne_top hα hp hαp)]
  exact rieszPotential_le_hedbergConst hα hp hαp f x

omit [BorelSpace E] in
/-- In dimension zero the kernel `‖x - y‖ ^ α` vanishes identically for `α > 0`. -/
private theorem rieszPotential_eq_zero_of_subsingleton [Subsingleton E] (hα : 0 < α) :
    rieszPotential μ α f x = 0 := by
  have hk (y : E) : ‖x - y‖ₑ ^ (α - finrank ℝ E) = 0 := by
    rw [Subsingleton.elim x y, sub_self, eNorm_zero, finrank_zero_of_subsingleton, Nat.cast_zero,
      sub_zero, ENNReal.zero_rpow_of_pos hα]
  simp [rieszPotential_def, hk]

/-- The Hardy–Littlewood–Sobolev inequality at a single function `f`, for `n > 0`, given a
constant `K` for the strong-type `(p, p)` maximal inequality at `f`. -/
private theorem eLpNorm_rieszPotential_le_mul [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hα : 0 < α) {p q : ℝ≥0} (hp : 1 ≤ p) (hαp : α * p < finrank ℝ E)
    (hqp : (q : ℝ≥0∞) * ENNReal.ofReal (1 - α * p / finrank ℝ E) = p) (hq : q ≠ 0) {f : E → F}
    (hf : AEStronglyMeasurable f μ) {K : ℝ≥0∞}
    (hK : eLpNorm (maximalFunction μ f) p μ ≤ K * eLpNorm f p μ) :
    eLpNorm (rieszPotential μ α f) q μ ≤
      hedbergConst μ α p * K ^ (1 - α * p / finrank ℝ E) * eLpNorm f p μ := by
  have hd : (0 : ℝ) < finrank ℝ E :=
    (mul_pos hα (by exact_mod_cast zero_lt_one.trans_le hp)).trans hαp
  have hθ₀ : 0 < α * p / finrank ℝ E := by positivity
  have hθ₁ : 0 < 1 - α * p / finrank ℝ E := sub_pos.2 ((div_lt_one hd).2 hαp)
  set θ := α * p / finrank ℝ E with hθ
  set C₀ := hedbergConst μ α p with hC₀
  set N := eLpNorm f p μ with hN
  have hM : AEStronglyMeasurable (maximalFunction μ f) μ :=
    (measurable_maximalFunction μ f).aestronglyMeasurable
  calc eLpNorm (rieszPotential μ α f) q μ
      ≤ eLpNorm (fun x => C₀ * N ^ θ * ‖maximalFunction μ f x‖ₑ ^ (1 - θ)) q μ := by
        refine eLpNorm_mono_eNorm (aemeasurable_rieszPotential hf.eNorm).aestronglyMeasurable
          fun x => ?_
        simp only [eNorm_eq_self]
        refine (rieszPotential_le_hedbergConst hα hp hαp f x).trans_eq ?_
        rw [← hθ, ← hC₀, ← hN]
        ring
    _ = C₀ * N ^ θ * eLpNorm (maximalFunction μ f) p μ ^ (1 - θ) := by
        rw [eLpNorm_const_mul_ennreal_of_pos (by positivity), eLpNorm_eNorm_rpow _ hM hθ₁, hqp]
    _ ≤ C₀ * N ^ θ * (K * N) ^ (1 - θ) := by gcongr
    _ = C₀ * K ^ (1 - θ) * (N ^ θ * N ^ (1 - θ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ₁.le]
        ring
    _ = C₀ * K ^ (1 - θ) * N := by
        rw [ENNReal.rpow_mul_rpow_one_sub _ hθ₀.le (by linarith)]

/-- **The Hardy–Littlewood–Sobolev inequality**: for `0 < α`, `1 < p` and
`1 / q = 1 / p - α / n`, the Riesz potential is bounded from `Lᵖ` to `L^q`,

`‖I_α f‖_q ≤ C ‖f‖_p`,

with `C` depending only on `μ`, `α` and `p`.

The bound has content only for `q ≠ 0`, equivalently `α p < n`. The hypothesis also admits
`q = 0` (the case `α p = n`, since `0⁻¹ = 0`), where the bound is degenerate: it is trivial when
`‖f‖_p = ∞`, and otherwise `f`, hence `I_α f`, is almost everywhere strongly measurable, so
`eLpNorm (I_α f) 0 = 0`. -/
theorem exists_eLpNorm_rieszPotential_le [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hα : 0 < α) {p q : ℝ≥0} (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α / finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ f : E → F, eLpNorm (rieszPotential μ α f) q μ ≤ C * eLpNorm f p μ := by
  -- At `q = 0` the left side vanishes once `‖f‖_p < ∞` makes `I_α f` measurable.
  rcases eq_or_ne q 0 with rfl | hq
  · refine ⟨1, fun f => ?_⟩
    rcases eq_or_ne (eLpNorm f p μ) ∞ with hN | hN
    · simp [hN]
    rw [ENNReal.coe_zero, eLpNorm_exponent_zero (aemeasurable_rieszPotential
      (aestronglyMeasurable_of_eLpNorm_ne_top hN).eNorm).aestronglyMeasurable]
    exact zero_le
  -- In dimension zero the potential vanishes.
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, fun f => ?_⟩
    have : rieszPotential μ α f = 0 := funext fun x => rieszPotential_eq_zero_of_subsingleton hα
    simp [this]
  -- The exponents: `α p < n` and `q (1 - α p / n) = p`.
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast pos_iff_ne_zero.2 hq
  have hαp : α * p < finrank ℝ E := by
    have : α / finrank ℝ E < (p : ℝ)⁻¹ := by linarith [inv_pos.2 hq₀]
    calc α * p < (p : ℝ)⁻¹ * finrank ℝ E * p := by
          gcongr
          rwa [div_lt_iff₀ hd] at this
      _ = finrank ℝ E := by field_simp
  have hqp : (q : ℝ≥0∞) * ENNReal.ofReal (1 - α * p / finrank ℝ E) = p := by
    have h₁ : 1 - α * p / finrank ℝ E = p * (q : ℝ)⁻¹ := by
      rw [hpq]
      field_simp
    have : (q : ℝ) * (1 - α * p / finrank ℝ E) = p := by
      rw [h₁]
      field_simp
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), this,
      ENNReal.ofReal_coe_nnreal]
  -- The strong-type maximal inequality, with the constant `K` of
  -- `eLpNorm_maximalFunction_le` inferred by unification.
  have hp' : 1 < (p : ℝ≥0∞) := by exact_mod_cast hp
  obtain ⟨K, hK, hK_top⟩ : ∃ K : ℝ≥0∞, (∀ f : E → F, AEMeasurable (‖f ·‖ₑ) μ →
      eLpNorm (maximalFunction μ f) p μ ≤ K * eLpNorm f p μ) ∧ K ≠ ∞ :=
    ⟨_, fun _ hf => eLpNorm_maximalFunction_le μ hf hp' ENNReal.coe_ne_top, by finiteness⟩
  -- Enlarging `K` to `max K 1` keeps the bound and makes the constant nonzero.
  set K₁ := max K 1
  have hK₁ (f : E → F) (hf : AEMeasurable (‖f ·‖ₑ) μ) :
      eLpNorm (maximalFunction μ f) p μ ≤ K₁ * eLpNorm f p μ :=
    (hK f hf).trans (by gcongr; exact le_max_left _ _)
  have hK₁_top : K₁ ≠ ∞ := max_ne_top hK_top ENNReal.one_ne_top
  have hK₁₀ : K₁ ≠ 0 := (zero_lt_one.trans_le (le_max_right _ _)).ne'
  set C₀ := hedbergConst μ α p
  have hC : C₀ * K₁ ^ (1 - α * p / finrank ℝ E) ≠ ∞ :=
    ENNReal.mul_ne_top (hedbergConst_ne_top hα hp.le hαp)
      (ENNReal.rpow_ne_top_of_ne_zero hK₁₀ hK₁_top)
  refine ⟨(C₀ * K₁ ^ (1 - α * p / finrank ℝ E)).toNNReal, fun f => ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  rcases eq_or_ne (eLpNorm f p μ) ∞ with hN | hN
  · rw [hN, ENNReal.mul_top (mul_ne_zero hedbergConst_ne_zero
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hK₁₀) hK₁_top).ne')]
    exact le_top
  have hf := aestronglyMeasurable_of_eLpNorm_ne_top hN
  exact eLpNorm_rieszPotential_le_mul hα hp.le hαp hqp hq hf (hK₁ f hf.eNorm)

section VectorValued

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [BorelSpace E] in
/-- The Riesz potential of `f` dominates the Bochner integral of `f` against the Riesz kernel,
for `f` with values in a real normed space. -/
theorem enorm_integral_norm_sub_rpow_smul_le_rieszPotential (μ : Measure E) (α : ℝ) (f : E → G)
    (x : E) : ‖∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f y ∂μ‖ₑ ≤ rieszPotential μ α f x := by
  rw [rieszPotential_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  rw [eNorm_smul]
  gcongr
  -- The real kernel is the extended one, except at `y = x` for a negative exponent, where it is
  -- `0` instead of `∞`.
  rw [← eNorm_norm (x - y)]
  rcases lt_or_ge (α - finrank ℝ E) 0 with hγ | hγ
  · rcases (norm_nonneg (x - y)).eq_or_lt with h | h
    · rw [← h, eNorm_zero, ENNReal.zero_rpow_of_neg hγ]
      exact le_top
    · rw [Real.eNorm_of_nonneg (by positivity), Real.eNorm_of_nonneg h.le,
        ENNReal.ofReal_rpow_of_pos h]
  · exact (Real.eNorm_rpow_of_nonneg (norm_nonneg _) hγ).le

/-- **The Hardy–Littlewood–Sobolev inequality** for the Bochner integral
`∫ ‖x - y‖ ^ (α - n) • f y dμ(y)` of a function with values in a real normed space: for `0 < α`,
`1 < p` and `1 / q = 1 / p - α / n`, there is `C`, depending only on `μ`, `α` and `p`, with
`‖∫ ‖· - y‖ ^ (α - n) • f y dμ(y)‖_q ≤ C ‖f‖_p`. -/
theorem exists_eLpNorm_integral_norm_sub_rpow_smul_le [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hα : 0 < α) {p q : ℝ≥0} (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α / finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ f : E → G,
      eLpNorm (fun x => ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f y ∂μ) q μ ≤ C * eLpNorm f p μ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszPotential_le (F := G) μ hα hp hpq
  -- Enlarging `C` to `C + 1` makes it nonzero, for the case `‖f‖_p = ∞`.
  refine ⟨C + 1, fun f => ?_⟩
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top (by simp)]
    exact le_top
  have hk : Measurable fun z : E × E => ‖z.1 - z.2‖ ^ (α - finrank ℝ E) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun x => ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f y ∂μ) μ :=
    AEStronglyMeasurable.integral_prod_right'
      (f := fun z : E × E => ‖z.1 - z.2‖ ^ (α - finrank ℝ E) • f z.2)
      (hk.aestronglyMeasurable.smul hf.comp_snd)
  calc eLpNorm (fun x => ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f y ∂μ) q μ
      ≤ eLpNorm (rieszPotential μ α f) q μ := by
        refine eLpNorm_mono_eNorm hmeas fun x => ?_
        rw [eNorm_eq_self]
        exact enorm_integral_norm_sub_rpow_smul_le_rieszPotential μ α f x
    _ ≤ C * eLpNorm f p μ := hC f
    _ ≤ (C + 1 : ℝ≥0) * eLpNorm f p μ := by
        gcongr
        exact le_self_add

end VectorValued

end WholeSpace

end TauCeti

end
end
end


/- Source PaperLib.Analysis.FractionalSobolev.RieszChoquard, input SHA256 0be55d78f3cd3a8daba6d15eadc07eb065e5d3b6b9fb7cce57c406df7b16c22e -/
section
















/-!
# Riesz Potentials, Hardy–Littlewood–Sobolev Choquard Forms, and Nemytskii `L^r` Bounds

Let `E` be a finite-dimensional real normed space of dimension `N = Module.finrank ℝ E` equipped
with its Borel `σ`-algebra and an additive Haar measure `μ`, and let `0 < α < N`.

This module develops the Riesz potential operator, the symmetric Hardy–Littlewood–Sobolev (HLS)
Choquard bilinear form on `L^{2N / (N + α)}(E; ℝ)`, and the two-exponent Nemytskii `L^r`
estimates for superlinear primitives `F(t) = ∫ s in (0 : ℝ)..t, f s`, building directly on
`TauCeti.rieszPotential` and `TauCeti.exists_eLpNorm_rieszPotential_le`:

1. **Hardy–Littlewood–Sobolev conjugate exponent and Riesz normalization constant**:
   `TauCeti.hlsExp E α = ENNReal.ofReal (2N / (N + α))`, which satisfies `1 < hlsExp E α < 2` for
   `0 < α < N`, together with its Hölder conjugate `2N / (N - α)` and the classical Riesz
   normalization constant `TauCeti.rieszPotentialConst N α = Γ((N - α) / 2) / (Γ(α / 2) π^{N / 2}
   2^α)`.
2. **Bochner Riesz potential and symmetric Choquard pairing**:
   `TauCeti.rieszBochner μ α g x = ∫ y, ‖x - y‖ ^ (α - N) * g y ∂μ` and
   `TauCeti.choquardPairing μ α g h = ∫ x, g x * rieszBochner μ α h x ∂μ`, together with a.e.
   integrability, product-measure integrability, Fubini symmetry, bilinearity on
   `L^{2N / (N + α)}`, and the Hardy–Littlewood–Sobolev bilinear estimate
   `TauCeti.exists_hls_const`.
3. **Continuous symmetric bilinear form and smooth quadratic energy on `Lp`**:
   `TauCeti.choquardBilinCLM` on `Lp ℝ (hlsExp E α) μ` and `TauCeti.choquardQuad`, with explicit
   Fréchet derivative `TauCeti.hasFDerivAt_choquardQuad` and `C^∞` smoothness
   `TauCeti.contDiff_choquardQuad`.
4. **Domain-authentic witnesses**:
   exact evaluation `TauCeti.rieszConst_three_two` (`A_{3,2} = 1 / (4π)`) and strict positivity
   of `choquardBilinCLM` on the indicator of the unit ball in `ℝ`
   (`TauCeti.choquardBilinCLM_nontrivial`).
5. **Primitives from zero and two-exponent Nemytskii `L^r` estimates**:
   `TauCeti.primitiveFromZero`, fundamental theorem of calculus, evenness for odd `f`, and
   `L^r` bounds for `F ∘ u` and `(f ∘ u) * v` (`TauCeti.eLpNorm_primitiveFromZero_comp_le`,
   `TauCeti.memLp_primitiveFromZero_comp`, `TauCeti.eLpNorm_mul_comp_le`,
   `TauCeti.memLp_mul_comp`).

## Main declarations

* `TauCeti.hlsExp`, `TauCeti.hlsExp_def`, `TauCeti.one_lt_hlsExp`, `TauCeti.hlsExp_lt_two`,
  `TauCeti.hlsExp_ne_zero`, `TauCeti.hlsExp_ne_top`, `TauCeti.hlsExp_toReal`.
* `TauCeti.rieszPotentialConst`, `TauCeti.rieszPotentialConst_def`,
  `TauCeti.rieszPotentialConst_pos`,
  `TauCeti.rieszConst_three_two`.
* `TauCeti.rieszBochner`, `TauCeti.rieszBochner_def`, `TauCeti.rieszBochner_zero`,
  `TauCeti.rieszBochner_nonneg`, `TauCeti.rieszBochner_add`, `TauCeti.rieszBochner_smul`,
  `TauCeti.rieszBochner_congr_ae`.
* `TauCeti.choquardPairing`, `TauCeti.choquardPairing_def`, `TauCeti.choquardPairing_zero_left`,
  `TauCeti.choquardPairing_zero_right`, `TauCeti.choquardPairing_nonneg`,
  `TauCeti.choquardPairing_congr_ae`, `TauCeti.choquardPairing_smul_left`,
  `TauCeti.choquardPairing_smul_right`.
* `TauCeti.ae_integrable_rieszKernel_mul`, `TauCeti.integrable_prod_rieszKernel_mul`,
  `TauCeti.integrable_mul_rieszBochner`, `TauCeti.choquardPairing_symm`,
  `TauCeti.choquardPairing_add_left`, `TauCeti.choquardPairing_add_right`,
  `TauCeti.exists_hls_const`.
* `TauCeti.choquardBilinCLM`, `TauCeti.choquardBilinCLM_apply`, `TauCeti.choquardBilinCLM_symm`,
  `TauCeti.choquardBilinCLM_nonneg`, `TauCeti.choquardQuad`, `TauCeti.choquardQuad_def`,
  `TauCeti.hasFDerivAt_choquardQuad`, `TauCeti.contDiff_choquardQuad`.
* `TauCeti.choquardBilinCLM_indicator_ball_pos`, `TauCeti.choquardBilinCLM_nontrivial`.
* `TauCeti.primitiveFromZero`, `TauCeti.primitiveFromZero_def`, `TauCeti.primitiveFromZero_zero`,
  `TauCeti.hasDerivAt_primitiveFromZero`, `TauCeti.continuous_primitiveFromZero`,
  `TauCeti.primitiveFromZero_neg_of_odd`, `TauCeti.primitiveFromZero_sub_eq_integral`,
  `TauCeti.abs_primitiveFromZero_le`.
* `TauCeti.eLpNorm_primitiveFromZero_comp_le`, `TauCeti.memLp_primitiveFromZero_comp`,
  `TauCeti.eLpNorm_mul_comp_le`, `TauCeti.memLp_mul_comp`.
-/

section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Metric Set Module
open scoped ENNReal NNReal

/-! ### 1. Hardy–Littlewood–Sobolev exponent and Riesz normalization constant -/

section ExponentsAndConstants

/-- The symmetric Hardy–Littlewood–Sobolev exponent `2 N / (N + α)` in `ℝ≥0∞`, where
`N = Module.finrank ℝ E`. For `0 < α < N`, it lies strictly in `(1, 2)` and its Hölder conjugate
`2 N / (N - α)` is the exact HLS target exponent for the Riesz potential of order `α`. -/
def hlsExp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + α))

/-- Unfolded formula for `hlsExp`. -/
theorem hlsExp_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) :
    hlsExp E α = ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + α)) := by
  rfl

/-- The `ℝ≥0` version of `hlsExp E α`, matching `TauCeti.exists_eLpNorm_rieszPotential_le`. -/
private def hlsExpNN (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) : ℝ≥0 :=
  (hlsExp E α).toNNReal

/-- The Hölder conjugate `2 N / (N - α)` in `ℝ≥0`. -/
private def hlsConjNN (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) : ℝ≥0 :=
  Real.toNNReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - α))

section HlsExpProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}

/-- For `0 < α < finrank ℝ E`, `hlsExp E α` is strictly greater than `1`. -/
theorem one_lt_hlsExp (hα₀ : 0 < α) (hαN : α < finrank ℝ E) : (1 : ℝ≥0∞) < hlsExp E α := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have hden : 0 < (finrank ℝ E : ℝ) + α := add_pos hN hα₀
  rw [hlsExp_def, ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity) hden)).mpr ?_
  rw [one_lt_div hden]
  linarith

/-- For `0 < α < finrank ℝ E`, `hlsExp E α` is strictly less than `2`. -/
theorem hlsExp_lt_two (hα₀ : 0 < α) (hαN : α < finrank ℝ E) : hlsExp E α < 2 := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have hden : 0 < (finrank ℝ E : ℝ) + α := add_pos hN hα₀
  rw [hlsExp_def, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr ?_
  rw [div_lt_iff₀ hden]
  linarith

/-- For `0 < α < finrank ℝ E`, `hlsExp E α ≠ 0`. -/
theorem hlsExp_ne_zero (hα₀ : 0 < α) (hαN : α < finrank ℝ E) : hlsExp E α ≠ 0 :=
  (zero_lt_one.trans (one_lt_hlsExp hα₀ hαN)).ne'

/-- For any `α`, `hlsExp E α ≠ ∞`. -/
theorem hlsExp_ne_top : hlsExp E α ≠ ∞ := by
  rw [hlsExp_def]
  exact ENNReal.ofReal_ne_top

/-- For `0 < α < finrank ℝ E`, `(hlsExp E α).toReal = 2 N / (N + α)`. -/
theorem hlsExp_toReal (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    (hlsExp E α).toReal = 2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + α) := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  rw [hlsExp_def, ENNReal.toReal_ofReal (div_nonneg (by positivity) (by positivity))]

private lemma hlsExpNN_coe : ((hlsExpNN E α : ℝ≥0) : ℝ≥0∞) = hlsExp E α :=
  ENNReal.coe_toNNReal hlsExp_ne_top

private lemma hlsExpNN_val (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    (hlsExpNN E α : ℝ) = 2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + α) := by
  change (hlsExp E α).toReal = _
  exact hlsExp_toReal hα₀ hαN

private lemma one_lt_hlsExpNN (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    (1 : ℝ≥0) < hlsExpNN E α := by
  rw [← ENNReal.coe_lt_coe, ENNReal.coe_one, hlsExpNN_coe]
  exact one_lt_hlsExp hα₀ hαN

private lemma hlsConjNN_val (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    (hlsConjNN E α : ℝ) = 2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - α) := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have hsub : 0 < (finrank ℝ E : ℝ) - α := sub_pos.mpr hαN
  exact Real.coe_toNNReal _ (div_nonneg (by positivity) hsub.le)

private lemma hlsConjNN_inv_eq (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    ((hlsConjNN E α : ℝ≥0) : ℝ)⁻¹ = ((hlsExpNN E α : ℝ≥0) : ℝ)⁻¹ - α / (finrank ℝ E : ℝ) := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have hadd : (0 : ℝ) < (finrank ℝ E : ℝ) + α := add_pos hN hα₀
  have hsub : (0 : ℝ) < (finrank ℝ E : ℝ) - α := sub_pos.mpr hαN
  rw [hlsConjNN_val hα₀ hαN, hlsExpNN_val hα₀ hαN]
  field_simp [hN.ne', hadd.ne', hsub.ne']
  ring

private lemma hls_holderConjugate (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    (hlsExpNN E α : ℝ).HolderConjugate (hlsConjNN E α : ℝ) := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have hadd : (0 : ℝ) < (finrank ℝ E : ℝ) + α := add_pos hN hα₀
  have hsub : (0 : ℝ) < (finrank ℝ E : ℝ) - α := sub_pos.mpr hαN
  rw [Real.holderConjugate_iff]
  refine ⟨?_, ?_⟩
  · exact_mod_cast one_lt_hlsExpNN hα₀ hαN
  · rw [hlsExpNN_val hα₀ hαN, hlsConjNN_val hα₀ hαN]
    field_simp [hN.ne', hadd.ne', hsub.ne']
    ring

end HlsExpProps

/-- The classical Riesz potential normalization constant
`A_{N,α} = Γ((N - α) / 2) / (Γ(α / 2) * π ^ (N / 2) * 2 ^ α)`. -/
def rieszPotentialConst (N : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma (((N : ℝ) - α) / 2) /
    (Real.Gamma (α / 2) * Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α)

/-- Unfolded formula for `rieszPotentialConst`. -/
theorem rieszPotentialConst_def (N : ℕ) (α : ℝ) :
    rieszPotentialConst N α =
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.Gamma (α / 2) * Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α) := by
  rfl

/-- For `0 < α < N`, the Riesz potential normalization constant `rieszPotentialConst N α` is
strictly
positive. -/
theorem rieszPotentialConst_pos {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < N) :
    0 < rieszPotentialConst N α := by
  rw [rieszPotentialConst_def]
  have hnum : 0 < Real.Gamma (((N : ℝ) - α) / 2) :=
    Real.Gamma_pos_of_pos (div_pos (sub_pos.mpr hαN) zero_lt_two)
  have hgam : 0 < Real.Gamma (α / 2) :=
    Real.Gamma_pos_of_pos (div_pos hα₀ zero_lt_two)
  have hpi : 0 < Real.pi ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have htwo : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two _
  exact div_pos hnum (mul_pos (mul_pos hgam hpi) htwo)

/-- In dimension `N = 3` and order `α = 2` (the Newtonian/Coulomb potential),
`rieszPotentialConst 3 2 = 1 / (4 * π)`. -/
theorem rieszConst_three_two : rieszPotentialConst 3 2 = 1 / (4 * Real.pi) := by
  rw [rieszPotentialConst_def]
  have h1 : (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 := by norm_num
  have h2 : (2 : ℝ) / 2 = 1 := by norm_num
  have h3 : ((3 : ℕ) : ℝ) / 2 = (1 : ℝ) + 1 / 2 := by norm_num
  rw [h1, h2, h3, Real.Gamma_one_half_eq, Real.Gamma_one, one_mul,
    Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  rw [h22]
  field_simp [hsq, Real.pi_ne_zero]

end ExponentsAndConstants

/-! ### 2. Bochner Riesz potential and symmetric Choquard pairing -/

section RieszBochnerAndPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The unnormalized Bochner Riesz potential of order `α` of a real-valued function `g` with respect
to `μ`: `I_α g (x) = ∫ y, ‖x - y‖ ^ (α - N) * g y ∂μ`, where `N = finrank ℝ E`. -/
def rieszBochner (μ : Measure E) (α : ℝ) (g : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y ∂μ

/-- Unfolded formula for `rieszBochner`. -/
theorem rieszBochner_def (μ : Measure E) (α : ℝ) (g : E → ℝ) (x : E) :
    rieszBochner μ α g x = ∫ y : E, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y ∂μ := by
  rfl

/-- The symmetric Choquard pairing of `g` and `h` against the Riesz kernel of order `α`:
`∫ x, g x * rieszBochner μ α h x ∂μ`. -/
def choquardPairing (μ : Measure E) (α : ℝ) (g h : E → ℝ) : ℝ :=
  ∫ x : E, g x * rieszBochner μ α h x ∂μ

/-- Unfolded formula for `choquardPairing`. -/
theorem choquardPairing_def (μ : Measure E) (α : ℝ) (g h : E → ℝ) :
    choquardPairing μ α g h = ∫ x : E, g x * rieszBochner μ α h x ∂μ := by
  rfl

section BasicAlgebraic

variable {μ : Measure E} {α : ℝ} {g g₁ g₂ h h₁ h₂ : E → ℝ} {x : E}

@[simp, grind =]
theorem rieszBochner_zero (μ : Measure E) (α : ℝ) (x : E) :
    rieszBochner μ α 0 x = 0 := by
  simp [rieszBochner_def]

/-- If `0 ≤ g` almost everywhere, then `0 ≤ rieszBochner μ α g x` for every `x`. -/
theorem rieszBochner_nonneg (hg : ∀ᵐ y ∂μ, 0 ≤ g y) (x : E) :
    0 ≤ rieszBochner μ α g x := by
  rw [rieszBochner_def]
  exact integral_nonneg_of_ae (hg.mono fun y hy ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy)

/-- Additivity of `rieszBochner` at a point `x` under integrability of both summands. -/
theorem rieszBochner_add
    (h₁ : Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g₁ y) μ)
    (h₂ : Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g₂ y) μ) :
    rieszBochner μ α (g₁ + g₂) x = rieszBochner μ α g₁ x + rieszBochner μ α g₂ x := by
  simp only [rieszBochner_def, Pi.add_apply, mul_add]
  exact integral_add h₁ h₂

/-- Scalar homogeneity of `rieszBochner`. -/
@[simp, grind =]
theorem rieszBochner_smul (c : ℝ) (g : E → ℝ) (x : E) :
    rieszBochner μ α (c • g) x = c * rieszBochner μ α g x := by
  simp only [rieszBochner_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, integral_const_mul]

/-- Functions agreeing `μ`-almost everywhere have identical Bochner Riesz potentials. -/
theorem rieszBochner_congr_ae (h : g₁ =ᵐ[μ] g₂) (x : E) :
    rieszBochner μ α g₁ x = rieszBochner μ α g₂ x := by
  rw [rieszBochner_def, rieszBochner_def]
  exact integral_congr_ae (h.mono fun y hy ↦ by dsimp only; rw [hy])

@[simp, grind =]
theorem choquardPairing_zero_left (μ : Measure E) (α : ℝ) (h : E → ℝ) :
    choquardPairing μ α 0 h = 0 := by
  simp [choquardPairing_def]

@[simp, grind =]
theorem choquardPairing_zero_right (μ : Measure E) (α : ℝ) (g : E → ℝ) :
    choquardPairing μ α g 0 = 0 := by
  simp [choquardPairing_def]

/-- If `0 ≤ g` and `0 ≤ h` almost everywhere, then `0 ≤ choquardPairing μ α g h`. -/
theorem choquardPairing_nonneg (hg : ∀ᵐ x ∂μ, 0 ≤ g x) (hh : ∀ᵐ y ∂μ, 0 ≤ h y) :
    0 ≤ choquardPairing μ α g h := by
  rw [choquardPairing_def]
  exact integral_nonneg_of_ae (hg.mono fun x hx ↦
    mul_nonneg hx (rieszBochner_nonneg hh x))

/-- `choquardPairing` respects `μ`-almost-everywhere equality in both arguments. -/
theorem choquardPairing_congr_ae (hg : g₁ =ᵐ[μ] g₂) (hh : h₁ =ᵐ[μ] h₂) :
    choquardPairing μ α g₁ h₁ = choquardPairing μ α g₂ h₂ := by
  rw [choquardPairing_def, choquardPairing_def]
  exact integral_congr_ae (hg.mono fun x hx ↦ by dsimp only; rw [hx, rieszBochner_congr_ae hh x])

/-- Left scalar homogeneity of `choquardPairing`. -/
@[simp, grind =]
theorem choquardPairing_smul_left (c : ℝ) (g h : E → ℝ) :
    choquardPairing μ α (c • g) h = c * choquardPairing μ α g h := by
  simp only [choquardPairing_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Right scalar homogeneity of `choquardPairing`. -/
@[simp, grind =]
theorem choquardPairing_smul_right (c : ℝ) (g h : E → ℝ) :
    choquardPairing μ α g (c • h) = c * choquardPairing μ α g h := by
  simp only [choquardPairing_def, rieszBochner_smul, mul_left_comm, integral_const_mul]

end BasicAlgebraic

/-! ### 3. Hardy–Littlewood–Sobolev integrability, symmetry, and bilinear estimate -/

section HLSEstimate

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {α : ℝ} {g g₁ g₂ h h₁ h₂ : E → ℝ}

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Pointwise extended-norm comparison between the real kernel product `‖x - y‖ ^ (α - N) * g y`
and the extended-real Riesz kernel `‖x - y‖ₑ ^ (α - N) * ‖g y‖ₑ`. -/
private lemma enorm_rieszKernel_mul_le (x y : E) :
    ‖‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y‖ₑ ≤
      ‖x - y‖ₑ ^ (α - (finrank ℝ E : ℝ)) * ‖g y‖ₑ := by
  rw [eNorm_mul]
  gcongr
  rw [← eNorm_norm (x - y)]
  rcases lt_or_ge (α - (finrank ℝ E : ℝ)) 0 with hγ | hγ
  · rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
    · rw [← h0, eNorm_zero, ENNReal.zero_rpow_of_neg hγ]
      exact le_top
    · rw [Real.eNorm_of_nonneg (by positivity), Real.eNorm_of_nonneg hpos.le,
        ENNReal.ofReal_rpow_of_pos hpos]
  · exact (Real.eNorm_rpow_of_nonneg (norm_nonneg _) hγ).le

/-- The Riesz potential `rieszPotential μ α g` lies in `L^{2N/(N-α)}(μ)` whenever
`g ∈ L^{2N/(N+α)}(μ)` and `0 < α < finrank ℝ E`. -/
private lemma eLpNorm_rieszPotential_lt_top (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) :
    eLpNorm (rieszPotential μ α g) (hlsConjNN E α) μ < ∞ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszPotential_le (F := ℝ) μ hα₀
    (one_lt_hlsExpNN hα₀ hαN) (hlsConjNN_inv_eq hα₀ hαN)
  have hle := hC g
  rw [hlsExpNN_coe] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)

/-- Hölder bound pairing `‖g‖ₑ` against `rieszPotential μ α h`. -/
private lemma lintegral_enorm_mul_rieszPotential_le (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) (hh : MemLp h (hlsExp E α) μ) :
    ∫⁻ x : E, ‖g x‖ₑ * rieszPotential μ α h x ∂μ ≤
      eLpNorm g (hlsExp E α) μ * eLpNorm (rieszPotential μ α h) (hlsConjNN E α) μ := by
  have hpq := hls_holderConjugate hα₀ hαN
  have hpot_meas : AEMeasurable (rieszPotential μ α h) μ :=
    aemeasurable_rieszPotential (α := α) hh.aestronglyMeasurable.eNorm
  have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    hg.aestronglyMeasurable.eNorm hpot_meas
  have h1 : (∫⁻ x, ‖g x‖ₑ ^ (hlsExpNN E α : ℝ) ∂μ) ^ (1 / (hlsExpNN E α : ℝ)) =
      eLpNorm g (hlsExp E α) μ := by
    rw [← hlsExpNN_coe, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by exact_mod_cast (zero_lt_one.trans (one_lt_hlsExpNN hα₀ hαN)).ne') ENNReal.coe_ne_top
      hg.aestronglyMeasurable]
    rfl
  have h2 : (∫⁻ x, rieszPotential μ α h x ^ (hlsConjNN E α : ℝ) ∂μ) ^
        (1 / (hlsConjNN E α : ℝ)) =
      eLpNorm (rieszPotential μ α h) (hlsConjNN E α) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by exact_mod_cast hpq.symm.pos.ne') ENNReal.coe_ne_top hpot_meas.aestronglyMeasurable]
    simp only [eNorm_eq_self, ENNReal.coe_toReal]
  rwa [h1, h2] at hmul

/-- For `g ∈ L^{2N/(N+α)}(μ)` (`0 < α < N`), `rieszPotential μ α g x < ∞` for `μ`-a.e. `x`. -/
private lemma ae_rieszPotential_lt_top (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) :
    ∀ᵐ x ∂μ, rieszPotential μ α g x < ∞ := by
  have hlt := eLpNorm_rieszPotential_lt_top hα₀ hαN hg
  have hq0 : (hlsConjNN E α : ℝ≥0∞) ≠ 0 := by
    have hpos : (0 : ℝ) < hlsConjNN E α := (hls_holderConjugate hα₀ hαN).symm.pos
    exact_mod_cast hpos.ne'
  have hpot_meas : AEMeasurable (rieszPotential μ α g) μ :=
    aemeasurable_rieszPotential (α := α) hg.aestronglyMeasurable.eNorm
  have hlin_lt : ∫⁻ x, ‖rieszPotential μ α g x‖ₑ ^ ((hlsConjNN E α : ℝ≥0∞)).toReal ∂μ < ∞ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 ENNReal.coe_ne_top
      hpot_meas.aestronglyMeasurable).mp hlt
  have hae := ae_lt_top' (hpot_meas.pow_const _) hlin_lt.ne
  filter_upwards [hae] with x hx
  have hqpos : 0 < ((hlsConjNN E α : ℝ≥0∞)).toReal := (hls_holderConjugate hα₀ hαN).symm.pos
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos hqpos] at hx
  exact hx.false

/-- For `g ∈ L^{2N/(N+α)}(μ)` (`0 < α < N`), the Riesz kernel product
`y ↦ ‖x - y‖ ^ (α - N) * g y` is Bochner integrable for `μ`-almost every `x`. -/
theorem ae_integrable_rieszKernel_mul (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) :
    ∀ᵐ x ∂μ, Integrable (fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y) μ := by
  filter_upwards [ae_rieszPotential_lt_top hα₀ hαN hg] with x hx
  have hk : Measurable fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) := by fun_prop
  refine ⟨hk.aestronglyMeasurable.mul hg.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  rw [rieszPotential_def] at hx
  exact (lintegral_mono fun y ↦ enorm_rieszKernel_mul_le x y).trans_lt hx

/-- For `g, h ∈ L^{2N/(N+α)}(μ)` (`0 < α < N`), the joint Riesz kernel integrand
`(x, y) ↦ ‖x - y‖ ^ (α - N) * (g x * h y)` is integrable on `(E × E, μ.prod μ)`. -/
theorem integrable_prod_rieszKernel_mul (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) (hh : MemLp h (hlsExp E α) μ) :
    Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (α - (finrank ℝ E : ℝ)) * (g p.1 * h p.2))
      (μ.prod μ) := by
  have hk : Measurable fun p : E × E ↦ ‖p.1 - p.2‖ ^ (α - (finrank ℝ E : ℝ)) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (α - (finrank ℝ E : ℝ)) * (g p.1 * h p.2)) (μ.prod μ) :=
    hk.aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_fst.mul hh.aestronglyMeasurable.comp_snd)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle_tonelli :
      ∫⁻ p : E × E, ‖‖p.1 - p.2‖ ^ (α - (finrank ℝ E : ℝ)) * (g p.1 * h p.2)‖ₑ ∂(μ.prod μ) ≤
        ∫⁻ x : E, ‖g x‖ₑ * rieszPotential μ α h x ∂μ := by
    have hprod_meas : AEMeasurable
        (fun p : E × E ↦ ‖g p.1‖ₑ * (‖p.1 - p.2‖ₑ ^ (α - (finrank ℝ E : ℝ)) * ‖h p.2‖ₑ))
        (μ.prod μ) := by
      have hk_e : Measurable fun p : E × E ↦ ‖p.1 - p.2‖ₑ ^ (α - (finrank ℝ E : ℝ)) := by
        fun_prop
      exact hg.aestronglyMeasurable.eNorm.comp_fst.mul
        (hk_e.aemeasurable.mul hh.aestronglyMeasurable.eNorm.comp_snd)
    calc ∫⁻ p : E × E, ‖‖p.1 - p.2‖ ^ (α - (finrank ℝ E : ℝ)) * (g p.1 * h p.2)‖ₑ ∂(μ.prod μ)
        ≤ ∫⁻ p : E × E, ‖g p.1‖ₑ * (‖p.1 - p.2‖ₑ ^ (α - (finrank ℝ E : ℝ)) * ‖h p.2‖ₑ)
            ∂(μ.prod μ) := by
          refine lintegral_mono fun p ↦ ?_
          rw [mul_left_comm, eNorm_mul]
          exact mul_le_mul_right (enorm_rieszKernel_mul_le p.1 p.2) ‖g p.1‖ₑ
      _ = ∫⁻ x : E, ∫⁻ y : E, ‖g x‖ₑ * (‖x - y‖ₑ ^ (α - (finrank ℝ E : ℝ)) * ‖h y‖ₑ) ∂μ ∂μ :=
          lintegral_prod _ hprod_meas
      _ = ∫⁻ x : E, ‖g x‖ₑ * rieszPotential μ α h x ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [lintegral_const_mul' _ _ eNorm_ne_top, rieszPotential_def]
  exact (hle_tonelli.trans (lintegral_enorm_mul_rieszPotential_le hα₀ hαN hg hh)).trans_lt
    (ENNReal.mul_lt_top hg.eLpNorm_lt_top (eLpNorm_rieszPotential_lt_top hα₀ hαN hh))

/-- For `g, h ∈ L^{2N/(N+α)}(μ)` (`0 < α < N`), `x ↦ g x * rieszBochner μ α h x` is Bochner
integrable. -/
theorem integrable_mul_rieszBochner (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) (hh : MemLp h (hlsExp E α) μ) :
    Integrable (fun x : E ↦ g x * rieszBochner μ α h x) μ := by
  have hprod := integrable_prod_rieszKernel_mul hα₀ hαN hg hh
  have hint := hprod.integral_prod_left
  refine hint.congr (.of_forall fun x ↦ ?_)
  dsimp only
  simp only [rieszBochner_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y ↦ by ring)

/-- Symmetry of `choquardPairing` on `L^{2N/(N+α)}(μ)` (`0 < α < N`), via Fubini's theorem and
`‖x - y‖ = ‖y - x‖`. -/
theorem choquardPairing_symm (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) (hh : MemLp h (hlsExp E α) μ) :
    choquardPairing μ α g h = choquardPairing μ α h g := by
  have hprod := integrable_prod_rieszKernel_mul hα₀ hαN hg hh
  have h1 : choquardPairing μ α g h =
      ∫ x : E, ∫ y : E, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * (g x * h y) ∂μ ∂μ := by
    rw [choquardPairing_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [rieszBochner_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
  have h2 : choquardPairing μ α h g =
      ∫ y : E, ∫ x : E, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * (g x * h y) ∂μ ∂μ := by
    rw [choquardPairing_def]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [rieszBochner_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [norm_sub_rev x y]; ring)
  rw [h1, h2]
  exact integral_integral_swap hprod

/-- Left additivity of `choquardPairing` on `L^{2N/(N+α)}(μ)`. -/
theorem choquardPairing_add_left (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg₁ : MemLp g₁ (hlsExp E α) μ) (hg₂ : MemLp g₂ (hlsExp E α) μ)
    (hh : MemLp h (hlsExp E α) μ) :
    choquardPairing μ α (g₁ + g₂) h =
      choquardPairing μ α g₁ h + choquardPairing μ α g₂ h := by
  simp only [choquardPairing_def, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_rieszBochner hα₀ hαN hg₁ hh)
    (integrable_mul_rieszBochner hα₀ hαN hg₂ hh)

/-- Right additivity of `choquardPairing` on `L^{2N/(N+α)}(μ)`. -/
theorem choquardPairing_add_right (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) (hh₁ : MemLp h₁ (hlsExp E α) μ)
    (hh₂ : MemLp h₂ (hlsExp E α) μ) :
    choquardPairing μ α g (h₁ + h₂) =
      choquardPairing μ α g h₁ + choquardPairing μ α g h₂ := by
  rw [choquardPairing_symm hα₀ hαN hg (hh₁.add hh₂),
    choquardPairing_add_left hα₀ hαN hh₁ hh₂ hg,
    choquardPairing_symm hα₀ hαN hh₁ hg, choquardPairing_symm hα₀ hαN hh₂ hg]

/-- **Symmetric Hardy–Littlewood–Sobolev bilinear inequality**: for `0 < α < finrank ℝ E` and an
additive Haar measure `μ` on `E`, there exists a constant `C > 0` depending only on `μ` and `α`
such that for all `g, h ∈ L^{2N/(N+α)}(μ)`,
`|choquardPairing μ α g h| ≤ C * ‖g‖_{2N/(N+α)} * ‖h‖_{2N/(N+α)}`. -/
theorem exists_hls_const (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ g h : E → ℝ,
      MemLp g (hlsExp E α) μ → MemLp h (hlsExp E α) μ →
      |choquardPairing μ α g h| ≤
        C * (eLpNorm g (hlsExp E α) μ).toReal * (eLpNorm h (hlsExp E α) μ).toReal := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_rieszPotential_le (F := ℝ) μ hα₀
    (one_lt_hlsExpNN hα₀ hαN) (hlsConjNN_inv_eq hα₀ hαN)
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun g h hg hh ↦ ?_⟩
  have hbound_enn :
      ∫⁻ x : E, ‖g x * rieszBochner μ α h x‖ₑ ∂μ ≤
        (C₀ : ℝ≥0∞) * eLpNorm g (hlsExp E α) μ * eLpNorm h (hlsExp E α) μ := by
    calc ∫⁻ x : E, ‖g x * rieszBochner μ α h x‖ₑ ∂μ
        ≤ ∫⁻ x : E, ‖g x‖ₑ * rieszPotential μ α h x ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          rw [eNorm_mul]
          gcongr
          simpa only [rieszBochner_def, smul_eq_mul] using
            enorm_integral_norm_sub_rpow_smul_le_rieszPotential μ α h x
      _ ≤ eLpNorm g (hlsExp E α) μ * eLpNorm (rieszPotential μ α h) (hlsConjNN E α) μ :=
          lintegral_enorm_mul_rieszPotential_le hα₀ hαN hg hh
      _ ≤ eLpNorm g (hlsExp E α) μ * ((C₀ : ℝ≥0∞) * eLpNorm h (hlsExp E α) μ) := by
          have hC' := hC₀ h
          rw [hlsExpNN_coe] at hC'
          gcongr
      _ = (C₀ : ℝ≥0∞) * eLpNorm g (hlsExp E α) μ * eLpNorm h (hlsExp E α) μ := by ring
  have hfin : (C₀ : ℝ≥0∞) * eLpNorm g (hlsExp E α) μ * eLpNorm h (hlsExp E α) μ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hg.eLpNorm_ne_top) hh.eLpNorm_ne_top
  have hreal :
      |choquardPairing μ α g h| ≤
        (C₀ : ℝ) * (eLpNorm g (hlsExp E α) μ).toReal * (eLpNorm h (hlsExp E α) μ).toReal := by
    calc |choquardPairing μ α g h|
        = ‖∫ x : E, g x * rieszBochner μ α h x ∂μ‖ := by
          rw [choquardPairing_def, Real.norm_eq_abs]
      _ ≤ ∫ x : E, ‖g x * rieszBochner μ α h x‖ ∂μ := norm_integral_le_integral_norm _
      _ = (∫⁻ x : E, ‖g x * rieszBochner μ α h x‖ₑ ∂μ).toReal := by
          rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
            (integrable_mul_rieszBochner hα₀ hαN hg hh).aestronglyMeasurable.norm]
          congr 1
          exact lintegral_congr fun x ↦ by rw [ofReal_norm]
      _ ≤ ((C₀ : ℝ≥0∞) * eLpNorm g (hlsExp E α) μ * eLpNorm h (hlsExp E α) μ).toReal :=
          ENNReal.toReal_mono hfin hbound_enn
      _ = (C₀ : ℝ) * (eLpNorm g (hlsExp E α) μ).toReal * (eLpNorm h (hlsExp E α) μ).toReal := by
          simp [ENNReal.toReal_mul]
  have hnonneg : 0 ≤ (eLpNorm g (hlsExp E α) μ).toReal * (eLpNorm h (hlsExp E α) μ).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  calc |choquardPairing μ α g h|
      ≤ (C₀ : ℝ) * (eLpNorm g (hlsExp E α) μ).toReal * (eLpNorm h (hlsExp E α) μ).toReal := hreal
    _ ≤ ((C₀ : ℝ) + 1) * (eLpNorm g (hlsExp E α) μ).toReal *
          (eLpNorm h (hlsExp E α) μ).toReal := by
        nlinarith

end HLSEstimate

end RieszBochnerAndPairing

/-! ### 4. Continuous bilinear Choquard form and smooth quadratic energy on `Lp` -/

section ChoquardBilinCLM

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The symmetric Hardy–Littlewood–Sobolev bilinear form as a continuous bilinear map
`Lp ℝ (hlsExp E α) μ →L[ℝ] Lp ℝ (hlsExp E α) μ →L[ℝ] ℝ`. -/
def choquardBilinCLM {α : ℝ} [Fact (1 ≤ hlsExp E α)] (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    Lp ℝ (hlsExp E α) μ →L[ℝ] Lp ℝ (hlsExp E α) μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun g h : Lp ℝ (hlsExp E α) μ ↦ choquardPairing μ α g h)
      (fun g₁ g₂ h ↦ by
        have hadd := Lp.coeFn_add g₁ g₂
        rw [choquardPairing_congr_ae hadd .rfl]
        exact choquardPairing_add_left hα₀ hαN (Lp.memLp g₁) (Lp.memLp g₂) (Lp.memLp h))
      (fun c g h ↦ by
        have hsmul := Lp.coeFn_smul c g
        rw [choquardPairing_congr_ae hsmul .rfl, choquardPairing_smul_left, smul_eq_mul])
      (fun g h₁ h₂ ↦ by
        have hadd := Lp.coeFn_add h₁ h₂
        rw [choquardPairing_congr_ae .rfl hadd]
        exact choquardPairing_add_right hα₀ hαN (Lp.memLp g) (Lp.memLp h₁) (Lp.memLp h₂))
      (fun c g h ↦ by
        have hsmul := Lp.coeFn_smul c h
        rw [choquardPairing_congr_ae .rfl hsmul, choquardPairing_smul_right, smul_eq_mul]))
    (exists_hls_const μ hα₀ hαN).choose
    (fun g h ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs, Lp.norm_def, Lp.norm_def]
      exact (exists_hls_const μ hα₀ hαN).choose_spec.2 g h (Lp.memLp g) (Lp.memLp h))

/-- Evaluation of `choquardBilinCLM` equals `choquardPairing`. -/
@[simp, grind =]
theorem choquardBilinCLM_apply {α : ℝ} [Fact (1 ≤ hlsExp E α)]
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E) (g h : Lp ℝ (hlsExp E α) μ) :
    choquardBilinCLM E μ hα₀ hαN g h = choquardPairing μ α g h := by
  rfl

/-- `choquardBilinCLM` is symmetric. -/
theorem choquardBilinCLM_symm {α : ℝ} [Fact (1 ≤ hlsExp E α)]
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E) (g h : Lp ℝ (hlsExp E α) μ) :
    choquardBilinCLM E μ hα₀ hαN g h = choquardBilinCLM E μ hα₀ hαN h g :=
  choquardPairing_symm hα₀ hαN (Lp.memLp g) (Lp.memLp h)

/-- `choquardBilinCLM` is nonnegative on almost-everywhere nonnegative `Lp` functions. -/
theorem choquardBilinCLM_nonneg {α : ℝ} [Fact (1 ≤ hlsExp E α)]
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    {g h : Lp ℝ (hlsExp E α) μ} (hg : ∀ᵐ x ∂μ, 0 ≤ g x) (hh : ∀ᵐ y ∂μ, 0 ≤ h y) :
    0 ≤ choquardBilinCLM E μ hα₀ hαN g h :=
  choquardPairing_nonneg hg hh

/-- The quadratic Choquard energy `Q(g) = (1 / 2) * choquardBilinCLM E μ hα₀ hαN g g` on
`Lp ℝ (hlsExp E α) μ`. -/
def choquardQuad {α : ℝ} [Fact (1 ≤ hlsExp E α)] (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (g : Lp ℝ (hlsExp E α) μ) : ℝ :=
  (1 / 2 : ℝ) * choquardBilinCLM E μ hα₀ hαN g g

/-- Unfolded formula for `choquardQuad`. -/
theorem choquardQuad_def {α : ℝ} [Fact (1 ≤ hlsExp E α)] (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (g : Lp ℝ (hlsExp E α) μ) :
    choquardQuad E μ hα₀ hαN g = (1 / 2 : ℝ) * choquardBilinCLM E μ hα₀ hαN g g := by
  rfl

/-- The Fréchet derivative of `choquardQuad` at `g` is `choquardBilinCLM E μ hα₀ hαN g`. -/
theorem hasFDerivAt_choquardQuad {α : ℝ} [Fact (1 ≤ hlsExp E α)]
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E) (g : Lp ℝ (hlsExp E α) μ) :
    HasFDerivAt (choquardQuad E μ hα₀ hαN) (choquardBilinCLM E μ hα₀ hαN g) g := by
  let B := choquardBilinCLM E μ hα₀ hαN
  have hB : HasFDerivAt (fun u ↦ B u u) (B.flip g + B g) g := by
    have h := B.isBoundedBilinearMap.hasFDerivAt (g, g)
    have hc := HasFDerivAt.comp (f := fun u : Lp ℝ (hlsExp E α) μ ↦ (u, u)) g h
      ((hasFDerivAt_id g).prodMk (hasFDerivAt_id g))
    refine hc.congr_fderiv ?_
    ext v
    simp [IsBoundedBilinearMap.deriv, ContinuousLinearMap.flip_apply, add_comm]
  have hQ : HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * B u u) ((1 / 2 : ℝ) • (B.flip g + B g)) g :=
    hB.const_mul (1 / 2 : ℝ)
  have hQ' : HasFDerivAt (choquardQuad E μ hα₀ hαN) ((1 / 2 : ℝ) • (B.flip g + B g)) g :=
    hQ.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  refine hQ'.congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, B]
  rw [choquardBilinCLM_symm E μ hα₀ hαN v g]
  ring

/-- The quadratic Choquard energy `choquardQuad` is `C^∞` on `Lp ℝ (hlsExp E α) μ`. -/
theorem contDiff_choquardQuad {α : ℝ} [Fact (1 ≤ hlsExp E α)]
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    ContDiff ℝ ⊤ (choquardQuad E μ hα₀ hαN) := by
  have hB : ContDiff ℝ ⊤ (fun u : Lp ℝ (hlsExp E α) μ ↦
      choquardBilinCLM E μ hα₀ hαN u u) :=
    (choquardBilinCLM E μ hα₀ hαN).contDiff.clm_apply contDiff_id
  exact contDiff_const.mul hB

end ChoquardBilinCLM

/-! ### 5. Domain-authentic nontriviality witnesses -/

section Witnesses

/-- On `(ℝ, volume)` with `α = 1 / 2`, the indicator of `ball 0 1` belongs to `L^{hlsExp ℝ (1/2)}`
and has strictly positive Choquard self-pairing. -/
theorem choquardBilinCLM_indicator_ball_pos :
    let hα₀ : (0 : ℝ) < 1 / 2 := by norm_num
    let hαN : (1 / 2 : ℝ) < finrank ℝ ℝ := by norm_num
    have : Fact (1 ≤ hlsExp ℝ (1 / 2)) := ⟨(one_lt_hlsExp hα₀ hαN).le⟩
    let g : ℝ → ℝ := (ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
    have hg : MemLp g (hlsExp ℝ (1 / 2)) volume :=
      memLp_indicator_const (hlsExp ℝ (1 / 2)) measurableSet_ball.nullMeasurableSet (1 : ℝ)
        (Or.inr measure_ball_lt_top.ne)
    0 < choquardBilinCLM ℝ volume hα₀ hαN (hg.toLp g) (hg.toLp g) := by
  intro hα₀ hαN _ g hg
  have hEq : choquardBilinCLM ℝ volume hα₀ hαN (hg.toLp g) (hg.toLp g) =
      choquardPairing volume (1 / 2) g g := by
    rw [choquardBilinCLM_apply]
    exact choquardPairing_congr_ae hg.coeFn_toLp hg.coeFn_toLp
  rw [hEq, choquardPairing_def]
  have hball_meas : (0 : ℝ≥0∞) < volume (ball (0 : ℝ) 1) := measure_ball_pos volume 0 one_pos
  have hball_fin : volume (ball (0 : ℝ) 1) < ∞ := measure_ball_lt_top
  have hlower : ∀ x ∈ ball (0 : ℝ) 1,
      (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (volume (ball (0 : ℝ) 1)).toReal ≤
        rieszBochner volume (1 / 2) g x := by
    intro x hx
    rw [rieszBochner_def]
    have hfun : (fun y : ℝ ↦ ‖x - y‖ ^ ((1 / 2 : ℝ) - (finrank ℝ ℝ : ℝ)) * g y) =
        (ball (0 : ℝ) 1).indicator (fun y : ℝ ↦ ‖x - y‖ ^ ((1 / 2 : ℝ) - 1)) := by
      ext y
      simp only [g, indicator, finrank_self, Nat.cast_one]
      split_ifs <;> simp
    rw [hfun, integral_indicator measurableSet_ball]
    have hint_ball : IntegrableOn (fun y : ℝ ↦ ‖x - y‖ ^ ((1 / 2 : ℝ) - 1)) (ball 0 1) volume := by
      have hsub : ball (0 : ℝ) 1 ⊆ ball x 2 := fun y hy ↦ by
        rw [mem_ball] at hx hy ⊢
        calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
          _ < 1 + 1 := add_lt_add hy (by rwa [dist_comm])
          _ = 2 := by norm_num
      have hi := TauCeti.integrableOn_norm_sub_rpow_ball (E := ℝ) (mu := volume)
        (s := (1 / 2 : ℝ) - 1) (by simp) x (R := 2)
      exact hi.mono_set hsub
    have hconst : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) - 1)) (ball 0 1) volume :=
      integrableOn_const hball_fin.ne
    calc (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (volume (ball (0 : ℝ) 1)).toReal
        = ∫ _ in ball (0 : ℝ) 1, (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      _ ≤ ∫ y in ball (0 : ℝ) 1, ‖x - y‖ ^ ((1 / 2 : ℝ) - 1) := by
          refine setIntegral_mono_ae_restrict hconst hint_ball ?_
          have hnull : volume ({x} : Set ℝ) = 0 := measure_singleton x
          filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull),
            ae_restrict_mem measurableSet_ball] with y hy_ne hy_ball
          have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hy_ne (h ▸ rfl)))
          have hle2 : ‖x - y‖ ≤ 2 := by
            rw [← dist_eq_norm]
            rw [mem_ball] at hx hy_ball
            calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
              _ ≤ 1 + 1 := add_le_add hx.le (by rw [dist_comm]; exact hy_ball.le)
              _ = 2 := by norm_num
          exact Real.rpow_le_rpow_of_nonpos hpos hle2 (by norm_num)
  set c : ℝ := (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (volume (ball (0 : ℝ) 1)).toReal
  have hc_pos : 0 < c :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (ENNReal.toReal_pos hball_meas.ne' hball_fin.ne)
  have hconst_int : Integrable ((ball (0 : ℝ) 1).indicator (fun _ : ℝ ↦ c)) volume :=
    (integrableOn_const hball_fin.ne).integrable_indicator measurableSet_ball
  have hint_prod := integrable_mul_rieszBochner hα₀ hαN hg hg
  have hpos_int : 0 < ∫ x : ℝ, (ball (0 : ℝ) 1).indicator (fun _ : ℝ ↦ c) x := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, Measure.real_def]
    exact mul_pos (ENNReal.toReal_pos hball_meas.ne' hball_fin.ne) hc_pos
  refine hpos_int.trans_le (integral_mono hconst_int hint_prod fun x ↦ ?_)
  by_cases hx : x ∈ ball (0 : ℝ) 1
  · simp only [g, indicator_of_mem hx, one_mul]
    exact hlower x hx
  · simp [g, indicator_of_notMem hx]

/-- Non-vacuity witness: on `(ℝ, volume)` with `α = 1 / 2`, the bilinear form `choquardBilinCLM`
is nonzero (strictly positive on a unit-ball indicator). -/
theorem choquardBilinCLM_nontrivial :
    let hα₀ : (0 : ℝ) < 1 / 2 := by norm_num
    let hαN : (1 / 2 : ℝ) < finrank ℝ ℝ := by norm_num
    have : Fact (1 ≤ hlsExp ℝ (1 / 2)) := ⟨(one_lt_hlsExp hα₀ hαN).le⟩
    ∃ g : Lp ℝ (hlsExp ℝ (1 / 2)) volume,
      0 < choquardBilinCLM ℝ volume hα₀ hαN g g := by
  intro hα₀ hαN _
  let g : ℝ → ℝ := (ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hg : MemLp g (hlsExp ℝ (1 / 2)) volume :=
    memLp_indicator_const (hlsExp ℝ (1 / 2)) measurableSet_ball.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_ball_lt_top.ne)
  exact ⟨hg.toLp g, choquardBilinCLM_indicator_ball_pos⟩

end Witnesses

/-! ### 5. Primitives from zero and two-exponent Nemytskii `L^r` estimates -/

section PrimitiveFromZero

/-- The primitive `F(t) = ∫ s in (0 : ℝ)..t, f s` vanishing at `0`. -/
def primitiveFromZero (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f s

/-- Unfolded formula for `primitiveFromZero`. -/
theorem primitiveFromZero_def (f : ℝ → ℝ) (t : ℝ) :
    primitiveFromZero f t = ∫ s in (0 : ℝ)..t, f s := by
  rfl

@[simp, grind =]
theorem primitiveFromZero_zero (f : ℝ → ℝ) : primitiveFromZero f 0 = 0 := by
  simp [primitiveFromZero_def]

/-- Fundamental theorem of calculus for `primitiveFromZero`: if `f` is continuous, then
`primitiveFromZero f` has derivative `f t` at every `t : ℝ`. -/
theorem hasDerivAt_primitiveFromZero {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitiveFromZero f) (f t) t :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl)

/-- If `f` is continuous, then `primitiveFromZero f` is continuous. -/
theorem continuous_primitiveFromZero {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (primitiveFromZero f) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_primitiveFromZero hf t).continuousAt

/-- If `f` is odd (`∀ t, f (-t) = -f t`), then `primitiveFromZero f` is even. -/
theorem primitiveFromZero_neg_of_odd {f : ℝ → ℝ} (hodd : ∀ t : ℝ, f (-t) = -f t) (t : ℝ) :
    primitiveFromZero f (-t) = primitiveFromZero f t := by
  rw [primitiveFromZero_def, primitiveFromZero_def]
  have h1 : (∫ s in (0 : ℝ)..t, f (-s)) = ∫ s in (-t)..(0 : ℝ), f s := by
    simpa only [neg_zero] using
      intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := t)
  calc ∫ s in (0 : ℝ)..(-t), f s
      = -(∫ s in (-t)..(0 : ℝ), f s) := intervalIntegral.integral_symm (-t) 0
    _ = -(∫ s in (0 : ℝ)..t, f (-s)) := by rw [← h1]
    _ = -(∫ s in (0 : ℝ)..t, -f s) := by simp_rw [hodd]
    _ = ∫ s in (0 : ℝ)..t, f s := by rw [intervalIntegral.integral_neg, neg_neg]

/-- Fundamental theorem representation of increments along a segment:
`F(u + h) - F(u) = (∫ θ in (0 : ℝ)..1, f (u + θ * h)) * h`. -/
theorem primitiveFromZero_sub_eq_integral {f : ℝ → ℝ} (hf : Continuous f) (u h : ℝ) :
    primitiveFromZero f (u + h) - primitiveFromZero f u =
      (∫ θ in (0 : ℝ)..1, f (u + θ * h)) * h := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ primitiveFromZero f (u + τ * h)) (f (u + θ * h) * h) θ := by
    intro θ _
    have hlin : HasDerivAt (fun τ : ℝ ↦ u + τ * h) h θ := by
      simpa using ((hasDerivAt_id θ).mul_const h).const_add u
    exact (hasDerivAt_primitiveFromZero hf (u + θ * h)).comp θ hlin
  have hint : IntervalIntegrable (fun θ : ℝ ↦ f (u + θ * h) * h) volume 0 1 :=
    ((hf.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
      continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, zero_mul, add_zero] at hftc
  rw [← hftc, intervalIntegral.integral_mul_const]

/-- Pointwise growth bound for `primitiveFromZero f`: if `f` is continuous and
`|f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1))` with `1 < a` and `1 < b`, then
`|primitiveFromZero f t| ≤ C * (|t| ^ a + |t| ^ b)`. -/
theorem abs_primitiveFromZero_le {f : ℝ → ℝ} (hf : Continuous f) {C a b : ℝ}
    (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1))) (t : ℝ) :
    |primitiveFromZero f t| ≤ C * (|t| ^ a + |t| ^ b) := by
  have hrep := primitiveFromZero_sub_eq_integral hf 0 t
  simp only [zero_add, primitiveFromZero_zero, sub_zero] at hrep
  rw [hrep, abs_mul]
  have hint_le : |∫ θ in (0 : ℝ)..1, f (θ * t)| ≤ C * (|t| ^ (a - 1) + |t| ^ (b - 1)) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun θ : ℝ ↦ f (θ * t)) (C := C * (|t| ^ (a - 1) + |t| ^ (b - 1))) (fun θ hθ ↦ by
        rw [uIoc_of_le zero_le_one] at hθ
        rw [Real.norm_eq_abs]
        have hθt : |θ * t| ≤ |t| := by
          rw [abs_mul, abs_of_nonneg hθ.1.le]
          exact mul_le_of_le_one_left (abs_nonneg t) hθ.2
        refine (hbound (θ * t)).trans ?_
        gcongr)
    simpa [Real.norm_eq_abs] using hnorm
  have hmul_pow : ∀ {q : ℝ}, 1 < q → |t| ^ (q - 1) * |t| = |t| ^ q := fun {q} hq ↦ by
    rcases (abs_nonneg t).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  calc |∫ θ in (0 : ℝ)..1, f (θ * t)| * |t|
      ≤ C * (|t| ^ (a - 1) + |t| ^ (b - 1)) * |t| :=
        mul_le_mul_of_nonneg_right hint_le (abs_nonneg t)
    _ = C * (|t| ^ (a - 1) * |t| + |t| ^ (b - 1) * |t|) := by ring
    _ = C * (|t| ^ a + |t| ^ b) := by rw [hmul_pow ha, hmul_pow hb]

end PrimitiveFromZero

section NemytskiiLpBounds

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Exact scaling `eLpNorm (|u| ^ q) r μ = (eLpNorm u (r * q) μ) ^ q` for `0 < r < ∞`, `0 < q`. -/
theorem eLpNorm_abs_rpow_eq {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hr_top : r ≠ ∞) {q : ℝ} (hq : 0 < q)
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm (fun x ↦ |u x| ^ q) r μ = (eLpNorm u (ENNReal.ofReal (r.toReal * q)) μ) ^ q := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr₀ hr_top
  have h1 := eLpNorm_norm_rpow (μ := μ) (p := r) u hu hq
  simp only [Real.norm_eq_abs] at h1
  rw [h1]
  congr 1
  rw [ENNReal.ofReal_mul hrpos.le, ENNReal.ofReal_toReal hr_top]

/-- Hölder product estimate `eLpNorm ((|u| ^ (q - 1)) * v) r μ ≤ ‖u‖_{rq}^{q-1} * ‖v‖_{rq}`. -/
theorem eLpNorm_abs_rpow_sub_one_mul_le {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hr_top : r ≠ ∞)
    {q : ℝ} (hq : 1 < q) {u v : α → ℝ}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x ↦ |u x| ^ (q - 1) * v x) r μ ≤
      eLpNorm u (ENNReal.ofReal (r.toReal * q)) μ ^ (q - 1) *
        eLpNorm v (ENNReal.ofReal (r.toReal * q)) μ := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr₀ hr_top
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hqpos : 0 < q := by linarith
  set p₁ : ℝ≥0∞ := ENNReal.ofReal (r.toReal * q / (q - 1))
  set p₂ : ℝ≥0∞ := ENNReal.ofReal (r.toReal * q)
  have htriple : ENNReal.HolderTriple p₁ p₂ r := by
    refine ⟨?_⟩
    have hp₁_pos : 0 < r.toReal * q / (q - 1) := by positivity
    have hp₂_pos : 0 < r.toReal * q := by positivity
    rw [← ENNReal.ofReal_inv_of_pos hp₁_pos, ← ENNReal.ofReal_inv_of_pos hp₂_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp₁_pos.le) (inv_nonneg.mpr hp₂_pos.le)]
    conv_rhs => rw [← ENNReal.ofReal_toReal hr_top, ← ENNReal.ofReal_inv_of_pos hrpos]
    congr 1
    field_simp [hrpos.ne', hqpos.ne', hq1.ne']
    ring
  have hmeas_u : AEStronglyMeasurable (fun x ↦ |u x| ^ (q - 1)) μ :=
    (hu.norm.aemeasurable.pow_const (q - 1)).aestronglyMeasurable
  have hhold := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := p₁) (q := p₂) (r := r)
    (· * ·) (1 : ℝ≥0) (by fun_prop) hmeas_u hv (.of_forall fun x ↦ by
      simp [norm_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
  have hp₁_ne0 : p₁ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hpow : eLpNorm (fun x ↦ |u x| ^ (q - 1)) p₁ μ = eLpNorm u p₂ μ ^ (q - 1) := by
    rw [eLpNorm_abs_rpow_eq hp₁_ne0 ENNReal.ofReal_ne_top hq1 hu]
    congr 1
    dsimp [p₁, p₂]
    rw [ENNReal.toReal_ofReal (by positivity)]
    congr 1
    field_simp [hq1.ne']
  simpa only [ENNReal.coe_one, one_mul, hpow] using hhold

/-- **Nemytskii `L^r` norm bound for `primitiveFromZero f ∘ u`**: under
`|f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1))` (`1 < a`, `1 < b`, `1 ≤ r < ∞`),
`eLpNorm (F ∘ u) r μ ≤ C * (‖u‖_{r a}^a + ‖u‖_{r b}^b)`. -/
theorem eLpNorm_primitiveFromZero_comp_le {f : ℝ → ℝ} (hf : Continuous f)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm (fun x ↦ primitiveFromZero f (u x)) r μ ≤
      ENNReal.ofReal C *
        (eLpNorm u (ENNReal.ofReal (r.toReal * a)) μ ^ a +
          eLpNorm u (ENNReal.ofReal (r.toReal * b)) μ ^ b) := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hcomp_meas : AEStronglyMeasurable (fun x ↦ primitiveFromZero f (u x)) μ :=
    (continuous_primitiveFromZero hf).comp_aestronglyMeasurable hu
  have hdom : ∀ x, ‖primitiveFromZero f (u x)‖ ≤ C * (|u x| ^ a + |u x| ^ b) := fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_primitiveFromZero_le hf hC ha hb hbound (u x)
  calc eLpNorm (fun x ↦ primitiveFromZero f (u x)) r μ
      ≤ eLpNorm (fun x ↦ C * (|u x| ^ a + |u x| ^ b)) r μ :=
        eLpNorm_mono_real hcomp_meas hdom
    _ = ENNReal.ofReal C * eLpNorm (fun x ↦ |u x| ^ a + |u x| ^ b) r μ := by
        rw [show (fun x ↦ C * (|u x| ^ a + |u x| ^ b)) = C • (fun x ↦ |u x| ^ a + |u x| ^ b)
          from rfl, eLpNorm_const_smul, Real.eNorm_of_nonneg hC]
    _ ≤ ENNReal.ofReal C *
          (eLpNorm (fun x ↦ |u x| ^ a) r μ + eLpNorm (fun x ↦ |u x| ^ b) r μ) := by
        gcongr; exact eLpNorm_add_le hr1
    _ = ENNReal.ofReal C *
          (eLpNorm u (ENNReal.ofReal (r.toReal * a)) μ ^ a +
            eLpNorm u (ENNReal.ofReal (r.toReal * b)) μ ^ b) := by
        rw [eLpNorm_abs_rpow_eq hr₀ hr_top (by linarith) hu,
          eLpNorm_abs_rpow_eq hr₀ hr_top (by linarith) hu]

/-- **`L^r` membership for `primitiveFromZero f ∘ u`**: if `u ∈ L^{ra}(μ) ∩ L^{rb}(μ)`, then
`primitiveFromZero f ∘ u ∈ L^r(μ)`. -/
theorem memLp_primitiveFromZero_comp {f : ℝ → ℝ} (hf : Continuous f)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    {u : α → ℝ}
    (huA : MemLp u (ENNReal.ofReal (r.toReal * a)) μ)
    (huB : MemLp u (ENNReal.ofReal (r.toReal * b)) μ) :
    MemLp (fun x ↦ primitiveFromZero f (u x)) r μ := by
  refine (eLpNorm_primitiveFromZero_comp_le hf hr1 hr_top hC ha hb hbound
    huA.aestronglyMeasurable).trans_lt ?_
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · exact ENNReal.rpow_lt_top_of_nonneg (by linarith) huA.eLpNorm_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by linarith) huB.eLpNorm_ne_top

/-- **Nemytskii `L^r` norm bound for `(f ∘ u) * v`**: under `|f s| ≤ C * (|s|^{a-1} + |s|^{b-1})`,
`eLpNorm ((f ∘ u) * v) r μ ≤ C * (‖u‖_{ra}^{a-1} ‖v‖_{ra} + ‖u‖_{rb}^{b-1} ‖v‖_{rb})`. -/
theorem eLpNorm_mul_comp_le {f : ℝ → ℝ} (hf : Continuous f)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    {u v : α → ℝ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x ↦ f (u x) * v x) r μ ≤
      ENNReal.ofReal C *
        (eLpNorm u (ENNReal.ofReal (r.toReal * a)) μ ^ (a - 1) *
            eLpNorm v (ENNReal.ofReal (r.toReal * a)) μ +
          eLpNorm u (ENNReal.ofReal (r.toReal * b)) μ ^ (b - 1) *
            eLpNorm v (ENNReal.ofReal (r.toReal * b)) μ) := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hmeas_prod : AEStronglyMeasurable (fun x ↦ f (u x) * v x) μ :=
    (hf.comp_aestronglyMeasurable hu).mul hv
  have hdom : ∀ x, ‖f (u x) * v x‖ ≤ C * (|u x| ^ (a - 1) * |v x| + |u x| ^ (b - 1) * |v x|) :=
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |f (u x)| * |v x|
          ≤ C * (|u x| ^ (a - 1) + |u x| ^ (b - 1)) * |v x| :=
            mul_le_mul_of_nonneg_right (hbound (u x)) (abs_nonneg _)
        _ = C * (|u x| ^ (a - 1) * |v x| + |u x| ^ (b - 1) * |v x|) := by ring
  have hnorm_v : ∀ p, eLpNorm (fun x ↦ |v x|) p μ = eLpNorm v p μ := fun p ↦
    eLpNorm_congr_eNorm_ae hv.norm hv (.of_forall fun _ ↦ by simp)
  have hv_abs : AEStronglyMeasurable (fun x ↦ |v x|) μ := by
    simpa only [Real.norm_eq_abs] using hv.norm
  calc eLpNorm (fun x ↦ f (u x) * v x) r μ
      ≤ eLpNorm (fun x ↦ C * (|u x| ^ (a - 1) * |v x| + |u x| ^ (b - 1) * |v x|)) r μ :=
        eLpNorm_mono_real hmeas_prod hdom
    _ = ENNReal.ofReal C *
          eLpNorm (fun x ↦ |u x| ^ (a - 1) * |v x| + |u x| ^ (b - 1) * |v x|) r μ := by
        rw [show (fun x ↦ C * (|u x| ^ (a - 1) * |v x| + |u x| ^ (b - 1) * |v x|)) =
          C • (fun x ↦ |u x| ^ (a - 1) * |v x| + |u x| ^ (b - 1) * |v x|) from rfl,
          eLpNorm_const_smul, Real.eNorm_of_nonneg hC]
    _ ≤ ENNReal.ofReal C *
          (eLpNorm (fun x ↦ |u x| ^ (a - 1) * |v x|) r μ +
            eLpNorm (fun x ↦ |u x| ^ (b - 1) * |v x|) r μ) := by
        gcongr; exact eLpNorm_add_le hr1
    _ ≤ ENNReal.ofReal C *
          (eLpNorm u (ENNReal.ofReal (r.toReal * a)) μ ^ (a - 1) *
              eLpNorm v (ENNReal.ofReal (r.toReal * a)) μ +
            eLpNorm u (ENNReal.ofReal (r.toReal * b)) μ ^ (b - 1) *
              eLpNorm v (ENNReal.ofReal (r.toReal * b)) μ) := by
        gcongr
        · simpa only [hnorm_v] using eLpNorm_abs_rpow_sub_one_mul_le hr₀ hr_top ha hu hv_abs
        · simpa only [hnorm_v] using eLpNorm_abs_rpow_sub_one_mul_le hr₀ hr_top hb hu hv_abs

/-- **`L^r` membership for `(f ∘ u) * v`**: if `u, v ∈ L^{ra}(μ) ∩ L^{rb}(μ)`, then
`(f ∘ u) * v ∈ L^r(μ)`. -/
theorem memLp_mul_comp {f : ℝ → ℝ} (hf : Continuous f)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    {u v : α → ℝ}
    (huA : MemLp u (ENNReal.ofReal (r.toReal * a)) μ)
    (huB : MemLp u (ENNReal.ofReal (r.toReal * b)) μ)
    (hvA : MemLp v (ENNReal.ofReal (r.toReal * a)) μ)
    (hvB : MemLp v (ENNReal.ofReal (r.toReal * b)) μ) :
    MemLp (fun x ↦ f (u x) * v x) r μ := by
  refine (eLpNorm_mul_comp_le hf hr1 hr_top hC ha hb hbound
    huA.aestronglyMeasurable hvA.aestronglyMeasurable).trans_lt ?_
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) huA.eLpNorm_ne_top)
      hvA.eLpNorm_lt_top
  · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) huB.eLpNorm_ne_top)
      hvB.eLpNorm_lt_top

end NemytskiiLpBounds

end TauCeti

end
end
end


#print axioms TauCeti.integrable_prod_rieszKernel_mul
#print axioms TauCeti.exists_hls_const
#print axioms TauCeti.choquardBilinCLM

import New.Colmez.GramLattice
import New.Colmez.GaussianLatticePoisson
import New.Colmez.GlobalAddChar
import New.Colmez.TraceLattice

/-!
# Poisson summation over the integer points of `K^n` for a totally real field

For a totally real number field `K` and a finite index type `n`, the Minkowski embedding
`vecEmb : K^n → ℝ^{n × InfinitePlace K}`, `x ↦ (σ_v(x_i))_{(i, v)}`, carries the trace form
`vecTraceForm x y = ∑ i, Tr_{K/ℚ}(x_i y_i)` to the standard inner product (`inner_vecEmb`).  By
`New.Colmez.GramLattice` the image of `(𝓞 K)^n` is a lattice whose dual is the image of
`{η | Tr(η_i z) ∈ ℤ for all i and all z ∈ 𝓞 K}` (`mem_span_vecBasis`,
`vecTraceForm_vecBasis_integral_iff`).

`integer_poisson` is Poisson summation for a diagonal complex Gaussian over a coset of
`(𝓞 K)^n`, with absolute convergence of both sides: there is a nonzero real constant `C` (the
inverse covolume of the lattice) with

`∑_{x ∈ (𝓞 K)^n} exp(-∑_{(i,v)} c_{i,v} σ_v(x_i + y_i)²) =
  C ∏_{(i,v)} (π / c_{i,v})^{1/2} ∑_η (∏_{(i,v)} exp(-π² σ_v(η_i)² / c_{i,v})) e(Tr(∑ i, η_i y_i))`.
-/

noncomputable section

namespace ERH.Colmez.Poisson

open NumberField Module Real Complex MeasureTheory

open scoped RealInnerProductSpace FourierTransform

variable (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
  (n : Type*) [Fintype n]

/-- The Minkowski embedding `x ↦ (σ_v(x_i))_{(i, v)}` of `K^n`, as a `ℚ`-linear map. -/
def vecEmb : (n → K) →ₗ[ℚ] EuclideanSpace ℝ (n × InfinitePlace K) where
  toFun x := WithLp.toLp 2 fun p ↦ realEmb K p.2 (x p.1)
  map_add' x y := by
    ext p
    simp
  map_smul' q x := by
    ext p
    simp [Algebra.smul_def]

omit [Fintype n] in
lemma vecEmb_apply (x : n → K) (p : n × InfinitePlace K) :
    vecEmb K n x p = realEmb K p.2 (x p.1) := rfl

omit [NumberField.IsTotallyReal K] in
/-- The trace form `(x, y) ↦ ∑ i, Tr_{K/ℚ}(x_i y_i)` of `K^n`. -/
def vecTraceForm : LinearMap.BilinForm ℚ (n → K) :=
  ∑ i, (Algebra.traceForm ℚ K).comp (LinearMap.proj i) (LinearMap.proj i)

omit [NumberField.IsTotallyReal K] in
lemma vecTraceForm_apply (x y : n → K) :
    vecTraceForm K n x y = ∑ i, Algebra.trace ℚ K (x i * y i) := by
  simp [vecTraceForm, LinearMap.sum_apply, Algebra.traceForm_apply]

omit [NumberField.IsTotallyReal K] in
theorem vecTraceForm_nondegenerate : (vecTraceForm K n).Nondegenerate := by
  classical
  have key : ∀ x : n → K, (∀ y, vecTraceForm K n x y = 0) → x = 0 := by
    intro x hx
    funext i
    refine (traceForm_nondegenerate ℚ K).1 (x i) fun z ↦ ?_
    have h := hx (Pi.single i z)
    rw [vecTraceForm_apply, Finset.sum_eq_single i] at h
    · simpa [Algebra.traceForm_apply] using h
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  refine ⟨key, fun y hy ↦ key y fun x ↦ ?_⟩
  rw [vecTraceForm_apply, ← hy x, vecTraceForm_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

/-- **The Minkowski embedding of `K^n` carries the trace form to the inner product.** -/
theorem inner_vecEmb (x y : n → K) :
    ⟪vecEmb K n x, vecEmb K n y⟫ = ((vecTraceForm K n x y : ℚ) : ℝ) := by
  rw [vecTraceForm_apply, Rat.cast_sum]
  simp only [trace_eq_sum_realEmb, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    vecEmb_apply, map_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  ring

omit [NumberField.IsTotallyReal K] in
/-- The `ℚ`-basis of `K^n` made of an integral basis of `K` in each coordinate. -/
def vecBasis : Basis (Σ _ : n, Free.ChooseBasisIndex ℤ (𝓞 K)) ℚ (n → K) :=
  Pi.basis fun _ ↦ integralBasis K

omit [NumberField.IsTotallyReal K] in
lemma vecBasis_apply [DecidableEq n] (i : n) (j : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    vecBasis K n ⟨i, j⟩ = Pi.single i (integralBasis K j) := by
  rw [vecBasis, Pi.basis_apply]

theorem card_vecBasis :
    Fintype.card (Σ _ : n, Free.ChooseBasisIndex ℤ (𝓞 K)) =
      finrank ℝ (EuclideanSpace ℝ (n × InfinitePlace K)) := by
  rw [finrank_euclideanSpace, Fintype.card_sigma, Fintype.card_prod,
    card_infinitePlace_eq_finrank, Module.finrank_eq_card_basis (integralBasis K)]
  simp

omit [NumberField.IsTotallyReal K] in
/-- **The `ℤ`-span of `vecBasis` is `(𝓞 K)^n`.** -/
theorem mem_span_vecBasis {x : n → K} :
    x ∈ Submodule.span ℤ (Set.range (vecBasis K n)) ↔ ∀ i, IsIntegral ℤ (x i) := by
  classical
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hx
      intro i'
      rw [vecBasis_apply]
      by_cases h : i' = i
      · subst h
        rw [Pi.single_eq_same, integralBasis_apply]
        exact RingOfIntegers.isIntegral_coe _
      · rw [Pi.single_eq_of_ne h]
        exact isIntegral_zero
    | zero => exact fun i ↦ isIntegral_zero
    | add x y _ _ hx hy => exact fun i ↦ (hx i).add (hy i)
    | smul a x _ hx => exact fun i ↦ (hx i).zsmul a
  · intro hx
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hi : x i ∈ Submodule.span ℤ (Set.range (integralBasis K)) :=
      (mem_span_integralBasis K).2 ⟨⟨x i, hx i⟩, rfl⟩
    have hmap : (Submodule.span ℤ (Set.range (integralBasis K))).map
        (LinearMap.single ℤ (fun _ : n ↦ K) i) ≤
          Submodule.span ℤ (Set.range (vecBasis K n)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨i, j⟩, by rw [vecBasis_apply]; rfl⟩
    exact hmap (Submodule.mem_map_of_mem hi)

omit [NumberField.IsTotallyReal K] in
/-- **The trace pairings with `vecBasis` are integers exactly when the trace pairings of each
coordinate with `𝓞 K` are.** -/
theorem vecTraceForm_vecBasis_integral_iff {ξ : n → K} :
    (∀ j, ∃ k : ℤ, vecTraceForm K n ξ (vecBasis K n j) = k) ↔
      ∀ i, ∀ z : 𝓞 K, ∃ k : ℤ, Algebra.trace ℚ K (ξ i * (z : K)) = k := by
  classical
  have key : ∀ i j, vecTraceForm K n ξ (vecBasis K n ⟨i, j⟩) =
      Algebra.trace ℚ K (ξ i * integralBasis K j) := by
    intro i j
    rw [vecTraceForm_apply, vecBasis_apply, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro i' _ hi'
      simp [Pi.single_eq_of_ne hi']
    · simp
  constructor
  · intro h i z
    have hz : (z : K) ∈ Submodule.span ℤ (Set.range (integralBasis K)) :=
      (mem_span_integralBasis K).2 ⟨z, rfl⟩
    suffices H : ∀ w ∈ Submodule.span ℤ (Set.range (integralBasis K)),
        ∃ k : ℤ, Algebra.trace ℚ K (ξ i * w) = k from H _ hz
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      obtain ⟨k, hk⟩ := h ⟨i, j⟩
      exact ⟨k, by rw [← key, hk]⟩
    | zero => exact ⟨0, by simp⟩
    | add u w _ _ hu hw =>
      obtain ⟨k, hk⟩ := hu
      obtain ⟨l, hl⟩ := hw
      exact ⟨k + l, by rw [mul_add, map_add, hk, hl, Int.cast_add]⟩
    | smul a w _ hw =>
      obtain ⟨k, hk⟩ := hw
      exact ⟨a * k, by rw [mul_smul_comm, map_zsmul, hk, zsmul_eq_mul, Int.cast_mul]⟩
  · rintro h ⟨i, j⟩
    obtain ⟨k, hk⟩ := h i (RingOfIntegers.basis K j)
    exact ⟨k, by rw [key, integralBasis_apply]; exact hk⟩

/-- **Poisson summation for a diagonal complex Gaussian over a coset of `(𝓞 K)^n`**, with the
summability of both sides. -/
theorem integer_poisson :
    ∃ C : ℝ, C ≠ 0 ∧ ∀ (c : n × InfinitePlace K → ℂ) (_ : ∀ p, 0 < (c p).re) (y : n → K),
      Summable (fun x : {x : n → K // ∀ i, IsIntegral ℤ (x i)} ↦
        cexp (-∑ p : n × InfinitePlace K, c p * ((realEmb K p.2 (x.1 p.1 + y p.1) : ℝ) : ℂ) ^ 2)) ∧
      Summable (fun η : {η : n → K // ∀ i, ∀ z : 𝓞 K, ∃ k : ℤ,
          Algebra.trace ℚ K (η i * (z : K)) = k} ↦
        (∏ p : n × InfinitePlace K,
            cexp (-(π ^ 2 * ((realEmb K p.2 (η.1 p.1) : ℝ) : ℂ) ^ 2) / c p)) *
          cexp (2 * π * I * ((Algebra.trace ℚ K (∑ i, η.1 i * y i) : ℚ) : ℂ))) ∧
      ∑' x : {x : n → K // ∀ i, IsIntegral ℤ (x i)},
          cexp (-∑ p : n × InfinitePlace K,
            c p * ((realEmb K p.2 (x.1 p.1 + y p.1) : ℝ) : ℂ) ^ 2) =
        (C : ℂ) * ((∏ p : n × InfinitePlace K, (π / c p) ^ (1 / 2 : ℂ)) *
          ∑' η : {η : n → K // ∀ i, ∀ z : 𝓞 K, ∃ k : ℤ,
              Algebra.trace ℚ K (η i * (z : K)) = k},
            (∏ p : n × InfinitePlace K,
                cexp (-(π ^ 2 * ((realEmb K p.2 (η.1 p.1) : ℝ) : ℂ) ^ 2) / c p)) *
              cexp (2 * π * I * ((Algebra.trace ℚ K (∑ i, η.1 i * y i) : ℚ) : ℂ))) := by
  classical
  have hβ := vecTraceForm_nondegenerate K n
  have hρ := inner_vecEmb K n
  have hcard := card_vecBasis K n
  let L := gramLattice (vecBasis K n) (vecEmb K n)
  have : DiscreteTopology L := gramLattice_discreteTopology (vecBasis K n) _ hβ _ hρ hcard
  have : IsZLattice ℝ L := gramLattice_isZLattice (vecBasis K n) _ hβ _ hρ hcard
  let e₁ : {x : n → K // ∀ i, IsIntegral ℤ (x i)} ≃ L :=
    (Equiv.subtypeEquivRight fun _ ↦ (mem_span_vecBasis K n).symm).trans
      (gramEquiv (vecBasis K n) _ hβ _ hρ)
  let e₂ : {η : n → K // ∀ i, ∀ z : 𝓞 K, ∃ k : ℤ, Algebra.trace ℚ K (η i * (z : K)) = k} ≃
      dualLattice L :=
    (Equiv.subtypeEquivRight fun _ ↦ (vecTraceForm_vecBasis_integral_iff K n).symm).trans
      (gramDualEquiv (vecBasis K n) _ hβ _ hρ hcard)
  have he₁ : ∀ x, ((e₁ x : L) : EuclideanSpace ℝ (n × InfinitePlace K)) = vecEmb K n x.1 :=
    fun _ ↦ rfl
  have he₂ : ∀ η, ((e₂ η : dualLattice L) : EuclideanSpace ℝ (n × InfinitePlace K)) =
      vecEmb K n η.1 := fun _ ↦ rfl
  refine ⟨(ZLattice.covolume L)⁻¹, inv_ne_zero (ZLattice.covolume_ne_zero L volume),
    fun c hc y ↦ ?_⟩
  have hc0 : ∀ p, c p ≠ 0 := fun p h ↦ by
    have := hc p
    rw [h, Complex.zero_re] at this
    exact lt_irrefl _ this
  have hA : (∏ p : n × InfinitePlace K, ((π : ℂ) / c p) ^ (1 / 2 : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p _ ↦ Complex.cpow_ne_zero_iff.2
      (Or.inl (div_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) (hc0 p)))
  -- the terms of the two sums, in terms of the Gaussian and its Fourier transform
  have h1 : ∀ x : {x : n → K // ∀ i, IsIntegral ℤ (x i)},
      cexp (-∑ p : n × InfinitePlace K, c p * ((realEmb K p.2 (x.1 p.1 + y p.1) : ℝ) : ℂ) ^ 2) =
        complexGaussian c hc ((e₁ x : L) + vecEmb K n y) := by
    intro x
    rw [complexGaussian_apply, he₁, ← map_add]
    rfl
  have h2 : ∀ η : {η : n → K // ∀ i, ∀ z : 𝓞 K, ∃ k : ℤ,
        Algebra.trace ℚ K (η i * (z : K)) = k},
      𝓕 (complexGaussian c hc : EuclideanSpace ℝ (n × InfinitePlace K) → ℂ) (e₂ η : dualLattice L) *
          (𝐞 ⟪((e₂ η : dualLattice L) : EuclideanSpace ℝ (n × InfinitePlace K)),
            vecEmb K n y⟫ : ℂ) =
        (∏ p : n × InfinitePlace K, ((π : ℂ) / c p) ^ (1 / 2 : ℂ)) *
          ((∏ p : n × InfinitePlace K,
              cexp (-(π ^ 2 * ((realEmb K p.2 (η.1 p.1) : ℝ) : ℂ) ^ 2) / c p)) *
            cexp (2 * π * I * ((Algebra.trace ℚ K (∑ i, η.1 i * y i) : ℚ) : ℂ))) := by
    intro η
    rw [fourier_complexGaussian, Finset.prod_mul_distrib, he₂, hρ, vecTraceForm_apply,
      Real.fourierChar_apply, mul_assoc, map_sum]
    congr 3
    push_cast
    ring
  -- summability
  have hs1 : Summable fun x : {x : n → K // ∀ i, IsIntegral ℤ (x i)} ↦
      complexGaussian c hc ((e₁ x : L) + vecEmb K n y) :=
    e₁.summable_iff.2 (lattice_summable_norm L (complexGaussian c hc) (vecEmb K n y)).of_norm
  have hs2 : Summable fun η : {η : n → K // ∀ i, ∀ z : 𝓞 K, ∃ k : ℤ,
        Algebra.trace ℚ K (η i * (z : K)) = k} ↦
      𝓕 (complexGaussian c hc : EuclideanSpace ℝ (n × InfinitePlace K) → ℂ) (e₂ η : dualLattice L) *
          (𝐞 ⟪((e₂ η : dualLattice L) : EuclideanSpace ℝ (n × InfinitePlace K)),
            vecEmb K n y⟫ : ℂ) :=
    e₂.summable_iff.2 (dualLattice_summable_norm L (complexGaussian c hc) (vecEmb K n y)).of_norm
  refine ⟨(summable_congr h1).2 hs1, (summable_mul_left_iff hA).1 ((summable_congr h2).1 hs2), ?_⟩
  rw [tsum_congr h1, e₁.tsum_eq fun ℓ : L ↦ complexGaussian c hc ((ℓ : L) + vecEmb K n y),
    lattice_poisson_summation L (complexGaussian c hc) (vecEmb K n y), Complex.real_smul]
  congr 1
  rw [← tsum_mul_left, ← tsum_congr h2]
  exact (e₂.tsum_eq fun μ : dualLattice L ↦
    𝓕 (complexGaussian c hc : EuclideanSpace ℝ (n × InfinitePlace K) → ℂ) μ *
      (𝐞 ⟪(μ : EuclideanSpace ℝ (n × InfinitePlace K)), vecEmb K n y⟫ : ℂ)).symm

end ERH.Colmez.Poisson

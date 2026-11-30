import Lib.CM.Colmez.HodgeDualMarked
import Lib.CM.Colmez.IsogenyFormula

/-!
# The parts `h(A, τ)` along a dual pair of homomorphisms: the archimedean half of Theorem 2.2

Yuan–Zhang, proof of Theorem 2.2: for `𝓞_E`-isogenies `f : A → B` and `fᵗ : Bᵗ → Aᵗ` the map
`N(B, τ) → N(A, τ)` is an isometry at the archimedean places, so that
`h(A, τ) − h(B, τ)` is a sum over the finite places.

Here, for dual pairs `(A, A')`, `(B, B')` in eigen-charts with diagonal period data, and
homomorphisms `f : A → B`, `f' : B' → A'` whose lifts `F`, `F'` to the uniformising spaces are
adjoint for the Hodge pairing (`f'` is the dual of `f` on the complex tori) and whose tangent maps
are `diag c`, `diag c'` in the charts (`c i, c' i ∈ K`):

* `norm_mul_norm_mul_norm_eq_of_dual_homs` (at one embedding `σ`):
  `|t_B i| |t_B' i| |σ (c i)| = |t_A i| |t_A' i| |σ (c' i)|`;
* `hodgeMarkedHeight_sub_eq_of_dual_homs`:
  `h(B, i) − h(A, i) = (Σ_σ (log |σ (c' i)| − log |σ (c i)|)) / (2 [K : ℚ])`,
  the logarithm of the absolute norm of `c' i / c i` divided by `2 [K : ℚ]`.

So the archimedean places contribute nothing beyond the algebraic numbers `c i`, `c' i`, and
Theorem 2.2 is the statement that `c' i / c i` has absolute norm one — the content of the finite
places. See `erh/designs/t4-p1-dual-model-and-hodge-pairing-erh-14.md` §12.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module
open scoped ComplexConjugate

/-- The Hodge pairing of two vectors supported at one coordinate. -/
lemma hodgePeriodPairing_single {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (a b : ℂ) :
    ERH.Colmez.hodgePeriodPairing ι (Pi.single i a) (Pi.single i b) =
      (a * conj b).im / Real.pi := by
  change (∑ j, ((Pi.single i a : ι → ℂ) j * conj ((Pi.single i b : ι → ℂ) j)).im) / _ = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- A diagonal matrix applied to a vector supported at one coordinate. -/
lemma diagonal_mulVec_single {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (i : ι)
    (a : ℂ) : (Matrix.diagonal d).mulVec (Pi.single i a) = Pi.single i (d i * a) := by
  funext j
  rw [Matrix.mulVec_diagonal]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

variable {K : Type} [Field K] [NumberField K]
  {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
  {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B] [ModuleObj O A'] [ModuleObj O B']
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
  {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
  {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
  {mA mB mA' mB' : O → Matrix ι ι (of K)}
  (f : A ⟶ B) [IsAdditive f] (f' : B' ⟶ A') [IsAdditive f']

/-- **The archimedean comparison of one marked direction along a dual pair of homomorphisms.**
`F`, `F'` are the lifts of `f`, `f'` to the uniformising spaces, adjoint for the Hodge pairing;
the tangent maps of `f`, `f'` are diagonal in the charts, with entries `c`, `c'`. -/
theorem norm_mul_norm_mul_norm_eq_of_dual_homs
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (hzB' : IsLieChart B' (genericBase K) VB' zB' mB') {σ : K →+* ℂ}
    {eA : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    {eB : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ B)}
    {eA' : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A')}
    {eB' : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ B')}
    {ΛA ΛB ΛA' ΛB' : Submodule ℤ (ι → ℂ)} {tA tB tA' tB' : ι → ℂ} {κA κB κA' κB' : ℝ}
    (hA : IsPeriodDatumOn A zA σ eA ΛA (Matrix.diagonal tA) κA)
    (hB : IsPeriodDatumOn B zB σ eB ΛB (Matrix.diagonal tB) κB)
    (hA' : IsPeriodDatumOn A' zA' σ eA' ΛA' (Matrix.diagonal tA') κA')
    (hB' : IsPeriodDatumOn B' zB' σ eB' ΛB' (Matrix.diagonal tB') κB')
    (htB : ∀ i, tB i ≠ 0) (htA' : ∀ i, tA' i ≠ 0)
    (F F' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hF : ∀ v, eB (F v) = eA v ≫ f)
    (hF' : ∀ v, eA' (F' v) = eB' v ≫ f')
    (hadj : ∀ w z, ERH.Colmez.hodgePeriodPairing ι (F' w) z =
      ERH.Colmez.hodgePeriodPairing ι w (F z))
    {c c' : ι → K}
    (hc : LinearMap.toMatrix' (tangentMapₗ f zB hzA hzB (genDualBase_eq K)) = Matrix.diagonal c)
    (hc' : LinearMap.toMatrix' (tangentMapₗ f' zA' hzB' hzA' (genDualBase_eq K)) =
      Matrix.diagonal c') (i : ι) :
    ‖tB i‖ * ‖tB' i‖ * ‖σ (c i)‖ = ‖tA i‖ * ‖tA' i‖ * ‖σ (c' i)‖ := by
  obtain ⟨-, -, -, holA, -, -, derA, -, -⟩ := hA
  obtain ⟨-, -, -, holB, -, -, derB, -, -⟩ := hB
  obtain ⟨-, -, -, holA', -, -, derA', -, -⟩ := hA'
  obtain ⟨-, -, -, holB', -, -, derB', -, -⟩ := hB'
  have hdetB : (Matrix.diagonal tB).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ ↦ htB j
  have hdetA' : (Matrix.diagonal tA').det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ ↦ htA' j
  -- the lifts on the coordinate lines
  have hFi (ζ : ℂ) : F (Pi.single i (tA i * ζ)) = Pi.single i (tB i * σ (c i) * ζ) := by
    have h := mulVec_eq_of_hom (O := O) f hzA hzB (holA 0) (holB 0) F hF hdetB derA derB
      (Pi.single i ζ)
    rw [hc, Matrix.diagonal_map (map_zero σ), Matrix.diagonal_mul_diagonal,
      diagonal_mulVec_single, diagonal_mulVec_single] at h
    exact h
  have hF'i (ζ : ℂ) : F' (Pi.single i (tB' i * ζ)) = Pi.single i (tA' i * σ (c' i) * ζ) := by
    have h := mulVec_eq_of_hom (O := O) f' hzB' hzA' (holB' 0) (holA' 0) F' hF' hdetA' derB'
      derA' (Pi.single i ζ)
    rw [hc', Matrix.diagonal_map (map_zero σ), Matrix.diagonal_mul_diagonal,
      diagonal_mulVec_single, diagonal_mulVec_single] at h
    exact h
  -- adjointness on the coordinate line
  have key (ζ : ℂ) : (tA' i * σ (c' i) * conj (tA i * ζ)).im =
      (tB' i * conj (tB i * σ (c i) * ζ)).im := by
    have h := hadj (Pi.single i (tB' i * 1)) (Pi.single i (tA i * ζ))
    rw [hF'i 1, hFi ζ, hodgePeriodPairing_single, hodgePeriodPairing_single, mul_one, mul_one]
      at h
    exact (div_left_inj₀ Real.pi_ne_zero).1 h
  have h1 := key 1
  have hI := key Complex.I
  have heq : tA' i * σ (c' i) * conj (tA i) = tB' i * conj (tB i * σ (c i)) := by
    apply Complex.ext
    · have aux (u v : ℂ) : (u * conj (v * Complex.I)).im = -(u * conj v).re := by
        rw [map_mul, Complex.conj_I, ← mul_assoc, mul_neg, Complex.neg_im, Complex.mul_I_im]
      rw [aux, aux] at hI
      exact neg_injective hI
    · simpa using h1
  have hn := congrArg norm heq
  simp only [norm_mul, Complex.norm_conj] at hn
  linarith [hn]

/-- **The archimedean half of Theorem 2.2.** If at every embedding the diagonal period data of
`(A, A')` and `(B, B')` are related as in `norm_mul_norm_mul_norm_eq_of_dual_homs`, the parts of
the heights at the marked direction `i` differ by the logarithms of the tangent entries. -/
theorem hodgeMarkedHeight_sub_eq_of_dual_homs {K : Type} [Field K] [NumberField K] {ι : Type}
    (tA tA' tB tB' : (K →+* ℂ) → ι → ℂ) (c c' : ι → K) (i : ι)
    (htA : ∀ σ, tA σ i ≠ 0) (htA' : ∀ σ, tA' σ i ≠ 0) (htB : ∀ σ, tB σ i ≠ 0)
    (htB' : ∀ σ, tB' σ i ≠ 0) (hc : c i ≠ 0) (hc' : c' i ≠ 0)
    (h : ∀ σ : K →+* ℂ,
      ‖tB σ i‖ * ‖tB' σ i‖ * ‖σ (c i)‖ = ‖tA σ i‖ * ‖tA' σ i‖ * ‖σ (c' i)‖) :
    hodgeMarkedHeight K tB tB' i - hodgeMarkedHeight K tA tA' i =
      (∑ σ : K →+* ℂ, (Real.log ‖σ (c' i)‖ - Real.log ‖σ (c i)‖)) / (2 * finrank ℚ K) := by
  unfold hodgeMarkedHeight
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hσc : ‖σ (c i)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero σ).2 hc)
  have hσc' : ‖σ (c' i)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero σ).2 hc')
  have hl := congrArg Real.log (h σ)
  rw [Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 (htB σ)) (norm_ne_zero_iff.2 (htB' σ))) hσc,
    Real.log_mul (norm_ne_zero_iff.2 (htB σ)) (norm_ne_zero_iff.2 (htB' σ)),
    Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 (htA σ)) (norm_ne_zero_iff.2 (htA' σ))) hσc',
    Real.log_mul (norm_ne_zero_iff.2 (htA σ)) (norm_ne_zero_iff.2 (htA' σ))] at hl
  linarith

/-- The sum over the complex embeddings of `log |σ x|` is the logarithm of the absolute norm. -/
lemma sum_log_norm_embeddings {K : Type} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    ∑ σ : K →+* ℂ, Real.log ‖σ x‖ = Real.log |(Algebra.norm ℚ x : ℝ)| := by
  have h := ds_sum_log_normSq_embeddings x hx
  simp only [Complex.normSq_eq_norm_sq, Real.log_pow] at h
  push_cast at h
  rw [← Finset.mul_sum] at h
  linarith

/-- **The archimedean half of Theorem 2.2, norm form.** Along a dual pair of homomorphisms the
part of the height at the marked direction `i` changes by
`(log |N (c' i)| − log |N (c i)|) / (2 [K : ℚ])`: Theorem 2.2 of Yuan–Zhang is the statement
that the tangent entries `c i` of `f` and `c' i` of its dual have the same absolute norm. -/
theorem hodgeMarkedHeight_sub_eq_log_norm_of_dual_homs {K : Type} [Field K] [NumberField K]
    {ι : Type} (tA tA' tB tB' : (K →+* ℂ) → ι → ℂ) (c c' : ι → K) (i : ι)
    (htA : ∀ σ, tA σ i ≠ 0) (htA' : ∀ σ, tA' σ i ≠ 0) (htB : ∀ σ, tB σ i ≠ 0)
    (htB' : ∀ σ, tB' σ i ≠ 0) (hc : c i ≠ 0) (hc' : c' i ≠ 0)
    (h : ∀ σ : K →+* ℂ,
      ‖tB σ i‖ * ‖tB' σ i‖ * ‖σ (c i)‖ = ‖tA σ i‖ * ‖tA' σ i‖ * ‖σ (c' i)‖) :
    hodgeMarkedHeight K tB tB' i - hodgeMarkedHeight K tA tA' i =
      (Real.log |(Algebra.norm ℚ (c' i) : ℝ)| - Real.log |(Algebra.norm ℚ (c i) : ℝ)|) /
        (2 * finrank ℚ K) := by
  rw [hodgeMarkedHeight_sub_eq_of_dual_homs tA tA' tB tB' c c' i htA htA' htB htB' hc hc' h,
    Finset.sum_sub_distrib, sum_log_norm_embeddings _ hc', sum_log_norm_embeddings _ hc]

end New.Arakelov

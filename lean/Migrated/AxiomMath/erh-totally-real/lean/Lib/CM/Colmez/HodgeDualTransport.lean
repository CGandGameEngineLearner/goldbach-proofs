import Lib.CM.Colmez.HodgeDualIsogeny
import Lib.CM.Colmez.TangentTransport

/-!
# The archimedean half of Theorem 2.2 along a dual pair of transports of points

`norm_mul_norm_mul_norm_eq_of_dual_homs` (`HodgeDualIsogeny.lean`) for transports of points with
tangent maps (`IsTangentTransport`) in place of morphisms of the integral group schemes: the
homomorphisms between CM abelian varieties are given on generic fibres and are transports
(`GenHom.isTangentTransport`) without being extended to the integral models. The proof is the
same, with `mulVec_eq_of_transport`. Its conclusion is the hypothesis `harch` of
`hodgeMarkedHeight_sub_eq_log_norm_of_dual_homs`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
  {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
  {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B] [ModuleObj O A'] [ModuleObj O B']
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
  {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
  {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
  {mA mB mA' mB' : O → Matrix ι ι (of K)}
  {Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B)}
  {Θ' : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ B') →+ (Over.mk (complexBase σ) ⟶ A')}
  {T T' : (ι → K) →ₗ[K] (ι → K)}

omit [ModuleObj O A] [ModuleObj O B'] in
/-- **The archimedean comparison of one marked direction along a dual pair of transports.** The
statement of `norm_mul_norm_mul_norm_eq_of_dual_homs` for two transports of points (for instance
homomorphisms of the generic fibres, `GenHom.isTangentTransport`) in place of morphisms of the
integral schemes: `F`, `F'` are the lifts to the uniformising spaces, adjoint for the Hodge
pairing; the tangent maps are diagonal in the charts, with entries `c`, `c'`. -/
theorem norm_mul_norm_mul_norm_eq_of_dual_transports
    (hΘ : IsTangentTransport zA zB Θ T) (hΘ' : IsTangentTransport zB' zA' Θ' T')
    (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA') {σ : K →+* ℂ}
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
    (F F' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hF : ∀ v, eB (F v) = Θ σ (eA v))
    (hF' : ∀ v, eA' (F' v) = Θ' σ (eB' v))
    (hadj : ∀ w z, ERH.Colmez.hodgePeriodPairing ι (F' w) z =
      ERH.Colmez.hodgePeriodPairing ι w (F z))
    {c c' : ι → K}
    (hc : LinearMap.toMatrix' T = Matrix.diagonal c)
    (hc' : LinearMap.toMatrix' T' = Matrix.diagonal c') (i : ι) :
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
    have h := mulVec_eq_of_transport (O := O) hΘ hzB (holA 0) (holB 0) F hF hdetB derA derB
      (Pi.single i ζ)
    rw [hc, Matrix.diagonal_map (map_zero σ), Matrix.diagonal_mul_diagonal,
      diagonal_mulVec_single, diagonal_mulVec_single] at h
    exact h
  have hF'i (ζ : ℂ) : F' (Pi.single i (tB' i * ζ)) = Pi.single i (tA' i * σ (c' i) * ζ) := by
    have h := mulVec_eq_of_transport (O := O) hΘ' hzA' (holB' 0) (holA' 0) F' hF' hdetA' derB'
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

end New.Arakelov

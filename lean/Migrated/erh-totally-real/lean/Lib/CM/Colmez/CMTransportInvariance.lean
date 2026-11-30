import Lib.CM.Colmez.CMIsogenyInvariance
import Lib.CM.Colmez.TangentTransport

/-!
# Isogeny invariance of the CM Faltings height along a transport of points

`IsFaltingsHeight.eq_of_cm_isogeny` (`CMIsogenyInvariance.lean`) is stated for a morphism
`f : A ⟶ B` of the integral group schemes. A homomorphism between CM abelian varieties is given on
the generic (or complex) fibres, and its extension to the integral models is not available. Its
effect on points and tangent vectors is a transport (`IsTangentTransport`,
`GenHom.isTangentTransport`), and this file proves the invariance for a transport:

* `single_mem_range_of_transport`: a diagonal tangent entry of a transport is an integer when the
  coordinate vectors generate the coordinate lines of the Lie lattices;
* `IsFaltingsHeight.eq_of_cm_transport`: the heights of `A` and `B` in the charts are equal, if
  the transport has `D` points in its kernel over every embedding, tangent map `diag c` with
  `|N (c i)| ^ [E : ℚ] = D ^ [K : ℚ]`, and the two Lie lattices have the same index over the
  standard lattice. The proof is that of `IsFaltingsHeight.eq_of_cm_isogeny`, with
  `IsFaltingsHeight.sub_eq_of_transport`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module

variable {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [NumberField E]
  {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
  {mA mB : 𝓞 E → Matrix ι ι (of K)}

omit [NumberField E] [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B] in
/-- **Integrality of a diagonal tangent entry of a transport.** -/
lemma single_mem_range_of_transport
    {Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B)}
    {T : (ι → K) →ₗ[K] (ι → K)} (hΘ : IsTangentTransport zA zB Θ T) {c : ι → K}
    (hc : LinearMap.toMatrix' T = Matrix.diagonal c) (i : ι)
    (hA : (Pi.single i 1 : ι → K) ∈ lieLattice A zA)
    (hB : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice B zB →
      x ∈ (algebraMap (𝓞 K) K).range) :
    c i ∈ (algebraMap (𝓞 K) K).range := by
  apply hB
  have h := hΘ.lie (Submodule.mem_map_of_mem hA)
  have h2 : T (Pi.single i 1) = Pi.single i (c i) := by
    have h3 := congrArg (fun M ↦ Matrix.mulVec M (Pi.single i (1 : K))) hc
    simp only [LinearMap.toMatrix'_mulVec] at h3
    rw [h3]
    funext j
    rw [Matrix.mulVec_diagonal]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  change T (Pi.single i 1) ∈ lieLattice B zB at h
  rwa [h2] at h

/-- **Isogeny invariance of the Faltings height of CM abelian schemes, for a transport.** The
statement of `IsFaltingsHeight.eq_of_cm_isogeny` for a transport of points with tangent map
`diag c` in place of a morphism of the integral schemes; the norms of the tangent entries are a
hypothesis (`abs_norm_pow_eq_of_local_factorisations` proves it from factorisations through
isogenies of degree prime to `p`). -/
theorem IsFaltingsHeight.eq_of_cm_transport
    {Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B)}
    {T : (ι → K) →ₗ[K] (ι → K)} (hΘ : IsTangentTransport zA zB Θ T) {d d' : ℕ}
    (hsmA : SmoothOfRelativeDimension d A.hom) (hsmB : SmoothOfRelativeDimension d' B.hom)
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hprimA : ∀ (i : ι) (x : K), (Pi.single i x : ι → K) ∈ lieLattice A zA ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB : ∀ (i : ι) (x : K), (Pi.single i x : ι → K) ∈ lieLattice B zB ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    {c : ι → K} (hc0 : ∀ i, c i ≠ 0)
    (hc : LinearMap.toMatrix' T = Matrix.diagonal c)
    {D : ℕ} (hD : D ≠ 0)
    (hdeg : ∀ σ : K →+* ℂ, Nat.card (Θ σ).ker = D)
    (hnorm : ∀ i, |Algebra.norm ℚ (c i)| ^ finrank ℚ E = (D : ℚ) ^ finrank ℚ K)
    (hidx : (stdLattice K ι).toAddSubgroup.relIndex (lieLattice A zA).toAddSubgroup =
      (stdLattice K ι).toAddSubgroup.relIndex (lieLattice B zB).toAddSubgroup)
    (hidx0 : (stdLattice K ι).toAddSubgroup.relIndex (lieLattice A zA).toAddSubgroup ≠ 0)
    (hcard : 2 * Fintype.card ι = finrank ℚ E)
    {xA xB : ℝ} (hA : IsFaltingsHeight A zA xA) (hB : IsFaltingsHeight B zB xB) :
    xB = xA := by
  -- the tangent entries are integers
  have h1A (i : ι) : (Pi.single i 1 : ι → K) ∈ lieLattice A zA := (hprimA i 1).2 ⟨1, map_one _⟩
  have h1B (i : ι) : (Pi.single i 1 : ι → K) ∈ lieLattice B zB := (hprimB i 1).2 ⟨1, map_one _⟩
  have hint (i : ι) : c i ∈ (algebraMap (𝓞 K) K).range :=
    single_mem_range_of_transport hΘ hc i (h1A i) fun x hx ↦ (hprimB i x).1 hx
  choose C hC using hint
  have hC0 (i : ι) : C i ≠ 0 := by
    rintro h0
    apply hc0 i
    rw [← hC i, h0, map_zero]
  -- the tangent map is the diagonal map
  have hT : T = diagLin C := by
    have h := congrArg Matrix.toLin' hc
    rw [Matrix.toLin'_toMatrix'] at h
    rw [h]
    congr 2
    funext i
    exact (hC i).symm
  have hbij : Function.Bijective T := by
    rw [hT]
    exact ⟨diagLin_injective C hC0,
      LinearMap.injective_iff_surjective.mp (diagLin_injective C hC0)⟩
  have hformula := IsFaltingsHeight.sub_eq_of_transport (O := 𝓞 E) hΘ hsmA hsmB hzA hzB hbij hA hB
  -- the index
  have hstdA : stdLattice K ι ≤ lieLattice A zA := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h1A i
  have hstdB : stdLattice K ι ≤ lieLattice B zB := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h1B i
  have hAB := hΘ.lie
  rw [hT] at hAB hformula
  have hmul := relIndex_map_diagonal_mul C hC0 hstdA hstdB hAB
  rw [← hidx] at hmul
  have hindex : ((lieLattice A zA).map ((diagLin C).restrictScalars (𝓞 K))).toAddSubgroup.relIndex
      (lieLattice B zB).toAddSubgroup = ∏ i, (Algebra.norm ℤ (C i)).natAbs := by
    rw [mul_comm] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hidx0) hmul
  -- the logarithm of the index
  have hE : (finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
  have hlog (i : ι) : Real.log ((Algebra.norm ℤ (C i)).natAbs : ℝ) =
      (finrank ℚ K : ℝ) / finrank ℚ E * Real.log D := by
    have h := hnorm i
    have h2 : ((Algebra.norm ℤ (C i)).natAbs : ℝ) = ((|Algebra.norm ℚ (c i)| : ℚ) : ℝ) := by
      rw [← hC i, ← Algebra.coe_norm_int, Nat.cast_natAbs]
      push_cast
      rfl
    have h3 : ((|Algebra.norm ℚ (c i)| : ℚ) : ℝ) ^ finrank ℚ E = (D : ℝ) ^ finrank ℚ K := by
      exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) h
    have h4 := congrArg Real.log h3
    rw [Real.log_pow, Real.log_pow] at h4
    rw [h2]
    field_simp
    linarith
  have hlogidx : Real.log (((lieLattice A zA).map
      ((diagLin C).restrictScalars (𝓞 K))).toAddSubgroup.relIndex
        (lieLattice B zB).toAddSubgroup : ℝ) = (finrank ℚ K : ℝ) / 2 * Real.log D := by
    rw [hindex, Nat.cast_prod, Real.log_prod (fun i _ ↦ by
      have : (Algebra.norm ℤ (C i)) ≠ 0 := Algebra.norm_ne_zero_iff.mpr (hC0 i)
      exact_mod_cast Int.natAbs_ne_zero.mpr this)]
    simp only [hlog, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc2 : (Fintype.card ι : ℝ) = (finrank ℚ E : ℝ) / 2 := by
      have : ((2 * Fintype.card ι : ℕ) : ℝ) = (finrank ℚ E : ℝ) := by rw [hcard]
      push_cast at this
      linarith
    rw [hc2]
    field_simp
  have hsum : ∑ σ : K →+* ℂ,
      Real.log (Nat.card (Θ σ).ker) =
      (finrank ℚ K : ℝ) * Real.log D := by
    simp only [hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [NumberField.Embeddings.card K ℂ]
  rw [hsum, hlogidx] at hformula
  have : xB - xA = 0 := by
    rw [hformula]
    ring
  exact sub_eq_zero.mp this

end New.Arakelov

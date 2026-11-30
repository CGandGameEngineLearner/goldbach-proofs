import Lib.CM.Colmez.CMTransportInvariance
import Lib.CM.Colmez.DiagonalPeriodFamily
import Lib.CM.Colmez.PrimeToPElements
import Lib.CM.Colmez.PrimeToPDegree

/-!
# Isogeny invariance of the CM Faltings height from the lifts of the multiplications

The assembly of `CMTransportInvariance.lean`, `TransportLifts.lean`, `PrimeToPElements.lean` and
`PrimeToPDegree.lean`. Let `A`, `B` be smooth commutative group schemes over `Spec 𝓞 K` with
charts whose coordinate vectors generate the coordinate lines of the Lie lattices, with diagonal
period data `t_A`, `t_B` at one embedding `σ₀` on families `e_A`, `e_B` (the complex tori with
period lattices `Φ(I)`, `Φ(J)` of a CM type `Φ = (emb i)_i`, `2 · #ι = [E : ℚ]`). Suppose that

* every `γ ≠ 0` with `γ I ⊆ J` is realised by a transport of points from `A` to `B` with diagonal
  tangent map whose lift at `σ₀` is `diag (σ₀ (emb i γ))` (`HasDiagonalLiftedTransport`), and
  every `γ ≠ 0` with `γ J ⊆ I` by such a transport from `B` to `A`;
* the transport of one `α` has `D = 𝔑(α I J⁻¹)` points in its kernel over every embedding;
* the two Lie lattices have the same index over the standard lattice.

Then the Faltings heights of `A` and `B` in the charts are equal
(`IsFaltingsHeight.eq_of_cm_lifts`). The isogenies of degree prime to `p` are produced inside the
proof (`exists_primeToP_elements`); nothing about `p`-divisible groups or integral extensions of
the homomorphisms enters.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module FractionalIdeal
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [NumberField E]
  {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
  {mA mB : 𝓞 E → Matrix ι ι (of K)}

/-- **A transport of points with diagonal tangent map whose lift at `σ₀` is `diag φ`.** -/
def HasDiagonalLiftedTransport (zA : ι → Γ(A.left, VA)) (zB : ι → Γ(B.left, VB)) (σ₀ : K →+* ℂ)
    (eA : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ A))
    (eB : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ B)) (φ : ι → ℂ) : Prop :=
  ∃ (Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B))
    (T : (ι → K) →ₗ[K] (ι → K)) (c : ι → K) (F : (ι → ℂ) →L[ℂ] (ι → ℂ)),
    IsTangentTransport zA zB Θ T ∧ LinearMap.toMatrix' T = Matrix.diagonal c ∧
    (∀ v, eB (F v) = Θ σ₀ (eA v)) ∧ ∀ (i : ι) (ζ : ℂ), F (Pi.single i ζ) = Pi.single i (φ i * ζ)

/-- **Isogeny invariance of the CM Faltings height from the lifts of the multiplications.** -/
theorem IsFaltingsHeight.eq_of_cm_lifts {d d' : ℕ}
    (hsmA : SmoothOfRelativeDimension d A.hom) (hsmB : SmoothOfRelativeDimension d' B.hom)
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (emb : ι → (E →+* K)) (hcard : 2 * Fintype.card ι = finrank ℚ E)
    (hprimA : ∀ (i : ι) (x : K), (Pi.single i x : ι → K) ∈ lieLattice A zA ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB : ∀ (i : ι) (x : K), (Pi.single i x : ι → K) ∈ lieLattice B zB ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hidx : (stdLattice K ι).toAddSubgroup.relIndex (lieLattice A zA).toAddSubgroup =
      (stdLattice K ι).toAddSubgroup.relIndex (lieLattice B zB).toAddSubgroup)
    (hidx0 : (stdLattice K ι).toAddSubgroup.relIndex (lieLattice A zA).toAddSubgroup ≠ 0)
    -- period data at one embedding
    {σ₀ : K →+* ℂ} {eA : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ A)}
    {eB : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ B)}
    {tA tB : ι → ℂ}
    (hperA : IsDiagonalPeriodFamily A zA σ₀ eA tA) (hperB : IsDiagonalPeriodFamily B zB σ₀ eB tB)
    (htA : ∀ i, tA i ≠ 0) (htB : ∀ i, tB i ≠ 0)
    -- the ideals and the multiplications
    (I J : FractionalIdeal (𝓞 E)⁰ E) (hI : I ≠ 0) (hJ : J ≠ 0)
    (hAB : ∀ γ : E, γ ≠ 0 → spanSingleton (𝓞 E)⁰ γ * I ≤ J →
      HasDiagonalLiftedTransport zA zB σ₀ eA eB fun i ↦ σ₀ (emb i γ))
    (hBA : ∀ γ : E, γ ≠ 0 → spanSingleton (𝓞 E)⁰ γ * J ≤ I →
      HasDiagonalLiftedTransport zB zA σ₀ eB eA fun i ↦ σ₀ (emb i γ))
    -- the isogeny `α`
    {α : E} (hα : α ≠ 0) (hαIJ : spanSingleton (𝓞 E)⁰ α * I ≤ J)
    {Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B)}
    {T : (ι → K) →ₗ[K] (ι → K)} {c : ι → K} (hΘ : IsTangentTransport zA zB Θ T)
    (hc : LinearMap.toMatrix' T = Matrix.diagonal c)
    (F : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hF : ∀ v, eB (F v) = Θ σ₀ (eA v))
    (hFi : ∀ (i : ι) (ζ : ℂ), F (Pi.single i ζ) = Pi.single i (σ₀ (emb i α) * ζ))
    {D : ℕ} (hD : D ≠ 0) (hDnorm : (D : ℚ) = absNorm (spanSingleton (𝓞 E)⁰ α * I * J⁻¹))
    (hdeg : ∀ σ : K →+* ℂ, Nat.card (Θ σ).ker = D)
    {xA xB : ℝ} (hA : IsFaltingsHeight A zA xA) (hB : IsFaltingsHeight B zB xB) :
    xB = xA := by
  -- the tangent entries of `α`
  have hcα (i : ι) : tB i * σ₀ (c i) = σ₀ (emb i α) * tA i :=
    tangent_entry_of_family_lift (O := 𝓞 E) hΘ hzB hperA hperB htB F hF hc i (hFi i)
  have hc0 (i : ι) : c i ≠ 0 := by
    rintro h0
    have h := hcα i
    rw [h0, map_zero, mul_zero] at h
    exact mul_ne_zero ((map_ne_zero σ₀).2 ((map_ne_zero (emb i)).2 hα)) (htA i) h.symm
  have h1A (i : ι) : (Pi.single i 1 : ι → K) ∈ lieLattice A zA := (hprimA i 1).2 ⟨1, map_one _⟩
  have h1B (i : ι) : (Pi.single i 1 : ι → K) ∈ lieLattice B zB := (hprimB i 1).2 ⟨1, map_one _⟩
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  refine IsFaltingsHeight.eq_of_cm_transport (E := E) hΘ hsmA hsmB hzA hzB hprimA hprimB hc0 hc
    hD hdeg (fun i ↦ ?_) hidx hidx0 hcard hA hB
  have key := abs_norm_pow_eq_of_local_factorisations (emb i) (hc0 i) hDq fun p hp ↦ by
    obtain ⟨β, N, δ, hβ0, hN0, hpN, hδ0, hβIJ, hβtJI, hrel, hnormδ⟩ :=
      exists_primeToP_elements I J hI hJ hα hαIJ hp
    have hNE : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    obtain ⟨Θβ, Tβ, u, Fβ, hΘβ, hu, hFβ, hFβi⟩ := hAB β hβ0 hβIJ
    obtain ⟨Θt, Tt, v, Ft, hΘt, hv, hFt, hFti⟩ :=
      hBA ((N : E) * β⁻¹) (mul_ne_zero hNE (inv_ne_zero hβ0)) hβtJI
    have hu' : tB i * σ₀ (u i) = σ₀ (emb i β) * tA i :=
      tangent_entry_of_family_lift (O := 𝓞 E) hΘβ hzB hperA hperB htB Fβ hFβ hu i (hFβi i)
    have hv' : tA i * σ₀ (v i) = σ₀ (emb i ((N : E) * β⁻¹)) * tB i :=
      tangent_entry_of_family_lift (O := 𝓞 E) hΘt hzA hperB hperA htA Ft hFt hv i (hFti i)
    -- `u i * v i = N`
    have huv : u i * v i = ((N : ℤ) : K) := by
      refine tangent_entries_mul_eq_of_lifts σ₀ i (htA i) (htB i) (N : ℤ) hu' hv' ?_
      rw [← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
      simp
    -- `N * c i = emb i δ * u i`
    have hnc : (((N : ℤ) : K)) * c i = emb i (δ : E) * u i := by
      refine tangent_entry_smul_eq_of_lifts σ₀ i (htB i) (N : ℤ) (emb i (δ : E)) (hcα i) hu' ?_
      have h := congrArg (fun x ↦ σ₀ (emb i x)) hrel
      simp only [map_mul, map_natCast] at h
      simpa using h
    -- integrality of `u i`, `v i`
    obtain ⟨U, hU⟩ := single_mem_range_of_transport hΘβ hu i (h1A i)
      fun x hx ↦ (hprimB i x).1 hx
    obtain ⟨W, hW⟩ := single_mem_range_of_transport hΘt hv i (h1B i)
      fun x hx ↦ (hprimA i x).1 hx
    have hUW : U * W = ((N : ℤ) : 𝓞 K) := by
      apply RingOfIntegers.coe_injective
      push_cast
      change algebraMap (𝓞 K) K U * algebraMap (𝓞 K) K W = _
      rw [hU, hW, huv]
      simp
    have hpNz : ¬(p : ℤ) ∣ (N : ℤ) := fun h ↦ hpN (Int.natCast_dvd_natCast.mp h)
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpow : ¬(p : ℤ) ∣ (N : ℤ) ^ finrank ℚ E := fun h ↦ hpNz (hpi.dvd_of_dvd_pow h)
    -- the sign of the norm of `δ`
    rcases le_total 0 (Algebra.norm ℚ (δ : E)) with hs | hs
    · refine ⟨(δ : E), N, N, U, W, N, (N : ℤ) ^ finrank ℚ E, by exact_mod_cast hδ0, hpNz, hpNz,
        hpNz, hpow, hUW, ?_, ?_⟩
      · rw [hnc]
        congr 1
        exact hU.symm
      · rw [abs_of_nonneg hs, ← hDnorm] at hnormδ
        push_cast
        exact hnormδ
    · refine ⟨(δ : E), N, N, U, W, -(N : ℤ), (N : ℤ) ^ finrank ℚ E, by exact_mod_cast hδ0,
        hpNz, hpNz, fun h ↦ hpNz ((dvd_neg).mp h), hpow, hUW, ?_, ?_⟩
      · rw [hnc]
        congr 1
        exact hU.symm
      · rw [abs_of_nonpos hs, ← hDnorm] at hnormδ
        push_cast
        linarith
  rwa [abs_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hD : (0 : ℚ) < (D : ℚ))] at key

end New.Arakelov

import Lib.CM.Colmez.HodgeDualTransport

/-!
# Tangent entries of a transport from its lift to the uniformising spaces

Let `(Θ, T)` be a transport of points from `A` to `B` (`IsTangentTransport`) with tangent map
`diag c` in the charts, and let `A`, `B` have diagonal period data `t_A`, `t_B` at an embedding
`σ`, on families `e_A`, `e_B`. If a continuous linear `F` lifts `Θ σ` (`e_B ∘ F = Θ σ ∘ e_A`) and
acts on the `i`-th coordinate line by `φ`, then

`t_B i · σ (c i) = φ · t_A i`  (`tangent_entry_of_lift`).

So identities between the lifts at ONE embedding give identities between the tangent entries in
`K` (`σ` is injective):

* `tangent_entries_mul_eq_of_lifts`: for transports `A → B`, `B → A` whose lifts multiply to `N`
  on the `i`-th line, `u i * v i = N`;
* `tangent_entry_smul_eq_of_lifts`: for transports `f`, `β` from `A` to `B` whose lifts satisfy
  `n · φ_f = σ (d) · φ_β` on the `i`-th line (`d ∈ K`), `n * c i = d * u i`.

For CM abelian varieties uniformised by `Φ(I)`, `Φ(J)` the lift of multiplication by `γ` is
`diag (σ γ)`, and these are the relations `βt · β = N`, `N · α = δ · β` in the field.
They are the hypotheses of `abs_norm_eq_of_local_factorisations` and
`abs_norm_pow_eq_of_local_factorisations`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module

variable {K : Type} [Field K] [NumberField K]
  {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
  {mB : O → Matrix ι ι (of K)}

omit [ModuleObj O A] in
/-- **The tangent entry of a transport from its lift.** -/
theorem tangent_entry_of_lift
    {Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B)}
    {T : (ι → K) →ₗ[K] (ι → K)} (hΘ : IsTangentTransport zA zB Θ T)
    (hzB : IsLieChart B (genericBase K) VB zB mB) {σ : K →+* ℂ}
    {eA : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    {eB : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ B)}
    {ΛA ΛB : Submodule ℤ (ι → ℂ)} {tA tB : ι → ℂ} {κA κB : ℝ}
    (hA : IsPeriodDatumOn A zA σ eA ΛA (Matrix.diagonal tA) κA)
    (hB : IsPeriodDatumOn B zB σ eB ΛB (Matrix.diagonal tB) κB)
    (htB : ∀ i, tB i ≠ 0)
    (F : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hF : ∀ v, eB (F v) = Θ σ (eA v))
    {c : ι → K} (hc : LinearMap.toMatrix' T = Matrix.diagonal c)
    (i : ι) {φ : ℂ} (hFi : ∀ ζ : ℂ, F (Pi.single i ζ) = Pi.single i (φ * ζ)) :
    tB i * σ (c i) = φ * tA i := by
  obtain ⟨-, -, -, holA, -, -, derA, -, -⟩ := hA
  obtain ⟨-, -, -, holB, -, -, derB, -, -⟩ := hB
  have hdetB : (Matrix.diagonal tB).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ ↦ htB j
  have h := mulVec_eq_of_transport (O := O) hΘ hzB (holA 0) (holB 0) F hF hdetB derA derB
    (Pi.single i 1)
  rw [hc, Matrix.diagonal_map (map_zero σ), Matrix.diagonal_mul_diagonal,
    diagonal_mulVec_single, diagonal_mulVec_single, hFi] at h
  have h2 := congrFun h i
  simp only [Pi.single_eq_same, mul_one] at h2
  exact h2.symm

/-- **Lifts that multiply to `N` give tangent entries that multiply to `N`.** -/
theorem tangent_entries_mul_eq_of_lifts {K : Type} [Field K] {ι : Type} {u v : ι → K}
    (σ : K →+* ℂ) (i : ι) {tA tB φ φt : ℂ} (htA : tA ≠ 0) (htB : tB ≠ 0) (N : ℤ)
    (h1 : tB * σ (u i) = φ * tA) (h2 : tA * σ (v i) = φt * tB) (hφ : φt * φ = N) :
    u i * v i = N := by
  apply σ.injective
  rw [map_mul, map_intCast]
  have h : (tA * tB) * (σ (u i) * σ (v i)) = (tA * tB) * N := by
    calc (tA * tB) * (σ (u i) * σ (v i)) = (tB * σ (u i)) * (tA * σ (v i)) := by ring
      _ = (φ * tA) * (φt * tB) := by rw [h1, h2]
      _ = (tA * tB) * (φt * φ) := by ring
      _ = (tA * tB) * N := by rw [hφ]
  exact mul_left_cancel₀ (mul_ne_zero htA htB) h

/-- **A linear relation between two lifts gives the same relation between the tangent entries.** -/
theorem tangent_entry_smul_eq_of_lifts {K : Type} [Field K] {ι : Type} {c u : ι → K}
    (σ : K →+* ℂ) (i : ι) {tA tB φf φβ : ℂ} (htB : tB ≠ 0) (n : ℤ) (d : K)
    (h1 : tB * σ (c i) = φf * tA) (h2 : tB * σ (u i) = φβ * tA) (hφ : n * φf = σ d * φβ) :
    (n : K) * c i = d * u i := by
  apply σ.injective
  rw [map_mul, map_mul, map_intCast]
  have h : tB * ((n : ℂ) * σ (c i)) = tB * (σ d * σ (u i)) := by
    calc tB * ((n : ℂ) * σ (c i)) = n * (tB * σ (c i)) := by ring
      _ = (n * φf) * tA := by rw [h1]; ring
      _ = σ d * (φβ * tA) := by rw [hφ]; ring
      _ = tB * (σ d * σ (u i)) := by rw [← h2]; ring
  exact mul_left_cancel₀ htB h

end New.Arakelov

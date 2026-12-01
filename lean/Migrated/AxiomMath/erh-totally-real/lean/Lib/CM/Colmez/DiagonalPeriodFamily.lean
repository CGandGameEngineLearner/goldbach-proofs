import Lib.CM.Colmez.TransportLifts

/-!
# Families of complex points with diagonal periods

`IsDiagonalPeriodFamily A zA σ e t`: the family `e` of points of `A` over the complex base of `σ`
is holomorphic at `0`, and the derivative at `0` of the chart coordinates along `e` is inverse to
`diag t`. These are the two clauses of a diagonal period datum (`IsPeriodDatumOn`) that the
tangent computations use (`IsPeriodDatumOn.isDiagonalPeriodFamily`).

`tangent_entry_of_family_lift` is `tangent_entry_of_lift` (`TransportLifts.lean`) with this weaker
hypothesis: if a continuous linear `F` lifts a transport with tangent map `diag c` and acts on the
`i`-th coordinate line by `φ`, then `t_B i · σ (c i) = φ · t_A i`.

(These declarations were in a later version of `TransportLifts.lean`; that file landed in its
first version, so they are here.)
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

/-- **A family of complex points with diagonal periods in a chart**: `e` is holomorphic at `0`
and the derivative at `0` of the `i`-th coordinate along `e` in the direction `diag t · w` is
`w i`. These are the two clauses of a period datum `IsPeriodDatumOn … (diag t) κ` that the
tangent computations use (`IsPeriodDatumOn.isDiagonalPeriodFamily`); a uniformisation in an
eigen-chart gives them (`exists_eigenChart_isPeriodDatum`, last clause). -/
def IsDiagonalPeriodFamily (A : Over (Spec (of (𝓞 K)))) [AddObj A] {VA : A.left.Opens}
    (zA : ι → Γ(A.left, VA)) (σ : K →+* ℂ) (e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A))
    (t : ι → ℂ) : Prop :=
  HolomorphicAt (fun v ↦ (e v).left) 0 ∧
    ∀ (w : ι → ℂ) (i : ι),
      fderiv ℂ (fun v ↦ PointFn.ofSection (zA i) (of ℂ) (e v).left) 0
        ((Matrix.diagonal t).mulVec w) = w i

omit [NumberField K] [ModuleObj O A] in
/-- A diagonal period datum on a named family is a family with diagonal periods. -/
lemma IsPeriodDatumOn.isDiagonalPeriodFamily {σ : K →+* ℂ}
    {e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)} {Λ : Submodule ℤ (ι → ℂ)} {t : ι → ℂ}
    {κ : ℝ} (h : IsPeriodDatumOn A zA σ e Λ (Matrix.diagonal t) κ) :
    IsDiagonalPeriodFamily A zA σ e t := by
  obtain ⟨-, -, -, hol, -, -, der, -, -⟩ := h
  exact ⟨hol 0, der⟩

omit [ModuleObj O A] in
/-- **The tangent entry of a transport from its lift**, for families with diagonal periods
(`tangent_entry_of_lift` with the hypotheses it uses). -/
theorem tangent_entry_of_family_lift
    {Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B)}
    {T : (ι → K) →ₗ[K] (ι → K)} (hΘ : IsTangentTransport zA zB Θ T)
    (hzB : IsLieChart B (genericBase K) VB zB mB) {σ : K →+* ℂ}
    {eA : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    {eB : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ B)}
    {tA tB : ι → ℂ}
    (hA : IsDiagonalPeriodFamily A zA σ eA tA) (hB : IsDiagonalPeriodFamily B zB σ eB tB)
    (htB : ∀ i, tB i ≠ 0)
    (F : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hF : ∀ v, eB (F v) = Θ σ (eA v))
    {c : ι → K} (hc : LinearMap.toMatrix' T = Matrix.diagonal c)
    (i : ι) {φ : ℂ} (hFi : ∀ ζ : ℂ, F (Pi.single i ζ) = Pi.single i (φ * ζ)) :
    tB i * σ (c i) = φ * tA i := by
  obtain ⟨holA, derA⟩ := hA
  obtain ⟨holB, derB⟩ := hB
  have hdetB : (Matrix.diagonal tB).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ ↦ htB j
  have h := mulVec_eq_of_transport (O := O) hΘ hzB holA holB F hF hdetB derA derB
    (Pi.single i 1)
  rw [hc, Matrix.diagonal_map (map_zero σ), Matrix.diagonal_mul_diagonal,
    diagonal_mulVec_single, diagonal_mulVec_single, hFi] at h
  have h2 := congrFun h i
  simp only [Pi.single_eq_same, mul_one] at h2
  exact h2.symm

end New.Arakelov

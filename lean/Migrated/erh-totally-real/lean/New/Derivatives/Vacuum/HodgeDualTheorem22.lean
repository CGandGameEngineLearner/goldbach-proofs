import Lib.CM.Colmez.HodgeDualLiftInvarianceGen
import Lib.CM.Colmez.HodgeDualLiftArch
import New.Derivatives.Vacuum.DualPeriodPair

/-!
# Theorem 2.2 in charts, with no hypothesis at the other embeddings

`hodgeMarkedHeight_eq_of_dualPeriodTables` is `hodgeMarkedHeight_eq_of_cm_lifts` (Yuan–Zhang,
Theorem 2.2, in charts: the part of the height at one marked direction is the same for two
members of a CM family and their duals) with the archimedean hypothesis `harch` at every
embedding removed:

* at the embedding `σ₀` where the members are constructed, it follows from the two tangent
  entries `hcα`, `hcα'` and `‖φ' i α‖ = ‖φ i α‖` (`norm_mul_norm_mul_norm_eq_of_lift_entries`);
* at every other embedding `σ`, the period tables `tA σ, tA' σ` and `tB σ, tB' σ` are dual period
  pairs (`IsDualPeriodPairAt`: diagonal period data on the conjugate, by an automorphism `s σ`
  of `ℂ` with `s σ ∘ σ₀ = σ`, of the dual pair at `σ₀`), and the comparison is
  `norm_mul_norm_mul_norm_eq_of_dualPeriodPairs`.

Such tables exist for each member separately (`exists_isDualPeriodPairAt`); they depend on the
member, on `σ₀` and on the automorphisms `s σ`, not on the other member. The multiplication by
`α` is given on generic fibres (`q` from the generic fibre of `A` to `B`, `q'` from the generic
fibre of `B'` to `A'`), with diagonal tangent maps `c`, `c'`; its fibres `f`, `f'` at `σ₀` have
lifts `T`, `T'` adjoint for the Hodge pairing, and `f` is an isogeny.

The group objects carry the canonical `ℤ`-module structures; charts for the action of a CM order
are charts for `ℤ`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module FractionalIdeal New
  New.Variety
open ERH.VacuumDescent.CubicalFibreModel
open scoped nonZeroDivisors MonoidalCategory ComplexConjugate

namespace New.Arakelov

variable {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [NumberField E]
  {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
  [ModuleObj ℤ A] [ModuleObj ℤ B] [ModuleObj ℤ A'] [ModuleObj ℤ B']
  {X Y' : Over (Spec (of K))} [AddObj X] [AddObj Y'] [ModuleObj ℤ X] [ModuleObj ℤ Y']
  {pA : (Over.map (genericBase K)).obj X ⟶ A} {q : (Over.map (genericBase K)).obj X ⟶ B}
  {pB' : (Over.map (genericBase K)).obj Y' ⟶ B'} {q' : (Over.map (genericBase K)).obj Y' ⟶ A'}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
  {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
  {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
  {mA mB mA' mB' : ℤ → Matrix ι ι (of K)} {σ₀ : K →+* ℂ}
  {A₀ B₀ A₀' B₀' : Over (Spec (of ℂ))} [IsAbelianScheme A₀] [IsAbelianScheme B₀]
  [IsAbelianScheme A₀'] [IsAbelianScheme B₀'] [ModuleObj ℤ A₀] [ModuleObj ℤ B₀] [ModuleObj ℤ A₀']
  [ModuleObj ℤ B₀']
  {JA JB JA' : Type} [Finite JA] [Finite JA'] {NA : LineBundle A₀.left JA}
  {NB : LineBundle B₀.left JB} {MA' : LineBundle A₀'.left JA'}

/-- **Theorem 2.2 of Yuan–Zhang in charts, from data at one embedding and dual period tables.** -/
theorem hodgeMarkedHeight_eq_of_dualPeriodTables
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (hzB' : IsLieChart B' (genericBase K) VB' zB' mB')
    (τ τ' : E →+* K) (i : ι)
    (hprimA : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice A zA ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice B zB ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimA' : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice A' zA' ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB' : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice B' zB' ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    -- diagonal period data at every embedding (the values), and at `σ₀` (the data)
    (tA tA' tB tB' : (K →+* ℂ) → ι → ℂ)
    (htA : ∀ σ j, tA σ j ≠ 0) (htA' : ∀ σ j, tA' σ j ≠ 0) (htB : ∀ σ j, tB σ j ≠ 0)
    (htB' : ∀ σ j, tB' σ j ≠ 0)
    {eA : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ A)}
    {eB : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ B)}
    {eA' : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ A')}
    {eB' : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ B')}
    (hperA : IsDiagonalPeriodFamily A zA σ₀ eA (tA σ₀))
    (hperB : IsDiagonalPeriodFamily B zB σ₀ eB (tB σ₀))
    (hperA' : IsDiagonalPeriodFamily A' zA' σ₀ eA' (tA' σ₀))
    (hperB' : IsDiagonalPeriodFamily B' zB' σ₀ eB' (tB' σ₀))
    -- the lifts: multiplicative characters of `E` on each line, `τ`, `τ'` on the `i`-th
    {φ φ' : ι → E → ℂ} (hφ : ∀ j, ∀ x y : E, φ j (x * y) = φ j x * φ j y)
    (hφ' : ∀ j, ∀ x y : E, φ' j (x * y) = φ' j x * φ' j y)
    (hφτ : ∀ x : E, φ i x = σ₀ (τ x)) (hφτ' : ∀ x : E, φ' i x = σ₀ (τ' x))
    -- the ideals and the multiplications, on both sides
    (I J : FractionalIdeal (𝓞 E)⁰ E) (hI : I ≠ 0) (hJ : J ≠ 0)
    (hAB : ∀ γ : E, γ ≠ 0 → spanSingleton (𝓞 E)⁰ γ * I ≤ J →
      HasDiagonalLiftedTransport zA zB σ₀ eA eB fun j ↦ φ j γ)
    (hBA : ∀ γ : E, γ ≠ 0 → spanSingleton (𝓞 E)⁰ γ * J ≤ I →
      HasDiagonalLiftedTransport zB zA σ₀ eB eA fun j ↦ φ j γ)
    (hB'A' : ∀ γ : E, γ ≠ 0 → spanSingleton (𝓞 E)⁰ γ * I ≤ J →
      HasDiagonalLiftedTransport zB' zA' σ₀ eB' eA' fun j ↦ φ' j γ)
    (hA'B' : ∀ γ : E, γ ≠ 0 → spanSingleton (𝓞 E)⁰ γ * J ≤ I →
      HasDiagonalLiftedTransport zA' zB' σ₀ eA' eB' fun j ↦ φ' j γ)
    -- the isogeny `α`: tangent entries of its two transports
    {α : E} (hα : α ≠ 0) (hαIJ : spanSingleton (𝓞 E)⁰ α * I ≤ J) {c c' : ι → K}
    (hcα : tB σ₀ i * σ₀ (c i) = φ i α * tA σ₀ i)
    (hcα' : tA' σ₀ i * σ₀ (c' i) = φ' i α * tB' σ₀ i)
    (hφn : ‖φ' i α‖ = ‖φ i α‖)
    -- the multiplication by `α` on generic fibres, with tangent maps `diag c`, `diag c'`
    (hpA : IsGroupBaseChange (R := ℤ) (genericBase K) pA) (hq : IsAdditivePush q)
    (hpB' : IsGroupBaseChange (R := ℤ) (genericBase K) pB') (hq' : IsAdditivePush q')
    [UniversallyClosed B.hom] [UniversallyClosed A'.hom]
    (hdivA : HasDivisorialPoints A) (hdivB' : HasDivisorialPoints B') {n n' : ℕ}
    (hsmB : SmoothOfRelativeDimension n B.hom) (hsmA' : SmoothOfRelativeDimension n' A'.hom)
    (hc : LinearMap.toMatrix' (GenHom.genTangentMapₗ hpA hq zB hzA hzB (genDualBase_eq K)) =
      Matrix.diagonal c)
    (hc' : LinearMap.toMatrix' (GenHom.genTangentMapₗ hpB' hq' zA' hzB' hzA' (genDualBase_eq K)) =
      Matrix.diagonal c')
    -- the automorphisms of `ℂ` carrying `σ₀` to the other embeddings
    (s : (K →+* ℂ) → (ℂ ≃+* ℂ)) (hs : ∀ (σ : K →+* ℂ) (x : K), s σ (σ₀ x) = σ x)
    -- the complex fibres at `σ₀`: dual pairs, the fibres of the multiplication by `α`
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A}
    {rB₀ : (Over.map (complexBase σ₀)).obj B₀ ⟶ B}
    (hrB₀ : IsGroupBaseChange (complexBase σ₀) rB₀)
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A'}
    (hrA₀' : IsGroupBaseChange (complexBase σ₀) rA₀')
    {rB₀' : (Over.map (complexBase σ₀)).obj B₀' ⟶ B'}
    (ρX₀ : A₀.left ⟶ X.left) (hX₀ : ρX₀ ≫ X.hom = A₀.hom ≫ Spec.map (ofHom σ₀))
    (hXA₀ : ρX₀ ≫ pA.left = rA₀.left)
    (ρY₀ : B₀'.left ⟶ Y'.left) (hY₀ : ρY₀ ≫ Y'.hom = B₀'.hom ≫ Spec.map (ofHom σ₀))
    (hYB₀ : ρY₀ ≫ pB'.left = rB₀'.left)
    {uA : Uniformisation A₀ (ι → ℂ)} {uB : Uniformisation B₀ (ι → ℂ)}
    {uA' : Uniformisation A₀' (ι → ℂ)} {uB' : Uniformisation B₀' (ι → ℂ)}
    (embA : NA.IsProjEmbedding A₀.hom) (parA : NA.picClass.ParallelogramLaw)
    (embA' : MA'.IsProjEmbedding A₀'.hom) (parA' : MA'.picClass.ParallelogramLaw)
    (parB : NB.picClass.ParallelogramLaw)
    (f : A₀ ⟶ B₀) [IsAdditive f] (hf : f.left ≫ rB₀.left = ρX₀ ≫ q.left)
    (f' : B₀' ⟶ A₀') [IsAdditive f'] (hf' : f'.left ≫ rA₀'.left = ρY₀ ≫ q'.left)
    (T T' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hT : ∀ a, uB.expMap (T a) = uA.expMap a ≫ f)
    (hT' : ∀ w, uA'.expMap (T' w) = uB'.expMap w ≫ f')
    (hadj : ∀ w z, ERH.Colmez.hodgePeriodPairing ι (T' w) z =
      ERH.Colmez.hodgePeriodPairing ι w (T z))
    (g : B₀ ⟶ A₀) [IsAdditive g] {m : ℕ} (hm : m ≠ 0) (hfg : f ≫ g = m • 𝟙 A₀)
    -- the period tables at the other embeddings are dual period pairs
    (PA : ∀ σ : K →+* ℂ, σ ≠ σ₀ →
      IsDualPeriodPairAt zA zA' (s σ) NA rA₀ rA₀' uA uA' σ (tA σ) (tA' σ))
    (PB : ∀ σ : K →+* ℂ, σ ≠ σ₀ →
      IsDualPeriodPairAt zB zB' (s σ) NB rB₀ rB₀' uB uB' σ (tB σ) (tB' σ)) :
    hodgeMarkedHeight K tB tB' i = hodgeMarkedHeight K tA tA' i := by
  refine hodgeMarkedHeight_eq_of_cm_lifts_gen hzA hzB hzA' hzB' τ τ' i hprimA hprimB hprimA'
    hprimB' tA tA' tB tB' htA htA' htB htB' hperA hperB hperA' hperB' hφ hφ' hφτ hφτ' I J hI hJ
    hAB hBA hB'A' hA'B' hα hαIJ hcα hcα' fun σ ↦ ?_
  by_cases hσ : σ = σ₀
  · subst hσ
    exact norm_mul_norm_mul_norm_eq_of_lift_entries hcα hcα' hφn
  · exact norm_mul_norm_mul_norm_eq_of_dualPeriodPairs (MA' := MA') hpA hq hpB' hq' hdivA hdivB'
      hsmB hsmA' hzA hzB hzA' hzB' (s σ) (hs σ) hrB₀ hrA₀' ρX₀ hX₀ hXA₀ ρY₀ hY₀ hYB₀ embA parA
      embA' parA' parB f hf f' hf' T T' hT hT' hadj g hm hfg (PA σ hσ) (PB σ hσ) (htB σ)
      (htA' σ) hc hc' i

end New.Arakelov

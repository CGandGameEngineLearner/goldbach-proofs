import New.Derivatives.Vacuum.DualPeriodPair
import Lib.CM.Colmez.TangentMatrixOfPoints

/-!
# The archimedean comparison for dual period pairs, along homomorphisms of the integral models

`norm_mul_norm_mul_norm_eq_of_dualPeriodPairs_hom` is
`norm_mul_norm_mul_norm_eq_of_dualPeriodPairs` for two additive morphisms `fAB : A ⟶ B`,
`fB'A' : B' ⟶ A'` of the group objects over `𝓞 K` themselves (for instance the multiplication by
`γ` between integral models of two ideal CM factors and between the models of the dual factors),
with tangent matrices `diag c`, `diag c'` in the charts (`HasTangentMatrix`): at an embedding `σ`
where the four models have dual period pairs,

`‖tB i‖ ‖tB' i‖ ‖σ (c i)‖ = ‖tA i‖ ‖tA' i‖ ‖σ (c' i)‖`.

The generic fibres of `A` and `B'` are used only to apply the statement for homomorphisms of
generic fibres to `pA ≫ fAB` and `pB' ≫ fB'A'`; the projections of the complex fibres at `σ₀` to
the generic fibres are constructed (`exists_baseChange_factor`).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety
open ERH.VacuumDescent.CubicalFibreModel
open scoped MonoidalCategory ComplexConjugate

namespace New.Arakelov

section Generic

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {X : Over (Spec (of K))} [AddObj X] {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O X]
  {p : (Over.map (genericBase K)).obj X ⟶ A}

omit [AddObj A] [AddObj B] [AddObj X] [ModuleObj O A] [ModuleObj O X] in
/-- The point of `B` under a point of the generic fibre of `A`, through a morphism `A ⟶ B`. -/
lemma pushPoint_comp_hom (f : A ⟶ B) {T : Scheme.{0}} {u : T ⟶ Spec (of K)}
    {w : T ⟶ Spec (of (𝓞 K))} (hw : u ≫ genericBase K = w) (y' : Over.mk u ⟶ X) :
    pushPoint (p ≫ f) hw y' = pushPoint p hw y' ≫ f := by
  apply Over.OverMorphism.ext
  change y'.left ≫ p.left ≫ f.left = (y'.left ≫ p.left) ≫ f.left
  rw [Category.assoc]

/-- An additive morphism of the integral models, restricted to the generic fibre, is additive on
points. -/
theorem isAdditivePush_comp_hom (hp : IsGroupBaseChange (R := O) (genericBase K) p) (f : A ⟶ B)
    [IsAdditive f] : IsAdditivePush (p ≫ f) := by
  intro T u w hw y₁ y₂
  rw [pushPoint_comp_hom, pushPoint_comp_hom, pushPoint_comp_hom, hp.push_add hw, add_comp]

omit [AddObj X] [ModuleObj O X] in
/-- The tangent matrix of a morphism of the integral models is the tangent matrix of its
restriction to the generic fibre. -/
theorem HasTangentMatrix.comp_generic {ι ι' : Type} [Fintype ι] {V : A.left.Opens}
    {z : ι → Γ(A.left, V)} {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')} {f : A ⟶ B}
    {M : Matrix ι' ι K} (h : HasTangentMatrix z z' f M) : HasGenTangentMatrix z z' p (p ≫ f) M := by
  intro y' hy j
  rw [pushPoint_comp_hom]
  exact h _ hy j

end Generic

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
  {σ₀ : K →+* ℂ}
  {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
  [ModuleObj ℤ A] [ModuleObj ℤ B] [ModuleObj ℤ A'] [ModuleObj ℤ B']
  {X Y' : Over (Spec (of K))} [AddObj X] [AddObj Y'] [ModuleObj ℤ X] [ModuleObj ℤ Y']
  {pA : (Over.map (genericBase K)).obj X ⟶ A} {pB' : (Over.map (genericBase K)).obj Y' ⟶ B'}
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
  {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
  {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
  {mA mB mA' mB' : ℤ → Matrix ι ι (of K)} {σ : K →+* ℂ}
  {A₀ B₀ A₀' B₀' : Over (Spec (of ℂ))} [IsAbelianScheme A₀] [IsAbelianScheme B₀]
  [IsAbelianScheme A₀'] [IsAbelianScheme B₀'] [ModuleObj ℤ A₀] [ModuleObj ℤ B₀] [ModuleObj ℤ A₀']
  [ModuleObj ℤ B₀']
  {JA JB JA' : Type} [Finite JA] [Finite JA'] {NA : LineBundle A₀.left JA}
  {NB : LineBundle B₀.left JB} {MA' : LineBundle A₀'.left JA'}

/-- **The archimedean comparison at an embedding for two members with dual period pairs, along
morphisms of the integral models.** -/
theorem norm_mul_norm_mul_norm_eq_of_dualPeriodPairs_hom
    (hpA : IsGroupBaseChange (R := ℤ) (genericBase K) pA)
    (hpB' : IsGroupBaseChange (R := ℤ) (genericBase K) pB')
    (fAB : A ⟶ B) [IsAdditive fAB] (fB'A' : B' ⟶ A') [IsAdditive fB'A']
    [UniversallyClosed B.hom] [UniversallyClosed A'.hom]
    (hdivA : HasDivisorialPoints A) (hdivB' : HasDivisorialPoints B') {n n' : ℕ}
    (hsmB : SmoothOfRelativeDimension n B.hom) (hsmA' : SmoothOfRelativeDimension n' A'.hom)
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (hzB' : IsLieChart B' (genericBase K) VB' zB' mB')
    (s : ℂ ≃+* ℂ) (hs : ∀ x, s (σ₀ x) = σ x)
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A} (hrA₀ : IsGroupBaseChange (complexBase σ₀) rA₀)
    {rB₀ : (Over.map (complexBase σ₀)).obj B₀ ⟶ B} (hrB₀ : IsGroupBaseChange (complexBase σ₀) rB₀)
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A'}
    (hrA₀' : IsGroupBaseChange (complexBase σ₀) rA₀')
    {rB₀' : (Over.map (complexBase σ₀)).obj B₀' ⟶ B'}
    (hrB₀' : IsGroupBaseChange (complexBase σ₀) rB₀')
    {uA : Uniformisation A₀ (ι → ℂ)} {uB : Uniformisation B₀ (ι → ℂ)}
    {uA' : Uniformisation A₀' (ι → ℂ)} {uB' : Uniformisation B₀' (ι → ℂ)}
    (embA : NA.IsProjEmbedding A₀.hom) (parA : NA.picClass.ParallelogramLaw)
    (embA' : MA'.IsProjEmbedding A₀'.hom) (parA' : MA'.picClass.ParallelogramLaw)
    (parB : NB.picClass.ParallelogramLaw)
    (f : A₀ ⟶ B₀) [IsAdditive f] (hf : f.left ≫ rB₀.left = rA₀.left ≫ fAB.left)
    (f' : B₀' ⟶ A₀') [IsAdditive f'] (hf' : f'.left ≫ rA₀'.left = rB₀'.left ≫ fB'A'.left)
    (T T' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hT : ∀ a, uB.expMap (T a) = uA.expMap a ≫ f)
    (hT' : ∀ w, uA'.expMap (T' w) = uB'.expMap w ≫ f')
    (hadj : ∀ w z, ERH.Colmez.hodgePeriodPairing ι (T' w) z =
      ERH.Colmez.hodgePeriodPairing ι w (T z))
    (g : B₀ ⟶ A₀) [IsAdditive g] {m : ℕ} (hm : m ≠ 0) (hfg : f ≫ g = m • 𝟙 A₀)
    {tA tB tA' tB' : ι → ℂ}
    (PA : IsDualPeriodPairAt zA zA' s NA rA₀ rA₀' uA uA' σ tA tA')
    (PB : IsDualPeriodPairAt zB zB' s NB rB₀ rB₀' uB uB' σ tB tB')
    (htB : ∀ i, tB i ≠ 0) (htA' : ∀ i, tA' i ≠ 0) {c c' : ι → K}
    (hc : HasTangentMatrix zA zB fAB (Matrix.diagonal c))
    (hc' : HasTangentMatrix zB' zA' fB'A' (Matrix.diagonal c')) (i : ι) :
    ‖tB i‖ * ‖tB' i‖ * ‖σ (c i)‖ = ‖tA i‖ * ‖tA' i‖ * ‖σ (c' i)‖ := by
  obtain ⟨j, -, hjp⟩ := exists_baseChange_factor (Spec.map (ofHom σ₀)) (genericBase K)
    (specMap_comp_genericBase σ₀) hpA hrA₀
  obtain ⟨j', -, hjp'⟩ := exists_baseChange_factor (Spec.map (ofHom σ₀)) (genericBase K)
    (specMap_comp_genericBase σ₀) hpB' hrB₀'
  have hq : IsAdditivePush (pA ≫ fAB) := isAdditivePush_comp_hom hpA fAB
  have hq' : IsAdditivePush (pB' ≫ fB'A') := isAdditivePush_comp_hom hpB' fB'A'
  refine norm_mul_norm_mul_norm_eq_of_dualPeriodPairs (MA' := MA') hpA hq hpB' hq' hdivA hdivB' hsmB
    hsmA' hzA hzB hzA' hzB' s hs hrB₀ hrA₀' j.left (Over.w j) hjp j'.left (Over.w j') hjp' embA parA
    embA' parA' parB f ?_ f' ?_ T T' hT hT' hadj g hm hfg PA PB htB htA'
    ((hasGenTangentMatrix_iff hpA hq hzA hzB _).mp hc.comp_generic)
    ((hasGenTangentMatrix_iff hpB' hq' hzB' hzA' _).mp hc'.comp_generic) i
  · rw [hf, ← hjp, Over.comp_left, Category.assoc]
  · rw [hf', ← hjp', Over.comp_left, Category.assoc]

end New.Arakelov

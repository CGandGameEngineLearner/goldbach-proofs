import New.Derivatives.Vacuum.FibreDualPeriodData
import New.Derivatives.Vacuum.FibreArchComparison
import New.Derivatives.Vacuum.GenericHomFibreMap

/-!
# Dual period pairs at an embedding, without naming the fibres

`IsDualPeriodPairAt … σ t t'` says: the vectors `t`, `t'` are the diagonal period matrices of the
eigen-charts `zA`, `zA'` of a member `A` and its dual `A'` (group objects over `𝓞 K`) at the
embedding `σ`, for uniformisations of some complex fibres of `A`, `A'` at `σ` that form the
conjugate (by the automorphism `s`) of the dual pair `(uA, uA')` at `σ₀`, with Hodge dual period
lattices. The fibres and the uniformisations are quantified inside the statement.

* `exists_isDualPeriodPairAt`: such a pair exists with `t = 1` and `t'` without zero entry
  (`exists_diagonal_dual_periodData`).
* `norm_mul_norm_mul_norm_eq_of_dualPeriodPairs`: for two members with dual period pairs at `σ`
  and homomorphisms `q`, `q'` of generic fibres whose fibres at `σ₀` have Hodge-adjoint lifts,
  `‖tB i‖ ‖tB' i‖ ‖σ (c i)‖ = ‖tA i‖ ‖tA' i‖ ‖σ (c' i)‖` — the fibres of `q`, `q'` at `σ` are
  constructed by `GenHom.exists_fibreHom`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety
open ERH.VacuumDescent.CubicalFibreModel
open scoped MonoidalCategory ComplexConjugate

namespace New.Arakelov

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
  {σ₀ : K →+* ℂ}

/-- The vectors `t`, `t'` are diagonal period matrices of the charts `zA`, `zA'` at `σ` on a
conjugate of the dual pair `(uA, uA')` at `σ₀`. -/
def IsDualPeriodPairAt {A A' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj A'] [ModuleObj ℤ A]
    [ModuleObj ℤ A'] {VA : A.left.Opens} (zA : ι → Γ(A.left, VA)) {VA' : A'.left.Opens}
    (zA' : ι → Γ(A'.left, VA')) (s : ℂ ≃+* ℂ) {A₀ A₀' : Over (Spec (of ℂ))} [AddObj A₀]
    [AddObj A₀'] [ModuleObj ℤ A₀] [ModuleObj ℤ A₀'] {J : Type} (N : LineBundle A₀.left J)
    (rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A)
    (rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A')
    (uA : Uniformisation A₀ (ι → ℂ)) (uA' : Uniformisation A₀' (ι → ℂ)) (σ : K →+* ℂ)
    (t t' : ι → ℂ) : Prop :=
  ∃ (DA DA' : Over (Spec (of ℂ))) (_ : AddObj DA) (_ : AddObj DA') (_ : ModuleObj ℤ DA)
    (_ : ModuleObj ℤ DA') (rA : (Over.map (complexBase σ)).obj DA ⟶ A)
    (rA' : (Over.map (complexBase σ)).obj DA' ⟶ A')
    (hrA : IsGroupBaseChange (complexBase σ) rA) (hrA' : IsGroupBaseChange (complexBase σ) rA')
    (vA : Uniformisation DA (ι → ℂ)) (wA' : Uniformisation DA' (ι → ℂ)) (κ κ' : ℝ),
    0 < κ ∧ 0 < κ' ∧
    IsPeriodDatumOn A zA σ ((fibrePointEquiv hrA).toAddMonoidHom.comp vA.expMap) vA.lattice
      (Matrix.diagonal t) κ ∧
    IsPeriodDatumOn A' zA' σ ((fibrePointEquiv hrA').toAddMonoidHom.comp wA'.expMap) wA'.lattice
      (Matrix.diagonal t') κ' ∧
    wA'.lattice = (ERH.Colmez.hodgePeriodPairing ι).dualSubmodule vA.lattice ∧
    IsConjDualPair (σ₀ := σ₀.comp (algebraMap (𝓞 K) K)) (σ := σ.comp (algebraMap (𝓞 K) K))
      s N rA₀ rA₀' rA rA' uA uA' vA wA'

section Exists

variable {A A' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj A'] [ModuleObj ℤ A] [ModuleObj ℤ A']
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
  {mA mA' : ℤ → Matrix ι ι (of K)} {σ : K →+* ℂ}
  {A₀ A₀' DA DA' : Over (Spec (of ℂ))} [IsAbelianScheme A₀] [IsAbelianScheme A₀'] [AddObj DA]
  [IsAbelianScheme DA'] [ModuleObj ℤ A₀] [ModuleObj ℤ A₀'] [ModuleObj ℤ DA] [ModuleObj ℤ DA']
  {J J' : Type} [Finite J] [Finite J'] {N : LineBundle A₀.left J} {M : LineBundle A₀'.left J'}

/-- **A dual period pair exists at every embedding.** The hypotheses are those of
`exists_diagonal_dual_periodData`. -/
theorem exists_isDualPeriodPairAt
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (s : ℂ ≃+* ℂ) (hs : ∀ x, s (σ₀ x) = σ x)
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A} (hrA₀ : IsGroupBaseChange (complexBase σ₀) rA₀)
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A'}
    (hrA₀' : IsGroupBaseChange (complexBase σ₀) rA₀')
    {rA : (Over.map (complexBase σ)).obj DA ⟶ A} (hrA : IsGroupBaseChange (complexBase σ) rA)
    {rA' : (Over.map (complexBase σ)).obj DA' ⟶ A'}
    (hrA' : IsGroupBaseChange (complexBase σ) rA')
    (uA : Uniformisation A₀ (ι → ℂ)) (uA' : Uniformisation A₀' (ι → ℂ))
    (hu' : uA'.lattice = (ERH.Colmez.hodgePeriodPairing ι).dualSubmodule uA.lattice)
    (emb : N.IsProjEmbedding A₀.hom) (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding A₀'.hom) (par' : M.picClass.ParallelogramLaw)
    {d : ℕ} (hd' : SmoothOfRelativeDimension d A₀'.hom) (u₁ : Uniformisation DA (ι → ℂ))
    (hsep : ∀ j k : ι, j ≠ k → ∃ (α : A ⟶ A) (_ : IsAdditive α) (α' : A' ⟶ A')
      (_ : IsAdditive α') (α₀ : A₀ ⟶ A₀) (_ : IsAdditive α₀) (α₀' : A₀' ⟶ A₀')
      (_ : IsAdditive α₀') (β₀ : A₀ ⟶ A₀) (_ : IsAdditive β₀) (n : ℕ) (αD : DA ⟶ DA)
      (αD' : DA' ⟶ DA') (τ τ' : ι → K) (χ : ι → ℂ),
      α₀.left ≫ rA₀.left = rA₀.left ≫ α.left ∧ α₀'.left ≫ rA₀'.left = rA₀'.left ≫ α'.left ∧
      αD.left ≫ rA.left = rA.left ≫ α.left ∧ αD'.left ≫ rA'.left = rA'.left ≫ α'.left ∧
      n ≠ 0 ∧ α₀ ≫ β₀ = n • 𝟙 A₀ ∧
      LinearMap.toMatrix' (tangentMapₗ α zA hzA hzA (genDualBase_eq K)) = Matrix.diagonal τ ∧
      LinearMap.toMatrix' (tangentMapₗ α' zA' hzA' hzA' (genDualBase_eq K)) = Matrix.diagonal τ' ∧
      (∀ x : ι → ℂ, uA.expMap (fun i ↦ χ i * x i) = uA.expMap x ≫ α₀) ∧
      (∀ x : ι → ℂ, uA'.expMap (fun i ↦ conj (χ i) * x i) = uA'.expMap x ≫ α₀') ∧
      (∀ i, σ (τ' i) = conj (σ (τ i))) ∧ τ' j ≠ τ' k) :
    ∃ t' : ι → ℂ, (∀ j, t' j ≠ 0) ∧
      IsDualPeriodPairAt zA zA' s N rA₀ rA₀' uA uA' σ (fun _ ↦ 1) t' := by
  obtain ⟨vA, wA', κA, κA', tA', hκA, hκA', ht', hperA, hperA', hlat, PA⟩ :=
    exists_diagonal_dual_periodData hzA hzA' s hs hrA₀ hrA₀' hrA hrA' uA uA' hu' emb par emb' par'
      hd' u₁ hsep
  refine ⟨tA', ht', DA, DA', inferInstance, inferInstance, inferInstance, inferInstance, rA, rA',
    hrA, hrA', vA, wA', κA, κA', hκA, hκA', ?_, hperA', hlat, PA⟩
  rw [Matrix.diagonal_one]
  exact hperA

end Exists

section Arch

variable {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
  [ModuleObj ℤ A] [ModuleObj ℤ B] [ModuleObj ℤ A'] [ModuleObj ℤ B']
  {X Y' : Over (Spec (of K))} [AddObj X] [AddObj Y'] [ModuleObj ℤ X] [ModuleObj ℤ Y']
  {pA : (Over.map (genericBase K)).obj X ⟶ A} {q : (Over.map (genericBase K)).obj X ⟶ B}
  {pB' : (Over.map (genericBase K)).obj Y' ⟶ B'} {q' : (Over.map (genericBase K)).obj Y' ⟶ A'}
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
  {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
  {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
  {mA mB mA' mB' : ℤ → Matrix ι ι (of K)} {σ : K →+* ℂ}
  {A₀ B₀ A₀' B₀' : Over (Spec (of ℂ))} [IsAbelianScheme A₀] [IsAbelianScheme B₀]
  [IsAbelianScheme A₀'] [IsAbelianScheme B₀'] [ModuleObj ℤ A₀] [ModuleObj ℤ B₀] [ModuleObj ℤ A₀']
  [ModuleObj ℤ B₀']
  {JA JB JA' : Type} [Finite JA] [Finite JA'] {NA : LineBundle A₀.left JA}
  {NB : LineBundle B₀.left JB} {MA' : LineBundle A₀'.left JA'}

/-- **The archimedean comparison at an embedding for two members with dual period pairs.** -/
theorem norm_mul_norm_mul_norm_eq_of_dualPeriodPairs
    (hpA : IsGroupBaseChange (R := ℤ) (genericBase K) pA) (hq : IsAdditivePush q)
    (hpB' : IsGroupBaseChange (R := ℤ) (genericBase K) pB') (hq' : IsAdditivePush q')
    [UniversallyClosed B.hom] [UniversallyClosed A'.hom]
    (hdivA : HasDivisorialPoints A) (hdivB' : HasDivisorialPoints B') {n n' : ℕ}
    (hsmB : SmoothOfRelativeDimension n B.hom) (hsmA' : SmoothOfRelativeDimension n' A'.hom)
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (hzB' : IsLieChart B' (genericBase K) VB' zB' mB')
    (s : ℂ ≃+* ℂ) (hs : ∀ x, s (σ₀ x) = σ x)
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
    {tA tB tA' tB' : ι → ℂ}
    (PA : IsDualPeriodPairAt zA zA' s NA rA₀ rA₀' uA uA' σ tA tA')
    (PB : IsDualPeriodPairAt zB zB' s NB rB₀ rB₀' uB uB' σ tB tB')
    (htB : ∀ i, tB i ≠ 0) (htA' : ∀ i, tA' i ≠ 0) {c c' : ι → K}
    (hc : LinearMap.toMatrix' (GenHom.genTangentMapₗ hpA hq zB hzA hzB (genDualBase_eq K)) =
      Matrix.diagonal c)
    (hc' : LinearMap.toMatrix' (GenHom.genTangentMapₗ hpB' hq' zA' hzB' hzA' (genDualBase_eq K)) =
      Matrix.diagonal c') (i : ι) :
    ‖tB i‖ * ‖tB' i‖ * ‖σ (c i)‖ = ‖tA i‖ * ‖tA' i‖ * ‖σ (c' i)‖ := by
  obtain ⟨DA, DA', _, _, _, _, rA, rA', hrA, hrA', vA, wA', κA, κA', -, -, hperA, hperA', -,
    PA⟩ := PA
  obtain ⟨DB, DB', _, _, _, _, rB, rB', hrB, hrB', vB, wB', κB, κB', -, -, hperB, hperB', -,
    PB⟩ := PB
  obtain ⟨ρX, fD, hX, hXA, haddD, hfD⟩ := GenHom.exists_fibreHom hpA hq σ hrA hrB
  obtain ⟨ρY, fD', hY, hYB, haddD', hfD'⟩ := GenHom.exists_fibreHom hpB' hq' σ hrB' hrA'
  exact norm_mul_norm_mul_norm_eq_at_embedding (MA' := MA') hpA hq hpB' hq' hdivA hdivB' hsmB
    hsmA' hzA hzB hzA' hzB' s hs hrB₀ hrA₀' ρX₀ hX₀ hXA₀ ρY₀ hY₀ hYB₀ hrA hrB hrA' hrB' ρX hX hXA
    ρY hY hYB PA PB embA parA embA' parA' parB f hf f' hf' T T' hT hT' hadj g hm hfg fD hfD fD'
    hfD' hperA hperB hperA' hperB' htB htA' hc hc' i

end Arch

end New.Arakelov
